module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Weyers, N. V. Vinodchandran, "Fast
   Rational Search via Stern-Brocot Tree", arXiv:2512.18036 (v1),
   https://arxiv.org/abs/2512.18036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.NumberTheory.ContinuedFractions.SternBrocot.Tree
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2512_18036.Defs

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stern–Brocot Tree Traversal, Continued Fractions, and Unique Compressed Representation

This module formalizes finite Stern–Brocot tree generation, compressed path denominator
recurrences and Claim 1, the continued fraction correspondence, and the canonical bijection between
valid nonempty compressed paths and rational numbers in $(0, 1)$ via
`PaperLib.NumberTheory.SternBrocot.Tree` from Sections 2, 3.0, 3.1, and 3.2 of Connor Weyers and
N. V. Vinodchandran, *Fast Rational Search via Stern-Brocot Tree* (`arXiv:2512.18036v1`).

## Main declarations

- `Papers.arxiv_2512_18036.sbTreeNodes`,
  `Papers.arxiv_2512_18036.unit_leftChild_mediantRat`,
  `Papers.arxiv_2512_18036.unit_rightChild_mediantRat`,
  `Papers.arxiv_2512_18036.fig1_five_sevenths`:
  finite Stern–Brocot tree generation and concrete Figure 1 witnesses.
- `Papers.arxiv_2512_18036.segDen`, `Papers.arxiv_2512_18036.prevSegDen`,
  `Papers.arxiv_2512_18036.segNum`, `Papers.arxiv_2512_18036.prevSegNum`,
  `Papers.arxiv_2512_18036.segDen_eq_add_prevSegDen`,
  `Papers.arxiv_2512_18036.two_mul_prevSegDen_ge_segDen`,
  `Papers.arxiv_2512_18036.one_half_le_prevSegDen_div_segDen_rat`,
  `Papers.arxiv_2512_18036.one_half_le_prevSegDen_div_segDen_real`:
  compressed path numerator and denominator recurrences $d_i = d_{i-1} + x_i m_{i-1}$ and
  $m_i = d_{i-1} + (x_i - 1) m_{i-1}$, closed forms for $l \in \{1, 2, 3, 4\}$, and Claim 1
  ($d_i = m_i + m_{i-1}$ and $m_i / d_i \ge 1 / 2$).
- `Papers.arxiv_2512_18036.traverseCompressed`, `Papers.arxiv_2512_18036.evalCompressedRat`,
  `Papers.arxiv_2512_18036.prevSegDen_eq_continuant`,
  `Papers.arxiv_2512_18036.segDen_concat_eq_continuant`,
  `Papers.arxiv_2512_18036.evalCompressedRat_eq_convs_ofSimpList`:
  compressed path evaluation on `SBBracket`, identification of $m_l$ and $d_l$ with Euler
  continuants, and the continued fraction correspondence between $[0; a_1, \dots, a_k]$ and
  $L^{a_1} R^{a_2} \cdots D^{a_k - 1}$ with explicit witnesses $5/12 = [0; 2, 2, 2]$ (`[2, 2, 1]`)
  and $9/14 = [0; 1, 1, 1, 4]$ (`[1, 1, 1, 3]`).
- `Papers.arxiv_2512_18036.expandCompressedTopDown`,
  `Papers.arxiv_2512_18036.expandCompressedWord`,
  `Papers.arxiv_2512_18036.compressTopDown`,
  `Papers.arxiv_2512_18036.compressBoolWord`,
  `Papers.arxiv_2512_18036.sternBrocotInterval_expandCompressedWord`,
  `Papers.arxiv_2512_18036.evalCompressedRat_eq_sternBrocotVal`,
  `Papers.arxiv_2512_18036.evalCompressedRat_injective`,
  `Papers.arxiv_2512_18036.existsUnique_compressedPath_of_mem_Ioo`,
  `Papers.arxiv_2512_18036.compressedPathOfRat`,
  `Papers.arxiv_2512_18036.compressedPathEquiv`:
  canonical bridge to `PaperLib.NumberTheory.SternBrocot.Tree` and the unique compressed path
  representation bijection for $(0, 1) \cap \mathbb{Q}$.

## Source correspondence

- Section 2 (`SBTree.tex` lines 1–84, Figure 1): `sbTreeNodes`, `unit_leftChild_mediantRat`,
  `unit_rightChild_mediantRat`, `fig1_five_sevenths`, `sternBrocotInterval_expandCompressedWord`,
  `evalCompressedRat_eq_sternBrocotVal`, `existsUnique_compressedPath_of_mem_Ioo`,
  `compressedPathEquiv`.
- Section 3 (`algorithm.tex` lines 3–67): `compressedStep`, `traverseCompressed`,
  `evalCompressedRat`, `compressedPathOfRat`.
- Section 3.1 (`algorithm.tex` lines 69–91): `prevSegDen_eq_continuant`,
  `segDen_concat_eq_continuant`, `segNum_concat_eq_continuant`,
  `evalCompressedRat_eq_convs_ofSimpList`, `example_five_twelfths_cf`,
  `example_nine_fourteenths_cf`.
- Section 3.2 Claim 1 (`algorithm.tex` lines 102–110, 176, 223, 240): `segDen`, `prevSegDen`,
  `segDen_nil`, `prevSegDen_nil`, `segDen_concat`, `prevSegDen_concat`, `segDen_singleton`,
  `segDen_pair`, `segDen_triple`, `segDen_quad`, `segDen_eq_add_prevSegDen`,
  `two_mul_prevSegDen_ge_segDen`, `one_half_le_prevSegDen_div_segDen_rat`,
  `one_half_le_prevSegDen_div_segDen_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_18036

/-! ### Section 2: Finite Stern–Brocot Tree Generation and Figure 1 Witnesses -/

/-- In-order list of rational mediant nodes of the Stern–Brocot tree up to depth `k` starting from
a bracket `B`. -/
def sbTreeNodes : ℕ → SBBracket → List ℚ
  | 0, _ => []
  | k + 1, B => sbTreeNodes k B.leftChild ++ [B.mediantRat] ++ sbTreeNodes k B.rightChild

@[simp, grind =]
theorem sbTreeNodes_zero (B : SBBracket) : sbTreeNodes 0 B = [] := by
  rfl

@[simp, grind =]
theorem sbTreeNodes_succ (k : ℕ) (B : SBBracket) :
    sbTreeNodes (k + 1) B =
      sbTreeNodes k B.leftChild ++ [B.mediantRat] ++ sbTreeNodes k B.rightChild := by
  rfl

/-- Level-2 left child mediant in Figure 1: $(0 + 1) / (1 + 2) = 1 / 3$ is the mediant of $0 / 1$
and $1 / 2$. -/
theorem unit_leftChild_mediantRat : SBBracket.unit.leftChild.mediantRat = 1 / 3 := by
  rw [SBBracket.mediantRat_def]
  simp only [SBBracket.leftChild_p, SBBracket.leftChild_p', SBBracket.leftChild_q,
    SBBracket.leftChild_q', SBBracket.unit_p, SBBracket.unit_p', SBBracket.unit_q,
    SBBracket.unit_q']
  norm_num

/-- Level-2 right child mediant in Figure 1: $(1 + 1) / (2 + 1) = 2 / 3$ is the mediant of $1 / 2$
and $1 / 1$. -/
theorem unit_rightChild_mediantRat : SBBracket.unit.rightChild.mediantRat = 2 / 3 := by
  rw [SBBracket.mediantRat_def]
  simp only [SBBracket.rightChild_p, SBBracket.rightChild_p', SBBracket.rightChild_q,
    SBBracket.rightChild_q', SBBracket.unit_p, SBBracket.unit_p', SBBracket.unit_q,
    SBBracket.unit_q']
  norm_num

/-- Concrete Figure 1 example: $5 / 7 = (2 + 3) / (3 + 4)$ is the mediant of $2 / 3$ and $3 / 4$
(reached at `unit.rightChild.rightChild.leftChild`). -/
theorem fig1_five_sevenths :
    SBBracket.unit.rightChild.rightChild.leftChild.leftRat = 2 / 3 ∧
      SBBracket.unit.rightChild.rightChild.leftChild.rightRat = 3 / 4 ∧
      SBBracket.unit.rightChild.rightChild.leftChild.mediantRat = 5 / 7 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [SBBracket.leftRat_def, SBBracket.rightRat_def, SBBracket.mediantRat_def,
        SBBracket.leftChild_p, SBBracket.leftChild_p', SBBracket.leftChild_q,
        SBBracket.leftChild_q', SBBracket.rightChild_p, SBBracket.rightChild_p',
        SBBracket.rightChild_q, SBBracket.rightChild_q', SBBracket.unit_p, SBBracket.unit_p',
        SBBracket.unit_q, SBBracket.unit_q']
      norm_num

/-! ### Section 3.2 (Claim 1): Compressed Path Recurrences and Denominator Growth -/

/-- Single step `(d, m) ↦ (d + x * m, d + (x - 1) * m)` of the compressed Stern–Brocot recurrence
from Claim 1. -/
def segStep (dm : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  (dm.1 + x * dm.2, dm.1 + (x - 1) * dm.2)

/-- Definitional formula for `segStep`. -/
theorem segStep_def (dm : ℕ × ℕ) (x : ℕ) :
    segStep dm x = (dm.1 + x * dm.2, dm.1 + (x - 1) * dm.2) := by
  rfl

@[simp, grind =]
theorem segStep_fst (dm : ℕ × ℕ) (x : ℕ) : (segStep dm x).1 = dm.1 + x * dm.2 := by
  rfl

@[simp, grind =]
theorem segStep_snd (dm : ℕ × ℕ) (x : ℕ) : (segStep dm x).2 = dm.1 + (x - 1) * dm.2 := by
  rfl

/-- Pair `(d_l, m_l)` of active and one-step-back denominators for a compressed segment list
`xs = [x₁, …, xₗ]`, initialized at `(d₀, m₀) = (1, 1)`. -/
def segDenPair (xs : List ℕ) : ℕ × ℕ :=
  xs.foldl segStep (1, 1)

/-- Definitional formula for `segDenPair`. -/
theorem segDenPair_def (xs : List ℕ) : segDenPair xs = xs.foldl segStep (1, 1) := by
  rfl

/-- Denominator $d_l$ of the fraction represented by the compressed path $L^{x_1} R^{x_2} \cdots
D^{x_l}$, with $d_0 = 1$. -/
def segDen (xs : List ℕ) : ℕ :=
  (segDenPair xs).1

/-- Definitional formula for `segDen`. -/
theorem segDen_def (xs : List ℕ) : segDen xs = (segDenPair xs).1 := by
  rfl

/-- Denominator $m_l$ of the fraction at one fewer traversal step $L^{x_1} R^{x_2} \cdots
D^{x_l - 1}$, with $m_0 = 1$. -/
def prevSegDen (xs : List ℕ) : ℕ :=
  (segDenPair xs).2

/-- Definitional formula for `prevSegDen`. -/
theorem prevSegDen_def (xs : List ℕ) : prevSegDen xs = (segDenPair xs).2 := by
  rfl

/-- Pair `(n_l, u_l)` of active and one-step-back numerators for a compressed segment list
`xs = [x₁, …, xₗ]`, initialized at `(n₀, u₀) = (1, 0)`. -/
def segNumPair (xs : List ℕ) : ℕ × ℕ :=
  xs.foldl segStep (1, 0)

/-- Definitional formula for `segNumPair`. -/
theorem segNumPair_def (xs : List ℕ) : segNumPair xs = xs.foldl segStep (1, 0) := by
  rfl

/-- Numerator $n_l$ of the fraction represented by the compressed path $L^{x_1} R^{x_2} \cdots
D^{x_l}$, with $n_0 = 1$. -/
def segNum (xs : List ℕ) : ℕ :=
  (segNumPair xs).1

/-- Definitional formula for `segNum`. -/
theorem segNum_def (xs : List ℕ) : segNum xs = (segNumPair xs).1 := by
  rfl

/-- Numerator $u_l$ of the fraction at one fewer traversal step $L^{x_1} R^{x_2} \cdots
D^{x_l - 1}$, with $u_0 = 0$. -/
def prevSegNum (xs : List ℕ) : ℕ :=
  (segNumPair xs).2

/-- Definitional formula for `prevSegNum`. -/
theorem prevSegNum_def (xs : List ℕ) : prevSegNum xs = (segNumPair xs).2 := by
  rfl

/-- Base case $d_0 = 1$ of Claim 1(1). -/
@[simp, grind =]
theorem segDen_nil : segDen [] = 1 := by
  rfl

/-- Base case $m_0 = 1$ of Claim 1(2). -/
@[simp, grind =]
theorem prevSegDen_nil : prevSegDen [] = 1 := by
  rfl

@[simp, grind =]
theorem segNum_nil : segNum [] = 1 := by
  rfl

@[simp, grind =]
theorem prevSegNum_nil : prevSegNum [] = 0 := by
  rfl

@[simp, grind =]
theorem segDenPair_concat (xs : List ℕ) (x : ℕ) :
    segDenPair (xs ++ [x]) = segStep (segDenPair xs) x := by
  simp [segDenPair]

@[simp, grind =]
theorem segNumPair_concat (xs : List ℕ) (x : ℕ) :
    segNumPair (xs ++ [x]) = segStep (segNumPair xs) x := by
  simp [segNumPair]

/-- Recurrence $d_i = d_{i-1} + x_i m_{i-1}$ of Claim 1(1). -/
@[simp, grind =]
theorem segDen_concat (xs : List ℕ) (x : ℕ) :
    segDen (xs ++ [x]) = segDen xs + x * prevSegDen xs := by
  simp [segDen, prevSegDen]

/-- Recurrence $m_i = d_{i-1} + (x_i - 1) m_{i-1}$ of Claim 1(2). -/
@[simp, grind =]
theorem prevSegDen_concat (xs : List ℕ) (x : ℕ) :
    prevSegDen (xs ++ [x]) = segDen xs + (x - 1) * prevSegDen xs := by
  simp [segDen, prevSegDen]

/-- Recurrence $n_i = n_{i-1} + x_i u_{i-1}$ for compressed path numerators. -/
@[simp, grind =]
theorem segNum_concat (xs : List ℕ) (x : ℕ) :
    segNum (xs ++ [x]) = segNum xs + x * prevSegNum xs := by
  simp [segNum, prevSegNum]

/-- Recurrence $u_i = n_{i-1} + (x_i - 1) u_{i-1}$ for one-step-back compressed path numerators. -/
@[simp, grind =]
theorem prevSegNum_concat (xs : List ℕ) (x : ℕ) :
    prevSegNum (xs ++ [x]) = segNum xs + (x - 1) * prevSegNum xs := by
  simp [segNum, prevSegNum]

/-- Because `segStep (1, 0) x₁ = (1, 1)`, the numerator pair after a nonempty path `x₁ :: rest` is
identical to the denominator pair of the tail `rest`. -/
@[simp, grind =]
theorem segNumPair_cons (x₁ : ℕ) (rest : List ℕ) :
    segNumPair (x₁ :: rest) = segDenPair rest := by
  simp [segNumPair, segDenPair, segStep]

/-- For any nonempty compressed path `x₁ :: rest`, the numerator `segNum (x₁ :: rest)` equals the
tail denominator `segDen rest`. -/
@[simp, grind =]
theorem segNum_cons (x₁ : ℕ) (rest : List ℕ) :
    segNum (x₁ :: rest) = segDen rest := by
  simp [segNum, segDen]

/-- For any nonempty compressed path `x₁ :: rest`, `prevSegNum (x₁ :: rest)` equals the tail
`prevSegDen rest`. -/
@[simp, grind =]
theorem prevSegNum_cons (x₁ : ℕ) (rest : List ℕ) :
    prevSegNum (x₁ :: rest) = prevSegDen rest := by
  simp [prevSegNum, prevSegDen]

/-- Closed-form denominator $d_1 = x_1 + 1$ for a single segment `[x₁]`. -/
theorem segDen_singleton (x₁ : ℕ) : segDen [x₁] = x₁ + 1 := by
  rw [show [x₁] = [] ++ [x₁] from rfl, segDen_concat, segDen_nil, prevSegDen_nil]
  ring

/-- Closed-form $m_1 = x_1$ for a single segment `[x₁]` with $x_1 \ge 1$. -/
theorem prevSegDen_singleton {x₁ : ℕ} (hx₁ : 1 ≤ x₁) : prevSegDen [x₁] = x₁ := by
  rw [show [x₁] = [] ++ [x₁] from rfl, prevSegDen_concat, segDen_nil, prevSegDen_nil]
  omega

/-- Closed-form denominator $d_2 = x_1 x_2 + x_1 + 1$ for two segments `[x₁, x₂]` with $x_1 \ge 1$.
-/
theorem segDen_pair {x₁ x₂ : ℕ} (hx₁ : 1 ≤ x₁) :
    segDen [x₁, x₂] = x₁ * x₂ + x₁ + 1 := by
  change segDen ([x₁] ++ [x₂]) = x₁ * x₂ + x₁ + 1
  rw [segDen_concat, segDen_singleton, prevSegDen_singleton hx₁]
  ring

/-- Closed-form $m_2 = x_1 x_2 + 1$ for two segments `[x₁, x₂]` with $x_1, x_2 \ge 1$. -/
theorem prevSegDen_pair {x₁ x₂ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) :
    prevSegDen [x₁, x₂] = x₁ * x₂ + 1 := by
  change prevSegDen ([x₁] ++ [x₂]) = x₁ * x₂ + 1
  rw [prevSegDen_concat, segDen_singleton, prevSegDen_singleton hx₁]
  zify [hx₂]
  ring

/-- Closed-form denominator $d_3 = x_1 x_2 x_3 + x_1 x_2 + x_1 + x_3 + 1$ for three segments
`[x₁, x₂, x₃]` with $x_1, x_2 \ge 1$. -/
theorem segDen_triple {x₁ x₂ x₃ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) :
    segDen [x₁, x₂, x₃] = x₁ * x₂ * x₃ + x₁ * x₂ + x₁ + x₃ + 1 := by
  change segDen ([x₁, x₂] ++ [x₃]) = x₁ * x₂ * x₃ + x₁ * x₂ + x₁ + x₃ + 1
  rw [segDen_concat, segDen_pair hx₁, prevSegDen_pair hx₁ hx₂]
  ring

/-- Closed-form $m_3 = x_1 x_2 x_3 + x_1 + x_3$ for three segments `[x₁, x₂, x₃]` with
$x_1, x_2, x_3 \ge 1$. -/
theorem prevSegDen_triple {x₁ x₂ x₃ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃) :
    prevSegDen [x₁, x₂, x₃] = x₁ * x₂ * x₃ + x₁ + x₃ := by
  change prevSegDen ([x₁, x₂] ++ [x₃]) = x₁ * x₂ * x₃ + x₁ + x₃
  rw [prevSegDen_concat, segDen_pair hx₁, prevSegDen_pair hx₁ hx₂]
  zify [hx₃]
  ring

/-- Closed-form denominator
$d_4 = x_1 x_2 x_3 x_4 + x_1 x_2 x_3 + x_1 x_2 + x_1 x_4 + x_3 x_4 + x_1 + x_3 + 1$ for four
segments `[x₁, x₂, x₃, x₄]` with $x_1, x_2, x_3 \ge 1$. -/
theorem segDen_quad {x₁ x₂ x₃ x₄ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃) :
    segDen [x₁, x₂, x₃, x₄] =
      x₁ * x₂ * x₃ * x₄ + x₁ * x₂ * x₃ + x₁ * x₂ + x₁ * x₄ + x₃ * x₄ + x₁ + x₃ + 1 := by
  change segDen ([x₁, x₂, x₃] ++ [x₄]) = _
  rw [segDen_concat, segDen_triple hx₁ hx₂, prevSegDen_triple hx₁ hx₂ hx₃]
  ring

/-- Closed-form $m_4 = x_1 x_2 x_3 x_4 + x_1 x_2 + x_1 x_4 + x_3 x_4 + 1$ for four segments
`[x₁, x₂, x₃, x₄]` with $x_1, x_2, x_3, x_4 \ge 1$. -/
theorem prevSegDen_quad {x₁ x₂ x₃ x₄ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃)
    (hx₄ : 1 ≤ x₄) :
    prevSegDen [x₁, x₂, x₃, x₄] =
      x₁ * x₂ * x₃ * x₄ + x₁ * x₂ + x₁ * x₄ + x₃ * x₄ + 1 := by
  change prevSegDen ([x₁, x₂, x₃] ++ [x₄]) = _
  rw [prevSegDen_concat, segDen_triple hx₁ hx₂, prevSegDen_triple hx₁ hx₂ hx₃]
  zify [hx₄]
  ring

/-- For every list `xs`, `prevSegDen xs ≤ segDen xs`. -/
theorem prevSegDen_le_segDen (xs : List ℕ) : prevSegDen xs ≤ segDen xs := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton init x _ =>
    rw [prevSegDen_concat, segDen_concat]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le x 1)) _

/-- Appending any segment `x` does not decrease `prevSegDen`: `m_{i-1} ≤ m_i`. -/
theorem prevSegDen_le_prevSegDen_concat (xs : List ℕ) (x : ℕ) :
    prevSegDen xs ≤ prevSegDen (xs ++ [x]) := by
  rw [prevSegDen_concat]
  exact (prevSegDen_le_segDen xs).trans (Nat.le_add_right _ _)

/-- Appending any segment `x` does not decrease `segDen`: `d_{i-1} ≤ d_i`. -/
theorem segDen_le_segDen_concat (xs : List ℕ) (x : ℕ) :
    segDen xs ≤ segDen (xs ++ [x]) := by
  rw [segDen_concat]
  exact Nat.le_add_right _ _

/-- For every list `xs`, `1 ≤ prevSegDen xs`. -/
theorem one_le_prevSegDen (xs : List ℕ) : 1 ≤ prevSegDen xs := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton init x ih =>
    exact ih.trans (prevSegDen_le_prevSegDen_concat init x)

/-- Positivity $m_i > 0$ of `prevSegDen xs`. -/
theorem prevSegDen_pos (xs : List ℕ) : 0 < prevSegDen xs :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_prevSegDen xs)

/-- For every list `xs`, `1 ≤ segDen xs`. -/
theorem one_le_segDen (xs : List ℕ) : 1 ≤ segDen xs :=
  (one_le_prevSegDen xs).trans (prevSegDen_le_segDen xs)

/-- Positivity $d_i > 0$ of `segDen xs`. -/
theorem segDen_pos (xs : List ℕ) : 0 < segDen xs :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_segDen xs)

/-- Claim 1(2) additive identity $d_i = m_i + m_{i-1}$ for any segment length $x \ge 1$. -/
theorem segDen_eq_add_prevSegDen (xs : List ℕ) {x : ℕ} (hx : 1 ≤ x) :
    segDen (xs ++ [x]) = prevSegDen (xs ++ [x]) + prevSegDen xs := by
  rw [segDen_concat, prevSegDen_concat, add_assoc]
  congr 1
  calc
    x * prevSegDen xs = (x - 1 + 1) * prevSegDen xs := by rw [Nat.sub_add_cancel hx]
    _ = (x - 1) * prevSegDen xs + prevSegDen xs := by rw [add_mul, one_mul]

/-- Claim 1(2) natural-number bound $d_i \le 2 m_i$ for any valid compressed path `xs`. -/
theorem two_mul_prevSegDen_ge_segDen {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) :
    segDen xs ≤ 2 * prevSegDen xs := by
  rcases xs.eq_nil_or_concat with rfl | ⟨init, x, rfl⟩
  · simp
  · rw [List.concat_eq_append] at hxs ⊢
    have hx : 1 ≤ x := hxs x (by simp)
    have hle : prevSegDen init ≤ prevSegDen (init ++ [x]) :=
      prevSegDen_le_prevSegDen_concat init x
    rw [segDen_eq_add_prevSegDen init hx, two_mul]
    exact Nat.add_le_add_left hle _

/-- Claim 1(2) rational lower bound $m_i / d_i \ge 1 / 2$ for any valid compressed path `xs`. -/
theorem one_half_le_prevSegDen_div_segDen_rat {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) :
    (1 : ℚ) / 2 ≤ (prevSegDen xs : ℚ) / (segDen xs : ℚ) := by
  have hd_pos : (0 : ℚ) < (segDen xs : ℚ) := Nat.cast_pos.mpr (segDen_pos xs)
  rw [div_le_div_iff₀ (by norm_num) hd_pos]
  have h2 : (segDen xs : ℚ) ≤ 2 * (prevSegDen xs : ℚ) := by
    exact_mod_cast two_mul_prevSegDen_ge_segDen hxs
  linarith

/-- Claim 1(2) real lower bound $m_i / d_i \ge 1 / 2$ for any valid compressed path `xs`. -/
theorem one_half_le_prevSegDen_div_segDen_real {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) :
    (1 : ℝ) / 2 ≤ (prevSegDen xs : ℝ) / (segDen xs : ℝ) := by
  have hd_pos : (0 : ℝ) < (segDen xs : ℝ) := Nat.cast_pos.mpr (segDen_pos xs)
  rw [div_le_div_iff₀ (by norm_num) hd_pos]
  have h2 : (segDen xs : ℝ) ≤ 2 * (prevSegDen xs : ℝ) := by
    exact_mod_cast two_mul_prevSegDen_ge_segDen hxs
  linarith

/-! ### Compressed Path Bracket Traversal and Evaluation -/

/-- Single compressed traversal step from state `(B, D)` with segment length `x`, advancing `B`
along `D` by `x` repeated mediants when `1 ≤ x` and flipping the traversal direction `D`. -/
def compressedStep (state : SBBracket × Direction) (x : ℕ) : SBBracket × Direction :=
  (if hx : 1 ≤ x then state.1.advanceSegment state.2 x hx else state.1, state.2.flip)

/-- Definitional formula for `compressedStep`. -/
theorem compressedStep_def (state : SBBracket × Direction) (x : ℕ) :
    compressedStep state x =
      (if hx : 1 ≤ x then state.1.advanceSegment state.2 x hx else state.1, state.2.flip) := by
  rfl

@[simp, grind =]
theorem compressedStep_of_one_le (state : SBBracket × Direction) {x : ℕ} (hx : 1 ≤ x) :
    compressedStep state x = (state.1.advanceSegment state.2 x hx, state.2.flip) := by
  simp [compressedStep, hx]

/-- State `(B, D)` reached by traversing a list of compressed segment lengths `xs` starting from
`(SBBracket.unit, Direction.left)`. -/
def traverseCompressed (xs : List ℕ) : SBBracket × Direction :=
  xs.foldl compressedStep (SBBracket.unit, Direction.left)

/-- Definitional formula for `traverseCompressed`. -/
theorem traverseCompressed_def (xs : List ℕ) :
    traverseCompressed xs = xs.foldl compressedStep (SBBracket.unit, Direction.left) := by
  rfl

@[simp, grind =]
theorem traverseCompressed_nil :
    traverseCompressed [] = (SBBracket.unit, Direction.left) := by
  rfl

@[simp, grind =]
theorem traverseCompressed_concat (xs : List ℕ) (x : ℕ) :
    traverseCompressed (xs ++ [x]) = compressedStep (traverseCompressed xs) x := by
  simp [traverseCompressed]

/-- The rational number reached by a compressed search state `(B, D)`: `B.rightRat` when the next
traversal direction is `Direction.left`, and `B.leftRat` when the next traversal direction is
`Direction.right`. -/
def activeRat (state : SBBracket × Direction) : ℚ :=
  match state.2 with
  | .left => state.1.rightRat
  | .right => state.1.leftRat

/-- Definitional formula for `activeRat`. -/
theorem activeRat_def (state : SBBracket × Direction) :
    activeRat state =
      match state.2 with | .left => state.1.rightRat | .right => state.1.leftRat := by
  rfl

/-- The rational number represented by a compressed Stern–Brocot path `xs = [x₁, …, xₗ]`. -/
def evalCompressedRat (xs : List ℕ) : ℚ :=
  activeRat (traverseCompressed xs)

/-- Definitional formula for `evalCompressedRat`. -/
theorem evalCompressedRat_def (xs : List ℕ) :
    evalCompressedRat xs = activeRat (traverseCompressed xs) := by
  rfl

@[simp, grind =]
theorem evalCompressedRat_nil : evalCompressedRat [] = 1 := by
  simp [evalCompressedRat, activeRat]

/-- Advancing a state `(B, D)` by `x ≥ 1` steps produces active rational `B.stepRat D x`. -/
theorem activeRat_compressedStep (state : SBBracket × Direction) {x : ℕ} (hx : 1 ≤ x) :
    activeRat (compressedStep state x) = state.1.stepRat state.2 x := by
  rcases state with ⟨B, _ | _⟩ <;> simp [activeRat, hx]

/-- Appending a segment of length `x ≥ 1` steps the current bracket in the current direction by `x`
repeated mediants. -/
theorem evalCompressedRat_concat (xs : List ℕ) {x : ℕ} (hx : 1 ≤ x) :
    evalCompressedRat (xs ++ [x]) =
      (traverseCompressed xs).1.stepRat (traverseCompressed xs).2 x := by
  rw [evalCompressedRat_def, traverseCompressed_concat, activeRat_compressedStep _ hx]

/-- Exact numerator and denominator invariant of `traverseCompressed xs` on any valid compressed
path `xs`: oriented by the next direction `D`, the active endpoint has numerator `segNum xs` and
denominator `segDen xs`, while the opposite endpoint has numerator `prevSegNum xs` and denominator
`prevSegDen xs`. -/
theorem traverseCompressed_num_den {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) :
    match (traverseCompressed xs).2 with
    | .left =>
      (traverseCompressed xs).1.p' = segNum xs ∧
        (traverseCompressed xs).1.p = prevSegNum xs ∧
        (traverseCompressed xs).1.q' = segDen xs ∧
        (traverseCompressed xs).1.q = prevSegDen xs
    | .right =>
      (traverseCompressed xs).1.p = segNum xs ∧
        (traverseCompressed xs).1.p' = prevSegNum xs ∧
        (traverseCompressed xs).1.q = segDen xs ∧
        (traverseCompressed xs).1.q' = prevSegDen xs := by
  induction xs using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton init x ih =>
    have hinit : ∀ y ∈ init, 1 ≤ y := fun y hy ↦ hxs y (List.mem_append_left [x] hy)
    have hx : 1 ≤ x := hxs x (by simp)
    specialize ih hinit
    rw [traverseCompressed_concat, compressedStep_of_one_le _ hx,
      segNum_concat, prevSegNum_concat, segDen_concat, prevSegDen_concat]
    rcases hstate : traverseCompressed init with ⟨B, _ | _⟩
    · rw [hstate] at ih
      dsimp only at ih
      rcases ih with ⟨hp', hp, hq', hq⟩
      simp [hp', hp, hq', hq]
    · rw [hstate] at ih
      dsimp only at ih
      rcases ih with ⟨hp, hp', hq, hq'⟩
      simp [hp, hp', hq, hq']

/-- For any valid compressed path `xs`, `evalCompressedRat xs` equals `(segNum xs : ℚ) / segDen xs`.
-/
theorem evalCompressedRat_eq_segNum_div_segDen {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) :
    evalCompressedRat xs = (segNum xs : ℚ) / (segDen xs : ℚ) := by
  have hinv := traverseCompressed_num_den hxs
  rw [evalCompressedRat_def, activeRat_def]
  rcases hstate : traverseCompressed xs with ⟨B, _ | _⟩
  · rw [hstate] at hinv
    dsimp only at hinv
    rcases hinv with ⟨hp', _, hq', _⟩
    simp [SBBracket.rightRat_def, hp', hq']
  · rw [hstate] at hinv
    dsimp only at hinv
    rcases hinv with ⟨hp, _, hq, _⟩
    simp [SBBracket.leftRat_def, hp, hq]

/-- For any valid compressed path `xs`, the reduced numerator of `evalCompressedRat xs` is
`segNum xs`. -/
@[simp]
theorem evalCompressedRat_num {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) :
    (evalCompressedRat xs).num = segNum xs := by
  have hinv := traverseCompressed_num_den hxs
  rw [evalCompressedRat_def, activeRat_def]
  rcases hstate : traverseCompressed xs with ⟨B, _ | _⟩
  · rw [hstate] at hinv
    dsimp only at hinv
    rcases hinv with ⟨hp', _, _, _⟩
    simp [hp']
  · rw [hstate] at hinv
    dsimp only at hinv
    rcases hinv with ⟨hp, _, _, _⟩
    simp [hp]

/-- For any valid compressed path `xs`, the reduced denominator of `evalCompressedRat xs` is
`segDen xs` ($d_l$). -/
@[simp]
theorem evalCompressedRat_den {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) :
    (evalCompressedRat xs).den = segDen xs := by
  have hinv := traverseCompressed_num_den hxs
  rw [evalCompressedRat_def, activeRat_def]
  rcases hstate : traverseCompressed xs with ⟨B, _ | _⟩
  · rw [hstate] at hinv
    dsimp only at hinv
    rcases hinv with ⟨_, _, hq', _⟩
    simp [hq']
  · rw [hstate] at hinv
    dsimp only at hinv
    rcases hinv with ⟨_, _, hq, _⟩
    simp [hq]

/-- For any valid compressed path `xs`, `segNum xs` and `segDen xs` are coprime. -/
theorem coprime_segNum_segDen {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) :
    Nat.Coprime (segNum xs) (segDen xs) := by
  have hinv := traverseCompressed_num_den hxs
  rcases hstate : traverseCompressed xs with ⟨B, _ | _⟩
  · rw [hstate] at hinv
    rcases hinv with ⟨hp', _, hq', _⟩
    rw [← hp', ← hq']
    exact B.coprime_right
  · rw [hstate] at hinv
    rcases hinv with ⟨hp, _, hq, _⟩
    rw [← hp, ← hq]
    exact B.coprime_left

private theorem segDen_lt_cons {x₁ : ℕ} (hx₁ : 1 ≤ x₁) (rest : List ℕ) :
    segDen rest < segDen (x₁ :: rest) ∧ prevSegDen rest ≤ prevSegDen (x₁ :: rest) := by
  induction rest using List.reverseRecOn with
  | nil =>
    rw [segDen_nil, prevSegDen_nil, segDen_singleton, prevSegDen_singleton hx₁]
    exact ⟨by omega, hx₁⟩
  | append_singleton init y ih =>
    rcases ih with ⟨ih_d, ih_m⟩
    rw [← List.cons_append, segDen_concat, segDen_concat, prevSegDen_concat, prevSegDen_concat]
    refine ⟨Nat.add_lt_add_of_lt_of_le ih_d (Nat.mul_le_mul_left y ih_m),
      le_of_lt (Nat.add_lt_add_of_lt_of_le ih_d (Nat.mul_le_mul_left (y - 1) ih_m))⟩

/-- For any nonempty valid compressed path `xs`, `evalCompressedRat xs` lies strictly in `(0, 1)`.
-/
theorem evalCompressedRat_mem_Ioo {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) (hne : xs ≠ []) :
    0 < evalCompressedRat xs ∧ evalCompressedRat xs < 1 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x₁ rest =>
    have hx₁ : 1 ≤ x₁ := hxs x₁ List.mem_cons_self
    rw [evalCompressedRat_eq_segNum_div_segDen hxs, segNum_cons]
    have hnum_pos : (0 : ℚ) < (segDen rest : ℚ) := Nat.cast_pos.mpr (segDen_pos rest)
    have hden_gt : segDen rest < segDen (x₁ :: rest) := (segDen_lt_cons hx₁ rest).1
    have hden_pos : (0 : ℚ) < (segDen (x₁ :: rest) : ℚ) :=
      Nat.cast_pos.mpr (segDen_pos (x₁ :: rest))
    refine ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr ?_⟩
    exact_mod_cast hden_gt

/-! ### Section 3.1: Connection to Continued Fractions and Euler Continuants -/

private theorem prevSegDen_eq_continuant_aux (xs : List ℕ) (hxs : ∀ y ∈ xs, 1 ≤ y) :
    prevSegDen xs = GenContFract.continuant xs ∧
      ∀ x, 1 ≤ x → prevSegDen (xs ++ [x]) = GenContFract.continuant (xs ++ [x]) := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun x hx ↦ ?_⟩
    simp [prevSegDen_singleton hx]
  | append_singleton init y ih =>
    have hinit : ∀ z ∈ init, 1 ≤ z := fun z hz ↦ hxs z (List.mem_append_left [y] hz)
    have hy : 1 ≤ y := hxs y (by simp)
    rcases ih hinit with ⟨ih_init, ih_step⟩
    have hy_eq : prevSegDen (init ++ [y]) = GenContFract.continuant (init ++ [y]) :=
      ih_step y hy
    refine ⟨hy_eq, fun x hx ↦ ?_⟩
    rw [prevSegDen_concat, segDen_eq_add_prevSegDen init hy,
      show prevSegDen (init ++ [y]) + prevSegDen init + (x - 1) * prevSegDen (init ++ [y]) =
        prevSegDen (init ++ [y]) * x + prevSegDen init by
        zify [hx]
        ring,
      hy_eq, ih_init, List.append_assoc]
    exact (GenContFract.continuant_concat_two init y x).symm

/-- For any valid compressed path `xs`, the one-step-back denominator `prevSegDen xs` ($m_l$) equals
the Euler continuant `GenContFract.continuant xs`. -/
theorem prevSegDen_eq_continuant {xs : List ℕ} (hxs : ∀ y ∈ xs, 1 ≤ y) :
    prevSegDen xs = GenContFract.continuant xs :=
  (prevSegDen_eq_continuant_aux xs hxs).1

/-- For any valid compressed path `init ++ [x]` with `1 ≤ x`, the active denominator
`segDen (init ++ [x])` ($d_l$) equals the Euler continuant
`GenContFract.continuant (init ++ [x + 1])` with the final partial denominator incremented by `1`.
-/
theorem segDen_concat_eq_continuant {init : List ℕ} {x : ℕ}
    (hinit : ∀ y ∈ init, 1 ≤ y) (hx : 1 ≤ x) :
    segDen (init ++ [x]) = GenContFract.continuant (init ++ [x + 1]) := by
  have hxs1 : ∀ y ∈ init ++ [x + 1], 1 ≤ y := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hinit y hy
    · rw [List.mem_singleton.mp hy]
      omega
  rw [← prevSegDen_eq_continuant hxs1, prevSegDen_concat, Nat.add_sub_cancel, segDen_concat]

/-- For any valid compressed path `init ++ [x]` with `1 ≤ x`, the active numerator
`segNum (init ++ [x])` equals the zero-headed Euler continuant
`GenContFract.continuant (0 :: (init ++ [x + 1]))`. -/
theorem segNum_concat_eq_continuant {init : List ℕ} {x : ℕ}
    (hinit : ∀ y ∈ init, 1 ≤ y) (hx : 1 ≤ x) :
    segNum (init ++ [x]) = GenContFract.continuant (0 :: (init ++ [x + 1])) := by
  cases init with
  | nil =>
    change segNum (x :: []) = GenContFract.continuant [0, x + 1]
    simp
  | cons a rest =>
    have hrest : ∀ y ∈ rest, 1 ≤ y := fun y hy ↦ hinit y (List.mem_cons_of_mem a hy)
    rw [List.cons_append, List.cons_append, segNum_cons, segDen_concat_eq_continuant hrest hx,
      GenContFract.continuant_cons_cons, zero_mul, zero_add]

/-- **Continued fraction correspondence (Section 3.1)**: for any simple continued fraction
`[0; a₁, …, aₖ]` with partial denominators `cf = init ++ [a]` satisfying `aᵢ ≥ 1` and final partial
denominator `a ≥ 2`, the compressed Stern–Brocot path `init ++ [a - 1]` ($L^{a_1} R^{a_2} \cdots
D^{a_k - 1}$) evaluates to the terminal convergent of `[0; a₁, …, aₖ]`, with reduced numerator
`GenContFract.continuant (0 :: (init ++ [a]))` and reduced denominator
`GenContFract.continuant (init ++ [a])`. -/
theorem evalCompressedRat_eq_convs_ofSimpList {init : List ℕ} {a : ℕ}
    (hinit : ∀ y ∈ init, 1 ≤ y) (ha : 2 ≤ a) :
    evalCompressedRat (init ++ [a - 1]) =
        (GenContFract.ofSimpList (0 : ℚ) ((init ++ [a]).map Nat.cast)).convs
          (init.length + 1) ∧
      (evalCompressedRat (init ++ [a - 1])).num =
        (GenContFract.continuant (0 :: (init ++ [a])) : ℕ) ∧
      (evalCompressedRat (init ++ [a - 1])).den =
        GenContFract.continuant (init ++ [a]) := by
  have ha1 : 1 ≤ a - 1 := by omega
  have hsub : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
  have hvalid : ∀ y ∈ init ++ [a - 1], 1 ≤ y := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hinit y hy
    · rw [List.mem_singleton.mp hy]
      exact ha1
  have hnum : segNum (init ++ [a - 1]) = GenContFract.continuant (0 :: (init ++ [a])) := by
    rw [segNum_concat_eq_continuant hinit ha1, hsub]
  have hden : segDen (init ++ [a - 1]) = GenContFract.continuant (init ++ [a]) := by
    rw [segDen_concat_eq_continuant hinit ha1, hsub]
  refine ⟨?_, ?_, ?_⟩
  · have hlen : ((init ++ [a]).map (Nat.cast : ℕ → ℚ)).length = init.length + 1 := by simp
    rw [evalCompressedRat_eq_segNum_div_segDen hvalid, hnum, hden,
      GenContFract.conv_eq_num_div_den, ← hlen,
      GenContFract.nums_ofSimpList_length, GenContFract.dens_ofSimpList_length]
    have hmap0 :
        (0 : ℚ) :: List.map (Nat.cast : ℕ → ℚ) (init ++ [a]) =
          List.map (Nat.castRingHom ℚ) (0 :: (init ++ [a])) := by
      simp
    have hmap1 :
        List.map (Nat.cast : ℕ → ℚ) (init ++ [a]) =
          List.map (Nat.castRingHom ℚ) (init ++ [a]) := by
      simp
    rw [hmap0, hmap1, ← GenContFract.map_continuant (Nat.castRingHom ℚ) (0 :: (init ++ [a])),
      ← GenContFract.map_continuant (Nat.castRingHom ℚ) (init ++ [a])]
    rfl
  · rw [evalCompressedRat_num hvalid, hnum]
  · rw [evalCompressedRat_den hvalid, hden]

/-- Section 3.1 Example 1 (`algorithm.tex` line 83): $5 / 12 = [0; 2, 2, 2]$ corresponds to the
compressed Stern–Brocot path `[2, 2, 1]` ($L^2 R^2 L^1$) with denominator $d_3 = 12$. -/
theorem example_five_twelfths_cf :
    evalCompressedRat [2, 2, 1] = 5 / 12 ∧
      segDen [2, 2, 1] = 12 ∧
      (GenContFract.ofSimpList (0 : ℚ) [2, 2, 2]).convs 3 = 5 / 12 := by
  have hcf :=
    evalCompressedRat_eq_convs_ofSimpList (init := [2, 2]) (a := 2) (by decide) (by decide)
  have hd : segDen [2, 2, 1] = 12 := by
    simp [segDen, segDenPair, segStep]
  have hn : segNum [2, 2, 1] = 5 := by
    simp [segNum, segNumPair, segStep]
  have heval : evalCompressedRat [2, 2, 1] = 5 / 12 := by
    rw [evalCompressedRat_eq_segNum_div_segDen (by decide), hn, hd]
    norm_num
  refine ⟨heval, hd, ?_⟩
  simpa [heval] using hcf.1.symm

/-- Section 3.1 Example 2 (`algorithm.tex` lines 4, 83, 88): $9 / 14 = [0; 1, 1, 1, 4]$ corresponds
to the compressed Stern–Brocot path `[1, 1, 1, 3]` ($L^1 R^1 L^1 R^3$) with denominator $d_4 = 14$.
-/
theorem example_nine_fourteenths_cf :
    evalCompressedRat [1, 1, 1, 3] = 9 / 14 ∧
      segDen [1, 1, 1, 3] = 14 ∧
      (GenContFract.ofSimpList (0 : ℚ) [1, 1, 1, 4]).convs 4 = 9 / 14 := by
  have hcf :=
    evalCompressedRat_eq_convs_ofSimpList (init := [1, 1, 1]) (a := 4) (by decide) (by decide)
  have hd : segDen [1, 1, 1, 3] = 14 := by
    simp [segDen, segDenPair, segStep]
  have hn : segNum [1, 1, 1, 3] = 9 := by
    simp [segNum, segNumPair, segStep]
  have heval : evalCompressedRat [1, 1, 1, 3] = 9 / 14 := by
    rw [evalCompressedRat_eq_segNum_div_segDen (by decide), hn, hd]
    norm_num
  refine ⟨heval, hd, ?_⟩
  simpa [heval] using hcf.1.symm

/-! ### Canonical Bridge to `PaperLib.NumberTheory.SternBrocot.Tree` and `(0, 1)` Bijection -/

open PaperLib

/-- Top-down binary expansion of a compressed Stern–Brocot segment list `xs` starting in direction
`D`: each segment `x` expands to `x` copies of `false` (`left`) or `true` (`right`), alternating
direction after each segment. -/
def expandCompressedTopDown : List ℕ → Direction → List Bool
  | [], _ => []
  | x :: rest, D => List.replicate x (D == .right) ++ expandCompressedTopDown rest D.flip

@[simp, grind =]
theorem expandCompressedTopDown_nil (D : Direction) :
    expandCompressedTopDown [] D = [] := by
  rfl

@[simp, grind =]
theorem expandCompressedTopDown_cons (x : ℕ) (rest : List ℕ) (D : Direction) :
    expandCompressedTopDown (x :: rest) D =
      List.replicate x (D == .right) ++ expandCompressedTopDown rest D.flip := by
  rfl

/-- Snoc-ordered binary word in `PaperLib.NumberTheory.SternBrocot.Tree` corresponding to a
compressed path `xs`, obtained by reversing `expandCompressedTopDown xs .left`. -/
def expandCompressedWord (xs : List ℕ) : List Bool :=
  (expandCompressedTopDown xs .left).reverse

/-- Definitional formula for `expandCompressedWord`. -/
theorem expandCompressedWord_def (xs : List ℕ) :
    expandCompressedWord xs = (expandCompressedTopDown xs .left).reverse := by
  rfl

@[simp, grind =]
theorem expandCompressedWord_nil : expandCompressedWord [] = [] := by
  rfl

private theorem left_beq_right : (Direction.left == Direction.right) = false :=
  beq_eq_false_iff_ne.mpr (by decide)

private theorem right_beq_right : (Direction.right == Direction.right) = true :=
  beq_self_eq_true _

private def dirAfter (D : Direction) (xs : List ℕ) : Direction :=
  xs.foldl (fun d _ ↦ d.flip) D

private theorem traverseCompressed_snd_eq_dirAfter (xs : List ℕ) :
    (traverseCompressed xs).2 = dirAfter .left xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton init x ih =>
    rw [traverseCompressed_concat, compressedStep_def]
    simp [dirAfter, ih]

private theorem expandCompressedTopDown_concat (xs : List ℕ) (x : ℕ) (D : Direction) :
    expandCompressedTopDown (xs ++ [x]) D =
      expandCompressedTopDown xs D ++ List.replicate x (dirAfter D xs == .right) := by
  induction xs generalizing D with
  | nil => simp [dirAfter]
  | cons y rest ih =>
    simp only [List.cons_append, expandCompressedTopDown_cons, ih D.flip, List.append_assoc]
    rfl

/-- Appending a segment `x` prepends `x` copies of `(traverseCompressed xs).2 == .right` to the
snoc-ordered Stern–Brocot binary word `expandCompressedWord xs`. -/
theorem expandCompressedWord_concat (xs : List ℕ) (x : ℕ) :
    expandCompressedWord (xs ++ [x]) =
      List.replicate x ((traverseCompressed xs).2 == .right) ++ expandCompressedWord xs := by
  rw [expandCompressedWord_def, expandCompressedTopDown_concat, List.reverse_append,
    List.reverse_replicate, ← expandCompressedWord_def, traverseCompressed_snd_eq_dirAfter]

private theorem sternBrocotInterval_replicate_false (k : ℕ) (w : List Bool) (B : SBBracket)
    (h : Int.sternBrocotInterval w = B.toFareyInterval) :
    Int.sternBrocotInterval (List.replicate k false ++ w) =
      (((B.p : ℤ), (B.q : ℤ)), ((B.stepNum .left k : ℤ), (B.stepDen .left k : ℤ))) := by
  induction k with
  | zero =>
    simpa [SBBracket.toFareyInterval_def] using h
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Int.sternBrocotInterval_cons,
      ite_eq_right Bool.false_ne_true, ih, Int.fareyLeftSubinterval_def]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [Int.fareyMediant_fst, SBBracket.stepNum_left, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one]
      ring
    · simp only [Int.fareyMediant_snd, SBBracket.stepDen_left, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one]
      ring

private theorem sternBrocotInterval_replicate_true (k : ℕ) (w : List Bool) (B : SBBracket)
    (h : Int.sternBrocotInterval w = B.toFareyInterval) :
    Int.sternBrocotInterval (List.replicate k true ++ w) =
      (((B.stepNum .right k : ℤ), (B.stepDen .right k : ℤ)), ((B.p' : ℤ), (B.q' : ℤ))) := by
  induction k with
  | zero =>
    simpa [SBBracket.toFareyInterval_def] using h
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Int.sternBrocotInterval_cons,
      ite_eq_left rfl, ih, Int.fareyRightSubinterval_def]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · simp only [Int.fareyMediant_fst, SBBracket.stepNum_right, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one]
      ring
    · simp only [Int.fareyMediant_snd, SBBracket.stepDen_right, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one]
      ring

/-- Exact Farey-interval bridge between `traverseCompressed` and `Int.sternBrocotInterval`: for
every valid compressed path `xs`, prepending the next-direction bit `(traverseCompressed xs).2 ==
.right` to `expandCompressedWord xs` yields the exact Farey interval of `(traverseCompressed xs).1`.
-/
theorem sternBrocotInterval_expandCompressedWord {xs : List ℕ}
    (hxs : ValidCompressedPath xs) :
    Int.sternBrocotInterval
        (((traverseCompressed xs).2 == .right) :: expandCompressedWord xs) =
      (traverseCompressed xs).1.toFareyInterval := by
  induction xs using List.reverseRecOn with
  | nil =>
    simp only [traverseCompressed_nil, expandCompressedWord_nil, left_beq_right,
      Int.sternBrocotInterval_cons, Bool.false_eq_true, ↓reduceIte,
      SBBracket.toFareyInterval_unit]
    rw [show Int.sternBrocotInterval [] = Int.posRatFareyInterval from rfl,
      Int.posRatFareyInterval_def]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
      simp [Int.fareyLeftSubinterval_def, Int.fareyMediant_fst, Int.fareyMediant_snd]
  | append_singleton init x ih =>
    have hxs' : ∀ y ∈ init ++ [x], 1 ≤ y := validCompressedPath_iff.mp hxs
    have hinit : ValidCompressedPath init :=
      validCompressedPath_iff.mpr fun y hy ↦ hxs' y (List.mem_append_left [x] hy)
    have hx : 1 ≤ x := hxs' x (by simp)
    specialize ih hinit
    rw [traverseCompressed_concat, compressedStep_of_one_le _ hx, expandCompressedWord_concat]
    rcases hstate : traverseCompressed init with ⟨B, _ | _⟩
    · rw [hstate] at ih
      dsimp only at ih ⊢
      simp only [Direction.flip_left, left_beq_right, right_beq_right] at ih ⊢
      have hrep :
          List.replicate x false ++ expandCompressedWord init =
            List.replicate (x - 1) false ++ (false :: expandCompressedWord init) := by
        conv_lhs => rw [← Nat.sub_add_cancel hx, List.replicate_succ']
        simp [List.append_assoc]
      rw [hrep, Int.sternBrocotInterval_cons, ite_eq_left rfl,
        sternBrocotInterval_replicate_false (x - 1) (false :: expandCompressedWord init) B ih,
        Int.fareyRightSubinterval_def, SBBracket.toFareyInterval_def]
      simp only [SBBracket.advanceSegment_left_p, SBBracket.advanceSegment_left_q,
        SBBracket.advanceSegment_left_p', SBBracket.advanceSegment_left_q']
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · simp only [Int.fareyMediant_fst, SBBracket.stepNum_left]
        zify [hx]
        ring
      · simp only [Int.fareyMediant_snd, SBBracket.stepDen_left]
        zify [hx]
        ring
    · rw [hstate] at ih
      dsimp only at ih ⊢
      simp only [Direction.flip_right, left_beq_right, right_beq_right] at ih ⊢
      have hrep :
          List.replicate x true ++ expandCompressedWord init =
            List.replicate (x - 1) true ++ (true :: expandCompressedWord init) := by
        conv_lhs => rw [← Nat.sub_add_cancel hx, List.replicate_succ']
        simp [List.append_assoc]
      rw [hrep, Int.sternBrocotInterval_cons, ite_eq_right Bool.false_ne_true,
        sternBrocotInterval_replicate_true (x - 1) (true :: expandCompressedWord init) B ih,
        Int.fareyLeftSubinterval_def, SBBracket.toFareyInterval_def]
      simp only [SBBracket.advanceSegment_right_p, SBBracket.advanceSegment_right_q,
        SBBracket.advanceSegment_right_p', SBBracket.advanceSegment_right_q']
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp only [Int.fareyMediant_fst, SBBracket.stepNum_right]
        zify [hx]
        ring
      · simp only [Int.fareyMediant_snd, SBBracket.stepDen_right]
        zify [hx]
        ring

/-- For every valid compressed path `xs`, `evalCompressedRat xs` coincides with the canonical
Stern–Brocot value `Rat.sternBrocotVal (expandCompressedWord xs)`. -/
theorem evalCompressedRat_eq_sternBrocotVal {xs : List ℕ} (hxs : ValidCompressedPath xs) :
    evalCompressedRat xs = (Rat.sternBrocotVal (expandCompressedWord xs) : ℚ) := by
  have h := sternBrocotInterval_expandCompressedWord hxs
  rw [evalCompressedRat_def, activeRat_def, Rat.coe_sternBrocotVal, Int.sternBrocotPair_def]
  rcases hstate : traverseCompressed xs with ⟨B, _ | _⟩
  · rw [hstate] at h
    dsimp only at h ⊢
    rw [left_beq_right, Int.sternBrocotInterval_cons, ite_eq_right Bool.false_ne_true] at h
    have hpair := congrArg Prod.snd h
    simp only [Int.fareyLeftSubinterval_snd, SBBracket.toFareyInterval_snd] at hpair
    rw [hpair, Int.pairToRat_mk, SBBracket.rightRat_def]
    simp
  · rw [hstate] at h
    dsimp only at h ⊢
    rw [right_beq_right, Int.sternBrocotInterval_cons, ite_eq_left rfl] at h
    have hpair := congrArg Prod.fst h
    simp only [Int.fareyRightSubinterval_fst, SBBracket.toFareyInterval_fst] at hpair
    rw [hpair, Int.pairToRat_mk, SBBracket.leftRat_def]
    simp

private def compressTopDownAux (D : Direction) (acc : ℕ) : List Bool → List ℕ
  | [] => [acc]
  | c :: rest =>
    if c == (D == .right) then compressTopDownAux D (acc + 1) rest
    else acc :: compressTopDownAux D.flip 1 rest

/-- Run-length encoding of a top-down Stern–Brocot binary word `u` starting from direction `D`. -/
def compressTopDown : List Bool → Direction → List ℕ
  | [], _ => []
  | c :: rest, D =>
    if c == (D == .right) then compressTopDownAux D 1 rest
    else compressTopDownAux D.flip 1 rest

/-- Run-length encoding of a snoc-ordered Stern–Brocot binary word `w` into a compressed segment
list `xs`. -/
def compressBoolWord (w : List Bool) : List ℕ :=
  compressTopDown w.reverse .left

/-- Definitional formula for `compressBoolWord`. -/
theorem compressBoolWord_def (w : List Bool) :
    compressBoolWord w = compressTopDown w.reverse .left := by
  rfl

private theorem validCompressedPath_compressTopDownAux (u : List Bool) (D : Direction)
    {acc : ℕ} (hacc : 1 ≤ acc) :
    ValidCompressedPath (compressTopDownAux D acc u) ∧ compressTopDownAux D acc u ≠ [] := by
  induction u generalizing D acc with
  | nil =>
    refine ⟨?_, List.cons_ne_nil _ _⟩
    simp [compressTopDownAux, hacc]
  | cons c rest ih =>
    simp only [compressTopDownAux]
    split_ifs
    · exact ih D (by omega)
    · rcases ih D.flip le_rfl with ⟨hval, _⟩
      refine ⟨?_, List.cons_ne_nil _ _⟩
      rw [validCompressedPath_iff] at hval ⊢
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hacc
      · exact hval y hy

private theorem expandCompressedTopDown_compressTopDownAux (u : List Bool) (D : Direction)
    (acc : ℕ) :
    expandCompressedTopDown (compressTopDownAux D acc u) D =
      List.replicate acc (D == .right) ++ u := by
  induction u generalizing D acc with
  | nil =>
    simp [compressTopDownAux]
  | cons c rest ih =>
    simp only [compressTopDownAux]
    split_ifs with hc
    · rw [ih D (acc + 1), List.replicate_succ', List.append_assoc, List.singleton_append]
      have hce : c = (D == .right) := beq_iff_eq.mp hc
      rw [hce]
    · rw [expandCompressedTopDown_cons, ih D.flip 1, List.replicate_one, List.singleton_append]
      have hce : c = (D.flip == .right) := by
        cases D <;> cases c <;> simp_all [left_beq_right]
      rw [hce]

private theorem compressTopDownAux_replicate_append (k : ℕ) (D : Direction) (acc : ℕ)
    (u : List Bool) :
    compressTopDownAux D acc (List.replicate k (D == .right) ++ u) =
      compressTopDownAux D (acc + k) u := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [compressTopDownAux, beq_self_eq_true, ↓reduceIte, ih (acc + 1)]
    congr 1
    omega

private theorem compressTopDownAux_expandCompressedTopDown (xs : List ℕ) (D : Direction)
    (acc : ℕ) (hxs : ValidCompressedPath xs) :
    compressTopDownAux D acc (expandCompressedTopDown xs D.flip) = acc :: xs := by
  induction xs generalizing D acc with
  | nil =>
    simp [compressTopDownAux]
  | cons x rest ih =>
    have hxs' : ∀ y ∈ x :: rest, 1 ≤ y := validCompressedPath_iff.mp hxs
    have hx : 1 ≤ x := hxs' x List.mem_cons_self
    have hrest : ValidCompressedPath rest :=
      validCompressedPath_iff.mpr fun y hy ↦ hxs' y (List.mem_cons_of_mem x hy)
    conv_lhs =>
      rw [expandCompressedTopDown_cons, ← Nat.sub_add_cancel hx, List.replicate_succ,
        List.cons_append]
    have hne : ((D.flip == .right) == (D == .right)) = false := by
      cases D <;> simp [left_beq_right]
    simp only [compressTopDownAux, hne, Bool.false_eq_true, ↓reduceIte,
      compressTopDownAux_replicate_append]
    rw [show 1 + (x - 1) = x by omega]
    rw [ih D.flip x hrest]

private theorem compressTopDown_expandCompressedTopDown (xs : List ℕ) (D : Direction)
    (hxs : ValidCompressedPath xs) :
    compressTopDown (expandCompressedTopDown xs D) D = xs := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    have hxs' : ∀ y ∈ x :: rest, 1 ≤ y := validCompressedPath_iff.mp hxs
    have hx : 1 ≤ x := hxs' x List.mem_cons_self
    have hrest : ValidCompressedPath rest :=
      validCompressedPath_iff.mpr fun y hy ↦ hxs' y (List.mem_cons_of_mem x hy)
    conv_lhs =>
      rw [expandCompressedTopDown_cons, ← Nat.sub_add_cancel hx, List.replicate_succ,
        List.cons_append]
    simp only [compressTopDown, beq_self_eq_true, ↓reduceIte,
      compressTopDownAux_replicate_append]
    rw [show 1 + (x - 1) = x by omega]
    exact compressTopDownAux_expandCompressedTopDown rest D x hrest

/-- Every Stern–Brocot word ending with `false` (i.e. lying in `(0, 1)`) compresses to a valid
compressed path. -/
theorem validCompressedPath_compressBoolWord {w : List Bool} (hw : w.getLast? = some false) :
    ValidCompressedPath (compressBoolWord w) := by
  rw [← List.head?_reverse] at hw
  cases hrev : w.reverse with
  | nil => simp [hrev] at hw
  | cons c rest =>
    rw [hrev] at hw
    have hc : c = false := Option.some.inj hw
    subst hc
    rw [compressBoolWord_def, hrev]
    simp only [compressTopDown, left_beq_right, beq_self_eq_true, ↓reduceIte]
    exact (validCompressedPath_compressTopDownAux rest .left le_rfl).1

/-- Every Stern–Brocot word ending with `false` compresses to a nonempty path. -/
theorem compressBoolWord_ne_nil {w : List Bool} (hw : w.getLast? = some false) :
    compressBoolWord w ≠ [] := by
  rw [← List.head?_reverse] at hw
  cases hrev : w.reverse with
  | nil => simp [hrev] at hw
  | cons c rest =>
    rw [hrev] at hw
    have hc : c = false := Option.some.inj hw
    subst hc
    rw [compressBoolWord_def, hrev]
    simp only [compressTopDown, left_beq_right, beq_self_eq_true, ↓reduceIte]
    exact (validCompressedPath_compressTopDownAux rest .left le_rfl).2

/-- Expanding the run-length encoding of any Stern–Brocot word ending with `false` recovers the
original word. -/
theorem expandCompressedWord_compressBoolWord {w : List Bool} (hw : w.getLast? = some false) :
    expandCompressedWord (compressBoolWord w) = w := by
  rw [← List.head?_reverse] at hw
  cases hrev : w.reverse with
  | nil => simp [hrev] at hw
  | cons c rest =>
    rw [hrev] at hw
    have hc : c = false := Option.some.inj hw
    subst hc
    rw [expandCompressedWord_def, compressBoolWord_def, hrev]
    simp only [compressTopDown, left_beq_right, beq_self_eq_true, ↓reduceIte]
    rw [expandCompressedTopDown_compressTopDownAux]
    simp [left_beq_right, ← hrev]

/-- Run-length encoding the expansion of any valid compressed path recovers the original path. -/
theorem compressBoolWord_expandCompressedWord {xs : List ℕ} (hxs : ValidCompressedPath xs) :
    compressBoolWord (expandCompressedWord xs) = xs := by
  rw [compressBoolWord_def, expandCompressedWord_def, List.reverse_reverse]
  exact compressTopDown_expandCompressedTopDown xs .left hxs

/-- The expanded Stern–Brocot word of any nonempty valid compressed path ends with `false`. -/
theorem getLast?_expandCompressedWord {xs : List ℕ} (hxs : ValidCompressedPath xs)
    (hne : xs ≠ []) :
    (expandCompressedWord xs).getLast? = some false := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
    have hx : 1 ≤ x := (validCompressedPath_iff.mp hxs) x List.mem_cons_self
    rw [← List.head?_reverse, expandCompressedWord_def, List.reverse_reverse,
      expandCompressedTopDown_cons]
    conv_lhs => rw [← Nat.sub_add_cancel hx, List.replicate_succ, List.cons_append]
    simp [left_beq_right]

/-- A Stern–Brocot word `w` evaluates to a rational strictly less than `1` if and only if its
initial step (the last element in snoc order) is `false`. -/
theorem sternBrocotVal_lt_one_iff (w : List Bool) :
    (Rat.sternBrocotVal w : ℚ) < 1 ↔ w.getLast? = some false := by
  have hnil : (Rat.sternBrocotVal [] : ℚ) = 1 := by
    rw [Rat.coe_sternBrocotVal, Int.sternBrocotPair_def,
      show Int.sternBrocotInterval [] = Int.posRatFareyInterval from rfl,
      Int.posRatFareyInterval_def,
      show Int.fareyMediant (0, 1) (1, 0) =
        ((Int.fareyMediant (0, 1) (1, 0)).1, (Int.fareyMediant (0, 1) (1, 0)).2) from rfl,
      Int.fareyMediant_fst, Int.fareyMediant_snd, Int.pairToRat_mk]
    norm_num
  rcases w.eq_nil_or_concat with rfl | ⟨p, b, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    cases b
    · simp only [List.getLast?_singleton, iff_true]
      have h : Rat.sternBrocotVal (p ++ [false]) < Rat.sternBrocotVal [] :=
        Rat.sternBrocotVal_append_false_lt p []
      simpa [hnil] using Subtype.coe_lt_coe.mpr h
    · simp only [List.getLast?_singleton, Option.some.injEq, Bool.true_eq_false, iff_false]
      have h : Rat.sternBrocotVal [] < Rat.sternBrocotVal (p ++ [true]) :=
        Rat.lt_sternBrocotVal_append_true p []
      exact not_lt_of_gt (by simpa [hnil] using Subtype.coe_lt_coe.mpr h)

/-- **Section 2 & 3.0 Injectivity**: distinct nonempty valid compressed paths represent distinct
rational numbers in `(0, 1)`. -/
theorem evalCompressedRat_injective :
    Function.Injective
      (fun x : {xs : List ℕ // ValidCompressedPath xs ∧ xs ≠ []} ↦ evalCompressedRat x.1) := by
  intro x y hxy
  have hval :
      Rat.sternBrocotVal (expandCompressedWord x.1) =
        Rat.sternBrocotVal (expandCompressedWord y.1) := by
    apply Subtype.ext
    rw [← evalCompressedRat_eq_sternBrocotVal x.2.1, ← evalCompressedRat_eq_sternBrocotVal y.2.1]
    exact hxy
  have hword : expandCompressedWord x.1 = expandCompressedWord y.1 :=
    Rat.sternBrocotVal_injective hval
  apply Subtype.ext
  rw [← compressBoolWord_expandCompressedWord x.2.1, ← compressBoolWord_expandCompressedWord y.2.1,
    hword]

/-- The unique compressed Stern–Brocot path representing a rational number `α ∈ (0, 1)`, obtained by
run-length encoding `Rat.sternBrocotEquiv.symm ⟨α, h0⟩`. -/
noncomputable def compressedPathOfRat (α : ℚ) (h0 : 0 < α) (_h1 : α < 1) : List ℕ :=
  compressBoolWord (Rat.sternBrocotEquiv.symm ⟨α, h0⟩)

/-- Definitional formula for `compressedPathOfRat`. -/
theorem compressedPathOfRat_def (α : ℚ) (h0 : 0 < α) (h1 : α < 1) :
    compressedPathOfRat α h0 h1 = compressBoolWord (Rat.sternBrocotEquiv.symm ⟨α, h0⟩) := by
  rfl

private theorem getLast?_sternBrocotEquiv_symm {α : ℚ} (h0 : 0 < α) (h1 : α < 1) :
    (Rat.sternBrocotEquiv.symm ⟨α, h0⟩).getLast? = some false := by
  rw [← sternBrocotVal_lt_one_iff]
  change (Rat.sternBrocotEquiv (Rat.sternBrocotEquiv.symm ⟨α, h0⟩) : ℚ) < 1
  rw [Equiv.apply_symm_apply]
  exact h1

/-- `compressedPathOfRat α h0 h1` is always a valid compressed path. -/
theorem validCompressedPath_compressedPathOfRat {α : ℚ} (h0 : 0 < α) (h1 : α < 1) :
    ValidCompressedPath (compressedPathOfRat α h0 h1) :=
  validCompressedPath_compressBoolWord (getLast?_sternBrocotEquiv_symm h0 h1)

/-- `compressedPathOfRat α h0 h1` is always nonempty. -/
theorem compressedPathOfRat_ne_nil {α : ℚ} (h0 : 0 < α) (h1 : α < 1) :
    compressedPathOfRat α h0 h1 ≠ [] :=
  compressBoolWord_ne_nil (getLast?_sternBrocotEquiv_symm h0 h1)

/-- Evaluating `compressedPathOfRat α h0 h1` recovers `α`. -/
@[simp, grind =]
theorem evalCompressedRat_compressedPathOfRat {α : ℚ} (h0 : 0 < α) (h1 : α < 1) :
    evalCompressedRat (compressedPathOfRat α h0 h1) = α := by
  rw [evalCompressedRat_eq_sternBrocotVal (validCompressedPath_compressedPathOfRat h0 h1),
    compressedPathOfRat_def,
    expandCompressedWord_compressBoolWord (getLast?_sternBrocotEquiv_symm h0 h1)]
  exact congrArg Subtype.val (Rat.sternBrocotEquiv.apply_symm_apply ⟨α, h0⟩)

/-- The compressed path denominator `segDen (compressedPathOfRat α h0 h1)` equals `α.den`. -/
@[simp, grind =]
theorem segDen_compressedPathOfRat {α : ℚ} (h0 : 0 < α) (h1 : α < 1) :
    segDen (compressedPathOfRat α h0 h1) = α.den := by
  rw [← evalCompressedRat_den (validCompressedPath_iff.mp
    (validCompressedPath_compressedPathOfRat h0 h1)),
    evalCompressedRat_compressedPathOfRat h0 h1]

/-- Taking `compressedPathOfRat` of `evalCompressedRat xs` recovers any nonempty valid compressed
path `xs`. -/
theorem compressedPathOfRat_evalCompressedRat {xs : List ℕ} (hxs : ValidCompressedPath xs)
    (hne : xs ≠ []) :
    compressedPathOfRat (evalCompressedRat xs)
      (evalCompressedRat_mem_Ioo (validCompressedPath_iff.mp hxs) hne).1
      (evalCompressedRat_mem_Ioo (validCompressedPath_iff.mp hxs) hne).2 = xs := by
  rw [compressedPathOfRat_def]
  have hsub :
      (⟨evalCompressedRat xs,
        (evalCompressedRat_mem_Ioo (validCompressedPath_iff.mp hxs) hne).1⟩ : {q : ℚ // 0 < q}) =
        Rat.sternBrocotVal (expandCompressedWord xs) :=
    Subtype.ext (evalCompressedRat_eq_sternBrocotVal hxs)
  rw [hsub]
  change compressBoolWord (Rat.sternBrocotEquiv.symm (Rat.sternBrocotEquiv _)) = xs
  rw [Equiv.symm_apply_apply, compressBoolWord_expandCompressedWord hxs]

/-- **Section 2 & Section 3.0 Unique Compressed Representation Theorem**: every rational number
`α ∈ (0, 1)` is represented by a unique nonempty valid compressed Stern–Brocot path `xs`. -/
theorem existsUnique_compressedPath_of_mem_Ioo {α : ℚ} (h0 : 0 < α) (h1 : α < 1) :
    ∃! xs : List ℕ, ValidCompressedPath xs ∧ xs ≠ [] ∧ evalCompressedRat xs = α := by
  refine ⟨compressedPathOfRat α h0 h1,
    ⟨validCompressedPath_compressedPathOfRat h0 h1, compressedPathOfRat_ne_nil h0 h1,
      evalCompressedRat_compressedPathOfRat h0 h1⟩, ?_⟩
  rintro ys ⟨hys, hyne, hyval⟩
  have hinj := evalCompressedRat_injective
    (a₁ := ⟨ys, hys, hyne⟩)
    (a₂ := ⟨compressedPathOfRat α h0 h1, validCompressedPath_compressedPathOfRat h0 h1,
      compressedPathOfRat_ne_nil h0 h1⟩)
    (by dsimp only; rw [hyval, evalCompressedRat_compressedPathOfRat h0 h1])
  exact congrArg Subtype.val hinj

/-- Canonical equivalence between nonempty valid compressed Stern–Brocot paths and rational numbers
in `(0, 1)`. -/
noncomputable def compressedPathEquiv :
    {xs : List ℕ // ValidCompressedPath xs ∧ xs ≠ []} ≃ {α : ℚ // 0 < α ∧ α < 1} where
  toFun x := ⟨evalCompressedRat x.1, evalCompressedRat_mem_Ioo (validCompressedPath_iff.mp x.2.1)
    x.2.2⟩
  invFun α :=
    ⟨compressedPathOfRat α.1 α.2.1 α.2.2,
      validCompressedPath_compressedPathOfRat α.2.1 α.2.2,
      compressedPathOfRat_ne_nil α.2.1 α.2.2⟩
  left_inv x := Subtype.ext (compressedPathOfRat_evalCompressedRat x.2.1 x.2.2)
  right_inv α := Subtype.ext (evalCompressedRat_compressedPathOfRat α.2.1 α.2.2)

/-- Forward evaluation of `compressedPathEquiv`. -/
@[simp, grind =]
theorem compressedPathEquiv_apply (x : {xs : List ℕ // ValidCompressedPath xs ∧ xs ≠ []}) :
    (compressedPathEquiv x : ℚ) = evalCompressedRat x.1 := by
  rfl

/-- Inverse evaluation of `compressedPathEquiv`. -/
@[simp, grind =]
theorem compressedPathEquiv_symm_apply (α : {α : ℚ // 0 < α ∧ α < 1}) :
    (compressedPathEquiv.symm α : List ℕ) = compressedPathOfRat α.1 α.2.1 α.2.2 := by
  rfl

end Papers.arxiv_2512_18036
