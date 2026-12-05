module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameter Regimes and Sobolev Exponent Transformations

This module defines the Hölder conjugate exponent `conjExp`, the parameter assumptions
`(A1)`–`(A17)`, `(B1)`–`(B10)`, `(A1)'`–`(A17)'`, and `(B1)'`–`(B10)'` of Dong–Zhang
proves their exact transformation under the 3D Sobolev conjugate relation `1 / r = 1 / λ - 1 / 3`,
and provides concrete joint-inhabitation witnesses inside the standing parameter intervals.

## Main declarations

* `Papers.«arxiv-2504.17285».conjExp`: Hölder conjugate exponent `p' = p / (p - 1)`.
* `Papers.«arxiv-2504.17285».IsRegimeA1` – `Papers.«arxiv-2504.17285».IsRegimeA17`,
  `Papers.«arxiv-2504.17285».IsRegimeA1To9`, `Papers.«arxiv-2504.17285».IsRegimeA10To17`:
  parameter assumptions `(A1)`–`(A17)` for `θ - \overline{θ}_R`.
* `Papers.«arxiv-2504.17285».IsRegimeB1` – `Papers.«arxiv-2504.17285».IsRegimeB10`,
  `Papers.«arxiv-2504.17285».IsRegimeB`: parameter assumptions `(B1)`–`(B10)`.
* `Papers.«arxiv-2504.17285».IsRegimeAPrime1` – `Papers.«arxiv-2504.17285».IsRegimeAPrime17`,
  `Papers.«arxiv-2504.17285».IsRegimeAPrime1To9`,
  `Papers.«arxiv-2504.17285».IsRegimeAPrime10To17`: parameter assumptions `(A1)'`–`(A17)'` for `∇θ`.
* `Papers.«arxiv-2504.17285».IsRegimeBPrime1` – `Papers.«arxiv-2504.17285».IsRegimeBPrime10`,
  `Papers.«arxiv-2504.17285».IsRegimeBPrime`: parameter assumptions `(B1)'`–`(B10)'`.
* `Papers.«arxiv-2504.17285».IsRegimeAPrime1To9.to_isRegimeA1To9`,
  `Papers.«arxiv-2504.17285».IsRegimeAPrime10To17.to_isRegimeA10To17`: Sobolev exponent
  correspondence `1 / r = 1 / λ - 1 / 3`.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 2, assumptions
  `(A1)`–`(A17)`, `(B1)`–`(B10)`, `(A1)'`–`(A17)'`, `(B1)'`–`(B10)'`, and Sobolev exponent
  transformation (lines 250–354).

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_17285

/-! ## Parameter regimes `(A1)`–`(A17)`, `(B1)`–`(B10)`, `(A1)'`–`(A17)'`, `(B1)'`–`(B10)'` -/

/-- Hölder conjugate exponent `p' = p / (p - 1)`. -/
def conjExp (p : ℝ) : ℝ :=
  p / (p - 1)

/-- Definition unfolding lemma for `conjExp`. -/
theorem conjExp_def (p : ℝ) : conjExp p = p / (p - 1) :=
  rfl

/-- Parameter assumption `(A1)` of Section 2. -/
def IsRegimeA1 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ r ∈ Set.Ico (1 : ℝ) 2 ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧
    (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1
/-- Parameter assumption `(A2)` of Section 2. -/
def IsRegimeA2 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ r ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)
/-- Parameter assumption `(A3)` of Section 2. -/
def IsRegimeA3 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ r ∈ Set.Icc (2 * conjExp p) 6 ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + 2 * γ ≤ 3 / p + 6 / r - 2 ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)
/-- Parameter assumption `(A4)` of Section 2. -/
def IsRegimeA4 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ r ∈ Set.Ico (1 : ℝ) 2 ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)
/-- Parameter assumption `(A5)` of Section 2. -/
def IsRegimeA5 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    r ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ β + γ < 3 / q + 3 / r - 2
/-- Parameter assumption `(A6)` of Section 2. -/
def IsRegimeA6 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    r ∈ Set.Icc (2 * conjExp p) 6 ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + 2 * γ ≤ 3 / p + 6 / r - 2 ∧ β + γ < 3 / q + 3 / r - 2
/-- Parameter assumption `(A7)` of Section 2. -/
def IsRegimeA7 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧ r ∈ Set.Ico (1 : ℝ) 2 ∧
    α + 2 * β ≤ 3 / p + 6 / q - 2 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)
/-- Parameter assumption `(A8)` of Section 2. -/
def IsRegimeA8 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    r ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ α + 2 * β ≤ 3 / p + 6 / q - 2 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ β + γ < 3 / q + 3 / r - 2
/-- Parameter assumption `(A9)` of Section 2. -/
def IsRegimeA9 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧ r ∈ Set.Icc (2 * conjExp p) 6 ∧
    α + 2 * β ≤ 3 / p + 6 / q - 2 ∧ α + 2 * γ ≤ 3 / p + 6 / r - 2 ∧ β + γ < 3 / q + 3 / r - 2
/-- Disjunction of parameter assumptions `(A1)` through `(A9)`. -/
def IsRegimeA1To9 (p q r α β γ : ℝ) : Prop :=
  IsRegimeA1 p q r α β γ ∨ IsRegimeA2 p q r α β γ ∨ IsRegimeA3 p q r α β γ ∨
    IsRegimeA4 p q r α β γ ∨ IsRegimeA5 p q r α β γ ∨ IsRegimeA6 p q r α β γ ∨
    IsRegimeA7 p q r α β γ ∨ IsRegimeA8 p q r α β γ ∨ IsRegimeA9 p q r α β γ

/-- Parameter assumption `(A10)` of Section 2. -/
def IsRegimeA10 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ r ∈ Set.Ico (1 : ℝ) 2 ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧
    (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1
/-- Parameter assumption `(A11)` of Section 2. -/
def IsRegimeA11 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ r ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)
/-- Parameter assumption `(A12)` of Section 2. -/
def IsRegimeA12 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ r ∈ Set.Icc (2 * conjExp p) 6 ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + 2 * γ < 3 / p + 6 / r - 2 ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)
/-- Parameter assumption `(A13)` of Section 2. -/
def IsRegimeA13 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ r ∈ Set.Ico (1 : ℝ) 2 ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)
/-- Parameter assumption `(A14)` of Section 2. -/
def IsRegimeA14 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    r ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ β + γ < 3 / q + 3 / r - 2
/-- Parameter assumption `(A15)` of Section 2. -/
def IsRegimeA15 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    r ∈ Set.Icc (2 * conjExp p) 6 ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + 2 * γ < 3 / p + 6 / r - 2 ∧ β + γ < 3 / q + 3 / r - 2
/-- Parameter assumption `(A16)` of Section 2. -/
def IsRegimeA16 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧ r ∈ Set.Ico (1 : ℝ) 2 ∧
    α + 2 * β < 3 / p + 6 / q - 2 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)
/-- Parameter assumption `(A17)` of Section 2. -/
def IsRegimeA17 (p q r α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    r ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ α + 2 * β < 3 / p + 6 / q - 2 ∧
    α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧ β + γ < 3 / q + 3 / r - 2
/-- Disjunction of parameter assumptions `(A10)` through `(A17)`. -/
def IsRegimeA10To17 (p q r α β γ : ℝ) : Prop :=
  IsRegimeA10 p q r α β γ ∨ IsRegimeA11 p q r α β γ ∨ IsRegimeA12 p q r α β γ ∨
    IsRegimeA13 p q r α β γ ∨ IsRegimeA14 p q r α β γ ∨ IsRegimeA15 p q r α β γ ∨
    IsRegimeA16 p q r α β γ ∨ IsRegimeA17 p q r α β γ

/-- Parameter assumption `(B1)` of Section 2. -/
def IsRegimeB1 (p q r : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) (2 * conjExp p) ∧
    r ∈ Set.Ico (1 : ℝ) (2 * conjExp p)
/-- Parameter assumption `(B2)` of Section 2. -/
def IsRegimeB2 (p q r : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ r ∈ Set.Icc (1 : ℝ) 6
/-- Parameter assumption `(B3)` of Section 2. -/
def IsRegimeB3 (p q r : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Icc (1 : ℝ) 6 ∧ r ∈ Set.Ico (1 : ℝ) 2
/-- Parameter assumption `(B4)` of Section 2. -/
def IsRegimeB4 (p q r : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ r ∈ Set.Icc (2 * conjExp p) 6 ∧
    1 / p + 2 / r ≥ 2 / 3
/-- Parameter assumption `(B5)` of Section 2. -/
def IsRegimeB5 (p q r : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧ r ∈ Set.Ico (1 : ℝ) 2 ∧
    1 / p + 2 / q ≥ 2 / 3
/-- Parameter assumption `(B6)` of Section 2. -/
def IsRegimeB6 (p q r : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    r ∈ Set.Icc (2 * conjExp p) 6 ∧ 1 / p + 2 / r ≥ 2 / 3 ∧ 1 / q + 1 / r ≥ 2 / 3
/-- Parameter assumption `(B7)` of Section 2. -/
def IsRegimeB7 (p q r : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    r ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ 1 / p + 2 / q ≥ 2 / 3 ∧ 1 / q + 1 / r ≥ 2 / 3
/-- Parameter assumption `(B8)` of Section 2. -/
def IsRegimeB8 (p q r : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    r ∈ Set.Icc (2 * conjExp p) 6 ∧ 1 / p + 2 / q ≥ 2 / 3 ∧ 1 / p + 2 / r ≥ 2 / 3 ∧
    1 / q + 1 / r ≥ 2 / 3
/-- Parameter assumption `(B9)` of Section 2. -/
def IsRegimeB9 (p q r : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ r ∈ Set.Icc (2 : ℝ) 6 ∧
    1 / q + 1 / r ≥ 2 / 3
/-- Parameter assumption `(B10)` of Section 2. -/
def IsRegimeB10 (p q r : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Icc (2 : ℝ) 6 ∧ r ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    1 / q + 1 / r ≥ 2 / 3
/-- Disjunction of parameter assumptions `(B1)` through `(B10)`. -/
def IsRegimeB (p q r : ℝ) : Prop :=
  IsRegimeB1 p q r ∨ IsRegimeB2 p q r ∨ IsRegimeB3 p q r ∨ IsRegimeB4 p q r ∨
    IsRegimeB5 p q r ∨ IsRegimeB6 p q r ∨ IsRegimeB7 p q r ∨ IsRegimeB8 p q r ∨
    IsRegimeB9 p q r ∨ IsRegimeB10 p q r

/-- Parameter assumption `(A1)'` of Section 2. -/
def IsRegimeAPrime1 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ lam ∈ Set.Ico (1 : ℝ) (6 / 5) ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧
    (2 * q / (6 - q)) * β + (2 * lam / (6 - 3 * lam)) * γ ≤ 1
/-- Parameter assumption `(A2)'` of Section 2. -/
def IsRegimeAPrime2 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧
    lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧
    (2 * q / (6 - q)) * β + γ ≤ (6 - 3 * lam) / (2 * lam)
/-- Parameter assumption `(A3)'` of Section 2. -/
def IsRegimeAPrime3 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧
    lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + 2 * γ ≤ 3 / p + 6 / lam - 4 ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - 3 * lam) / (2 * lam)
/-- Parameter assumption `(A4)'` of Section 2. -/
def IsRegimeAPrime4 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    lam ∈ Set.Ico (1 : ℝ) (6 / 5) ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧
    β + (2 * lam / (6 - 3 * lam)) * γ ≤ (6 - q) / (2 * q)
/-- Parameter assumption `(A5)'` of Section 2. -/
def IsRegimeAPrime5 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧ β + γ < 3 / q + 3 / lam - 3
/-- Parameter assumption `(A6)'` of Section 2. -/
def IsRegimeAPrime6 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + 2 * γ ≤ 3 / p + 6 / lam - 4 ∧ β + γ < 3 / q + 3 / lam - 3
/-- Parameter assumption `(A7)'` of Section 2. -/
def IsRegimeAPrime7 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧ lam ∈ Set.Ico (1 : ℝ) (6 / 5) ∧
    α + 2 * β ≤ 3 / p + 6 / q - 2 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧
    β + (2 * lam / (6 - 3 * lam)) * γ ≤ (6 - q) / (2 * q)
/-- Parameter assumption `(A8)'` of Section 2. -/
def IsRegimeAPrime8 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧ α + 2 * β ≤ 3 / p + 6 / q - 2 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧ β + γ < 3 / q + 3 / lam - 3
/-- Parameter assumption `(A9)'` of Section 2. -/
def IsRegimeAPrime9 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧ α + 2 * β ≤ 3 / p + 6 / q - 2 ∧
    α + 2 * γ ≤ 3 / p + 6 / lam - 4 ∧ β + γ < 3 / q + 3 / lam - 3
/-- Disjunction of parameter assumptions `(A1)'` through `(A9)'`. -/
def IsRegimeAPrime1To9 (p q lam α β γ : ℝ) : Prop :=
  IsRegimeAPrime1 p q lam α β γ ∨ IsRegimeAPrime2 p q lam α β γ ∨
    IsRegimeAPrime3 p q lam α β γ ∨ IsRegimeAPrime4 p q lam α β γ ∨
    IsRegimeAPrime5 p q lam α β γ ∨ IsRegimeAPrime6 p q lam α β γ ∨
    IsRegimeAPrime7 p q lam α β γ ∨ IsRegimeAPrime8 p q lam α β γ ∨
    IsRegimeAPrime9 p q lam α β γ

/-- Parameter assumption `(A10)'` of Section 2. -/
def IsRegimeAPrime10 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ lam ∈ Set.Ico (1 : ℝ) (6 / 5) ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧
    (2 * q / (6 - q)) * β + (2 * lam / (6 - 3 * lam)) * γ ≤ 1
/-- Parameter assumption `(A11)'` of Section 2. -/
def IsRegimeAPrime11 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧
    lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧
    (2 * q / (6 - q)) * β + γ ≤ (6 - 3 * lam) / (2 * lam)
/-- Parameter assumption `(A12)'` of Section 2. -/
def IsRegimeAPrime12 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧
    lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + 2 * γ < 3 / p + 6 / lam - 4 ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - 3 * lam) / (2 * lam)
/-- Parameter assumption `(A13)'` of Section 2. -/
def IsRegimeAPrime13 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    lam ∈ Set.Ico (1 : ℝ) (6 / 5) ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧
    β + (2 * lam / (6 - 3 * lam)) * γ ≤ (6 - q) / (2 * q)
/-- Parameter assumption `(A14)'` of Section 2. -/
def IsRegimeAPrime14 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
    α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧ β + γ < 3 / q + 3 / lam - 3
/-- Parameter assumption `(A15)'` of Section 2. -/
def IsRegimeAPrime15 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
    α + 2 * γ < 3 / p + 6 / lam - 4 ∧ β + γ < 3 / q + 3 / lam - 3
/-- Parameter assumption `(A16)'` of Section 2. -/
def IsRegimeAPrime16 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧ lam ∈ Set.Ico (1 : ℝ) (6 / 5) ∧
    α + 2 * β < 3 / p + 6 / q - 2 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧
    β + (2 * lam / (6 - 3 * lam)) * γ ≤ (6 - q) / (2 * q)
/-- Parameter assumption `(A17)'` of Section 2. -/
def IsRegimeAPrime17 (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧ α + 2 * β < 3 / p + 6 / q - 2 ∧
    α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧ β + γ < 3 / q + 3 / lam - 3
/-- Disjunction of parameter assumptions `(A10)'` through `(A17)'`. -/
def IsRegimeAPrime10To17 (p q lam α β γ : ℝ) : Prop :=
  IsRegimeAPrime10 p q lam α β γ ∨ IsRegimeAPrime11 p q lam α β γ ∨
    IsRegimeAPrime12 p q lam α β γ ∨ IsRegimeAPrime13 p q lam α β γ ∨
    IsRegimeAPrime14 p q lam α β γ ∨ IsRegimeAPrime15 p q lam α β γ ∨
    IsRegimeAPrime16 p q lam α β γ ∨ IsRegimeAPrime17 p q lam α β γ

/-- Parameter assumption `(B1)'` of Section 2. -/
def IsRegimeBPrime1 (p q lam : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) (2 * conjExp p) ∧
    lam ∈ Set.Ico (1 : ℝ) (6 * p / (5 * p - 3))
/-- Parameter assumption `(B2)'` of Section 2. -/
def IsRegimeBPrime2 (p q lam : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧ lam ∈ Set.Icc (1 : ℝ) 2
/-- Parameter assumption `(B3)'` of Section 2. -/
def IsRegimeBPrime3 (p q lam : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Icc (1 : ℝ) 6 ∧ lam ∈ Set.Ico (1 : ℝ) (6 / 5)
/-- Parameter assumption `(B4)'` of Section 2. -/
def IsRegimeBPrime4 (p q lam : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (1 : ℝ) 2 ∧
    lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧ 1 / p + 2 / lam ≥ 4 / 3
/-- Parameter assumption `(B5)'` of Section 2. -/
def IsRegimeBPrime5 (p q lam : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    lam ∈ Set.Ico (1 : ℝ) (6 / 5) ∧ 1 / p + 2 / q ≥ 2 / 3
/-- Parameter assumption `(B6)'` of Section 2. -/
def IsRegimeBPrime6 (p q lam : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧ 1 / p + 2 / lam ≥ 4 / 3 ∧ 1 / q + 1 / lam ≥ 1
/-- Parameter assumption `(B7)'` of Section 2. -/
def IsRegimeBPrime7 (p q lam : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
    1 / p + 2 / q ≥ 2 / 3 ∧ 1 / q + 1 / lam ≥ 1
/-- Parameter assumption `(B8)'` of Section 2. -/
def IsRegimeBPrime8 (p q lam : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧
    lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧
    1 / p + 2 / q ≥ 2 / 3 ∧ 1 / p + 2 / lam ≥ 4 / 3 ∧ 1 / q + 1 / lam ≥ 1
/-- Parameter assumption `(B9)'` of Section 2. -/
def IsRegimeBPrime9 (p q lam : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧
    lam ∈ Set.Icc (6 / 5 : ℝ) 2 ∧ 1 / q + 1 / lam ≥ 1
/-- Parameter assumption `(B10)'` of Section 2. -/
def IsRegimeBPrime10 (p q lam : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Icc (2 : ℝ) 6 ∧
    lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧ 1 / q + 1 / lam ≥ 1
/-- Disjunction of parameter assumptions `(B1)'` through `(B10)'`. -/
def IsRegimeBPrime (p q lam : ℝ) : Prop :=
  IsRegimeBPrime1 p q lam ∨ IsRegimeBPrime2 p q lam ∨ IsRegimeBPrime3 p q lam ∨
    IsRegimeBPrime4 p q lam ∨ IsRegimeBPrime5 p q lam ∨ IsRegimeBPrime6 p q lam ∨
    IsRegimeBPrime7 p q lam ∨ IsRegimeBPrime8 p q lam ∨ IsRegimeBPrime9 p q lam ∨
    IsRegimeBPrime10 p q lam

private lemma sobolev_r_mem_Icc {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam ≤ 2) :
    3 * lam / (3 - lam) ∈ Set.Icc (1 : ℝ) 6 := by
  have hden : 0 < 3 - lam := by linarith
  exact ⟨(le_div_iff₀ hden).2 (by linarith), (div_le_iff₀ hden).2 (by linarith)⟩

private lemma sobolev_gamma_mem_Icc {lam γ : ℝ} (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2)) :
    γ ∈ Set.Icc (0 : ℝ) (3 / (3 * lam / (3 - lam)) - 1 / 2) := by
  have hlam0 : (0 : ℝ) < lam := by linarith [hlam.1]
  have hden : 0 < 3 - lam := by linarith [hlam.2]
  have heq : 3 / (3 * lam / (3 - lam)) - 1 / 2 = 3 / lam - 3 / 2 := by field_simp; ring
  rw [heq]; exact hγ

private lemma sobolev_r_lt_two {lam : ℝ} (hlam : lam ∈ Set.Ico (1 : ℝ) (6 / 5)) :
    3 * lam / (3 - lam) ∈ Set.Ico (1 : ℝ) 2 := by
  have hden : 0 < 3 - lam := by linarith [hlam.2]
  exact ⟨(sobolev_r_mem_Icc hlam.1 (by linarith [hlam.2])).1,
    by rw [div_lt_iff₀ hden]; linarith [hlam.2]⟩

private lemma sobolev_lam_lt_two_of_p_gt {p lam : ℝ} (hp : 3 / 2 < p)
    (hlam : lam < 6 * p / (5 * p - 3)) : lam < 2 := by
  have hp5 : 0 < 5 * p - 3 := by linarith
  have hlt : lam * (5 * p - 3) < 6 * p := (lt_div_iff₀ hp5).1 hlam
  have hdiff : (lam - 2) * (5 * p - 3) < 6 - 4 * p := by linarith
  have hprod : (lam - 2) * (5 * p - 3) < 0 := hdiff.trans (by linarith)
  by_contra hge; push Not at hge
  have : 0 ≤ (lam - 2) * (5 * p - 3) := mul_nonneg (sub_nonneg.2 hge) hp5.le
  linarith

private lemma sobolev_one_le_lam_of_p_gt {p lam : ℝ} (hp : 3 / 2 < p)
    (hlam : 6 * p / (5 * p - 3) ≤ lam) : 1 ≤ lam :=
  le_trans ((le_div_iff₀ (by linarith)).2 (by linarith)) hlam

private lemma sobolev_r_mid {p lam : ℝ} (hp : 3 / 2 < p)
    (hlam : lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3))) :
    3 * lam / (3 - lam) ∈ Set.Ico (2 : ℝ) (2 * conjExp p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp5 : 0 < 5 * p - 3 := by linarith
  have hlam_up : lam < 2 := sobolev_lam_lt_two_of_p_gt hp hlam.2
  have hden : 0 < 3 - lam := by linarith
  refine ⟨(le_div_iff₀ hden).2 (by linarith [hlam.1]), ?_⟩
  rw [conjExp_def, div_lt_iff₀ hden]
  have hlt : lam * (5 * p - 3) < 6 * p := (lt_div_iff₀ hp5).1 hlam.2
  have hmul : 3 * lam * (p - 1) < 2 * p * (3 - lam) := by linarith
  calc
    3 * lam = (3 * lam * (p - 1)) / (p - 1) := by field_simp
    _ < (2 * p * (3 - lam)) / (p - 1) := div_lt_div_of_pos_right hmul hp1
    _ = 2 * (p / (p - 1)) * (3 - lam) := by ring

private lemma sobolev_r_top {p lam : ℝ} (hp : 3 / 2 < p)
    (hlam : lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2) :
    3 * lam / (3 - lam) ∈ Set.Icc (2 * conjExp p) 6 := by
  have hp1 : 0 < p - 1 := by linarith
  have hp5 : 0 < 5 * p - 3 := by linarith
  have hden : 0 < 3 - lam := by linarith [hlam.2]
  refine ⟨?_, (div_le_iff₀ hden).2 (by linarith [hlam.2])⟩
  rw [conjExp_def, le_div_iff₀ hden]
  have hle : 6 * p ≤ lam * (5 * p - 3) := (div_le_iff₀ hp5).1 hlam.1
  have hmul : 2 * p * (3 - lam) ≤ 3 * lam * (p - 1) := by linarith
  calc
    2 * (p / (p - 1)) * (3 - lam) = (2 * p * (3 - lam)) / (p - 1) := by ring
    _ ≤ (3 * lam * (p - 1)) / (p - 1) := div_le_div_of_nonneg_right hmul hp1.le
    _ = 3 * lam := by field_simp

private lemma sobolev_coef_mul_eq {p lam : ℝ} (hp : 0 < p) (hlam : lam < 2) :
    (4 * p - 6) * (3 * lam / (3 - lam)) / ((6 - 3 * lam / (3 - lam)) * p) =
      (4 * p - 6) * lam / ((6 - 3 * lam) * p) := by
  have hden : 3 - lam ≠ 0 := by linarith
  have h6 : 6 - 3 * lam ≠ 0 := by linarith
  have hp0 : p ≠ 0 := hp.ne'
  have heq_den : 6 - 3 * lam / (3 - lam) = (6 - 3 * lam) * 3 / (3 - lam) := by
    field_simp
    ring
  rw [heq_den]
  field_simp

private lemma sobolev_two_coef_eq {lam : ℝ} (hlam : lam < 2) :
    2 * (3 * lam / (3 - lam)) / (6 - 3 * lam / (3 - lam)) = 2 * lam / (6 - 3 * lam) := by
  have hden : 3 - lam ≠ 0 := by linarith
  have h6 : 6 - 3 * lam ≠ 0 := by linarith
  have heq_den : 6 - 3 * lam / (3 - lam) = (6 - 3 * lam) * 3 / (3 - lam) := by
    field_simp
    ring
  rw [heq_den]
  field_simp

private lemma sobolev_tail_eq {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    (6 - 3 * lam / (3 - lam)) / (2 * (3 * lam / (3 - lam))) = (6 - 3 * lam) / (2 * lam) := by
  have hden : 3 - lam ≠ 0 := by linarith
  field_simp; ring

private lemma sobolev_sum_eq {q lam : ℝ} (hq : 0 < q) (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    3 / q + 3 / (3 * lam / (3 - lam)) - 2 = 3 / q + 3 / lam - 3 := by
  have hden : 3 - lam ≠ 0 := by linarith
  field_simp; ring

private lemma sobolev_p_r_eq {p lam : ℝ} (hp : 0 < p) (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    3 / p + 6 / (3 * lam / (3 - lam)) - 2 = 3 / p + 6 / lam - 4 := by
  have hden : 3 - lam ≠ 0 := by linarith
  field_simp; ring

private lemma sobolev_branch_low {p lam α γ : ℝ} (hp0 : 0 < p)
    (hlam : lam ∈ Set.Ico (1 : ℝ) (6 / 5)) (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2))
    (c2 : α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1) :
    let r := 3 * lam / (3 - lam)
    r ∈ Set.Icc (1 : ℝ) 6 ∧ γ ∈ Set.Icc (0 : ℝ) (3 / r - 1 / 2) ∧ r ∈ Set.Ico (1 : ℝ) 2 ∧
      α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧
      2 * r / (6 - r) = 2 * lam / (6 - 3 * lam) := by
  have hlam2 : lam < 2 := by linarith [hlam.2]
  have hlam_r : lam ∈ Set.Icc (1 : ℝ) 2 := ⟨hlam.1, hlam2.le⟩
  refine ⟨sobolev_r_mem_Icc hlam_r.1 hlam_r.2, sobolev_gamma_mem_Icc hlam_r hγ,
    sobolev_r_lt_two hlam, ?_, sobolev_two_coef_eq hlam2⟩
  rwa [sobolev_coef_mul_eq hp0 hlam2]

private lemma sobolev_branch_mid {p lam α γ : ℝ} (hp : 3 / 2 < p)
    (hlam : lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2))
    (c2 : α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1) :
    let r := 3 * lam / (3 - lam)
    r ∈ Set.Icc (1 : ℝ) 6 ∧ γ ∈ Set.Icc (0 : ℝ) (3 / r - 1 / 2) ∧
      r ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1 ∧
      (6 - r) / (2 * r) = (6 - 3 * lam) / (2 * lam) ∧
      (∀ q, 0 < q → 3 / q + 3 / r - 2 = 3 / q + 3 / lam - 3) := by
  have hlam2 : lam < 2 := sobolev_lam_lt_two_of_p_gt hp hlam.2
  have hlam_r : lam ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hlam.1], hlam2.le⟩
  refine ⟨sobolev_r_mem_Icc hlam_r.1 hlam_r.2, sobolev_gamma_mem_Icc hlam_r hγ,
    sobolev_r_mid hp hlam, ?_, sobolev_tail_eq (by linarith [hlam.1]) hlam2.le,
    fun q hq ↦ sobolev_sum_eq hq (by linarith [hlam.1]) hlam2.le⟩
  rwa [sobolev_coef_mul_eq (by linarith) hlam2]

private lemma sobolev_branch_top {p lam γ : ℝ} (hp : 3 / 2 < p)
    (hlam : lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2) (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2)) :
    let r := 3 * lam / (3 - lam)
    r ∈ Set.Icc (1 : ℝ) 6 ∧ γ ∈ Set.Icc (0 : ℝ) (3 / r - 1 / 2) ∧
      r ∈ Set.Icc (2 * conjExp p) 6 ∧ 3 / p + 6 / r - 2 = 3 / p + 6 / lam - 4 ∧
      (6 - r) / (2 * r) = (6 - 3 * lam) / (2 * lam) ∧
      (∀ q, 0 < q → 3 / q + 3 / r - 2 = 3 / q + 3 / lam - 3) := by
  have hlam1 : 1 ≤ lam := sobolev_one_le_lam_of_p_gt hp hlam.1
  have hlam_r : lam ∈ Set.Icc (1 : ℝ) 2 := ⟨hlam1, hlam.2⟩
  exact ⟨sobolev_r_mem_Icc hlam_r.1 hlam_r.2, sobolev_gamma_mem_Icc hlam_r hγ,
    sobolev_r_top hp hlam, sobolev_p_r_eq (by linarith) (by linarith [hlam1]) hlam.2,
    sobolev_tail_eq (by linarith [hlam1]) hlam.2,
    fun q hq ↦ sobolev_sum_eq hq (by linarith [hlam1]) hlam.2⟩

/-- Sobolev exponent correspondence for `(A1)'`–`(A9)'`: under `r = 3λ / (3 - λ)`, any
parameter tuple satisfying `(A1)'`–`(A9)'` and standing bounds transforms into `(A1)`–`(A9)`. -/
theorem IsRegimeAPrime1To9.to_isRegimeA1To9 {p q lam α β γ : ℝ}
    (hA : IsRegimeAPrime1To9 p q lam α β γ)
    (_hα : α ∈ Set.Icc (0 : ℝ) (3 / p - 2 / 3))
    (_hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2)) :
    let r := 3 * lam / (3 - lam)
    r ∈ Set.Icc (1 : ℝ) 6 ∧ γ ∈ Set.Icc (0 : ℝ) (3 / r - 1 / 2) ∧ IsRegimeA1To9 p q r α β γ := by
  dsimp only; set r := 3 * lam / (3 - lam)
  rcases hA with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rcases h1 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_low (by linarith [hp.1]) hlam hγ c2
    exact ⟨hb.1, hb.2.1, Or.inl ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2]⟩⟩
  · rcases h2 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_mid (by linarith [hp.1]) hlam hγ c2
    exact ⟨hb.1, hb.2.1,
      Or.inr (Or.inl ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2.1]⟩)⟩
  · rcases h3 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_top (by linarith [hp.1]) hlam hγ
    refine ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inl ⟨hp, hq, hb.2.2.1, c1, ?_, ?_⟩))⟩
    · rwa [hb.2.2.2.1]
    · rwa [hb.2.2.2.2.1]
  · rcases h4 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_low (by linarith [hp.1]) hlam hγ c2
    exact ⟨hb.1, hb.2.1,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2]⟩)))⟩
  · rcases h5 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_mid (by linarith [hp.1]) hlam hγ c2
    exact ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, hb.2.2.1, c1,
      hb.2.2.2.1, by rwa [hb.2.2.2.2.2 q (by linarith [hq.1])]⟩))))⟩
  · rcases h6 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_top (by linarith [hp.1]) hlam hγ
    refine ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hp, hq, hb.2.2.1, c1, ?_, ?_⟩)))))⟩
    · rwa [hb.2.2.2.1]
    · rwa [hb.2.2.2.2.2 q (by linarith [hq.1])]
  · rcases h7 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_low (by linarith [hp.1]) hlam hγ c2
    exact ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2]⟩))))))⟩
  · rcases h8 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_mid (by linarith [hp.1]) hlam hγ c2
    have hq0 : 0 < q := by
      have : 0 < conjExp p := div_pos (by linarith [hp.1]) (by linarith [hp.1])
      linarith [hq.1]
    exact ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2.2 q hq0]⟩)))))))⟩
  · rcases h9 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_top (by linarith [hp.1]) hlam hγ
    have hq0 : 0 < q := by
      have : 0 < conjExp p := div_pos (by linarith [hp.1]) (by linarith [hp.1])
      linarith [hq.1]
    refine ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hp, hq, hb.2.2.1, c1, ?_, ?_⟩)))))))⟩
    · rwa [hb.2.2.2.1]
    · rwa [hb.2.2.2.2.2 q hq0]

/-- Sobolev exponent correspondence for `(A10)'`–`(A17)'`: under `r = 3λ / (3 - λ)`, any
parameter tuple satisfying `(A10)'`–`(A17)'` and standing bounds transforms into `(A10)`–`(A17)`. -/
theorem IsRegimeAPrime10To17.to_isRegimeA10To17 {p q lam α β γ : ℝ}
    (hA : IsRegimeAPrime10To17 p q lam α β γ)
    (_hα : α ∈ Set.Icc (0 : ℝ) (2 / p - 1 / 3))
    (_hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2)) :
    let r := 3 * lam / (3 - lam)
    r ∈ Set.Icc (1 : ℝ) 6 ∧ γ ∈ Set.Icc (0 : ℝ) (3 / r - 1 / 2) ∧ IsRegimeA10To17 p q r α β γ := by
  dsimp only; set r := 3 * lam / (3 - lam)
  rcases hA with h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  · rcases h10 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_low (by linarith [hp.1]) hlam hγ c2
    exact ⟨hb.1, hb.2.1, Or.inl ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2]⟩⟩
  · rcases h11 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_mid hp.1 hlam hγ c2
    exact ⟨hb.1, hb.2.1,
      Or.inr (Or.inl ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2.1]⟩)⟩
  · rcases h12 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_top hp.1 hlam hγ
    refine ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inl ⟨hp, hq, hb.2.2.1, c1, ?_, ?_⟩))⟩
    · rwa [hb.2.2.2.1]
    · rwa [hb.2.2.2.2.1]
  · rcases h13 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_low (by linarith [hp.1]) hlam hγ c2
    exact ⟨hb.1, hb.2.1,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2]⟩)))⟩
  · rcases h14 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_mid hp.1 hlam hγ c2
    exact ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, hb.2.2.1, c1,
      hb.2.2.2.1, by rwa [hb.2.2.2.2.2 q (by linarith [hq.1])]⟩))))⟩
  · rcases h15 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_top hp.1 hlam hγ
    refine ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hp, hq, hb.2.2.1, c1, ?_, ?_⟩)))))⟩
    · rwa [hb.2.2.2.1]
    · rwa [hb.2.2.2.2.2 q (by linarith [hq.1])]
  · rcases h16 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_low (by linarith [hp.1]) hlam hγ c2
    exact ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2]⟩))))))⟩
  · rcases h17 with ⟨hp, hq, hlam, c1, c2, c3⟩
    have hb := sobolev_branch_mid hp.1 hlam hγ c2
    have hq0 : 0 < q := by
      have : 0 < conjExp p := div_pos (by linarith [hp.1]) (by linarith [hp.1])
      linarith [hq.1]
    exact ⟨hb.1, hb.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hp, hq, hb.2.2.1, c1, hb.2.2.2.1, by rwa [hb.2.2.2.2.2 q hq0]⟩))))))⟩

/-! ## Non-vacuity inhabitation witnesses for parameter regimes -/

/-- Standing parameter-range inhabitation predicate for regimes `(A1)`–`(A9)`. -/
abbrev StandingA1To9 (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ p q x α β γ, α ∈ Set.Icc (0 : ℝ) (3 / p - 2 / 3) ∧
    β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2) ∧ γ ∈ Set.Icc (0 : ℝ) (3 / x - 1 / 2) ∧ R p q x α β γ
/-- Standing parameter-range inhabitation predicate for regimes `(A1)'`–`(A9)'`. -/
abbrev StandingAPrime1To9 (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ p q l α β γ, α ∈ Set.Icc (0 : ℝ) (3 / p - 2 / 3) ∧
    β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2) ∧ γ ∈ Set.Icc (0 : ℝ) (3 / l - 3 / 2) ∧ R p q l α β γ
/-- Standing parameter-range inhabitation predicate for regimes `(A10)`–`(A17)`. -/
abbrev StandingA10To17 (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ p q x α β γ, α ∈ Set.Icc (0 : ℝ) (2 / p - 1 / 3) ∧
    β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2) ∧ γ ∈ Set.Icc (0 : ℝ) (3 / x - 1 / 2) ∧ R p q x α β γ
/-- Standing parameter-range inhabitation predicate for regimes `(A10)'`–`(A17)'`. -/
abbrev StandingAPrime10To17 (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ p q l α β γ, α ∈ Set.Icc (0 : ℝ) (2 / p - 1 / 3) ∧
    β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2) ∧ γ ∈ Set.Icc (0 : ℝ) (3 / l - 3 / 2) ∧ R p q l α β γ

/-- Joint non-vacuity of `(A1)'`–`(A9)'` inside the standing parameter intervals. -/
theorem nonempty_isRegimeAPrime1To9 :
    StandingAPrime1To9 IsRegimeAPrime1 ∧ StandingAPrime1To9 IsRegimeAPrime2 ∧
    StandingAPrime1To9 IsRegimeAPrime3 ∧ StandingAPrime1To9 IsRegimeAPrime4 ∧
    StandingAPrime1To9 IsRegimeAPrime5 ∧ StandingAPrime1To9 IsRegimeAPrime6 ∧
    StandingAPrime1To9 IsRegimeAPrime7 ∧ StandingAPrime1To9 IsRegimeAPrime8 ∧
    StandingAPrime1To9 IsRegimeAPrime9 := by
  refine ⟨⟨4, 3 / 2, 11 / 10, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 3 / 2, 13 / 10, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 3 / 2, 10 / 7, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 5 / 2, 11 / 10, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 5 / 2, 13 / 10, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 5 / 2, 10 / 7, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 11 / 4, 11 / 10, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 11 / 4, 13 / 10, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 11 / 4, 10 / 7, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩⟩ <;>
    simp [IsRegimeAPrime1, IsRegimeAPrime2, IsRegimeAPrime3, IsRegimeAPrime4, IsRegimeAPrime5,
      IsRegimeAPrime6, IsRegimeAPrime7, IsRegimeAPrime8, IsRegimeAPrime9, conjExp_def] <;> norm_num

/-- Joint non-vacuity of `(A10)'`–`(A17)'` inside the standing parameter intervals. -/
theorem nonempty_isRegimeAPrime10To17 :
    StandingAPrime10To17 IsRegimeAPrime10 ∧ StandingAPrime10To17 IsRegimeAPrime11 ∧
    StandingAPrime10To17 IsRegimeAPrime12 ∧ StandingAPrime10To17 IsRegimeAPrime13 ∧
    StandingAPrime10To17 IsRegimeAPrime14 ∧ StandingAPrime10To17 IsRegimeAPrime15 ∧
    StandingAPrime10To17 IsRegimeAPrime16 ∧ StandingAPrime10To17 IsRegimeAPrime17 := by
  refine ⟨⟨5 / 2, 3 / 2, 11 / 10, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num,
      ?_⟩,
    ⟨5 / 2, 3 / 2, 5 / 4, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 3 / 2, 8 / 5, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 9 / 4, 11 / 10, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 9 / 4, 5 / 4, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 9 / 4, 8 / 5, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 7 / 2, 11 / 10, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 7 / 2, 5 / 4, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩⟩ <;>
    simp [IsRegimeAPrime10, IsRegimeAPrime11, IsRegimeAPrime12, IsRegimeAPrime13,
      IsRegimeAPrime14, IsRegimeAPrime15, IsRegimeAPrime16, IsRegimeAPrime17, conjExp_def] <;>
    norm_num

/-- Joint non-vacuity of `(A1)`–`(A9)` inside the standing parameter intervals. -/
theorem nonempty_isRegimeA1To9 :
    StandingA1To9 IsRegimeA1 ∧ StandingA1To9 IsRegimeA2 ∧ StandingA1To9 IsRegimeA3 ∧
    StandingA1To9 IsRegimeA4 ∧ StandingA1To9 IsRegimeA5 ∧ StandingA1To9 IsRegimeA6 ∧
    StandingA1To9 IsRegimeA7 ∧ StandingA1To9 IsRegimeA8 ∧ StandingA1To9 IsRegimeA9 := by
  refine ⟨⟨4, 3 / 2, 33 / 19, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 3 / 2, 39 / 17, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 3 / 2, 30 / 11, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 5 / 2, 33 / 19, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 5 / 2, 39 / 17, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 5 / 2, 30 / 11, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 11 / 4, 33 / 19, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 11 / 4, 39 / 17, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨4, 11 / 4, 30 / 11, 1 / 20, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, ?_⟩⟩ <;>
    simp [IsRegimeA1, IsRegimeA2, IsRegimeA3, IsRegimeA4, IsRegimeA5, IsRegimeA6,
      IsRegimeA7, IsRegimeA8, IsRegimeA9, conjExp_def] <;> norm_num

/-- Joint non-vacuity of `(A10)`–`(A17)` inside the standing parameter intervals. -/
theorem nonempty_isRegimeA10To17 :
    StandingA10To17 IsRegimeA10 ∧ StandingA10To17 IsRegimeA11 ∧
    StandingA10To17 IsRegimeA12 ∧ StandingA10To17 IsRegimeA13 ∧
    StandingA10To17 IsRegimeA14 ∧ StandingA10To17 IsRegimeA15 ∧
    StandingA10To17 IsRegimeA16 ∧ StandingA10To17 IsRegimeA17 := by
  refine ⟨⟨5 / 2, 3 / 2, 33 / 19, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num,
      ?_⟩,
    ⟨5 / 2, 3 / 2, 15 / 7, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 3 / 2, 24 / 7, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 9 / 4, 33 / 19, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 9 / 4, 15 / 7, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 9 / 4, 24 / 7, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 7 / 2, 33 / 19, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨5 / 2, 7 / 2, 15 / 7, 1 / 40, 1 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, ?_⟩⟩ <;>
    simp [IsRegimeA10, IsRegimeA11, IsRegimeA12, IsRegimeA13, IsRegimeA14, IsRegimeA15,
      IsRegimeA16, IsRegimeA17, conjExp_def] <;> norm_num

/-- Non-vacuity of each assumption `(B1)'`–`(B10)'`. -/
theorem nonempty_isRegimeBPrime :
    (∃ p q lam, IsRegimeBPrime1 p q lam) ∧ (∃ p q lam, IsRegimeBPrime2 p q lam) ∧
    (∃ p q lam, IsRegimeBPrime3 p q lam) ∧ (∃ p q lam, IsRegimeBPrime4 p q lam) ∧
    (∃ p q lam, IsRegimeBPrime5 p q lam) ∧ (∃ p q lam, IsRegimeBPrime6 p q lam) ∧
    (∃ p q lam, IsRegimeBPrime7 p q lam) ∧ (∃ p q lam, IsRegimeBPrime8 p q lam) ∧
    (∃ p q lam, IsRegimeBPrime9 p q lam) ∧ (∃ p q lam, IsRegimeBPrime10 p q lam) := by
  refine ⟨⟨3, 2, 6 / 5, ?_⟩, ⟨2, 3 / 2, 3 / 2, ?_⟩, ⟨2, 3, 11 / 10, ?_⟩, ⟨3, 3 / 2, 3 / 2, ?_⟩,
    ⟨3, 3, 11 / 10, ?_⟩, ⟨4, 5 / 2, 3 / 2, ?_⟩, ⟨4, 11 / 4, 13 / 10, ?_⟩,
    ⟨4, 11 / 4, 10 / 7, ?_⟩, ⟨2, 3, 3 / 2, ?_⟩, ⟨2, 3, 3 / 2, ?_⟩⟩ <;>
    simp [IsRegimeBPrime1, IsRegimeBPrime2, IsRegimeBPrime3, IsRegimeBPrime4, IsRegimeBPrime5,
      IsRegimeBPrime6, IsRegimeBPrime7, IsRegimeBPrime8, IsRegimeBPrime9, IsRegimeBPrime10,
      conjExp_def] <;> norm_num

end Papers.arxiv_2504_17285

end
end
