/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro Lyra Braga Dognini, Constantino
   Tsallis, "Generalized Algebra Grounded on Nonadditive Entropies", arXiv:2508.13324v2,
   https://arxiv.org/abs/2508.13324v2, DOI: https://doi.org/10.1063/5.0297601. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.EReal.SignedPow
public import PaperLib.InformationTheory.Entropy.QDeformed

import PaperLib.Data.EReal.Scaling
import TauCeti.Data.EReal.Operations

/-!
# $(q, \delta)$-Deformed Calculus (`arXiv:2508.13324v2`, Section 2 and Appendix)

This module formalizes the $(q, \delta)$-generalized logarithm $\ln_{q,\delta}$, exponential
$\exp_{q,\delta}$, product $\otimes_{q,\delta}$, and sum $\oplus_{q,\delta}$ on $[0, \infty]$
and $[-\infty, \infty]$ from Section 2 (`main.tex:177–396`) and the Appendix (`main.tex:518–650`)
of Dognini and Tsallis (`arXiv:2508.13324v2`), built directly on `EReal.signedPow` and
`InformationTheory.{qLog, qExp, qProd}`.

## Main declarations

- `qdLog`, `qdLog_def`, `qdExp`, `qdExp_def`, `qdProd`, `qdProd_def`, `qdSumAux`, `qdSumAux_def`,
  `qdSum`, `qdSum_def`, `qdProd_of_mem`, `qdProd_of_not_mem`, `qdSum_of_mem`, `qdSum_of_not_mem`.
- `qdLog_one_right`, `qdLog_one_right_exp`, `qdExp_one_right_exp`, `qdLog_one_left`,
  `qdExp_one_left`, `qdLog_one_one`, `qdExp_zero`, `qdLog_zero_of_lt_one`, `qdLog_zero_of_one_lt`,
  `qdLog_top_of_lt_one`, `qdLog_top_of_one_lt`, `qdLog_ofReal_of_pos`, `qdExp_coe_of_pos`.
- `mem_range_qdLog_iff_mem_range_qLog`, `range_qdLog_eq_Ici`, `range_qdLog_eq_univ`,
  `range_qdLog_eq_Iic`, `mem_range_qdLog_iff`, `qdExp_qdLog`, `qdLog_qdExp`, `qdLog_strictMono`,
  `qdLog_monotone`, `qdLog_injective`, `qdLog_le_qdLog_iff`, `qdLog_lt_qdLog_iff`,
  `qdLog_eq_qdLog_iff`, `qdLog_le_zero_iff`, `zero_le_qdLog_iff`, `qdLog_lt_zero_iff`,
  `zero_lt_qdLog_iff`, `qdExp_strictMonoOn`.
- `qdExp_mul_qdExp`, `erratum_qdExp_mul_qdExp_unsigned_pow_witness`.
- `qdLog_mul`, `qdLog_one_mul`, `erratum_qdLog_mul_eq_add_one_two`,
  `erratum_qdLog_mul_eq_add_zero_half`, `exists_qdLog_mul_ne_add`,
  `qdLog_add_lt_qdLog_mul_of_lt_one`, `qdLog_mul_lt_qdLog_add_of_one_lt`.
- `qdProd_comm`, `qdProd_one_left`, `qdProd_one_right`, `qdProd_one_right_exp`, `qdProd_one_one`,
  `qdLog_qdProd`, `mem_range_add_qdLog_iff`, `qdLog_qdProd_of_nonneg`, `qdProd_exp_add`,
  `qdProd_one_left_eq`, `qdProd_of_lt_one`, `qdProd_of_one_lt_of_mem_range`,
  `erratum_qdProd_bracket_of_one_lt_witness`, `qdProd_zero_right`, `qdProd_zero_left`,
  `qdProd_assoc_of_mem_range`.
- `qdSum_comm`, `qdSumAux_one_one`, `qdSumAux_one_right`, `qdSum_one_one`,
  `mem_range_qdSumAux_iff`, `qdLog_qdSum`, `exp_qdLog_qdSum`, `exp_qdLog_qdSum_of_nonneg`,
  `qdSum_one_left_eq`, `qdSum_of_lt_one`, `qdSum_of_one_lt_of_mem_range`,
  `erratum_qdSum_bracket_of_one_lt_witness`, `qdSum_zero_right_of_one_le`,
  `qdSum_zero_left_of_one_le`, `qdSum_zero_right_of_lt_one`, `qdSum_zero_left_of_lt_one`,
  `qdSum_assoc_of_mem_range`, `qdProd_qdSum_distrib_of_mem_range`,
  `qdSum_qdProd_distrib_of_mem_range`, `qProd_qdSum_one_right_distrib_of_mem_range`.

## Source correspondence

From `main.tex` (`main.tex:172`; Section 2, lines 177–396; Appendix, lines 518–650):
- Eqs. (13)–(16) (`main.tex:179–217, 519–531`):
  - `main.tex:179–183`: `qdLog`, `qdLog_def`, `qdLog_one_one`, reductions.
  - `main.tex:193–199`: `range_qdLog_eq_Ici`, `range_qdLog_eq_univ`, `range_qdLog_eq_Iic`.
  - Eq. (15) (`main.tex:201–203, 519–531`): `mem_range_qdLog_iff`.
  - `main.tex:205–217`: `qdExp`, `qdExp_def`, `qdExp_qdLog`, `qdLog_qdExp`, `qdExp_mul_qdExp`.
  - Nonadditivity display (`main.tex:219–226`): `qdLog_mul`, `exists_qdLog_mul_ne_add`.
- Eqs. (17)–(23) (`main.tex:228–297, 533–599`):
  - Eqs. (17)–(18) (`main.tex:228–245`): `qdProd`, `qdProd_def`, `qdLog_qdProd`,
    `mem_range_add_qdLog_iff`.
  - Eq. (19) (`main.tex:247–265, 533–552`): `qdProd_one_left_eq`, `qdProd_of_lt_one`,
    `qdProd_of_one_lt_of_mem_range`, `qdLog_qdProd_of_nonneg` (`main.tex:258`), `qdProd_exp_add`.
  - Eq. (20) (`main.tex:268–270, 554–569`): `qdProd_comm`, `qdProd_one_left`,
    `qdProd_one_right`.
  - Eq. (21) (`main.tex:272–277, 571–599`): `qdProd_zero_right`, `qdProd_zero_left`.
  - Eq. (22) (`main.tex:280–291`): `qdProd_assoc_of_mem_range`.
- Eqs. (24)–(30) (`main.tex:300–390, 601–650`):
  - Eqs. (24)–(25) (`main.tex:300–314`): `qdSum`, `qdSum_def`, `qdSumAux`, `qdSumAux_def`,
    `qdSumAux_one_one` (`main.tex:306`), `qdSumAux_one_right` (`main.tex:308`).
  - Eq. (26) (`main.tex:316–318`): `mem_range_qdSumAux_iff`.
  - Eq. (27) (`main.tex:320–329, 601–618`): `qdSum_one_left_eq`, `qdSum_of_lt_one`,
    `qdSum_of_one_lt_of_mem_range`, `exp_qdLog_qdSum`, `exp_qdLog_qdSum_of_nonneg` (`main.tex:327`).
  - Eq. (28) (`main.tex:331–335, 620–650`): `qdSum_comm`,
    `qdSum_zero_right_of_one_le`, `qdSum_zero_left_of_one_le`, `qdSum_zero_right_of_lt_one`.
  - Eq. (29) (`main.tex:337–352`): `qdSum_assoc_of_mem_range`.
  - Eq. (30) (`main.tex:361–378`, and `main.tex:172` for $\delta = 1$):
    `qdProd_qdSum_distrib_of_mem_range`, `qdSum_qdProd_distrib_of_mem_range`,
    `qProd_qdSum_one_right_distrib_of_mem_range`.

## Formalization notes

Several formulas in `main.tex` require side conditions or
signed-power adjustments on the extended half-line; each source divergence is documented by a
counterexample and proved in sharp repaired form:

- **Outer signed power in exponential multiplication** (`main.tex:210–217`): The exponential
  multiplication identity omits the sign-preserving marker `|\cdot|_\pm^\delta` on the outer
  exponent, printing `(\dots)^\delta`. At `(q, δ, x, y) = (2, 2, -1, 0)`, all range hypotheses
  hold yet `(qdExp 2 2 (-1)) * (qdExp 2 2 0) = 1 / 2 ≠ ⊤ = qdExp 2 2 ((-1)^2)`
  (`erratum_qdExp_mul_qdExp_unsigned_pow_witness`). Restored in `qdExp_mul_qdExp` using
  `.signedPow δ`.
- **Range condition in the $(q, \delta)$-product bracket formula** (`main.tex:252, 543`): The
  bracket formula in Eq. (19) diverges for `q > 1` outside the
  `ln_{q,δ}`-range because `0^{1/(1-q)} = ⊤ ≠ 0`. Counterexample at `(q, δ, x, y) = (2, 1, 3, 3)`
  (`erratum_qdProd_bracket_of_one_lt_witness`); repaired under the range condition in
  `qdProd_of_one_lt_of_mem_range`.
- **Range condition in the $(q, \delta)$-sum bracket formula** (`main.tex:321, 607–614`): The
  bracket formula in Eq. (27) diverges for `q > 1` when `h_{q,δ}(x, y)` leaves
  the `ln_{q,δ}`-range (and Appendix `main.tex:609` also drops the outer exponent `1/(1-q)`).
  Counterexample at `(q, δ, x, y) = (2, 1, 2, 2)`
  (`erratum_qdSum_bracket_of_one_lt_witness`); repaired under the range condition in
  `qdSum_of_one_lt_of_mem_range`.
- **Entropic nonadditivity quantifier** (`main.tex:220–226`): Universal nonadditivity
  `\ln_{q,δ}(xy) ≠ \ln_{q,δ} x + \ln_{q,δ} y` fails at `x = 1` (`qdLog_one_mul`), at
  `(q, δ) = (1, 2)` with `(2, 1/2)` (`erratum_qdLog_mul_eq_add_one_two`), and even for
  `x, y > 1` at `(q, δ) = (0, 1/2)` with `(3, 3)` (`erratum_qdLog_mul_eq_add_zero_half`).
  Repaired existentially (`exists_qdLog_mul_ne_add`) and pointwise for `δ = 1, q ≠ 1` on
  `(1, ∞)^2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13324

open scoped ENNReal
open InformationTheory

/-! ### 1. Core definitions and elementary reductions -/

section CoreDefs

/-- The $(q, \delta)$-logarithm $\ln_{q,\delta} : [0, \infty] \to [-\infty, \infty]$, defined
for $q, \delta \in \mathbb{R}$ as $|\ln_q z|_\pm^\delta$. -/
@[nolint defsWithUnderscore]
def qdLog (q δ : ℝ) (z : ℝ≥0∞) : EReal :=
  (qLog q z).signedPow δ

/-- Definitional unfolding of `qdLog`. -/
lemma qdLog_def (q δ : ℝ) (z : ℝ≥0∞) : qdLog q δ z = (qLog q z).signedPow δ := by
  unfold qdLog; rfl

/-- The $(q, \delta)$-exponential $\exp_{q,\delta} : [-\infty, \infty] \to [0, \infty]$,
defined as $\exp_q(|z|_\pm^{1/\delta})$. -/
@[nolint defsWithUnderscore]
def qdExp (q δ : ℝ) (z : EReal) : ℝ≥0∞ :=
  qExp q (z.signedPow δ⁻¹)

/-- Definitional unfolding of `qdExp`. -/
lemma qdExp_def (q δ : ℝ) (z : EReal) : qdExp q δ z = qExp q (z.signedPow δ⁻¹) := by
  unfold qdExp; rfl

/-- The $(q, \delta)$-product $x \otimes_{q,\delta} y = \exp_{q,\delta}(\ln_{q,\delta} x +
\ln_{q,\delta} y)$ when the sum lies in $\mathrm{range}(\ln_{q,\delta})$, and $0$ otherwise. -/
@[nolint defsWithUnderscore]
def qdProd (q δ : ℝ) (x y : ℝ≥0∞) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ)) (Classical.propDecidable _)
    (qdExp q δ (qdLog q δ x + qdLog q δ y)) 0

/-- Definitional unfolding of `qdProd`. -/
lemma qdProd_def (q δ : ℝ) (x y : ℝ≥0∞) :
    qdProd q δ x y =
      @ite ℝ≥0∞ (qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ)) (Classical.propDecidable _)
        (qdExp q δ (qdLog q δ x + qdLog q δ y)) 0 := by
  unfold qdProd; rfl

/-- Auxiliary $(q, \delta)$-sum kernel $h_{q,\delta}(x, y) = \ln(\exp(\ln_{q,\delta} x) +
\exp(\ln_{q,\delta} y))$. -/
@[nolint defsWithUnderscore]
def qdSumAux (q δ : ℝ) (x y : ℝ≥0∞) : EReal :=
  ENNReal.log (EReal.exp (qdLog q δ x) + EReal.exp (qdLog q δ y))

/-- Definitional unfolding of `qdSumAux`. -/
lemma qdSumAux_def (q δ : ℝ) (x y : ℝ≥0∞) :
    qdSumAux q δ x y = ENNReal.log (EReal.exp (qdLog q δ x) + EReal.exp (qdLog q δ y)) := by
  unfold qdSumAux; rfl

/-- The $(q, \delta)$-sum $x \oplus_{q,\delta} y = \exp_{q,\delta}(h_{q,\delta}(x, y))$ when
$h_{q,\delta}(x, y) \in \mathrm{range}(\ln_{q,\delta})$, and $0$ otherwise. -/
@[nolint defsWithUnderscore]
def qdSum (q δ : ℝ) (x y : ℝ≥0∞) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (qdSumAux q δ x y ∈ Set.range (qdLog q δ)) (Classical.propDecidable _)
    (qdExp q δ (qdSumAux q δ x y)) 0

/-- Definitional unfolding of `qdSum`. -/
lemma qdSum_def (q δ : ℝ) (x y : ℝ≥0∞) :
    qdSum q δ x y =
      @ite ℝ≥0∞ (qdSumAux q δ x y ∈ Set.range (qdLog q δ)) (Classical.propDecidable _)
        (qdExp q δ (qdSumAux q δ x y)) 0 := by
  unfold qdSum; rfl

/-- Evaluation of `qdProd` when $\ln_{q,\delta} x + \ln_{q,\delta} y$ lies in the range of
$\ln_{q,\delta}$. -/
lemma qdProd_of_mem {q δ : ℝ} {x y : ℝ≥0∞}
    (h : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ)) :
    qdProd q δ x y = qdExp q δ (qdLog q δ x + qdLog q δ y) := by
  rw [qdProd_def]; split_ifs; rfl

/-- Cutoff evaluation of `qdProd` when $\ln_{q,\delta} x + \ln_{q,\delta} y$ falls outside the
range of $\ln_{q,\delta}$. -/
lemma qdProd_of_not_mem {q δ : ℝ} {x y : ℝ≥0∞}
    (h : qdLog q δ x + qdLog q δ y ∉ Set.range (qdLog q δ)) :
    qdProd q δ x y = 0 := by
  rw [qdProd_def]; split_ifs; rfl

/-- Evaluation of `qdSum` when $h_{q,\delta}(x, y)$ lies in the range of $\ln_{q,\delta}$. -/
lemma qdSum_of_mem {q δ : ℝ} {x y : ℝ≥0∞} (h : qdSumAux q δ x y ∈ Set.range (qdLog q δ)) :
    qdSum q δ x y = qdExp q δ (qdSumAux q δ x y) := by
  rw [qdSum_def]; split_ifs; rfl

/-- Cutoff evaluation of `qdSum` when $h_{q,\delta}(x, y)$ falls outside the range of
$\ln_{q,\delta}$. -/
lemma qdSum_of_not_mem {q δ : ℝ} {x y : ℝ≥0∞} (h : qdSumAux q δ x y ∉ Set.range (qdLog q δ)) :
    qdSum q δ x y = 0 := by
  rw [qdSum_def]; split_ifs; rfl

/-- For all $q, \delta \in \mathbb{R}$, $\ln_{q,\delta}(1) = 0$. -/
@[simp, grind =] lemma qdLog_one_right (q δ : ℝ) : qdLog q δ 1 = 0 := by
  simp [qdLog_def]

/-- At $\delta = 1$, $\ln_{q,1} z = \ln_q z$. -/
@[simp, grind =] lemma qdLog_one_right_exp (q : ℝ) (z : ℝ≥0∞) : qdLog q 1 z = qLog q z := by
  simp [qdLog_def]

/-- At $\delta = 1$, $\exp_{q,1} z = \exp_q z$. -/
@[simp, grind =] lemma qdExp_one_right_exp (q : ℝ) (z : EReal) : qdExp q 1 z = qExp q z := by
  simp [qdExp_def]

/-- At $q = 1$, $\ln_{1,\delta} z = |\ln z|_\pm^\delta$. -/
@[simp, grind =] lemma qdLog_one_left (δ : ℝ) (z : ℝ≥0∞) :
    qdLog 1 δ z = (ENNReal.log z).signedPow δ := by
  simp [qdLog_def]

/-- At $q = 1$, $\exp_{1,\delta} z = \exp(|z|_\pm^{\delta^{-1}})$. -/
@[simp, grind =] lemma qdExp_one_left (δ : ℝ) (z : EReal) :
    qdExp 1 δ z = EReal.exp (z.signedPow δ⁻¹) := by
  simp [qdExp_def]

/-- At $(q, \delta) = (1, 1)$, $\ln_{1,1} z = \ln z$. -/
@[grind =] lemma qdLog_one_one (z : ℝ≥0∞) : qdLog 1 1 z = ENNReal.log z := by simp

/-- For all $q, \delta \in \mathbb{R}$, $\exp_{q,\delta}(0) = 1$. -/
@[simp, grind =] lemma qdExp_zero (q δ : ℝ) : qdExp q δ 0 = 1 := by
  simp [qdExp_def]

/-- For $q < 1$, $\ln_{q,\delta}(0) = -((1 - q)^\delta)^{-1}$. -/
@[simp] lemma qdLog_zero_of_lt_one {q δ : ℝ} (hq : q < 1) :
    qdLog q δ 0 = ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal) := by
  have hpos : 0 < 1 - q := sub_pos.mpr hq
  rw [qdLog_def, qLog_zero_of_lt_one hq,
    EReal.signedPow_coe_of_neg (neg_neg_of_pos (inv_pos.mpr hpos)),
    neg_neg, Real.inv_rpow hpos.le, ← EReal.coe_neg]

/-- For $q > 1$ and $\delta > 0$, $\ln_{q,\delta}(0) = \bot$. -/
@[simp] lemma qdLog_zero_of_one_lt {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    qdLog q δ 0 = ⊥ := by
  rw [qdLog_def, qLog_zero_of_one_lt hq, EReal.signedPow_bot_of_pos hδ]

/-- For $q < 1$ and $\delta > 0$, $\ln_{q,\delta}(\top) = \top$. -/
@[simp] lemma qdLog_top_of_lt_one {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) :
    qdLog q δ ⊤ = ⊤ := by
  rw [qdLog_def, qLog_top_of_lt_one hq, EReal.signedPow_top_of_pos hδ]

/-- For $q > 1$, $\ln_{q,\delta}(\top) = ((q - 1)^\delta)^{-1}$. -/
@[simp] lemma qdLog_top_of_one_lt {q δ : ℝ} (hq : 1 < q) :
    qdLog q δ ⊤ = ((((q - 1) ^ δ)⁻¹ : ℝ) : EReal) := by
  have hpos : 0 < q - 1 := sub_pos.mpr hq
  rw [qdLog_def, qLog_top_of_one_lt hq, EReal.signedPow_coe_of_pos (inv_pos.mpr hpos),
    Real.inv_rpow hpos.le]

private lemma coe_signedPow_eq {r p : ℝ} (hp : p ≠ 0) :
    (r : EReal).signedPow p = (((SignType.sign r : ℝ) * |r| ^ p : ℝ) : EReal) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [EReal.signedPow_coe_of_neg hr, sign_neg hr, SignType.coe_neg, SignType.coe_one, neg_one_mul,
      abs_of_neg hr, EReal.coe_neg]
  · simp [Real.zero_rpow hp]
  · rw [EReal.signedPow_coe_of_pos hr, sign_pos hr, SignType.coe_one, one_mul, abs_of_pos hr]

/-- Finite positive real evaluation of `qdLog q δ` for $q \ne 1$ and $\delta \ne 0$. -/
lemma qdLog_ofReal_of_pos {q δ x : ℝ} (hq : q ≠ 1) (hδ : δ ≠ 0) (hx : 0 < x) :
    qdLog q δ (ENNReal.ofReal x) =
      (((SignType.sign ((x ^ (1 - q) - 1) / (1 - q)) : ℝ) *
        |(x ^ (1 - q) - 1) / (1 - q)| ^ δ : ℝ) : EReal) := by
  rw [qdLog_def, qLog_ofReal_of_pos hq hx, coe_signedPow_eq hδ]

/-- Finite real evaluation of `qdExp q δ` for $q \ne 1$ and $\delta \ne 0$ when
$1 + (1 - q) |x|_\pm^{\delta^{-1}} > 0$. -/
lemma qdExp_coe_of_pos {q δ x : ℝ} (hq : q ≠ 1) (hδ : δ ≠ 0)
    (hx : 0 < 1 + (1 - q) * ((SignType.sign x : ℝ) * |x| ^ δ⁻¹)) :
    qdExp q δ (x : EReal) =
      ENNReal.ofReal ((1 + (1 - q) * ((SignType.sign x : ℝ) * |x| ^ δ⁻¹)) ^ (1 - q)⁻¹) := by
  rw [qdExp_def, coe_signedPow_eq (inv_ne_zero hδ), qExp_coe_of_pos hq hx]

end CoreDefs

/-! ### 2. Range, equivalence, inversion, and order properties -/

section RangeAndOrder

/-- Range correspondence between $\ln_{q,\delta}$ and $\ln_q$ for $\delta > 0$:
$z \in \mathrm{range}(\ln_{q,\delta}) \iff |z|_\pm^{\delta^{-1}} \in \mathrm{range}(\ln_q)$. -/
theorem mem_range_qdLog_iff_mem_range_qLog {q δ : ℝ} (hδ : 0 < δ) (z : EReal) :
    z ∈ Set.range (qdLog q δ) ↔ z.signedPow δ⁻¹ ∈ Set.range (qLog q) := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [qdLog_def, EReal.signedPow_signedPow_inv _ hδ]
    exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [qdLog_def, hw, EReal.signedPow_inv_signedPow _ hδ]

/-- For $q < 1$ and $\delta > 0$,
$\mathrm{range}(\ln_{q,\delta}) = [-(1 - q)^{-\delta}, \infty]$. -/
theorem range_qdLog_eq_Ici {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) :
    Set.range (qdLog q δ) = Set.Ici ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal) := by
  ext z
  have hpos : 0 < 1 - q := sub_pos.mpr hq
  have hcoe : (((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal)) = ((-(1 - q)⁻¹ : ℝ) : EReal).signedPow δ := by
    rw [EReal.signedPow_coe_of_neg (neg_neg_of_pos (inv_pos.mpr hpos)), neg_neg,
      Real.inv_rpow hpos.le, EReal.coe_neg]
  rw [Set.mem_Ici, mem_range_qdLog_iff_mem_range_qLog hδ, range_qLog_eq_Ici hq, Set.mem_Ici,
    ← EReal.signedPow_le_signedPow_iff hδ, ← hcoe, EReal.signedPow_inv_signedPow _ hδ]

/-- For $q = 1$ and $\delta > 0$, $\mathrm{range}(\ln_{1,\delta}) = [-\infty, \infty]$. -/
theorem range_qdLog_eq_univ {δ : ℝ} (hδ : 0 < δ) :
    Set.range (qdLog 1 δ) = Set.univ := by
  ext z
  simp [mem_range_qdLog_iff_mem_range_qLog hδ, range_qLog_eq_univ]

/-- For $q > 1$ and $\delta > 0$,
$\mathrm{range}(\ln_{q,\delta}) = [-\infty, (q - 1)^{-\delta}]$. -/
theorem range_qdLog_eq_Iic {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    Set.range (qdLog q δ) = Set.Iic ((((q - 1) ^ δ)⁻¹ : ℝ) : EReal) := by
  ext z
  have hpos : 0 < q - 1 := sub_pos.mpr hq
  have hcoe : ((((q - 1) ^ δ)⁻¹ : ℝ) : EReal) = (((q - 1)⁻¹ : ℝ) : EReal).signedPow δ := by
    rw [EReal.signedPow_coe_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le]
  rw [Set.mem_Iic, mem_range_qdLog_iff_mem_range_qLog hδ, range_qLog_eq_Iic hq, Set.mem_Iic,
    ← EReal.signedPow_le_signedPow_iff hδ, ← hcoe, EReal.signedPow_inv_signedPow _ hδ]

private lemma zero_le_one_add_iff_neg_one_le (x : EReal) :
    (0 : EReal) ≤ 1 + x ↔ ((-1 : ℝ) : EReal) ≤ x := by
  induction x with
  | bot =>
    rw [EReal.add_bot]
    exact iff_of_false (by simp) (not_le.mpr (EReal.bot_lt_coe (-1 : ℝ)))
  | coe r =>
    rw [← EReal.coe_one, ← EReal.coe_add, EReal.coe_nonneg, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | top =>
    rw [← EReal.coe_one, EReal.coe_add_top]
    simp

/-- Exact range equivalence (Eq. (15), `main.tex:201–203`): for all $q \in \mathbb{R}$,
$\delta > 0$, and $z \in [-\infty, \infty]$,
$z \in \mathrm{range}(\ln_{q,\delta}) \iff 0 \le 1 + |1 - q|_\pm^\delta z$. -/
theorem mem_range_qdLog_iff (q : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : EReal) :
    z ∈ Set.range (qdLog q δ) ↔ 0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * z := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · have hr : 0 < 1 - q := sub_pos.mpr hlt
    have hrδ : 0 < (1 - q) ^ δ := Real.rpow_pos_of_pos hr δ
    have hpow : ((1 - q : ℝ) : EReal).signedPow δ = (((1 - q) ^ δ : ℝ) : EReal) :=
      EReal.signedPow_coe_of_pos hr
    have hle : (((-1 : ℝ) : EReal) ≤ (((1 - q) ^ δ : ℝ) : EReal) * z) ↔
        ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal) ≤ z := by
      have h := EReal.coe_mul_le_coe_mul_iff hrδ ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal) z
      rwa [← EReal.coe_mul, mul_neg, mul_inv_cancel₀ hrδ.ne'] at h
    rw [range_qdLog_eq_Ici hlt hδ, Set.mem_Ici, hpow, zero_le_one_add_iff_neg_one_le, hle]
  · simp [range_qdLog_eq_univ hδ]
  · have hpos : 0 < q - 1 := sub_pos.mpr hgt
    have hrδ_pos : 0 < (q - 1) ^ δ := Real.rpow_pos_of_pos hpos δ
    have hrδ_neg : -((q - 1) ^ δ) < 0 := neg_neg_of_pos hrδ_pos
    have hpow : ((1 - q : ℝ) : EReal).signedPow δ = ((-((q - 1) ^ δ) : ℝ) : EReal) := by
      rw [EReal.signedPow_coe_of_neg (sub_neg.mpr hgt), show -(1 - q) = q - 1 by ring,
        EReal.coe_neg]
    have hmul : -((q - 1) ^ δ) * ((q - 1) ^ δ)⁻¹ = -1 := by
      rw [neg_mul, mul_inv_cancel₀ hrδ_pos.ne']
    have hle : (((-1 : ℝ) : EReal) ≤ ((-((q - 1) ^ δ) : ℝ) : EReal) * z) ↔
        z ≤ ((((q - 1) ^ δ)⁻¹ : ℝ) : EReal) := by
      have h := EReal.coe_mul_le_coe_mul_iff_of_neg hrδ_neg
        (x := ((((q - 1) ^ δ)⁻¹ : ℝ) : EReal)) (y := z)
      rwa [← EReal.coe_mul, hmul] at h
    rw [range_qdLog_eq_Iic hgt hδ, Set.mem_Iic, hpow, zero_le_one_add_iff_neg_one_le, hle]

/-- Left-inverse identity $\exp_{q,\delta}(\ln_{q,\delta} z) = z$ for all $\delta > 0$ and
$z \in [0, \infty]$. -/
@[simp, grind =] theorem qdExp_qdLog {q δ : ℝ} (hδ : 0 < δ) (z : ℝ≥0∞) :
    qdExp q δ (qdLog q δ z) = z := by
  rw [qdExp_def, qdLog_def, EReal.signedPow_signedPow_inv _ hδ, qExp_qLog]

/-- Right-inverse identity $\ln_{q,\delta}(\exp_{q,\delta} z) = z$ for $\delta > 0$ and
$z \in \mathrm{range}(\ln_{q,\delta})$. -/
theorem qdLog_qdExp {q δ : ℝ} (hδ : 0 < δ) {z : EReal} (hz : z ∈ Set.range (qdLog q δ)) :
    qdLog q δ (qdExp q δ z) = z := by
  have hz' : z.signedPow δ⁻¹ ∈ Set.range (qLog q) :=
    (mem_range_qdLog_iff_mem_range_qLog hδ z).mp hz
  rw [qdLog_def, qdExp_def, qLog_qExp hz', EReal.signedPow_inv_signedPow _ hδ]

/-- For every $q \in \mathbb{R}$ and $\delta > 0$, $\ln_{q,\delta}$ is strictly increasing on
$[0, \infty]$. -/
theorem qdLog_strictMono (q : ℝ) {δ : ℝ} (hδ : 0 < δ) : StrictMono (qdLog q δ) := by
  intro x y hxy
  rw [qdLog_def, qdLog_def]
  exact EReal.signedPow_strictMono hδ (qLog_strictMono q hxy)

/-- For every $q \in \mathbb{R}$ and $\delta > 0$, $\ln_{q,\delta}$ is monotone on $[0, \infty]$. -/
theorem qdLog_monotone (q : ℝ) {δ : ℝ} (hδ : 0 < δ) : Monotone (qdLog q δ) :=
  (qdLog_strictMono q hδ).monotone

/-- For every $q \in \mathbb{R}$ and $\delta > 0$, $\ln_{q,\delta}$ is injective on $[0, \infty]$.
-/
theorem qdLog_injective (q : ℝ) {δ : ℝ} (hδ : 0 < δ) : Function.Injective (qdLog q δ) :=
  (qdLog_strictMono q hδ).injective

/-- Order reflection $\ln_{q,\delta} x \le \ln_{q,\delta} y \iff x \le y$ for $\delta > 0$. -/
@[simp] theorem qdLog_le_qdLog_iff {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞} :
    qdLog q δ x ≤ qdLog q δ y ↔ x ≤ y :=
  (qdLog_strictMono q hδ).le_iff_le

/-- Strict order reflection $\ln_{q,\delta} x < \ln_{q,\delta} y \iff x < y$ for $\delta > 0$. -/
@[simp] theorem qdLog_lt_qdLog_iff {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞} :
    qdLog q δ x < qdLog q δ y ↔ x < y :=
  (qdLog_strictMono q hδ).lt_iff_lt

/-- Injectivity equivalence $\ln_{q,\delta} x = \ln_{q,\delta} y \iff x = y$ for $\delta > 0$. -/
@[simp] theorem qdLog_eq_qdLog_iff {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞} :
    qdLog q δ x = qdLog q δ y ↔ x = y :=
  (qdLog_injective q hδ).eq_iff

/-- Sign equivalence $\ln_{q,\delta} x \le 0 \iff x \le 1$ for $\delta > 0$. -/
@[simp] theorem qdLog_le_zero_iff {q δ : ℝ} (hδ : 0 < δ) {x : ℝ≥0∞} :
    qdLog q δ x ≤ 0 ↔ x ≤ 1 := by
  simpa only [qdLog_one_right] using qdLog_le_qdLog_iff hδ (q := q) (x := x) (y := 1)

/-- Sign equivalence $0 \le \ln_{q,\delta} x \iff 1 \le x$ for $\delta > 0$. -/
@[simp] theorem zero_le_qdLog_iff {q δ : ℝ} (hδ : 0 < δ) {x : ℝ≥0∞} :
    0 ≤ qdLog q δ x ↔ 1 ≤ x := by
  simpa only [qdLog_one_right] using qdLog_le_qdLog_iff hδ (q := q) (x := 1) (y := x)

/-- Strict sign equivalence $\ln_{q,\delta} x < 0 \iff x < 1$ for $\delta > 0$. -/
@[simp] theorem qdLog_lt_zero_iff {q δ : ℝ} (hδ : 0 < δ) {x : ℝ≥0∞} :
    qdLog q δ x < 0 ↔ x < 1 := by
  simpa only [qdLog_one_right] using qdLog_lt_qdLog_iff hδ (q := q) (x := x) (y := 1)

/-- Strict sign equivalence $0 < \ln_{q,\delta} x \iff 1 < x$ for $\delta > 0$. -/
@[simp] theorem zero_lt_qdLog_iff {q δ : ℝ} (hδ : 0 < δ) {x : ℝ≥0∞} :
    0 < qdLog q δ x ↔ 1 < x := by
  simpa only [qdLog_one_right] using qdLog_lt_qdLog_iff hδ (q := q) (x := 1) (y := x)

/-- On $\mathrm{range}(\ln_{q,\delta})$, $\exp_{q,\delta}$ is strictly increasing for $\delta > 0$.
-/
theorem qdExp_strictMonoOn (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (qdExp q δ) (Set.range (qdLog q δ)) := by
  rintro a ⟨x, rfl⟩ b ⟨y, rfl⟩ hab
  rw [qdExp_qdLog hδ, qdExp_qdLog hδ]
  exact (qdLog_lt_qdLog_iff hδ).mp hab

end RangeAndOrder

/-! ### 3. Exponential multiplication identity, entropic nonadditivity, and source divergences -/

section MulAndNonadditivity

private lemma qLog_mul_of_pos_of_lt_top {q : ℝ} {a b : ℝ≥0∞} (ha0 : 0 < a) (hatop : a < ⊤)
    (hb0 : 0 < b) (hbtop : b < ⊤) :
    qLog q (a * b) = qLog q a + qLog q b + ((1 - q : ℝ) : EReal) * (qLog q a * qLog q b) := by
  by_cases hq : q = 1
  · subst hq
    simp [ENNReal.log_mul_add]
  · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' hatop.ne
    have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0.ne' hbtop.ne
    have hab_pos : 0 < a.toReal * b.toReal := mul_pos ha_pos hb_pos
    rw [← ENNReal.ofReal_toReal hatop.ne, ← ENNReal.ofReal_toReal hbtop.ne,
      ← ENNReal.ofReal_mul ha_pos.le, qLog_ofReal_of_pos hq ha_pos, qLog_ofReal_of_pos hq hb_pos,
      qLog_ofReal_of_pos hq hab_pos]
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rw [Real.mul_rpow ha_pos.le hb_pos.le]
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    field_simp [hne]; ring

private lemma qLog_add_mul_eq_qLog_mul_of_mem_zero_left {q : ℝ} (hq : q ≠ 1) {b : ℝ≥0∞}
    (h : qLog q 0 + qLog q b + ((1 - q : ℝ) : EReal) * (qLog q 0 * qLog q b) ∈
      Set.range (qLog q)) :
    qLog q 0 + qLog q b + ((1 - q : ℝ) : EReal) * (qLog q 0 * qLog q b) = qLog q (0 * b) := by
  rw [zero_mul]
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rcases ENNReal.trichotomy b with rfl | rfl | hbpos
    · rw [qLog_zero_of_lt_one hlt]
      simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      field_simp [hne]; ring
    · exfalso
      rw [qLog_zero_of_lt_one hlt, qLog_top_of_lt_one hlt,
        EReal.coe_mul_top_of_neg (neg_neg_of_pos (inv_pos.mpr (sub_pos.mpr hlt))),
        EReal.coe_mul_bot_of_pos (sub_pos.mpr hlt), EReal.coe_add_top, EReal.add_bot] at h
      rw [range_qLog_eq_Ici hlt, Set.mem_Ici] at h
      exact not_le_of_gt (EReal.bot_lt_coe _) h
    · have hbtop : b ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hbpos).2.ne
      rw [← ENNReal.ofReal_toReal hbtop, qLog_zero_of_lt_one hlt, qLog_ofReal_of_pos hq hbpos]
      simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      field_simp [hne]; ring
  · simp [qLog_zero_of_one_lt hgt]

private lemma qLog_add_mul_eq_qLog_mul_of_mem_top_left {q : ℝ} (hq : q ≠ 1) {b : ℝ≥0∞}
    (h : qLog q ⊤ + qLog q b + ((1 - q : ℝ) : EReal) * (qLog q ⊤ * qLog q b) ∈
      Set.range (qLog q)) :
    qLog q ⊤ + qLog q b + ((1 - q : ℝ) : EReal) * (qLog q ⊤ * qLog q b) = qLog q (⊤ * b) := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rcases lt_trichotomy b 1 with hb1 | rfl | hb1
    · exfalso
      have hneg : qLog q b < 0 := qLog_lt_zero_iff.mpr hb1
      rw [qLog_top_of_lt_one hlt, EReal.top_mul_of_neg hneg,
        EReal.coe_mul_bot_of_pos (sub_pos.mpr hlt), EReal.add_bot] at h
      rw [range_qLog_eq_Ici hlt, Set.mem_Ici] at h
      exact not_le_of_gt (EReal.bot_lt_coe _) h
    · simp [qLog_top_of_lt_one hlt]
    · have hbne : b ≠ 0 := (zero_lt_one.trans hb1).ne'
      have hpos : 0 < qLog q b := zero_lt_qLog_iff.mpr hb1
      have hne_bot : qLog q b ≠ ⊥ := by
        intro hbot
        rw [hbot] at hpos
        exact not_lt_of_ge bot_le hpos
      rw [ENNReal.top_mul hbne, qLog_top_of_lt_one hlt, EReal.top_add_of_ne_bot hne_bot,
        EReal.top_mul_of_pos hpos, EReal.coe_mul_top_of_pos (sub_pos.mpr hlt), EReal.top_add_top]
  · rcases eq_or_ne b 0 with rfl | hbne
    · simp [qLog_zero_of_one_lt hgt]
    · rw [ENNReal.top_mul hbne]
      rcases ENNReal.trichotomy b with hzero | rfl | hbpos
      · exact absurd hzero hbne
      · rw [qLog_top_of_one_lt hgt]
        simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
        field_simp [hne]; ring
      · have hbtop : b ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hbpos).2.ne
        rw [← ENNReal.ofReal_toReal hbtop, qLog_top_of_one_lt hgt, qLog_ofReal_of_pos hq hbpos]
        simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
        field_simp [hne]; ring

private lemma qLog_add_mul_eq_qLog_mul_of_mem {q : ℝ} {a b : ℝ≥0∞}
    (h : qLog q a + qLog q b + ((1 - q : ℝ) : EReal) * (qLog q a * qLog q b) ∈
      Set.range (qLog q)) :
    qLog q a + qLog q b + ((1 - q : ℝ) : EReal) * (qLog q a * qLog q b) = qLog q (a * b) := by
  by_cases hq : q = 1
  · subst hq; simp [ENNReal.log_mul_add]
  · rcases ENNReal.trichotomy a with rfl | rfl | ha
    · exact qLog_add_mul_eq_qLog_mul_of_mem_zero_left hq h
    · exact qLog_add_mul_eq_qLog_mul_of_mem_top_left hq h
    · rcases ENNReal.trichotomy b with rfl | rfl | hb
      · rw [add_comm (qLog q a) (qLog q 0), mul_comm (qLog q a) (qLog q 0)] at h ⊢
        rw [mul_comm a 0]
        exact qLog_add_mul_eq_qLog_mul_of_mem_zero_left hq h
      · rw [add_comm (qLog q a) (qLog q ⊤), mul_comm (qLog q a) (qLog q ⊤)] at h ⊢
        rw [mul_comm a ⊤]
        exact qLog_add_mul_eq_qLog_mul_of_mem_top_left hq h
      · have ha0 := (ENNReal.toReal_pos_iff.mp ha).1
        have hatop := (ENNReal.toReal_pos_iff.mp ha).2
        have hb0 := (ENNReal.toReal_pos_iff.mp hb).1
        have hbtop := (ENNReal.toReal_pos_iff.mp hb).2
        exact (qLog_mul_of_pos_of_lt_top ha0 hatop hb0 hbtop).symm

/-- Multiplication identity for $\exp_{q,\delta}$ (`main.tex:210–217`): for $\delta > 0$ and
$x, y, \bigl(|x|_\pm^{1/\delta} + |y|_\pm^{1/\delta} + (1 - q)|xy|_\pm^{1/\delta}\bigr)_\pm^\delta
\in \mathrm{range}(\ln_{q,\delta})$,
$\exp_{q,\delta}(x) \exp_{q,\delta}(y) = \exp_{q,\delta}\bigl((|x|_\pm^{1/\delta} +
|y|_\pm^{1/\delta} + (1 - q)|xy|_\pm^{1/\delta})_\pm^\delta\bigr)$. -/
theorem qdExp_mul_qdExp {q δ : ℝ} (hδ : 0 < δ) {x y : EReal}
    (hx : x ∈ Set.range (qdLog q δ)) (hy : y ∈ Set.range (qdLog q δ))
    (hxy : (x.signedPow δ⁻¹ + y.signedPow δ⁻¹ +
      ((1 - q : ℝ) : EReal) * (x * y).signedPow δ⁻¹).signedPow δ ∈ Set.range (qdLog q δ)) :
    qdExp q δ x * qdExp q δ y =
      qdExp q δ ((x.signedPow δ⁻¹ + y.signedPow δ⁻¹ +
        ((1 - q : ℝ) : EReal) * (x * y).signedPow δ⁻¹).signedPow δ) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  have hmem : qLog q a + qLog q b + ((1 - q : ℝ) : EReal) * (qLog q a * qLog q b) ∈
      Set.range (qLog q) := by
    rw [qdLog_def, qdLog_def, EReal.signedPow_signedPow_inv _ hδ,
      EReal.signedPow_signedPow_inv _ hδ, EReal.signedPow_mul,
      EReal.signedPow_signedPow_inv _ hδ, EReal.signedPow_signedPow_inv _ hδ,
      mem_range_qdLog_iff_mem_range_qLog hδ, EReal.signedPow_signedPow_inv _ hδ] at hxy
    exact hxy
  rw [qdExp_qdLog hδ, qdExp_qdLog hδ, qdExp_def, EReal.signedPow_signedPow_inv _ hδ,
    qdLog_def, qdLog_def, EReal.signedPow_signedPow_inv _ hδ,
    EReal.signedPow_signedPow_inv _ hδ, EReal.signedPow_mul,
    EReal.signedPow_signedPow_inv _ hδ, EReal.signedPow_signedPow_inv _ hδ,
    qLog_add_mul_eq_qLog_mul_of_mem hmem, qExp_qLog]

/-- **Counterexample to the unsigned outer power** (`main.tex:210–217`): replacing the outer signed
power $|\cdot|_\pm^\delta$ in the exponential multiplication formula by the printed unsigned power
$(\cdot)^\delta$ fails even when all range hypotheses hold. At $(q, \delta, x, y) = (2, 2, -1, 0)$,
all three expressions lie in $\mathrm{range}(\ln_{2,2}) = [-\infty, 1]$, yet
$\exp_{2,2}(-1) \exp_{2,2}(0) = 1/2 \ne \top = \exp_{2,2}((-1)^2)$. -/
theorem erratum_qdExp_mul_qdExp_unsigned_pow_witness :
    (-1 : EReal) ∈ Set.range (qdLog 2 2) ∧
      (0 : EReal) ∈ Set.range (qdLog 2 2) ∧
      (((-1 : EReal).signedPow 2⁻¹ + (0 : EReal).signedPow 2⁻¹ +
        ((1 - 2 : ℝ) : EReal) * ((-1 : EReal) * 0).signedPow 2⁻¹) ^ (2 : ℕ)) ∈
        Set.range (qdLog 2 2) ∧
      qdExp 2 2 (-1) * qdExp 2 2 0 = (1 / 2 : ℝ≥0∞) ∧
      qdExp 2 2 (((-1 : EReal).signedPow 2⁻¹ + (0 : EReal).signedPow 2⁻¹ +
        ((1 - 2 : ℝ) : EReal) * ((-1 : EReal) * 0).signedPow 2⁻¹) ^ (2 : ℕ)) = ⊤ ∧
      qdExp 2 2 (-1) * qdExp 2 2 0 ≠
        qdExp 2 2 (((-1 : EReal).signedPow 2⁻¹ + (0 : EReal).signedPow 2⁻¹ +
          ((1 - 2 : ℝ) : EReal) * ((-1 : EReal) * 0).signedPow 2⁻¹) ^ (2 : ℕ)) := by
  have hmem : ∀ z : EReal, z ≤ (1 : EReal) → z ∈ Set.range (qdLog 2 2) := fun z hz ↦ by
    have htop : ((((2 - 1 : ℝ) ^ (2 : ℝ))⁻¹ : ℝ) : EReal) = 1 := by norm_num
    rw [range_qdLog_eq_Iic (by norm_num) (by norm_num), Set.mem_Iic, htop]
    exact hz
  have hm1_pow : (-1 : EReal).signedPow 2⁻¹ = -1 := by
    rw [EReal.signedPow_neg, EReal.signedPow_one_base]
  have hinner : (-1 : EReal).signedPow 2⁻¹ + (0 : EReal).signedPow 2⁻¹ +
      ((1 - 2 : ℝ) : EReal) * ((-1 : EReal) * 0).signedPow 2⁻¹ = (-1 : EReal) := by
    rw [hm1_pow, mul_zero, EReal.signedPow_zero, mul_zero, add_zero, add_zero]
  have hsq : (-1 : EReal) ^ (2 : ℕ) = 1 := by simp [sq]
  have hlhs : qdExp 2 2 (-1) * qdExp 2 2 0 = (1 / 2 : ℝ≥0∞) := by
    rw [qdExp_zero, mul_one, qdExp_def, hm1_pow, qExp_of_ne_one (by norm_num),
      ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
    norm_num [ENNReal.rpow_neg_one]
  have hrhs : qdExp 2 2 (((-1 : EReal).signedPow 2⁻¹ + (0 : EReal).signedPow 2⁻¹ +
      ((1 - 2 : ℝ) : EReal) * ((-1 : EReal) * 0).signedPow 2⁻¹) ^ (2 : ℕ)) = ⊤ := by
    rw [hinner, hsq, qdExp_def, EReal.signedPow_one_base, qExp_of_ne_one (by norm_num),
      ← EReal.coe_one, ← EReal.coe_mul, ← EReal.coe_add]
    have hzero : (((1 + (1 - 2) * 1 : ℝ) : EReal)).toENNReal = 0 := by norm_num
    rw [hzero, ENNReal.zero_rpow_of_neg (by norm_num)]
  have hm1_le : (-1 : EReal) ≤ 1 := by
    rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    norm_num
  refine ⟨hmem (-1) hm1_le, hmem 0 (by norm_num), ?_, hlhs, hrhs, ?_⟩
  · rw [hinner, hsq]
    exact hmem 1 le_rfl
  · rw [hlhs, hrhs]
    norm_num

/-- Nonadditive multiplication law for $\ln_{q,\delta}$ on $(0, \infty)$:
for $\delta > 0$ and $0 < x, y < \infty$,
$\ln_{q,\delta}(xy) = \bigl(|\ln_{q,\delta} x|_\pm^{1/\delta} + |\ln_{q,\delta} y|_\pm^{1/\delta} +
(1 - q)|\ln_{q,\delta} x \ln_{q,\delta} y|_\pm^{1/\delta}\bigr)_\pm^\delta$. -/
theorem qdLog_mul {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx0 : 0 < x) (hxtop : x < ⊤) (hy0 : 0 < y) (hytop : y < ⊤) :
    qdLog q δ (x * y) = ((qdLog q δ x).signedPow δ⁻¹ + (qdLog q δ y).signedPow δ⁻¹ +
      ((1 - q : ℝ) : EReal) * (qdLog q δ x * qdLog q δ y).signedPow δ⁻¹).signedPow δ := by
  simp only [qdLog_def, EReal.signedPow_mul, EReal.signedPow_signedPow_inv _ hδ]
  rw [qLog_mul_of_pos_of_lt_top hx0 hxtop hy0 hytop]

/-- **Counterexample to universal nonadditivity (trivial neutral factor)**:
$\ln_{q,\delta}(1 \cdot y) = \ln_{q,\delta}(1) + \ln_{q,\delta}(y)$ for every
$q, \delta \in \mathbb{R}$ and $y \in [0, \infty]$. -/
theorem qdLog_one_mul (q δ : ℝ) (y : ℝ≥0∞) :
    qdLog q δ (1 * y) = qdLog q δ 1 + qdLog q δ y := by
  rw [one_mul, qdLog_one_right, zero_add]

/-- **Counterexample to universal nonadditivity (`(q, δ) = (1, 2)`, reciprocal factors)**:
$\ln_{1,2}(2 \cdot (1/2)) = 0 = \ln_{1,2}(2) + \ln_{1,2}(1/2)$ with $0 < 2, 1/2 < \infty$. -/
theorem erratum_qdLog_mul_eq_add_one_two :
    qdLog 1 2 ((2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2)) =
      qdLog 1 2 2 + qdLog 1 2 (ENNReal.ofReal (1 / 2)) := by
  have hprod : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hlog2 : ENNReal.log (2 : ℝ≥0∞) = ((Real.log 2 : ℝ) : EReal) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos (by norm_num)]
  have hlog_half : ENNReal.log (ENNReal.ofReal (1 / 2)) = ((-Real.log 2 : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (by norm_num), one_div, Real.log_inv]
  rw [hprod, qdLog_one_right, qdLog_one_left, qdLog_one_left, hlog2, hlog_half,
    EReal.signedPow_coe_of_pos (Real.log_pos (by norm_num)),
    EReal.signedPow_coe_of_neg (neg_neg_of_pos (Real.log_pos (by norm_num))), neg_neg,
    ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

/-- **Counterexample to universal nonadditivity (`(q, δ) = (0, 1/2)`, factors above `1`)**:
$\ln_{0,1/2}(3 \cdot 3) = \sqrt{8} = \sqrt{2} + \sqrt{2} = \ln_{0,1/2}(3) + \ln_{0,1/2}(3)$. -/
theorem erratum_qdLog_mul_eq_add_zero_half :
    qdLog 0 (1 / 2) ((3 : ℝ≥0∞) * 3) = qdLog 0 (1 / 2) 3 + qdLog 0 (1 / 2) 3 := by
  have h3 : qdLog 0 (1 / 2) 3 = ((Real.sqrt 2 : ℝ) : EReal) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, qdLog_def,
      qLog_ofReal_of_pos zero_ne_one (by norm_num)]
    norm_num [EReal.signedPow_coe_of_pos, Real.sqrt_eq_rpow]
  have h9 : qdLog 0 (1 / 2) ((3 : ℝ≥0∞) * 3) = ((Real.sqrt 8 : ℝ) : EReal) := by
    rw [show (3 : ℝ≥0∞) * 3 = ENNReal.ofReal 9 by norm_num, qdLog_def,
      qLog_ofReal_of_pos zero_ne_one (by norm_num)]
    norm_num [EReal.signedPow_coe_of_pos, Real.sqrt_eq_rpow]
  rw [h3, h9, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  linarith

/-- **Repaired nonadditivity**: for every $(q, \delta) \ne (1, 1)$ with $\delta > 0$, there exist
$x, y \in (0, \infty)$ such that $\ln_{q,\delta}(xy) \ne \ln_{q,\delta}(x) + \ln_{q,\delta}(y)$. -/
theorem exists_qdLog_mul_ne_add {q δ : ℝ} (hδ : 0 < δ) (hqδ : (q, δ) ≠ (1, 1)) :
    ∃ x y : ℝ≥0∞, 0 < x ∧ x < ⊤ ∧ 0 < y ∧ y < ⊤ ∧
      qdLog q δ (x * y) ≠ qdLog q δ x + qdLog q δ y := by
  by_contra hall
  push Not at hall
  have h22 : qdLog q δ ((2 : ℝ≥0∞) * 2) = qdLog q δ 2 + qdLog q δ 2 :=
    hall 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 : qdLog q δ ((4 : ℝ≥0∞) * 4) = qdLog q δ 4 + qdLog q δ 4 :=
    hall 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hq : q = 1
  · subst hq
    have hδ1 : δ ≠ 1 := fun h ↦ hqδ (Prod.ext rfl h)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hqd2 : qdLog 1 δ 2 = (((Real.log 2) ^ δ : ℝ) : EReal) := by
      rw [qdLog_one_left, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.log_ofReal_of_pos (by norm_num), EReal.signedPow_coe_of_pos hl2]
    have hqd4 : qdLog 1 δ ((2 : ℝ≥0∞) * 2) = (((2 * Real.log 2) ^ δ : ℝ) : EReal) := by
      rw [show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num, qdLog_one_left,
        ENNReal.log_ofReal_of_pos (by norm_num),
        show Real.log 4 = 2 * Real.log 2 by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num,
        EReal.signedPow_coe_of_pos (by positivity)]
    rw [hqd4, hqd2, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      Real.mul_rpow (by norm_num) hl2.le] at h22
    have hpow2 : (2 : ℝ) ^ δ = (2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have hpos : 0 < (Real.log 2) ^ δ := Real.rpow_pos_of_pos hl2 δ
      nlinarith
    exact hδ1 ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow2)
  · set t : ℝ := (2 : ℝ) ^ (1 - q)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
    have h4_rpow : (4 : ℝ) ^ (1 - q) = t * t := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    have h16_rpow : (16 : ℝ) ^ (1 - q) = (t * t) * (t * t) := by
      rw [show (16 : ℝ) = 4 * 4 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), h4_rpow]
    have hqd_pos : ∀ (n : ℝ≥0∞) (r : ℝ), 1 < n → n = ENNReal.ofReal r → 0 < r →
        qdLog q δ n = ((((r ^ (1 - q) - 1) / (1 - q)) ^ δ : ℝ) : EReal) := by
      intro n r hn1 hnr hrpos
      have hqlog_pos : 0 < (r ^ (1 - q) - 1) / (1 - q) := by
        have hpos : (0 : EReal) < qLog q n := zero_lt_qLog_iff.mpr hn1
        rwa [hnr, qLog_ofReal_of_pos hq hrpos, EReal.coe_pos] at hpos
      rw [qdLog_def, hnr, qLog_ofReal_of_pos hq hrpos, EReal.signedPow_coe_of_pos hqlog_pos]
    have h2 : qdLog q δ 2 = ((((t - 1) / (1 - q)) ^ δ : ℝ) : EReal) :=
      hqd_pos 2 2 (by norm_num) (by norm_num) (by norm_num)
    have h4 : qdLog q δ 4 = ((((t * t - 1) / (1 - q)) ^ δ : ℝ) : EReal) := by
      simpa [h4_rpow] using hqd_pos 4 4 (by norm_num) (by norm_num) (by norm_num)
    have h16 : qdLog q δ 16 = (((((t * t) * (t * t) - 1) / (1 - q)) ^ δ : ℝ) : EReal) := by
      simpa [h16_rpow] using hqd_pos 16 16 (by norm_num) (by norm_num) (by norm_num)
    have ha2_pos : 0 < (t - 1) / (1 - q) := by
      have h : (0 : EReal) < qLog q 2 := zero_lt_qLog_iff.mpr (by norm_num)
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, qLog_ofReal_of_pos hq (by norm_num),
        EReal.coe_pos] at h
      exact h
    have ha4_pos : 0 < (t * t - 1) / (1 - q) := by
      have h : (0 : EReal) < qLog q 4 := zero_lt_qLog_iff.mpr (by norm_num)
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, qLog_ofReal_of_pos hq (by norm_num),
        h4_rpow, EReal.coe_pos] at h
      exact h
    have hfact2 : (t * t - 1) / (1 - q) = (t + 1) * ((t - 1) / (1 - q)) := by ring
    have hfact4 : ((t * t) * (t * t) - 1) / (1 - q) =
        (t * t + 1) * ((t * t - 1) / (1 - q)) := by ring
    rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num, h4, h2, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      hfact2, Real.mul_rpow (by positivity) ha2_pos.le] at h22
    rw [show (4 : ℝ≥0∞) * 4 = 16 by norm_num, h16, h4, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      hfact4, Real.mul_rpow (by positivity) ha4_pos.le] at h44
    have ht1 : (t + 1) ^ δ = 2 := by
      have hp : 0 < ((t - 1) / (1 - q)) ^ δ := Real.rpow_pos_of_pos ha2_pos δ
      nlinarith
    have ht2 : (t * t + 1) ^ δ = 2 := by
      have hp : 0 < ((t * t - 1) / (1 - q)) ^ δ := Real.rpow_pos_of_pos ha4_pos δ
      nlinarith
    have hteq : t + 1 = t * t + 1 :=
      (Real.rpow_left_inj (by positivity) (by positivity) hδ.ne').mp (ht1.trans ht2.symm)
    have ht_one : t = 1 := by nlinarith
    have h1q : 1 - q = 0 :=
      (Real.rpow_right_inj (x := (2 : ℝ)) (by norm_num) (by norm_num)).mp
        (by simpa [t, Real.rpow_zero] using ht_one)
    exact hq (by linarith)

private lemma qLog_pos_real_of_one_lt {q : ℝ} (hq : q ≠ 1) {x : ℝ≥0∞}
    (hx1 : 1 < x) (hxtop : x < ⊤) :
    qLog q x = (((x.toReal ^ (1 - q) - 1) / (1 - q) : ℝ) : EReal) ∧
      0 < (x.toReal ^ (1 - q) - 1) / (1 - q) := by
  have hx_pos : 0 < x.toReal := ENNReal.toReal_pos (zero_lt_one.trans hx1).ne' hxtop.ne
  have heq : qLog q x = (((x.toReal ^ (1 - q) - 1) / (1 - q) : ℝ) : EReal) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hxtop.ne]
    exact qLog_ofReal_of_pos hq hx_pos
  have hpos : 0 < (x.toReal ^ (1 - q) - 1) / (1 - q) := by
    have h0 : (0 : EReal) < qLog q x := zero_lt_qLog_iff.mpr hx1
    rwa [heq, EReal.coe_pos] at h0
  exact ⟨heq, hpos⟩

/-- Strict superadditivity of $\ln_{q,1} = \ln_q$ on $(1, \infty)$ for $q < 1$:
$\ln_{q,1}(x) + \ln_{q,1}(y) < \ln_{q,1}(xy)$. -/
theorem qdLog_add_lt_qdLog_mul_of_lt_one {q : ℝ} (hq : q < 1) {x y : ℝ≥0∞}
    (hx1 : 1 < x) (hxtop : x < ⊤) (hy1 : 1 < y) (hytop : y < ⊤) :
    qdLog q 1 x + qdLog q 1 y < qdLog q 1 (x * y) := by
  obtain ⟨hx_eq, hx_pos⟩ := qLog_pos_real_of_one_lt hq.ne hx1 hxtop
  obtain ⟨hy_eq, hy_pos⟩ := qLog_pos_real_of_one_lt hq.ne hy1 hytop
  rw [qdLog_one_right_exp, qdLog_one_right_exp, qdLog_one_right_exp,
    qLog_mul_of_pos_of_lt_top (zero_lt_one.trans hx1) hxtop (zero_lt_one.trans hy1) hytop,
    hx_eq, hy_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  have hterm : 0 < (1 - q) * (((x.toReal ^ (1 - q) - 1) / (1 - q)) *
      ((y.toReal ^ (1 - q) - 1) / (1 - q))) :=
    mul_pos (sub_pos.mpr hq) (mul_pos hx_pos hy_pos)
  linarith

/-- Strict subadditivity of $\ln_{q,1} = \ln_q$ on $(1, \infty)$ for $q > 1$:
$\ln_{q,1}(xy) < \ln_{q,1}(x) + \ln_{q,1}(y)$. -/
theorem qdLog_mul_lt_qdLog_add_of_one_lt {q : ℝ} (hq : 1 < q) {x y : ℝ≥0∞}
    (hx1 : 1 < x) (hxtop : x < ⊤) (hy1 : 1 < y) (hytop : y < ⊤) :
    qdLog q 1 (x * y) < qdLog q 1 x + qdLog q 1 y := by
  obtain ⟨hx_eq, hx_pos⟩ := qLog_pos_real_of_one_lt hq.ne' hx1 hxtop
  obtain ⟨hy_eq, hy_pos⟩ := qLog_pos_real_of_one_lt hq.ne' hy1 hytop
  rw [qdLog_one_right_exp, qdLog_one_right_exp, qdLog_one_right_exp,
    qLog_mul_of_pos_of_lt_top (zero_lt_one.trans hx1) hxtop (zero_lt_one.trans hy1) hytop,
    hx_eq, hy_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  have hterm : (1 - q) * (((x.toReal ^ (1 - q) - 1) / (1 - q)) *
      ((y.toReal ^ (1 - q) - 1) / (1 - q))) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hq) (mul_pos hx_pos hy_pos)
  linarith

end MulAndNonadditivity

/-! ### 4. The $(q, \delta)$-product and range-cutoff counterexamples -/

section QDProduct

/-- Commutativity $x \otimes_{q,\delta} y = y \otimes_{q,\delta} x$. -/
@[grind =] theorem qdProd_comm (q δ : ℝ) (x y : ℝ≥0∞) : qdProd q δ x y = qdProd q δ y x := by
  by_cases h : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ)
  · have h' : qdLog q δ y + qdLog q δ x ∈ Set.range (qdLog q δ) := by rwa [add_comm]
    rw [qdProd_of_mem h, qdProd_of_mem h', add_comm (qdLog q δ x) (qdLog q δ y)]
  · have h' : qdLog q δ y + qdLog q δ x ∉ Set.range (qdLog q δ) := by rwa [add_comm]
    rw [qdProd_of_not_mem h, qdProd_of_not_mem h']

/-- Left neutral element $1 \otimes_{q,\delta} y = y$ for all $\delta > 0$ and
$y \in [0, \infty]$. -/
@[simp, grind =] theorem qdProd_one_left {q δ : ℝ} (hδ : 0 < δ) (y : ℝ≥0∞) :
    qdProd q δ 1 y = y := by
  have hmem : qdLog q δ 1 + qdLog q δ y ∈ Set.range (qdLog q δ) := by
    rw [qdLog_one_right, zero_add]
    exact ⟨y, rfl⟩
  rw [qdProd_of_mem hmem, qdLog_one_right, zero_add, qdExp_qdLog hδ]

/-- Right neutral element $x \otimes_{q,\delta} 1 = x$ (Eq. (20), `main.tex:268–270`) for all
$\delta > 0$ and $x \in [0, \infty]$. -/
@[simp, grind =] theorem qdProd_one_right {q δ : ℝ} (hδ : 0 < δ) (x : ℝ≥0∞) :
    qdProd q δ x 1 = x := by
  rw [qdProd_comm, qdProd_one_left hδ]

/-- At $\delta = 1$, $x \otimes_{q,1} y = x \otimes_q y$. -/
@[simp, grind =] theorem qdProd_one_right_exp (q : ℝ) (x y : ℝ≥0∞) :
    qdProd q 1 x y = qProd q x y := by
  have hrange : Set.range (qdLog q 1) = Set.range (qLog q) := by
    ext z
    simp [qdLog_one_right_exp]
  rw [qdProd_def, qProd_def, hrange, qdLog_one_right_exp, qdLog_one_right_exp, qdExp_one_right_exp]

/-- At $(q, \delta) = (1, 1)$, $x \otimes_{1,1} y = x y$ unconditionally in $[0, \infty]$. -/
@[grind =] theorem qdProd_one_one (x y : ℝ≥0∞) : qdProd 1 1 x y = x * y := by
  simp

/-- Logarithm law $\ln_{q,\delta}(x \otimes_{q,\delta} y) = \ln_{q,\delta} x + \ln_{q,\delta} y$
for $\delta > 0$ when $\ln_{q,\delta} x + \ln_{q,\delta} y \in \mathrm{range}(\ln_{q,\delta})$. -/
theorem qdLog_qdProd {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (h : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ)) :
    qdLog q δ (qdProd q δ x y) = qdLog q δ x + qdLog q δ y := by
  rw [qdProd_of_mem h, qdLog_qdExp hδ h]

/-- Range membership criterion (Eq. (18), `main.tex:241–245`): for $\delta > 0$,
$\ln_{q,\delta} x + \ln_{q,\delta} y \in \mathrm{range}(\ln_{q,\delta}) \iff
0 \le 1 + |1 - q|_\pm^\delta (\ln_{q,\delta} x + \ln_{q,\delta} y)$. -/
theorem mem_range_add_qdLog_iff {q δ : ℝ} (hδ : 0 < δ) (x y : ℝ≥0∞) :
    qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ) ↔
      0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * (qdLog q δ x + qdLog q δ y) :=
  mem_range_qdLog_iff q hδ (qdLog q δ x + qdLog q δ y)

/-- Explicit logarithm law for $\otimes_{q,\delta}$ (`main.tex:258`): for $\delta > 0$ and
$x, y \in [0, \infty]$ with $0 \le 1 + |1 - q|_\pm^\delta (\ln_{q,\delta} x + \ln_{q,\delta} y)$,
$\ln_{q,\delta}(x \otimes_{q,\delta} y) = \ln_{q,\delta} x + \ln_{q,\delta} y$. -/
theorem qdLog_qdProd_of_nonneg {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (h : 0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * (qdLog q δ x + qdLog q δ y)) :
    qdLog q δ (qdProd q δ x y) = qdLog q δ x + qdLog q δ y :=
  qdLog_qdProd hδ ((mem_range_add_qdLog_iff hδ x y).mpr h)

/-- Exponential-sum law $\exp_{q,\delta}(a) \otimes_{q,\delta} \exp_{q,\delta}(b) =
\exp_{q,\delta}(a + b)$ for $\delta > 0$ and $a, b, a + b \in \mathrm{range}(\ln_{q,\delta})$. -/
theorem qdProd_exp_add {q δ : ℝ} (hδ : 0 < δ) {a b : EReal}
    (ha : a ∈ Set.range (qdLog q δ)) (hb : b ∈ Set.range (qdLog q δ))
    (hab : a + b ∈ Set.range (qdLog q δ)) :
    qdProd q δ (qdExp q δ a) (qdExp q δ b) = qdExp q δ (a + b) := by
  have hmem : qdLog q δ (qdExp q δ a) + qdLog q δ (qdExp q δ b) ∈ Set.range (qdLog q δ) := by
    rwa [qdLog_qdExp hδ ha, qdLog_qdExp hδ hb]
  rw [qdProd_of_mem hmem, qdLog_qdExp hδ ha, qdLog_qdExp hδ hb]

private lemma qdExp_eq_bracket_of_ne_one_of_mem {q δ : ℝ} (hq : q ≠ 1) (hδ : 0 < δ) {w : EReal}
    (hw : w ∈ Set.range (qdLog q δ)) :
    qdExp q δ w =
      ((1 + (max (1 + ((1 - q : ℝ) : EReal).signedPow δ * w) 0 - 1).signedPow δ⁻¹).toENNReal) ^
        (1 - q)⁻¹ := by
  have hnonneg : 0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * w :=
    (mem_range_qdLog_iff q hδ w).mp hw
  rw [max_eq_left hnonneg, ← EReal.coe_one, EReal.add_sub_cancel_left, EReal.signedPow_mul,
    EReal.signedPow_signedPow_inv _ hδ, EReal.coe_one, qdExp_def, qExp_of_ne_one hq]

private lemma bracket_eq_zero_of_lt_one_of_not_mem {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) {w : EReal}
    (hw : w ∉ Set.range (qdLog q δ)) :
    ((1 + (max (1 + ((1 - q : ℝ) : EReal).signedPow δ * w) 0 - 1).signedPow δ⁻¹).toENNReal) ^
        (1 - q)⁻¹ = 0 := by
  have hlt : 1 + ((1 - q : ℝ) : EReal).signedPow δ * w < 0 :=
    lt_of_not_ge ((mem_range_qdLog_iff q hδ w).not.mp hw)
  rw [max_eq_right hlt.le, zero_sub, EReal.signedPow_neg, EReal.signedPow_one_base,
    ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
    EReal.toENNReal_zero, ENNReal.zero_rpow_of_pos (inv_pos.mpr (sub_pos.mpr hq))]

/-- Explicit $(q, \delta)$-product formula at $q = 1$ (Eq. (19), `main.tex:247–255`):
for $\delta > 0$ and $x, y \in [0, \infty]$,
$x \otimes_{1,\delta} y =
\exp\bigl((|\ln x|_\pm^\delta + |\ln y|_\pm^\delta)_\pm^{\delta^{-1}}\bigr)$. -/
theorem qdProd_one_left_eq {δ : ℝ} (hδ : 0 < δ) (x y : ℝ≥0∞) :
    qdProd 1 δ x y = EReal.exp (((ENNReal.log x).signedPow δ +
      (ENNReal.log y).signedPow δ).signedPow δ⁻¹) := by
  have hmem : qdLog 1 δ x + qdLog 1 δ y ∈ Set.range (qdLog 1 δ) := by
    rw [range_qdLog_eq_univ hδ]
    trivial
  rw [qdProd_of_mem hmem, qdLog_one_left, qdLog_one_left, qdExp_one_left]

/-- Explicit bracket formula for $\otimes_{q,\delta}$ when $q < 1$ (Eq. (19), `main.tex:247–255`),
valid unconditionally on $[0, \infty]$. -/
theorem qdProd_of_lt_one {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) (x y : ℝ≥0∞) :
    qdProd q δ x y =
      ((1 + (max (1 + ((1 - q : ℝ) : EReal).signedPow δ *
        (qdLog q δ x + qdLog q δ y)) 0 - 1).signedPow δ⁻¹).toENNReal) ^ (1 - q)⁻¹ := by
  by_cases hmem : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ)
  · rw [qdProd_of_mem hmem, qdExp_eq_bracket_of_ne_one_of_mem hq.ne hδ hmem]
  · rw [qdProd_of_not_mem hmem, bracket_eq_zero_of_lt_one_of_not_mem hq hδ hmem]

/-- Explicit bracket formula for $\otimes_{q,\delta}$ when $q > 1$ (Eq. (19), `main.tex:247–255`),
valid under the range condition
$\ln_{q,\delta} x + \ln_{q,\delta} y \in \mathrm{range}(\ln_{q,\delta})$. -/
theorem qdProd_of_one_lt_of_mem_range {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (h : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ)) :
    qdProd q δ x y =
      ((1 + (max (1 + ((1 - q : ℝ) : EReal).signedPow δ *
        (qdLog q δ x + qdLog q δ y)) 0 - 1).signedPow δ⁻¹).toENNReal) ^ (1 - q)⁻¹ := by
  rw [qdProd_of_mem h, qdExp_eq_bracket_of_ne_one_of_mem hq.ne' hδ h]

/-- **Counterexample to the unguarded $(q, \delta)$-product bracket formula** (`main.tex:252, 543`):
for $q = 2 > 1$, $\delta = 1$, $x = y = 3$,
$\ln_{2,1}(3) + \ln_{2,1}(3) = 4/3 \notin \mathrm{range}(\ln_{2,1}) = [-\infty, 1]$, so
$3 \otimes_{2,1} 3 = 0$, whereas the printed bracket formula evaluates to $0^{-1} = \top \ne 0$. -/
theorem erratum_qdProd_bracket_of_one_lt_witness :
    ((1 + (max (1 + ((1 - 2 : ℝ) : EReal).signedPow 1 *
      (qdLog 2 1 3 + qdLog 2 1 3)) 0 - 1).signedPow (1 : ℝ)⁻¹).toENNReal) ^ (1 - 2 : ℝ)⁻¹ = ⊤ ∧
      qdProd 2 1 3 3 = 0 ∧
      ((1 + (max (1 + ((1 - 2 : ℝ) : EReal).signedPow 1 *
        (qdLog 2 1 3 + qdLog 2 1 3)) 0 - 1).signedPow (1 : ℝ)⁻¹).toENNReal) ^ (1 - 2 : ℝ)⁻¹ ≠
        qdProd 2 1 3 3 := by
  have h3 : qdLog 2 1 3 = ((2 / 3 : ℝ) : EReal) := by
    rw [qdLog_one_right_exp, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      qLog_ofReal_of_pos (by norm_num) (by norm_num)]
    norm_num
  have hnot : qdLog 2 1 3 + qdLog 2 1 3 ∉ Set.range (qdLog 2 1) := by
    rw [range_qdLog_eq_Iic (by norm_num) one_pos, Set.mem_Iic, h3, ← EReal.coe_add, not_le]
    norm_num
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff]
    norm_num
  have hbr : ((1 + (max (1 + ((1 - 2 : ℝ) : EReal).signedPow 1 *
      (qdLog 2 1 3 + qdLog 2 1 3)) 0 - 1).signedPow (1 : ℝ)⁻¹).toENNReal) ^ (1 - 2 : ℝ)⁻¹ =
      ⊤ := by
    have hlt : 1 + ((1 - 2 : ℝ) : EReal).signedPow 1 * (qdLog 2 1 3 + qdLog 2 1 3) < 0 := by
      rw [h3, EReal.signedPow_one, ← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_neg']
      norm_num
    rw [max_eq_right hlt.le, inv_one, EReal.signedPow_one, zero_sub, ← EReal.coe_one,
      ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, EReal.toENNReal_zero]
    norm_num [ENNReal.zero_rpow_of_neg]
  have hprod : qdProd 2 1 3 3 = 0 := qdProd_of_not_mem hnot
  refine ⟨hbr, hprod, ?_⟩
  rw [hbr, hprod]
  exact ENNReal.top_ne_zero

/-- Right multiplication by $0$ (Eq. (21), `main.tex:272–277`): for $\delta > 0$ and
$x \in [0, \infty]$, $x \otimes_{q,\delta} 0 =
\bigl(1 + |(x^{1-q} - 1)^\delta - 1|_\pm^{\delta^{-1}}\bigr)^{1/(1-q)}$ if $q < 1$ and $1 < x$,
and $0$ otherwise. -/
theorem qdProd_zero_right {q δ : ℝ} (hδ : 0 < δ) (x : ℝ≥0∞) :
    qdProd q δ x 0 =
      if q < 1 ∧ 1 < x then
        ((1 + ((((x ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ - 1).signedPow δ⁻¹).toENNReal) ^
          (1 - q)⁻¹
      else 0 := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · rcases le_or_gt x 1 with hx1 | hx1
    · split_ifs with h
      · exact absurd hx1 (not_le_of_gt h.2)
      · rcases hx1.eq_or_lt with rfl | hxlt
        · exact qdProd_one_left hδ 0
        · apply qdProd_of_not_mem
          rw [range_qdLog_eq_Ici hlt hδ, Set.mem_Ici, not_le]
          have hxlog : qdLog q δ x < 0 := (qdLog_lt_zero_iff hδ).mpr hxlt
          rw [qdLog_zero_of_lt_one hlt]
          calc
            qdLog q δ x + ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal) <
                0 + ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal) :=
              EReal.add_lt_add_right_coe hxlog _
            _ = ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal) := zero_add _
    · split_ifs with h
      · rw [qdProd_of_lt_one hlt hδ]
        have hpos : 0 < 1 - q := sub_pos.mpr hlt
        have hpow_pos : 0 < (1 - q) ^ δ := Real.rpow_pos_of_pos hpos δ
        have hcoeff : ((1 - q : ℝ) : EReal).signedPow δ = (((1 - q) ^ δ : ℝ) : EReal) :=
          EReal.signedPow_coe_of_pos hpos
        have hscale : ((1 - q : ℝ) : EReal).signedPow δ * (qdLog q δ x + qdLog q δ 0) =
            (((x ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ - 1 := by
          rw [hcoeff, EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hpow_pos.le)
            (EReal.coe_ne_top _)]
          have hterm1 : (((1 - q) ^ δ : ℝ) : EReal) * qdLog q δ x =
              (((x ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ := by
            rw [qdLog_def, qLog_of_ne_one hlt.ne, div_eq_mul_inv, ← EReal.coe_inv,
              EReal.signedPow_mul, mul_left_comm, ← hcoeff, ← EReal.signedPow_mul, ← EReal.coe_mul,
              mul_inv_cancel₀ hpos.ne', EReal.coe_one, EReal.signedPow_one_base, mul_one]
          have hterm2 : (((1 - q) ^ δ : ℝ) : EReal) * qdLog q δ 0 = (-1 : EReal) := by
            rw [qdLog_zero_of_lt_one hlt, ← EReal.coe_mul, mul_neg, mul_inv_cancel₀ hpow_pos.ne',
              EReal.coe_neg, EReal.coe_one]
          rw [hterm1, hterm2, ← sub_eq_add_neg]
        have hnonneg : 0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * (qdLog q δ x + qdLog q δ 0) :=
          by
            rw [← mem_range_add_qdLog_iff hδ, range_qdLog_eq_Ici hlt hδ, Set.mem_Ici,
              qdLog_zero_of_lt_one hlt]
            have hxpos : 0 ≤ qdLog q δ x := (zero_le_qdLog_iff hδ).mpr hx1.le
            simpa using add_le_add_left hxpos ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal)
        rw [max_eq_left hnonneg, ← EReal.coe_one, EReal.add_sub_cancel_left, hscale, EReal.coe_one]
      · exact absurd ⟨hlt, hx1⟩ h
  · split_ifs with h
    · exact absurd h.1 (lt_irrefl 1)
    · rw [qdProd_one_left_eq hδ, ENNReal.log_zero, EReal.signedPow_bot_of_pos hδ, EReal.add_bot,
        EReal.signedPow_bot_of_pos (inv_pos.mpr hδ), EReal.exp_bot]
  · split_ifs with h
    · exact absurd h.1 (not_lt_of_gt hgt)
    · have hmem : qdLog q δ x + qdLog q δ 0 ∈ Set.range (qdLog q δ) := by
        rw [qdLog_zero_of_one_lt hgt hδ, EReal.add_bot]
        exact ⟨0, qdLog_zero_of_one_lt hgt hδ⟩
      rw [qdProd_of_mem hmem, qdLog_zero_of_one_lt hgt hδ, EReal.add_bot, qdExp_def,
        EReal.signedPow_bot_of_pos (inv_pos.mpr hδ), qExp_of_ne_one hgt.ne',
        EReal.mul_bot_of_neg (EReal.coe_neg'.mpr (sub_neg.mpr hgt)), ← EReal.coe_one,
        EReal.coe_add_top, EReal.toENNReal_top,
        ENNReal.top_rpow_of_neg (inv_neg''.mpr (sub_neg.mpr hgt))]

/-- Left multiplication by $0$ (Eq. (21), `main.tex:272–277`): for $\delta > 0$ and
$y \in [0, \infty]$, $0 \otimes_{q,\delta} y$ agrees with $y \otimes_{q,\delta} 0$. -/
theorem qdProd_zero_left {q δ : ℝ} (hδ : 0 < δ) (y : ℝ≥0∞) :
    qdProd q δ 0 y =
      if q < 1 ∧ 1 < y then
        ((1 + ((((y ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ - 1).signedPow δ⁻¹).toENNReal) ^
          (1 - q)⁻¹
      else 0 := by
  rw [qdProd_comm, qdProd_zero_right hδ]

/-- Conditional associativity of $\otimes_{q,\delta}$ (Eq. (22), `main.tex:280–282`):
for $\delta > 0$ and $x, y, z \in [0, \infty]$, if all four sums in `main.tex:281` lie in
$\mathrm{range}(\ln_{q,\delta})$, then $(x \otimes_{q,\delta} y) \otimes_{q,\delta} z =
x \otimes_{q,\delta} (y \otimes_{q,\delta} z)$. -/
theorem qdProd_assoc_of_mem_range {q δ : ℝ} (hδ : 0 < δ) {x y z : ℝ≥0∞}
    (h1 : qdLog q δ (qdProd q δ x y) + qdLog q δ z ∈ Set.range (qdLog q δ))
    (h2 : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ))
    (h3 : qdLog q δ y + qdLog q δ z ∈ Set.range (qdLog q δ))
    (h4 : qdLog q δ x + qdLog q δ (qdProd q δ y z) ∈ Set.range (qdLog q δ)) :
    qdProd q δ (qdProd q δ x y) z = qdProd q δ x (qdProd q δ y z) := by
  rw [qdProd_of_mem h1, qdLog_qdProd hδ h2, qdProd_of_mem h4, qdLog_qdProd hδ h3, add_assoc]

end QDProduct

/-! ### 5. The $(q, \delta)$-sum, distributivity, and range-cutoff counterexamples -/

section QDSum

/-- Commutativity $x \oplus_{q,\delta} y = y \oplus_{q,\delta} x$. -/
@[grind =] theorem qdSum_comm (q δ : ℝ) (x y : ℝ≥0∞) : qdSum q δ x y = qdSum q δ y x := by
  have haux : qdSumAux q δ x y = qdSumAux q δ y x := by
    rw [qdSumAux_def, qdSumAux_def, add_comm]
  rw [qdSum_def, qdSum_def, haux]

/-- Classical kernel specialization $h_{1,1}(x, y) = \ln(x + y)$ (`main.tex:306`). -/
@[grind =] theorem qdSumAux_one_one (x y : ℝ≥0∞) :
    qdSumAux 1 1 x y = ENNReal.log (x + y) := by
  rw [qdSumAux_def, qdLog_one_right_exp, qdLog_one_right_exp, qLog_one, qLog_one,
    ENNReal.exp_log, ENNReal.exp_log]

/-- Single-parameter kernel reduction $h_{q,1}(x, y) = \ln(\exp(\ln_q x) + \exp(\ln_q y))$
(`main.tex:308`). -/
@[simp, grind =] theorem qdSumAux_one_right (q : ℝ) (x y : ℝ≥0∞) :
    qdSumAux q 1 x y = ENNReal.log (EReal.exp (qLog q x) + EReal.exp (qLog q y)) := by
  rw [qdSumAux_def, qdLog_one_right_exp, qdLog_one_right_exp]

/-- At $(q, \delta) = (1, 1)$, $x \oplus_{1,1} y = x + y$ unconditionally in $[0, \infty]$. -/
@[simp, grind =] theorem qdSum_one_one (x y : ℝ≥0∞) : qdSum 1 1 x y = x + y := by
  have hmem : qdSumAux 1 1 x y ∈ Set.range (qdLog 1 1) := by
    rw [range_qdLog_eq_univ one_pos]
    trivial
  rw [qdSum_of_mem hmem, qdSumAux_one_one, qdExp_one_right_exp, qExp_one, ENNReal.exp_log]

/-- Range membership criterion (Eq. (26), `main.tex:316–318`): for $\delta > 0$,
$h_{q,\delta}(x, y) \in \mathrm{range}(\ln_{q,\delta}) \iff
0 \le 1 + |1 - q|_\pm^\delta h_{q,\delta}(x, y)$. -/
theorem mem_range_qdSumAux_iff {q δ : ℝ} (hδ : 0 < δ) (x y : ℝ≥0∞) :
    qdSumAux q δ x y ∈ Set.range (qdLog q δ) ↔
      0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * qdSumAux q δ x y :=
  mem_range_qdLog_iff q hδ (qdSumAux q δ x y)

/-- Logarithmic identity $\ln_{q,\delta}(x \oplus_{q,\delta} y) = h_{q,\delta}(x, y)$ when
$h_{q,\delta}(x, y) \in \mathrm{range}(\ln_{q,\delta})$ and $\delta > 0$. -/
theorem qdLog_qdSum {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (h : qdSumAux q δ x y ∈ Set.range (qdLog q δ)) :
    qdLog q δ (qdSum q δ x y) = qdSumAux q δ x y := by
  rw [qdSum_of_mem h, qdLog_qdExp hδ h]

/-- Exponential identity (`main.tex:327`):
$\exp(\ln_{q,\delta}(x \oplus_{q,\delta} y)) = \exp(\ln_{q,\delta} x) + \exp(\ln_{q,\delta} y)$
for $\delta > 0$ when $h_{q,\delta}(x, y) \in \mathrm{range}(\ln_{q,\delta})$. -/
theorem exp_qdLog_qdSum {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (h : qdSumAux q δ x y ∈ Set.range (qdLog q δ)) :
    EReal.exp (qdLog q δ (qdSum q δ x y)) =
      EReal.exp (qdLog q δ x) + EReal.exp (qdLog q δ y) := by
  rw [qdLog_qdSum hδ h, qdSumAux_def, ENNReal.exp_log]

/-- Explicit exponential identity for $\oplus_{q,\delta}$ (`main.tex:327`): for $\delta > 0$ and
$x, y \in [0, \infty]$ with $0 \le 1 + |1 - q|_\pm^\delta h_{q,\delta}(x, y)$,
$\exp(\ln_{q,\delta}(x \oplus_{q,\delta} y)) = \exp(\ln_{q,\delta} x) + \exp(\ln_{q,\delta} y)$. -/
theorem exp_qdLog_qdSum_of_nonneg {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (h : 0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * qdSumAux q δ x y) :
    EReal.exp (qdLog q δ (qdSum q δ x y)) =
      EReal.exp (qdLog q δ x) + EReal.exp (qdLog q δ y) :=
  exp_qdLog_qdSum hδ ((mem_range_qdSumAux_iff hδ x y).mpr h)

/-- Explicit $(q, \delta)$-sum formula at $q = 1$ (Eq. (27), `main.tex:320–324`): for $\delta > 0$
and $x, y \in [0, \infty]$, $x \oplus_{1,\delta} y =
\exp\bigl((\ln(\exp|\ln x|_\pm^\delta + \exp|\ln y|_\pm^\delta))_\pm^{\delta^{-1}}\bigr)$. -/
theorem qdSum_one_left_eq {δ : ℝ} (hδ : 0 < δ) (x y : ℝ≥0∞) :
    qdSum 1 δ x y = EReal.exp ((ENNReal.log (EReal.exp ((ENNReal.log x).signedPow δ) +
      EReal.exp ((ENNReal.log y).signedPow δ))).signedPow δ⁻¹) := by
  have hmem : qdSumAux 1 δ x y ∈ Set.range (qdLog 1 δ) := by
    rw [range_qdLog_eq_univ hδ]
    trivial
  rw [qdSum_of_mem hmem, qdSumAux_def, qdLog_one_left, qdLog_one_left, qdExp_one_left]

/-- Explicit bracket formula for $\oplus_{q,\delta}$ when $q < 1$ (Eq. (27), `main.tex:320–324`),
valid unconditionally on $[0, \infty]$. -/
theorem qdSum_of_lt_one {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) (x y : ℝ≥0∞) :
    qdSum q δ x y =
      ((1 + (max (1 + ((1 - q : ℝ) : EReal).signedPow δ * qdSumAux q δ x y) 0 -
        1).signedPow δ⁻¹).toENNReal) ^ (1 - q)⁻¹ := by
  by_cases hmem : qdSumAux q δ x y ∈ Set.range (qdLog q δ)
  · rw [qdSum_of_mem hmem, qdExp_eq_bracket_of_ne_one_of_mem hq.ne hδ hmem]
  · rw [qdSum_of_not_mem hmem, bracket_eq_zero_of_lt_one_of_not_mem hq hδ hmem]

/-- Explicit bracket formula for $\oplus_{q,\delta}$ when $q > 1$ (Eq. (27), `main.tex:320–324`),
valid under the range condition $h_{q,\delta}(x, y) \in \mathrm{range}(\ln_{q,\delta})$. -/
theorem qdSum_of_one_lt_of_mem_range {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (h : qdSumAux q δ x y ∈ Set.range (qdLog q δ)) :
    qdSum q δ x y =
      ((1 + (max (1 + ((1 - q : ℝ) : EReal).signedPow δ * qdSumAux q δ x y) 0 -
        1).signedPow δ⁻¹).toENNReal) ^ (1 - q)⁻¹ := by
  rw [qdSum_of_mem h, qdExp_eq_bracket_of_ne_one_of_mem hq.ne' hδ h]

/-- **Counterexample to the unguarded $(q, \delta)$-sum bracket formula**
(`main.tex:321, 607–614`, line `609`): for $q = 2 > 1$, $\delta = 1$, $x = y = 2$,
$h_{2,1}(2, 2) = \ln 2 + 1/2 > 1$, so $h_{2,1}(2, 2) \notin \mathrm{range}(\ln_{2,1})$ and
$2 \oplus_{2,1} 2 = 0$, whereas the printed bracket formula returns $0^{-1} = \top \ne 0$. -/
theorem erratum_qdSum_bracket_of_one_lt_witness :
    ((1 + (max (1 + ((1 - 2 : ℝ) : EReal).signedPow 1 * qdSumAux 2 1 2 2) 0 -
      1).signedPow (1 : ℝ)⁻¹).toENNReal) ^ (1 - 2 : ℝ)⁻¹ = ⊤ ∧
      qdSum 2 1 2 2 = 0 ∧
      ((1 + (max (1 + ((1 - 2 : ℝ) : EReal).signedPow 1 * qdSumAux 2 1 2 2) 0 -
        1).signedPow (1 : ℝ)⁻¹).toENNReal) ^ (1 - 2 : ℝ)⁻¹ ≠ qdSum 2 1 2 2 := by
  have h2 : qdLog 2 1 2 = ((1 / 2 : ℝ) : EReal) := by
    rw [qdLog_one_right_exp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      qLog_ofReal_of_pos (by norm_num) (by norm_num)]
    norm_num
  have haux : qdSumAux 2 1 2 2 = ((Real.log 2 + 1 / 2 : ℝ) : EReal) := by
    rw [qdSumAux_def, h2, EReal.exp_coe, ← two_mul,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.log_ofReal_of_pos (mul_pos (by norm_num) (Real.exp_pos _)),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2) < 2 := by
      have hlt : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
        have h := Real.add_one_lt_exp (show (-(1 / 2) : ℝ) ≠ 0 by norm_num)
        rw [Real.exp_neg] at h
        linarith
      have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have hmul := mul_lt_mul_of_pos_right hlt hexp_pos
      rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
      linarith
    rwa [← Real.log_lt_log_iff (Real.exp_pos _) (by norm_num), Real.log_exp] at hexp
  have hnot : qdSumAux 2 1 2 2 ∉ Set.range (qdLog 2 1) := by
    have htop : ((((2 - 1 : ℝ) ^ (1 : ℝ))⁻¹ : ℝ) : EReal) = ((1 : ℝ) : EReal) := by norm_num
    rw [range_qdLog_eq_Iic (by norm_num) one_pos, Set.mem_Iic, haux, htop, not_le,
      EReal.coe_lt_coe_iff]
    linarith
  have hbr : ((1 + (max (1 + ((1 - 2 : ℝ) : EReal).signedPow 1 * qdSumAux 2 1 2 2) 0 -
      1).signedPow (1 : ℝ)⁻¹).toENNReal) ^ (1 - 2 : ℝ)⁻¹ = ⊤ := by
    have hlt : 1 + ((1 - 2 : ℝ) : EReal).signedPow 1 * qdSumAux 2 1 2 2 < 0 := by
      rw [haux, EReal.signedPow_one, ← EReal.coe_one, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_neg']
      linarith
    rw [max_eq_right hlt.le, inv_one, EReal.signedPow_one, zero_sub, ← EReal.coe_one,
      ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, EReal.toENNReal_zero]
    norm_num [ENNReal.zero_rpow_of_neg]
  have hsum : qdSum 2 1 2 2 = 0 := qdSum_of_not_mem hnot
  refine ⟨hbr, hsum, ?_⟩
  rw [hbr, hsum]
  exact ENNReal.top_ne_zero

/-- Right neutral element for $q \ge 1$ (Eq. (28), `main.tex:331–335`): for $q \ge 1$, $\delta > 0$,
and $x \in [0, \infty]$, $x \oplus_{q,\delta} 0 = x$. -/
theorem qdSum_zero_right_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) (x : ℝ≥0∞) :
    qdSum q δ x 0 = x := by
  have hlog0 : qdLog q δ 0 = ⊥ := by
    rcases hq.eq_or_lt with rfl | hgt
    · rw [qdLog_one_left, ENNReal.log_zero, EReal.signedPow_bot_of_pos hδ]
    · exact qdLog_zero_of_one_lt hgt hδ
  have haux : qdSumAux q δ x 0 = qdLog q δ x := by
    rw [qdSumAux_def, hlog0, EReal.exp_bot, add_zero, EReal.log_exp]
  have hmem : qdSumAux q δ x 0 ∈ Set.range (qdLog q δ) := by
    rw [haux]
    exact ⟨x, rfl⟩
  rw [qdSum_of_mem hmem, haux, qdExp_qdLog hδ]

/-- Left neutral element for $q \ge 1$ (Eq. (28), `main.tex:331–335`): for $q \ge 1$, $\delta > 0$,
and $x \in [0, \infty]$, $0 \oplus_{q,\delta} x = x$. -/
theorem qdSum_zero_left_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) (x : ℝ≥0∞) :
    qdSum q δ 0 x = x := by
  rw [qdSum_comm, qdSum_zero_right_of_one_le hq hδ]

/-- Explicit value of $x \oplus_{q,\delta} 0$ for $q < 1$ and $\delta > 0$
(Eq. (28), `main.tex:331–335`):
$x \oplus_{q,\delta} 0 = \bigl(1 + \bigl|[1 + |1 - q|_\pm^\delta \ln(\exp(\ln_{q,\delta} x) +
\exp(-(1 - q)^{-\delta}))]_+ - 1\bigr|_\pm^{\delta^{-1}}\bigr)^{1/(1-q)}$. -/
theorem qdSum_zero_right_of_lt_one {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) (x : ℝ≥0∞) :
    qdSum q δ x 0 =
      ((1 + (max (1 + ((1 - q : ℝ) : EReal).signedPow δ *
        ENNReal.log (EReal.exp (qdLog q δ x) +
          EReal.exp ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal))) 0 - 1).signedPow δ⁻¹).toENNReal) ^
        (1 - q)⁻¹ := by
  rw [qdSum_of_lt_one hq hδ, qdSumAux_def, qdLog_zero_of_lt_one hq]

/-- Explicit value of $0 \oplus_{q,\delta} y$ for $q < 1$ and $\delta > 0$
(Eq. (28), `main.tex:331–335`): agrees with $y \oplus_{q,\delta} 0$. -/
theorem qdSum_zero_left_of_lt_one {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) (y : ℝ≥0∞) :
    qdSum q δ 0 y =
      ((1 + (max (1 + ((1 - q : ℝ) : EReal).signedPow δ *
        ENNReal.log (EReal.exp (qdLog q δ y) +
          EReal.exp ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal))) 0 - 1).signedPow δ⁻¹).toENNReal) ^
        (1 - q)⁻¹ := by
  rw [qdSum_comm, qdSum_zero_right_of_lt_one hq hδ]

/-- Conditional associativity of $\oplus_{q,\delta}$ (Eq. (29), `main.tex:337–339`):
for $\delta > 0$ and $x, y, z \in [0, \infty]$, if all four sums in `main.tex:338` lie in
$\mathrm{range}(\ln_{q,\delta})$, then $(x \oplus_{q,\delta} y) \oplus_{q,\delta} z =
x \oplus_{q,\delta} (y \oplus_{q,\delta} z)$. -/
theorem qdSum_assoc_of_mem_range {q δ : ℝ} (hδ : 0 < δ) {x y z : ℝ≥0∞}
    (h1 : qdSumAux q δ (qdSum q δ x y) z ∈ Set.range (qdLog q δ))
    (h2 : qdSumAux q δ x y ∈ Set.range (qdLog q δ))
    (h3 : qdSumAux q δ y z ∈ Set.range (qdLog q δ))
    (h4 : qdSumAux q δ x (qdSum q δ y z) ∈ Set.range (qdLog q δ)) :
    qdSum q δ (qdSum q δ x y) z = qdSum q δ x (qdSum q δ y z) := by
  rw [qdSum_of_mem h1, qdSum_of_mem h4, qdSumAux_def, qdSumAux_def,
    exp_qdLog_qdSum hδ h2, exp_qdLog_qdSum hδ h3, add_assoc]

/-- Left distributivity of $\otimes_{q,\delta}$ over $\oplus_{q,\delta}$
(Eq. (30), `main.tex:361–364`): for $\delta > 0$ and $x, y, z \in [0, \infty]$, under the
five range conditions of `main.tex:362–363`,
$x \otimes_{q,\delta} (y \oplus_{q,\delta} z) =
(x \otimes_{q,\delta} y) \oplus_{q,\delta} (x \otimes_{q,\delta} z)$. -/
theorem qdProd_qdSum_distrib_of_mem_range {q δ : ℝ} (hδ : 0 < δ) {x y z : ℝ≥0∞}
    (h1 : qdSumAux q δ (qdProd q δ x y) (qdProd q δ x z) ∈ Set.range (qdLog q δ))
    (h2 : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ))
    (h3 : qdLog q δ x + qdLog q δ z ∈ Set.range (qdLog q δ))
    (h4 : qdSumAux q δ y z ∈ Set.range (qdLog q δ))
    (h5 : qdLog q δ x + qdLog q δ (qdSum q δ y z) ∈ Set.range (qdLog q δ)) :
    qdProd q δ x (qdSum q δ y z) = qdSum q δ (qdProd q δ x y) (qdProd q δ x z) := by
  rw [qdProd_of_mem h5, qdSum_of_mem h1, qdSumAux_def, qdLog_qdProd hδ h2, qdLog_qdProd hδ h3,
    qdLog_qdSum hδ h4, qdSumAux_def, EReal.exp_add, EReal.exp_add, ← mul_add,
    ENNReal.log_mul_add, EReal.log_exp]

/-- Right distributivity of $\otimes_{q,\delta}$ over $\oplus_{q,\delta}$
(Eq. (30), `main.tex:361–364`): for $\delta > 0$ and $x, y, z \in [0, \infty]$, under the
five range conditions,
$(x \oplus_{q,\delta} y) \otimes_{q,\delta} z =
(x \otimes_{q,\delta} z) \oplus_{q,\delta} (y \otimes_{q,\delta} z)$. -/
theorem qdSum_qdProd_distrib_of_mem_range {q δ : ℝ} (hδ : 0 < δ) {x y z : ℝ≥0∞}
    (h1 : qdSumAux q δ (qdProd q δ x z) (qdProd q δ y z) ∈ Set.range (qdLog q δ))
    (h2 : qdLog q δ x + qdLog q δ z ∈ Set.range (qdLog q δ))
    (h3 : qdLog q δ y + qdLog q δ z ∈ Set.range (qdLog q δ))
    (h4 : qdSumAux q δ x y ∈ Set.range (qdLog q δ))
    (h5 : qdLog q δ (qdSum q δ x y) + qdLog q δ z ∈ Set.range (qdLog q δ)) :
    qdProd q δ (qdSum q δ x y) z = qdSum q δ (qdProd q δ x z) (qdProd q δ y z) := by
  have h1' : qdSumAux q δ (qdProd q δ z x) (qdProd q δ z y) ∈ Set.range (qdLog q δ) := by
    simpa only [qdProd_comm] using h1
  have h2' : qdLog q δ z + qdLog q δ x ∈ Set.range (qdLog q δ) := by rwa [add_comm]
  have h3' : qdLog q δ z + qdLog q δ y ∈ Set.range (qdLog q δ) := by rwa [add_comm]
  have h5' : qdLog q δ z + qdLog q δ (qdSum q δ x y) ∈ Set.range (qdLog q δ) := by rwa [add_comm]
  rw [qdProd_comm q δ (qdSum q δ x y) z, qdProd_comm q δ x z, qdProd_comm q δ y z]
  exact qdProd_qdSum_distrib_of_mem_range hδ h1' h2' h3' h4 h5'

/-- Borges–da Costa (2022) left distributivity of $\otimes_q = \otimes_{q,1}$ over
$\oplus_{q,1}$ (`main.tex:172`, Eq. (30) at $\delta = 1$): for
$x, y, z \in [0, \infty]$ satisfying the five $\mathrm{range}(\ln_q)$ conditions,
$x \otimes_q (y \oplus_{q,1} z) = (x \otimes_q y) \oplus_{q,1} (x \otimes_q z)$. -/
theorem qProd_qdSum_one_right_distrib_of_mem_range {q : ℝ} {x y z : ℝ≥0∞}
    (h1 : qdSumAux q 1 (qProd q x y) (qProd q x z) ∈ Set.range (qLog q))
    (h2 : qLog q x + qLog q y ∈ Set.range (qLog q))
    (h3 : qLog q x + qLog q z ∈ Set.range (qLog q))
    (h4 : qdSumAux q 1 y z ∈ Set.range (qLog q))
    (h5 : qLog q x + qLog q (qdSum q 1 y z) ∈ Set.range (qLog q)) :
    qProd q x (qdSum q 1 y z) = qdSum q 1 (qProd q x y) (qProd q x z) := by
  have hrange : Set.range (qdLog q 1) = Set.range (qLog q) := by
    ext w
    simp [qdLog_one_right_exp]
  rw [← qdProd_one_right_exp q x (qdSum q 1 y z), ← qdProd_one_right_exp q x y,
    ← qdProd_one_right_exp q x z]
  exact qdProd_qdSum_distrib_of_mem_range one_pos
    (by rwa [hrange, qdProd_one_right_exp, qdProd_one_right_exp])
    (by rwa [hrange, qdLog_one_right_exp, qdLog_one_right_exp])
    (by rwa [hrange, qdLog_one_right_exp, qdLog_one_right_exp])
    (by rwa [hrange])
    (by rwa [hrange, qdLog_one_right_exp, qdLog_one_right_exp])

end QDSum

end Papers.arxiv_2508_13324

end
