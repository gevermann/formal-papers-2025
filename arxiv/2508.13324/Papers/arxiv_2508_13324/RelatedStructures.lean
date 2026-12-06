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

public import Papers.arxiv_2508_13324.QDeltaCalculus

import PaperLib.Data.EReal.Scaling
import TauCeti.Data.EReal.Operations

/-!
# Related Deformed Algebraic Structures (`arXiv:2508.13324v2`, Sections 3 and 4)

Formalization of the algebraic structures on $[1, \infty]$ and $[0, 1]$ and the structural
summary from Sections 3 (`main.tex:398–418, 458–491`) and 4 (`main.tex:492–510`)
of Leandro Lyra Braga Dognini and Constantino Tsallis,
*Generalized Algebra Grounded on Nonadditive Entropies* (`arXiv:2508.13324v2`,
`main.tex`):

1. **Monoid $\mathcal{M}^{-}_{q,\delta} = \{[1, \infty], \otimes_{q,\delta}\}$** (`q ≤ 1`,
   `0 < δ`), bundled as `QDGeqOne hq hδ` with `CommMonoid` and `IsOrderedMonoid`.
2. **Semigroup $\mathcal{S}_{q,\delta} = \{[1, \infty], \oplus_{q,\delta}\}$** and
   **$\mathcal{Z}_{q,\delta} = \{[1, \infty], \otimes_{q,\delta}, \oplus_{q,\delta}\}$**
   (`q ≤ 1`, `0 < δ`), bundled on `QDGeqOne hq hδ` with `AddCommSemigroup`, `AddLeftMono`,
   `Distrib`, `QDGeqOne.no_add_zero`, and canonical order/algebraic isomorphism
   `qdGeqOneToIciOrderIso` to `Set.Ici (1 : ℝ≥0∞)`.
3. **Monoid $\mathcal{M}^{+}_{q,\delta} = \{[0, 1], \otimes_{q,\delta}\}$** (`1 ≤ q`, `0 < δ`),
   bundled as `QDLeOne hq hδ` with `CommMonoid`, `IsOrderedMonoid`, `Zero`,
   `qdLeOneToIicOrderIso` to `Set.Iic (1 : ℝ≥0∞)`, and non-closure of $\oplus_{q,\delta}$ on
   $[0, 1]$.
4. **Section 4 summary**: characterization of $0$ as additive identity iff $1 \le q$
   (`qdSum_zero_identity_iff`, `exists_qdSum_identity_iff`), structural summary
   (`qdAlgebra_summary`), and Pythagorean monoid witness (`pythagorean_monoid_witness`).

## Main declarations

- Monoid $\mathcal{M}^{-}_{q,\delta}$ (`q ≤ 1`, `0 < δ`): `one_add_signedPow_sub_one_eq_of_le_one`,
  `zero_le_one_add_signedPow_sub_one_of_le_one`, `zero_le_add_qdLog_of_le_one`,
  `mem_range_add_qdLog_of_le_one`, `qdProd_of_lt_one_of_one_le`, `qdProd_one_left_of_one_le`,
  `qdLog_qdProd_of_le_one`, `one_le_qdProd_of_le_one`, `qdProd_lt_top_of_le_one`,
  `qdProd_assoc_of_le_one`.
- Semigroup $\mathcal{S}_{q,\delta}$ and $\mathcal{Z}_{q,\delta}$ (`q ≤ 1`, `0 < δ`):
  `log_two_le_qdSumAux_of_one_le`, `one_add_signedPow_qdSumAux_eq_of_le_one`,
  `zero_le_one_add_signedPow_qdSumAux_of_le_one`, `mem_range_qdSumAux_of_le_one`,
  `qdLog_qdSum_of_le_one`, `exp_qdLog_qdSum_of_le_one`, `qdSum_of_lt_one_of_one_le`,
  `qdSum_one_left_of_one_le`, `one_lt_qdSum_of_one_le`, `one_le_qdSum_of_one_le`,
  `qdSum_assoc_of_le_one`, `qdProd_qdSum_distrib_of_le_one`, `qdSum_qdProd_distrib_of_le_one`.
- Bundled `QDGeqOne` and `qdGeqOneToIciOrderIso`: `QDGeqOne`, `QDGeqOne.mk`, `QDGeqOne.val`,
  `QDGeqOne.one_le`, `QDGeqOne.ext`, `QDGeqOne.mul_le_mul`, `QDGeqOne.add_le_add`,
  `QDGeqOne.no_add_zero`, `qdGeqOneToIciOrderIso`, `qdGeqOneToIciOrderIso_one`,
  `qdGeqOneToIciOrderIso_mul`, `qdGeqOneToIciOrderIso_add`.
- Monoid $\mathcal{M}^{+}_{q,\delta}$ (`1 ≤ q`, `0 < δ`) and `QDLeOne`:
  `one_add_signedPow_sub_one_eq_of_one_le`, `zero_le_one_add_signedPow_sub_one_of_one_le`,
  `mem_range_add_qdLog_of_one_le`, `qdProd_of_one_lt_of_le_one`, `qdProd_one_left_of_le_one`,
  `qdLog_qdProd_of_one_le`, `qdProd_le_one_of_one_le`, `qdProd_assoc_of_one_le`, `QDLeOne`,
  `QDLeOne.mk`, `QDLeOne.val`, `QDLeOne.le_one`, `QDLeOne.ext`, `QDLeOne.mul_le_mul`,
  `qdLeOneToIicOrderIso`, `qdLeOneToIicOrderIso_one`, `qdLeOneToIicOrderIso_zero`,
  `qdLeOneToIicOrderIso_mul`, `one_lt_qdSum_one_one_iff_of_one_lt`,
  `one_lt_qdSum_one_one_of_one_lt`, `one_lt_qdSum_two_one_one_one`,
  `qdSum_three_one_one_one_eq_zero`, `exists_one_lt_qdSum_of_one_le`.
- Section 4 summary and witnesses: `zero_lt_qdSum_zero_of_lt_one`,
  `zero_lt_qdSum_zero_zero_of_lt_one`, `qdSum_zero_identity_iff`, `exists_qdSum_identity_iff`,
  `qdAlgebra_summary`, `pythagorean_monoid_witness`.

## Source correspondence

In `main.tex`:
- Section 3.1 (`main.tex:401–418`):
  `one_add_signedPow_sub_one_eq_of_le_one`, `zero_le_one_add_signedPow_sub_one_of_le_one`,
  `mem_range_add_qdLog_of_le_one`, `qdProd_of_lt_one_of_one_le`, `qdProd_one_left_of_one_le`,
  Eq. (33) (`qdLog_qdProd_of_le_one`), `one_le_qdProd_of_le_one`,
  `qdProd_lt_top_of_le_one`, `qdProd_assoc_of_le_one`, `QDGeqOne`, `QDGeqOne.mul_le_mul`,
  `qdGeqOneToIciOrderIso`.
- Section 3.2 (`main.tex:458–471`):
  `log_two_le_qdSumAux_of_one_le`, `one_add_signedPow_qdSumAux_eq_of_le_one`,
  `zero_le_one_add_signedPow_qdSumAux_of_le_one`, `mem_range_qdSumAux_of_le_one`,
  `qdSum_of_lt_one_of_one_le`, `qdSum_one_left_of_one_le`, `one_lt_qdSum_of_one_le`,
  `one_le_qdSum_of_one_le`, `qdSum_assoc_of_le_one`, `QDGeqOne.add_le_add`.
- Section 3.3 (`main.tex:472–475`):
  `qdProd_qdSum_distrib_of_le_one`, `qdSum_qdProd_distrib_of_le_one`, `QDGeqOne` (`Distrib`),
  `QDGeqOne.no_add_zero`.
- Section 3.4 (`main.tex:476–491`):
  `one_add_signedPow_sub_one_eq_of_one_le`, `zero_le_one_add_signedPow_sub_one_of_one_le`,
  `mem_range_add_qdLog_of_one_le`, `qdProd_of_one_lt_of_le_one`, `qdProd_one_left_of_le_one`,
  `qdLog_qdProd_of_one_le`, `qdProd_le_one_of_one_le`, `qdProd_assoc_of_one_le`, `QDLeOne`,
  `QDLeOne.mul_le_mul`, `qdLeOneToIicOrderIso`, `one_lt_qdSum_one_one_of_one_lt`,
  `exists_one_lt_qdSum_of_one_le`.
- Section 4 (`main.tex:492–510`):
  `zero_lt_qdSum_zero_of_lt_one`, `zero_lt_qdSum_zero_zero_of_lt_one`,
  `qdSum_zero_identity_iff`, `exists_qdSum_identity_iff`, `qdAlgebra_summary`,
  `pythagorean_monoid_witness`.

## Formalization notes

- **Range condition for $1 < 1 \oplus_{q,\delta} 1$** (Section 3.4):
  For $q > 1$ and $\delta > 0$, $1 < 1 \oplus_{q,\delta} 1$ holds iff
  $\ln 2 \le (q - 1)^{-\delta}$ (`one_lt_qdSum_one_one_iff_of_one_lt`; e.g.,
  `1 < qdSum 2 1 1 1` whereas `qdSum 3 1 1 1 = 0`), while unconditional non-closure of
  $\oplus_{q,\delta}$ on $[0, 1]$ holds for all $q \ge 1$ and $\delta > 0$ via an element
  $x \in [0, 1]$ satisfying $1 < x \oplus_{q,\delta} 1$ (`exists_one_lt_qdSum_of_one_le`).
  Related phase-space composition and nonadditivity notes are documented in
  `Papers/arxiv_2508_13324/PhaseSpace.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13324

open scoped BigOperators ENNReal NNReal
open Filter Finset InformationTheory ProbabilityTheory

/-! ### 1. Private extended-real power helpers -/

private lemma ennreal_coe_sub_one_signedPow {a : ℝ≥0∞} (ha : 1 ≤ a) {δ : ℝ} (hδ : 0 < δ) :
    (((a : EReal) - 1)).signedPow δ = (((a - 1) ^ δ : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne a ⊤ with rfl | htop
  · rw [EReal.coe_ennreal_top, ← EReal.coe_one, EReal.top_sub_coe,
      EReal.signedPow_top_of_pos hδ, ENNReal.top_sub ENNReal.one_ne_top,
      ENNReal.top_rpow_of_pos hδ, EReal.coe_ennreal_top]
  · have hsub : ((a : EReal) - 1) = ((a.toReal - 1 : ℝ) : EReal) := by
      rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_one, ← EReal.coe_sub]
    have hnn : 0 ≤ a.toReal - 1 := by
      have : (1 : ℝ) ≤ a.toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr ha
      linarith
    have henn : a - 1 = ENNReal.ofReal (a.toReal - 1) := by
      rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top htop), ENNReal.toReal_sub_of_le ha htop,
        ENNReal.toReal_one]
    rw [hsub, EReal.signedPow_coe_of_nonneg hnn hδ.ne', henn,
      ENNReal.ofReal_rpow_of_nonneg hnn hδ.le, EReal.coe_ennreal_ofReal,
      max_eq_left (Real.rpow_nonneg hnn _)]

private lemma signedPow_sub_one_mul_qdLog {q : ℝ} (hq : q ≤ 1) (δ : ℝ) (x : ℝ≥0∞) :
    ((1 - q : ℝ) : EReal).signedPow δ * qdLog q δ x =
      (((x ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ := by
  rcases hq.lt_or_eq with hlt | rfl
  · have hpos : 0 < 1 - q := sub_pos.mpr hlt
    rw [qdLog_def, qLog_of_ne_one hlt.ne, div_eq_mul_inv, ← EReal.coe_inv, ← EReal.signedPow_mul,
      mul_comm, mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hpos.ne', EReal.coe_one, mul_one]
  · rw [sub_self, EReal.coe_zero, EReal.signedPow_zero, zero_mul, ENNReal.rpow_zero,
      EReal.coe_ennreal_one, ← EReal.coe_one, ← EReal.coe_sub, sub_self, EReal.coe_zero,
      EReal.signedPow_zero]

private lemma signedPow_nonneg_toENNReal_eq {z : EReal} (hz : 0 ≤ z) {δ : ℝ} (hδ : 0 < δ) :
    z.signedPow δ = ((z.toENNReal ^ δ : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne z ⊤ with rfl | htop
  · simp [EReal.signedPow_top_of_pos hδ, ENNReal.top_rpow_of_pos hδ]
  · have hnb : z ≠ ⊥ := (lt_of_lt_of_le EReal.bot_lt_zero hz).ne'
    lift z to ℝ using ⟨htop, hnb⟩
    have hnn : 0 ≤ z := EReal.coe_nonneg.mp hz
    rw [EReal.signedPow_coe_of_nonneg hnn hδ.ne', EReal.real_coe_toENNReal,
      ENNReal.ofReal_rpow_of_nonneg hnn hδ.le, EReal.coe_ennreal_ofReal,
      max_eq_left (Real.rpow_nonneg hnn _)]

private lemma neg_signedPow_toENNReal_eq {z : EReal} (hz : z ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    z.signedPow δ = -((((-z).toENNReal ^ δ : ℝ≥0∞) : EReal)) := by
  have hz' : 0 ≤ -z := EReal.neg_nonneg.mpr hz
  have h := signedPow_nonneg_toENNReal_eq hz' hδ
  rw [EReal.signedPow_neg] at h
  exact neg_injective (by simpa using h)

private lemma ennreal_one_le_rpow_of_nonneg {x : ℝ≥0∞} {z : ℝ} (hx : 1 ≤ x) (hz : 0 ≤ z) :
    1 ≤ x ^ z := by
  rcases hz.eq_or_lt with rfl | hpos
  · simp
  · exact ENNReal.one_le_rpow hx hpos

private lemma ennreal_one_le_rpow_of_nonpos {x : ℝ≥0∞} {z : ℝ} (hx : x ≤ 1) (hz : z ≤ 0) :
    1 ≤ x ^ z := by
  rcases hz.eq_or_lt with rfl | hneg
  · simp
  · exact ENNReal.one_le_rpow_of_le_one_of_neg hx hneg

private lemma coe_one_add_signedPow_sub_one_distrib {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    (x y : ℝ≥0∞) :
    1 + ((1 - q : ℝ) : EReal).signedPow δ * (qdLog q δ x + qdLog q δ y) =
      1 + (((x ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ +
        (((y ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ := by
  have hnn : 0 ≤ ((1 - q : ℝ) : EReal).signedPow δ :=
    (EReal.signedPow_nonneg_iff_of_pos hδ).mpr (EReal.coe_nonneg.mpr (sub_nonneg.mpr hq))
  have hnt : ((1 - q : ℝ) : EReal).signedPow δ ≠ ⊤ := by
    rw [EReal.signedPow_coe_of_nonneg (sub_nonneg.mpr hq) hδ.ne']
    exact EReal.coe_ne_top _
  rw [EReal.left_distrib_of_nonneg_of_ne_top hnn hnt,
    signedPow_sub_one_mul_qdLog hq δ x, signedPow_sub_one_mul_qdLog hq δ y, add_assoc]

/-! ### 2. The monoid $\mathcal{M}^{-}_{q,\delta} = \{[1, \infty], \otimes_{q,\delta}\}$ -/

section MonoidGeqOne

/-- For $q \le 1$, $\delta > 0$, and $x, y \in [1, \infty]$,
$1 + |x^{1-q} - 1|_\pm^\delta + |y^{1-q} - 1|_\pm^\delta =
1 + (x^{1-q} - 1)^\delta + (y^{1-q} - 1)^\delta$. -/
theorem one_add_signedPow_sub_one_eq_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    {x y : ℝ≥0∞} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 + (((x ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ +
        (((y ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ =
      ((1 + (x ^ (1 - q) - 1) ^ δ + (y ^ (1 - q) - 1) ^ δ : ℝ≥0∞) : EReal) := by
  have h1x : 1 ≤ x ^ (1 - q) := ennreal_one_le_rpow_of_nonneg hx (sub_nonneg.mpr hq)
  have h1y : 1 ≤ y ^ (1 - q) := ennreal_one_le_rpow_of_nonneg hy (sub_nonneg.mpr hq)
  rw [ennreal_coe_sub_one_signedPow h1x hδ, ennreal_coe_sub_one_signedPow h1y hδ,
    ← EReal.coe_ennreal_one, EReal.coe_ennreal_add, EReal.coe_ennreal_add]

/-- Nonnegativity (`main.tex:404`): for $q \le 1$, $\delta > 0$, and $x, y \in [1, \infty]$,
$0 \le 1 + |x^{1-q} - 1|_\pm^\delta + |y^{1-q} - 1|_\pm^\delta$. -/
theorem zero_le_one_add_signedPow_sub_one_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    {x y : ℝ≥0∞} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (0 : EReal) ≤
      1 + (((x ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ +
        (((y ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ := by
  rw [one_add_signedPow_sub_one_eq_of_le_one hq hδ hx hy]
  exact EReal.coe_ennreal_nonneg _

/-- Nonnegativity of $\ln_{q,\delta} x + \ln_{q,\delta} y$ for $\delta > 0$ and
$x, y \in [1, \infty]$. -/
theorem zero_le_add_qdLog_of_le_one {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) : 0 ≤ qdLog q δ x + qdLog q δ y :=
  add_nonneg ((zero_le_qdLog_iff hδ).mpr hx) ((zero_le_qdLog_iff hδ).mpr hy)

/-- Range closure (`main.tex:406`): for $q \le 1$, $\delta > 0$, and $x, y \in [1, \infty]$,
$\ln_{q,\delta} x + \ln_{q,\delta} y \in \mathrm{range}(\ln_{q,\delta})$. -/
theorem mem_range_add_qdLog_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ) := by
  rw [mem_range_add_qdLog_iff hδ, coe_one_add_signedPow_sub_one_distrib hq hδ x y]
  exact zero_le_one_add_signedPow_sub_one_of_le_one hq hδ hx hy

/-- Explicit $(q, \delta)$-product formula on $[1, \infty]$ for $q < 1$ and $\delta > 0$
(`main.tex:409`):
$x \otimes_{q,\delta} y = \bigl(1 + ((x^{1-q} - 1)^\delta + (y^{1-q} - 1)^\delta)^{1/\delta}
\bigr)^{1/(1-q)}$. -/
theorem qdProd_of_lt_one_of_one_le {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    qdProd q δ x y =
      (1 + ((x ^ (1 - q) - 1) ^ δ + (y ^ (1 - q) - 1) ^ δ) ^ δ⁻¹) ^ (1 - q)⁻¹ := by
  have hmem := mem_range_add_qdLog_of_le_one hq.le hδ hx hy
  have hnn : 0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * (qdLog q δ x + qdLog q δ y) :=
    (mem_range_add_qdLog_iff hδ x y).mp hmem
  have hsub : (((1 + (x ^ (1 - q) - 1) ^ δ + (y ^ (1 - q) - 1) ^ δ : ℝ≥0∞) : EReal) - 1) =
      (((x ^ (1 - q) - 1) ^ δ + (y ^ (1 - q) - 1) ^ δ : ℝ≥0∞) : EReal) := by
    rw [add_assoc, EReal.coe_ennreal_add, EReal.coe_ennreal_one, add_comm (1 : EReal),
      ← EReal.coe_one, EReal.add_sub_cancel_right]
  rw [qdProd_of_lt_one hq hδ, max_eq_left hnn, coe_one_add_signedPow_sub_one_distrib hq.le hδ x y,
    one_add_signedPow_sub_one_eq_of_le_one hq.le hδ hx hy, hsub,
    signedPow_nonneg_toENNReal_eq (EReal.coe_ennreal_nonneg _) (inv_pos.mpr hδ),
    EReal.toENNReal_coe, ← EReal.coe_ennreal_one, ← EReal.coe_ennreal_add, EReal.toENNReal_coe]

/-- Explicit $(1, \delta)$-product formula on $[1, \infty]$ (`main.tex:410`):
for $\delta > 0$ and $x, y \in [1, \infty]$,
$x \otimes_{1,\delta} y = \exp\bigl(((\ln x)^\delta + (\ln y)^\delta)^{1/\delta}\bigr)$. -/
theorem qdProd_one_left_of_one_le {δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    qdProd 1 δ x y =
      EReal.exp ((((ENNReal.log x).toENNReal ^ δ +
        (ENNReal.log y).toENNReal ^ δ) ^ δ⁻¹ : ℝ≥0∞) : EReal) := by
  have hxlog : 0 ≤ ENNReal.log x := ENNReal.zero_le_log_iff.mpr hx
  have hylog : 0 ≤ ENNReal.log y := ENNReal.zero_le_log_iff.mpr hy
  rw [qdProd_one_left_eq hδ, signedPow_nonneg_toENNReal_eq hxlog hδ,
    signedPow_nonneg_toENNReal_eq hylog hδ, ← EReal.coe_ennreal_add,
    signedPow_nonneg_toENNReal_eq (EReal.coe_ennreal_nonneg _) (inv_pos.mpr hδ),
    EReal.toENNReal_coe]

/-- Monoid logarithmic identity (Eq. (33), `main.tex:414–415`): for $q \le 1$, $\delta > 0$,
and $x, y \in [1, \infty]$, $\ln_{q,\delta}(x \otimes_{q,\delta} y) =
\ln_{q,\delta} x + \ln_{q,\delta} y$. -/
theorem qdLog_qdProd_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    qdLog q δ (qdProd q δ x y) = qdLog q δ x + qdLog q δ y :=
  qdLog_qdProd hδ (mem_range_add_qdLog_of_le_one hq hδ hx hy)

/-- Closure of $[1, \infty]$ under $\otimes_{q,\delta}$ (`main.tex:417`): for $q \le 1$,
$\delta > 0$, and $x, y \in [1, \infty]$, $1 \le x \otimes_{q,\delta} y$. -/
theorem one_le_qdProd_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ qdProd q δ x y := by
  rw [← zero_le_qdLog_iff hδ, qdLog_qdProd_of_le_one hq hδ hx hy]
  exact zero_le_add_qdLog_of_le_one hδ hx hy

/-- Finiteness of $\otimes_{q,\delta}$ on finite inputs for $q \le 1$ and $\delta > 0$: if
$x < \infty$ and $y < \infty$, then $x \otimes_{q,\delta} y < \infty$. -/
theorem qdProd_lt_top_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : x < ⊤) (hy : y < ⊤) : qdProd q δ x y < ⊤ := by
  by_cases hmem : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ)
  · have htop : qdLog q δ ⊤ = ⊤ := by
      rcases hq.lt_or_eq with hlt | rfl
      · exact qdLog_top_of_lt_one hlt hδ
      · rw [qdLog_one_left, ENNReal.log_top, EReal.signedPow_top_of_pos hδ]
    have hxlt : qdLog q δ x < ⊤ := htop ▸ (qdLog_lt_qdLog_iff hδ).mpr hx
    have hylt : qdLog q δ y < ⊤ := htop ▸ (qdLog_lt_qdLog_iff hδ).mpr hy
    have hsum : qdLog q δ x + qdLog q δ y < ⊤ := EReal.add_lt_top hxlt.ne hylt.ne
    rw [qdProd_of_mem hmem, ← qdExp_qdLog hδ ⊤, htop]
    exact (qdExp_strictMonoOn q hδ) hmem (htop ▸ ⟨⊤, rfl⟩) hsum
  · rw [qdProd_of_not_mem hmem]
    exact ENNReal.zero_lt_top

/-- Associativity of $\otimes_{q,\delta}$ on $[1, \infty]$ (`main.tex:417`): for $q \le 1$,
$\delta > 0$, and $x, y, z \in [1, \infty]$,
$(x \otimes_{q,\delta} y) \otimes_{q,\delta} z = x \otimes_{q,\delta} (y \otimes_{q,\delta} z)$. -/
theorem qdProd_assoc_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y z : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    qdProd q δ (qdProd q δ x y) z = qdProd q δ x (qdProd q δ y z) :=
  qdProd_assoc_of_mem_range hδ
    (mem_range_add_qdLog_of_le_one hq hδ (one_le_qdProd_of_le_one hq hδ hx hy) hz)
    (mem_range_add_qdLog_of_le_one hq hδ hx hy)
    (mem_range_add_qdLog_of_le_one hq hδ hy hz)
    (mem_range_add_qdLog_of_le_one hq hδ hx (one_le_qdProd_of_le_one hq hδ hy hz))

end MonoidGeqOne

/-! ### 3. The semigroup $\mathcal{S}_{q,\delta}$ and distributivity $\mathcal{Z}_{q,\delta}$ -/

section SemigroupGeqOne

/-- Lower bound $\ln 2 \le h_{q,\delta}(x, y)$ for all $\delta > 0$ and $x, y \in [1, \infty]$. -/
theorem log_two_le_qdSumAux_of_one_le {q δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ENNReal.log 2 ≤ qdSumAux q δ x y := by
  have hxexp : 1 ≤ EReal.exp (qdLog q δ x) :=
    EReal.one_le_exp_iff.mpr ((zero_le_qdLog_iff hδ).mpr hx)
  have hyexp : 1 ≤ EReal.exp (qdLog q δ y) :=
    EReal.one_le_exp_iff.mpr ((zero_le_qdLog_iff hδ).mpr hy)
  rw [qdSumAux_def]
  exact ENNReal.log_le_log (by simpa only [one_add_one_eq_two] using add_le_add hxexp hyexp)

/-- For $q \le 1$, $\delta > 0$, and $x, y \in [1, \infty]$,
$1 + |1 - q|_\pm^\delta h_{q,\delta}(x, y) = 1 + (1 - q)^\delta h_{q,\delta}(x, y)$. -/
theorem one_add_signedPow_qdSumAux_eq_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    (x y : ℝ≥0∞) :
    1 + ((1 - q : ℝ) : EReal).signedPow δ * qdSumAux q δ x y =
      1 + (((1 - q) ^ δ : ℝ) : EReal) * qdSumAux q δ x y := by
  rw [EReal.signedPow_coe_of_nonneg (sub_nonneg.mpr hq) hδ.ne']

/-- Nonnegativity (`main.tex:461`): for $q \le 1$, $\delta > 0$, and $x, y \in [1, \infty]$,
$0 \le 1 + |1 - q|_\pm^\delta \ln(\exp(\ln_{q,\delta} x) + \exp(\ln_{q,\delta} y))$. -/
theorem zero_le_one_add_signedPow_qdSumAux_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    {x y : ℝ≥0∞} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (0 : EReal) ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * qdSumAux q δ x y := by
  rw [one_add_signedPow_qdSumAux_eq_of_le_one hq hδ]
  have hlog : 0 ≤ qdSumAux q δ x y :=
    le_trans (ENNReal.zero_le_log_iff.mpr (by norm_num)) (log_two_le_qdSumAux_of_one_le hδ hx hy)
  have hmul : 0 ≤ (((1 - q) ^ δ : ℝ) : EReal) * qdSumAux q δ x y :=
    mul_nonneg (EReal.coe_nonneg.mpr (Real.rpow_nonneg (sub_nonneg.mpr hq) _)) hlog
  exact add_nonneg zero_le_one hmul

/-- Range closure (`main.tex:463`): for $q \le 1$, $\delta > 0$, and $x, y \in [1, \infty]$,
$h_{q,\delta}(x, y) \in \mathrm{range}(\ln_{q,\delta})$. -/
theorem mem_range_qdSumAux_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) : qdSumAux q δ x y ∈ Set.range (qdLog q δ) :=
  (mem_range_qdSumAux_iff hδ x y).mpr
    (zero_le_one_add_signedPow_qdSumAux_of_le_one hq hδ hx hy)

/-- Logarithmic sum identity on $[1, \infty]$: for $q \le 1$, $\delta > 0$, and
$x, y \in [1, \infty]$, $\ln_{q,\delta}(x \oplus_{q,\delta} y) = h_{q,\delta}(x, y)$. -/
theorem qdLog_qdSum_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    qdLog q δ (qdSum q δ x y) = qdSumAux q δ x y :=
  qdLog_qdSum hδ (mem_range_qdSumAux_of_le_one hq hδ hx hy)

/-- Exponential sum identity on $[1, \infty]$: for $q \le 1$, $\delta > 0$, and
$x, y \in [1, \infty]$,
$\exp(\ln_{q,\delta}(x \oplus_{q,\delta} y)) = \exp(\ln_{q,\delta} x) + \exp(\ln_{q,\delta} y)$.
-/
theorem exp_qdLog_qdSum_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    EReal.exp (qdLog q δ (qdSum q δ x y)) =
      EReal.exp (qdLog q δ x) + EReal.exp (qdLog q δ y) :=
  exp_qdLog_qdSum hδ (mem_range_qdSumAux_of_le_one hq hδ hx hy)

private lemma qdLog_eq_ennreal_div_rpow_of_lt_one {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ)
    {x : ℝ≥0∞} (hx : 1 ≤ x) :
    qdLog q δ x =
      ((((x ^ (1 - q) - 1) / ENNReal.ofReal (1 - q)) ^ δ : ℝ≥0∞) : EReal) := by
  have hpos : 0 < 1 - q := sub_pos.mpr hq
  have h1x : 1 ≤ x ^ (1 - q) := ENNReal.one_le_rpow hx hpos
  have hqlog : qLog q x =
      (((x ^ (1 - q) - 1) / ENNReal.ofReal (1 - q) : ℝ≥0∞) : EReal) := by
    rw [qLog_of_ne_one hq.ne]
    rcases eq_or_ne x ⊤ with rfl | hxtop
    · rw [ENNReal.top_rpow_of_pos hpos, EReal.coe_ennreal_top, ← EReal.coe_one, EReal.top_sub_coe,
        EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hpos) (EReal.coe_ne_top _),
        ENNReal.top_sub ENNReal.one_ne_top, ENNReal.top_div,
        ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.ofReal_ne_top), EReal.coe_ennreal_top]
    · have hxpow : x ^ (1 - q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpos.le hxtop
      have hr1 : (1 : ℝ) ≤ (x ^ (1 - q)).toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hxpow).mpr h1x
      rw [← EReal.coe_ennreal_toReal hxpow, ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_div,
        ← ENNReal.ofReal_toReal (ENNReal.div_ne_top (ENNReal.sub_ne_top hxpow)
          (ENNReal.ofReal_pos.mpr hpos).ne'),
        ENNReal.toReal_div, ENNReal.toReal_sub_of_le h1x hxpow, ENNReal.toReal_one,
        ENNReal.toReal_ofReal hpos.le, EReal.coe_ennreal_ofReal,
        max_eq_left (div_nonneg (sub_nonneg.mpr hr1) hpos.le)]
  rw [qdLog_def, hqlog, signedPow_nonneg_toENNReal_eq (EReal.coe_ennreal_nonneg _) hδ,
    EReal.toENNReal_coe]

/-- Explicit $(q, \delta)$-sum formula on $[1, \infty]$ for $q < 1$ and $\delta > 0$
(`main.tex:466`). -/
theorem qdSum_of_lt_one_of_one_le {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    qdSum q δ x y =
      (1 + ENNReal.ofReal (1 - q) *
        ((ENNReal.log (EReal.exp
          ((((x ^ (1 - q) - 1) / ENNReal.ofReal (1 - q)) ^ δ : ℝ≥0∞) : EReal) +
          EReal.exp
          ((((y ^ (1 - q) - 1) / ENNReal.ofReal (1 - q)) ^ δ : ℝ≥0∞) : EReal))).toENNReal) ^
            δ⁻¹) ^ (1 - q)⁻¹ := by
  have hpos : 0 < 1 - q := sub_pos.mpr hq
  have hmem := mem_range_qdSumAux_of_le_one hq.le hδ hx hy
  have hnn : 0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * qdSumAux q δ x y :=
    (mem_range_qdSumAux_iff hδ x y).mp hmem
  have haux_nn : 0 ≤ qdSumAux q δ x y :=
    le_trans (ENNReal.zero_le_log_iff.mpr (by norm_num)) (log_two_le_qdSumAux_of_one_le hδ hx hy)
  have haux_eq : qdSumAux q δ x y =
      ((ENNReal.log (EReal.exp
        ((((x ^ (1 - q) - 1) / ENNReal.ofReal (1 - q)) ^ δ : ℝ≥0∞) : EReal) +
        EReal.exp
        ((((y ^ (1 - q) - 1) / ENNReal.ofReal (1 - q)) ^ δ : ℝ≥0∞) : EReal))).toENNReal :
          EReal) := by
    rw [qdSumAux_def, qdLog_eq_ennreal_div_rpow_of_lt_one hq hδ hx,
      qdLog_eq_ennreal_div_rpow_of_lt_one hq hδ hy, EReal.coe_toENNReal]
    rwa [← qdLog_eq_ennreal_div_rpow_of_lt_one hq hδ hx,
      ← qdLog_eq_ennreal_div_rpow_of_lt_one hq hδ hy, ← qdSumAux_def]
  have hcoe1q : ((1 - q : ℝ) : EReal) = ((ENNReal.ofReal (1 - q) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hpos.le]
  rw [qdSum_of_lt_one hq hδ, max_eq_left hnn,
    one_add_signedPow_qdSumAux_eq_of_le_one hq.le hδ, ← EReal.coe_one, EReal.add_sub_cancel_left,
    EReal.signedPow_mul, ← EReal.signedPow_coe_of_pos hpos, EReal.signedPow_signedPow_inv _ hδ,
    EReal.coe_one, haux_eq,
    signedPow_nonneg_toENNReal_eq (EReal.coe_ennreal_nonneg _) (inv_pos.mpr hδ),
    EReal.toENNReal_coe, hcoe1q,
    ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_one, ← EReal.coe_ennreal_add,
    EReal.toENNReal_coe]

/-- Explicit $(1, \delta)$-sum formula on $[1, \infty]$ (`main.tex:467`):
for $\delta > 0$ and $x, y \in [1, \infty]$,
$x \oplus_{1,\delta} y =
\exp\bigl((\ln(\exp((\ln x)^\delta) + \exp((\ln y)^\delta)))^{1/\delta}\bigr)$. -/
theorem qdSum_one_left_of_one_le {δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    qdSum 1 δ x y =
      EReal.exp (((ENNReal.log (EReal.exp (((ENNReal.log x).toENNReal ^ δ : ℝ≥0∞) : EReal) +
        EReal.exp (((ENNReal.log y).toENNReal ^ δ : ℝ≥0∞) : EReal))).toENNReal ^ δ⁻¹ : ℝ≥0∞) :
        EReal) := by
  have hlog : 0 ≤ ENNReal.log (EReal.exp ((ENNReal.log x).signedPow δ) +
      EReal.exp ((ENNReal.log y).signedPow δ)) := by
    rw [← qdLog_one_left, ← qdLog_one_left, ← qdSumAux_def]
    exact le_trans (ENNReal.zero_le_log_iff.mpr (by norm_num))
      (log_two_le_qdSumAux_of_one_le hδ hx hy)
  rw [qdSum_one_left_eq hδ, signedPow_nonneg_toENNReal_eq hlog (inv_pos.mpr hδ),
    signedPow_nonneg_toENNReal_eq (ENNReal.zero_le_log_iff.mpr hx) hδ,
    signedPow_nonneg_toENNReal_eq (ENNReal.zero_le_log_iff.mpr hy) hδ]

/-- Strict lower bound $1 < x \oplus_{q,\delta} y$ for $q \le 1$, $\delta > 0$, and
$x, y \in [1, \infty]$. -/
theorem one_lt_qdSum_of_one_le {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 < qdSum q δ x y := by
  rw [← zero_lt_qdLog_iff hδ, qdLog_qdSum_of_le_one hq hδ hx hy]
  have hlog2 : (0 : EReal) < ENNReal.log 2 := ENNReal.zero_lt_log_iff.mpr (by norm_num)
  exact lt_of_lt_of_le hlog2 (log_two_le_qdSumAux_of_one_le hδ hx hy)

/-- Closure of $[1, \infty]$ under $\oplus_{q,\delta}$ (`main.tex:470`): for $q \le 1$,
$\delta > 0$, and $x, y \in [1, \infty]$, $1 \le x \oplus_{q,\delta} y$. -/
theorem one_le_qdSum_of_one_le {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ qdSum q δ x y :=
  (one_lt_qdSum_of_one_le hq hδ hx hy).le

/-- Associativity of $\oplus_{q,\delta}$ on $[1, \infty]$ (`main.tex:470`): for $q \le 1$,
$\delta > 0$, and $x, y, z \in [1, \infty]$,
$(x \oplus_{q,\delta} y) \oplus_{q,\delta} z = x \oplus_{q,\delta} (y \oplus_{q,\delta} z)$. -/
theorem qdSum_assoc_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y z : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    qdSum q δ (qdSum q δ x y) z = qdSum q δ x (qdSum q δ y z) :=
  qdSum_assoc_of_mem_range hδ
    (mem_range_qdSumAux_of_le_one hq hδ (one_le_qdSum_of_one_le hq hδ hx hy) hz)
    (mem_range_qdSumAux_of_le_one hq hδ hx hy)
    (mem_range_qdSumAux_of_le_one hq hδ hy hz)
    (mem_range_qdSumAux_of_le_one hq hδ hx (one_le_qdSum_of_one_le hq hδ hy hz))

/-- Left distributivity of $\otimes_{q,\delta}$ over $\oplus_{q,\delta}$ on $[1, \infty]$
(`main.tex:474`): for $q \le 1$, $\delta > 0$, and $x, y, z \in [1, \infty]$,
$x \otimes_{q,\delta} (y \oplus_{q,\delta} z) =
(x \otimes_{q,\delta} y) \oplus_{q,\delta} (x \otimes_{q,\delta} z)$. -/
theorem qdProd_qdSum_distrib_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y z : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    qdProd q δ x (qdSum q δ y z) = qdSum q δ (qdProd q δ x y) (qdProd q δ x z) :=
  qdProd_qdSum_distrib_of_mem_range hδ
    (mem_range_qdSumAux_of_le_one hq hδ (one_le_qdProd_of_le_one hq hδ hx hy)
      (one_le_qdProd_of_le_one hq hδ hx hz))
    (mem_range_add_qdLog_of_le_one hq hδ hx hy)
    (mem_range_add_qdLog_of_le_one hq hδ hx hz)
    (mem_range_qdSumAux_of_le_one hq hδ hy hz)
    (mem_range_add_qdLog_of_le_one hq hδ hx (one_le_qdSum_of_one_le hq hδ hy hz))

/-- Right distributivity of $\otimes_{q,\delta}$ over $\oplus_{q,\delta}$ on $[1, \infty]$
(`main.tex:474`): for $q \le 1$, $\delta > 0$, and $x, y, z \in [1, \infty]$,
$(x \oplus_{q,\delta} y) \otimes_{q,\delta} z =
(x \otimes_{q,\delta} z) \oplus_{q,\delta} (y \otimes_{q,\delta} z)$. -/
theorem qdSum_qdProd_distrib_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {x y z : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    qdProd q δ (qdSum q δ x y) z = qdSum q δ (qdProd q δ x z) (qdProd q δ y z) :=
  qdSum_qdProd_distrib_of_mem_range hδ
    (mem_range_qdSumAux_of_le_one hq hδ (one_le_qdProd_of_le_one hq hδ hx hz)
      (one_le_qdProd_of_le_one hq hδ hy hz))
    (mem_range_add_qdLog_of_le_one hq hδ hx hz)
    (mem_range_add_qdLog_of_le_one hq hδ hy hz)
    (mem_range_qdSumAux_of_le_one hq hδ hx hy)
    (mem_range_add_qdLog_of_le_one hq hδ (one_le_qdSum_of_one_le hq hδ hx hy) hz)

end SemigroupGeqOne

/-! ### 4. Bundled carrier `QDGeqOne` and order/algebraic isomorphism -/

/-- Carrier $\{x \in [1, \infty]\}$ of $\mathcal{M}^{-}_{q,\delta}$, $\mathcal{S}_{q,\delta}$,
and $\mathcal{Z}_{q,\delta}$ for $q \le 1$ and $\delta > 0$. -/
@[nolint defsWithUnderscore]
def QDGeqOne {q δ : ℝ} (_hq : q ≤ 1) (_hδ : 0 < δ) : Type :=
  Set.Ici (1 : ℝ≥0∞)

namespace QDGeqOne

section API

variable {q δ : ℝ} {hq : q ≤ 1} {hδ : 0 < δ}

/-- Construct an element of `QDGeqOne hq hδ` from `x : ℝ≥0∞` satisfying `1 ≤ x`. -/
@[nolint defsWithUnderscore]
def mk (x : ℝ≥0∞) (hx : 1 ≤ x) : QDGeqOne hq hδ :=
  ⟨x, hx⟩

/-- Underlying extended nonnegative real value of an element of `QDGeqOne hq hδ`. -/
@[coe, nolint defsWithUnderscore] def val (x : QDGeqOne hq hδ) : ℝ≥0∞ :=
  x.1

/-- Every element of `QDGeqOne hq hδ` satisfies `1 ≤ x.val`. -/
theorem one_le (x : QDGeqOne hq hδ) : 1 ≤ x.val :=
  x.2

/-- Extensionality for `QDGeqOne hq hδ`. -/
@[ext]
theorem ext {x y : QDGeqOne hq hδ} (h : x.val = y.val) : x = y :=
  Subtype.ext h

@[simp, grind =]
theorem val_mk (x : ℝ≥0∞) (hx : 1 ≤ x) : (mk (hq := hq) (hδ := hδ) x hx).val = x := by
  rfl

@[simp, grind =]
theorem mk_val (x : QDGeqOne hq hδ) : mk (hq := hq) (hδ := hδ) x.val x.one_le = x :=
  Subtype.eta x x.2

/-- Coercion from `QDGeqOne hq hδ` to `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
instance (hq : q ≤ 1) (hδ : 0 < δ) : CoeOut (QDGeqOne hq hδ) ℝ≥0∞ where
  coe := QDGeqOne.val

/-- Partial order on `QDGeqOne hq hδ` inherited from `Set.Ici (1 : ℝ≥0∞)`. -/
@[nolint defsWithUnderscore]
instance (hq : q ≤ 1) (hδ : 0 < δ) : PartialOrder (QDGeqOne hq hδ) :=
  inferInstanceAs (PartialOrder (Set.Ici (1 : ℝ≥0∞)))

@[simp, grind =]
theorem le_iff {x y : QDGeqOne hq hδ} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

@[simp, grind =]
theorem lt_iff {x y : QDGeqOne hq hδ} : x < y ↔ x.val < y.val :=
  Iff.rfl

/-- $(q, \delta)$-multiplication $\otimes_{q,\delta}$ on `QDGeqOne hq hδ`. -/
@[nolint defsWithUnderscore]
instance (hq : q ≤ 1) (hδ : 0 < δ) : Mul (QDGeqOne hq hδ) where
  mul x y := mk (qdProd q δ x.val y.val) (one_le_qdProd_of_le_one hq hδ x.one_le y.one_le)

/-- Neutral element $1 \in [1, \infty]$ on `QDGeqOne hq hδ`. -/
@[nolint defsWithUnderscore]
instance (hq : q ≤ 1) (hδ : 0 < δ) : One (QDGeqOne hq hδ) where
  one := mk 1 le_rfl

/-- $(q, \delta)$-addition $\oplus_{q,\delta}$ on `QDGeqOne hq hδ`. -/
@[nolint defsWithUnderscore]
instance (hq : q ≤ 1) (hδ : 0 < δ) : Add (QDGeqOne hq hδ) where
  add x y := mk (qdSum q δ x.val y.val) (one_le_qdSum_of_one_le hq hδ x.one_le y.one_le)

@[simp, grind =]
theorem val_mul (x y : QDGeqOne hq hδ) : (x * y).val = qdProd q δ x.val y.val := by
  rfl

@[simp, grind =]
theorem val_one : (1 : QDGeqOne hq hδ).val = 1 := by
  rfl

@[simp, grind =]
theorem val_add (x y : QDGeqOne hq hδ) : (x + y).val = qdSum q δ x.val y.val := by
  rfl

/-- Commutative monoid $\mathcal{M}^{-}_{q,\delta} = \{[1, \infty], \otimes_{q,\delta}\}$
(`main.tex:417`). -/
@[nolint defsWithUnderscore]
instance (hq : q ≤ 1) (hδ : 0 < δ) : CommMonoid (QDGeqOne hq hδ) where
  mul_assoc x y z := by
    ext; simp [val_mul, qdProd_assoc_of_le_one hq hδ x.one_le y.one_le z.one_le]
  one_mul x := by ext; simp [val_mul, val_one, qdProd_one_left hδ x.val]
  mul_one x := by ext; simp [val_mul, val_one, qdProd_one_right hδ x.val]
  mul_comm x y := by ext; simp [val_mul, qdProd_comm q δ x.val y.val]

/-- Commutative semigroup $\mathcal{S}_{q,\delta} = \{[1, \infty], \oplus_{q,\delta}\}$
(`main.tex:470`). -/
@[nolint defsWithUnderscore]
instance (hq : q ≤ 1) (hδ : 0 < δ) : AddCommSemigroup (QDGeqOne hq hδ) where
  add_assoc x y z := by
    ext; simp [val_add, qdSum_assoc_of_le_one hq hδ x.one_le y.one_le z.one_le]
  add_comm x y := by ext; simp [val_add, qdSum_comm q δ x.val y.val]

/-- Distributivity structure $\mathcal{Z}_{q,\delta} = \{[1, \infty], \otimes_{q,\delta},
\oplus_{q,\delta}\}$ (`main.tex:474`). -/
@[nolint defsWithUnderscore]
instance (hq : q ≤ 1) (hδ : 0 < δ) : Distrib (QDGeqOne hq hδ) where
  left_distrib x y z := by
    ext; simp [val_mul, val_add, qdProd_qdSum_distrib_of_le_one hq hδ x.one_le y.one_le z.one_le]
  right_distrib x y z := by
    ext; simp [val_mul, val_add, qdSum_qdProd_distrib_of_le_one hq hδ x.one_le y.one_le z.one_le]

/-- The additive semigroup $\mathcal{S}_{q,\delta}$ on $[1, \infty]$ has no additive identity. -/
theorem no_add_zero (hq : q ≤ 1) (hδ : 0 < δ) : ¬ ∃ z : QDGeqOne hq hδ, ∀ x, x + z = x := by
  rintro ⟨z, hz⟩
  have h1 := congrArg val (hz 1)
  rw [val_add, val_one] at h1
  exact (one_lt_qdSum_of_one_le hq hδ le_rfl z.one_le).ne' h1

/-- Monotonicity of $\otimes_{q,\delta}$ on `QDGeqOne hq hδ`. -/
theorem mul_le_mul {x₁ x₂ y₁ y₂ : QDGeqOne hq hδ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    x₁ * y₁ ≤ x₂ * y₂ := by
  rw [le_iff, ← qdLog_le_qdLog_iff hδ, val_mul, val_mul,
    qdLog_qdProd_of_le_one hq hδ x₁.one_le y₁.one_le,
    qdLog_qdProd_of_le_one hq hδ x₂.one_le y₂.one_le]
  exact _root_.add_le_add
    ((qdLog_le_qdLog_iff hδ).mpr (le_iff.mp hx))
    ((qdLog_le_qdLog_iff hδ).mpr (le_iff.mp hy))

/-- Monotonicity of $\oplus_{q,\delta}$ on `QDGeqOne hq hδ`. -/
theorem add_le_add {x₁ x₂ y₁ y₂ : QDGeqOne hq hδ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    x₁ + y₁ ≤ x₂ + y₂ := by
  rw [le_iff, ← qdLog_le_qdLog_iff hδ, ← EReal.exp_le_exp_iff, val_add, val_add,
    exp_qdLog_qdSum_of_le_one hq hδ x₁.one_le y₁.one_le,
    exp_qdLog_qdSum_of_le_one hq hδ x₂.one_le y₂.one_le]
  exact _root_.add_le_add
    (EReal.exp_monotone ((qdLog_le_qdLog_iff hδ).mpr (le_iff.mp hx)))
    (EReal.exp_monotone ((qdLog_le_qdLog_iff hδ).mpr (le_iff.mp hy)))

/-- Ordered-monoid structure on `QDGeqOne hq hδ`. -/
instance (hq : q ≤ 1) (hδ : 0 < δ) : IsOrderedMonoid (QDGeqOne hq hδ) where
  mul_le_mul_left _ _ h _ := mul_le_mul h le_rfl

/-- Left monotonicity of $\oplus_{q,\delta}$ on `QDGeqOne hq hδ`. -/
instance (hq : q ≤ 1) (hδ : 0 < δ) : AddLeftMono (QDGeqOne hq hδ) where
  elim _ _ _ h := add_le_add le_rfl h

end API

end QDGeqOne

private lemma mem_range_qdLog_of_nonneg_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    {w : EReal} (hw : 0 ≤ w) : w ∈ Set.range (qdLog q δ) := by
  rcases hq.lt_or_eq with hlt | rfl
  · rw [range_qdLog_eq_Ici hlt hδ, Set.mem_Ici]
    have hneg : ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal) ≤ 0 :=
      EReal.coe_nonpos.mpr (neg_nonpos.mpr (inv_nonneg.mpr
        (Real.rpow_nonneg (sub_pos.mpr hlt).le _)))
    exact hneg.trans hw
  · rw [range_qdLog_eq_univ hδ]
    trivial

/-- Canonical order and algebraic isomorphism $x \mapsto \exp(\ln_{q,\delta} x)$ from
`QDGeqOne hq hδ` to `Set.Ici (1 : ℝ≥0∞)` sending `1`, `*`, and `+` to `1`, `*`, and `+`. -/
@[nolint defsWithUnderscore]
def qdGeqOneToIciOrderIso {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) :
    QDGeqOne hq hδ ≃o Set.Ici (1 : ℝ≥0∞) where
  toFun x := ⟨EReal.exp (qdLog q δ x.val),
    Set.mem_Ici.mpr (EReal.one_le_exp_iff.mpr ((zero_le_qdLog_iff hδ).mpr x.one_le))⟩
  invFun y := QDGeqOne.mk (qdExp q δ (ENNReal.log y.1)) (by
    have hmem := mem_range_qdLog_of_nonneg_of_le_one hq hδ (ENNReal.zero_le_log_iff.mpr y.2)
    rw [← zero_le_qdLog_iff hδ, qdLog_qdExp hδ hmem]
    exact ENNReal.zero_le_log_iff.mpr y.2)
  left_inv x := QDGeqOne.ext (by dsimp only; rw [QDGeqOne.val_mk, EReal.log_exp, qdExp_qdLog hδ])
  right_inv y := Subtype.ext (by
    dsimp only
    have hmem := mem_range_qdLog_of_nonneg_of_le_one hq hδ (ENNReal.zero_le_log_iff.mpr y.2)
    rw [QDGeqOne.val_mk, qdLog_qdExp hδ hmem, ENNReal.exp_log])
  map_rel_iff' {x y} := by
    change EReal.exp (qdLog q δ x.val) ≤ EReal.exp (qdLog q δ y.val) ↔ x ≤ y
    rw [EReal.exp_le_exp_iff, qdLog_le_qdLog_iff hδ, QDGeqOne.le_iff]

/-- Definitional formula for `qdGeqOneToIciOrderIso`. -/
theorem qdGeqOneToIciOrderIso_def {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) :
    ⇑(qdGeqOneToIciOrderIso hq hδ) = fun x ↦ ⟨EReal.exp (qdLog q δ x.val),
      Set.mem_Ici.mpr (EReal.one_le_exp_iff.mpr ((zero_le_qdLog_iff hδ).mpr x.one_le))⟩ := by
  unfold qdGeqOneToIciOrderIso; rfl

@[simp, grind =]
theorem qdGeqOneToIciOrderIso_apply_val {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    (x : QDGeqOne hq hδ) :
    ((qdGeqOneToIciOrderIso hq hδ x : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞) =
      EReal.exp (qdLog q δ x.val) := by
  unfold qdGeqOneToIciOrderIso; rfl

@[simp, grind =]
theorem qdGeqOneToIciOrderIso_symm_apply_val {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    (y : Set.Ici (1 : ℝ≥0∞)) :
    ((qdGeqOneToIciOrderIso hq hδ).symm y).val = qdExp q δ (ENNReal.log (y : ℝ≥0∞)) := by
  unfold qdGeqOneToIciOrderIso; rfl

/-- `qdGeqOneToIciOrderIso` maps `1` to `⟨1, Set.mem_Ici.mpr le_rfl⟩`. -/
@[simp, grind =]
theorem qdGeqOneToIciOrderIso_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) :
    qdGeqOneToIciOrderIso hq hδ 1 = ⟨1, Set.mem_Ici.mpr le_rfl⟩ := by
  ext
  simp [qdGeqOneToIciOrderIso_apply_val, qdLog_one_right]

/-- `qdGeqOneToIciOrderIso` maps `*` to multiplication in `ℝ≥0∞`. -/
theorem qdGeqOneToIciOrderIso_mul_val {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    (x y : QDGeqOne hq hδ) :
    ((qdGeqOneToIciOrderIso hq hδ (x * y) : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞) =
      ((qdGeqOneToIciOrderIso hq hδ x : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞) *
        ((qdGeqOneToIciOrderIso hq hδ y : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [qdGeqOneToIciOrderIso_apply_val, qdGeqOneToIciOrderIso_apply_val,
    qdGeqOneToIciOrderIso_apply_val, QDGeqOne.val_mul,
    qdLog_qdProd_of_le_one hq hδ x.one_le y.one_le, EReal.exp_add]

/-- `qdGeqOneToIciOrderIso` maps `*` to multiplication on `Set.Ici (1 : ℝ≥0∞)`. -/
theorem qdGeqOneToIciOrderIso_mul {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    (x y : QDGeqOne hq hδ) :
    qdGeqOneToIciOrderIso hq hδ (x * y) =
      ⟨((qdGeqOneToIciOrderIso hq hδ x : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞) *
        ((qdGeqOneToIciOrderIso hq hδ y : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞),
        Set.mem_Ici.mpr (one_le_mul (qdGeqOneToIciOrderIso hq hδ x).2
          (qdGeqOneToIciOrderIso hq hδ y).2)⟩ :=
  Subtype.ext (qdGeqOneToIciOrderIso_mul_val hq hδ x y)

/-- `qdGeqOneToIciOrderIso` maps `+` to addition in `ℝ≥0∞`. -/
theorem qdGeqOneToIciOrderIso_add_val {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    (x y : QDGeqOne hq hδ) :
    ((qdGeqOneToIciOrderIso hq hδ (x + y) : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞) =
      ((qdGeqOneToIciOrderIso hq hδ x : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞) +
        ((qdGeqOneToIciOrderIso hq hδ y : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [qdGeqOneToIciOrderIso_apply_val, qdGeqOneToIciOrderIso_apply_val,
    qdGeqOneToIciOrderIso_apply_val, QDGeqOne.val_add,
    exp_qdLog_qdSum_of_le_one hq hδ x.one_le y.one_le]

/-- `qdGeqOneToIciOrderIso` maps `+` to addition on `Set.Ici (1 : ℝ≥0∞)`. -/
theorem qdGeqOneToIciOrderIso_add {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    (x y : QDGeqOne hq hδ) :
    qdGeqOneToIciOrderIso hq hδ (x + y) =
      ⟨((qdGeqOneToIciOrderIso hq hδ x : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞) +
        ((qdGeqOneToIciOrderIso hq hδ y : Set.Ici (1 : ℝ≥0∞)) : ℝ≥0∞),
        Set.mem_Ici.mpr ((qdGeqOneToIciOrderIso hq hδ x).2.trans le_self_add)⟩ :=
  Subtype.ext (qdGeqOneToIciOrderIso_add_val hq hδ x y)

/-! ### 5. Monoid $\mathcal{M}^{+}_{q,\delta} = \{[0, 1], \otimes_{q,\delta}\}$,
`QDLeOne`, and $\oplus_{q,\delta}$ non-closure -/

section MonoidLeOne

/-- For $q \ge 1$, $\delta > 0$, and $x, y \in [0, 1]$,
$1 + |x^{1-q} - 1|_\pm^\delta + |y^{1-q} - 1|_\pm^\delta =
1 + (x^{1-q} - 1)^\delta + (y^{1-q} - 1)^\delta$. -/
theorem one_add_signedPow_sub_one_eq_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1) :
    1 + (((x ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ +
        (((y ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ =
      ((1 + (x ^ (1 - q) - 1) ^ δ + (y ^ (1 - q) - 1) ^ δ : ℝ≥0∞) : EReal) := by
  have h1x : 1 ≤ x ^ (1 - q) := ennreal_one_le_rpow_of_nonpos hx (sub_nonpos.mpr hq)
  have h1y : 1 ≤ y ^ (1 - q) := ennreal_one_le_rpow_of_nonpos hy (sub_nonpos.mpr hq)
  rw [ennreal_coe_sub_one_signedPow h1x hδ, ennreal_coe_sub_one_signedPow h1y hδ,
    ← EReal.coe_ennreal_one, EReal.coe_ennreal_add, EReal.coe_ennreal_add]

/-- Nonnegativity (`main.tex:479`): for $q \ge 1$, $\delta > 0$, and $x, y \in [0, 1]$,
$0 \le 1 + |x^{1-q} - 1|_\pm^\delta + |y^{1-q} - 1|_\pm^\delta$. -/
theorem zero_le_one_add_signedPow_sub_one_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1) :
    (0 : EReal) ≤
      1 + (((x ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ +
        (((y ^ (1 - q) : ℝ≥0∞) : EReal) - 1).signedPow δ := by
  rw [one_add_signedPow_sub_one_eq_of_one_le hq hδ hx hy]
  exact EReal.coe_ennreal_nonneg _

/-- Range closure (`main.tex:481`): for $q \ge 1$, $\delta > 0$, and $x, y \in [0, 1]$,
$\ln_{q,\delta} x + \ln_{q,\delta} y \in \mathrm{range}(\ln_{q,\delta})$. -/
theorem mem_range_add_qdLog_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : x ≤ 1) (hy : y ≤ 1) : qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ) := by
  rcases hq.lt_or_eq with hgt | rfl
  · rw [range_qdLog_eq_Iic hgt hδ, Set.mem_Iic]
    have hxle : qdLog q δ x ≤ 0 := (qdLog_le_zero_iff hδ).mpr hx
    have hyle : qdLog q δ y ≤ 0 := (qdLog_le_zero_iff hδ).mpr hy
    have htop : (0 : EReal) ≤ (((q - 1) ^ δ)⁻¹ : ℝ) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.rpow_nonneg (sub_pos.mpr hgt).le _))
    exact (add_nonpos hxle hyle).trans htop
  · rw [range_qdLog_eq_univ hδ]
    trivial

private lemma signedPow_sub_one_mul_qdLog_of_pos_le_one {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    {x : ℝ≥0∞} (_hx0 : 0 < x) (hx1 : x ≤ 1) :
    ((1 - q : ℝ) : EReal).signedPow δ * qdLog q δ x =
      (((x ^ (1 - q) - 1) ^ δ : ℝ≥0∞) : EReal) := by
  have hneg : 1 - q < 0 := sub_neg.mpr hq
  have h1x : 1 ≤ x ^ (1 - q) := ENNReal.one_le_rpow_of_le_one_of_neg hx1 hneg
  rw [qdLog_def, qLog_of_ne_one hq.ne', div_eq_mul_inv, ← EReal.coe_inv, ← EReal.signedPow_mul,
    mul_comm, mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hneg.ne, EReal.coe_one, mul_one,
    ennreal_coe_sub_one_signedPow h1x hδ]

/-- Explicit $(q, \delta)$-product formula on $[0, 1]$ for $q > 1$ and $\delta > 0$
(`main.tex:485`):
$x \otimes_{q,\delta} y = \bigl(1 + ((x^{1-q} - 1)^\delta + (y^{1-q} - 1)^\delta)^{1/\delta}
\bigr)^{1/(1-q)}$. -/
theorem qdProd_of_one_lt_of_le_one {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : x ≤ 1) (hy : y ≤ 1) :
    qdProd q δ x y =
      (1 + ((x ^ (1 - q) - 1) ^ δ + (y ^ (1 - q) - 1) ^ δ) ^ δ⁻¹) ^ (1 - q)⁻¹ := by
  have hneg : 1 - q < 0 := sub_neg.mpr hq
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [qdProd_zero_left hδ, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hq.le h.1).elim),
      ENNReal.zero_rpow_of_neg hneg, ENNReal.top_sub ENNReal.one_ne_top, ENNReal.top_rpow_of_pos hδ,
      top_add, ENNReal.top_rpow_of_pos (inv_pos.mpr hδ), add_top,
      ENNReal.top_rpow_of_neg (inv_neg''.mpr hneg)]
  · rcases eq_or_ne y 0 with rfl | hy0
    · rw [qdProd_zero_right hδ, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hq.le h.1).elim),
        ENNReal.zero_rpow_of_neg hneg, ENNReal.top_sub ENNReal.one_ne_top,
        ENNReal.top_rpow_of_pos hδ, add_top, ENNReal.top_rpow_of_pos (inv_pos.mpr hδ),
        add_top, ENNReal.top_rpow_of_neg (inv_neg''.mpr hneg)]
    · have hxpos : 0 < x := pos_iff_ne_zero.mpr hx0
      have hypos : 0 < y := pos_iff_ne_zero.mpr hy0
      have hmem := mem_range_add_qdLog_of_one_le hq.le hδ hx hy
      have hx_fin : qdLog q δ x ≠ ⊥ ∧ qdLog q δ x ≠ ⊤ := by
        have h1 : qdLog q δ 0 < qdLog q δ x := (qdLog_lt_qdLog_iff hδ).mpr hxpos
        have h2 : qdLog q δ x ≤ 0 := (qdLog_le_zero_iff hδ).mpr hx
        rw [qdLog_zero_of_one_lt hq hδ] at h1
        exact ⟨h1.ne', (lt_of_le_of_lt h2 EReal.zero_lt_top).ne⟩
      have hy_fin : qdLog q δ y ≠ ⊥ ∧ qdLog q δ y ≠ ⊤ := by
        have h1 : qdLog q δ 0 < qdLog q δ y := (qdLog_lt_qdLog_iff hδ).mpr hypos
        have h2 : qdLog q δ y ≤ 0 := (qdLog_le_zero_iff hδ).mpr hy
        rw [qdLog_zero_of_one_lt hq hδ] at h1
        exact ⟨h1.ne', (lt_of_le_of_lt h2 EReal.zero_lt_top).ne⟩
      have hscale : ((1 - q : ℝ) : EReal).signedPow δ * (qdLog q δ x + qdLog q δ y) =
          ((((x ^ (1 - q) - 1) ^ δ + (y ^ (1 - q) - 1) ^ δ : ℝ≥0∞)) : EReal) := by
        have hdis : ((1 - q : ℝ) : EReal).signedPow δ * (qdLog q δ x + qdLog q δ y) =
            ((1 - q : ℝ) : EReal).signedPow δ * qdLog q δ x +
              ((1 - q : ℝ) : EReal).signedPow δ * qdLog q δ y := by
          rw [← EReal.coe_toReal hx_fin.2 hx_fin.1, ← EReal.coe_toReal hy_fin.2 hy_fin.1,
            EReal.signedPow_coe_of_neg hneg, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul,
            ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
          congr 1; ring
        rw [hdis, signedPow_sub_one_mul_qdLog_of_pos_le_one hq hδ hxpos hx,
          signedPow_sub_one_mul_qdLog_of_pos_le_one hq hδ hypos hy, EReal.coe_ennreal_add]
      have hnonneg : 0 ≤ 1 + ((1 - q : ℝ) : EReal).signedPow δ * (qdLog q δ x + qdLog q δ y) :=
        (mem_range_add_qdLog_iff hδ x y).mp hmem
      rw [qdProd_of_one_lt_of_mem_range hq hδ hmem, max_eq_left hnonneg, ← EReal.coe_one,
        EReal.add_sub_cancel_left, hscale,
        signedPow_nonneg_toENNReal_eq (EReal.coe_ennreal_nonneg _) (inv_pos.mpr hδ),
        EReal.toENNReal_coe, EReal.coe_one, ← EReal.coe_ennreal_one, ← EReal.coe_ennreal_add,
        EReal.toENNReal_coe]

/-- Explicit $(1, \delta)$-product formula on $[0, 1]$ (`main.tex:486`):
for $\delta > 0$ and $x, y \in [0, 1]$,
$x \otimes_{1,\delta} y = \exp\bigl(-((-\ln x)^\delta + (-\ln y)^\delta)^{1/\delta}\bigr)$. -/
theorem qdProd_one_left_of_le_one {δ : ℝ} (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : x ≤ 1) (hy : y ≤ 1) :
    qdProd 1 δ x y =
      EReal.exp (-((((-(ENNReal.log x)).toENNReal ^ δ +
        (-(ENNReal.log y)).toENNReal ^ δ) ^ δ⁻¹ : ℝ≥0∞) : EReal)) := by
  have hxlog : ENNReal.log x ≤ 0 := ENNReal.log_le_zero_iff.mpr hx
  have hylog : ENNReal.log y ≤ 0 := ENNReal.log_le_zero_iff.mpr hy
  have hneg_add : -(((-(ENNReal.log x)).toENNReal ^ δ : ℝ≥0∞) : EReal) +
      -(((-(ENNReal.log y)).toENNReal ^ δ : ℝ≥0∞) : EReal) =
      -((((-ENNReal.log x).toENNReal ^ δ + (-ENNReal.log y).toENNReal ^ δ : ℝ≥0∞) : EReal)) := by
    rw [EReal.coe_ennreal_add,
      EReal.neg_add (Or.inl (EReal.coe_ennreal_ne_bot _)) (Or.inr (EReal.coe_ennreal_ne_bot _)),
      sub_eq_add_neg]
  rw [qdProd_one_left_eq hδ, neg_signedPow_toENNReal_eq hxlog hδ,
    neg_signedPow_toENNReal_eq hylog hδ, hneg_add, EReal.signedPow_neg,
    signedPow_nonneg_toENNReal_eq (EReal.coe_ennreal_nonneg _) (inv_pos.mpr hδ),
    EReal.toENNReal_coe]

/-- Monoid logarithmic identity on $[0, 1]$ (`main.tex:489–490`): for $q \ge 1$, $\delta > 0$,
and $x, y \in [0, 1]$,
$\ln_{q,\delta}(x \otimes_{q,\delta} y) = \ln_{q,\delta} x + \ln_{q,\delta} y$. -/
theorem qdLog_qdProd_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : x ≤ 1) (hy : y ≤ 1) :
    qdLog q δ (qdProd q δ x y) = qdLog q δ x + qdLog q δ y :=
  qdLog_qdProd hδ (mem_range_add_qdLog_of_one_le hq hδ hx hy)

/-- Closure of $[0, 1]$ under $\otimes_{q,\delta}$ (`main.tex:490`): for $q \ge 1$,
$\delta > 0$, and $x, y \in [0, 1]$, $x \otimes_{q,\delta} y \le 1$. -/
theorem qdProd_le_one_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) {x y : ℝ≥0∞}
    (hx : x ≤ 1) (hy : y ≤ 1) : qdProd q δ x y ≤ 1 := by
  rw [← qdLog_le_zero_iff hδ, qdLog_qdProd_of_one_le hq hδ hx hy]
  exact add_nonpos ((qdLog_le_zero_iff hδ).mpr hx) ((qdLog_le_zero_iff hδ).mpr hy)

/-- Associativity of $\otimes_{q,\delta}$ on $[0, 1]$ (`main.tex:490`): for $q \ge 1$,
$\delta > 0$, and $x, y, z \in [0, 1]$,
$(x \otimes_{q,\delta} y) \otimes_{q,\delta} z = x \otimes_{q,\delta} (y \otimes_{q,\delta} z)$. -/
theorem qdProd_assoc_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) {x y z : ℝ≥0∞}
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    qdProd q δ (qdProd q δ x y) z = qdProd q δ x (qdProd q δ y z) :=
  qdProd_assoc_of_mem_range hδ
    (mem_range_add_qdLog_of_one_le hq hδ (qdProd_le_one_of_one_le hq hδ hx hy) hz)
    (mem_range_add_qdLog_of_one_le hq hδ hx hy)
    (mem_range_add_qdLog_of_one_le hq hδ hy hz)
    (mem_range_add_qdLog_of_one_le hq hδ hx (qdProd_le_one_of_one_le hq hδ hy hz))

/-- Carrier $\{x \in [0, 1]\}$ of the monoid $\mathcal{M}^{+}_{q,\delta}$ for $q \ge 1$ and
$\delta > 0$. -/
@[nolint defsWithUnderscore]
def QDLeOne {q δ : ℝ} (_hq : 1 ≤ q) (_hδ : 0 < δ) : Type :=
  Set.Iic (1 : ℝ≥0∞)

namespace QDLeOne

section API

variable {q δ : ℝ} {hq : 1 ≤ q} {hδ : 0 < δ}

/-- Construct an element of `QDLeOne hq hδ` from `x : ℝ≥0∞` satisfying `x ≤ 1`. -/
@[nolint defsWithUnderscore]
def mk (x : ℝ≥0∞) (hx : x ≤ 1) : QDLeOne hq hδ :=
  ⟨x, hx⟩

/-- Underlying extended nonnegative real value of an element of `QDLeOne hq hδ`. -/
@[coe, nolint defsWithUnderscore] def val (x : QDLeOne hq hδ) : ℝ≥0∞ :=
  x.1

/-- Every element of `QDLeOne hq hδ` satisfies `x.val ≤ 1`. -/
theorem le_one (x : QDLeOne hq hδ) : x.val ≤ 1 :=
  x.2

/-- Extensionality for `QDLeOne hq hδ`. -/
@[ext]
theorem ext {x y : QDLeOne hq hδ} (h : x.val = y.val) : x = y :=
  Subtype.ext h

@[simp, grind =]
theorem val_mk (x : ℝ≥0∞) (hx : x ≤ 1) : (mk (hq := hq) (hδ := hδ) x hx).val = x := by
  rfl

@[simp, grind =]
theorem mk_val (x : QDLeOne hq hδ) : mk (hq := hq) (hδ := hδ) x.val x.le_one = x :=
  Subtype.eta x x.2

/-- Coercion from `QDLeOne hq hδ` to `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
instance (hq : 1 ≤ q) (hδ : 0 < δ) : CoeOut (QDLeOne hq hδ) ℝ≥0∞ where
  coe := QDLeOne.val

/-- Partial order on `QDLeOne hq hδ` inherited from `Set.Iic (1 : ℝ≥0∞)`. -/
@[nolint defsWithUnderscore]
instance (hq : 1 ≤ q) (hδ : 0 < δ) : PartialOrder (QDLeOne hq hδ) :=
  inferInstanceAs (PartialOrder (Set.Iic (1 : ℝ≥0∞)))

@[simp, grind =]
theorem le_iff {x y : QDLeOne hq hδ} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

@[simp, grind =]
theorem lt_iff {x y : QDLeOne hq hδ} : x < y ↔ x.val < y.val :=
  Iff.rfl

/-- $(q, \delta)$-multiplication $\otimes_{q,\delta}$ on `QDLeOne hq hδ`. -/
@[nolint defsWithUnderscore]
instance (hq : 1 ≤ q) (hδ : 0 < δ) : Mul (QDLeOne hq hδ) where
  mul x y := mk (qdProd q δ x.val y.val) (qdProd_le_one_of_one_le hq hδ x.le_one y.le_one)

/-- Neutral element $1 \in [0, 1]$ on `QDLeOne hq hδ`. -/
@[nolint defsWithUnderscore]
instance (hq : 1 ≤ q) (hδ : 0 < δ) : One (QDLeOne hq hδ) where
  one := mk 1 le_rfl

/-- Absorbing element $0 \in [0, 1]$ on `QDLeOne hq hδ`. -/
@[nolint defsWithUnderscore]
instance (hq : 1 ≤ q) (hδ : 0 < δ) : Zero (QDLeOne hq hδ) where
  zero := mk 0 zero_le_one

@[simp, grind =]
theorem val_mul (x y : QDLeOne hq hδ) : (x * y).val = qdProd q δ x.val y.val := by
  rfl

@[simp, grind =]
theorem val_one : (1 : QDLeOne hq hδ).val = 1 := by
  rfl

@[simp, grind =]
theorem val_zero : (0 : QDLeOne hq hδ).val = 0 := by
  rfl

/-- Commutative monoid $\mathcal{M}^{+}_{q,\delta} = \{[0, 1], \otimes_{q,\delta}\}$
(`main.tex:490`). -/
@[nolint defsWithUnderscore]
instance (hq : 1 ≤ q) (hδ : 0 < δ) : CommMonoid (QDLeOne hq hδ) where
  mul_assoc x y z := by
    ext; simp [val_mul, qdProd_assoc_of_one_le hq hδ x.le_one y.le_one z.le_one]
  one_mul x := by ext; simp [val_mul, val_one, qdProd_one_left hδ x.val]
  mul_one x := by ext; simp [val_mul, val_one, qdProd_one_right hδ x.val]
  mul_comm x y := by ext; simp [val_mul, qdProd_comm q δ x.val y.val]

@[simp, grind =]
theorem zero_mul (x : QDLeOne hq hδ) : 0 * x = 0 :=
  ext (by rw [val_mul, val_zero, qdProd_zero_left hδ,
    ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hq h.1).elim)])

@[simp, grind =]
theorem mul_zero (x : QDLeOne hq hδ) : x * 0 = 0 :=
  ext (by rw [val_mul, val_zero, qdProd_zero_right hδ,
    ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hq h.1).elim)])

/-- Monotonicity of $\otimes_{q,\delta}$ on `QDLeOne hq hδ`. -/
theorem mul_le_mul {x₁ x₂ y₁ y₂ : QDLeOne hq hδ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    x₁ * y₁ ≤ x₂ * y₂ := by
  rw [le_iff, ← qdLog_le_qdLog_iff hδ, val_mul, val_mul,
    qdLog_qdProd_of_one_le hq hδ x₁.le_one y₁.le_one,
    qdLog_qdProd_of_one_le hq hδ x₂.le_one y₂.le_one]
  exact _root_.add_le_add
    ((qdLog_le_qdLog_iff hδ).mpr (le_iff.mp hx))
    ((qdLog_le_qdLog_iff hδ).mpr (le_iff.mp hy))

/-- Ordered-monoid structure on `QDLeOne hq hδ`. -/
instance (hq : 1 ≤ q) (hδ : 0 < δ) : IsOrderedMonoid (QDLeOne hq hδ) where
  mul_le_mul_left _ _ h _ := mul_le_mul h le_rfl

end API

end QDLeOne

private lemma mem_range_qdLog_of_nonpos_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    {w : EReal} (hw : w ≤ 0) : w ∈ Set.range (qdLog q δ) := by
  rcases hq.lt_or_eq with hgt | rfl
  · rw [range_qdLog_eq_Iic hgt hδ, Set.mem_Iic]
    have hpos : (0 : EReal) ≤ (((q - 1) ^ δ)⁻¹ : ℝ) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.rpow_nonneg (sub_pos.mpr hgt).le _))
    exact hw.trans hpos
  · rw [range_qdLog_eq_univ hδ]
    trivial

/-- Canonical order and algebraic isomorphism $x \mapsto \exp(\ln_{q,\delta} x)$ from
`QDLeOne hq hδ` to `Set.Iic (1 : ℝ≥0∞)` sending `1`, `0`, and `*` to `1`, `0`, and `*`. -/
@[nolint defsWithUnderscore]
def qdLeOneToIicOrderIso {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) :
    QDLeOne hq hδ ≃o Set.Iic (1 : ℝ≥0∞) where
  toFun x := ⟨EReal.exp (qdLog q δ x.val),
    Set.mem_Iic.mpr (EReal.exp_le_one_iff.mpr ((qdLog_le_zero_iff hδ).mpr x.le_one))⟩
  invFun y := QDLeOne.mk (qdExp q δ (ENNReal.log y.1)) (by
    have hmem := mem_range_qdLog_of_nonpos_of_one_le hq hδ (ENNReal.log_le_zero_iff.mpr y.2)
    rw [← qdLog_le_zero_iff hδ, qdLog_qdExp hδ hmem]
    exact ENNReal.log_le_zero_iff.mpr y.2)
  left_inv x := QDLeOne.ext (by dsimp only; rw [QDLeOne.val_mk, EReal.log_exp, qdExp_qdLog hδ])
  right_inv y := Subtype.ext (by
    dsimp only
    have hmem := mem_range_qdLog_of_nonpos_of_one_le hq hδ (ENNReal.log_le_zero_iff.mpr y.2)
    rw [QDLeOne.val_mk, qdLog_qdExp hδ hmem, ENNReal.exp_log])
  map_rel_iff' {x y} := by
    change EReal.exp (qdLog q δ x.val) ≤ EReal.exp (qdLog q δ y.val) ↔ x ≤ y
    rw [EReal.exp_le_exp_iff, qdLog_le_qdLog_iff hδ, QDLeOne.le_iff]

/-- Definitional formula for `qdLeOneToIicOrderIso`. -/
theorem qdLeOneToIicOrderIso_def {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) :
    ⇑(qdLeOneToIicOrderIso hq hδ) = fun x ↦ ⟨EReal.exp (qdLog q δ x.val),
      Set.mem_Iic.mpr (EReal.exp_le_one_iff.mpr ((qdLog_le_zero_iff hδ).mpr x.le_one))⟩ := by
  unfold qdLeOneToIicOrderIso; rfl

@[simp, grind =]
theorem qdLeOneToIicOrderIso_apply_val {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    (x : QDLeOne hq hδ) :
    ((qdLeOneToIicOrderIso hq hδ x : Set.Iic (1 : ℝ≥0∞)) : ℝ≥0∞) =
      EReal.exp (qdLog q δ x.val) := by
  unfold qdLeOneToIicOrderIso; rfl

@[simp, grind =]
theorem qdLeOneToIicOrderIso_symm_apply_val {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    (y : Set.Iic (1 : ℝ≥0∞)) :
    ((qdLeOneToIicOrderIso hq hδ).symm y).val = qdExp q δ (ENNReal.log (y : ℝ≥0∞)) := by
  unfold qdLeOneToIicOrderIso; rfl

/-- `qdLeOneToIicOrderIso` maps `1` to `⟨1, Set.mem_Iic.mpr le_rfl⟩`. -/
@[simp, grind =]
theorem qdLeOneToIicOrderIso_one {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) :
    qdLeOneToIicOrderIso hq hδ 1 = ⟨1, Set.mem_Iic.mpr le_rfl⟩ := by
  ext
  simp [qdLeOneToIicOrderIso_apply_val, qdLog_one_right]

/-- `qdLeOneToIicOrderIso` maps `0` to `⟨0, Set.mem_Iic.mpr zero_le_one⟩`. -/
@[simp, grind =]
theorem qdLeOneToIicOrderIso_zero {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) :
    qdLeOneToIicOrderIso hq hδ 0 = ⟨0, Set.mem_Iic.mpr zero_le_one⟩ := by
  ext
  have hbot : qdLog q δ 0 = ⊥ := by
    rcases hq.lt_or_eq with hgt | rfl
    · exact qdLog_zero_of_one_lt hgt hδ
    · rw [qdLog_one_left, ENNReal.log_zero, EReal.signedPow_bot_of_pos hδ]
  simp [qdLeOneToIicOrderIso_apply_val, QDLeOne.val_zero, hbot]

/-- `qdLeOneToIicOrderIso` maps `*` to multiplication in `ℝ≥0∞`. -/
theorem qdLeOneToIicOrderIso_mul_val {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    (x y : QDLeOne hq hδ) :
    ((qdLeOneToIicOrderIso hq hδ (x * y) : Set.Iic (1 : ℝ≥0∞)) : ℝ≥0∞) =
      ((qdLeOneToIicOrderIso hq hδ x : Set.Iic (1 : ℝ≥0∞)) : ℝ≥0∞) *
        ((qdLeOneToIicOrderIso hq hδ y : Set.Iic (1 : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [qdLeOneToIicOrderIso_apply_val, qdLeOneToIicOrderIso_apply_val,
    qdLeOneToIicOrderIso_apply_val, QDLeOne.val_mul,
    qdLog_qdProd_of_one_le hq hδ x.le_one y.le_one, EReal.exp_add]

/-- `qdLeOneToIicOrderIso` maps `*` to multiplication on `Set.Iic (1 : ℝ≥0∞)`. -/
theorem qdLeOneToIicOrderIso_mul {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    (x y : QDLeOne hq hδ) :
    qdLeOneToIicOrderIso hq hδ (x * y) =
      ⟨((qdLeOneToIicOrderIso hq hδ x : Set.Iic (1 : ℝ≥0∞)) : ℝ≥0∞) *
        ((qdLeOneToIicOrderIso hq hδ y : Set.Iic (1 : ℝ≥0∞)) : ℝ≥0∞),
        Set.mem_Iic.mpr (mul_le_one' (qdLeOneToIicOrderIso hq hδ x).2
          (qdLeOneToIicOrderIso hq hδ y).2)⟩ :=
  Subtype.ext (qdLeOneToIicOrderIso_mul_val hq hδ x y)

/-- Exact criterion for $1 < 1 \oplus_{q,\delta} 1$ when $q > 1$ and $\delta > 0$:
$1 < 1 \oplus_{q,\delta} 1 \iff \ln 2 \le (q - 1)^{-\delta}$. -/
theorem one_lt_qdSum_one_one_iff_of_one_lt {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    1 < qdSum q δ 1 1 ↔ Real.log 2 ≤ ((q - 1) ^ δ)⁻¹ := by
  have haux : qdSumAux q δ 1 1 = ((Real.log 2 : ℝ) : EReal) := by
    rw [qdSumAux_def, qdLog_one_right, EReal.exp_zero, one_add_one_eq_two,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos (by norm_num)]
  have hmem_iff : qdSumAux q δ 1 1 ∈ Set.range (qdLog q δ) ↔ Real.log 2 ≤ ((q - 1) ^ δ)⁻¹ := by
    rw [range_qdLog_eq_Iic hq hδ, Set.mem_Iic, haux, EReal.coe_le_coe_iff]
  constructor
  · intro hgt
    by_contra hnot
    have hnot_mem : qdSumAux q δ 1 1 ∉ Set.range (qdLog q δ) := hmem_iff.not.mpr hnot
    rw [qdSum_of_not_mem hnot_mem] at hgt
    exact not_lt_of_ge zero_le_one hgt
  · intro hle
    have hmem : qdSumAux q δ 1 1 ∈ Set.range (qdLog q δ) := hmem_iff.mpr hle
    rw [← zero_lt_qdLog_iff hδ, qdLog_qdSum hδ hmem, haux, EReal.coe_pos]
    exact Real.log_pos (by norm_num)

/-- Under the sharp range bound $\ln 2 \le (q - 1)^{-\delta}$, $1 < 1 \oplus_{q,\delta} 1$
for $q > 1$ and $\delta > 0$, showing $\oplus_{q,\delta}$ escapes $[0, 1]$. -/
theorem one_lt_qdSum_one_one_of_one_lt {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (hbd : Real.log 2 ≤ ((q - 1) ^ δ)⁻¹) : 1 < qdSum q δ 1 1 :=
  (one_lt_qdSum_one_one_iff_of_one_lt hq hδ).mpr hbd

/-- Concrete non-closure witness at $(q, \delta) = (2, 1)$: $1 < 1 \oplus_{2,1} 1$. -/
theorem one_lt_qdSum_two_one_one_one : 1 < qdSum 2 1 1 1 := by
  refine one_lt_qdSum_one_one_of_one_lt (by norm_num) one_pos ?_
  norm_num
  have hexp : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp |>.le

/-- Sharpness witness showing why `hbd` cannot be dropped in `one_lt_qdSum_one_one_of_one_lt`:
at $(q, \delta) = (3, 1)$, $(3 - 1)^{-1} = 1/2 < \ln 2$, so $1 \oplus_{3,1} 1 = 0$. -/
theorem qdSum_three_one_one_one_eq_zero : qdSum 3 1 1 1 = 0 := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := Real.add_one_lt_exp (show (-(1 / 2) : ℝ) ≠ 0 by norm_num)
      rw [Real.exp_neg] at h
      have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul := mul_lt_mul_of_pos_right h hp
      rw [inv_mul_cancel₀ hp.ne'] at hmul
      linarith
    rwa [← Real.log_lt_log_iff (Real.exp_pos _) (by norm_num), Real.log_exp] at hexp
  have hnot : qdSumAux 3 1 1 1 ∉ Set.range (qdLog 3 1) := by
    rw [range_qdLog_eq_Iic (by norm_num) one_pos, Set.mem_Iic, qdSumAux_def, qdLog_one_right,
      EReal.exp_zero, one_add_one_eq_two, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ENNReal.log_ofReal_of_pos (by norm_num)]
    norm_num [EReal.coe_le_coe_iff]
    linarith
  exact qdSum_of_not_mem hnot

/-- Unconditional non-closure of $\oplus_{q,\delta}$ on $[0, 1]$ for all $q \ge 1$ and
$\delta > 0$: there exists $x \in [0, 1]$ such that $1 < x \oplus_{q,\delta} 1$. -/
theorem exists_one_lt_qdSum_of_one_le {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) :
    ∃ x : ℝ≥0∞, x ≤ 1 ∧ 1 < qdSum q δ x 1 := by
  rcases hq.eq_or_lt with rfl | hgt
  · exact ⟨1, le_rfl, one_lt_qdSum_of_one_le le_rfl hδ le_rfl le_rfl⟩
  · let m : ℝ := min (Real.log 2 / 2) (((q - 1) ^ δ)⁻¹ / 2)
    have hq_pos : 0 < ((q - 1) ^ δ)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hgt) _)
    have hm_pos : 0 < m := lt_min (half_pos (Real.log_pos (by norm_num))) (half_pos hq_pos)
    have hm_lt_log2 : m < Real.log 2 :=
      (min_le_left _ _).trans_lt (half_lt_self (Real.log_pos (by norm_num)))
    have hexp_gt1 : 1 < Real.exp m := Real.one_lt_exp_iff.mpr hm_pos
    have hexp_lt2 : Real.exp m < 2 := by
      have h := Real.exp_lt_exp.mpr hm_lt_log2
      rwa [Real.exp_log (by norm_num)] at h
    let a : ℝ := Real.log (Real.exp m - 1)
    have ha_neg : a < 0 := Real.log_neg (by linarith) (by linarith)
    have ha_mem : (a : EReal) ∈ Set.range (qdLog q δ) :=
      mem_range_qdLog_of_nonpos_of_one_le hgt.le hδ (EReal.coe_nonpos.mpr ha_neg.le)
    refine ⟨qdExp q δ (a : EReal), ?_, ?_⟩
    · rw [← qdLog_le_zero_iff hδ, qdLog_qdExp hδ ha_mem, EReal.coe_nonpos]
      exact ha_neg.le
    · have haux : qdSumAux q δ (qdExp q δ (a : EReal)) 1 = (m : EReal) := by
        rw [qdSumAux_def, qdLog_qdExp hδ ha_mem, qdLog_one_right, EReal.exp_zero, EReal.exp_coe,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one,
          ENNReal.log_ofReal_of_pos (add_pos (Real.exp_pos _) zero_lt_one), EReal.coe_eq_coe_iff,
          Real.exp_log (by linarith), sub_add_cancel, Real.log_exp]
      have hmem : qdSumAux q δ (qdExp q δ (a : EReal)) 1 ∈ Set.range (qdLog q δ) := by
        rw [range_qdLog_eq_Iic hgt hδ, Set.mem_Iic, haux, EReal.coe_le_coe_iff]
        exact (min_le_right _ _).trans (half_le_self hq_pos.le)
      rw [← zero_lt_qdLog_iff hδ, qdLog_qdSum hδ hmem, haux, EReal.coe_pos]
      exact hm_pos

end MonoidLeOne

/-! ### 6. Section 4 summary and Pythagorean monoid witness -/

section ConclusionSummary

/-- Failure of additive neutrality for $q < 1$ (`main.tex:493`): for $q < 1$ and $\delta > 0$,
$0 < 0 \oplus_{q,\delta} z$ for every $z \in [0, \infty]$. -/
theorem zero_lt_qdSum_zero_of_lt_one {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) (z : ℝ≥0∞) :
    0 < qdSum q δ 0 z := by
  have h0_le : qdLog q δ 0 ≤ qdLog q δ z := (qdLog_le_qdLog_iff hδ).mpr bot_le
  have hexp0_pos : 0 < EReal.exp (qdLog q δ 0) := by
    rw [qdLog_zero_of_lt_one hq, EReal.exp_coe]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hexp0_nt : EReal.exp (qdLog q δ 0) ≠ ⊤ := by
    rw [qdLog_zero_of_lt_one hq, EReal.exp_coe]
    exact ENNReal.ofReal_ne_top
  have hexpz_pos : 0 < EReal.exp (qdLog q δ z) :=
    lt_of_lt_of_le hexp0_pos (EReal.exp_monotone h0_le)
  have hlt : qdLog q δ 0 < qdSumAux q δ 0 z := by
    rw [← EReal.log_exp (qdLog q δ 0), qdSumAux_def]
    exact ENNReal.log_lt_log (ENNReal.lt_add_right hexp0_nt hexpz_pos.ne')
  have hmem : qdSumAux q δ 0 z ∈ Set.range (qdLog q δ) := by
    rw [range_qdLog_eq_Ici hq hδ, Set.mem_Ici, ← qdLog_zero_of_lt_one hq]
    exact hlt.le
  rw [← qdLog_lt_qdLog_iff hδ, qdLog_qdSum hδ hmem]
  exact hlt

/-- For $q < 1$ and $\delta > 0$, $0 < 0 \oplus_{q,\delta} 0$. -/
theorem zero_lt_qdSum_zero_zero_of_lt_one {q δ : ℝ} (hq : q < 1) (hδ : 0 < δ) :
    0 < qdSum q δ 0 0 :=
  zero_lt_qdSum_zero_of_lt_one hq hδ 0

/-- Exact characterization of $0$ as a $(q, \delta)$-additive identity (`main.tex:493`):
for $\delta > 0$, $(\forall x \in [0, \infty], x \oplus_{q,\delta} 0 = x) \iff 1 \le q$. -/
theorem qdSum_zero_identity_iff (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∀ x : ℝ≥0∞, qdSum q δ x 0 = x) ↔ 1 ≤ q := by
  constructor
  · intro h
    by_contra! hlt
    exact (zero_lt_qdSum_zero_zero_of_lt_one hlt hδ).ne' (h 0)
  · exact fun hq x ↦ qdSum_zero_right_of_one_le hq hδ x

/-- Exact characterization of existence of any $(q, \delta)$-additive identity on $[0, \infty]$:
for $\delta > 0$, $(\exists z \in [0, \infty], \forall x \in [0, \infty], x \oplus_{q,\delta} z = x)
\iff 1 \le q$. -/
theorem exists_qdSum_identity_iff (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∃ z : ℝ≥0∞, ∀ x : ℝ≥0∞, qdSum q δ x z = x) ↔ 1 ≤ q := by
  constructor
  · rintro ⟨z, hz⟩
    by_contra! hlt
    exact (zero_lt_qdSum_zero_of_lt_one hlt hδ z).ne' (hz 0)
  · exact fun hq ↦ ⟨0, qdSum_zero_right_of_one_le hq hδ⟩

/-- Summary of the deformed algebra $\mathcal{A}_{q,\delta} = \{[0, \infty], \otimes_{q,\delta},
\oplus_{q,\delta}\}$ and its Boltzmann–Gibbs specialization $\mathcal{A}_{1,1} =
\{[0, \infty], \times, +\}$ (`main.tex:492–495`). -/
theorem qdAlgebra_summary (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∀ x : ℝ≥0∞, qdProd q δ x 1 = x) ∧
      (∀ x y : ℝ≥0∞, qdProd q δ x y = qdProd q δ y x) ∧
      (∀ x y : ℝ≥0∞, qdSum q δ x y = qdSum q δ y x) ∧
      ((∀ x : ℝ≥0∞, qdSum q δ x 0 = x) ↔ 1 ≤ q) ∧
      (∀ x y : ℝ≥0∞, qdProd 1 1 x y = x * y ∧ qdSum 1 1 x y = x + y) :=
  ⟨qdProd_one_right hδ, qdProd_comm q δ, qdSum_comm q δ, qdSum_zero_identity_iff q hδ,
    fun x y ↦ ⟨qdProd_one_one x y, qdSum_one_one x y⟩⟩

/-- Concrete Pythagorean witnesses in the bundled monoids `QDGeqOne` (at $(q, \delta) = (0, 2)$)
and `QDLeOne` (at $(q, \delta) = (2, 2)$): $4 \otimes_{0,2} 5 = 6$ and
$(1/4) \otimes_{2,2} (1/5) = 1/6$ (`3^2 + 4^2 = 5^2`). -/
theorem pythagorean_monoid_witness :
    let hq0 : (0 : ℝ) ≤ 1 := by norm_num
    let hδ2 : (0 : ℝ) < 2 := by norm_num
    let hq2 : (1 : ℝ) ≤ 2 := by norm_num
    let w4 : QDGeqOne hq0 hδ2 := QDGeqOne.mk 4 (by norm_num)
    let w5 : QDGeqOne hq0 hδ2 := QDGeqOne.mk 5 (by norm_num)
    let w6 : QDGeqOne hq0 hδ2 := QDGeqOne.mk 6 (by norm_num)
    let v4 : QDLeOne hq2 hδ2 := QDLeOne.mk (4 : ℝ≥0∞)⁻¹ (by norm_num)
    let v5 : QDLeOne hq2 hδ2 := QDLeOne.mk (5 : ℝ≥0∞)⁻¹ (by norm_num)
    let v6 : QDLeOne hq2 hδ2 := QDLeOne.mk (6 : ℝ≥0∞)⁻¹ (by norm_num)
    w4 * w5 = w6 ∧ (w6 : ℝ≥0∞) ≠ (w4 : ℝ≥0∞) * (w5 : ℝ≥0∞) ∧ v4 * v5 = v6 := by
  intro hq0 hδ2 hq2 w4 w5 w6 v4 v5 v6
  have h25 : ((25 : ℝ≥0∞) ^ (2 : ℝ)⁻¹) = 5 := by
    rw [show (25 : ℝ≥0∞) = (5 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
    norm_num
  have hsq : ∀ {a : ℝ≥0∞}, a ^ (2 : ℝ) = a * a := fun {a} ↦ by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, sq]
  have h4_sub : (4 : ℝ≥0∞) - 1 = 3 := by
    rw [show (4 : ℝ≥0∞) = 3 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  have h5_sub : (5 : ℝ≥0∞) - 1 = 4 := by
    rw [show (5 : ℝ≥0∞) = 4 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  refine ⟨?_, ?_, ?_⟩
  · apply QDGeqOne.ext
    rw [QDGeqOne.val_mul, QDGeqOne.val_mk, QDGeqOne.val_mk, QDGeqOne.val_mk,
      qdProd_of_lt_one_of_one_le (by norm_num) hδ2 (by norm_num) (by norm_num),
      show (1 - (0 : ℝ)) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
      h4_sub, h5_sub, hsq, hsq, inv_one, ENNReal.rpow_one,
      show (3 : ℝ≥0∞) * 3 + 4 * 4 = 25 by norm_num, h25]
    norm_num
  · norm_num [w4, w5, w6]
  · apply QDLeOne.ext
    rw [QDLeOne.val_mul, QDLeOne.val_mk, QDLeOne.val_mk, QDLeOne.val_mk,
      qdProd_of_one_lt_of_le_one (by norm_num) hδ2 (by norm_num) (by norm_num),
      show (1 - (2 : ℝ)) = -1 by norm_num, ENNReal.rpow_neg_one, ENNReal.rpow_neg_one,
      inv_inv, inv_inv, inv_neg, inv_one, ENNReal.rpow_neg_one,
      h4_sub, h5_sub, hsq, hsq,
      show (3 : ℝ≥0∞) * 3 + 4 * 4 = 25 by norm_num, h25]
    norm_num

end ConclusionSummary

end Papers.arxiv_2508_13324

end
