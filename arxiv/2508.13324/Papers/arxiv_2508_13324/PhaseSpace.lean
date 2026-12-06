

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

public import Papers.arxiv_2508_13324.NonadditiveEntropies
public import Papers.arxiv_2508_13324.QDeltaCalculus

import PaperLib.Data.EReal.Scaling
import TauCeti.Data.EReal.Operations

/-!
# Phase-Space Composition, Additivity, and Extensivity (`arXiv:2508.13324v2`, Section 3.1)

Formalization of the phase-space and entropic-additivity analysis from Section 3.1
(`main.tex:419–457`) of Leandro Lyra Braga Dognini and Constantino Tsallis,
*Generalized Algebra Grounded on Nonadditive Entropies* (`arXiv:2508.13324v2`,
`main.tex`), including:

1. **$(q, \delta)$-logarithmic decomposition of `qDeltaKEntropy`**:
   `qDeltaKEntropy_eq_sum_qdLog`, unconditional `qDeltaKEntropy_add_eq_sum_qdLog_add`,
   range/domain-guarded `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_mem_range` and
   `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_le_one`, and `qDeltaKEntropy_prod_eq_sum_qdLog_mul`.
2. **Counterexamples and repaired universal nonadditivity**:
   - `erratum_qDeltaKEntropy_add_ne_sum_qdLog_qdProd_two_one`: unguarded `main.tex:429` fails at
     $(q, \delta) = (2, 1)$ on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ uniform ($4k/3 \ne 0$, and
     directly in `EReal` against $k \cdot \bot \in \{\bot, \top\}$).
   - `erratum_qDeltaKEntropy_add_eq_prod_zero_half`: pointwise $\ne$ in `main.tex:430` and
     universal per-pair nonadditivity on independent pairs fail at $(q, \delta) = (0, 1/2)$ on
     $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ uniform.
   - `not_qDeltaKEntropy_pi_const_eq_mul_of_ne_one_one`,
     `not_qDeltaKEntropy_pi_eq_sum_of_ne_one_one`, and `not_qDeltaKEntropy_additive_of_ne_one_one`:
     repaired universal non-extensivity ($N \ge 2$) and functional nonadditivity for all $k \ne 0$,
     $\delta > 0$, $(q, \delta) \ne (1, 1)$.
3. **Boltzmann–Gibbs $N$-system extensivity and equiprobable $(q, \delta)$-equivalence**:
   `isProbDist_pi`, `bgEntropy_pi`, `bgEntropy_pi_const`, `qdProdFin`, `qdProdFin_zero`,
   `qdProdFin_succ`, `qdProdFin_two`, `one_le_qdProdFin_of_le_one`, `qdLog_qdProdFin_of_le_one`,
   `qDeltaKEntropy_uniform_real_add_eq_iff_eq_qdProd`,
   `qDeltaKEntropy_uniform_add_eq_iff_card_eq_qdProd`,
   `qDeltaKEntropy_uniform_real_pi_add_eq_iff_eq_qdProdFin`,
   `qDeltaKEntropy_uniform_pi_add_eq_iff_card_eq_qdProdFin`, and `pythagorean_phase_space_witness`.

## Main declarations

- `qDeltaKEntropy_eq_sum_qdLog`, `qDeltaKEntropy_add_eq_sum_qdLog_add`,
  `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_mem_range`,
  `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_le_one`,
  `erratum_qDeltaKEntropy_add_ne_sum_qdLog_qdProd_two_one`, `qDeltaKEntropy_prod_eq_sum_qdLog_mul`,
  `erratum_qDeltaKEntropy_add_eq_prod_zero_half`.
- `isProbDist_pi`, `bgEntropy_pi`, `bgEntropy_pi_const`,
  `not_qDeltaKEntropy_pi_const_eq_mul_of_ne_one_one`, `not_qDeltaKEntropy_pi_eq_sum_of_ne_one_one`,
  `not_qDeltaKEntropy_additive_of_ne_one_one`.
- `qdProdFin`, `qdProdFin_zero`, `qdProdFin_succ`, `qdProdFin_two`, `one_le_qdProdFin_of_le_one`,
  `qdLog_qdProdFin_of_le_one`, `qDeltaKEntropy_uniform_real_add_eq_iff_eq_qdProd`,
  `qDeltaKEntropy_uniform_add_eq_iff_card_eq_qdProd`,
  `qDeltaKEntropy_uniform_real_pi_add_eq_iff_eq_qdProdFin`,
  `qDeltaKEntropy_uniform_pi_add_eq_iff_card_eq_qdProdFin`, `pythagorean_phase_space_witness`.

## Source correspondence

In `main.tex`:
- Section 3.1 (Eqs. (34)–(38), `main.tex:419–457`):
  `qDeltaKEntropy_eq_sum_qdLog`, `qDeltaKEntropy_add_eq_sum_qdLog_add`,
  `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_mem_range`,
  `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_le_one`,
  `erratum_qDeltaKEntropy_add_ne_sum_qdLog_qdProd_two_one`, `qDeltaKEntropy_prod_eq_sum_qdLog_mul`,
  `erratum_qDeltaKEntropy_add_eq_prod_zero_half`, `isProbDist_pi`, `bgEntropy_pi`,
  `bgEntropy_pi_const`, `not_qDeltaKEntropy_pi_const_eq_mul_of_ne_one_one`,
  `not_qDeltaKEntropy_pi_eq_sum_of_ne_one_one`, `not_qDeltaKEntropy_additive_of_ne_one_one`,
  `qdProdFin`, `qdProdFin_zero`, `qdProdFin_succ`, `qdProdFin_two`, `one_le_qdProdFin_of_le_one`,
  `qdLog_qdProdFin_of_le_one`, `qDeltaKEntropy_uniform_real_add_eq_iff_eq_qdProd`,
  `qDeltaKEntropy_uniform_add_eq_iff_card_eq_qdProd`,
  `qDeltaKEntropy_uniform_real_pi_add_eq_iff_eq_qdProdFin`,
  `qDeltaKEntropy_uniform_pi_add_eq_iff_card_eq_qdProdFin`, `pythagorean_phase_space_witness`.

## Formalization notes

- **Range guard in the $(q, \delta)$-product entropy sum** (`main.tex:429`): the unguarded equality
  $S_{q,\delta}(\mu) + S_{q,\delta}(\nu) =
  k \sum_{i,j} \mu_i \nu_j \ln_{q,\delta}(1/\mu_i \otimes_{q,\delta} 1/\nu_j)$
  requires $\ln_{q,\delta}(1/\mu_i) + \ln_{q,\delta}(1/\nu_j) \in \mathrm{range}(\ln_{q,\delta})$ on
  the support; for $q > 1$, $\otimes_{q,\delta}$ evaluates to $0$ outside
  $\mathrm{range}(\ln_{q,\delta})$, where $\ln_{q,\delta}(0) = \bot$. At $(q, \delta) = (2, 1)$
  on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ uniform, this diverges both in `EReal`
  ($4k/3 \ne k \cdot \bot \in \{\bot, \top\}$) and after `.toReal` ($4k/3 \ne 0$)
  (`erratum_qDeltaKEntropy_add_ne_sum_qdLog_qdProd_two_one`), and holds with the corresponding
  hypotheses in `qDeltaKEntropy_add_eq_sum_qdLog_add`,
  `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_mem_range`, and
  `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_le_one`.
- **Pointwise and per-pair nonadditivity** (`main.tex:427–432`): the pointwise inequality $\ne$ in
  `main.tex:430` and the statement that $S_{q,\delta}$ fails additivity on arbitrary independent
  systems for $(q, \delta) \ne (1, 1)$ fail at $(q, \delta) = (0, 1/2)$ on
  $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ uniform
  (`erratum_qDeltaKEntropy_add_eq_prod_zero_half`), while universal nonadditivity as an entropic
  functional holds via `not_qDeltaKEntropy_additive_of_ne_one_one`,
  `not_qDeltaKEntropy_pi_const_eq_mul_of_ne_one_one`, and
  `not_qDeltaKEntropy_pi_eq_sum_of_ne_one_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13324

open scoped BigOperators ENNReal NNReal
open Filter Finset InformationTheory ProbabilityTheory

variable {X Y : Type*}

/-! ### 1. Private logarithmic finiteness and range helpers -/

private lemma mem_range_add_qdLog_of_le_one_aux {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ)
    {x y : ℝ≥0∞} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ) := by
  have hnn : 0 ≤ qdLog q δ x + qdLog q δ y :=
    add_nonneg ((zero_le_qdLog_iff hδ).mpr hx) ((zero_le_qdLog_iff hδ).mpr hy)
  rcases hq.lt_or_eq with hlt | rfl
  · rw [range_qdLog_eq_Ici hlt hδ, Set.mem_Ici]
    have hneg : ((-((1 - q) ^ δ)⁻¹ : ℝ) : EReal) ≤ 0 :=
      EReal.coe_nonpos.mpr (neg_nonpos.mpr (inv_nonneg.mpr
        (Real.rpow_nonneg (sub_pos.mpr hlt).le _)))
    exact hneg.trans hnn
  · rw [range_qdLog_eq_univ hδ]
    trivial

private lemma mem_range_add_qdLog_of_one_le_aux {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1) :
    qdLog q δ x + qdLog q δ y ∈ Set.range (qdLog q δ) := by
  have hnp : qdLog q δ x + qdLog q δ y ≤ 0 :=
    add_nonpos ((qdLog_le_zero_iff hδ).mpr hx) ((qdLog_le_zero_iff hδ).mpr hy)
  rcases hq.lt_or_eq with hgt | rfl
  · rw [range_qdLog_eq_Iic hgt hδ, Set.mem_Iic]
    have hpos : (0 : EReal) ≤ (((q - 1) ^ δ)⁻¹ : ℝ) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.rpow_nonneg (sub_pos.mpr hgt).le _))
    exact hnp.trans hpos
  · rw [range_qdLog_eq_univ hδ]
    trivial

private lemma qdLog_ennreal_of_one_le_finite (q : ℝ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ≥0∞}
    (hx1 : 1 ≤ x) (hxtop : x ≠ ⊤) :
    qdLog q δ x ≠ ⊥ ∧ qdLog q δ x ≠ ⊤ ∧
      (qdLog q δ x).toReal = ((qLog q x).toReal) ^ δ := by
  have hqlog_nn : 0 ≤ qLog q x := zero_le_qLog_iff.mpr hx1
  have hqlog_nt : qLog q x ≠ ⊤ := by
    by_cases hq1 : q = 1
    · subst hq1; rw [qLog_one]; exact (ENNReal.log_lt_top_iff.mpr (lt_top_iff_ne_top.mpr hxtop)).ne
    · have hxpos : 0 < x.toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hx1).ne' hxtop
      rw [← ENNReal.ofReal_toReal hxtop, qLog_ofReal_of_pos hq1 hxpos]
      exact EReal.coe_ne_top _
  have hqlog_nb : qLog q x ≠ ⊥ := (lt_of_lt_of_le EReal.bot_lt_zero hqlog_nn).ne'
  have hcoe : ((qLog q x).toReal : EReal) = qLog q x := EReal.coe_toReal hqlog_nt hqlog_nb
  have hr_nn : 0 ≤ (qLog q x).toReal := EReal.coe_nonneg.mp (hcoe.symm ▸ hqlog_nn)
  have hqd : qdLog q δ x = (((qLog q x).toReal ^ δ : ℝ) : EReal) := by
    conv_lhs => rw [qdLog_def, ← hcoe, EReal.signedPow_coe_of_nonneg hr_nn hδ.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [hqd]; exact EReal.coe_ne_bot _
  · rw [hqd]; exact EReal.coe_ne_top _
  · rw [hqd, EReal.toReal_coe]

/-! ### 2. $(q, \delta)$-logarithmic decomposition and counterexamples -/

/-- Expression of $S_{q,\delta}(\nu)$ in terms of $\ln_{q,\delta}(1 / \nu(x))$ for every
$\delta > 0$ and probability distribution $\nu$ on a finite type $X$. -/
theorem qDeltaKEntropy_eq_sum_qdLog [Fintype X] (k q : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    qDeltaKEntropy k q δ ν =
      k * ∑ x : X, ν x * (qdLog q δ (ENNReal.ofReal (ν x))⁻¹).toReal := by
  rw [qDeltaKEntropy_eq_sum_qLog k q δ hν]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · have hxinv_ge : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (ν x))⁻¹ :=
      ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr (hν.le_one x))
    have hxinv_nt : (ENNReal.ofReal (ν x))⁻¹ ≠ ⊤ := by
      rw [ENNReal.inv_ne_top]
      exact (ENNReal.ofReal_pos.mpr hxpos).ne'
    rw [(qdLog_ennreal_of_one_le_finite q hδ hxinv_ge hxinv_nt).2.2]

/-- Unconditional sum-of-logs identity (`main.tex:429` repaired): for all $k, q \in \mathbb{R}$,
$\delta > 0$, and probability distributions $\mu, \nu$,
$S_{q,\delta}(\mu) + S_{q,\delta}(\nu) =
k \sum_{x,y} \mu(x) \nu(y) \, (\ln_{q,\delta}(1/\mu(x)) + \ln_{q,\delta}(1/\nu(y)))$. -/
theorem qDeltaKEntropy_add_eq_sum_qdLog_add [Fintype X] [Fintype Y] (k q : ℝ) {δ : ℝ}
    (hδ : 0 < δ) {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    qDeltaKEntropy k q δ μ + qDeltaKEntropy k q δ ν =
      k * ∑ x : X, ∑ y : Y, (μ x * ν y) *
        (qdLog q δ (ENNReal.ofReal (μ x))⁻¹ + qdLog q δ (ENNReal.ofReal (ν y))⁻¹).toReal := by
  rw [qDeltaKEntropy_eq_sum_qdLog k q hδ hμ, qDeltaKEntropy_eq_sum_qdLog k q hδ hν, ← mul_add]
  congr 1
  have h1 : ∑ x : X, μ x * (qdLog q δ (ENNReal.ofReal (μ x))⁻¹).toReal =
      ∑ x : X, ∑ y : Y, μ x * ν y * (qdLog q δ (ENNReal.ofReal (μ x))⁻¹).toReal := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc
      μ x * (qdLog q δ (ENNReal.ofReal (μ x))⁻¹).toReal =
          μ x * (qdLog q δ (ENNReal.ofReal (μ x))⁻¹).toReal * ∑ y : Y, ν y := by
        rw [hν.sum_eq_one, mul_one]
      _ = ∑ y : Y, μ x * ν y * (qdLog q δ (ENNReal.ofReal (μ x))⁻¹).toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
  have h2 : ∑ y : Y, ν y * (qdLog q δ (ENNReal.ofReal (ν y))⁻¹).toReal =
      ∑ x : X, ∑ y : Y, μ x * ν y * (qdLog q δ (ENNReal.ofReal (ν y))⁻¹).toReal := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc
      ν y * (qdLog q δ (ENNReal.ofReal (ν y))⁻¹).toReal =
          (∑ x : X, μ x) * (ν y * (qdLog q δ (ENNReal.ofReal (ν y))⁻¹).toReal) := by
        rw [hμ.sum_eq_one, one_mul]
      _ = ∑ x : X, μ x * ν y * (qdLog q δ (ENNReal.ofReal (ν y))⁻¹).toReal := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases eq_or_lt_of_le (hμ.nonneg x) with hx0 | hxpos
  · simp [← hx0]
  rcases eq_or_lt_of_le (hν.nonneg y) with hy0 | hypos
  · simp [← hy0]
  have hxinv_ge : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (μ x))⁻¹ :=
    ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr (hμ.le_one x))
  have hyinv_ge : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (ν y))⁻¹ :=
    ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr (hν.le_one y))
  have hxinv_nt : (ENNReal.ofReal (μ x))⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact (ENNReal.ofReal_pos.mpr hxpos).ne'
  have hyinv_nt : (ENNReal.ofReal (ν y))⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact (ENNReal.ofReal_pos.mpr hypos).ne'
  have hxfin := qdLog_ennreal_of_one_le_finite q hδ hxinv_ge hxinv_nt
  have hyfin := qdLog_ennreal_of_one_le_finite q hδ hyinv_ge hyinv_nt
  rw [EReal.toReal_add hxfin.2.1 hxfin.1 hyfin.2.1 hyfin.1, mul_add]

/-- Range-guarded $(q, \delta)$-product sum identity (`main.tex:429` repaired):
when $\ln_{q,\delta}(1/\mu(x)) + \ln_{q,\delta}(1/\nu(y)) \in \mathrm{range}(\ln_{q,\delta})$ on
the support, $S_{q,\delta}(\mu) + S_{q,\delta}(\nu) =
k \sum_{x, y} \mu(x) \nu(y) \ln_{q,\delta}(1/\mu(x) \otimes_{q,\delta} 1/\nu(y))$. -/
theorem qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_mem_range [Fintype X] [Fintype Y]
    (k q : ℝ) {δ : ℝ} (hδ : 0 < δ) {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (hmem : ∀ x y, 0 < μ x → 0 < ν y →
      qdLog q δ (ENNReal.ofReal (μ x))⁻¹ + qdLog q δ (ENNReal.ofReal (ν y))⁻¹ ∈
        Set.range (qdLog q δ)) :
    qDeltaKEntropy k q δ μ + qDeltaKEntropy k q δ ν =
      k * ∑ x : X, ∑ y : Y, (μ x * ν y) *
        (qdLog q δ (qdProd q δ (ENNReal.ofReal (μ x))⁻¹
          (ENNReal.ofReal (ν y))⁻¹)).toReal := by
  rw [qDeltaKEntropy_add_eq_sum_qdLog_add k q hδ hμ hν]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rcases eq_or_lt_of_le (hμ.nonneg x) with hx0 | hxpos
  · simp [← hx0]
  rcases eq_or_lt_of_le (hν.nonneg y) with hy0 | hypos
  · simp [← hy0]
  rw [qdLog_qdProd hδ (hmem x y hxpos hypos)]

/-- Domain-guarded $(q, \delta)$-product sum identity (`main.tex:429` repaired) for all
$q \le 1$ and $\delta > 0$. -/
theorem qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_le_one [Fintype X] [Fintype Y]
    (k : ℝ) {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    qDeltaKEntropy k q δ μ + qDeltaKEntropy k q δ ν =
      k * ∑ x : X, ∑ y : Y, (μ x * ν y) *
        (qdLog q δ (qdProd q δ (ENNReal.ofReal (μ x))⁻¹
          (ENNReal.ofReal (ν y))⁻¹)).toReal :=
  qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_mem_range k q hδ hμ hν fun x y _ _ ↦
    mem_range_add_qdLog_of_le_one_aux hq hδ
      (ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr (hμ.le_one x)))
      (ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr (hν.le_one y)))

/-- Counterexample to the unguarded $(q, \delta)$-product entropy sum (`main.tex:429`):
for $(q, \delta) = (2, 1)$ and $k \ne 0$, on the strictly positive uniform distribution $u_3$ on
$\mathrm{Fin}\,3$, $S_{2,1}(u_3) + S_{2,1}(u_3) = 4k/3 \ne 0 =
k \sum_{i,j} u_3(i) u_3(j) \ln_{2,1}(1/u_3(i) \otimes_{2,1} 1/u_3(j))$ in `ℝ`, and directly in
`EReal` the right-hand side evaluates to $k \cdot \bot \in \{\bot, \top\}$. -/
theorem erratum_qDeltaKEntropy_add_ne_sum_qdLog_qdProd_two_one {k : ℝ} (hk : k ≠ 0) :
    let u : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    IsProbDist u ∧ (∀ i : Fin 3, 0 < u i) ∧
      qDeltaKEntropy k 2 1 u + qDeltaKEntropy k 2 1 u ≠
        k * ∑ x : Fin 3, ∑ y : Fin 3, (u x * u y) *
          (qdLog 2 1 (qdProd 2 1 (ENNReal.ofReal (u x))⁻¹
            (ENNReal.ofReal (u y))⁻¹)).toReal ∧
      ((qDeltaKEntropy k 2 1 u + qDeltaKEntropy k 2 1 u : ℝ) : EReal) ≠
        (k : EReal) * ∑ x : Fin 3, ∑ y : Fin 3, ((u x * u y : ℝ) : EReal) *
          qdLog 2 1 (qdProd 2 1 (ENNReal.ofReal (u x))⁻¹ (ENNReal.ofReal (u y))⁻¹) := by
  intro u
  have hu : IsProbDist u :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [u]⟩
  have hupos : ∀ i : Fin 3, 0 < u i := fun _ ↦ by norm_num
  have hprod33 : qdProd 2 1 3 3 = 0 := erratum_qdProd_bracket_of_one_lt_witness.2.1
  have hzero : qdLog 2 1 0 = ⊥ := qdLog_zero_of_one_lt (by norm_num) one_pos
  have hrhs : k * ∑ x : Fin 3, ∑ y : Fin 3, (u x * u y) *
      (qdLog 2 1 (qdProd 2 1 (ENNReal.ofReal (u x))⁻¹
        (ENNReal.ofReal (u y))⁻¹)).toReal = 0 := by
    simp [u, hprod33, hzero]
  have hlhs : qDeltaKEntropy k 2 1 u + qDeltaKEntropy k 2 1 u = k * (4 / 3) := by
    have hunif : u = fun _ : Fin 3 ↦ (Fintype.card (Fin 3) : ℝ)⁻¹ := by
      ext _; norm_num [u]
    rw [hunif, qDeltaKEntropy_uniform, Fintype.card_fin, Nat.cast_three,
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      qLog_ofReal_of_pos (by norm_num) (by norm_num)]
    norm_num; ring
  have hinv3 : (ENNReal.ofReal (1 / 3 : ℝ))⁻¹ = (3 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]
    norm_num
  have hterm : ∀ x y : Fin 3, ((u x * u y : ℝ) : EReal) *
      qdLog 2 1 (qdProd 2 1 (ENNReal.ofReal (u x))⁻¹ (ENNReal.ofReal (u y))⁻¹) = ⊥ := by
    intro x y
    simp only [u, hinv3, hprod33, hzero]
    exact EReal.coe_mul_bot_of_pos (by norm_num)
  have hsum_bot : ∑ x : Fin 3, ∑ y : Fin 3, ((u x * u y : ℝ) : EReal) *
      qdLog 2 1 (qdProd 2 1 (ENNReal.ofReal (u x))⁻¹ (ENNReal.ofReal (u y))⁻¹) = ⊥ := by
    simp only [hterm, Fin.sum_univ_three, EReal.bot_add]
  refine ⟨hu, hupos, ?_, ?_⟩
  · rw [hlhs, hrhs]
    exact mul_ne_zero hk (by norm_num)
  · rw [hsum_bot]
    rcases lt_or_gt_of_ne hk with hkneg | hkpos
    · rw [EReal.coe_mul_bot_of_neg hkneg]
      exact EReal.coe_ne_top _
    · rw [EReal.coe_mul_bot_of_pos hkpos]
      exact EReal.coe_ne_bot _

/-- Product-system logarithmic expression (`main.tex:430–431`): for $k, q \in \mathbb{R}$,
$\delta > 0$, and probability distributions $\mu, \nu$,
$S_{q,\delta}(\mu \otimes \nu) =
k \sum_{x, y} \mu(x) \nu(y) \ln_{q,\delta}(1/(\mu(x)\nu(y)))$. -/
theorem qDeltaKEntropy_prod_eq_sum_qdLog_mul [Fintype X] [Fintype Y] (k q : ℝ) {δ : ℝ}
    (hδ : 0 < δ) {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    qDeltaKEntropy k q δ (fun p : X × Y ↦ μ p.1 * ν p.2) =
      k * ∑ x : X, ∑ y : Y, (μ x * ν y) *
        (qdLog q δ (ENNReal.ofReal (μ x * ν y))⁻¹).toReal := by
  have hprod : IsProbDist (fun p : X × Y ↦ μ p.1 * ν p.2) := by
    refine isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg (hμ.nonneg p.1) (hν.nonneg p.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hν.sum_eq_one, mul_one, hμ.sum_eq_one]
  rw [qDeltaKEntropy_eq_sum_qdLog k q hδ hprod, Fintype.sum_prod_type]

/-- Counterexample to pointwise and per-pair nonadditivity (`main.tex:427–432`): for
$(q, \delta) = (0, 1/2)$, on the strictly positive uniform distribution $u_3$ on $\mathrm{Fin}\,3$,
the $(0, 1/2)$-entropy is additive on $u_3 \otimes u_3$
($S_{0,1/2}(u_3 \otimes u_3) = S_{0,1/2}(u_3) + S_{0,1/2}(u_3)$) and the pointwise
$(q, \delta)$-logarithms at $1/u_3(x) = 3$ agree:
$\ln_{0,1/2}(3 \otimes_{0,1/2} 3) = \ln_{0,1/2}(3 \cdot 3)$. -/
theorem erratum_qDeltaKEntropy_add_eq_prod_zero_half (k : ℝ) :
    let u : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    IsProbDist u ∧ (∀ i : Fin 3, 0 < u i) ∧
      qDeltaKEntropy k 0 (1 / 2) (fun p : Fin 3 × Fin 3 ↦ u p.1 * u p.2) =
        qDeltaKEntropy k 0 (1 / 2) u + qDeltaKEntropy k 0 (1 / 2) u ∧
      qdLog 0 (1 / 2) (qdProd 0 (1 / 2) 3 3) = qdLog 0 (1 / 2) (3 * 3) := by
  intro u
  have hu : IsProbDist u :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [u]⟩
  have hupos : ∀ i : Fin 3, 0 < u i := fun _ ↦ by norm_num
  have hu_unif : u = fun _ : Fin 3 ↦ (Fintype.card (Fin 3) : ℝ)⁻¹ := by
    ext _; norm_num [u]
  have hu2_unif : (fun p : Fin 3 × Fin 3 ↦ u p.1 * u p.2) =
      fun _ : Fin 3 × Fin 3 ↦ (Fintype.card (Fin 3 × Fin 3) : ℝ)⁻¹ := by
    ext _; norm_num [u]
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hent : qDeltaKEntropy k 0 (1 / 2) (fun p : Fin 3 × Fin 3 ↦ u p.1 * u p.2) =
      qDeltaKEntropy k 0 (1 / 2) u + qDeltaKEntropy k 0 (1 / 2) u := by
    rw [hu2_unif, hu_unif, qDeltaKEntropy_uniform, qDeltaKEntropy_uniform, Fintype.card_prod,
      Fintype.card_fin, show (3 * 3 : ℕ) = 9 by norm_num,
      show ((9 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num,
      show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      qLog_ofReal_of_pos zero_ne_one (by norm_num),
      qLog_ofReal_of_pos zero_ne_one (by norm_num)]
    norm_num [← Real.sqrt_eq_rpow, hsqrt8]
    ring
  have hlog : qdLog 0 (1 / 2) (qdProd 0 (1 / 2) 3 3) = qdLog 0 (1 / 2) (3 * 3) := by
    rw [qdLog_qdProd (by norm_num) (mem_range_add_qdLog_of_le_one_aux zero_le_one (by norm_num)
        (by norm_num) (by norm_num)),
      ← erratum_qdLog_mul_eq_add_zero_half]
  exact ⟨hu, hupos, hent, hlog⟩

/-! ### 3. $N$-system extensivity and universal nonadditivity -/

/-- Product probability distribution on a finite product `(i : Fin N) → X i`. -/
theorem isProbDist_pi {N : ℕ} {X : Fin N → Type*} [∀ i, Fintype (X i)]
    {μ : ∀ i : Fin N, X i → ℝ} (hμ : ∀ i, IsProbDist (μ i)) :
    IsProbDist (fun x : (i : Fin N) → X i ↦ ∏ i : Fin N, μ i (x i)) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ (hμ i).nonneg (x i), ?_⟩
  rw [← Fintype.prod_sum fun i y ↦ μ i y]
  exact Finset.prod_eq_one fun i _ ↦ (hμ i).sum_eq_one

/-- $N$-system extensivity of Boltzmann–Gibbs entropy `bgEntropy` for independent finite
distributions (`main.tex:444–456`). -/
theorem bgEntropy_pi : ∀ {N : ℕ} {X : Fin N → Type*} [∀ i, Fintype (X i)] (k : ℝ)
    {μ : ∀ i : Fin N, X i → ℝ}, (∀ i, IsProbDist (μ i)) →
    bgEntropy k (fun x : (i : Fin N) → X i ↦ ∏ i : Fin N, μ i (x i)) =
      ∑ i : Fin N, bgEntropy k (μ i)
  | 0, X, _, k, μ, _ => by
    simp [bgEntropy_def, finiteShannonEntropy_def]
  | N + 1, X, _, k, μ, hμ => by
    let e : ((i : Fin (N + 1)) → X i) ≃ X 0 × ((i : Fin N) → X i.succ) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ Fin.cons_self_tail x
        right_inv := fun p ↦ by
          ext i
          · simp
          · simp }
    have hcomp : (fun x : (i : Fin (N + 1)) → X i ↦ ∏ i : Fin (N + 1), μ i (x i)) =
        (fun p : X 0 × ((i : Fin N) → X i.succ) ↦
          μ 0 p.1 * ∏ i : Fin N, μ i.succ (p.2 i)) ∘ e := by
      ext x
      rw [Function.comp_apply, Fin.prod_univ_succ]
      rfl
    have htail : IsProbDist (fun y : (i : Fin N) → X i.succ ↦ ∏ i : Fin N, μ i.succ (y i)) :=
      isProbDist_pi (fun i ↦ hμ i.succ)
    rw [hcomp, bgEntropy_def, finiteShannonEntropy_comp_equiv, ← bgEntropy_def,
      bgEntropy_prod k (hμ 0) htail, bgEntropy_pi k (fun i ↦ hμ i.succ), Fin.sum_univ_succ]

/-- $N$-equal-system extensivity of `bgEntropy` (`main.tex:456`):
$S_{\mathrm{BG}}(\nu^{\otimes N}) = N S_{\mathrm{BG}}(\nu)$. -/
theorem bgEntropy_pi_const [Fintype Y] (N : ℕ) (k : ℝ) {ν : Y → ℝ} (hν : IsProbDist ν) :
    bgEntropy k (fun x : Fin N → Y ↦ ∏ i : Fin N, ν (x i)) = (N : ℝ) * bgEntropy k ν := by
  rw [bgEntropy_pi k (μ := fun _ : Fin N ↦ ν) (fun _ ↦ hν), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

private lemma sum_geom_lt_sum_geom_sq {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    ∑ j ∈ Finset.range N, t ^ j ≠ ∑ j ∈ Finset.range N, (t ^ 2) ^ j := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ne_of_gt (Finset.sum_lt_sum ?_ ?_)
    · intro j _
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · rw [← pow_mul]
        exact pow_le_pow_of_le_one ht.le hlt.le (by omega)
    · refine ⟨1, Finset.mem_range.mpr hN, ?_⟩
      simpa [pow_two] using mul_lt_of_lt_one_right ht hlt
  · refine ne_of_lt (Finset.sum_lt_sum ?_ ?_)
    · intro j _
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · rw [← pow_mul]
        exact pow_le_pow_right₀ hgt.le (by omega)
    · refine ⟨1, Finset.mem_range.mpr hN, ?_⟩
      simpa [pow_two] using lt_mul_of_one_lt_right ht hgt

private lemma qDeltaKEntropy_uniform_pi_fin_eq {N m : ℕ} (k q δ : ℝ) :
    qDeltaKEntropy k q δ (fun _ : Fin N → Fin m ↦ ∏ _ : Fin N, ((m : ℝ)⁻¹ : ℝ)) =
      qDeltaKEntropy k q δ (fun _ : Fin N → Fin m ↦ (Fintype.card (Fin N → Fin m) : ℝ)⁻¹) := by
  congr 1
  ext _
  simp [Finset.prod_const]

/-- Repaired universal non-extensivity for $N \ge 2$ equal systems (`main.tex:448–451`):
for all $N \ge 2$, $k \ne 0$, $\delta > 0$, and $(q, \delta) \ne (1, 1)$, there exists a finite
probability distribution $\nu$ with strictly positive weights such that
$S_{q,\delta}(\nu^{\otimes N}) \ne N S_{q,\delta}(\nu)$. -/
theorem not_qDeltaKEntropy_pi_const_eq_mul_of_ne_one_one {N : ℕ} (hN : 2 ≤ N) {k q δ : ℝ}
    (hk : k ≠ 0) (hδ : 0 < δ) (hqδ : (q, δ) ≠ (1, 1)) :
    ∃ (Y : Type) (_ : Fintype Y) (ν : Y → ℝ),
      IsProbDist ν ∧ (∀ y, 0 < ν y) ∧
        qDeltaKEntropy k q δ (fun x : Fin N → Y ↦ ∏ i : Fin N, ν (x i)) ≠
          (N : ℝ) * qDeltaKEntropy k q δ ν := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN
  let u2 : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hu2 : IsProbDist u2 :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [u2]⟩
  by_cases hq1 : q = 1
  · subst hq1
    have hδ1 : δ ≠ 1 := fun h ↦ hqδ (Prod.ext rfl h)
    refine ⟨Fin 2, inferInstance, u2, hu2, fun _ ↦ by norm_num, ?_⟩
    intro heq
    have hu2' : u2 = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by ext _; norm_num [u2]
    have hpow : u2 = fun _ : Fin 2 ↦ (2 : ℝ)⁻¹ := by ext _; norm_num [u2]
    have hpow_eq : (fun x : Fin N → Fin 2 ↦ ∏ i : Fin N, u2 (x i)) =
        fun _ : Fin N → Fin 2 ↦ (Fintype.card (Fin N → Fin 2) : ℝ)⁻¹ := by
      rw [hpow]
      ext _
      simp [Finset.prod_const]
    rw [hpow_eq, hu2', qDeltaKEntropy_uniform, qDeltaKEntropy_uniform, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, qLog_one, qLog_one, Nat.cast_pow, Nat.cast_two,
      show ((2 : ℝ≥0∞) ^ N) = ENNReal.ofReal ((2 : ℝ) ^ N) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ENNReal.log_ofReal_of_pos (pow_pos (by norm_num) N),
      ENNReal.log_ofReal_of_pos (by norm_num), EReal.toReal_coe, EReal.toReal_coe,
      Real.log_pow, Real.mul_rpow (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num))] at heq
    have hlog2 : 0 < (Real.log 2) ^ δ := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) δ
    have hrpow : (N : ℝ) ^ δ = (N : ℝ) := by
      rw [mul_left_comm (N : ℝ) k] at heq
      have h1 := mul_left_cancel₀ hk heq
      exact mul_right_cancel₀ hlog2.ne' h1
    have hpow1 : (N : ℝ) ^ δ = (N : ℝ) ^ (1 : ℝ) := by simpa using hrpow
    exact hδ1 ((Real.rpow_right_inj hNpos hN1.ne').mp hpow1)
  · by_cases h2 :
        qDeltaKEntropy k q δ (fun x : Fin N → Fin 2 ↦ ∏ i : Fin N, u2 (x i)) =
          (N : ℝ) * qDeltaKEntropy k q δ u2
    · let u4 : Fin 4 → ℝ := fun _ ↦ (1 / 4 : ℝ)
      have hu4 : IsProbDist u4 :=
        isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [u4]⟩
      refine ⟨Fin 4, inferInstance, u4, hu4, fun _ ↦ by norm_num, ?_⟩
      intro h4
      have hratio : ∀ (m : ℕ), 2 ≤ m →
          qDeltaKEntropy k q δ (fun x : Fin N → Fin m ↦ ∏ _ : Fin N, ((m : ℝ)⁻¹ : ℝ)) =
            (N : ℝ) * qDeltaKEntropy k q δ (fun _ : Fin m ↦ (m : ℝ)⁻¹) →
          (∑ j ∈ Finset.range N, ((m : ℝ) ^ (1 - q)) ^ j) ^ δ = (N : ℝ) := by
        intro m hm heq
        have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
        have hmpos : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by norm_num) hm
        have hm1 : (1 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by norm_num) hm
        rw [qDeltaKEntropy_uniform_pi_fin_eq k q δ, qDeltaKEntropy_uniform,
          show (fun _ : Fin m ↦ (m : ℝ)⁻¹) = fun _ : Fin m ↦ (Fintype.card (Fin m) : ℝ)⁻¹ by
            simp,
          qDeltaKEntropy_uniform, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hmpos.le,
          qLog_ofReal_of_pos hq1 (pow_pos hmpos N), qLog_ofReal_of_pos hq1 hmpos,
          EReal.toReal_coe, EReal.toReal_coe, mul_left_comm (N : ℝ) k] at heq
        have hcancel := mul_left_cancel₀ hk heq
        let t : ℝ := (m : ℝ) ^ (1 - q)
        let P : ℝ := ∑ j ∈ Finset.range N, t ^ j
        have htpos : 0 < t := Real.rpow_pos_of_pos hmpos _
        have hPpos : 0 < P := Finset.sum_pos (fun _ _ ↦ pow_pos htpos _)
          ⟨0, Finset.mem_range.mpr (by omega)⟩
        have hgeom : (t ^ N - 1) / (1 - q) = P * ((t - 1) / (1 - q)) := by
          have hs : P * (t - 1) = t ^ N - 1 := by
            simpa [P, mul_comm] using mul_geom_sum t N
          rw [← hs]
          ring
        have hqlog_pos : 0 < (t - 1) / (1 - q) := by
          rcases lt_or_gt_of_ne hq1 with hlt | hgt
          · exact div_pos (sub_pos.mpr (Real.one_lt_rpow hm1 (sub_pos.mpr hlt))) (sub_pos.mpr hlt)
          · exact div_pos_of_neg_of_neg
              (sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hm1 (sub_neg.mpr hgt)))
              (sub_neg.mpr hgt)
        have hpow_m : ((m : ℝ) ^ N) ^ (1 - q) = t ^ N := by
          rw [← Real.rpow_natCast (m : ℝ) N, ← Real.rpow_mul hmpos.le, mul_comm,
            Real.rpow_mul hmpos.le, Real.rpow_natCast]
        rw [hpow_m, hgeom, Real.mul_rpow hPpos.le hqlog_pos.le] at hcancel
        exact mul_right_cancel₀ (Real.rpow_pos_of_pos hqlog_pos δ).ne' hcancel
      have h2' : (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (1 - q)) ^ j) ^ δ = (N : ℝ) := by
        simpa [u2] using hratio 2 le_rfl (by simpa [u2] using h2)
      have h4' : (∑ j ∈ Finset.range N, ((4 : ℝ) ^ (1 - q)) ^ j) ^ δ = (N : ℝ) := by
        simpa [u4] using hratio 4 (by norm_num) (by simpa [u4] using h4)
      have h4_eq : ((4 : ℝ) ^ (1 - q)) = ((2 : ℝ) ^ (1 - q)) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [h4_eq] at h4'
      have htpos : 0 < (2 : ℝ) ^ (1 - q) := Real.rpow_pos_of_pos (by norm_num) _
      have htne : (2 : ℝ) ^ (1 - q) ≠ 1 := by
        intro h1
        have h1' : (2 : ℝ) ^ (1 - q) = (2 : ℝ) ^ (0 : ℝ) := by simpa using h1
        have hq0 : 1 - q = 0 := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp h1'
        exact hq1 (by linarith)
      have hP1 : 0 ≤ ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (1 - q)) ^ j :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg htpos.le _
      have hP2 : 0 ≤ ∑ j ∈ Finset.range N, (((2 : ℝ) ^ (1 - q)) ^ 2) ^ j :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg htpos.le 2) _
      have heq_sum := (Real.rpow_left_inj hP1 hP2 hδ.ne').mp (h2'.trans h4'.symm)
      exact sum_geom_lt_sum_geom_sq hN htpos htne heq_sum
    · exact ⟨Fin 2, inferInstance, u2, hu2, fun _ ↦ by norm_num, h2⟩

/-- Repaired universal $N$-system non-extensivity for $N \ge 2$ (`main.tex:444–447`):
for all $N \ge 2$, $k \ne 0$, $\delta > 0$, and $(q, \delta) \ne (1, 1)$, there exist finite
probability distributions $\mu_0, \dots, \mu_{N-1}$ with strictly positive weights such that
$S_{q,\delta}(\bigotimes_{i} \mu_i) \ne \sum_{i} S_{q,\delta}(\mu_i)$. -/
theorem not_qDeltaKEntropy_pi_eq_sum_of_ne_one_one {N : ℕ} (hN : 2 ≤ N) {k q δ : ℝ}
    (hk : k ≠ 0) (hδ : 0 < δ) (hqδ : (q, δ) ≠ (1, 1)) :
    ∃ (X : Fin N → Type) (_ : ∀ i, Fintype (X i)) (μ : ∀ i : Fin N, X i → ℝ),
      (∀ i, IsProbDist (μ i)) ∧ (∀ i x, 0 < μ i x) ∧
        qDeltaKEntropy k q δ (fun x : (i : Fin N) → X i ↦ ∏ i : Fin N, μ i (x i)) ≠
          ∑ i : Fin N, qDeltaKEntropy k q δ (μ i) := by
  obtain ⟨Y, _, ν, hν, hνpos, hne⟩ :=
    not_qDeltaKEntropy_pi_const_eq_mul_of_ne_one_one hN hk hδ hqδ
  refine ⟨fun _ ↦ Y, fun _ ↦ inferInstance, fun _ ↦ ν, fun _ ↦ hν, fun _ ↦ hνpos, ?_⟩
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hne

/-- Repaired universal functional nonadditivity of $S_{q,\delta}$ (`main.tex:421–422, 427–432`):
for all $k \ne 0$, $\delta > 0$, and $(q, \delta) \ne (1, 1)$, there exist finite probability
distributions $\mu, \nu$ (with strictly positive weights) such that
$S_{q,\delta}(\mu \otimes \nu) \ne S_{q,\delta}(\mu) + S_{q,\delta}(\nu)$. -/
theorem not_qDeltaKEntropy_additive_of_ne_one_one {k q δ : ℝ} (hk : k ≠ 0) (hδ : 0 < δ)
    (hqδ : (q, δ) ≠ (1, 1)) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (μ : X → ℝ) (ν : Y → ℝ),
      IsProbDist μ ∧ IsProbDist ν ∧ (∀ x, 0 < μ x) ∧ (∀ y, 0 < ν y) ∧
        qDeltaKEntropy k q δ (fun p : X × Y ↦ μ p.1 * ν p.2) ≠
          qDeltaKEntropy k q δ μ + qDeltaKEntropy k q δ ν := by
  obtain ⟨Y, _, ν, hν, hνpos, hne⟩ :=
    not_qDeltaKEntropy_pi_const_eq_mul_of_ne_one_one (N := 2) le_rfl hk hδ hqδ
  let e : (Fin 2 → Y) ≃ Y × Y :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by simp }
  have hcomp : (fun x : Fin 2 → Y ↦ ∏ i : Fin 2, ν (x i)) =
      (fun p : Y × Y ↦ ν p.1 * ν p.2) ∘ e := by
    ext f
    simp [e, Fin.prod_univ_two]
  rw [hcomp, qDeltaKEntropy_def, tsallisQDeltaEntropy_comp_equiv, ← qDeltaKEntropy_def,
    Nat.cast_ofNat, two_mul] at hne
  exact ⟨Y, Y, inferInstance, inferInstance, ν, ν, hν, hν, hνpos, hνpos, hne⟩

/-! ### 4. Equiprobable phase-space equivalence and Pythagorean witness -/

/-- Real-weight equiprobable additivity equivalence (`main.tex:434–438`):
for $k \ne 0$, $q \le 1$, $\delta > 0$, and $W_A, W_B, W_C \ge 1$,
$S_{q,\delta}(\{1/W_C\}) = S_{q,\delta}(\{1/W_A\}) + S_{q,\delta}(\{1/W_B\}) \iff
W_C = W_A \otimes_{q,\delta} W_B$. -/
theorem qDeltaKEntropy_uniform_real_add_eq_iff_eq_qdProd {k q δ W_A W_B W_C : ℝ}
    (hk : k ≠ 0) (hq : q ≤ 1) (hδ : 0 < δ) (hA : 1 ≤ W_A) (hB : 1 ≤ W_B) (hC : 1 ≤ W_C) :
    k * ((qLog q (ENNReal.ofReal W_C)).toReal) ^ δ =
      k * ((qLog q (ENNReal.ofReal W_A)).toReal) ^ δ +
        k * ((qLog q (ENNReal.ofReal W_B)).toReal) ^ δ ↔
      ENNReal.ofReal W_C = qdProd q δ (ENNReal.ofReal W_A) (ENNReal.ofReal W_B) := by
  have hA_fin := qdLog_ennreal_of_one_le_finite q hδ (ENNReal.one_le_ofReal.mpr hA)
    ENNReal.ofReal_ne_top
  have hB_fin := qdLog_ennreal_of_one_le_finite q hδ (ENNReal.one_le_ofReal.mpr hB)
    ENNReal.ofReal_ne_top
  have hC_fin := qdLog_ennreal_of_one_le_finite q hδ (ENNReal.one_le_ofReal.mpr hC)
    ENNReal.ofReal_ne_top
  rw [← hC_fin.2.2, ← hA_fin.2.2, ← hB_fin.2.2, ← mul_add, mul_right_inj' hk,
    ← EReal.toReal_add hA_fin.2.1 hA_fin.1 hB_fin.2.1 hB_fin.1]
  have hsum_nt : qdLog q δ (ENNReal.ofReal W_A) + qdLog q δ (ENNReal.ofReal W_B) ≠ ⊤ :=
    EReal.add_ne_top hA_fin.2.1 hB_fin.2.1
  have hsum_nb : qdLog q δ (ENNReal.ofReal W_A) + qdLog q δ (ENNReal.ofReal W_B) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hA_fin.1, hB_fin.1⟩
  have hmem := mem_range_add_qdLog_of_le_one_aux hq hδ (ENNReal.one_le_ofReal.mpr hA)
    (ENNReal.one_le_ofReal.mpr hB)
  rw [EReal.toReal_eq_toReal hC_fin.2.1 hC_fin.1 hsum_nt hsum_nb, ← qdLog_qdProd hδ hmem,
    qdLog_eq_qdLog_iff hδ]

/-- Finite-type equiprobable additivity equivalence (`main.tex:434–438`):
for $k \ne 0$, $q \le 1$, $\delta > 0$, and nonempty finite types $A, B, C$,
$S_{q,\delta}(u_C) = S_{q,\delta}(u_A) + S_{q,\delta}(u_B) \iff
|C| = |A| \otimes_{q,\delta} |B|$. -/
theorem qDeltaKEntropy_uniform_add_eq_iff_card_eq_qdProd (A B C : Type*)
    [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    {k q δ : ℝ} (hk : k ≠ 0) (hq : q ≤ 1) (hδ : 0 < δ) :
    qDeltaKEntropy k q δ (fun _ : C ↦ (Fintype.card C : ℝ)⁻¹) =
      qDeltaKEntropy k q δ (fun _ : A ↦ (Fintype.card A : ℝ)⁻¹) +
        qDeltaKEntropy k q δ (fun _ : B ↦ (Fintype.card B : ℝ)⁻¹) ↔
      (Fintype.card C : ℝ≥0∞) =
        qdProd q δ (Fintype.card A : ℝ≥0∞) (Fintype.card B : ℝ≥0∞) := by
  have hA : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hB : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have hC : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  rw [qDeltaKEntropy_uniform, qDeltaKEntropy_uniform, qDeltaKEntropy_uniform,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast]
  exact qDeltaKEntropy_uniform_real_add_eq_iff_eq_qdProd hk hq hδ hA hB hC

/-- $N$-fold $(q, \delta)$-product $\bigotimes_{q,\delta}^{i} w_i$ on finite families
$w : \mathrm{Fin}\,N \to [0, \infty]$ (`main.tex:442`). -/
@[nolint defsWithUnderscore]
def qdProdFin (q δ : ℝ) : ∀ {N : ℕ}, (Fin N → ℝ≥0∞) → ℝ≥0∞
  | 0, _ => 1
  | _ + 1, w => qdProd q δ (w 0) (qdProdFin q δ fun i ↦ w i.succ)

/-- Empty-product value of `qdProdFin`. -/
@[simp, grind =] theorem qdProdFin_zero (q δ : ℝ) (w : Fin 0 → ℝ≥0∞) :
    qdProdFin q δ w = 1 := by
  simp [qdProdFin]

/-- Step recurrence for `qdProdFin`. -/
@[simp, grind =] theorem qdProdFin_succ (q δ : ℝ) {N : ℕ} (w : Fin (N + 1) → ℝ≥0∞) :
    qdProdFin q δ w = qdProd q δ (w 0) (qdProdFin q δ fun i ↦ w i.succ) := by
  simp [qdProdFin]

/-- Two-factor reduction of `qdProdFin` for $\delta > 0$. -/
theorem qdProdFin_two {q δ : ℝ} (hδ : 0 < δ) (w : Fin 2 → ℝ≥0∞) :
    qdProdFin q δ w = qdProd q δ (w 0) (w 1) := by
  simp [qdProd_one_right hδ]

/-- Closure of $[1, \infty]$ under `qdProdFin` for $q \le 1$ and $\delta > 0$. -/
theorem one_le_qdProdFin_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) :
    ∀ {N : ℕ} (w : Fin N → ℝ≥0∞), (∀ i, 1 ≤ w i) → 1 ≤ qdProdFin q δ w
  | 0, _, _ => le_rfl
  | _ + 1, w, hw => by
    have htail : 1 ≤ qdProdFin q δ (fun i ↦ w i.succ) :=
      one_le_qdProdFin_of_le_one hq hδ (fun i ↦ w i.succ) (fun i ↦ hw i.succ)
    have hmem := mem_range_add_qdLog_of_le_one_aux hq hδ (hw 0) htail
    rw [qdProdFin_succ, ← zero_le_qdLog_iff hδ, qdLog_qdProd hδ hmem]
    exact add_nonneg ((zero_le_qdLog_iff hδ).mpr (hw 0)) ((zero_le_qdLog_iff hδ).mpr htail)

/-- Logarithmic additivity of `qdProdFin` on $[1, \infty]$ for $q \le 1$ and $\delta > 0$:
$\ln_{q,\delta}(\bigotimes_{q,\delta}^{i} w_i) = \sum_{i} \ln_{q,\delta}(w_i)$. -/
theorem qdLog_qdProdFin_of_le_one {q δ : ℝ} (hq : q ≤ 1) (hδ : 0 < δ) :
    ∀ {N : ℕ} (w : Fin N → ℝ≥0∞), (∀ i, 1 ≤ w i) →
      qdLog q δ (qdProdFin q δ w) = ∑ i : Fin N, qdLog q δ (w i)
  | 0, w, _ => by simp
  | _ + 1, w, hw => by
    have htail : 1 ≤ qdProdFin q δ (fun i ↦ w i.succ) :=
      one_le_qdProdFin_of_le_one hq hδ (fun i ↦ w i.succ) (fun i ↦ hw i.succ)
    have hmem := mem_range_add_qdLog_of_le_one_aux hq hδ (hw 0) htail
    rw [qdProdFin_succ, qdLog_qdProd hδ hmem,
      qdLog_qdProdFin_of_le_one hq hδ (fun i ↦ w i.succ) (fun i ↦ hw i.succ), Fin.sum_univ_succ]

private lemma finset_sum_toReal_eq_toReal_sum {ι : Type*} (s : Finset ι)
    (f : ι → EReal) (hf : ∀ i ∈ s, f i ≠ ⊤ ∧ f i ≠ ⊥) :
    (∑ i ∈ s, (f i).toReal) = (∑ i ∈ s, f i).toReal ∧
      (∑ i ∈ s, f i) ≠ ⊤ ∧ (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_insert has, Finset.sum_insert has, ih'.1,
        ← EReal.toReal_add ha.1 ha.2 ih'.2.1 ih'.2.2]
    · rw [Finset.sum_insert has]
      exact EReal.add_ne_top ha.1 ih'.2.1
    · rw [Finset.sum_insert has]
      exact EReal.add_ne_bot_iff.mpr ⟨ha.2, ih'.2.2⟩

/-- Real-weight $N$-system equiprobable additivity equivalence (`main.tex:442`):
for $k \ne 0$, $q \le 1$, $\delta > 0$, $w : \mathrm{Fin}\,N \to \mathbb{R}$ with $w_i \ge 1$,
and $W_C \ge 1$,
$\sum_{i} S_{q,\delta}(\{1/w_i\}) = S_{q,\delta}(\{1/W_C\}) \iff
W_C = \bigotimes_{q,\delta}^{i} w_i$. -/
theorem qDeltaKEntropy_uniform_real_pi_add_eq_iff_eq_qdProdFin {N : ℕ} {k q δ : ℝ}
    {w : Fin N → ℝ} {W_C : ℝ} (hk : k ≠ 0) (hq : q ≤ 1) (hδ : 0 < δ)
    (hw : ∀ i, 1 ≤ w i) (hC : 1 ≤ W_C) :
    k * ((qLog q (ENNReal.ofReal W_C)).toReal) ^ δ =
      ∑ i : Fin N, k * ((qLog q (ENNReal.ofReal (w i))).toReal) ^ δ ↔
      ENNReal.ofReal W_C = qdProdFin q δ (fun i ↦ ENNReal.ofReal (w i)) := by
  have hC_fin := qdLog_ennreal_of_one_le_finite q hδ (ENNReal.one_le_ofReal.mpr hC)
    ENNReal.ofReal_ne_top
  have hw_fin : ∀ i : Fin N,
      qdLog q δ (ENNReal.ofReal (w i)) ≠ ⊥ ∧ qdLog q δ (ENNReal.ofReal (w i)) ≠ ⊤ ∧
        (qdLog q δ (ENNReal.ofReal (w i))).toReal =
          ((qLog q (ENNReal.ofReal (w i))).toReal) ^ δ :=
    fun i ↦ qdLog_ennreal_of_one_le_finite q hδ (ENNReal.one_le_ofReal.mpr (hw i))
      ENNReal.ofReal_ne_top
  have hw_toReal : ∀ i : Fin N,
      ((qLog q (ENNReal.ofReal (w i))).toReal) ^ δ =
        (qdLog q δ (ENNReal.ofReal (w i))).toReal :=
    fun i ↦ (hw_fin i).2.2.symm
  rw [← Finset.mul_sum]
  simp_rw [hw_toReal]
  rw [← hC_fin.2.2, mul_right_inj' hk]
  have hsum := finset_sum_toReal_eq_toReal_sum (Finset.univ : Finset (Fin N))
    (fun i ↦ qdLog q δ (ENNReal.ofReal (w i)))
    (fun i _ ↦ ⟨(hw_fin i).2.1, (hw_fin i).1⟩)
  rw [hsum.1, EReal.toReal_eq_toReal hC_fin.2.1 hC_fin.1 hsum.2.1 hsum.2.2,
    ← qdLog_qdProdFin_of_le_one hq hδ (fun i ↦ ENNReal.ofReal (w i))
      (fun i ↦ ENNReal.one_le_ofReal.mpr (hw i)),
    qdLog_eq_qdLog_iff hδ]

/-- Finite-type $N$-system equiprobable additivity equivalence (`main.tex:442`):
for $k \ne 0$, $q \le 1$, $\delta > 0$, and nonempty finite types $A_0, \dots, A_{N-1}, C$,
$S_{q,\delta}(u_C) = \sum_{i} S_{q,\delta}(u_{A_i}) \iff
|C| = \bigotimes_{q,\delta}^{i} |A_i|$. -/
theorem qDeltaKEntropy_uniform_pi_add_eq_iff_card_eq_qdProdFin {N : ℕ}
    (A : Fin N → Type*) (C : Type*) [∀ i, Fintype (A i)] [Fintype C]
    [∀ i, Nonempty (A i)] [Nonempty C]
    {k q δ : ℝ} (hk : k ≠ 0) (hq : q ≤ 1) (hδ : 0 < δ) :
    qDeltaKEntropy k q δ (fun _ : C ↦ (Fintype.card C : ℝ)⁻¹) =
      ∑ i : Fin N, qDeltaKEntropy k q δ (fun _ : A i ↦ (Fintype.card (A i) : ℝ)⁻¹) ↔
      (Fintype.card C : ℝ≥0∞) =
        qdProdFin q δ (fun i ↦ (Fintype.card (A i) : ℝ≥0∞)) := by
  have hA : ∀ i, (1 : ℝ) ≤ Fintype.card (A i) := fun i ↦ by
    exact_mod_cast Fintype.card_pos (α := A i)
  have hC : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  simp_rw [qDeltaKEntropy_uniform, ← ENNReal.ofReal_natCast]
  exact qDeltaKEntropy_uniform_real_pi_add_eq_iff_eq_qdProdFin hk hq hδ hA hC

/-- Concrete Pythagorean phase-space witness (`3^2 + 4^2 = 5^2`):
at $(q, \delta) = (0, 2)$, $4 \otimes_{0,2} 5 = 6 \ne 4 \cdot 5$,
$S_{0,2}(u_6) = S_{0,2}(u_4) + S_{0,2}(u_5)$ while
$S_{0,2}(u_4 \otimes u_5) \ne S_{0,2}(u_4) + S_{0,2}(u_5)$ for $k \ne 0$, and dually at
$(q, \delta) = (2, 2)$, $(1/4) \otimes_{2,2} (1/5) = 1/6$. -/
theorem pythagorean_phase_space_witness :
    qdProd 0 2 4 5 = 6 ∧ (6 : ℝ≥0∞) ≠ 4 * 5 ∧
      (∀ k : ℝ,
        qDeltaKEntropy k 0 2 (fun _ : Fin 6 ↦ (Fintype.card (Fin 6) : ℝ)⁻¹) =
          qDeltaKEntropy k 0 2 (fun _ : Fin 4 ↦ (Fintype.card (Fin 4) : ℝ)⁻¹) +
            qDeltaKEntropy k 0 2 (fun _ : Fin 5 ↦ (Fintype.card (Fin 5) : ℝ)⁻¹)) ∧
      (∀ {k : ℝ}, k ≠ 0 →
        qDeltaKEntropy k 0 2 (fun _ : Fin 4 × Fin 5 ↦ (1 / 4 : ℝ) * (1 / 5 : ℝ)) ≠
          qDeltaKEntropy k 0 2 (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) +
            qDeltaKEntropy k 0 2 (fun _ : Fin 5 ↦ (1 / 5 : ℝ))) ∧
      qdProd 2 2 (4 : ℝ≥0∞)⁻¹ (5 : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ := by
  have hprod02 : qdProd 0 2 4 5 = 6 := by
    have hmem := mem_range_add_qdLog_of_le_one_aux (q := 0) (δ := 2) zero_le_one (by norm_num)
      (x := 4) (y := 5) (by norm_num) (by norm_num)
    rw [← qdLog_eq_qdLog_iff (q := 0) (δ := 2) (by norm_num), qdLog_qdProd (by norm_num) hmem,
      qdLog_def, qdLog_def, qdLog_def, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
      show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
      qLog_ofReal_of_pos zero_ne_one (by norm_num), qLog_ofReal_of_pos zero_ne_one (by norm_num),
      qLog_ofReal_of_pos zero_ne_one (by norm_num),
      EReal.signedPow_coe_of_nonneg (by norm_num) (by norm_num),
      EReal.signedPow_coe_of_nonneg (by norm_num) (by norm_num),
      EReal.signedPow_coe_of_nonneg (by norm_num) (by norm_num), ← EReal.coe_add]
    norm_num
  have hprod22 : qdProd 2 2 (4 : ℝ≥0∞)⁻¹ (5 : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ := by
    have hmem := mem_range_add_qdLog_of_one_le_aux (q := 2) (δ := 2) (by norm_num) (by norm_num)
      (x := (4 : ℝ≥0∞)⁻¹) (y := (5 : ℝ≥0∞)⁻¹) (by norm_num) (by norm_num)
    have hinv_ofReal : ∀ n : ℝ, 0 < n → (ENNReal.ofReal n)⁻¹ = ENNReal.ofReal (1 / n) := by
      intro n hn
      rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one, one_div]
    rw [← qdLog_eq_qdLog_iff (q := 2) (δ := 2) (by norm_num), qdLog_qdProd (by norm_num) hmem,
      qdLog_def, qdLog_def, qdLog_def, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
      show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
      hinv_ofReal 4 (by norm_num), hinv_ofReal 5 (by norm_num), hinv_ofReal 6 (by norm_num),
      qLog_ofReal_of_pos (by norm_num) (by norm_num),
      qLog_ofReal_of_pos (by norm_num) (by norm_num),
      qLog_ofReal_of_pos (by norm_num) (by norm_num),
      EReal.signedPow_coe_of_nonpos (by norm_num) (by norm_num),
      EReal.signedPow_coe_of_nonpos (by norm_num) (by norm_num),
      EReal.signedPow_coe_of_nonpos (by norm_num) (by norm_num), ← EReal.coe_neg,
      ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]
    norm_num
  have hent_eq : ∀ k : ℝ,
      qDeltaKEntropy k 0 2 (fun _ : Fin 6 ↦ (Fintype.card (Fin 6) : ℝ)⁻¹) =
        qDeltaKEntropy k 0 2 (fun _ : Fin 4 ↦ (Fintype.card (Fin 4) : ℝ)⁻¹) +
          qDeltaKEntropy k 0 2 (fun _ : Fin 5 ↦ (Fintype.card (Fin 5) : ℝ)⁻¹) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [qDeltaKEntropy_def, tsallisQDeltaEntropy_def]
    · exact (qDeltaKEntropy_uniform_add_eq_iff_card_eq_qdProd (Fin 4) (Fin 5) (Fin 6)
        hk zero_le_one (by norm_num)).mpr (by simpa using hprod02.symm)
  have hent_ne : ∀ {k : ℝ}, k ≠ 0 →
      qDeltaKEntropy k 0 2 (fun p : Fin 4 × Fin 5 ↦ (1 / 4 : ℝ) * (1 / 5 : ℝ)) ≠
        qDeltaKEntropy k 0 2 (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) +
          qDeltaKEntropy k 0 2 (fun _ : Fin 5 ↦ (1 / 5 : ℝ)) := by
    intro k hk
    have hprod_unif : (fun _ : Fin 4 × Fin 5 ↦ (1 / 4 : ℝ) * (1 / 5 : ℝ)) =
        fun _ : Fin 4 × Fin 5 ↦ (Fintype.card (Fin 4 × Fin 5) : ℝ)⁻¹ := by
      ext _; norm_num
    have h4_unif : (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) =
        fun _ : Fin 4 ↦ (Fintype.card (Fin 4) : ℝ)⁻¹ := by ext _; norm_num
    have h5_unif : (fun _ : Fin 5 ↦ (1 / 5 : ℝ)) =
        fun _ : Fin 5 ↦ (Fintype.card (Fin 5) : ℝ)⁻¹ := by ext _; norm_num
    rw [hprod_unif, h4_unif, h5_unif]
    intro heq
    have hcard := (qDeltaKEntropy_uniform_add_eq_iff_card_eq_qdProd
      (Fin 4) (Fin 5) (Fin 4 × Fin 5) hk zero_le_one (by norm_num)).mp heq
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_ofNat, hprod02] at hcard
    norm_num at hcard
  exact ⟨hprod02, by norm_num, hent_eq, hent_ne, hprod22⟩

end Papers.arxiv_2508_13324

end
