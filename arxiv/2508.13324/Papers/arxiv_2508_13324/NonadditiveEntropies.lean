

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

public import PaperLib.InformationTheory.Entropy.GroupEntropy
public import PaperLib.InformationTheory.Entropy.QDeformed

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonadditive Entropies and Classical $q$-Calculus (Abstract and Section 1)

Lean 4 formalization of the Abstract (`main.tex:79`) and Section 1 (`main.tex:86–175`) of
Leandro Lyra Braga Dognini and Constantino Tsallis,
*Generalized Algebra Grounded on Nonadditive Entropies* (`arXiv:2508.13324v2`,
`main.tex`). Built directly on
`PaperLib.InformationTheory.Entropy.QDeformed` and
`PaperLib.InformationTheory.Entropy.GroupEntropy`, this module equips the Boltzmann–Gibbs,
Tsallis ($S_q$), $\delta$-generalized ($S_\delta$), and two-parameter ($S_{q,\delta}$) entropic
functionals with the positive scale constant $k : \mathbb{R}$, establishes all identities,
asymptotic extensivity laws, limits, composability/non-composability results, and classical
$q$-calculus laws of Section 1, and documents and proves sharp corrected forms for the
uniform-maximality statements and the $q$-product bracket formula in Section 1.

## Main declarations

- **Scaled functionals**: `bgEntropy`, `bgEntropy_def`, `bgEntropy_zero`, `bgEntropy_pi_single`,
  `bgEntropy_one`, `bgEntropy_nonneg`, `tsallisKEntropy`, `tsallisKEntropy_def`,
  `tsallisKEntropy_one_left`, `tsallisKEntropy_one`, `tsallisKEntropy_of_ne_one`,
  `tsallisKEntropy_zero`, `tsallisKEntropy_pi_single`, `tsallisKEntropy_nonneg`, `deltaKEntropy`,
  `deltaKEntropy_def`, `deltaKEntropy_zero`, `deltaKEntropy_pi_single`, `deltaKEntropy_one_left`,
  `deltaKEntropy_one`, `deltaKEntropy_nonneg`, `qDeltaKEntropy`, `qDeltaKEntropy_def`,
  `qDeltaKEntropy_zero`, `qDeltaKEntropy_pi_single`, `qDeltaKEntropy_one_left`,
  `qDeltaKEntropy_one_mid`, `qDeltaKEntropy_of_ne_one`, `qDeltaKEntropy_one_right`,
  `qDeltaKEntropy_one_one`, `qDeltaKEntropy_nonneg`.
- **Boltzmann–Gibbs**: `bgEntropy_eq_mul_sum_log_inv`, `bgEntropy_uniform`, `bgEntropy_le_uniform`,
  `bgEntropy_eq_uniform_iff`, `bgEntropy_prod`, `bgEntropy_uniform_fin_two_pow`,
  `bgEntropy_uniform_tendsto_of_asymptotic`.
- **Tsallis $S_q$ & $q$-calculus**: `tsallisKEntropy_eq_sum_qLog`,
  `tsallisKEntropy_eq_neg_sum_rpow_qLog`, `tsallisKEntropy_eq_neg_sum_mul_qLog_two_sub`,
  `qLog_paper_spec`, `qExp_paper_spec`, `range_qLog_paper_spec`,
  `tsallisKEntropy_uniform_of_ne_one`, `tsallisKEntropy_uniform`,
  `tsallisKEntropy_uniform_fin_pow`, `tsallisKEntropy_uniform_tendsto_of_asymptotic`,
  `tsallisKEntropy_le_uniform_of_pos`, `tsallisKEntropy_eq_uniform_of_pos_iff`,
  `tsallisKEntropy_neg_one_nonuniform_fin_two_gt`,
  `tsallisKEntropy_nonuniform_fin_two_gt_of_neg`, `tsallisKEntropy_nonadditive`,
  `tsallisKEntropy_strictlyComposable`, `tendsto_tsallisKEntropy_one`,
  `continuousAt_tsallisKEntropy_one`.
- **Generalized $S_\delta$ & $S_{q,\delta}$**: `deltaKEntropy_uniform`,
  `tendsto_deltaKEntropy_one`, `continuousAt_deltaKEntropy_one`,
  `deltaKEntropy_uniform_fin_two_pow_pow`, `deltaKEntropy_uniform_tendsto_of_asymptotic`,
  `qDeltaKEntropy_eq_sum_qLog`, `qDeltaKEntropy_uniform`, `tendsto_qDeltaKEntropy_one_left`,
  `continuousAt_qDeltaKEntropy_one_left`, `deltaKEntropy_le_uniform`,
  `deltaKEntropy_eq_uniform_iff`, `qDeltaKEntropy_le_uniform`, `qDeltaKEntropy_eq_uniform_iff`,
  `qDeltaKEntropy_zero_one_eq_uniform_iff`, `deltaKEntropy_two_nonuniform_fin_two_gt`,
  `deltaKEntropy_nonuniform_fin_two_gt_of_two_le`, `not_concaveOn_deltaKTerm_of_one_lt`,
  `not_strictlyComposable_deltaKEntropy`.
- **Classical $q$-product & witness**: `qProd_of_one_lt_of_mem_range`, `qProd_paper_spec`,
  `erratum_qProd_bracket_of_one_lt_witness`, `qProd_log_and_assoc_of_mem_range`,
  `qProd_log_and_assoc_of_le_one`,
  `tsallisKEntropy_nonadditive_qDeltaKEntropy_fin_two_prod_witness`.

## Source correspondence

In `main.tex`:

- Abstract (`main.tex:79`): exponential phase-space extensivity `bgEntropy_uniform_fin_two_pow` and
  `bgEntropy_uniform_tendsto_of_asymptotic`, power-law extensivity `tsallisKEntropy_uniform_fin_pow`
  and `tsallisKEntropy_uniform_tendsto_of_asymptotic`, stretched-exponential extensivity
  `deltaKEntropy_uniform_fin_two_pow_pow` and `deltaKEntropy_uniform_tendsto_of_asymptotic`,
  $q$-product additivity on $[1, \infty]$ for $q \le 1$ (`qProd_log_and_assoc_of_le_one`), and
  unification $S_{q,\delta}$ (`qDeltaKEntropy_one_right`, `qDeltaKEntropy_one_mid`,
  `qDeltaKEntropy_one_one`).
- Section 1 (`main.tex:86–175`):
  - `main.tex:90–102` (Eq. (1) and Eq. (2)): `bgEntropy`,
    `bgEntropy_def`, `bgEntropy_eq_mul_sum_log_inv`, `bgEntropy_uniform`, `bgEntropy_le_uniform`,
    `bgEntropy_eq_uniform_iff`, `bgEntropy_prod`.
  - `main.tex:104–108` (Eq. (3)): `tsallisKEntropy`, `tsallisKEntropy_def`,
    `tsallisKEntropy_of_ne_one`, `tsallisKEntropy_one`, `tsallisKEntropy_eq_sum_qLog`,
    `tsallisKEntropy_eq_neg_sum_rpow_qLog`, `tsallisKEntropy_eq_neg_sum_mul_qLog_two_sub`.
  - `main.tex:110–131` (Eqs. (4)–(6)): `qLog_paper_spec`, `qExp_paper_spec`,
    `range_qLog_paper_spec`.
  - `main.tex:133–142` (Eq. (7)): `tsallisKEntropy_uniform_of_ne_one`,
    `tsallisKEntropy_uniform`, `tsallisKEntropy_le_uniform_of_pos`,
    `tsallisKEntropy_eq_uniform_of_pos_iff`, `tsallisKEntropy_neg_one_nonuniform_fin_two_gt`,
    `tsallisKEntropy_nonuniform_fin_two_gt_of_neg`, `tsallisKEntropy_nonadditive`,
    `tsallisKEntropy_strictlyComposable`, `tendsto_tsallisKEntropy_one`,
    `continuousAt_tsallisKEntropy_one` (trace-form + strict composability characterization of
    $S_q$ in `main.tex:142`).
  - `main.tex:145–159` (Eqs. (8)–(10)): `deltaKEntropy`,
    `deltaKEntropy_def`, `deltaKEntropy_uniform`, `deltaKEntropy_le_uniform`,
    `deltaKEntropy_eq_uniform_iff`, `deltaKEntropy_two_nonuniform_fin_two_gt`,
    `deltaKEntropy_nonuniform_fin_two_gt_of_two_le`, `not_concaveOn_deltaKTerm_of_one_lt`,
    `not_strictlyComposable_deltaKEntropy` (trace-form sum representation
    `deltaKEntropy_def`/`tsallisDeltaEntropy_def` and non-composability for $\delta > 0$,
    $\delta \ne 1$ in `main.tex:154`), `tendsto_deltaKEntropy_one`,
    `continuousAt_deltaKEntropy_one`, `qDeltaKEntropy`, `qDeltaKEntropy_def`,
    `qDeltaKEntropy_eq_sum_qLog`, `qDeltaKEntropy_uniform`, `qDeltaKEntropy_one_right`,
    `qDeltaKEntropy_one_mid`, `qDeltaKEntropy_one_one`, `tendsto_qDeltaKEntropy_one_left`,
    `continuousAt_qDeltaKEntropy_one_left`, `qDeltaKEntropy_le_uniform`,
    `qDeltaKEntropy_eq_uniform_iff`, `qDeltaKEntropy_zero_one_eq_uniform_iff`.
  - `main.tex:163–172` (Eqs. (11)–(12)): `qProd_of_one_lt_of_mem_range`, `qProd_paper_spec`,
    `erratum_qProd_bracket_of_one_lt_witness`, `qProd_log_and_assoc_of_mem_range`,
    `qProd_log_and_assoc_of_le_one`,
    `tsallisKEntropy_nonadditive_qDeltaKEntropy_fin_two_prod_witness`.

## Formalization notes

- **Counterexample to uniform maximality for $q < 0$** (`main.tex:133–136`): The source states
  that $S_q(\{p_i\})$ attains its maximum at $\{1/W\}$ without restricting $q > 0$. For $q < 0$
  and $k > 0$, $p \mapsto p^q$ is strictly convex on $(0, \infty)$, so $S_q$ attains its strict
  minimum at uniform; on `Fin 2`, `![1 / 4, 3 / 4]` strictly exceeds uniform for $q = -1$ and
  every $q < 0$ (`tsallisKEntropy_neg_one_nonuniform_fin_two_gt`,
  `tsallisKEntropy_nonuniform_fin_two_gt_of_neg`). At $q = 0$, $S_0(\nu) = k(|X| - 1)$ is
  constant. Repaired Tsallis uniform maximality and rigidity hold for $k > 0, q > 0$
  (`tsallisKEntropy_le_uniform_of_pos`, `tsallisKEntropy_eq_uniform_of_pos_iff`).
- **Counterexample to uniform maximality for $\delta > 1$** (`main.tex:148–152`): The source
  states that $S_\delta(\{p_i\})$ attains its maximum $k(\ln W)^\delta$ at $\{1/W\}$ for all
  $\delta > 0$. For every $\delta > 1$, the kernel $p \mapsto k p (\ln(1/p))^\delta$ fails
  concavity on $[0, 1]$ (`not_concaveOn_deltaKTerm_of_one_lt`), and on `Fin 2`,
  `![1 / 4, 3 / 4]` strictly exceeds uniform for $\delta = 2$ and every $\delta \ge 2$
  (`deltaKEntropy_two_nonuniform_fin_two_gt`, `deltaKEntropy_nonuniform_fin_two_gt_of_two_le`).
  Repaired uniform maximality and rigidity hold for $S_\delta$ on $0 < \delta \le 1$
  (`deltaKEntropy_le_uniform`, `deltaKEntropy_eq_uniform_iff`), and for $S_{q,\delta}$ on
  $q \ge 0, 0 < \delta \le 1$ away from $(0, 1)$ (`qDeltaKEntropy_le_uniform`,
  `qDeltaKEntropy_eq_uniform_iff`, `qDeltaKEntropy_zero_one_eq_uniform_iff`).
- **Range guard for the classical $q$-product bracket formula at $q > 1$** (`main.tex:165`):
  Eq. (11) writes $x \otimes_q y = [x^{1 - q} + y^{1 - q} - 1]_+^{1 / (1 - q)}$ unconditionally.
  For $q < 1$, this holds unconditionally (`qProd_of_lt_one` in
  `PaperLib.InformationTheory.Entropy.QDeformed`). For $q > 1$, it requires the range
  condition $\ln_q x + \ln_q y \in \mathrm{range}(\ln_q)$ (`qProd_of_one_lt_of_mem_range`,
  included in `qProd_paper_spec`); outside $\mathrm{range}(\ln_q)$, $\otimes_q$ truncates to $0$
  whereas $[x^{1 - q} + y^{1 - q} - 1]_+^{1 / (1 - q)} = 0^{1 / (1 - q)} = \top \ne 0$, witnessed
  at $(q, x, y) = (2, 3, 3)$ (`erratum_qProd_bracket_of_one_lt_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13324

open scoped BigOperators ENNReal Topology
open Filter Finset InformationTheory ProbabilityTheory Set

/-! ### 1. Entropic functionals with scale factor $k$ -/

section ScaledDefinitions

variable {X : Type*}

/-- Boltzmann–Gibbs–von Neumann–Shannon entropic functional with scale factor $k : \mathbb{R}$,
$S_{BG}(\nu) = k H(\nu) = k \sum_{x \in X} \nu(x) \ln(1 / \nu(x))$. -/
@[nolint defsWithUnderscore]
def bgEntropy [Fintype X] (k : ℝ) (ν : X → ℝ) : ℝ :=
  k * finiteShannonEntropy ν

/-- Definitional unfolding of `bgEntropy`. -/
lemma bgEntropy_def [Fintype X] (k : ℝ) (ν : X → ℝ) :
    bgEntropy k ν = k * finiteShannonEntropy ν := by
  unfold bgEntropy; rfl

/-- Zero distribution has zero `bgEntropy`. -/
@[simp, grind =] lemma bgEntropy_zero [Fintype X] (k : ℝ) : bgEntropy k (0 : X → ℝ) = 0 := by
  simp [bgEntropy_def]

/-- Dirac distribution has zero `bgEntropy`. -/
@[simp, grind =] lemma bgEntropy_pi_single [Fintype X] [DecidableEq X] (k : ℝ) (a : X) :
    bgEntropy k (Pi.single a (1 : ℝ)) = 0 := by simp [bgEntropy_def]

/-- At unit scale $k = 1$, `bgEntropy 1 ν` reduces to `finiteShannonEntropy ν`. -/
@[simp, grind =] lemma bgEntropy_one [Fintype X] (ν : X → ℝ) :
    bgEntropy 1 ν = finiteShannonEntropy ν := by simp [bgEntropy_def]

/-- Nonnegativity of `bgEntropy` for $k \ge 0$ on finite probability distributions. -/
theorem bgEntropy_nonneg [Fintype X] {k : ℝ} (hk : 0 ≤ k) {ν : X → ℝ} (hν : IsProbDist ν) :
    0 ≤ bgEntropy k ν :=
  bgEntropy_def k ν ▸ mul_nonneg hk (finiteShannonEntropy_nonneg hν)

/-- Tsallis nonadditive entropic functional of order $q \in \mathbb{R}$ with scale factor
$k : \mathbb{R}$, $S_q(\nu) = k H_q(\nu)$. -/
@[nolint defsWithUnderscore]
def tsallisKEntropy [Fintype X] (k q : ℝ) (ν : X → ℝ) : ℝ :=
  k * tsallisEntropy q ν

/-- Definitional unfolding of `tsallisKEntropy`. -/
lemma tsallisKEntropy_def [Fintype X] (k q : ℝ) (ν : X → ℝ) :
    tsallisKEntropy k q ν = k * tsallisEntropy q ν := by
  unfold tsallisKEntropy; rfl

/-- At unit scale $k = 1$, `tsallisKEntropy 1 q ν` reduces to `tsallisEntropy q ν`. -/
@[simp, grind =] lemma tsallisKEntropy_one_left [Fintype X] (q : ℝ) (ν : X → ℝ) :
    tsallisKEntropy 1 q ν = tsallisEntropy q ν := by simp [tsallisKEntropy_def]

/-- At order $q = 1$, `tsallisKEntropy k 1 ν` recovers `bgEntropy k ν`. -/
@[simp, grind =] lemma tsallisKEntropy_one [Fintype X] (k : ℝ) (ν : X → ℝ) :
    tsallisKEntropy k 1 ν = bgEntropy k ν := by simp [tsallisKEntropy_def, bgEntropy_def]

/-- Explicit power-sum formula for `tsallisKEntropy` when $q \ne 1$. -/
@[simp, grind =] lemma tsallisKEntropy_of_ne_one [Fintype X] (k : ℝ) {q : ℝ} (hq : q ≠ 1)
    (ν : X → ℝ) : tsallisKEntropy k q ν = k * ((1 - ∑ x : X, (ν x) ^ q) / (q - 1)) := by
  simp [tsallisKEntropy_def, hq]

/-- At order $q = 0$, `tsallisKEntropy k 0 ν` evaluates to $k(|X| - 1)$. -/
@[grind =] lemma tsallisKEntropy_zero [Fintype X] (k : ℝ) (ν : X → ℝ) :
    tsallisKEntropy k 0 ν = k * ((Fintype.card X : ℝ) - 1) := by
  rw [tsallisKEntropy_def, tsallisEntropy_zero]

/-- Dirac distribution has zero `tsallisKEntropy` for every $q > 0$. -/
@[simp, grind =] lemma tsallisKEntropy_pi_single [Fintype X] [DecidableEq X] (k : ℝ) {q : ℝ}
    (hq : 0 < q) (a : X) : tsallisKEntropy k q (Pi.single a (1 : ℝ)) = 0 := by
  simp [tsallisKEntropy_def, hq]

/-- Nonnegativity of `tsallisKEntropy` for $k \ge 0$ and $q > 0$ on probability distributions. -/
theorem tsallisKEntropy_nonneg [Fintype X] {k q : ℝ} (hk : 0 ≤ k) (hq : 0 < q)
    {ν : X → ℝ} (hν : IsProbDist ν) : 0 ≤ tsallisKEntropy k q ν :=
  tsallisKEntropy_def k q ν ▸ mul_nonneg hk (tsallisEntropy_nonneg hq hν)

/-- Generalized entropic functional $S_\delta(\nu) = k \sum_{x \in X} \nu(x) (\ln(1/\nu(x)))^\delta$
with scale factor $k : \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def deltaKEntropy [Fintype X] (k δ : ℝ) (ν : X → ℝ) : ℝ :=
  k * tsallisDeltaEntropy δ ν

/-- Definitional unfolding of `deltaKEntropy`. -/
lemma deltaKEntropy_def [Fintype X] (k δ : ℝ) (ν : X → ℝ) :
    deltaKEntropy k δ ν = k * tsallisDeltaEntropy δ ν := by
  unfold deltaKEntropy; rfl

/-- Zero distribution has zero `deltaKEntropy`. -/
@[simp, grind =] lemma deltaKEntropy_zero [Fintype X] (k δ : ℝ) :
    deltaKEntropy k δ (0 : X → ℝ) = 0 := by simp [deltaKEntropy_def]

/-- Dirac distribution has zero `deltaKEntropy` for every $\delta > 0$. -/
@[simp, grind =] lemma deltaKEntropy_pi_single [Fintype X] [DecidableEq X] (k : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (a : X) : deltaKEntropy k δ (Pi.single a (1 : ℝ)) = 0 := by
  simp [deltaKEntropy_def, hδ]

/-- At unit scale $k = 1$, `deltaKEntropy 1 δ ν` reduces to `tsallisDeltaEntropy δ ν`. -/
@[simp, grind =] lemma deltaKEntropy_one_left [Fintype X] (δ : ℝ) (ν : X → ℝ) :
    deltaKEntropy 1 δ ν = tsallisDeltaEntropy δ ν := by simp [deltaKEntropy_def]

/-- At exponent $\delta = 1$, `deltaKEntropy k 1 ν` recovers `bgEntropy k ν`. -/
@[simp, grind =] lemma deltaKEntropy_one [Fintype X] (k : ℝ) (ν : X → ℝ) :
    deltaKEntropy k 1 ν = bgEntropy k ν := by simp [deltaKEntropy_def, bgEntropy_def]

/-- Nonnegativity of `deltaKEntropy` for $k \ge 0$ and $\delta \in \mathbb{R}$ on probability
distributions. -/
theorem deltaKEntropy_nonneg [Fintype X] {k : ℝ} (hk : 0 ≤ k) (δ : ℝ) {ν : X → ℝ}
    (hν : IsProbDist ν) : 0 ≤ deltaKEntropy k δ ν :=
  deltaKEntropy_def k δ ν ▸ mul_nonneg hk (tsallisDeltaEntropy_nonneg δ hν)

/-- Unified two-parameter entropic functional
$S_{q,\delta}(\nu) = k S_{q,\delta}^{\mathrm{norm}}(\nu)$ with scale factor $k : \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def qDeltaKEntropy [Fintype X] (k q δ : ℝ) (ν : X → ℝ) : ℝ :=
  k * tsallisQDeltaEntropy q δ ν

/-- Definitional unfolding of `qDeltaKEntropy`. -/
lemma qDeltaKEntropy_def [Fintype X] (k q δ : ℝ) (ν : X → ℝ) :
    qDeltaKEntropy k q δ ν = k * tsallisQDeltaEntropy q δ ν := by
  unfold qDeltaKEntropy; rfl

/-- Zero distribution has zero `qDeltaKEntropy`. -/
@[simp, grind =] lemma qDeltaKEntropy_zero [Fintype X] (k q δ : ℝ) :
    qDeltaKEntropy k q δ (0 : X → ℝ) = 0 := by simp [qDeltaKEntropy_def]

/-- Dirac distribution has zero `qDeltaKEntropy` for every $\delta > 0$. -/
@[simp, grind =] lemma qDeltaKEntropy_pi_single [Fintype X] [DecidableEq X] (k q : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (a : X) : qDeltaKEntropy k q δ (Pi.single a (1 : ℝ)) = 0 := by
  simp [qDeltaKEntropy_def, hδ]

/-- At unit scale $k = 1$, `qDeltaKEntropy 1 q δ ν` reduces to `tsallisQDeltaEntropy q δ ν`. -/
@[simp, grind =] lemma qDeltaKEntropy_one_left [Fintype X] (q δ : ℝ) (ν : X → ℝ) :
    qDeltaKEntropy 1 q δ ν = tsallisQDeltaEntropy q δ ν := by simp [qDeltaKEntropy_def]

/-- At $q = 1$, $S_{1,\delta}(\nu) = S_\delta(\nu)$. -/
@[simp, grind =] lemma qDeltaKEntropy_one_mid [Fintype X] (k δ : ℝ) (ν : X → ℝ) :
    qDeltaKEntropy k 1 δ ν = deltaKEntropy k δ ν := by simp [qDeltaKEntropy_def, deltaKEntropy_def]

/-- Explicit sum formula for `qDeltaKEntropy` when $q \ne 1$. -/
lemma qDeltaKEntropy_of_ne_one [Fintype X] (k : ℝ) {q : ℝ} (hq : q ≠ 1) (δ : ℝ) (ν : X → ℝ) :
    qDeltaKEntropy k q δ ν = k * ∑ x : X, ν x * (((1 / ν x) ^ (1 - q) - 1) / (1 - q)) ^ δ := by
  rw [qDeltaKEntropy_def, tsallisQDeltaEntropy_of_ne_one hq]

/-- At $\delta = 1$, $S_{q,1}(\nu) = S_q(\nu)$ for probability distributions whenever $q > 0$ or
$\nu$ has full support. -/
theorem qDeltaKEntropy_one_right [Fintype X] (k : ℝ) {q : ℝ} {ν : X → ℝ} (hν : IsProbDist ν)
    (hq : 0 < q ∨ ∀ x, 0 < ν x) : qDeltaKEntropy k q 1 ν = tsallisKEntropy k q ν := by
  rw [qDeltaKEntropy_def, tsallisKEntropy_def, tsallisQDeltaEntropy_one_right hν hq]

/-- At $(q, \delta) = (1, 1)$, $S_{1,1}(\nu) = S_{BG}(\nu)$. -/
@[grind =] lemma qDeltaKEntropy_one_one [Fintype X] (k : ℝ) (ν : X → ℝ) :
    qDeltaKEntropy k 1 1 ν = bgEntropy k ν := by simp

/-- Nonnegativity of `qDeltaKEntropy` for $k \ge 0$ and all $q, \delta \in \mathbb{R}$ on
probability distributions. -/
theorem qDeltaKEntropy_nonneg [Fintype X] {k : ℝ} (hk : 0 ≤ k) (q δ : ℝ) {ν : X → ℝ}
    (hν : IsProbDist ν) : 0 ≤ qDeltaKEntropy k q δ ν :=
  qDeltaKEntropy_def k q δ ν ▸ mul_nonneg hk (tsallisQDeltaEntropy_nonneg q δ hν)

end ScaledDefinitions

/-! ### 2. Boltzmann–Gibbs entropy and exponential phase-space extensivity -/

section BoltzmannGibbs

variable {X Y : Type*}

private lemma isProbDist_uniform [Fintype X] [Nonempty X] :
    IsProbDist (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact isProbDist_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by
    simp [Finset.sum_const, nsmul_eq_mul, hcard]⟩

/-- Reciprocal-logarithm formula $S_{BG}(\nu) = k \sum_{x \in X} \nu(x) \ln(1/\nu(x))$
matching Eq. (1). -/
theorem bgEntropy_eq_mul_sum_log_inv [Fintype X] (k : ℝ) (ν : X → ℝ) :
    bgEntropy k ν = k * ∑ x : X, ν x * Real.log (1 / ν x) := by
  rw [bgEntropy_def, finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
  refine congrArg (k * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [one_div, Real.log_inv, mul_neg]

/-- Uniform distribution evaluation $S_{BG}(\{1/|X|\}) = k \ln |X|$ on a nonempty finite
phase space. -/
theorem bgEntropy_uniform [Fintype X] [Nonempty X] (k : ℝ) :
    bgEntropy k (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) = k * Real.log (Fintype.card X) := by
  rw [bgEntropy_def, (finiteShannonEntropy_eq_log_card_iff isProbDist_uniform).mpr fun _ ↦ rfl]

/-- Boltzmann–Gibbs uniform maximality: for $k > 0$ and any finite probability distribution $\nu$,
$S_{BG}(\nu) \le S_{BG}(u_X)$. -/
theorem bgEntropy_le_uniform [Fintype X] {k : ℝ} (hk : 0 < k) {ν : X → ℝ} (hν : IsProbDist ν) :
    bgEntropy k ν ≤ bgEntropy k (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  have _ : Nonempty X := hν.nonempty
  rw [bgEntropy_uniform, bgEntropy_def]
  exact mul_le_mul_of_nonneg_left (finiteShannonEntropy_le_log_card hν) hk.le

/-- Boltzmann–Gibbs uniform rigidity: for $k > 0$ and any finite probability distribution $\nu$,
$S_{BG}(\nu) = S_{BG}(u_X)$ if and only if $\nu$ is uniform. -/
theorem bgEntropy_eq_uniform_iff [Fintype X] {k : ℝ} (hk : 0 < k) {ν : X → ℝ}
    (hν : IsProbDist ν) :
    bgEntropy k ν = bgEntropy k (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hν.nonempty
  rw [bgEntropy_uniform, bgEntropy_def, mul_eq_mul_left_iff, or_iff_left hk.ne']
  exact finiteShannonEntropy_eq_log_card_iff hν

/-- Additivity of $S_{BG}$ on independent product distributions:
$S_{BG}(\mu \otimes \nu) = S_{BG}(\mu) + S_{BG}(\nu)$. -/
theorem bgEntropy_prod [Fintype X] [Fintype Y] (k : ℝ) {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    bgEntropy k (fun p : X × Y ↦ μ p.1 * ν p.2) = bgEntropy k μ + bgEntropy k ν := by
  rw [bgEntropy_def, bgEntropy_def, bgEntropy_def, ← tsallisEntropy_one, ← tsallisEntropy_one,
    ← tsallisEntropy_one, tsallisEntropy_nonadditive 1 hμ hν]; ring

/-- Exponential phase-space extensivity witness from the Abstract: on $W(N) = 2^N$ states,
$S_{BG}(u_{\mathrm{Fin}\,(2^N)}) = k (\ln 2) N$. -/
theorem bgEntropy_uniform_fin_two_pow (k : ℝ) (N : ℕ) :
    bgEntropy k (fun _ : Fin (2 ^ N) ↦ (Fintype.card (Fin (2 ^ N)) : ℝ)⁻¹) =
      k * Real.log 2 * N := by
  have _ : Nonempty (Fin (2 ^ N)) := ⟨⟨0, pow_pos (by norm_num) N⟩⟩
  rw [bgEntropy_uniform, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; ring

/-- Abstract asymptotic exponential extensivity law: if $W(N) \ge 1$ satisfies
$W(N) / \mu^N \to c > 0$ with $\mu > 1$, then $S_{BG}(u_{\mathrm{Fin}\,(W(N))}) / N \to k \ln \mu$.
-/
theorem bgEntropy_uniform_tendsto_of_asymptotic (k : ℝ) {W : ℕ → ℕ} (hW : ∀ N, 1 ≤ W N)
    {μ c : ℝ} (hμ : 1 < μ) (hc : 0 < c)
    (hlim : Tendsto (fun N : ℕ ↦ (W N : ℝ) / μ ^ N) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦
        bgEntropy k (fun _ : Fin (W N) ↦ (Fintype.card (Fin (W N)) : ℝ)⁻¹) / (N : ℝ))
      atTop (𝓝 (k * Real.log μ)) := by
  have hμ0 : 0 < μ := by linarith
  have hev : ∀ᶠ N : ℕ in atTop,
      bgEntropy k (fun _ : Fin (W N) ↦ (Fintype.card (Fin (W N)) : ℝ)⁻¹) / (N : ℝ) =
        k * (Real.log ((W N : ℝ) / μ ^ N) / (N : ℝ)) + k * Real.log μ := by
    filter_upwards [eventually_ge_atTop 1, hlim (Ioi_mem_nhds hc)] with N hN hqpos
    have _ : Nonempty (Fin (W N)) := ⟨⟨0, hW N⟩⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hpow : μ ^ N ≠ 0 := pow_ne_zero N hμ0.ne'
    have hW_eq : (W N : ℝ) = ((W N : ℝ) / μ ^ N) * μ ^ N := (div_mul_cancel₀ _ hpow).symm
    rw [bgEntropy_uniform, Fintype.card_fin, hW_eq,
      Real.log_mul (ne_of_gt hqpos) hpow, Real.log_pow]
    field_simp [hNpos.ne']
  refine Tendsto.congr' (Filter.Eventually.mono hev fun _ h ↦ h.symm) ?_
  have hlog : Tendsto (fun N : ℕ ↦ Real.log ((W N : ℝ) / μ ^ N)) atTop (𝓝 (Real.log c)) :=
    hlim.log hc.ne'
  have hdiv : Tendsto (fun N : ℕ ↦ Real.log ((W N : ℝ) / μ ^ N) / (N : ℝ)) atTop (𝓝 0) :=
    hlog.div_atTop tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds.mul hdiv).add tendsto_const_nhds

end BoltzmannGibbs

/-! ### 3. Tsallis entropy $S_q$, $q$-calculus correspondence, and uniform extremality -/

section TsallisSection

variable {X Y : Type*}

/-- First $q$-logarithmic representation $S_q(\nu) = k \sum_x \nu(x) \ln_q(1/\nu(x))$ under
$q > 0$ or full support $\forall x, \nu(x) > 0$. -/
theorem tsallisKEntropy_eq_sum_qLog [Fintype X] (k : ℝ) {q : ℝ} {ν : X → ℝ}
    (hν : IsProbDist ν) (hq : 0 < q ∨ ∀ x, 0 < ν x) :
    tsallisKEntropy k q ν = k * ∑ x : X, ν x * (qLog q (ENNReal.ofReal (ν x))⁻¹).toReal :=
  tsallisKEntropy_def k q ν ▸ congrArg (k * ·) (tsallisEntropy_eq_sum_qLog hν hq)

/-- Second $q$-logarithmic representation $S_q(\nu) = -k \sum_x \nu(x)^q \ln_q(\nu(x))$ under
$q > 0$ or full support $\forall x, \nu(x) > 0$. -/
theorem tsallisKEntropy_eq_neg_sum_rpow_qLog [Fintype X] (k : ℝ) {q : ℝ} {ν : X → ℝ}
    (hν : IsProbDist ν) (hq : 0 < q ∨ ∀ x, 0 < ν x) :
    tsallisKEntropy k q ν =
      -k * ∑ x : X, (ν x) ^ q * (qLog q (ENNReal.ofReal (ν x))).toReal := by
  rw [tsallisKEntropy_def, tsallisEntropy_eq_neg_sum_rpow_qLog hν hq, mul_neg, neg_mul]

/-- Dual-order $q$-logarithmic representation $S_q(\nu) = -k \sum_x \nu(x) \ln_{2 - q}(\nu(x))$
under $q > 0$ or full support $\forall x, \nu(x) > 0$. -/
theorem tsallisKEntropy_eq_neg_sum_mul_qLog_two_sub [Fintype X] (k : ℝ) {q : ℝ} {ν : X → ℝ}
    (hν : IsProbDist ν) (hq : 0 < q ∨ ∀ x, 0 < ν x) :
    tsallisKEntropy k q ν =
      -k * ∑ x : X, ν x * (qLog (2 - q) (ENNReal.ofReal (ν x))).toReal := by
  rw [tsallisKEntropy_def, tsallisEntropy_eq_neg_sum_mul_qLog_two_sub hν hq, mul_neg, neg_mul]

/-- Paper correspondence for the $q$-logarithm $\ln_q : [0, \infty] \to [-\infty, \infty]$:
at $q = 1$ it agrees with `ENNReal.log`, for $q \ne 1$ it equals $(z^{1 - q} - 1)/(1 - q)$ in
`EReal`, and on positive reals `ENNReal.ofReal x` it matches the real formula
$(x^{1 - q} - 1)/(1 - q)$. -/
theorem qLog_paper_spec (q : ℝ) :
    (∀ z : ℝ≥0∞, qLog 1 z = ENNReal.log z) ∧
      (q ≠ 1 → ∀ z : ℝ≥0∞,
        qLog q z = (((z ^ (1 - q) : ℝ≥0∞) : EReal) - 1) / ((1 - q : ℝ) : EReal)) ∧
      (q ≠ 1 → ∀ x : ℝ, 0 < x →
        qLog q (ENNReal.ofReal x) = (((x ^ (1 - q) - 1) / (1 - q) : ℝ) : EReal)) :=
  ⟨qLog_one, fun hq z ↦ qLog_of_ne_one hq z, fun hq _ hx ↦ qLog_ofReal_of_pos hq hx⟩

/-- Paper correspondence for the $q$-exponential $\exp_q : [-\infty, \infty] \to [0, \infty]$:
at $q = 1$ it agrees with `EReal.exp`, for $q \ne 1$ with $1 + (1 - q)x > 0$ it equals
$(1 + (1 - q)x)^{1/(1 - q)}$, and on $\mathrm{range}(\ln_q)$ it is the two-sided inverse of
$\ln_q$. -/
theorem qExp_paper_spec (q : ℝ) :
    (∀ z : EReal, qExp 1 z = EReal.exp z) ∧
      (q ≠ 1 → ∀ x : ℝ, 0 < 1 + (1 - q) * x →
        qExp q (x : EReal) = ENNReal.ofReal ((1 + (1 - q) * x) ^ (1 - q)⁻¹)) ∧
      (∀ z : ℝ≥0∞, qExp q (qLog q z) = z) ∧
      (∀ w ∈ Set.range (qLog q), qLog q (qExp q w) = w) :=
  ⟨qExp_one, fun hq _ hx ↦ qExp_coe_of_pos hq hx, qExp_qLog q, fun _ hw ↦ qLog_qExp hw⟩

/-- Paper correspondence for $\mathrm{range}(\ln_q)$ across $q < 1$, $q = 1$, and $q > 1$. -/
theorem range_qLog_paper_spec (q : ℝ) :
    (q < 1 → Set.range (qLog q) = Set.Ici ((-(1 - q)⁻¹ : ℝ) : EReal)) ∧
      Set.range (qLog 1) = Set.univ ∧
      (1 < q → Set.range (qLog q) = Set.Iic (((q - 1)⁻¹ : ℝ) : EReal)) :=
  ⟨fun hq ↦ range_qLog_eq_Ici hq, range_qLog_eq_univ, fun hq ↦ range_qLog_eq_Iic hq⟩

/-- Uniform value of `tsallisKEntropy` for $q \ne 1$:
$S_q(\{1/|X|\}) = k (1 - |X|^{1 - q}) / (q - 1)$. -/
theorem tsallisKEntropy_uniform_of_ne_one [Fintype X] [Nonempty X] (k : ℝ) {q : ℝ} (hq : q ≠ 1) :
    tsallisKEntropy k q (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      k * ((1 - (Fintype.card X : ℝ) ^ (1 - q)) / (q - 1)) := by
  rw [tsallisKEntropy_def, tsallisEntropy_uniform hq]

private lemma one_sub_div_sub_one {x q : ℝ} (hq : q ≠ 1) :
    (1 - x) / (q - 1) = (x - 1) / (1 - q) := by
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have h2 : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  field_simp [h1, h2]; ring

/-- Unified uniform value $S_q(\{1/|X|\}) = k \ln_q |X|$ for every $q \in \mathbb{R}$. -/
theorem tsallisKEntropy_uniform [Fintype X] [Nonempty X] (k q : ℝ) :
    tsallisKEntropy k q (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      k * (qLog q (Fintype.card X : ℝ≥0∞)).toReal := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hq : q = 1
  · subst hq
    rw [tsallisKEntropy_one, bgEntropy_uniform, qLog_one, ← ENNReal.ofReal_natCast,
      ENNReal.log_ofReal_of_pos hcard, EReal.toReal_coe]
  · rw [tsallisKEntropy_uniform_of_ne_one k hq, ← ENNReal.ofReal_natCast,
      qLog_ofReal_of_pos hq hcard, EReal.toReal_coe, one_sub_div_sub_one hq]

/-- Polynomial phase-space extensivity witness from the Abstract: on $W(N) = N^m$ states with
$m, N \ge 1$ and $q = 1 - 1/m$, $S_q(u_{\mathrm{Fin}\,(N^m)}) = k m (N - 1)$. -/
theorem tsallisKEntropy_uniform_fin_pow (k : ℝ) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    tsallisKEntropy k (1 - 1 / (m : ℝ))
        (fun _ : Fin (N ^ m) ↦ (Fintype.card (Fin (N ^ m)) : ℝ)⁻¹) =
      k * (m : ℝ) * ((N : ℝ) - 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq : (1 : ℝ) - 1 / (m : ℝ) ≠ 1 := by simp [hm_pos.ne']
  have _ : Nonempty (Fin (N ^ m)) := ⟨⟨0, Nat.pow_pos hN⟩⟩
  rw [tsallisKEntropy_uniform_of_ne_one k hq, Fintype.card_fin, Nat.cast_pow]
  have hpow : ((N : ℝ) ^ m) ^ (1 - (1 - 1 / (m : ℝ))) = (N : ℝ) := by
    rw [show (1 : ℝ) - (1 - 1 / (m : ℝ)) = (m : ℝ)⁻¹ by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg N), mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
  rw [hpow, show (1 - 1 / (m : ℝ)) - 1 = -(m : ℝ)⁻¹ by ring]
  field_simp [hm_pos.ne']; ring

/-- Abstract asymptotic power-law extensivity law: if $W(N) \ge 1$ satisfies
$W(N) / N^\rho \to c > 0$ with $\rho > 0$, then
$S_{1 - 1/\rho}(u_{\mathrm{Fin}\,(W(N))}) / N \to k \rho c^{1/\rho}$. -/
theorem tsallisKEntropy_uniform_tendsto_of_asymptotic (k : ℝ) {W : ℕ → ℕ} (hW : ∀ N, 1 ≤ W N)
    {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hlim : Tendsto (fun N : ℕ ↦ (W N : ℝ) / (N : ℝ) ^ ρ) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦
        tsallisKEntropy k (1 - 1 / ρ)
          (fun _ : Fin (W N) ↦ (Fintype.card (Fin (W N)) : ℝ)⁻¹) / (N : ℝ))
      atTop (𝓝 (k * ρ * c ^ (1 / ρ))) := by
  have hq : (1 : ℝ) - 1 / ρ ≠ 1 := by simp [hρ.ne']
  have hev : ∀ᶠ N : ℕ in atTop,
      tsallisKEntropy k (1 - 1 / ρ)
          (fun _ : Fin (W N) ↦ (Fintype.card (Fin (W N)) : ℝ)⁻¹) / (N : ℝ) =
        k * ρ * (((W N : ℝ) / (N : ℝ) ^ ρ) ^ (1 / ρ) - 1 / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have _ : Nonempty (Fin (W N)) := ⟨⟨0, hW N⟩⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNrpow_pos : (0 : ℝ) < (N : ℝ) ^ ρ := Real.rpow_pos_of_pos hNpos ρ
    have hrpow : ((W N : ℝ) ^ (1 / ρ)) / (N : ℝ) = ((W N : ℝ) / (N : ℝ) ^ ρ) ^ (1 / ρ) := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hNrpow_pos.le, ← Real.rpow_mul hNpos.le,
        mul_one_div_cancel hρ.ne', Real.rpow_one]
    rw [tsallisKEntropy_uniform_of_ne_one k hq, Fintype.card_fin]
    have h1sub : (1 : ℝ) - (1 - 1 / ρ) = 1 / ρ := by ring
    have hsub1 : (1 : ℝ) - 1 / ρ - 1 = -(1 / ρ) := by ring
    rw [h1sub, hsub1]
    calc
      k * ((1 - (W N : ℝ) ^ (1 / ρ)) / -(1 / ρ)) / (N : ℝ)
          = k * ρ * ((W N : ℝ) ^ (1 / ρ) / (N : ℝ) - 1 / (N : ℝ)) := by
            field_simp [hρ.ne', hNpos.ne']; ring
      _ = k * ρ * (((W N : ℝ) / (N : ℝ) ^ ρ) ^ (1 / ρ) - 1 / (N : ℝ)) := by rw [hrpow]
  refine Filter.Tendsto.congr' (Filter.Eventually.mono hev fun _ h ↦ h.symm) ?_
  have hrpow_lim :
      Tendsto (fun N : ℕ ↦ ((W N : ℝ) / (N : ℝ) ^ ρ) ^ (1 / ρ)) atTop (𝓝 (c ^ (1 / ρ))) :=
    hlim.rpow_const (Or.inl hc.ne')
  have hinv_lim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.mul (hrpow_lim.sub hinv_lim)

/-- Repaired Tsallis uniform maximality for $q > 0$: for $k > 0$ and $q > 0$,
$S_q(\nu) \le S_q(u_X)$ for every finite probability distribution $\nu$. -/
theorem tsallisKEntropy_le_uniform_of_pos [Fintype X] {k q : ℝ} (hk : 0 < k) (hq : 0 < q)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisKEntropy k q ν ≤ tsallisKEntropy k q (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  have _ : Nonempty X := hν.nonempty
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · rw [tsallisKEntropy_uniform_of_ne_one k hlt.ne, tsallisKEntropy_def,
      one_sub_div_sub_one hlt.ne]
    exact mul_le_mul_of_nonneg_left (tsallisEntropy_le_uniform_of_lt_one hq hlt hν) hk.le
  · simpa only [tsallisKEntropy_one] using bgEntropy_le_uniform hk hν
  · rw [tsallisKEntropy_uniform_of_ne_one k hgt.ne', tsallisKEntropy_def]
    exact mul_le_mul_of_nonneg_left (tsallisEntropy_le_uniform_of_one_lt hgt hν) hk.le

/-- Repaired Tsallis uniform rigidity for $q > 0$: for $k > 0$ and $q > 0$,
$S_q(\nu) = S_q(u_X)$ if and only if $\nu$ is uniform. -/
theorem tsallisKEntropy_eq_uniform_of_pos_iff [Fintype X] {k q : ℝ} (hk : 0 < k) (hq : 0 < q)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisKEntropy k q ν = tsallisKEntropy k q (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hν.nonempty
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · rw [tsallisKEntropy_uniform_of_ne_one k hlt.ne, tsallisKEntropy_def, mul_eq_mul_left_iff,
      or_iff_left hk.ne', one_sub_div_sub_one hlt.ne]
    exact tsallisEntropy_eq_uniform_of_lt_one_iff hq hlt hν
  · simpa only [tsallisKEntropy_one] using bgEntropy_eq_uniform_iff hk hν
  · rw [tsallisKEntropy_uniform_of_ne_one k hgt.ne', tsallisKEntropy_def, mul_eq_mul_left_iff,
      or_iff_left hk.ne']
    exact tsallisEntropy_eq_uniform_of_one_lt_iff hgt hν

private lemma isProbDist_quarter_three_quarters :
    IsProbDist ![(1 / 4 : ℝ), 3 / 4] ∧ ∀ i : Fin 2, 0 < ![(1 / 4 : ℝ), 3 / 4] i := by
  refine ⟨isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num⟩, fun i ↦ by fin_cases i <;> norm_num⟩

private lemma uniform_fin_two_eq :
    (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  ext _; norm_num

/-- Counterexample to uniform maximality for $q = -1$: for any $k > 0$, `![1 / 4, 3 / 4]` on
`Fin 2` is a strictly positive probability distribution whose $S_{-1}$ entropy ($13k/6$) strictly
exceeds the uniform value ($3k/2$). -/
theorem tsallisKEntropy_neg_one_nonuniform_fin_two_gt {k : ℝ} (hk : 0 < k) :
    IsProbDist ![(1 / 4 : ℝ), 3 / 4] ∧ (∀ i : Fin 2, 0 < ![(1 / 4 : ℝ), 3 / 4] i) ∧
      tsallisKEntropy k (-1) (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) <
        tsallisKEntropy k (-1) ![(1 / 4 : ℝ), 3 / 4] := by
  refine ⟨isProbDist_quarter_three_quarters.1, isProbDist_quarter_three_quarters.2, ?_⟩
  rw [uniform_fin_two_eq, tsallisKEntropy_def, tsallisKEntropy_def]
  exact mul_lt_mul_of_pos_left tsallisEntropy_neg_one_nonuniform_fin_two_gt hk

/-- Counterexample to uniform maximality for $q < 0$: for any $k > 0$ and $q < 0$,
`![1 / 4, 3 / 4]` on `Fin 2` is a strictly positive probability distribution strictly exceeding
the uniform $S_q$ entropy. -/
theorem tsallisKEntropy_nonuniform_fin_two_gt_of_neg {k q : ℝ} (hk : 0 < k) (hq : q < 0) :
    IsProbDist ![(1 / 4 : ℝ), 3 / 4] ∧ (∀ i : Fin 2, 0 < ![(1 / 4 : ℝ), 3 / 4] i) ∧
      tsallisKEntropy k q (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) <
        tsallisKEntropy k q ![(1 / 4 : ℝ), 3 / 4] := by
  obtain ⟨hν, hpos⟩ := isProbDist_quarter_three_quarters
  refine ⟨hν, hpos, ?_⟩
  rw [tsallisKEntropy_uniform_of_ne_one k (by linarith), tsallisKEntropy_def,
    one_sub_div_sub_one (by linarith)]
  refine mul_lt_mul_of_pos_left (lt_of_le_of_ne (le_tsallisEntropy_of_neg hq hν hpos) ?_) hk
  intro heq
  have h0 := (tsallisEntropy_eq_uniform_of_neg_iff hq hν hpos).mp heq.symm 0
  norm_num at h0

/-- Nonadditivity of $S_q$ on independent product distributions (Eq. (7), `main.tex:138–141`):
for $k \ne 0$, $S_q(\mu \otimes \nu) = S_q(\mu) + S_q(\nu) + \frac{1 - q}{k} S_q(\mu) S_q(\nu)$.
-/
theorem tsallisKEntropy_nonadditive [Fintype X] [Fintype Y] {k : ℝ} (hk : k ≠ 0) (q : ℝ)
    {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tsallisKEntropy k q (fun p : X × Y ↦ μ p.1 * ν p.2) =
      tsallisKEntropy k q μ + tsallisKEntropy k q ν +
        (1 - q) / k * tsallisKEntropy k q μ * tsallisKEntropy k q ν := by
  rw [tsallisKEntropy_def, tsallisKEntropy_def, tsallisKEntropy_def,
    tsallisEntropy_nonadditive q hμ hν]
  have hcross : (1 - q) / k * (k * tsallisEntropy q μ) * (k * tsallisEntropy q ν) =
      k * ((1 - q) * tsallisEntropy q μ * tsallisEntropy q ν) := by
    calc (1 - q) / k * (k * tsallisEntropy q μ) * (k * tsallisEntropy q ν)
        = ((1 - q) / k * k) * (tsallisEntropy q μ * (k * tsallisEntropy q ν)) := by ring
      _ = (1 - q) * (tsallisEntropy q μ * (k * tsallisEntropy q ν)) := by rw [div_mul_cancel₀ _ hk]
      _ = k * ((1 - q) * tsallisEntropy q μ * tsallisEntropy q ν) := by ring
  rw [hcross]
  ring

/-- Strict composability of $S_q$ (`main.tex:142`): for $k \ne 0$ and every $q \in \mathbb{R}$,
`tsallisKEntropy k q` is strictly composable with respect to the polynomial group composition law
$(x, y) \mapsto x + y + \frac{1 - q}{k} x y$. -/
theorem tsallisKEntropy_strictlyComposable {k : ℝ} (hk : k ≠ 0) (q : ℝ) :
    IsStrictlyComposable (fun {n} ↦ tsallisKEntropy (X := Fin n) k q)
      (fun x y ↦ x + y + (1 - q) / k * x * y) := by
  rw [isStrictlyComposable_iff]
  intro m n p r hp hr
  have heq : prodDist p r =
      (fun ij : Fin m × Fin n ↦ p ij.1 * r ij.2) ∘ finProdFinEquiv.symm := by
    ext i
    simp [prodDist_apply]
  have hcomp : tsallisKEntropy k q (prodDist p r) =
      tsallisKEntropy k q (fun ij : Fin m × Fin n ↦ p ij.1 * r ij.2) := by
    rw [heq, tsallisKEntropy_def, tsallisKEntropy_def,
      tsallisEntropy_comp_equiv q finProdFinEquiv.symm (fun ij : Fin m × Fin n ↦ p ij.1 * r ij.2)]
  rw [hcomp]
  exact tsallisKEntropy_nonadditive hk q hp hr

/-- Boltzmann–Gibbs limit $S_q(\nu) \to S_{BG}(\nu)$ as $q \to 1$ for every finite probability
distribution $\nu$. -/
theorem tendsto_tsallisKEntropy_one [Fintype X] (k : ℝ) {ν : X → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun q : ℝ ↦ tsallisKEntropy k q ν) (𝓝 1) (𝓝 (bgEntropy k ν)) := by
  simp_rw [tsallisKEntropy_def, bgEntropy_def]
  exact tendsto_const_nhds.mul (tendsto_tsallisEntropy_one hν)

/-- Continuity of $q \mapsto S_q(\nu)$ at $q = 1$ for every finite probability distribution $\nu$.
-/
theorem continuousAt_tsallisKEntropy_one [Fintype X] (k : ℝ) {ν : X → ℝ} (hν : IsProbDist ν) :
    ContinuousAt (fun q : ℝ ↦ tsallisKEntropy k q ν) 1 := by
  rw [ContinuousAt, tsallisKEntropy_one]; exact tendsto_tsallisKEntropy_one k hν

end TsallisSection

/-! ### 4. Generalized $S_\delta$ and $S_{q,\delta}$ entropies and uniform maximality -/

section DeltaAndQDeltaSection

variable {X : Type*}

/-- Uniform evaluation $S_\delta(\{1/|X|\}) = k (\ln |X|)^\delta$ on a nonempty finite set. -/
theorem deltaKEntropy_uniform [Fintype X] [Nonempty X] (k δ : ℝ) :
    deltaKEntropy k δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      k * (Real.log (Fintype.card X)) ^ δ := by
  rw [deltaKEntropy_def, tsallisDeltaEntropy_uniform]

/-- Boltzmann–Gibbs limit $S_\delta(\nu) \to S_{BG}(\nu)$ as $\delta \to 1$ for every
$\nu : X \to \mathbb{R}$. -/
theorem tendsto_deltaKEntropy_one [Fintype X] (k : ℝ) (ν : X → ℝ) :
    Tendsto (fun δ : ℝ ↦ deltaKEntropy k δ ν) (𝓝 1) (𝓝 (bgEntropy k ν)) := by
  simp_rw [deltaKEntropy_def, bgEntropy_def]
  exact tendsto_const_nhds.mul (tendsto_tsallisDeltaEntropy_one ν)

/-- Continuity of $\delta \mapsto S_\delta(\nu)$ at $\delta = 1$ for every $\nu : X \to \mathbb{R}$.
-/
theorem continuousAt_deltaKEntropy_one [Fintype X] (k : ℝ) (ν : X → ℝ) :
    ContinuousAt (fun δ : ℝ ↦ deltaKEntropy k δ ν) 1 := by
  rw [ContinuousAt, deltaKEntropy_one]; exact tendsto_deltaKEntropy_one k ν

/-- Stretched-exponential phase-space extensivity witness from the Abstract: on
$W(N) = 2^{N^m}$ states ($m, N \ge 1$) at $\delta = 1/m$,
$S_{1/m}(u_{\mathrm{Fin}\,(2^{N^m})}) = k N (\ln 2)^{1/m}$. -/
theorem deltaKEntropy_uniform_fin_two_pow_pow (k : ℝ) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    deltaKEntropy k (1 / (m : ℝ))
        (fun _ : Fin (2 ^ (N ^ m)) ↦ (Fintype.card (Fin (2 ^ (N ^ m))) : ℝ)⁻¹) =
      k * (N : ℝ) * (Real.log 2) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have _ : Nonempty (Fin (2 ^ (N ^ m))) := ⟨⟨0, pow_pos (by norm_num) (N ^ m)⟩⟩
  rw [deltaKEntropy_uniform, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Nat.cast_pow]
  have hpow : ((N : ℝ) ^ m * Real.log 2) ^ (1 / (m : ℝ)) =
      (N : ℝ) * (Real.log 2) ^ (1 / (m : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg hN_pos.le m) (Real.log_nonneg (by norm_num)),
      ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  rw [hpow]; ring

/-- Abstract asymptotic stretched-exponential extensivity law: if $W(N) \ge 1$ satisfies
$W(N) / \nu^{N^\gamma} \to c > 0$ with $\nu > 1$ and $\gamma > 0$, then
$S_{1/\gamma}(u_{\mathrm{Fin}\,(W(N))}) / N \to k (\ln \nu)^{1/\gamma}$. -/
theorem deltaKEntropy_uniform_tendsto_of_asymptotic (k : ℝ) {W : ℕ → ℕ} (hW : ∀ N, 1 ≤ W N)
    {ν γ c : ℝ} (hν : 1 < ν) (hγ : 0 < γ) (hc : 0 < c)
    (hlim : Tendsto (fun N : ℕ ↦ (W N : ℝ) / ν ^ ((N : ℝ) ^ γ)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦
        deltaKEntropy k (1 / γ)
          (fun _ : Fin (W N) ↦ (Fintype.card (Fin (W N)) : ℝ)⁻¹) / (N : ℝ))
      atTop (𝓝 (k * (Real.log ν) ^ (1 / γ))) := by
  have hν0 : 0 < ν := by linarith
  have hev : ∀ᶠ N : ℕ in atTop,
      deltaKEntropy k (1 / γ)
          (fun _ : Fin (W N) ↦ (Fintype.card (Fin (W N)) : ℝ)⁻¹) / (N : ℝ) =
        k * ((Real.log ((W N : ℝ) / ν ^ ((N : ℝ) ^ γ)) / (N : ℝ) ^ γ +
          Real.log ν) ^ (1 / γ)) := by
    filter_upwards [eventually_ge_atTop 1, hlim (Ioi_mem_nhds hc)] with N hN hqpos
    have _ : Nonempty (Fin (W N)) := ⟨⟨0, hW N⟩⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNγ_pos : (0 : ℝ) < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hNpos γ
    have hνpow_pos : (0 : ℝ) < ν ^ ((N : ℝ) ^ γ) := Real.rpow_pos_of_pos hν0 _
    have hW_eq : (W N : ℝ) = ((W N : ℝ) / ν ^ ((N : ℝ) ^ γ)) * ν ^ ((N : ℝ) ^ γ) :=
      (div_mul_cancel₀ _ hνpow_pos.ne').symm
    have hlogW_nonneg : 0 ≤ Real.log (W N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hW N)
    have hlog_eq : Real.log (W N : ℝ) / (N : ℝ) ^ γ =
        Real.log ((W N : ℝ) / ν ^ ((N : ℝ) ^ γ)) / (N : ℝ) ^ γ + Real.log ν := by
      have hmul_log : Real.log (W N : ℝ) =
          Real.log ((W N : ℝ) / ν ^ ((N : ℝ) ^ γ)) + Real.log (ν ^ ((N : ℝ) ^ γ)) := by
        conv_lhs => rw [hW_eq]
        exact Real.log_mul (ne_of_gt hqpos) hνpow_pos.ne'
      rw [hmul_log, Real.log_rpow hν0 ((N : ℝ) ^ γ), add_div, mul_div_cancel_left₀ _ hNγ_pos.ne']
    have hrpow : (Real.log (W N : ℝ)) ^ (1 / γ) / (N : ℝ) =
        (Real.log (W N : ℝ) / (N : ℝ) ^ γ) ^ (1 / γ) := by
      rw [Real.div_rpow hlogW_nonneg hNγ_pos.le, ← Real.rpow_mul hNpos.le,
        mul_one_div_cancel hγ.ne', Real.rpow_one]
    rw [deltaKEntropy_uniform, Fintype.card_fin, mul_div_assoc, hrpow, hlog_eq]
  refine Filter.Tendsto.congr' (Filter.Eventually.mono hev fun _ h ↦ h.symm) ?_
  have hlog :
      Tendsto (fun N : ℕ ↦ Real.log ((W N : ℝ) / ν ^ ((N : ℝ) ^ γ))) atTop (𝓝 (Real.log c)) :=
    hlim.log hc.ne'
  have hNγ_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hdiv :
      Tendsto (fun N : ℕ ↦ Real.log ((W N : ℝ) / ν ^ ((N : ℝ) ^ γ)) / (N : ℝ) ^ γ)
        atTop (𝓝 0) :=
    hlog.div_atTop hNγ_atTop
  have hsum :
      Tendsto (fun N : ℕ ↦ Real.log ((W N : ℝ) / ν ^ ((N : ℝ) ^ γ)) / (N : ℝ) ^ γ + Real.log ν)
        atTop (𝓝 (Real.log ν)) := by
    simpa using hdiv.add tendsto_const_nhds
  have hlogν_ne : Real.log ν ≠ 0 := (Real.log_pos hν).ne'
  exact tendsto_const_nhds.mul (hsum.rpow_const (Or.inl hlogν_ne))

/-- Unified $q$-logarithmic representation
$S_{q,\delta}(\nu) = k \sum_{x \in X} \nu(x) (\ln_q(1/\nu(x)))^\delta$ for every finite
probability distribution $\nu$ and all $q, \delta \in \mathbb{R}$. -/
theorem qDeltaKEntropy_eq_sum_qLog [Fintype X] (k q δ : ℝ) {ν : X → ℝ} (hν : IsProbDist ν) :
    qDeltaKEntropy k q δ ν =
      k * ∑ x : X, ν x * ((qLog q (ENNReal.ofReal (ν x))⁻¹).toReal) ^ δ := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [qDeltaKEntropy_one_mid, deltaKEntropy_def, tsallisDeltaEntropy_def]
    refine congrArg (k * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0]
    · rw [qLog_one, ← ENNReal.ofReal_inv_of_pos hxpos, ← one_div,
        ENNReal.log_ofReal_of_pos (one_div_pos.mpr hxpos), EReal.toReal_coe]
  · rw [qDeltaKEntropy_of_ne_one k hq1]
    refine congrArg (k * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0]
    · rw [← ENNReal.ofReal_inv_of_pos hxpos, ← one_div,
        qLog_ofReal_of_pos hq1 (one_div_pos.mpr hxpos), EReal.toReal_coe]

/-- Uniform evaluation $S_{q,\delta}(\{1/|X|\}) = k (\ln_q |X|)^\delta$ for all
$q, \delta \in \mathbb{R}$. -/
theorem qDeltaKEntropy_uniform [Fintype X] [Nonempty X] (k q δ : ℝ) :
    qDeltaKEntropy k q δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      k * ((qLog q (Fintype.card X : ℝ≥0∞)).toReal) ^ δ := by
  rw [qDeltaKEntropy_def, tsallisQDeltaEntropy_uniform]

/-- Limit $S_{q,\delta}(\nu) \to S_\delta(\nu)$ as $q \to 1$ for $\delta > 0$ and every finite
probability distribution $\nu$. -/
theorem tendsto_qDeltaKEntropy_one_left [Fintype X] (k : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun q : ℝ ↦ qDeltaKEntropy k q δ ν) (𝓝 1) (𝓝 (deltaKEntropy k δ ν)) := by
  simp_rw [qDeltaKEntropy_def, deltaKEntropy_def]
  exact tendsto_const_nhds.mul (tendsto_tsallisQDeltaEntropy_one_left hδ hν)

/-- Continuity of $q \mapsto S_{q,\delta}(\nu)$ at $q = 1$ for $\delta > 0$ and every finite
probability distribution $\nu$. -/
theorem continuousAt_qDeltaKEntropy_one_left [Fintype X] (k : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    ContinuousAt (fun q : ℝ ↦ qDeltaKEntropy k q δ ν) 1 := by
  rw [ContinuousAt, qDeltaKEntropy_one_mid]; exact tendsto_qDeltaKEntropy_one_left k hδ hν

/-- Repaired $S_\delta$ uniform maximality for $0 < \delta \le 1$: for $k > 0$ and
$0 < \delta \le 1$, $S_\delta(\nu) \le S_\delta(u_X)$ for every finite probability distribution
$\nu$. -/
theorem deltaKEntropy_le_uniform [Fintype X] {k δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    deltaKEntropy k δ ν ≤ deltaKEntropy k δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) :=
  mul_le_mul_of_nonneg_left (tsallisDeltaEntropy_le_uniform hδ0 hδ1 hν) hk.le

/-- Repaired $S_\delta$ uniform rigidity for $0 < \delta \le 1$: for $k > 0$ and
$0 < \delta \le 1$, $S_\delta(\nu) = S_\delta(u_X)$ if and only if $\nu$ is uniform. -/
theorem deltaKEntropy_eq_uniform_iff [Fintype X] {k δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {ν : X → ℝ} (hν : IsProbDist ν) :
    deltaKEntropy k δ ν = deltaKEntropy k δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  rw [deltaKEntropy_def, deltaKEntropy_def, mul_eq_mul_left_iff, or_iff_left hk.ne']
  exact tsallisDeltaEntropy_eq_uniform_iff hδ0 hδ1 hν

/-- Repaired $S_{q,\delta}$ uniform maximality for $q \ge 0$ and $0 < \delta \le 1$: for
$k > 0$, $q \ge 0$, and $0 < \delta \le 1$, $S_{q,\delta}(\nu) \le S_{q,\delta}(u_X)$. -/
theorem qDeltaKEntropy_le_uniform [Fintype X] {k q δ : ℝ} (hk : 0 < k) (hq : 0 ≤ q)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : X → ℝ} (hν : IsProbDist ν) :
    qDeltaKEntropy k q δ ν ≤ qDeltaKEntropy k q δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) :=
  mul_le_mul_of_nonneg_left (tsallisQDeltaEntropy_le_uniform hq hδ0 hδ1 hν) hk.le

/-- Repaired $S_{q,\delta}$ uniform rigidity for $q \ge 0$ and $0 < \delta \le 1$ away from
$(0, 1)$: for $k > 0$, $q \ge 0$, and $0 < \delta \le 1$ with $(q, \delta) \ne (0, 1)$,
$S_{q,\delta}(\nu) = S_{q,\delta}(u_X)$ if and only if $\nu$ is uniform. -/
theorem qDeltaKEntropy_eq_uniform_iff [Fintype X] {k q δ : ℝ} (hk : 0 < k) (hq : 0 ≤ q)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hqδ : 0 < q ∨ δ < 1) {ν : X → ℝ} (hν : IsProbDist ν) :
    qDeltaKEntropy k q δ ν = qDeltaKEntropy k q δ (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  rw [qDeltaKEntropy_def, qDeltaKEntropy_def, mul_eq_mul_left_iff, or_iff_left hk.ne']
  exact tsallisQDeltaEntropy_eq_uniform_iff hq hδ0 hδ1 hqδ hν

/-- Boundary characterization at $(q, \delta) = (0, 1)$: for $k > 0$,
$S_{0,1}(\nu) = S_{0,1}(u_X)$ if and only if $\nu$ has full support. -/
theorem qDeltaKEntropy_zero_one_eq_uniform_iff [Fintype X] {k : ℝ} (hk : 0 < k) {ν : X → ℝ}
    (hν : IsProbDist ν) :
    qDeltaKEntropy k 0 1 ν = qDeltaKEntropy k 0 1 (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, 0 < ν x := by
  rw [qDeltaKEntropy_def, qDeltaKEntropy_def, mul_eq_mul_left_iff, or_iff_left hk.ne']
  exact tsallisQDeltaEntropy_zero_one_eq_uniform_iff hν

/-- Counterexample to uniform maximality for $\delta = 2$: for any $k > 0$, `![1 / 4, 3 / 4]` on
`Fin 2` is a strictly positive probability distribution strictly exceeding the uniform $S_2$
entropy. -/
theorem deltaKEntropy_two_nonuniform_fin_two_gt {k : ℝ} (hk : 0 < k) :
    IsProbDist ![(1 / 4 : ℝ), 3 / 4] ∧ (∀ i : Fin 2, 0 < ![(1 / 4 : ℝ), 3 / 4] i) ∧
      deltaKEntropy k 2 (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) <
        deltaKEntropy k 2 ![(1 / 4 : ℝ), 3 / 4] := by
  refine ⟨isProbDist_quarter_three_quarters.1, isProbDist_quarter_three_quarters.2, ?_⟩
  rw [uniform_fin_two_eq, deltaKEntropy_def, deltaKEntropy_def]
  exact mul_lt_mul_of_pos_left tsallisDeltaEntropy_two_nonuniform_fin_two_gt hk

/-- Counterexample to uniform maximality for $\delta \ge 2$: for any $k > 0$ and $\delta \ge 2$,
`![1 / 4, 3 / 4]` on `Fin 2` is a strictly positive probability distribution strictly exceeding
the uniform $S_\delta$ entropy. -/
theorem deltaKEntropy_nonuniform_fin_two_gt_of_two_le {k δ : ℝ} (hk : 0 < k) (hδ : 2 ≤ δ) :
    IsProbDist ![(1 / 4 : ℝ), 3 / 4] ∧ (∀ i : Fin 2, 0 < ![(1 / 4 : ℝ), 3 / 4] i) ∧
      deltaKEntropy k δ (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) <
        deltaKEntropy k δ ![(1 / 4 : ℝ), 3 / 4] := by
  refine ⟨isProbDist_quarter_three_quarters.1, isProbDist_quarter_three_quarters.2, ?_⟩
  rw [uniform_fin_two_eq, deltaKEntropy_def, deltaKEntropy_def]
  exact mul_lt_mul_of_pos_left (tsallisDeltaEntropy_nonuniform_fin_two_gt_of_two_le hδ) hk

/-- Concavity failure for $\delta > 1$: for every $k > 0$ and $\delta > 1$, the single-letter
kernel $p \mapsto k p (\ln(1/p))^\delta$ is not concave on $[0, 1]$. -/
theorem not_concaveOn_deltaKTerm_of_one_lt {k δ : ℝ} (hk : 0 < k) (hδ : 1 < δ) :
    ¬ ConcaveOn ℝ (Set.Icc 0 1) (fun p : ℝ ↦ k * (p * (Real.log (1 / p)) ^ δ)) := by
  intro hconc
  have hscaled : ConcaveOn ℝ (Set.Icc 0 1) (fun p : ℝ ↦ p * (Real.log (1 / p)) ^ δ) := by
    have hsm := hconc.smul (inv_pos.mpr hk).le
    simpa only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] using hsm
  exact not_concaveOn_tsallisDeltaTerm_of_one_lt hδ hscaled

private lemma continuousOn_deltaKEntropy_finThree {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun t : ℝ ↦ deltaKEntropy 1 δ ![t, t, 1 - 2 * t]) (Set.Icc 0 (1 / 3)) := by
  have h1 : ContinuousOn (fun p : ℝ ↦ p * (Real.log (1 / p)) ^ δ) (Set.Ici 0) := by
    intro p hp
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · have hlim : Tendsto (fun x : ℝ ↦ x * (Real.log (1 / x)) ^ δ) (𝓝[>] 0) (𝓝 0) := by
        have h1' : Tendsto (fun u : ℝ ↦ (Real.log u) ^ δ * u⁻¹) atTop (𝓝 0) := by
          have hrpow : (Real.log =o[atTop] fun u : ℝ ↦ u ^ (1 / δ)) :=
            isLittleO_log_rpow_atTop (one_div_pos.mpr hδ)
          have hlt : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 / δ)) atTop (𝓝 0) :=
            hrpow.tendsto_div_nhds_zero
          have hpow_lim :
              Tendsto (fun u : ℝ ↦ (Real.log u / u ^ (1 / δ)) ^ δ) atTop (𝓝 0) := by
            simpa [Real.zero_rpow hδ.ne'] using hlt.rpow_const (Or.inr hδ.le)
          have hev : (fun u : ℝ ↦ (Real.log u) ^ δ * u⁻¹) =ᶠ[atTop]
              fun u : ℝ ↦ (Real.log u / u ^ (1 / δ)) ^ δ := by
            filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
            have hu_pos : 0 < u := by linarith
            have hupow_pos : 0 < u ^ (1 / δ) := Real.rpow_pos_of_pos hu_pos _
            rw [Real.div_rpow (Real.log_nonneg hu.le) hupow_pos.le,
              ← Real.rpow_mul hu_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one,
              div_eq_mul_inv]
          exact Tendsto.congr' hev.symm hpow_lim
        have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
        have hcomp := h1'.comp hinv
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _
        dsimp only [Function.comp_def]
        rw [one_div, inv_inv, mul_comm]
      have hval : (0 : ℝ) * (Real.log (1 / 0)) ^ δ = 0 := by simp
      have hwithin : ContinuousWithinAt (fun x : ℝ ↦ x * (Real.log (1 / x)) ^ δ) (Set.Ioi 0) 0 := by
        simpa [ContinuousWithinAt, hval] using hlim
      have heq : (Set.Ici (0 : ℝ)) = insert 0 (Set.Ioi 0) := by
        ext x; simp [le_iff_eq_or_lt, eq_comm]
      rw [heq, continuousWithinAt_insert]
      exact hwithin
    · have hcont_log : ContinuousAt (fun x : ℝ ↦ Real.log (1 / x)) p :=
        ((continuousAt_const.div continuousAt_id hp_pos.ne').log (one_div_pos.mpr hp_pos).ne')
      exact (continuousAt_id.mul (hcont_log.rpow_const (Or.inr hδ.le))).continuousWithinAt
  have hsum : ContinuousOn (fun t : ℝ ↦
      t * (Real.log (1 / t)) ^ δ + t * (Real.log (1 / t)) ^ δ +
        (1 - 2 * t) * (Real.log (1 / (1 - 2 * t))) ^ δ) (Set.Icc 0 (1 / 3)) := by
    have hcomp1 : ContinuousOn (fun t : ℝ ↦ t * (Real.log (1 / t)) ^ δ) (Set.Icc 0 (1 / 3)) :=
      h1.comp continuousOn_id fun t ht ↦ ht.1
    have hcomp2 : ContinuousOn
        (fun t : ℝ ↦ (1 - 2 * t) * (Real.log (1 / (1 - 2 * t))) ^ δ) (Set.Icc 0 (1 / 3)) := by
      refine h1.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn ?_
      intro t ht
      change (0 : ℝ) ≤ 1 - 2 * t
      have ht2 : t ≤ (1 : ℝ) / 3 := ht.2
      linarith
    exact (hcomp1.add hcomp1).add hcomp2
  refine hsum.congr fun t _ ↦ ?_
  simp only [deltaKEntropy_one_left, tsallisDeltaEntropy_def, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, add_assoc]

private lemma deltaKEntropy_fin_three_uniform {δ : ℝ} :
    deltaKEntropy 1 δ ![(1 / 3 : ℝ), 1 / 3, 1 / 3] = (Real.log 3) ^ δ := by
  have hunif : ![(1 / 3 : ℝ), 1 / 3, 1 / 3] =
      fun _ : Fin 3 ↦ (Fintype.card (Fin 3) : ℝ)⁻¹ := by
    ext i; fin_cases i <;> norm_num
  rw [hunif, deltaKEntropy_uniform, Fintype.card_fin]
  simp

private lemma deltaKEntropy_fin_three_zero {δ : ℝ} (hδ : 0 < δ) :
    deltaKEntropy 1 δ ![(0 : ℝ), 0, 1] = 0 := by
  simp [deltaKEntropy_one_left, tsallisDeltaEntropy_def, Fin.sum_univ_three,
    Real.zero_rpow hδ.ne']

private lemma exists_finThree_eq_finTwo {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 3 ∧
      deltaKEntropy 1 δ ![t, t, 1 - 2 * t] = (Real.log 2) ^ δ := by
  have hle : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h0vec : ![((0 : ℝ)), 0, 1 - 2 * (0 : ℝ)] = ![(0 : ℝ), 0, 1] := by
    ext i; fin_cases i <;> norm_num
  have h13vec : ![((1 / 3 : ℝ)), 1 / 3, 1 - 2 * (1 / 3)] = ![(1 / 3 : ℝ), 1 / 3, 1 / 3] := by
    ext i; fin_cases i <;> norm_num
  have hlow : deltaKEntropy 1 δ ![((0 : ℝ)), 0, 1 - 2 * (0 : ℝ)] < (Real.log 2) ^ δ := by
    rw [h0vec, deltaKEntropy_fin_three_zero hδ]
    exact Real.rpow_pos_of_pos hlog2_pos δ
  have hhigh : (Real.log 2) ^ δ < deltaKEntropy 1 δ ![((1 / 3 : ℝ)), 1 / 3, 1 - 2 * (1 / 3)] := by
    rw [h13vec, deltaKEntropy_fin_three_uniform]
    exact Real.rpow_lt_rpow hlog2_pos.le hlog2_lt_log3 hδ
  have hmem : (Real.log 2) ^ δ ∈ Set.Icc
      (deltaKEntropy 1 δ ![((0 : ℝ)), 0, 1 - 2 * (0 : ℝ)])
      (deltaKEntropy 1 δ ![((1 / 3 : ℝ)), 1 / 3, 1 - 2 * (1 / 3)]) := ⟨hlow.le, hhigh.le⟩
  obtain ⟨t, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc hle (continuousOn_deltaKEntropy_finThree hδ) hmem
  dsimp only at ht_eq
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h0 ↦ by
    rw [← h0, h0vec, deltaKEntropy_fin_three_zero hδ] at ht_eq
    linarith [Real.rpow_pos_of_pos hlog2_pos δ]
  have ht_lt : t < 1 / 3 := lt_of_le_of_ne ht_mem.2 fun h13 ↦ by
    rw [h13] at ht_eq
    linarith [hhigh]
  exact ⟨t, ht_pos, ht_lt, ht_eq⟩

private lemma deriv_deltaCompose {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (Real.log 2 + x ^ δ⁻¹) ^ δ)
      ((1 + Real.log 2 * u ^ (-δ⁻¹)) ^ (δ - 1)) u := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have huδinv : 0 < u ^ δ⁻¹ := Real.rpow_pos_of_pos hu _
  have hbase : 0 < Real.log 2 + u ^ δ⁻¹ := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ Real.log 2 + x ^ δ⁻¹) (δ⁻¹ * u ^ (δ⁻¹ - 1)) u :=
    ((hasDerivAt_const u (Real.log 2)).add
      (Real.hasDerivAt_rpow_const (p := δ⁻¹) (Or.inl hu.ne'))).congr_deriv (zero_add _)
  have houter := hinner.rpow_const (p := δ) (Or.inl hbase.ne')
  convert houter using 1
  have hid1 : Real.log 2 + u ^ δ⁻¹ = u ^ δ⁻¹ * (1 + Real.log 2 * u ^ (-δ⁻¹)) := by
    rw [Real.rpow_neg hu.le]
    have hne : u ^ δ⁻¹ ≠ 0 := huδinv.ne'
    field_simp [hne]
    ring
  have hexp : u ^ (δ⁻¹ - 1) * (u ^ δ⁻¹) ^ (δ - 1) = 1 := by
    rw [← Real.rpow_mul hu.le]
    have hsum : (δ⁻¹ - 1) + δ⁻¹ * (δ - 1) = 0 := by
      field_simp [hδ.ne']
      ring
    rw [← Real.rpow_add hu, hsum, Real.rpow_zero]
  have hmul : (δ⁻¹ * u ^ (δ⁻¹ - 1)) * δ * (Real.log 2 + u ^ δ⁻¹) ^ (δ - 1) =
      (u ^ (δ⁻¹ - 1) * (u ^ δ⁻¹) ^ (δ - 1)) * (1 + Real.log 2 * u ^ (-δ⁻¹)) ^ (δ - 1) := by
    rw [hid1, Real.mul_rpow huδinv.le (by positivity)]
    have hδinv : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
    calc
      δ⁻¹ * u ^ (δ⁻¹ - 1) * δ * ((u ^ δ⁻¹) ^ (δ - 1) * (1 + Real.log 2 * u ^ (-δ⁻¹)) ^ (δ - 1))
          = (δ⁻¹ * δ) * (u ^ (δ⁻¹ - 1) * (u ^ δ⁻¹) ^ (δ - 1)) *
              (1 + Real.log 2 * u ^ (-δ⁻¹)) ^ (δ - 1) := by ring
      _ = (u ^ (δ⁻¹ - 1) * (u ^ δ⁻¹) ^ (δ - 1)) * (1 + Real.log 2 * u ^ (-δ⁻¹)) ^ (δ - 1) := by
          rw [hδinv, one_mul]
  rw [hmul, hexp, one_mul]

private lemma strictConcaveOn_deltaCompose_of_one_lt {δ : ℝ} (hδ : 1 < δ) :
    StrictConcaveOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ (Real.log 2 + u ^ δ⁻¹) ^ δ) := by
  have hδ0 : 0 < δ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : ContinuousOn (fun u : ℝ ↦ (Real.log 2 + u ^ δ⁻¹) ^ δ) (Set.Ioi 0) := fun u hu ↦
    (((continuousAt_const.add
      (Real.continuousAt_rpow_const u δ⁻¹ (Or.inl (Set.mem_Ioi.mp hu).ne'))).rpow_const
        (Or.inr hδ0.le))).continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ)) hcont ?_
  rw [interior_Ioi]
  intro u hu v hv huv
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  have hv_pos : 0 < v := Set.mem_Ioi.mp hv
  rw [(deriv_deltaCompose hδ0 hu_pos).deriv, (deriv_deltaCompose hδ0 hv_pos).deriv]
  have hneg : -δ⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hδ0)
  have hanti : v ^ (-δ⁻¹) < u ^ (-δ⁻¹) :=
    Real.strictAntiOn_rpow_Ioi_of_exponent_neg hneg hu hv huv
  have hbase_lt : 1 + Real.log 2 * v ^ (-δ⁻¹) < 1 + Real.log 2 * u ^ (-δ⁻¹) := by
    nlinarith
  have hbase_pos : 0 ≤ 1 + Real.log 2 * v ^ (-δ⁻¹) := by
    have : 0 ≤ v ^ (-δ⁻¹) := Real.rpow_nonneg hv_pos.le _
    positivity
  exact Real.rpow_lt_rpow hbase_pos hbase_lt (sub_pos.mpr hδ)

private lemma strictConvexOn_deltaCompose_of_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ (Real.log 2 + u ^ δ⁻¹) ^ δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : ContinuousOn (fun u : ℝ ↦ (Real.log 2 + u ^ δ⁻¹) ^ δ) (Set.Ioi 0) := fun u hu ↦
    (((continuousAt_const.add
      (Real.continuousAt_rpow_const u δ⁻¹ (Or.inl (Set.mem_Ioi.mp hu).ne'))).rpow_const
        (Or.inr hδ0.le))).continuousWithinAt
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (0 : ℝ)) hcont ?_
  rw [interior_Ioi]
  intro u hu v hv huv
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  have hv_pos : 0 < v := Set.mem_Ioi.mp hv
  rw [(deriv_deltaCompose hδ0 hu_pos).deriv, (deriv_deltaCompose hδ0 hv_pos).deriv]
  have hneg : -δ⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hδ0)
  have hanti : v ^ (-δ⁻¹) < u ^ (-δ⁻¹) :=
    Real.strictAntiOn_rpow_Ioi_of_exponent_neg hneg hu hv huv
  have hbase_lt : 1 + Real.log 2 * v ^ (-δ⁻¹) < 1 + Real.log 2 * u ^ (-δ⁻¹) := by
    nlinarith
  have hbase_pos : 0 < 1 + Real.log 2 * v ^ (-δ⁻¹) := by
    have : 0 ≤ v ^ (-δ⁻¹) := Real.rpow_nonneg hv_pos.le _
    positivity
  have hsub_neg : δ - 1 < 0 := sub_neg.mpr hδ1
  exact Real.rpow_lt_rpow_of_neg hbase_pos hbase_lt hsub_neg

/-- Non-composability of $S_\delta$ (`main.tex:154`): for every $k \ne 0$ and $\delta > 0$ with
$\delta \ne 1$, there is no binary composition law $\Phi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
making `deltaKEntropy k δ` strictly composable. -/
theorem not_strictlyComposable_deltaKEntropy {k δ : ℝ} (hk : k ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ ≠ 1) :
    ¬ ∃ Φ : ℝ → ℝ → ℝ, IsStrictlyComposable (fun {n} ↦ deltaKEntropy (X := Fin n) k δ) Φ := by
  rintro ⟨Φ, hΦ⟩
  rw [isStrictlyComposable_iff] at hΦ
  obtain ⟨t, ht0, ht13, ht_eq⟩ := exists_finThree_eq_finTwo hδ0
  let p : Fin 3 → ℝ := ![t, t, 1 - 2 * t]
  let u2 : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hp_pos : ∀ i : Fin 3, 0 < p i := fun i ↦ by fin_cases i <;> dsimp [p] <;> linarith
  have hp_lt_one : ∀ i : Fin 3, p i < 1 := fun i ↦ by fin_cases i <;> dsimp [p] <;> linarith
  have hp_prob : IsProbDist p := by
    refine isProbDist_iff.mpr ⟨fun i ↦ (hp_pos i).le, ?_⟩
    simp [p, Fin.sum_univ_three]; ring
  have hu2_prob : IsProbDist u2 := by
    refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, ?_⟩
    simp [u2]
  have hu2_val : deltaKEntropy 1 δ u2 = (Real.log 2) ^ δ := by
    have hu2_unif : u2 = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
      ext _; norm_num [u2]
    rw [hu2_unif, deltaKEntropy_uniform, Fintype.card_fin]
    simp
  have hcomp_eq : deltaKEntropy k δ p = deltaKEntropy k δ u2 := by
    rw [deltaKEntropy_def, deltaKEntropy_def, ← deltaKEntropy_one_left δ p,
      ← deltaKEntropy_one_left δ u2, ht_eq, hu2_val]
  have hprod_eq : deltaKEntropy k δ (prodDist p u2) = deltaKEntropy k δ (prodDist u2 u2) := by
    rw [hΦ hp_prob hu2_prob, hΦ hu2_prob hu2_prob, hcomp_eq]
  have hprod_one_eq : deltaKEntropy 1 δ (prodDist p u2) = deltaKEntropy 1 δ (prodDist u2 u2) := by
    rw [deltaKEntropy_def, deltaKEntropy_def] at hprod_eq
    have hmul := mul_left_cancel₀ hk hprod_eq
    simpa [deltaKEntropy_one_left] using hmul
  have hsum_lhs : deltaKEntropy 1 δ (prodDist p u2) =
      ∑ i : Fin 3, p i * (Real.log 2 + Real.log (1 / p i)) ^ δ := by
    rw [deltaKEntropy_one_left, tsallisDeltaEntropy_def,
      ← Equiv.sum_comp finProdFinEquiv
        (fun m ↦ prodDist p u2 m * (Real.log (1 / prodDist p u2 m)) ^ δ),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [prodDist_finProdFinEquiv, Fin.sum_univ_two, u2]
    have hprod_log : Real.log (1 / (p i * (1 / 2 : ℝ))) = Real.log 2 + Real.log (1 / p i) := by
      have hid : 1 / (p i * (1 / 2 : ℝ)) = 2 * (1 / p i) := by
        field_simp [(hp_pos i).ne']
      rw [hid, Real.log_mul (by norm_num) (one_div_pos.mpr (hp_pos i)).ne']
    rw [hprod_log]
    ring
  have hsum_rhs : deltaKEntropy 1 δ (prodDist u2 u2) = (Real.log 2 + Real.log 2) ^ δ := by
    have hunif4 : prodDist u2 u2 = fun _ : Fin (2 * 2) ↦ (Fintype.card (Fin (2 * 2)) : ℝ)⁻¹ := by
      simpa [u2, Fintype.card_fin] using prodDist_uniform 2 2
    rw [hunif4, deltaKEntropy_uniform, Fintype.card_fin]
    have h4 : Real.log ((2 * 2 : ℕ) : ℝ) = Real.log 2 + Real.log 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by norm_num)]
    rw [one_mul, h4]
  set f : ℝ → ℝ := fun u ↦ (Real.log 2 + u ^ δ⁻¹) ^ δ
  set x : Fin 3 → ℝ := fun i ↦ (Real.log (1 / p i)) ^ δ
  have hx_pos : ∀ i : Fin 3, x i ∈ Set.Ioi (0 : ℝ) := fun i ↦ by
    have hlog_pos : 0 < Real.log (1 / p i) :=
      Real.log_pos ((one_lt_div (hp_pos i)).mpr (hp_lt_one i))
    exact Real.rpow_pos_of_pos hlog_pos δ
  have hfx : ∀ i : Fin 3, f (x i) = (Real.log 2 + Real.log (1 / p i)) ^ δ := fun i ↦ by
    have hlog_pos : 0 < Real.log (1 / p i) :=
      Real.log_pos ((one_lt_div (hp_pos i)).mpr (hp_lt_one i))
    dsimp [f, x]
    rw [← Real.rpow_mul hlog_pos.le, mul_inv_cancel₀ hδ0.ne', Real.rpow_one]
  have havg : ∑ i : Fin 3, p i • x i = (Real.log 2) ^ δ := by
    simpa [smul_eq_mul, x, deltaKEntropy_one_left, tsallisDeltaEntropy_def] using ht_eq
  have havg_f : f (∑ i : Fin 3, p i • x i) = (Real.log 2 + Real.log 2) ^ δ := by
    rw [havg]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [f]
    rw [← Real.rpow_mul hlog2_pos.le, mul_inv_cancel₀ hδ0.ne', Real.rpow_one]
  have hsum_f : ∑ i : Fin 3, p i • f (x i) = f (∑ i : Fin 3, p i • x i) := by
    calc
      ∑ i : Fin 3, p i • f (x i) = ∑ i : Fin 3, p i * (Real.log 2 + Real.log (1 / p i)) ^ δ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_eq_mul, hfx i]
      _ = deltaKEntropy 1 δ (prodDist p u2) := hsum_lhs.symm
      _ = deltaKEntropy 1 δ (prodDist u2 u2) := hprod_one_eq
      _ = f (∑ i : Fin 3, p i • x i) := by rw [hsum_rhs, havg_f]
  have hx_ne : ∃ j ∈ (Finset.univ : Finset (Fin 3)),
      ∃ m ∈ (Finset.univ : Finset (Fin 3)), x j ≠ x m := by
    refine ⟨0, Finset.mem_univ 0, 2, Finset.mem_univ 2, fun heq ↦ ?_⟩
    have hlog0 : 0 ≤ Real.log (1 / p 0) :=
      (Real.log_pos ((one_lt_div (hp_pos 0)).mpr (hp_lt_one 0))).le
    have hlog2' : 0 ≤ Real.log (1 / p 2) :=
      (Real.log_pos ((one_lt_div (hp_pos 2)).mpr (hp_lt_one 2))).le
    have hinv_eq : Real.log (1 / p 0) = Real.log (1 / p 2) := by
      have hr : (Real.log (1 / p 0) ^ δ) ^ δ⁻¹ = (Real.log (1 / p 2) ^ δ) ^ δ⁻¹ :=
        congrArg (· ^ δ⁻¹) heq
      rwa [← Real.rpow_mul hlog0, ← Real.rpow_mul hlog2', mul_inv_cancel₀ hδ0.ne',
        Real.rpow_one, Real.rpow_one] at hr
    have hp02 : 1 / p 0 = 1 / p 2 :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (one_div_pos.mpr (hp_pos 0)))
        (Set.mem_Ioi.mpr (one_div_pos.mpr (hp_pos 2))) hinv_eq
    have hp_eq : p 0 = p 2 := by
      rw [one_div, one_div] at hp02
      exact inv_injective hp02
    dsimp [p] at hp_eq
    linarith
  rcases lt_or_gt_of_ne hδ1 with hδ_lt | hδ_gt
  · have hstrict := (strictConvexOn_deltaCompose_of_lt_one hδ0 hδ_lt).map_sum_lt
      (fun i _ ↦ hp_pos i) hp_prob.sum_eq_one (fun i _ ↦ hx_pos i) hx_ne
    linarith
  · have hstrict := (strictConcaveOn_deltaCompose_of_one_lt hδ_gt).lt_map_sum
      (fun i _ ↦ hp_pos i) hp_prob.sum_eq_one (fun i _ ↦ hx_pos i) hx_ne
    linarith

end DeltaAndQDeltaSection

/-! ### 5. Classical $q$-product and nontrivial `Fin 2 × Fin 2` joint witness -/

section QProductAndWitness

private lemma coe_one_sub_mul_sum_qLog_of_one_lt {q : ℝ} (hq : 1 < q) (x y : ℝ≥0∞)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    1 + ((1 - q : ℝ) : EReal) * (qLog q x + qLog q y) =
      ((x ^ (1 - q) + y ^ (1 - q) : ℝ≥0∞) : EReal) - 1 := by
  have hlt : 1 - q < 0 := sub_neg.mpr hq
  have hxtop : x ^ (1 - q) ≠ ⊤ := by
    rw [ne_eq, ENNReal.rpow_eq_top_iff]
    rintro (⟨h0, _⟩ | ⟨_, hpos'⟩)
    · exact hx h0
    · linarith
  have hytop : y ^ (1 - q) ≠ ⊤ := by
    rw [ne_eq, ENNReal.rpow_eq_top_iff]
    rintro (⟨h0, _⟩ | ⟨_, hpos'⟩)
    · exact hy h0
    · linarith
  have hlog_fin : ∀ z : ℝ≥0∞, z ≠ 0 → qLog q z ≠ ⊥ ∧ qLog q z ≠ ⊤ := fun z hz ↦ by
    have hzle : qLog q z ∈ Set.Iic (((q - 1)⁻¹ : ℝ) : EReal) := by
      rw [← range_qLog_eq_Iic hq]; exact ⟨z, rfl⟩
    have hzlt : ⊥ < qLog q z := by
      rw [← qLog_zero_of_one_lt hq]; exact qLog_strictMono q (pos_iff_ne_zero.mpr hz)
    exact ⟨hzlt.ne', ne_top_of_le_ne_top (EReal.coe_ne_top _) hzle⟩
  have hlog_x := hlog_fin x hx
  have hlog_y := hlog_fin y hy
  set rx : ℝ := (qLog q x).toReal
  set ry : ℝ := (qLog q y).toReal
  have hcoe_x : (rx : EReal) = qLog q x := EReal.coe_toReal hlog_x.2 hlog_x.1
  have hcoe_y : (ry : EReal) = qLog q y := EReal.coe_toReal hlog_y.2 hlog_y.1
  have hr_eq : ∀ z : ℝ≥0∞, z ^ (1 - q) ≠ ⊤ →
      (((qLog q z).toReal : ℝ) : EReal) = qLog q z →
      1 + (1 - q) * (qLog q z).toReal = (z ^ (1 - q)).toReal := fun z hztop hcz ↦ by
    have hmul : ((1 - q : ℝ) : EReal) * qLog q z = ((z ^ (1 - q) : ℝ≥0∞) : EReal) - 1 := by
      rw [qLog_of_ne_one hq.ne', EReal.mul_div_cancel (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (EReal.coe_ne_zero.mpr hlt.ne)]
    rw [← hcz, ← EReal.coe_mul] at hmul
    have hadd : ((1 + (1 - q) * (qLog q z).toReal : ℝ) : EReal) =
        ((z ^ (1 - q) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_add, EReal.coe_one, hmul, add_comm, ← EReal.coe_one, EReal.sub_add_cancel]
    rw [← EReal.coe_ennreal_toReal hztop, EReal.coe_eq_coe_iff] at hadd
    exact hadd
  have hxreal := hr_eq x hxtop hcoe_x
  have hyreal := hr_eq y hytop hcoe_y
  rw [← hcoe_x, ← hcoe_y, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add]
  have hsum_top : x ^ (1 - q) + y ^ (1 - q) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hxtop, hytop⟩
  rw [← EReal.coe_ennreal_toReal hsum_top, ENNReal.toReal_add hxtop hytop, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff]
  linarith

/-- Classical $q$-product explicit bracket formula for $q > 1$ (`main.tex:165`) under the
$\mathrm{range}(\ln_q)$ membership guard $\ln_q x + \ln_q y \in \mathrm{range}(\ln_q)$. -/
theorem qProd_of_one_lt_of_mem_range {q : ℝ} (hq : 1 < q) {x y : ℝ≥0∞}
    (h : qLog q x + qLog q y ∈ Set.range (qLog q)) :
    qProd q x y = (x ^ (1 - q) + y ^ (1 - q) - 1) ^ (1 - q)⁻¹ := by
  have hmem : qProd q x y = qExp q (qLog q x + qLog q y) := by
    rw [qProd_def]; split_ifs; rfl
  rw [hmem, qExp_of_ne_one hq.ne']
  have hlt : 1 - q < 0 := sub_neg.mpr hq
  rcases eq_or_ne x 0 with rfl | hx
  · rw [qLog_zero_of_one_lt hq, EReal.bot_add, EReal.mul_bot_of_neg (EReal.coe_neg'.mpr hlt),
      ← EReal.coe_one, EReal.coe_add_top, EReal.toENNReal_top,
      ENNReal.top_rpow_of_neg (inv_neg''.mpr hlt), ENNReal.zero_rpow_of_neg hlt, top_add,
      ENNReal.top_sub ENNReal.one_ne_top, ENNReal.top_rpow_of_neg (inv_neg''.mpr hlt)]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [qLog_zero_of_one_lt hq, EReal.add_bot, EReal.mul_bot_of_neg (EReal.coe_neg'.mpr hlt),
      ← EReal.coe_one, EReal.coe_add_top, EReal.toENNReal_top,
      ENNReal.top_rpow_of_neg (inv_neg''.mpr hlt), ENNReal.zero_rpow_of_neg hlt, add_top,
      ENNReal.top_sub ENNReal.one_ne_top, ENNReal.top_rpow_of_neg (inv_neg''.mpr hlt)]
  have h1 : 1 + ((1 - q : ℝ) : EReal) * (qLog q x + qLog q y) =
      ((x ^ (1 - q) + y ^ (1 - q) : ℝ≥0∞) : EReal) - 1 :=
    coe_one_sub_mul_sum_qLog_of_one_lt hq x y hx hy
  rw [h1, ← EReal.coe_ennreal_one, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg 1),
    EReal.toENNReal_coe, EReal.toENNReal_coe]

/-- Paper correspondence for the classical $q$-product $\otimes_q$ on $[0, \infty]$
(`main.tex:165`): at $q = 1$ it is ordinary multiplication, for $q < 1$ it is unconditionally
$(x^{1 - q} + y^{1 - q} - 1)_+^{1/(1 - q)}$, for $q > 1$ the same formula holds whenever
$\ln_q x + \ln_q y \in \mathrm{range}(\ln_q)$, and for every $q \in \mathbb{R}$ it is commutative
with unit $1$. -/
theorem qProd_paper_spec (q : ℝ) (x y : ℝ≥0∞) :
    qProd 1 x y = x * y ∧
      (q < 1 → qProd q x y = (x ^ (1 - q) + y ^ (1 - q) - 1) ^ (1 - q)⁻¹) ∧
      (1 < q → qLog q x + qLog q y ∈ Set.range (qLog q) →
        qProd q x y = (x ^ (1 - q) + y ^ (1 - q) - 1) ^ (1 - q)⁻¹) ∧
      qProd q x y = qProd q y x ∧
      qProd q 1 y = y ∧
      qProd q x 1 = x :=
  ⟨qProd_one x y, fun hq ↦ qProd_of_lt_one hq x y,
    fun hq hmem ↦ qProd_of_one_lt_of_mem_range hq hmem,
    qProd_comm q x y, qProd_one_left q y, qProd_one_right q x⟩

/-- Counterexample to the unguarded classical $q$-product bracket formula for $q > 1$
(`main.tex:165`): at $(q, x, y) = (2, 3, 3)$, $\ln_2(3) + \ln_2(3) = 4/3 \notin
\mathrm{range}(\ln_2) = [-\infty, 1]$, so $3 \otimes_2 3 = 0$, whereas the unguarded bracket formula
$(3^{1 - 2} + 3^{1 - 2} - 1)_+^{1/(1 - 2)} = (2/3 - 1)_+^{-1} = 0^{-1} = \top \ne 0$. -/
theorem erratum_qProd_bracket_of_one_lt_witness :
    qLog 2 3 + qLog 2 3 ∉ Set.range (qLog 2) ∧
      qProd 2 3 3 = 0 ∧
      ((3 : ℝ≥0∞) ^ (1 - 2 : ℝ) + (3 : ℝ≥0∞) ^ (1 - 2 : ℝ) - 1) ^ (1 - 2 : ℝ)⁻¹ = ⊤ ∧
      ((3 : ℝ≥0∞) ^ (1 - 2 : ℝ) + (3 : ℝ≥0∞) ^ (1 - 2 : ℝ) - 1) ^ (1 - 2 : ℝ)⁻¹ ≠
        qProd 2 3 3 := by
  have h3 : qLog 2 3 = ((2 / 3 : ℝ) : EReal) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      qLog_ofReal_of_pos (by norm_num) (by norm_num)]
    norm_num
  have hnot : qLog 2 3 + qLog 2 3 ∉ Set.range (qLog 2) := by
    rw [range_qLog_eq_Iic (by norm_num), Set.mem_Iic, h3, ← EReal.coe_add, not_le]
    norm_num
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff]
    norm_num
  have hprod : qProd 2 3 3 = 0 := by
    rw [qProd_def]; split_ifs; rfl
  have hpow3 : (3 : ℝ≥0∞) ^ (1 - 2 : ℝ) = ENNReal.ofReal (1 / 3) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num
  have hbr : ((3 : ℝ≥0∞) ^ (1 - 2 : ℝ) + (3 : ℝ≥0∞) ^ (1 - 2 : ℝ) - 1) ^ (1 - 2 : ℝ)⁻¹ = ⊤ := by
    rw [hpow3, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ zero_le_one]
    have hneg : ((1 / 3 : ℝ) + 1 / 3 - 1 : ℝ) ≤ 0 := by norm_num
    rw [ENNReal.ofReal_of_nonpos hneg, ENNReal.zero_rpow_of_neg (by norm_num)]
  refine ⟨hnot, hprod, hbr, ?_⟩
  rw [hbr, hprod]
  exact ENNReal.top_ne_zero

/-- General logarithm and associativity laws for $\otimes_q$ when intermediate $\ln_q$-sums
remain in $\mathrm{range}(\ln_q)$. -/
theorem qProd_log_and_assoc_of_mem_range {q : ℝ} {x y z : ℝ≥0∞}
    (hxy : qLog q x + qLog q y ∈ Set.range (qLog q))
    (hyz : qLog q y + qLog q z ∈ Set.range (qLog q)) :
    qLog q (qProd q x y) = qLog q x + qLog q y ∧
      qProd q (qProd q x y) z = qProd q x (qProd q y z) :=
  ⟨qLog_qProd hxy, qProd_assoc_of_mem_range hxy hyz⟩

/-- On $[1, \infty]$ for every $q \le 1$, $\ln_q(x \otimes_q y) = \ln_q x + \ln_q y$ and
$\otimes_q$ is associative unconditionally. -/
theorem qProd_log_and_assoc_of_le_one {q : ℝ} (hq : q ≤ 1) {x y z : ℝ≥0∞}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    qLog q (qProd q x y) = qLog q x + qLog q y ∧
      qProd q (qProd q x y) z = qProd q x (qProd q y z) := by
  have hmem : qLog q x + qLog q y ∈ Set.range (qLog q) := by
    rcases hq.lt_or_eq with hlt | rfl
    · rw [mem_range_qLog_iff]
      have hsum : (0 : EReal) ≤ qLog q x + qLog q y :=
        add_nonneg (zero_le_qLog_iff.mpr hx) (zero_le_qLog_iff.mpr hy)
      exact le_trans zero_le_one (le_add_of_nonneg_right
        (EReal.mul_nonneg (EReal.coe_nonneg.mpr (sub_pos.mpr hlt).le) hsum))
    · rw [range_qLog_eq_univ]; trivial
  exact ⟨qLog_qProd hmem, qProd_of_le_one_assoc hq hx hy hz⟩

/-- Joint intended-domain witness on `Fin 2 × Fin 2` with scale $k = 2$, $q = 2$, $\delta = 1/2$,
and distinct non-uniform marginals $\mu = (1/4, 3/4)$ and $\nu = (1/3, 2/3)$: certifies joint
`IsProbDist`, exact `tsallisKEntropy_nonadditive` value $47/36 \ne 59/36$, reduction
`qDeltaKEntropy_one_right`, and strict uniform maximality for `qDeltaKEntropy`. -/
theorem tsallisKEntropy_nonadditive_qDeltaKEntropy_fin_two_prod_witness :
    let μ : Fin 2 → ℝ := ![(1 / 4 : ℝ), 3 / 4]
    let ν : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    let π : Fin 2 × Fin 2 → ℝ := fun p ↦ μ p.1 * ν p.2
    IsProbDist μ ∧ IsProbDist ν ∧ IsProbDist π ∧
      tsallisKEntropy 2 2 π =
        tsallisKEntropy 2 2 μ + tsallisKEntropy 2 2 ν +
          (1 - 2) / 2 * tsallisKEntropy 2 2 μ * tsallisKEntropy 2 2 ν ∧
      tsallisKEntropy 2 2 π = 47 / 36 ∧
      tsallisKEntropy 2 2 π ≠ tsallisKEntropy 2 2 μ + tsallisKEntropy 2 2 ν ∧
      qDeltaKEntropy 2 2 1 π = tsallisKEntropy 2 2 π ∧
      qDeltaKEntropy 2 2 (1 / 2) π <
        qDeltaKEntropy 2 2 (1 / 2)
          (fun _ : Fin 2 × Fin 2 ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹) := by
  intro μ ν π
  have hμ : IsProbDist μ := isProbDist_quarter_three_quarters.1
  have hν : IsProbDist ν :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [ν],
      by simp [ν, Fin.sum_univ_two]; norm_num⟩
  have hπ : IsProbDist π := by
    refine isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg (hμ.nonneg p.1) (hν.nonneg p.2), ?_⟩
    dsimp only [π]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hν.sum_eq_one, mul_one, hμ.sum_eq_one]
  have hμ_val : tsallisKEntropy 2 2 μ = 3 / 4 := by
    rw [tsallisKEntropy_of_ne_one _ (by norm_num), Fin.sum_univ_two]; norm_num [μ]
  have hν_val : tsallisKEntropy 2 2 ν = 8 / 9 := by
    rw [tsallisKEntropy_of_ne_one _ (by norm_num), Fin.sum_univ_two]; norm_num [ν]
  have hnonadd : tsallisKEntropy 2 2 π =
      tsallisKEntropy 2 2 μ + tsallisKEntropy 2 2 ν +
        (1 - 2) / 2 * tsallisKEntropy 2 2 μ * tsallisKEntropy 2 2 ν :=
    tsallisKEntropy_nonadditive (by norm_num) 2 hμ hν
  have hπ_val : tsallisKEntropy 2 2 π = 47 / 36 := by rw [hnonadd, hμ_val, hν_val]; norm_num
  have hne_add : tsallisKEntropy 2 2 π ≠ tsallisKEntropy 2 2 μ + tsallisKEntropy 2 2 ν := by
    rw [hπ_val, hμ_val, hν_val]; norm_num
  have hqd_one : qDeltaKEntropy 2 2 1 π = tsallisKEntropy 2 2 π :=
    qDeltaKEntropy_one_right 2 hπ (Or.inl (by norm_num))
  have hqd_lt : qDeltaKEntropy 2 2 (1 / 2) π <
      qDeltaKEntropy 2 2 (1 / 2)
        (fun _ : Fin 2 × Fin 2 ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹) := by
    refine lt_of_le_of_ne
      (qDeltaKEntropy_le_uniform (by norm_num) (by norm_num) (by norm_num) (by norm_num) hπ) ?_
    intro heq
    have h00 := (qDeltaKEntropy_eq_uniform_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num)) hπ).mp heq (0, 0)
    norm_num [π, μ, ν] at h00
  exact ⟨hμ, hν, hπ, hnonadd, hπ_val, hne_add, hqd_one, hqd_lt⟩

end QProductAndWitness

end Papers.arxiv_2508_13324

end
