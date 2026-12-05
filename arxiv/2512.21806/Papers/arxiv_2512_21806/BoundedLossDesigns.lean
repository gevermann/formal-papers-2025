module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas P. Wiens, "Minimum Variance Designs
   With Constrained Maximum Bias", arXiv:2512.21806 (v6), https://arxiv.org/abs/2512.21806.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Robust Bounded Maximum Bias and Bounded Variance Designs

This module formalizes Section 3 (`\label{section: bounded}`) and Section 3.1
(`\label{section: proofs}`) of Douglas P. Wiens, *Minimum Variance Designs With Constrained
Maximum Bias* (`arXiv:2512.21806v6`).

## Main declarations

* `Papers.«arxiv-2512.21806».minimaxLoss`: Convex combination
  $I_\nu(\xi) = (1 - \nu)\mathrm{VAR}(\xi) + \nu\mathrm{MAXBIAS}(\xi)$.
* `Papers.«arxiv-2512.21806».IsRBB`: Robust Bounded Bias problem `(B)`, minimizing
  $\mathrm{VAR}(\xi)$ subject to $\mathrm{MAXBIAS}(\xi) \le b^2$.
* `Papers.«arxiv-2512.21806».IsRBV`: Robust Bounded Variance problem `(S)`, minimizing
  $\mathrm{MAXBIAS}(\xi)$ subject to $\mathrm{VAR}(\xi) \le s^2$.
* `Papers.«arxiv-2512.21806».IsMinimaxDesign`: Minimax optimality
  $\xi_\nu \in \arg\min_{\xi \in \Xi} I_\nu(\xi)$.
* `Papers.«arxiv-2512.21806».isMinimaxDesign_zero_iff`,
  `Papers.«arxiv-2512.21806».isMinimaxDesign_one_iff`,
  `Papers.«arxiv-2512.21806».isMinimaxDesign_one_of_eq_one` (Lemma 1, `\label{lemma: special}`).
* `Papers.«arxiv-2512.21806».isRBB_of_isMinimaxDesign_lt_one`,
  `Papers.«arxiv-2512.21806».isRBB_of_isMinimaxDesign_one_of_min_var`,
  `Papers.«arxiv-2512.21806».isRBB_of_ge_zero` (Lemma 2, `\label{lemma: BB}`).
* `Papers.«arxiv-2512.21806».isRBV_of_isMinimaxDesign_pos`,
  `Papers.«arxiv-2512.21806».isRBV_of_isMinimaxDesign_zero_of_min_bias`,
  `Papers.«arxiv-2512.21806».isRBV_of_ge_one` (Lemma 3, `\label{lemma: BV}`).
* `Papers.«arxiv-2512.21806».theorem_solution_rbb`,
  `Papers.«arxiv-2512.21806».theorem_solution_rbv` (Theorem 1, `\label{thm: solution}`).
* `Papers.«arxiv-2512.21806».maxBias_antitone_of_isMinimaxDesign`,
  `Papers.«arxiv-2512.21806».var_monotone_of_isMinimaxDesign`: Pareto monotonicity of
  $b^2(\nu)$ and $s^2(\nu)$.
* `Papers.«arxiv-2512.21806».flat_curve_set_rbb_equal_var`,
  `Papers.«arxiv-2512.21806».flat_curve_set_rbv_equal_bias`,
  `Papers.«arxiv-2512.21806».originRegressionCounterexample` (Remark `\label{counter}`),
  and `Papers.«arxiv-2512.21806».nuOneTieBreakCounterexample`.

## Source correspondence

From `boundedloss.tex` (`arXiv:2512.21806v6`):

* `\label{section: bounded}` (lines 232–280): `minimaxLoss`, `IsRBB`, `IsRBV`, `IsMinimaxDesign`.
* `\label{thm: solution}` (lines 282–306): `theorem_solution_rbb`, `theorem_solution_rbv`.
* `\label{lemma: special}` (lines 320–325): `isMinimaxDesign_zero_iff`,
  `isMinimaxDesign_one_iff`, `isMinimaxDesign_one_of_eq_one`.
* `\label{lemma: BB}` (lines 343–347): `isRBB_of_isMinimaxDesign_lt_one`,
  `isRBB_of_isMinimaxDesign_one_of_min_var`, `isRBB_of_ge_zero`.
* `\label{lemma: BV}` (lines 372–376): `isRBV_of_isMinimaxDesign_pos`,
  `isRBV_of_isMinimaxDesign_zero_of_min_bias`, `isRBV_of_ge_one`.
* `\label{counter}` (lines 385–415): `flat_curve_set_rbb_equal_var`,
  `flat_curve_set_rbv_equal_bias`, `originRegressionCounterexample`.
-/

public section

namespace Papers.arxiv_2512_21806

section BoundedLoss

variable {D : Type*}

/-- The minimax loss $I_\nu(\xi) = (1 - \nu)\,\mathrm{VAR}(\xi) + \nu\,\mathrm{MAXBIAS}(\xi)$
combining integrated variance and maximum integrated squared bias with weight $\nu \in [0, 1]$. -/
@[expose] def minimaxLoss (varObj maxBiasObj : D → ℝ) (ν : ℝ) (ξ : D) : ℝ :=
  (1 - ν) * varObj ξ + ν * maxBiasObj ξ

theorem minimaxLoss_def (varObj maxBiasObj : D → ℝ) (ν : ℝ) (ξ : D) :
    minimaxLoss varObj maxBiasObj ν ξ = (1 - ν) * varObj ξ + ν * maxBiasObj ξ := rfl

@[simp]
theorem minimaxLoss_zero (varObj maxBiasObj : D → ℝ) (ξ : D) :
    minimaxLoss varObj maxBiasObj 0 ξ = varObj ξ := by
  simp [minimaxLoss]

@[simp]
theorem minimaxLoss_one (varObj maxBiasObj : D → ℝ) (ξ : D) :
    minimaxLoss varObj maxBiasObj 1 ξ = maxBiasObj ξ := by
  simp [minimaxLoss]

/-- Problem `(B)`: $\xi \in \Xi$ is a *Robust Bounded Bias* design with bias bound $b^2$,
denoted $\mathrm{RBB}(b^2)$, if $\mathrm{MAXBIAS}(\xi) \le b^2$ and $\xi$ minimizes
$\mathrm{VAR}$ over $\{\eta \in \Xi \mid \mathrm{MAXBIAS}(\eta) \le b^2\}$. -/
@[expose] def IsRBB (Ξ : Set D) (varObj maxBiasObj : D → ℝ) (bSq : ℝ) (ξ : D) : Prop :=
  ξ ∈ Ξ ∧ maxBiasObj ξ ≤ bSq ∧ ∀ η ∈ Ξ, maxBiasObj η ≤ bSq → varObj ξ ≤ varObj η

theorem isRBB_def (Ξ : Set D) (varObj maxBiasObj : D → ℝ) (bSq : ℝ) (ξ : D) :
    IsRBB Ξ varObj maxBiasObj bSq ξ ↔
      ξ ∈ Ξ ∧ maxBiasObj ξ ≤ bSq ∧ ∀ η ∈ Ξ, maxBiasObj η ≤ bSq → varObj ξ ≤ varObj η :=
  Iff.rfl

/-- Problem `(S)`: $\xi \in \Xi$ is a *Robust Bounded Variance* design with variance bound $s^2$,
denoted $\mathrm{RBV}(s^2)$, if $\mathrm{VAR}(\xi) \le s^2$ and $\xi$ minimizes
$\mathrm{MAXBIAS}$ over $\{\eta \in \Xi \mid \mathrm{VAR}(\eta) \le s^2\}$. -/
@[expose] def IsRBV (Ξ : Set D) (varObj maxBiasObj : D → ℝ) (sSq : ℝ) (ξ : D) : Prop :=
  ξ ∈ Ξ ∧ varObj ξ ≤ sSq ∧ ∀ η ∈ Ξ, varObj η ≤ sSq → maxBiasObj ξ ≤ maxBiasObj η

theorem isRBV_def (Ξ : Set D) (varObj maxBiasObj : D → ℝ) (sSq : ℝ) (ξ : D) :
    IsRBV Ξ varObj maxBiasObj sSq ξ ↔
      ξ ∈ Ξ ∧ varObj ξ ≤ sSq ∧ ∀ η ∈ Ξ, varObj η ≤ sSq → maxBiasObj ξ ≤ maxBiasObj η :=
  Iff.rfl

/-- $\xi_\nu \in \Xi$ is a minimax design for weight $\nu$ if it minimizes $I_\nu$ over $\Xi$. -/
@[expose] def IsMinimaxDesign (Ξ : Set D) (varObj maxBiasObj : D → ℝ) (ν : ℝ) (ξ : D) : Prop :=
  ξ ∈ Ξ ∧ ∀ η ∈ Ξ, minimaxLoss varObj maxBiasObj ν ξ ≤ minimaxLoss varObj maxBiasObj ν η

theorem isMinimaxDesign_def (Ξ : Set D) (varObj maxBiasObj : D → ℝ) (ν : ℝ) (ξ : D) :
    IsMinimaxDesign Ξ varObj maxBiasObj ν ξ ↔
      ξ ∈ Ξ ∧ ∀ η ∈ Ξ, minimaxLoss varObj maxBiasObj ν ξ ≤ minimaxLoss varObj maxBiasObj ν η :=
  Iff.rfl

/-! ### Lemma 1 (`\label{lemma: special}`): Extreme Cases $\nu = 0$ and $\nu = 1$ -/

/-- **Lemma 1 (I-optimality at $\nu = 0$)**: $\xi_0$ minimizes $I_0(\xi) = \mathrm{VAR}(\xi)$ in
$\Xi$ if and only if $\xi_0$ is I-optimal in $\Xi$. -/
theorem isMinimaxDesign_zero_iff (Ξ : Set D) (varObj maxBiasObj : D → ℝ) (ξ₀ : D) :
    IsMinimaxDesign Ξ varObj maxBiasObj 0 ξ₀ ↔
      ξ₀ ∈ Ξ ∧ ∀ η ∈ Ξ, varObj ξ₀ ≤ varObj η := by
  simp [IsMinimaxDesign]

/-- **Lemma 1 (bias minimization at $\nu = 1$)**: $\xi_1$ minimizes
$I_1(\xi) = \mathrm{MAXBIAS}(\xi)$ in $\Xi$ if and only if $\xi_1$ minimizes $\mathrm{MAXBIAS}$
in $\Xi$. -/
theorem isMinimaxDesign_one_iff (Ξ : Set D) (varObj maxBiasObj : D → ℝ) (ξ₁ : D) :
    IsMinimaxDesign Ξ varObj maxBiasObj 1 ξ₁ ↔
      ξ₁ ∈ Ξ ∧ ∀ η ∈ Ξ, maxBiasObj ξ₁ ≤ maxBiasObj η := by
  simp [IsMinimaxDesign]

/-- **Lemma 1 (uniform design attains the lower bound `1`)**: if $\mathrm{MAXBIAS}(\eta) \ge 1$
for all $\eta \in \Xi$ and $\xi_{\mathrm{unif}} \in \Xi$ has
$\mathrm{MAXBIAS}(\xi_{\mathrm{unif}}) = 1$, then $\xi_{\mathrm{unif}}$ minimizes $I_1$ on $\Xi$,
and every $I_1$-minimizer has $\mathrm{MAXBIAS} = 1$. -/
theorem isMinimaxDesign_one_of_eq_one {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    (hge : ∀ η ∈ Ξ, 1 ≤ maxBiasObj η) {ξ_unif : D} (hunif_mem : ξ_unif ∈ Ξ)
    (hunif_eq : maxBiasObj ξ_unif = 1) :
    IsMinimaxDesign Ξ varObj maxBiasObj 1 ξ_unif ∧
      ∀ ξ₁, IsMinimaxDesign Ξ varObj maxBiasObj 1 ξ₁ → maxBiasObj ξ₁ = 1 := by
  refine ⟨⟨hunif_mem, fun η hη ↦ ?_⟩, fun ξ₁ hξ₁ ↦ ?_⟩
  · simpa [hunif_eq] using hge η hη
  · exact le_antisymm (by simpa [hunif_eq] using hξ₁.2 ξ_unif hunif_mem) (hge ξ₁ hξ₁.1)

/-! ### Lemma 2 (`\label{lemma: BB}`): Robust Bounded Bias Designs -/

/-- **Lemma 2(a) for $\nu \in [0, 1)$**: if $0 \le \nu < 1$ and $\xi_\nu$ minimizes $I_\nu$ on
$\Xi$, then $\xi_\nu$ is a solution to `(B)` for $b^2(\nu) = \mathrm{MAXBIAS}(\xi_\nu)$. -/
theorem isRBB_of_isMinimaxDesign_lt_one {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) {ξ_ν : D}
    (hmin : IsMinimaxDesign Ξ varObj maxBiasObj ν ξ_ν) :
    IsRBB Ξ varObj maxBiasObj (maxBiasObj ξ_ν) ξ_ν := by
  refine ⟨hmin.1, le_rfl, fun η hη hbias ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : (1 - ν) * varObj η < (1 - ν) * varObj ξ_ν :=
    mul_lt_mul_of_pos_left hlt (sub_pos.mpr hν1)
  have h2 : ν * maxBiasObj η ≤ ν * maxBiasObj ξ_ν :=
    mul_le_mul_of_nonneg_left hbias hν0
  have hsum : minimaxLoss varObj maxBiasObj ν η < minimaxLoss varObj maxBiasObj ν ξ_ν := by
    unfold minimaxLoss
    linarith
  exact not_lt_of_ge (hmin.2 η hη) hsum

/-- **Lemma 2(a) at $\nu = 1$**: a minimizer $\xi_1$ of $I_1 = \mathrm{MAXBIAS}$ solves `(B)` for
$b^2(1) = \mathrm{MAXBIAS}(\xi_1)$ if and only if $\xi_1$ minimizes $\mathrm{VAR}$ among all
$I_1$-minimizers (in particular, whenever the $I_1$-minimizer is unique). -/
theorem isRBB_of_isMinimaxDesign_one_of_min_var {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ξ₁ : D} (hmin : IsMinimaxDesign Ξ varObj maxBiasObj 1 ξ₁)
    (htie : ∀ η, IsMinimaxDesign Ξ varObj maxBiasObj 1 η → varObj ξ₁ ≤ varObj η) :
    IsRBB Ξ varObj maxBiasObj (maxBiasObj ξ₁) ξ₁ := by
  refine ⟨hmin.1, le_rfl, fun η hη hbias ↦ ?_⟩
  apply htie η
  refine ⟨hη, fun ζ hζ ↦ ?_⟩
  have h1 : maxBiasObj η ≤ maxBiasObj ξ₁ := hbias
  have h2 : maxBiasObj ξ₁ ≤ maxBiasObj ζ := by simpa using hmin.2 ζ hζ
  simpa using h1.trans h2

/-- **Lemma 2(a) at $\nu = 1$ under unique bias minimization**: if $\xi_1$ is the unique
minimizer of $I_1$ on $\Xi$, then $\xi_1$ solves `(B)` for $b^2(1) = \mathrm{MAXBIAS}(\xi_1)$. -/
theorem isRBB_of_isMinimaxDesign_one_of_unique {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ξ₁ : D} (hmin : IsMinimaxDesign Ξ varObj maxBiasObj 1 ξ₁)
    (huniq : ∀ η, IsMinimaxDesign Ξ varObj maxBiasObj 1 η → η = ξ₁) :
    IsRBB Ξ varObj maxBiasObj (maxBiasObj ξ₁) ξ₁ :=
  isRBB_of_isMinimaxDesign_one_of_min_var hmin fun η hη ↦ by rw [huniq η hη]

/-- **Lemma 2(b)**: if $\xi_0$ minimizes $I_0 = \mathrm{VAR}$ on $\Xi$ and
$b^2 \ge b^2(0) = \mathrm{MAXBIAS}(\xi_0)$, then $\xi_0$ is a solution to `(B)` for $b^2$. -/
theorem isRBB_of_ge_zero {Ξ : Set D} {varObj maxBiasObj : D → ℝ} {ξ₀ : D}
    (hmin0 : IsMinimaxDesign Ξ varObj maxBiasObj 0 ξ₀) {bSq : ℝ}
    (hb : maxBiasObj ξ₀ ≤ bSq) :
    IsRBB Ξ varObj maxBiasObj bSq ξ₀ := by
  refine ⟨hmin0.1, hb, fun η hη _ ↦ ?_⟩
  simpa using hmin0.2 η hη

/-! ### Lemma 3 (`\label{lemma: BV}`): Robust Bounded Variance Designs -/

/-- **Lemma 3(a) for $\nu \in (0, 1]$**: if $0 < \nu \le 1$ and $\xi_\nu$ minimizes $I_\nu$ on
$\Xi$, then $\xi_\nu$ is a solution to `(S)` for $s^2(\nu) = \mathrm{VAR}(\xi_\nu)$. -/
theorem isRBV_of_isMinimaxDesign_pos {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {ξ_ν : D}
    (hmin : IsMinimaxDesign Ξ varObj maxBiasObj ν ξ_ν) :
    IsRBV Ξ varObj maxBiasObj (varObj ξ_ν) ξ_ν := by
  refine ⟨hmin.1, le_rfl, fun η hη hvar ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : (1 - ν) * varObj η ≤ (1 - ν) * varObj ξ_ν :=
    mul_le_mul_of_nonneg_left hvar (sub_nonneg.mpr hν1)
  have h2 : ν * maxBiasObj η < ν * maxBiasObj ξ_ν :=
    mul_lt_mul_of_pos_left hlt hν0
  have hsum : minimaxLoss varObj maxBiasObj ν η < minimaxLoss varObj maxBiasObj ν ξ_ν := by
    unfold minimaxLoss
    linarith
  exact not_lt_of_ge (hmin.2 η hη) hsum

/-- **Lemma 3(a) at $\nu = 0$**: an I-optimal design $\xi_0$ solves `(S)` for
$s^2(0) = \mathrm{VAR}(\xi_0)$ if and only if $\xi_0$ minimizes $\mathrm{MAXBIAS}$ among all
$I_0$-minimizers (in particular, whenever the I-optimal design is unique). -/
theorem isRBV_of_isMinimaxDesign_zero_of_min_bias {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ξ₀ : D} (hmin : IsMinimaxDesign Ξ varObj maxBiasObj 0 ξ₀)
    (htie : ∀ η, IsMinimaxDesign Ξ varObj maxBiasObj 0 η → maxBiasObj ξ₀ ≤ maxBiasObj η) :
    IsRBV Ξ varObj maxBiasObj (varObj ξ₀) ξ₀ := by
  refine ⟨hmin.1, le_rfl, fun η hη hvar ↦ ?_⟩
  apply htie η
  refine ⟨hη, fun ζ hζ ↦ ?_⟩
  have h1 : varObj η ≤ varObj ξ₀ := hvar
  have h2 : varObj ξ₀ ≤ varObj ζ := by simpa using hmin.2 ζ hζ
  simpa using h1.trans h2

/-- **Lemma 3(a) at $\nu = 0$ under unique I-optimality**: if $\xi_0$ is the unique minimizer
of $I_0$ on $\Xi$, then $\xi_0$ solves `(S)` for $s^2(0) = \mathrm{VAR}(\xi_0)$. -/
theorem isRBV_of_isMinimaxDesign_zero_of_unique {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ξ₀ : D} (hmin : IsMinimaxDesign Ξ varObj maxBiasObj 0 ξ₀)
    (huniq : ∀ η, IsMinimaxDesign Ξ varObj maxBiasObj 0 η → η = ξ₀) :
    IsRBV Ξ varObj maxBiasObj (varObj ξ₀) ξ₀ :=
  isRBV_of_isMinimaxDesign_zero_of_min_bias hmin fun η hη ↦ by rw [huniq η hη]

/-- **Lemma 3(b)**: if $\xi_1$ minimizes $I_1 = \mathrm{MAXBIAS}$ on $\Xi$ and
$s^2 \ge s^2(1) = \mathrm{VAR}(\xi_1)$, then $\xi_1$ is a solution to `(S)` for $s^2$. -/
theorem isRBV_of_ge_one {Ξ : Set D} {varObj maxBiasObj : D → ℝ} {ξ₁ : D}
    (hmin1 : IsMinimaxDesign Ξ varObj maxBiasObj 1 ξ₁) {sSq : ℝ}
    (hs : varObj ξ₁ ≤ sSq) :
    IsRBV Ξ varObj maxBiasObj sSq ξ₁ := by
  refine ⟨hmin1.1, hs, fun η hη _ ↦ ?_⟩
  simpa using hmin1.2 η hη

/-! ### Theorem 1 (`\label{thm: solution}`): Characterization of RBB and RBV Designs -/

/-- **Theorem 1(a) (`\label{thm: solution}`)**: Robust Bounded Bias designs with bias bound
$b^2$ are given by $\xi_\nu$ when $b^2 = b^2(\nu)$ for $0 \le \nu < 1$ (or $\nu = 1$ with
minimal variance among $I_1$-minimizers), and by $\xi_0$ when $b^2 \ge b^2(0)$. -/
theorem theorem_solution_rbb {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    (ξ_fam : ℝ → D)
    (hmin : ∀ ν, 0 ≤ ν → ν ≤ 1 → IsMinimaxDesign Ξ varObj maxBiasObj ν (ξ_fam ν))
    (htie1 : ∀ η, IsMinimaxDesign Ξ varObj maxBiasObj 1 η → varObj (ξ_fam 1) ≤ varObj η)
    {bSq : ℝ} :
    (∀ ν, 0 ≤ ν → ν ≤ 1 → bSq = maxBiasObj (ξ_fam ν) →
      IsRBB Ξ varObj maxBiasObj bSq (ξ_fam ν)) ∧
      (maxBiasObj (ξ_fam 0) ≤ bSq → IsRBB Ξ varObj maxBiasObj bSq (ξ_fam 0)) := by
  refine ⟨fun ν hν0 hν1 hb ↦ ?_, fun hb0 ↦ isRBB_of_ge_zero (hmin 0 le_rfl zero_le_one) hb0⟩
  rw [hb]
  rcases eq_or_lt_of_le hν1 with rfl | hlt1
  · exact isRBB_of_isMinimaxDesign_one_of_min_var (hmin 1 zero_le_one le_rfl) htie1
  · exact isRBB_of_isMinimaxDesign_lt_one hν0 hlt1 (hmin ν hν0 hν1)

/-- **Theorem 1(b) (`\label{thm: solution}`)**: Robust Bounded Variance designs with variance
bound $s^2$ are given by $\xi_\nu$ when $s^2 = s^2(\nu)$ for $0 < \nu \le 1$ (or $\nu = 0$ with
minimal maximum bias among $I_0$-minimizers), and by $\xi_1$ when $s^2 \ge s^2(1)$. -/
theorem theorem_solution_rbv {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    (ξ_fam : ℝ → D)
    (hmin : ∀ ν, 0 ≤ ν → ν ≤ 1 → IsMinimaxDesign Ξ varObj maxBiasObj ν (ξ_fam ν))
    (htie0 : ∀ η, IsMinimaxDesign Ξ varObj maxBiasObj 0 η → maxBiasObj (ξ_fam 0) ≤ maxBiasObj η)
    {sSq : ℝ} :
    (∀ ν, 0 ≤ ν → ν ≤ 1 → sSq = varObj (ξ_fam ν) →
      IsRBV Ξ varObj maxBiasObj sSq (ξ_fam ν)) ∧
      (varObj (ξ_fam 1) ≤ sSq → IsRBV Ξ varObj maxBiasObj sSq (ξ_fam 1)) := by
  refine ⟨fun ν hν0 hν1 hs ↦ ?_, fun hs1 ↦ isRBV_of_ge_one (hmin 1 zero_le_one le_rfl) hs1⟩
  rw [hs]
  rcases eq_or_lt_of_le hν0 with rfl | hpos0
  · exact isRBV_of_isMinimaxDesign_zero_of_min_bias (hmin 0 le_rfl zero_le_one) htie0
  · exact isRBV_of_isMinimaxDesign_pos hpos0 hν1 (hmin ν hν0 hν1)

/-! ### Pareto Monotonicity of $b^2(\nu)$ and $s^2(\nu)$ -/

/-- Along any minimax family $\xi_\nu$, $b^2(\nu) = \mathrm{MAXBIAS}(\xi_\nu)$ is antitone on
$(-\infty, 1]$: for $\nu_1 < \nu_2 \le 1$, $b^2(\nu_2) \le b^2(\nu_1)$. -/
theorem maxBias_antitone_of_isMinimaxDesign {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ν₁ ν₂ : ℝ} (h12 : ν₁ < ν₂) (h2_1 : ν₂ ≤ 1)
    {ξ₁ ξ₂ : D} (hmin₁ : IsMinimaxDesign Ξ varObj maxBiasObj ν₁ ξ₁)
    (hmin₂ : IsMinimaxDesign Ξ varObj maxBiasObj ν₂ ξ₂) :
    maxBiasObj ξ₂ ≤ maxBiasObj ξ₁ := by
  have hi₁ : minimaxLoss varObj maxBiasObj ν₁ ξ₁ ≤ minimaxLoss varObj maxBiasObj ν₁ ξ₂ :=
    hmin₁.2 ξ₂ hmin₂.1
  have hi₂ : minimaxLoss varObj maxBiasObj ν₂ ξ₂ ≤ minimaxLoss varObj maxBiasObj ν₂ ξ₁ :=
    hmin₂.2 ξ₁ hmin₁.1
  unfold minimaxLoss at hi₁ hi₂
  have h1 : (1 - ν₂) * ((1 - ν₁) * varObj ξ₁ + ν₁ * maxBiasObj ξ₁) ≤
      (1 - ν₂) * ((1 - ν₁) * varObj ξ₂ + ν₁ * maxBiasObj ξ₂) :=
    mul_le_mul_of_nonneg_left hi₁ (sub_nonneg.mpr h2_1)
  have h2 : (1 - ν₁) * ((1 - ν₂) * varObj ξ₂ + ν₂ * maxBiasObj ξ₂) ≤
      (1 - ν₁) * ((1 - ν₂) * varObj ξ₁ + ν₂ * maxBiasObj ξ₁) :=
    mul_le_mul_of_nonneg_left hi₂ (sub_nonneg.mpr (h12.le.trans h2_1))
  have hcomb : (ν₂ - ν₁) * (maxBiasObj ξ₂ - maxBiasObj ξ₁) ≤ 0 := by linarith
  have hdiff : maxBiasObj ξ₂ - maxBiasObj ξ₁ ≤ 0 :=
    nonpos_of_mul_nonpos_right hcomb (sub_pos.mpr h12)
  linarith

/-- Along any minimax family $\xi_\nu$, $s^2(\nu) = \mathrm{VAR}(\xi_\nu)$ is monotone on
$[0, \infty)$: for $0 \le \nu_1 < \nu_2$, $s^2(\nu_1) \le s^2(\nu_2)$. -/
theorem var_monotone_of_isMinimaxDesign {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ν₁ ν₂ : ℝ} (h1_0 : 0 ≤ ν₁) (h12 : ν₁ < ν₂)
    {ξ₁ ξ₂ : D} (hmin₁ : IsMinimaxDesign Ξ varObj maxBiasObj ν₁ ξ₁)
    (hmin₂ : IsMinimaxDesign Ξ varObj maxBiasObj ν₂ ξ₂) :
    varObj ξ₁ ≤ varObj ξ₂ := by
  have hi₁ : minimaxLoss varObj maxBiasObj ν₁ ξ₁ ≤ minimaxLoss varObj maxBiasObj ν₁ ξ₂ :=
    hmin₁.2 ξ₂ hmin₂.1
  have hi₂ : minimaxLoss varObj maxBiasObj ν₂ ξ₂ ≤ minimaxLoss varObj maxBiasObj ν₂ ξ₁ :=
    hmin₂.2 ξ₁ hmin₁.1
  unfold minimaxLoss at hi₁ hi₂
  have h1 : ν₂ * ((1 - ν₁) * varObj ξ₁ + ν₁ * maxBiasObj ξ₁) ≤
      ν₂ * ((1 - ν₁) * varObj ξ₂ + ν₁ * maxBiasObj ξ₂) :=
    mul_le_mul_of_nonneg_left hi₁ (h1_0.trans h12.le)
  have h2 : ν₁ * ((1 - ν₂) * varObj ξ₂ + ν₂ * maxBiasObj ξ₂) ≤
      ν₁ * ((1 - ν₂) * varObj ξ₁ + ν₂ * maxBiasObj ξ₁) :=
    mul_le_mul_of_nonneg_left hi₂ h1_0
  have hcomb : (ν₂ - ν₁) * (varObj ξ₁ - varObj ξ₂) ≤ 0 := by linarith
  have hdiff : varObj ξ₁ - varObj ξ₂ ≤ 0 :=
    nonpos_of_mul_nonpos_right hcomb (sub_pos.mpr h12)
  linarith

/-- For every $\nu \in (0, 1]$, $b^2(\nu) \le b^2(0)$ (`\ref{b-range}` upper endpoint). -/
theorem maxBias_le_zero_of_isMinimaxDesign {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {ξ₀ ξ_ν : D}
    (hmin₀ : IsMinimaxDesign Ξ varObj maxBiasObj 0 ξ₀)
    (hmin_ν : IsMinimaxDesign Ξ varObj maxBiasObj ν ξ_ν) :
    maxBiasObj ξ_ν ≤ maxBiasObj ξ₀ :=
  maxBias_antitone_of_isMinimaxDesign hν0 hν1 hmin₀ hmin_ν

/-- For every $\nu \in [0, 1)$, $s^2(\nu) \le s^2(1)$ (`\ref{s-range}` upper endpoint). -/
theorem var_le_one_of_isMinimaxDesign {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) {ξ_ν ξ₁ : D}
    (hmin_ν : IsMinimaxDesign Ξ varObj maxBiasObj ν ξ_ν)
    (hmin₁ : IsMinimaxDesign Ξ varObj maxBiasObj 1 ξ₁) :
    varObj ξ_ν ≤ varObj ξ₁ :=
  var_monotone_of_isMinimaxDesign hν0 hν1 hmin_ν hmin₁

/-! ### Remark (`\label{counter}`): Flat Curves & Regression-Through-the-Origin Counterexample -/

/-- **Remark (`\label{counter}`, bias plateau)**: if $\nu^* \in [0, 1)$ satisfies
$b^2(\nu^*) \ge b^2(0)$, then both $\xi_{\nu^*}$ and $\xi_0$ are $\mathrm{RBB}(b^2(\nu^*))$
and therefore furnish the exact same minimum variance $s^2(\nu^*) = s^2(0)$. -/
theorem flat_curve_set_rbb_equal_var {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ν_star : ℝ} (hν0 : 0 ≤ ν_star) (hν1 : ν_star < 1) {ξ₀ ξ_star : D}
    (hmin₀ : IsMinimaxDesign Ξ varObj maxBiasObj 0 ξ₀)
    (hmin_star : IsMinimaxDesign Ξ varObj maxBiasObj ν_star ξ_star)
    (hge : maxBiasObj ξ₀ ≤ maxBiasObj ξ_star) :
    IsRBB Ξ varObj maxBiasObj (maxBiasObj ξ_star) ξ_star ∧
      IsRBB Ξ varObj maxBiasObj (maxBiasObj ξ_star) ξ₀ ∧
      varObj ξ_star = varObj ξ₀ := by
  have hrbb_star := isRBB_of_isMinimaxDesign_lt_one hν0 hν1 hmin_star
  have hrbb_zero := isRBB_of_ge_zero hmin₀ hge
  refine ⟨hrbb_star, hrbb_zero, ?_⟩
  exact le_antisymm (hrbb_star.2.2 ξ₀ hmin₀.1 hge) (hrbb_zero.2.2 ξ_star hmin_star.1 le_rfl)

/-- **Remark (`\label{counter}`, variance plateau)**: if $\nu^* \in (0, 1]$ satisfies
$s^2(\nu^*) \ge s^2(1)$, then both $\xi_{\nu^*}$ and $\xi_1$ are $\mathrm{RBV}(s^2(\nu^*))$
and therefore furnish the exact same minimum bias $b^2(\nu^*) = b^2(1)$. -/
theorem flat_curve_set_rbv_equal_bias {Ξ : Set D} {varObj maxBiasObj : D → ℝ}
    {ν_star : ℝ} (hν0 : 0 < ν_star) (hν1 : ν_star ≤ 1) {ξ₁ ξ_star : D}
    (hmin₁ : IsMinimaxDesign Ξ varObj maxBiasObj 1 ξ₁)
    (hmin_star : IsMinimaxDesign Ξ varObj maxBiasObj ν_star ξ_star)
    (hge : varObj ξ₁ ≤ varObj ξ_star) :
    IsRBV Ξ varObj maxBiasObj (varObj ξ_star) ξ_star ∧
      IsRBV Ξ varObj maxBiasObj (varObj ξ_star) ξ₁ ∧
      maxBiasObj ξ_star = maxBiasObj ξ₁ := by
  have hrbv_star := isRBV_of_isMinimaxDesign_pos hν0 hν1 hmin_star
  have hrbv_one := isRBV_of_ge_one hmin₁ hge
  refine ⟨hrbv_star, hrbv_one, ?_⟩
  exact le_antisymm (hrbv_star.2.2 ξ₁ hmin₁.1 hge) (hrbv_one.2.2 ξ_star hmin_star.1 le_rfl)

/-- **Boundary counterexample at $\nu = 1$**: in the objective family
$\mathrm{VAR}(\alpha) = 1/\alpha$, $\mathrm{MAXBIAS}(\alpha) = 1$ on $\alpha \in (0, 1/2]$, at
$\nu = 1$ the candidate $\alpha = 1/4$ minimizes $I_1(\alpha) = \mathrm{MAXBIAS}(\alpha) = 1$,
yet it does **not** solve `(B)` for $b^2(1) = 1$ because
$\mathrm{VAR}(1/4) = 4 > 2 = \mathrm{VAR}(1/2)$. (See `originRegressionCounterexample` in
`StraightLineExample.lean` for the concrete `Fin 3` regression-through-the-origin realization.) -/
theorem nuOneTieBreakCounterexample :
    let Ξ : Set ℝ := Set.Ioc (0 : ℝ) (1 / 2)
    let varObj : ℝ → ℝ := fun α ↦ 1 / α
    let maxBiasObj : ℝ → ℝ := fun _ ↦ 1
    IsMinimaxDesign Ξ varObj maxBiasObj 1 (1 / 4) ∧
      ¬ IsRBB Ξ varObj maxBiasObj (maxBiasObj (1 / 4)) (1 / 4) := by
  dsimp only
  refine ⟨⟨⟨by norm_num, by norm_num⟩, fun η _ ↦ by simp⟩, fun hrbb ↦ ?_⟩
  have hle := hrbb.2.2 (1 / 2) ⟨by norm_num, le_rfl⟩ le_rfl
  norm_num at hle

end BoundedLoss

end Papers.arxiv_2512_21806
