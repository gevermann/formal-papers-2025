module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Interpolative Metrics Are
   Not New: A Study of Generalized Contractions in b-Suprametric Spaces", arXiv:2506.11205,
   https://arxiv.org/abs/2506.11205v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SuprametricSpace.Basic

import Mathlib.Tactic

/-!
# Reduction of Interpolative Metrics to $b$-Metrics and Separating Suprametric Examples

This module formalizes the metric-hierarchy comparison results and separating examples from
Hassan Khandani, *Interpolative Metrics Are Not New: A Study of Generalized Contractions in
$b$-Suprametric Spaces* (`arXiv:2506.11205v1`), Section 2:

1. **Interpolative metrics are $b$-metrics**: every $(\alpha, c)$-interpolative metric with
   $0 < \alpha < 1$ and $c \ge 0$ is a $b$-metric with explicit index
   $s = \max(1 + c\alpha, 1 + c(1 - \alpha))$ and hence admits a $b$-metric constant $s \ge 1$
   (`exists_isBMetric_of_interpolative`, `isBMetric_max_of_interpolative_hypotheses`, and
   `isBMetric_of_interpolative_hypotheses`).
2. **Literal formula discrepancy counterexamples**: the printed piecewise formula
   $S(x, y) = \exp(x - y)$ for $x \ne y$ (and $0$ on the diagonal), which omits the absolute value
   around $x - y$, fails symmetry ($S(1, 0) \ne S(0, 1)$) and is therefore not a semimetric,
   suprametric, $b$-metric, or $b$-suprametric for any choice of parameters; moreover, the printed
   intermediate inequality comparing $\exp(x - z) + \exp(z - y) + \exp(x - z)\exp(z - y)$ with
   $S(x, z) + S(z, y) + S(x, z) S(z, y)$ for $x \ne y$ and arbitrary $z \in \mathbb{R}$ fails at
   $z = x$ (`literalExpDistance`, `literalExpDistance_asymmetric`,
   `not_isSemiMetric_literalExpDistance`, `not_isSuprametric_literalExpDistance`,
   `not_isBSuprametric_literalExpDistance`, and `not_forall_exp_sum_le_literalExpDistance`).
3. **Repaired Jleli--Samet suprametric witness**: restoring $|x - y|$ from Jleli and Samet (2018),
   Example 2.4 yields $S(x, y) = \exp(|x - y|)$ for $x \ne y$ and $S(x, x) = 0$ on $\mathbb{R}$,
   which is a complete $1$-suprametric (and $(1, 1)$-$b$-suprametric) that fails `BMetric.IsBMetric`
   for every constant $s \in \mathbb{R}$ (`jleliSametSuprametric`,
   `isSuprametric_one_jleliSametSuprametric`, `isBSuprametric_one_one_jleliSametSuprametric`,
   `not_isBMetric_jleliSametSuprametric`, `isComplete_jleliSametSuprametric`, and
   `exists_complete_suprametric_not_isBMetric`).

## Main declarations

- `Papers.arxiv_2506_11205.exists_isBMetric_of_interpolative`,
  `Papers.arxiv_2506_11205.isBMetric_max_of_interpolative_hypotheses`,
  `Papers.arxiv_2506_11205.isBMetric_of_interpolative_hypotheses`.
- `Papers.arxiv_2506_11205.literalExpDistance`,
  `Papers.arxiv_2506_11205.literalExpDistance_def`,
  `Papers.arxiv_2506_11205.literalExpDistance_of_ne`,
  `Papers.arxiv_2506_11205.literalExpDistance_self`,
  `Papers.arxiv_2506_11205.literalExpDistance_asymmetric`,
  `Papers.arxiv_2506_11205.not_isSemiMetric_literalExpDistance`,
  `Papers.arxiv_2506_11205.not_isBMetric_literalExpDistance`,
  `Papers.arxiv_2506_11205.not_isSuprametric_literalExpDistance`,
  `Papers.arxiv_2506_11205.not_isSuprametric_one_literalExpDistance`,
  `Papers.arxiv_2506_11205.not_isBSuprametric_literalExpDistance`,
  `Papers.arxiv_2506_11205.not_forall_exp_sum_le_literalExpDistance`.
- `Papers.arxiv_2506_11205.jleliSametSuprametric`,
  `Papers.arxiv_2506_11205.jleliSametSuprametric_def`,
  `Papers.arxiv_2506_11205.jleliSametSuprametric_of_ne`,
  `Papers.arxiv_2506_11205.jleliSametSuprametric_self`,
  `Papers.arxiv_2506_11205.jleliSametSuprametric_nonneg`,
  `Papers.arxiv_2506_11205.one_le_jleliSametSuprametric_of_ne`,
  `Papers.arxiv_2506_11205.jleliSametSuprametric_symm`,
  `Papers.arxiv_2506_11205.isSemiMetric_jleliSametSuprametric`,
  `Papers.arxiv_2506_11205.isSuprametric_one_jleliSametSuprametric`,
  `Papers.arxiv_2506_11205.isBSuprametric_one_one_jleliSametSuprametric`,
  `Papers.arxiv_2506_11205.not_isBMetric_jleliSametSuprametric`,
  `Papers.arxiv_2506_11205.isComplete_jleliSametSuprametric`,
  `Papers.arxiv_2506_11205.exists_complete_suprametric_not_isBMetric`.

## Source correspondence

- `manuscript.tex` (`arXiv:2506.11205v1`), Section 1.1 & Section 2:
  - Definition 1 (`\label{metrics}`, lines 161--196): `BMetric.IsSemiMetric`, `BMetric.IsBMetric`,
    `BMetric.IsStrongBMetric`, `BMetric.IsBSuprametric`, `BMetric.IsSuprametric`,
    `BMetric.IsStrongBSuprametric`, `BMetric.IsInterpolativeMetric`, `BMetric.ConvergesTo`,
    `BMetric.IsCauchySeq`, and `BMetric.IsComplete` (from
    `PaperLib.Topology.BMetricSpace.Basic` and `PaperLib.Topology.SuprametricSpace.Basic`).
  - Lemma 1 (`\label{not_new}`, lines 262--287): `exists_isBMetric_of_interpolative`,
    `isBMetric_max_of_interpolative_hypotheses`, and `isBMetric_of_interpolative_hypotheses`.
  - Example 1 (`\label{supexm}`, lines 289--305):
    - Counterexamples for the literal printed formula: `literalExpDistance`,
      `literalExpDistance_def`, `literalExpDistance_of_ne`, `literalExpDistance_self`,
      `literalExpDistance_asymmetric`, `not_isSemiMetric_literalExpDistance`,
      `not_isBMetric_literalExpDistance`, `not_isSuprametric_literalExpDistance`,
      `not_isSuprametric_one_literalExpDistance`, `not_isBSuprametric_literalExpDistance`, and
      `not_forall_exp_sum_le_literalExpDistance`.
    - Repaired separating witness: `jleliSametSuprametric`, `jleliSametSuprametric_def`,
      `jleliSametSuprametric_of_ne`, `jleliSametSuprametric_self`, `jleliSametSuprametric_nonneg`,
      `one_le_jleliSametSuprametric_of_ne`, `jleliSametSuprametric_symm`,
      `isSemiMetric_jleliSametSuprametric`, `isSuprametric_one_jleliSametSuprametric`,
      `isBSuprametric_one_one_jleliSametSuprametric`, `not_isBMetric_jleliSametSuprametric`,
      `isComplete_jleliSametSuprametric`, and `exists_complete_suprametric_not_isBMetric`.

## Formalization Notes

- **Example 1 (`\label{supexm}`, `manuscript.tex` lines 290--304, `arXiv:2506.11205v1`)**:
  The displayed definition writes $S(x, y) = \exp(x - y)$ for $x \ne y$ and $0$ otherwise, omitting
  the absolute value present in the cited source (Jleli and Samet, 2018, Example 2.4). Without the
  absolute value, $S(1, 0) = e \ne e^{-1} = S(0, 1)$, so $S$ fails symmetry and is not a semimetric,
  suprametric, or $b$-suprametric (`not_isSemiMetric_literalExpDistance`,
  `not_isSuprametric_literalExpDistance`, `not_isBSuprametric_literalExpDistance`).
  In addition, the displayed chain on lines 301--302 asserts
  $\exp(x - z) + \exp(z - y) + \exp(x - z)\exp(z - y) \le S(x, z) + S(z, y) + S(x, z) S(z, y)$
  for all $x \ne y$ and $z \in \mathbb{R}$, which fails when $z = x$ or $z = y$ since $S(x, x) = 0$
  whereas $\exp(0) = 1$ (`not_forall_exp_sum_le_literalExpDistance`). Restoring $|x - y|$
  (`jleliSametSuprametric`) and verifying the diagonal cases $z = x$ and $z = y$ separately
  recovers a complete $1$-suprametric (and $(1, 1)$-$b$-suprametric) on $\mathbb{R}$ that is not an
  $s$-$b$-metric for any $s \in \mathbb{R}$ (`isSuprametric_one_jleliSametSuprametric`,
  `not_isBMetric_jleliSametSuprametric`, `isComplete_jleliSametSuprametric`).
-/

public section

namespace Papers.arxiv_2506_11205

open Filter BMetric PaperLib.BMetric
open scoped Topology

/-! ### Reduction of Interpolative Metrics to $b$-Metrics -/

section InterpolativeReduction

variable {X : Type*} {α c : ℝ} {Δ : X → X → ℝ}

/-- Every $(\alpha, c)$-interpolative metric is a $b$-metric for some constant $s \ge 1$. -/
theorem exists_isBMetric_of_interpolative (hΔ : IsInterpolativeMetric α c Δ) :
    ∃ s ≥ 1, IsBMetric s Δ :=
  hΔ.exists_isBMetric

/-- Explicit-index form of the reduction of $(\alpha, c)$-interpolative metrics to $b$-metrics:
given $0 < \alpha < 1$, $c \ge 0$, a semimetric $\Delta$ on $X$, and the $(\alpha, c)$-interpolative
triangle inequality, $\Delta$ is a $b$-metric with index
$s = \max(1 + c\alpha, 1 + c(1 - \alpha))$. -/
theorem isBMetric_max_of_interpolative_hypotheses
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c) (hsemi : IsSemiMetric Δ)
    (htri : ∀ x y z, Δ x y ≤ Δ x z + Δ z y + c * (Δ x z ^ α * Δ z y ^ (1 - α))) :
    IsBMetric (max (1 + c * α) (1 + c * (1 - α))) Δ :=
  (isInterpolativeMetric_iff.mpr ⟨hα0, hα1, hc, hsemi, htri⟩).isBMetric

/-- Unpacked-hypothesis form of the reduction of $(\alpha, c)$-interpolative metrics to $b$-metrics:
given $0 < \alpha < 1$, $c \ge 0$, a semimetric $\Delta$ on $X$, and the $(\alpha, c)$-interpolative
triangle inequality, there exists $s \ge 1$ such that $\Delta$ is an $s$-$b$-metric. -/
theorem isBMetric_of_interpolative_hypotheses
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c) (hsemi : IsSemiMetric Δ)
    (htri : ∀ x y z, Δ x y ≤ Δ x z + Δ z y + c * (Δ x z ^ α * Δ z y ^ (1 - α))) :
    ∃ s ≥ 1, IsBMetric s Δ :=
  (isInterpolativeMetric_iff.mpr ⟨hα0, hα1, hc, hsemi, htri⟩).exists_isBMetric

end InterpolativeReduction

/-! ### Discrepancy Analysis for the Literal Asymmetric Exponential Formula -/

section LiteralExpDistance

/-- The literal piecewise function $S(x, y) = \exp(x - y)$ for $x \ne y$ and $S(x, x) = 0$ on
$\mathbb{R}$, omitting the absolute value around $x - y$. -/
noncomputable def literalExpDistance (x y : ℝ) : ℝ :=
  if x ≠ y then Real.exp (x - y) else 0

/-- Definitional unfolding of `literalExpDistance`. -/
lemma literalExpDistance_def (x y : ℝ) :
    literalExpDistance x y = if x ≠ y then Real.exp (x - y) else 0 := by rfl

/-- Off-diagonal evaluation of `literalExpDistance`. -/
@[simp, grind =]
lemma literalExpDistance_of_ne {x y : ℝ} (h : x ≠ y) :
    literalExpDistance x y = Real.exp (x - y) := by
  simp [literalExpDistance_def, h]

/-- Diagonal evaluation of `literalExpDistance`. -/
@[simp, grind =]
lemma literalExpDistance_self (x : ℝ) : literalExpDistance x x = 0 := by
  simp [literalExpDistance_def]

/-- Asymmetry of `literalExpDistance`: evaluating at $(1, 0)$ and $(0, 1)$ gives
$\exp(1) \ne \exp(-1)$. -/
theorem literalExpDistance_asymmetric :
    literalExpDistance 1 0 ≠ literalExpDistance 0 1 := by
  have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  rw [literalExpDistance_of_ne h10, literalExpDistance_of_ne h01]
  intro heq
  have hlin := Real.exp_injective heq
  norm_num at hlin

/-- Because `literalExpDistance` is asymmetric, it is not a semimetric on $\mathbb{R}$. -/
theorem not_isSemiMetric_literalExpDistance : ¬ IsSemiMetric literalExpDistance := by
  intro h
  exact literalExpDistance_asymmetric (h.symm 1 0)

/-- `literalExpDistance` is not an $s$-$b$-metric for any constant $s \in \mathbb{R}$. -/
theorem not_isBMetric_literalExpDistance (s : ℝ) : ¬ IsBMetric s literalExpDistance := by
  intro h
  exact literalExpDistance_asymmetric (h.2.2.2.1 1 0)

/-- `literalExpDistance` is not a $c$-suprametric for any constant $c \in \mathbb{R}$. -/
theorem not_isSuprametric_literalExpDistance (c : ℝ) : ¬ IsSuprametric c literalExpDistance := by
  intro h
  exact not_isSemiMetric_literalExpDistance h.isSemiMetric

/-- In particular, `literalExpDistance` is not a $1$-suprametric on $\mathbb{R}$. -/
theorem not_isSuprametric_one_literalExpDistance : ¬ IsSuprametric 1 literalExpDistance :=
  not_isSuprametric_literalExpDistance 1

/-- `literalExpDistance` is not an $(s, c)$-$b$-suprametric for any parameters
$s, c \in \mathbb{R}$. -/
theorem not_isBSuprametric_literalExpDistance (s c : ℝ) :
    ¬ IsBSuprametric s c literalExpDistance := by
  intro h
  exact not_isSemiMetric_literalExpDistance h.isSemiMetric

/-- The intermediate inequality
$\exp(x - z) + \exp(z - y) + \exp(x - z)\exp(z - y) \le S(x, z) + S(z, y) + S(x, z) S(z, y)$
does not hold for all $x \ne y$ and arbitrary $z \in \mathbb{R}$: at $x = 1$, $y = 0$, $z = 1$,
$S(1, 1) = 0$ whereas $\exp(0) = 1 > 0$. -/
theorem not_forall_exp_sum_le_literalExpDistance :
    ¬ ∀ x y z : ℝ, x ≠ y →
      Real.exp (x - z) + Real.exp (z - y) + Real.exp (x - z) * Real.exp (z - y) ≤
        literalExpDistance x z + literalExpDistance z y +
          literalExpDistance x z * literalExpDistance z y := by
  intro h
  have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hinst := h 1 0 1 h10
  rw [literalExpDistance_self, literalExpDistance_of_ne h10, sub_self, sub_zero,
    Real.exp_zero] at hinst
  linarith [Real.exp_pos 1]

end LiteralExpDistance

/-! ### Repaired Jleli--Samet Suprametric Separating Witness -/

section JleliSametSuprametric

/-- The Jleli--Samet piecewise exponential distance $S(x, y) = \exp(|x - y|)$ for $x \ne y$ and
$S(x, x) = 0$ on $\mathbb{R}$, restoring the absolute value in $|x - y|$. -/
noncomputable def jleliSametSuprametric (x y : ℝ) : ℝ :=
  if x ≠ y then Real.exp |x - y| else 0

/-- Definitional unfolding of `jleliSametSuprametric`. -/
lemma jleliSametSuprametric_def (x y : ℝ) :
    jleliSametSuprametric x y = if x ≠ y then Real.exp |x - y| else 0 := by rfl

/-- Off-diagonal evaluation of `jleliSametSuprametric`. -/
@[simp, grind =]
lemma jleliSametSuprametric_of_ne {x y : ℝ} (h : x ≠ y) :
    jleliSametSuprametric x y = Real.exp |x - y| := by
  simp [jleliSametSuprametric_def, h]

/-- Diagonal evaluation of `jleliSametSuprametric`. -/
@[simp, grind =]
lemma jleliSametSuprametric_self (x : ℝ) : jleliSametSuprametric x x = 0 := by
  simp [jleliSametSuprametric_def]

/-- `jleliSametSuprametric` takes nonnegative values on $\mathbb{R}$. -/
lemma jleliSametSuprametric_nonneg (x y : ℝ) : 0 ≤ jleliSametSuprametric x y := by
  by_cases h : x = y
  · rw [h, jleliSametSuprametric_self]
  · rw [jleliSametSuprametric_of_ne h]
    exact (Real.exp_pos _).le

/-- Distinct points in $(\mathbb{R}, \mathrm{jleliSametSuprametric})$ are at distance at least $1$.
-/
lemma one_le_jleliSametSuprametric_of_ne {x y : ℝ} (h : x ≠ y) :
    1 ≤ jleliSametSuprametric x y := by
  rw [jleliSametSuprametric_of_ne h]
  exact Real.one_le_exp (abs_nonneg (x - y))

/-- Symmetry of `jleliSametSuprametric`. -/
lemma jleliSametSuprametric_symm (x y : ℝ) :
    jleliSametSuprametric x y = jleliSametSuprametric y x := by
  by_cases h : x = y
  · rw [h]
  · rw [jleliSametSuprametric_of_ne h, jleliSametSuprametric_of_ne (Ne.symm h), abs_sub_comm]

/-- `jleliSametSuprametric` is a semimetric on $\mathbb{R}$. -/
theorem isSemiMetric_jleliSametSuprametric : IsSemiMetric jleliSametSuprametric := by
  refine isSemiMetric_iff.mpr
    ⟨jleliSametSuprametric_nonneg, fun x y ↦ ⟨fun h0 ↦ ?_, fun hxy ↦ ?_⟩,
      jleliSametSuprametric_symm⟩
  · by_contra hne
    rw [jleliSametSuprametric_of_ne hne] at h0
    exact (Real.exp_ne_zero _) h0
  · rw [hxy, jleliSametSuprametric_self]

/-- `jleliSametSuprametric` is a suprametric on $\mathbb{R}$ with constant $c = 1$. -/
theorem isSuprametric_one_jleliSametSuprametric : IsSuprametric 1 jleliSametSuprametric := by
  refine isSuprametric_iff.mpr ⟨zero_le_one, isSemiMetric_jleliSametSuprametric, fun x y z ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [jleliSametSuprametric_self]
    have h1 : 0 ≤ jleliSametSuprametric x z := jleliSametSuprametric_nonneg x z
    have h2 : 0 ≤ jleliSametSuprametric z x := jleliSametSuprametric_nonneg z x
    positivity
  · by_cases hxz : x = z
    · subst hxz
      simp [jleliSametSuprametric_of_ne hxy]
    · by_cases hzy : z = y
      · subst hzy
        simp [jleliSametSuprametric_of_ne hxy]
      · rw [jleliSametSuprametric_of_ne hxy, jleliSametSuprametric_of_ne hxz,
          jleliSametSuprametric_of_ne hzy]
        have htri : |x - y| ≤ |x - z| + |z - y| := abs_sub_le x z y
        have hexp : Real.exp |x - y| ≤ Real.exp |x - z| * Real.exp |z - y| := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr htri
        have hpos1 : 0 ≤ Real.exp |x - z| := (Real.exp_pos _).le
        have hpos2 : 0 ≤ Real.exp |z - y| := (Real.exp_pos _).le
        linarith

/-- `jleliSametSuprametric` is a $b$-suprametric on $\mathbb{R}$ with parameters
$s = 1$ and $c = 1$. -/
theorem isBSuprametric_one_one_jleliSametSuprametric :
    IsBSuprametric 1 1 jleliSametSuprametric :=
  isSuprametric_one_jleliSametSuprametric.isBSuprametric_one

/-- `jleliSametSuprametric` is not an $s$-$b$-metric on $\mathbb{R}$ for any constant
$s \in \mathbb{R}$: for $s \ge 1$ and $t = \log(2s + 1) > 0$, evaluating the $b$-triangle
inequality at $(0, 2t, t)$ yields $(2s + 1)^2 \le 2s(2s + 1)$, a contradiction. -/
theorem not_isBMetric_jleliSametSuprametric (s : ℝ) :
    ¬ IsBMetric s jleliSametSuprametric := by
  intro hd
  have hs : 1 ≤ s := hd.1
  have h2s1_pos : 0 < 2 * s + 1 := by linarith
  have h2s1_gt_one : 1 < 2 * s + 1 := by linarith
  set t : ℝ := Real.log (2 * s + 1)
  have ht_pos : 0 < t := Real.log_pos h2s1_gt_one
  have h0_2t : (0 : ℝ) ≠ 2 * t := by linarith
  have h0_t : (0 : ℝ) ≠ t := by linarith
  have ht_2t : t ≠ 2 * t := by linarith
  have htri := hd.2.2.2.2 0 (2 * t) t
  rw [jleliSametSuprametric_of_ne h0_2t, jleliSametSuprametric_of_ne h0_t,
    jleliSametSuprametric_of_ne ht_2t] at htri
  have habs0_2t : |(0 : ℝ) - 2 * t| = t + t := by
    rw [zero_sub, abs_neg, abs_of_pos (by linarith), two_mul]
  have habs0_t : |(0 : ℝ) - t| = t := by
    rw [zero_sub, abs_neg, abs_of_pos ht_pos]
  have habst_2t : |t - 2 * t| = t := by
    have hsub : t - 2 * t = -t := by ring
    rw [hsub, abs_neg, abs_of_pos ht_pos]
  rw [habs0_2t, habs0_t, habst_2t, Real.exp_add, Real.exp_log h2s1_pos] at htri
  nlinarith

/-- Completeness of $(\mathbb{R}, \mathrm{jleliSametSuprametric})$: every Cauchy sequence is
eventually constant because distinct points have distance at least $1$, and hence converges to its
eventual value. -/
theorem isComplete_jleliSametSuprametric : IsComplete jleliSametSuprametric := by
  rw [isComplete_iff]
  intro u hu
  obtain ⟨N, hN⟩ := (isCauchySeq_iff.mp hu) (1 / 2) (by norm_num)
  refine ⟨u N, convergesTo_iff.mpr ?_⟩
  have heq : ∀ n ≥ N, jleliSametSuprametric (u n) (u N) = 0 := by
    intro n hn
    by_cases hne : u n = u N
    · rw [hne, jleliSametSuprametric_self]
    · have hge : 1 ≤ jleliSametSuprametric (u n) (u N) := one_le_jleliSametSuprametric_of_ne hne
      have hlt : jleliSametSuprametric (u n) (u N) < 1 / 2 := hN n hn N le_rfl
      linarith
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (heq n hn).symm⟩)

/-- Separating witness summary: there exists a complete $1$-suprametric (and
$(1, 1)$-$b$-suprametric) on $\mathbb{R}$ that fails to be an $s$-$b$-metric for every constant
$s \in \mathbb{R}$. -/
theorem exists_complete_suprametric_not_isBMetric :
    ∃ S : ℝ → ℝ → ℝ,
      IsSuprametric 1 S ∧ IsBSuprametric 1 1 S ∧ IsComplete S ∧ ∀ s : ℝ, ¬ IsBMetric s S :=
  ⟨jleliSametSuprametric, isSuprametric_one_jleliSametSuprametric,
    isBSuprametric_one_one_jleliSametSuprametric, isComplete_jleliSametSuprametric,
    not_isBMetric_jleliSametSuprametric⟩

end JleliSametSuprametric

end Papers.arxiv_2506_11205
