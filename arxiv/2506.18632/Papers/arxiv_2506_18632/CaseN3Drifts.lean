module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.Defs
public import Papers.arxiv_2506_18632.Bernstein

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 3`: One-Step and Two-Step Drift Polynomials and Positivity Certificates

Formalizes the `n = 3` drift expressions and rational transition weights from Section 4.2
(`eq:driftS1`, `eq:trans1000`, `eq:1step1000`, `eq:trans0000`, `eq:I0`, `eq:-21000`, `eq:lb0000`)
together with the algebraic comparison inequalities and two-step polynomial positivity proofs from
Appendices 6.2–6.5 of Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`), certified on
`[0, 1/2]^2 \ {(0, 0)}` via bivariate Bernstein positivity certificates. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

/-! ### Part 1: One-Step Drift Expressions for `n = 3` (`Section 4.2`) -/

section OneStepDriftsN3

/-- Exact one-step drift $\mathbb{E}[\Delta\tilde{j} \mid f_t \in S_1]$ for `n = 3`
(`eq:driftS1`, `Ergodicity.tex:609`). -/
noncomputable def driftN3_S1 (ε₀ ε₁ : ℝ) : ℝ :=
  -1 + ε₀ + 2 * ε₁ + ε₀ ^ 2 + 3 * ε₁ ^ 2 * (1 - ε₁) + ε₀ * ε₁ * (1 - ε₀) +
    ε₁ ^ 4 + ε₀ ^ 3 * ε₁ + (ε₀ + ε₁) ^ 3 / (1 - ε₀ - ε₁)

theorem driftN3_S1_def (ε₀ ε₁ : ℝ) :
    driftN3_S1 ε₀ ε₁ =
      -1 + ε₀ + 2 * ε₁ + ε₀ ^ 2 + 3 * ε₁ ^ 2 * (1 - ε₁) + ε₀ * ε₁ * (1 - ε₀) +
        ε₁ ^ 4 + ε₀ ^ 3 * ε₁ + (ε₀ + ε₁) ^ 3 / (1 - ε₀ - ε₁) := by
  exact rfl

/-- Exact one-step drift $\mathbb{E}[\Delta\tilde{j} \mid f_t = (1, 0, 0, 0)]$ for `n = 3`
(`eq:1step1000`, `Ergodicity.tex:642`). -/
noncomputable def driftN3_1000 (ε₀ ε₁ : ℝ) : ℝ :=
  -1 - ε₀ + ε₁ + ε₀ ^ 2 + ε₁ ^ 2 + 2 * ε₀ * ε₁ + 2 * ε₀ ^ 3 + 2 * ε₀ * ε₁ ^ 2 -
    ε₀ ^ 4 - ε₀ * ε₁ ^ 3 + (ε₀ + ε₁) ^ 3 / (1 - ε₀ - ε₁)

theorem driftN3_1000_def (ε₀ ε₁ : ℝ) :
    driftN3_1000 ε₀ ε₁ =
      -1 - ε₀ + ε₁ + ε₀ ^ 2 + ε₁ ^ 2 + 2 * ε₀ * ε₁ + 2 * ε₀ ^ 3 + 2 * ε₀ * ε₁ ^ 2 -
        ε₀ ^ 4 - ε₀ * ε₁ ^ 3 + (ε₀ + ε₁) ^ 3 / (1 - ε₀ - ε₁) := by
  exact rfl

/-- Lower bound $I_0$ on the one-step drift $\mathbb{E}[\Delta\tilde{j} \mid f_t = (0, 0, 0, 0)]$
for `n = 3` (`eq:I0`, `Ergodicity.tex:696`). -/
noncomputable def I0_N3 (ε₀ ε₁ : ℝ) : ℝ :=
  -1 - ε₀ + ε₁ - ε₀ ^ 2 + ε₁ ^ 2 + 3 * ε₀ * ε₁ + 6 * ε₀ ^ 3 + 2 * ε₀ ^ 2 * ε₁ -
    3 * ε₀ ^ 4 - 3 * ε₀ ^ 3 * ε₁ + (ε₀ + ε₁) ^ 3 / (1 - ε₀ - ε₁)

theorem I0_N3_def (ε₀ ε₁ : ℝ) :
    I0_N3 ε₀ ε₁ =
      -1 - ε₀ + ε₁ - ε₀ ^ 2 + ε₁ ^ 2 + 3 * ε₀ * ε₁ + 6 * ε₀ ^ 3 + 2 * ε₀ ^ 2 * ε₁ -
        3 * ε₀ ^ 4 - 3 * ε₀ ^ 3 * ε₁ + (ε₀ + ε₁) ^ 3 / (1 - ε₀ - ε₁) := by
  exact rfl

private def polyN3_S1_int : List (List ℤ) :=
  [ [0, 2, 1, -5, 4, -1],
    [1, -2, -1, 3, -1],
    [0, 0, 1],
    [0, 2, -1],
    [0, -1] ]

private lemma evalPoly2Int_polyN3_S1 (ε₀ ε₁ : ℝ) (hr : 1 - ε₀ - ε₁ ≠ 0) :
    Polynomial.evalPoly2Int polyN3_S1_int ε₀ ε₁ =
      (1 - ε₀ - ε₁) * (driftN3_S1 ε₀ ε₁ + 1) := by
  simp only [polyN3_S1_int, Polynomial.evalPoly2Int_cons, Polynomial.evalPoly2Int_nil,
    Polynomial.evalPoly1Int_cons, Polynomial.evalPoly1Int_nil]
  norm_num
  rw [driftN3_S1_def]
  field_simp [hr]
  ring

/-- Strict one-step drift inequality `-1 < driftN3_S1 ε₀ ε₁` on `[0, 1/2]^2 \ {(0, 0)}` with
`r > 0` (`eq:driftS1`, `Ergodicity.tex:609`). -/
theorem driftN3_S1_gt_neg_one {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    -(1 : ℝ) < driftN3_S1 ε₀ ε₁ := by
  have hr' : 0 < 1 - ε₀ - ε₁ := by simpa [rParam_eq] using hr
  have hpos : 0 < Polynomial.evalPoly2Int polyN3_S1_int ε₀ ε₁ :=
    evalPoly2Int_pos_halfBox_punctured (by decide) h0a h0b h1a h1b hne
  rw [evalPoly2Int_polyN3_S1 ε₀ ε₁ hr'.ne'] at hpos
  have hsub : 0 < driftN3_S1 ε₀ ε₁ + 1 := pos_of_mul_pos_right hpos hr'.le
  linarith

end OneStepDriftsN3

/-! ### Part 2: Dominance of `driftN3_S1` over `I0_N3` and `driftN3_1000` (`Appendices 6.3–6.4`) -/

section DriftComparisonsN3

/-- Exact sum-of-squares decomposition from Appendix 6.3 (`\label{sec:cn3ft0}`,
`Ergodicity.tex:828-831`) for `driftN3_S1 ε₀ ε₁ - I0_N3 ε₀ ε₁`. -/
theorem driftN3_S1_sub_I0 {ε₀ ε₁ : ℝ} (hr : rParam ε₀ ε₁ ≠ 0) :
    driftN3_S1 ε₀ ε₁ - I0_N3 ε₀ ε₁ =
      (1 / 4 : ℝ) * ε₀ + (1 / 4 : ℝ) * ε₁ + ε₁ ^ 2 + (ε₀ - ε₁) ^ 2 + ε₁ ^ 4 +
        4 * ε₀ ^ 3 * ε₁ + 3 * ε₀ ^ 4 +
        3 * ε₁ * (1 / 4 - ε₁ ^ 2) + 3 * ε₀ * (1 / 4 - ε₀ * ε₁) +
        4 * ε₀ * (1 / 4 - ε₀ ^ 2) + 2 * ε₀ ^ 2 * (1 / 2 - ε₀) := by
  have hr' : 1 - ε₀ - ε₁ ≠ 0 := by simpa [rParam_eq] using hr
  rw [driftN3_S1_def, I0_N3_def]
  field_simp [hr']
  ring

/-- Appendix 6.3: `I0_N3 ε₀ ε₁ ≤ driftN3_S1 ε₀ ε₁` for
`0 ≤ ε₀ ≤ 1/2`, `0 ≤ ε₁ ≤ 1/2`, and `0 < rParam ε₀ ε₁`. -/
theorem driftN3_I0_le_driftN3_S1 {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hr : 0 < rParam ε₀ ε₁) :
    I0_N3 ε₀ ε₁ ≤ driftN3_S1 ε₀ ε₁ := by
  have hdiff := driftN3_S1_sub_I0 hr.ne'
  have hb1 : 0 ≤ 1 / 4 - ε₁ ^ 2 := by nlinarith
  have hb2 : 0 ≤ 1 / 4 - ε₀ * ε₁ := by nlinarith
  have hb3 : 0 ≤ 1 / 4 - ε₀ ^ 2 := by nlinarith
  have hb4 : 0 ≤ 1 / 2 - ε₀ := by linarith
  have hsq : 0 ≤ (ε₀ - ε₁) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ (1 / 4 : ℝ) * ε₀ + (1 / 4 : ℝ) * ε₁ + ε₁ ^ 2 + (ε₀ - ε₁) ^ 2 + ε₁ ^ 4 +
      4 * ε₀ ^ 3 * ε₁ + 3 * ε₀ ^ 4 +
      3 * ε₁ * (1 / 4 - ε₁ ^ 2) + 3 * ε₀ * (1 / 4 - ε₀ * ε₁) +
      4 * ε₀ * (1 / 4 - ε₀ ^ 2) + 2 * ε₀ ^ 2 * (1 / 2 - ε₀) := by positivity
  linarith

/-- Strict version of Appendix 6.3: `I0_N3 ε₀ ε₁ < driftN3_S1 ε₀ ε₁` on
`[0, 1/2]^2 \ {(0, 0)}` with `0 < rParam ε₀ ε₁`. -/
theorem driftN3_I0_lt_driftN3_S1 {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    I0_N3 ε₀ ε₁ < driftN3_S1 ε₀ ε₁ := by
  have hdiff := driftN3_S1_sub_I0 hr.ne'
  have hb1 : 0 ≤ 1 / 4 - ε₁ ^ 2 := by nlinarith
  have hb2 : 0 ≤ 1 / 4 - ε₀ * ε₁ := by nlinarith
  have hb3 : 0 ≤ 1 / 4 - ε₀ ^ 2 := by nlinarith
  have hb4 : 0 ≤ 1 / 2 - ε₀ := by linarith
  have hsq : 0 ≤ (ε₀ - ε₁) ^ 2 := sq_nonneg _
  have hlin : 0 < (1 / 4 : ℝ) * ε₀ + (1 / 4 : ℝ) * ε₁ := by
    rcases hne with h0 | h1
    · have : 0 < ε₀ := lt_of_le_of_ne h0a (Ne.symm h0); linarith
    · have : 0 < ε₁ := lt_of_le_of_ne h1a (Ne.symm h1); linarith
  have hrest : 0 ≤ ε₁ ^ 2 + (ε₀ - ε₁) ^ 2 + ε₁ ^ 4 +
      4 * ε₀ ^ 3 * ε₁ + 3 * ε₀ ^ 4 +
      3 * ε₁ * (1 / 4 - ε₁ ^ 2) + 3 * ε₀ * (1 / 4 - ε₀ * ε₁) +
      4 * ε₀ * (1 / 4 - ε₀ ^ 2) + 2 * ε₀ ^ 2 * (1 / 2 - ε₀) := by positivity
  linarith

/-- Exact decomposition from Appendix 6.4 (`\label{sec:cn3ft1}`, `Ergodicity.tex:847-849`) for
`driftN3_S1 ε₀ ε₁ - driftN3_1000 ε₀ ε₁`. -/
theorem driftN3_S1_sub_driftN3_1000 {ε₀ ε₁ : ℝ} (hr : rParam ε₀ ε₁ ≠ 0) :
    driftN3_S1 ε₀ ε₁ - driftN3_1000 ε₀ ε₁ =
      (1 / 2 : ℝ) * ε₀ + 2 * ε₁ ^ 2 + ε₁ ^ 4 + ε₀ ^ 3 * ε₁ + ε₀ ^ 4 + ε₀ * ε₁ ^ 3 +
        3 * ε₁ * (1 / 4 - ε₁ ^ 2) + ε₀ * (1 / 2 - ε₁) +
        ε₁ * (1 / 4 - ε₀ ^ 2) + 2 * ε₀ * (1 / 4 - ε₀ ^ 2) +
        2 * ε₀ * (1 / 4 - ε₁ ^ 2) := by
  have hr' : 1 - ε₀ - ε₁ ≠ 0 := by simpa [rParam_eq] using hr
  rw [driftN3_S1_def, driftN3_1000_def]
  field_simp [hr']
  ring

/-- Appendix 6.4: `driftN3_1000 ε₀ ε₁ ≤ driftN3_S1 ε₀ ε₁` for
`0 ≤ ε₀ ≤ 1/2`, `0 ≤ ε₁ ≤ 1/2`, and `0 < rParam ε₀ ε₁`. -/
theorem driftN3_1000_le_driftN3_S1 {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hr : 0 < rParam ε₀ ε₁) :
    driftN3_1000 ε₀ ε₁ ≤ driftN3_S1 ε₀ ε₁ := by
  have hdiff := driftN3_S1_sub_driftN3_1000 hr.ne'
  have hb1 : 0 ≤ 1 / 4 - ε₁ ^ 2 := by nlinarith
  have hb2 : 0 ≤ 1 / 2 - ε₁ := by linarith
  have hb3 : 0 ≤ 1 / 4 - ε₀ ^ 2 := by nlinarith
  have hpos : 0 ≤ (1 / 2 : ℝ) * ε₀ + 2 * ε₁ ^ 2 + ε₁ ^ 4 + ε₀ ^ 3 * ε₁ + ε₀ ^ 4 +
      ε₀ * ε₁ ^ 3 + 3 * ε₁ * (1 / 4 - ε₁ ^ 2) + ε₀ * (1 / 2 - ε₁) +
      ε₁ * (1 / 4 - ε₀ ^ 2) + 2 * ε₀ * (1 / 4 - ε₀ ^ 2) +
      2 * ε₀ * (1 / 4 - ε₁ ^ 2) := by positivity
  linarith

/-- Strict version of Appendix 6.4:
`driftN3_1000 ε₀ ε₁ < driftN3_S1 ε₀ ε₁` on `[0, 1/2]^2 \ {(0, 0)}` with `0 < rParam ε₀ ε₁`. -/
theorem driftN3_1000_lt_driftN3_S1 {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    driftN3_1000 ε₀ ε₁ < driftN3_S1 ε₀ ε₁ := by
  have hdiff := driftN3_S1_sub_driftN3_1000 hr.ne'
  have hb1 : 0 ≤ 1 / 4 - ε₁ ^ 2 := by nlinarith
  have hb2 : 0 ≤ 1 / 2 - ε₁ := by linarith
  have hb3 : 0 ≤ 1 / 4 - ε₀ ^ 2 := by nlinarith
  have hlead : 0 < (1 / 2 : ℝ) * ε₀ + 2 * ε₁ ^ 2 := by
    rcases hne with h0 | h1
    · have : 0 < ε₀ := lt_of_le_of_ne h0a (Ne.symm h0); positivity
    · have : 0 < ε₁ := lt_of_le_of_ne h1a (Ne.symm h1); positivity
  have hrest : 0 ≤ ε₁ ^ 4 + ε₀ ^ 3 * ε₁ + ε₀ ^ 4 + ε₀ * ε₁ ^ 3 +
      3 * ε₁ * (1 / 4 - ε₁ ^ 2) + ε₀ * (1 / 2 - ε₁) +
      ε₁ * (1 / 4 - ε₀ ^ 2) + 2 * ε₀ * (1 / 4 - ε₀ ^ 2) +
      2 * ε₀ * (1 / 4 - ε₁ ^ 2) := by positivity
  linarith

end DriftComparisonsN3

/-! ### Part 3: Transition Weights and Two-Step Drift from `(1, 0, 0, 0)` (`Appendix 6.2`) -/

section TwoStep1000N3

/-- Transition probability $\mathbb{P}(f_{t+1} \in S_1 \mid f_t = (1, 0, 0, 0))$
(`eq:trans1000`, `Mathematica.tex:95-99`). -/
noncomputable def probN3_1000_S1 (ε₀ ε₁ : ℝ) : ℝ :=
  (ε₀ * ε₁ + ε₀ * ε₁ * (1 - ε₁) + ε₀ ^ 2 * ε₁ + (1 - ε₀) * (1 + ε₀ + ε₀ ^ 2) +
    (1 + (ε₀ + ε₁) + (ε₀ + ε₁) ^ 2) * ε₁ + (1 + (ε₀ + ε₁)) * ε₁ * ε₀ +
    ε₁ * ε₀ ^ 2) * (1 - ε₀ - ε₁) +
    ((ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ + (ε₀ + ε₁) * ε₁ * ε₀ ^ 2)

/-- Transition probability $\mathbb{P}(f_{t+1} = (1, 0, 0, 0) \mid f_t = (1, 0, 0, 0))$
(`eq:trans1000`, `Mathematica.tex:106-109`). -/
noncomputable def probN3_1000_1000 (ε₀ ε₁ : ℝ) : ℝ :=
  ε₁ * ((1 - ε₁) ^ 2 * ε₀ + (1 - ε₁) * ε₀ ^ 2 + ε₀ ^ 3) * (1 - ε₀ - ε₁) +
    (1 - ε₀) * ε₀ ^ 3 * (1 - ε₀ - ε₁) + ε₁ * ε₀ ^ 3

/-- Transition probability $\mathbb{P}(f_{t+1} = (0, 0, 0, 0) \mid f_t = (1, 0, 0, 0))$
(`eq:trans1000`, `Mathematica.tex:116-118`). -/
noncomputable def probN3_1000_0000 (ε₀ ε₁ : ℝ) : ℝ :=
  ((1 - ε₁) ^ 3 * ε₀ + (1 - ε₁) ^ 2 * ε₀ ^ 2 + (1 - ε₁) * ε₀ ^ 3 + ε₀ ^ 4) *
    (1 - ε₀ - ε₁) + ε₀ ^ 4

theorem probN3_1000_S1_def (ε₀ ε₁ : ℝ) :
    probN3_1000_S1 ε₀ ε₁ =
      (ε₀ * ε₁ + ε₀ * ε₁ * (1 - ε₁) + ε₀ ^ 2 * ε₁ + (1 - ε₀) * (1 + ε₀ + ε₀ ^ 2) +
        (1 + (ε₀ + ε₁) + (ε₀ + ε₁) ^ 2) * ε₁ + (1 + (ε₀ + ε₁)) * ε₁ * ε₀ +
        ε₁ * ε₀ ^ 2) * (1 - ε₀ - ε₁) +
        ((ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ + (ε₀ + ε₁) * ε₁ * ε₀ ^ 2) := by
  exact rfl

theorem probN3_1000_1000_def (ε₀ ε₁ : ℝ) :
    probN3_1000_1000 ε₀ ε₁ =
      ε₁ * ((1 - ε₁) ^ 2 * ε₀ + (1 - ε₁) * ε₀ ^ 2 + ε₀ ^ 3) * (1 - ε₀ - ε₁) +
        (1 - ε₀) * ε₀ ^ 3 * (1 - ε₀ - ε₁) + ε₁ * ε₀ ^ 3 := by
  exact rfl

theorem probN3_1000_0000_def (ε₀ ε₁ : ℝ) :
    probN3_1000_0000 ε₀ ε₁ =
      ((1 - ε₁) ^ 3 * ε₀ + (1 - ε₁) ^ 2 * ε₀ ^ 2 + (1 - ε₁) * ε₀ ^ 3 + ε₀ ^ 4) *
        (1 - ε₀ - ε₁) + ε₀ ^ 4 := by
  exact rfl

/-- Partition-of-unity identity for transitions out of `f_t = (1, 0, 0, 0)` (`Mathematica.tex:125`).
-/
theorem probN3_1000_sum_eq_one (ε₀ ε₁ : ℝ) :
    probN3_1000_S1 ε₀ ε₁ + probN3_1000_1000 ε₀ ε₁ + probN3_1000_0000 ε₀ ε₁ = 1 := by
  rw [probN3_1000_S1, probN3_1000_1000, probN3_1000_0000]
  ring

theorem probN3_1000_S1_nonneg {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    0 ≤ probN3_1000_S1 ε₀ ε₁ := by
  obtain ⟨h0, h1, h12⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hr : 0 ≤ 1 - ε₀ - ε₁ := by linarith
  have h0_le : 0 ≤ 1 - ε₀ := by linarith
  have h1_le : 0 ≤ 1 - ε₁ := by linarith
  rw [probN3_1000_S1]
  positivity

theorem probN3_1000_1000_nonneg {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    0 ≤ probN3_1000_1000 ε₀ ε₁ := by
  obtain ⟨h0, h1, h12⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hr : 0 ≤ 1 - ε₀ - ε₁ := by linarith
  have h0_le : 0 ≤ 1 - ε₀ := by linarith
  have h1_le : 0 ≤ 1 - ε₁ := by linarith
  rw [probN3_1000_1000]
  positivity

theorem probN3_1000_0000_nonneg {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    0 ≤ probN3_1000_0000 ε₀ ε₁ := by
  obtain ⟨h0, h1, h12⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hr : 0 ≤ 1 - ε₀ - ε₁ := by linarith
  have h1_le : 0 ≤ 1 - ε₁ := by linarith
  rw [probN3_1000_0000]
  positivity

/-- Two-step drift lower bound from `f_t = (1, 0, 0, 0)` for `n = 3` (`Ergodicity.tex:790-793`).
-/
noncomputable def driftN3_2step1000_lb (ε₀ ε₁ : ℝ) : ℝ :=
  driftN3_1000 ε₀ ε₁ +
    probN3_1000_S1 ε₀ ε₁ * driftN3_S1 ε₀ ε₁ +
    probN3_1000_1000 ε₀ ε₁ * driftN3_1000 ε₀ ε₁ +
    probN3_1000_0000 ε₀ ε₁ * I0_N3 ε₀ ε₁

theorem driftN3_2step1000_lb_def (ε₀ ε₁ : ℝ) :
    driftN3_2step1000_lb ε₀ ε₁ =
      driftN3_1000 ε₀ ε₁ +
        probN3_1000_S1 ε₀ ε₁ * driftN3_S1 ε₀ ε₁ +
        probN3_1000_1000 ε₀ ε₁ * driftN3_1000 ε₀ ε₁ +
        probN3_1000_0000 ε₀ ε₁ * I0_N3 ε₀ ε₁ := by
  exact rfl

private def polyN3_2step1000_int : List (List ℤ) :=
  [ [0, 3, 1, -5, 4, -1],
    [0, -1, 3, 5, -21, 29, -20, 7, -1],
    [0, 11, -23, 21, -10, 8, -9, 5, -1],
    [2, 4, -23, 38, -26, 4, 3, -1],
    [3, -38, 98, -118, 73, -23, 3],
    [-4, 37, -80, 73, -31, 5],
    [1, -13, 22, -14, 3],
    [3, -6, 2, 1],
    [-8, 12, -3],
    [7, -5],
    [-2] ]

private lemma evalPoly2Int_polyN3_2step1000 (ε₀ ε₁ : ℝ) (hr : 1 - ε₀ - ε₁ ≠ 0) :
    Polynomial.evalPoly2Int polyN3_2step1000_int ε₀ ε₁ =
      (1 - ε₀ - ε₁) * (driftN3_2step1000_lb ε₀ ε₁ + 2) := by
  simp only [polyN3_2step1000_int, Polynomial.evalPoly2Int_cons, Polynomial.evalPoly2Int_nil,
    Polynomial.evalPoly1Int_cons, Polynomial.evalPoly1Int_nil]
  norm_num
  rw [driftN3_2step1000_lb_def, probN3_1000_S1, probN3_1000_1000, probN3_1000_0000,
    driftN3_1000_def, driftN3_S1_def, I0_N3_def]
  field_simp [hr]
  ring

/-- Strict two-step drift inequality `-2 < driftN3_2step1000_lb ε₀ ε₁` on `[0, 1/2]^2 \ {(0, 0)}`
with `r > 0` (`eq:-21000`, Appendix 6.2, `Ergodicity.tex:703, 810`). -/
theorem driftN3_2step1000_lb_gt_neg_two {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    -(2 : ℝ) < driftN3_2step1000_lb ε₀ ε₁ := by
  have hr' : 0 < 1 - ε₀ - ε₁ := by simpa [rParam_eq] using hr
  have hpos : 0 < Polynomial.evalPoly2Int polyN3_2step1000_int ε₀ ε₁ :=
    evalPoly2Int_pos_halfBox_punctured (by decide) h0a h0b h1a h1b hne
  rw [evalPoly2Int_polyN3_2step1000 ε₀ ε₁ hr'.ne'] at hpos
  have hsub : 0 < driftN3_2step1000_lb ε₀ ε₁ + 2 := pos_of_mul_pos_right hpos hr'.le
  linarith

end TwoStep1000N3

/-! ### Part 4: Transition Weights and Two-Step Drift from `(0, 0, 0, 0)` (`Appendix 6.5`) -/

section TwoStep0000N3

/-- Transition probability $\mathbb{P}(f_{t+1} \in S_1 \mid f_t = (0, 0, 0, 0))$
(`eq:trans0000`, `Mathematica.tex:152-157`). -/
noncomputable def probN3_0000_S1 (ε₀ ε₁ : ℝ) : ℝ :=
  (2 * ε₁ * ε₀ ^ 2 + 2 * (1 - ε₀) * ε₀ ^ 2 + (1 - ε₀) + ε₁ + 2 * (1 - ε₀) * ε₀ +
    ((ε₀ + ε₁) + (ε₀ + ε₁) ^ 2) * ε₁ + (1 + (ε₀ + ε₁)) * ε₁ * ε₀) * (1 - ε₀ - ε₁) +
    ((ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ + (ε₀ + ε₁) * ε₁ * ε₀ ^ 2)

/-- Transition probability $\mathbb{P}(f_{t+1} \in \{(1, 0, 0, 0), (1, *, 0, 0)\} \mid
f_t = (0, 0, 0, 0))$ (`eq:trans0000`, `Mathematica.tex:164-167`). -/
noncomputable def probN3_0000_1000_or_1star00 (ε₀ ε₁ : ℝ) : ℝ :=
  (2 * ε₁ * ε₀ ^ 3 + 2 * (1 - ε₀) * ε₀ ^ 3) * (1 - ε₀ - ε₁) +
    ε₁ * ε₀ ^ 3 + ε₁ * ε₀ ^ 2 * (1 - ε₀ - ε₁) ^ 2

/-- Transition probability $\mathbb{P}(f_{t+1} = (0, 0, 0, 0) \mid f_t = (0, 0, 0, 0))$
(`eq:trans0000`, `Mathematica.tex:174-176`). -/
noncomputable def probN3_0000_0000 (ε₀ ε₁ : ℝ) : ℝ :=
  4 * ε₀ ^ 4 * (1 - ε₀ - ε₁) + ε₀ ^ 4

/-- Transition probability $\mathbb{P}(f_{t+1} \in (*, 0, 0, 0) \cup E^* \mid
f_t = (0, 0, 0, 0))$ (`eq:trans0000`, `Mathematica.tex:183`). -/
noncomputable def probN3_0000_star000_or_Estar (ε₀ ε₁ : ℝ) : ℝ :=
  ((1 - ε₁) * ε₀ ^ 2 + 2 * ε₀ ^ 3) * (1 - ε₀ - ε₁) ^ 2

theorem probN3_0000_S1_def (ε₀ ε₁ : ℝ) :
    probN3_0000_S1 ε₀ ε₁ =
      (2 * ε₁ * ε₀ ^ 2 + 2 * (1 - ε₀) * ε₀ ^ 2 + (1 - ε₀) + ε₁ + 2 * (1 - ε₀) * ε₀ +
        ((ε₀ + ε₁) + (ε₀ + ε₁) ^ 2) * ε₁ + (1 + (ε₀ + ε₁)) * ε₁ * ε₀) * (1 - ε₀ - ε₁) +
        ((ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ + (ε₀ + ε₁) * ε₁ * ε₀ ^ 2) := by
  exact rfl

theorem probN3_0000_1000_or_1star00_def (ε₀ ε₁ : ℝ) :
    probN3_0000_1000_or_1star00 ε₀ ε₁ =
      (2 * ε₁ * ε₀ ^ 3 + 2 * (1 - ε₀) * ε₀ ^ 3) * (1 - ε₀ - ε₁) +
        ε₁ * ε₀ ^ 3 + ε₁ * ε₀ ^ 2 * (1 - ε₀ - ε₁) ^ 2 := by
  exact rfl

theorem probN3_0000_0000_def (ε₀ ε₁ : ℝ) :
    probN3_0000_0000 ε₀ ε₁ = 4 * ε₀ ^ 4 * (1 - ε₀ - ε₁) + ε₀ ^ 4 := by
  exact rfl

theorem probN3_0000_star000_or_Estar_def (ε₀ ε₁ : ℝ) :
    probN3_0000_star000_or_Estar ε₀ ε₁ =
      ((1 - ε₁) * ε₀ ^ 2 + 2 * ε₀ ^ 3) * (1 - ε₀ - ε₁) ^ 2 := by
  exact rfl

/-- Partition-of-unity identity for transitions out of `f_t = (0, 0, 0, 0)` (`Mathematica.tex:190`).
-/
theorem probN3_0000_sum_eq_one (ε₀ ε₁ : ℝ) :
    probN3_0000_S1 ε₀ ε₁ + probN3_0000_1000_or_1star00 ε₀ ε₁ +
      probN3_0000_0000 ε₀ ε₁ + probN3_0000_star000_or_Estar ε₀ ε₁ = 1 := by
  rw [probN3_0000_S1, probN3_0000_1000_or_1star00, probN3_0000_0000, probN3_0000_star000_or_Estar]
  ring

theorem probN3_0000_S1_nonneg {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    0 ≤ probN3_0000_S1 ε₀ ε₁ := by
  obtain ⟨h0, h1, h12⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hr : 0 ≤ 1 - ε₀ - ε₁ := by linarith
  have h0_le : 0 ≤ 1 - ε₀ := by linarith
  rw [probN3_0000_S1]
  positivity

theorem probN3_0000_1000_or_1star00_nonneg {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    0 ≤ probN3_0000_1000_or_1star00 ε₀ ε₁ := by
  obtain ⟨h0, h1, h12⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hr : 0 ≤ 1 - ε₀ - ε₁ := by linarith
  have h0_le : 0 ≤ 1 - ε₀ := by linarith
  rw [probN3_0000_1000_or_1star00]
  positivity

theorem probN3_0000_0000_nonneg {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    0 ≤ probN3_0000_0000 ε₀ ε₁ := by
  obtain ⟨h0, h1, h12⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hr : 0 ≤ 1 - ε₀ - ε₁ := by linarith
  rw [probN3_0000_0000]
  positivity

theorem probN3_0000_star000_or_Estar_nonneg {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    0 ≤ probN3_0000_star000_or_Estar ε₀ ε₁ := by
  obtain ⟨h0, h1, h12⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have h1_le : 0 ≤ 1 - ε₁ := by linarith
  rw [probN3_0000_star000_or_Estar]
  positivity

/-- Branch $D_0$ of the two-step drift lower bound from `f_t = (0, 0, 0, 0)` when
$\min(I_0, \mathbb{E}[\Delta\tilde{j} \mid f = (1, 0, 0, 0)]) = I_0$ (`Ergodicity.tex:857-860`). -/
noncomputable def driftN3_2step0000_D0 (ε₀ ε₁ : ℝ) : ℝ :=
  I0_N3 ε₀ ε₁ +
    probN3_0000_0000 ε₀ ε₁ * I0_N3 ε₀ ε₁ +
    probN3_0000_S1 ε₀ ε₁ * driftN3_S1 ε₀ ε₁ +
    probN3_0000_1000_or_1star00 ε₀ ε₁ * driftN3_1000 ε₀ ε₁ +
    probN3_0000_star000_or_Estar ε₀ ε₁ * I0_N3 ε₀ ε₁

theorem driftN3_2step0000_D0_def (ε₀ ε₁ : ℝ) :
    driftN3_2step0000_D0 ε₀ ε₁ =
      I0_N3 ε₀ ε₁ +
        probN3_0000_0000 ε₀ ε₁ * I0_N3 ε₀ ε₁ +
        probN3_0000_S1 ε₀ ε₁ * driftN3_S1 ε₀ ε₁ +
        probN3_0000_1000_or_1star00 ε₀ ε₁ * driftN3_1000 ε₀ ε₁ +
        probN3_0000_star000_or_Estar ε₀ ε₁ * I0_N3 ε₀ ε₁ := by
  exact rfl

/-- Branch $D_1$ of the two-step drift lower bound from `f_t = (0, 0, 0, 0)` when
$\min(I_0, \mathbb{E}[\Delta\tilde{j} \mid f = (1, 0, 0, 0)]) =
\mathbb{E}[\Delta\tilde{j} \mid f = (1, 0, 0, 0)]$ (`Ergodicity.tex:879-882`). -/
noncomputable def driftN3_2step0000_D1 (ε₀ ε₁ : ℝ) : ℝ :=
  I0_N3 ε₀ ε₁ +
    probN3_0000_0000 ε₀ ε₁ * I0_N3 ε₀ ε₁ +
    probN3_0000_S1 ε₀ ε₁ * driftN3_S1 ε₀ ε₁ +
    probN3_0000_1000_or_1star00 ε₀ ε₁ * driftN3_1000 ε₀ ε₁ +
    probN3_0000_star000_or_Estar ε₀ ε₁ * driftN3_1000 ε₀ ε₁

theorem driftN3_2step0000_D1_def (ε₀ ε₁ : ℝ) :
    driftN3_2step0000_D1 ε₀ ε₁ =
      I0_N3 ε₀ ε₁ +
        probN3_0000_0000 ε₀ ε₁ * I0_N3 ε₀ ε₁ +
        probN3_0000_S1 ε₀ ε₁ * driftN3_S1 ε₀ ε₁ +
        probN3_0000_1000_or_1star00 ε₀ ε₁ * driftN3_1000 ε₀ ε₁ +
        probN3_0000_star000_or_Estar ε₀ ε₁ * driftN3_1000 ε₀ ε₁ := by
  exact rfl

/-- Combined two-step drift lower bound from `f_t = (0, 0, 0, 0)` (`eq:lb0000`,
`Ergodicity.tex:733-736`). -/
noncomputable def driftN3_2step0000_min_lb (ε₀ ε₁ : ℝ) : ℝ :=
  I0_N3 ε₀ ε₁ +
    probN3_0000_0000 ε₀ ε₁ * I0_N3 ε₀ ε₁ +
    probN3_0000_S1 ε₀ ε₁ * driftN3_S1 ε₀ ε₁ +
    probN3_0000_1000_or_1star00 ε₀ ε₁ * driftN3_1000 ε₀ ε₁ +
    probN3_0000_star000_or_Estar ε₀ ε₁ * min (I0_N3 ε₀ ε₁) (driftN3_1000 ε₀ ε₁)

theorem driftN3_2step0000_min_lb_def (ε₀ ε₁ : ℝ) :
    driftN3_2step0000_min_lb ε₀ ε₁ =
      I0_N3 ε₀ ε₁ +
        probN3_0000_0000 ε₀ ε₁ * I0_N3 ε₀ ε₁ +
        probN3_0000_S1 ε₀ ε₁ * driftN3_S1 ε₀ ε₁ +
        probN3_0000_1000_or_1star00 ε₀ ε₁ * driftN3_1000 ε₀ ε₁ +
        probN3_0000_star000_or_Estar ε₀ ε₁ * min (I0_N3 ε₀ ε₁) (driftN3_1000 ε₀ ε₁) := by
  exact rfl

private def polyN3_2step0000_D0_int : List (List ℤ) :=
  [ [0, 3, 1, -5, 4, -1],
    [0, 1, -2, 3, -1],
    [0, 2, 0, 6, -15, 14, -6, 1],
    [6, -2, -12, 18, -16, 11, -5, 1],
    [-13, 22, -12, -8, 13, -6, 1],
    [19, -43, 40, -22, 9, -2],
    [-13, 27, -25, 12, -2],
    [9, -23, 18, -3],
    [-16, 29, -11],
    [14, -12],
    [-4] ]

private lemma evalPoly2Int_polyN3_2step0000_D0 (ε₀ ε₁ : ℝ) (hr : 1 - ε₀ - ε₁ ≠ 0) :
    Polynomial.evalPoly2Int polyN3_2step0000_D0_int ε₀ ε₁ =
      (1 - ε₀ - ε₁) * (driftN3_2step0000_D0 ε₀ ε₁ + 2) := by
  simp only [polyN3_2step0000_D0_int, Polynomial.evalPoly2Int_cons, Polynomial.evalPoly2Int_nil,
    Polynomial.evalPoly1Int_cons, Polynomial.evalPoly1Int_nil]
  norm_num
  rw [driftN3_2step0000_D0_def, probN3_0000_0000, probN3_0000_S1,
    probN3_0000_1000_or_1star00, probN3_0000_star000_or_Estar,
    I0_N3_def, driftN3_S1_def, driftN3_1000_def]
  field_simp [hr]
  ring

/-- Appendix 6.5.1: `-2 < driftN3_2step0000_D0 ε₀ ε₁` on
`[0, 1/2]^2 \ {(0, 0)}` with `r > 0`. -/
theorem driftN3_2step0000_D0_gt_neg_two {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    -(2 : ℝ) < driftN3_2step0000_D0 ε₀ ε₁ := by
  have hr' : 0 < 1 - ε₀ - ε₁ := by simpa [rParam_eq] using hr
  have hpos : 0 < Polynomial.evalPoly2Int polyN3_2step0000_D0_int ε₀ ε₁ :=
    evalPoly2Int_pos_halfBox_punctured (by decide) h0a h0b h1a h1b hne
  rw [evalPoly2Int_polyN3_2step0000_D0 ε₀ ε₁ hr'.ne'] at hpos
  have hsub : 0 < driftN3_2step0000_D0 ε₀ ε₁ + 2 := pos_of_mul_pos_right hpos hr'.le
  linarith

private def polyN3_2step0000_D1_int : List (List ℤ) :=
  [ [0, 3, 1, -5, 4, -1],
    [0, 1, -2, 3, -1],
    [0, 2, 0, 6, -15, 14, -6, 1],
    [6, -3, -6, 3, 4, -4, 1],
    [-11, 13, 3, -18, 13, -3],
    [13, -13, -20, 38, -21, 4],
    [-13, 17, 5, -18, 8],
    [29, -68, 48, -8],
    [-46, 80, -32],
    [32, -28],
    [-8] ]

private lemma evalPoly2Int_polyN3_2step0000_D1 (ε₀ ε₁ : ℝ) (hr : 1 - ε₀ - ε₁ ≠ 0) :
    Polynomial.evalPoly2Int polyN3_2step0000_D1_int ε₀ ε₁ =
      (1 - ε₀ - ε₁) * (driftN3_2step0000_D1 ε₀ ε₁ + 2) := by
  simp only [polyN3_2step0000_D1_int, Polynomial.evalPoly2Int_cons, Polynomial.evalPoly2Int_nil,
    Polynomial.evalPoly1Int_cons, Polynomial.evalPoly1Int_nil]
  norm_num
  rw [driftN3_2step0000_D1_def, probN3_0000_0000, probN3_0000_S1,
    probN3_0000_1000_or_1star00, probN3_0000_star000_or_Estar,
    I0_N3_def, driftN3_S1_def, driftN3_1000_def]
  field_simp [hr]
  ring

/-- Appendix 6.5.2: `-2 < driftN3_2step0000_D1 ε₀ ε₁` on
`[0, 1/2]^2 \ {(0, 0)}` with `r > 0`. -/
theorem driftN3_2step0000_D1_gt_neg_two {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    -(2 : ℝ) < driftN3_2step0000_D1 ε₀ ε₁ := by
  have hr' : 0 < 1 - ε₀ - ε₁ := by simpa [rParam_eq] using hr
  have hpos : 0 < Polynomial.evalPoly2Int polyN3_2step0000_D1_int ε₀ ε₁ :=
    evalPoly2Int_pos_halfBox_punctured (by decide) h0a h0b h1a h1b hne
  rw [evalPoly2Int_polyN3_2step0000_D1 ε₀ ε₁ hr'.ne'] at hpos
  have hsub : 0 < driftN3_2step0000_D1 ε₀ ε₁ + 2 := pos_of_mul_pos_right hpos hr'.le
  linarith

/-- Combined two-step drift lower bound `-2 < driftN3_2step0000_min_lb ε₀ ε₁` on
`[0, 1/2]^2 \ {(0, 0)}` with `r > 0` (`Ergodicity.tex:739-741`). -/
theorem driftN3_2step0000_min_gt_neg_two {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    -(2 : ℝ) < driftN3_2step0000_min_lb ε₀ ε₁ := by
  rcases le_total (I0_N3 ε₀ ε₁) (driftN3_1000 ε₀ ε₁) with hle | hge
  · have heq : driftN3_2step0000_min_lb ε₀ ε₁ = driftN3_2step0000_D0 ε₀ ε₁ := by
      rw [driftN3_2step0000_min_lb_def, driftN3_2step0000_D0_def, min_eq_left hle]
    rw [heq]
    exact driftN3_2step0000_D0_gt_neg_two h0a h0b h1a h1b hne hr
  · have heq : driftN3_2step0000_min_lb ε₀ ε₁ = driftN3_2step0000_D1 ε₀ ε₁ := by
      rw [driftN3_2step0000_min_lb_def, driftN3_2step0000_D1_def, min_eq_right hge]
    rw [heq]
    exact driftN3_2step0000_D1_gt_neg_two h0a h0b h1a h1b hne hr

end TwoStep0000N3

end Papers.arxiv_2506_18632
