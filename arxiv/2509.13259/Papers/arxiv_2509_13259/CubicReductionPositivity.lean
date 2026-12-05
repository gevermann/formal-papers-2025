module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Goeckner, Donovan Harcey, Rainier Q Pederson, Axel Niyonzima, and John Zweck,
"A generalized reduction scheme for the Stochastic Weighted Particle Method",
arXiv:2509.13259 (v1), https://arxiv.org/abs/2509.13259v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2509_13259.CubicReduction

/-!
# Weight Positivity, General-Frame Reduction, and Source Discrepancies for $K = 3$

This module formalizes the weight nonnegativity and strict positivity criteria for the expanded
32-particle and standardized 26-particle (**K3**) order-$3$ reduction schemes (Section 2.3.2,
and Section 3.2), the end-to-end general-frame positive-weight cubic
reduction theorem on arbitrary 3D ensembles with positive definite covariance, concrete
intended-domain joint non-vacuity witnesses inside the simulation ball `Metric.closedBall 0 7`, and
rigorous counterexamples for the sign and coefficient discrepancies in Section 2.3.2 and Appendix A
of `arXiv:2509.13259v1`.

## Main declarations

- **Blockwise weight positivity and speed threshold**:
  - `weightsK3Quad_nonneg`, `weightsK3Quad_pos_iff`.
  - `weightsK3TwinsXY_nonneg`, `weightsK3TwinsXZ_nonneg`, `weightsK3TwinsYZ_nonneg`.
  - `k3PureAxisWeights_zero_pos_iff`, `k3PureAxisWeights_one_pos_iff`,
    `k3PureAxisWeights_zero_nonneg_iff`, `k3PureAxisWeights_one_nonneg_iff`.
  - `k3BetaChoice`, `k3BetaChoice_mem`, `k3BetaChoice_sq`, `k3BetaChoice_eq_sign`,
    `k3PureAxisWeights_two_nonneg`, `k3PureAxisWeights_two_pos_iff`.
  - `k3SpeedMin`, `k3SpeedMin_le_iff`, `k3SpeedMin_lt_iff`, `k3BenchmarkParams_identities`.
- **Existence of positive-weight cubic reductions and intended-domain non-vacuity**:
  - `exists_speed_weightsK3Std26_nonneg`, `exists_k3_std26_positive_reduction`,
    `exists_k3_positive_reduction_of_posDef`.
  - `exists_nondegenerate_ensemble_closedBall_k3`.
- **Section 2.3.2 and Appendix A source discrepancy counterexamples**:
  - `printedVelocitiesK3TwinsXY`, `erratum_k3_printed_twinsXY_m110_neg`.
  - `printedK3ParamB`, `erratum_k3_printed_paramB_m111`.
  - `printedK3PureAxisWeightsCMinus`, `erratum_k3_printed_cMinus_sign`.
  - `printedK3OriginWeight`, `printedK3ParamB0`, `erratum_k3_printed_w0_formula`,
    `erratum_k3_printed_paramB0_gamma_cube`.
  - `erratum_k3_real_sign_zero_singular`.

## Source correspondence

- `arXiv:2509.13259v1`, Section 2.3.2 (`MainArticle.tex`, lines 628–864, Eqs. `\eqref{xyvals}`,
  `\eqref{wexsoldot}`, `\eqref{eq:cond111}`, `\eqref{eq:cond222}`, `\eqref{wexsoldot++}`,
  `\eqref{eqn:w0_formula}`, `\eqref{eqn:s_min}`).
- `arXiv:2509.13259v1`, Section 3.2 (`MainArticle.tex`, lines 1011–1037, benchmark parameters
  $\delta = \sqrt{2}$, $\gamma = \sqrt{3}$, $l_x = l_y = l_z = 1/2$).
- `arXiv:2509.13259v1`, Appendix A (`MainArticle.tex`, lines 1170–1233).

## Formalization Notes

- **$M_{110}$-twin velocity sign factor (`MainArticle.tex`, lines 671–705, `\eqref{xyvals}`)**:
  The first twin pair on lines 673–681 omits the sign factor $\alpha_{110} = M_{110} / |M_{110}|$
  (`printedVelocitiesK3TwinsXY`, `erratum_k3_printed_twinsXY_m110_neg`); `velocitiesK3TwinsXY`,
  `velocitiesK3TwinsXZ`, and `velocitiesK3TwinsYZ` include `unitSign M110`, `unitSign M101`, and
  `unitSign M011`.
- **Pure-axis $K = 3$ weight signs, $\alpha_z$ denominator in $s_{\min}$, and $\gamma|M_{111}|$ in
  $b_x$ (`MainArticle.tex`, lines 797, 812, 824, 829, 856, and Appendix A, line 1174)**:
  Equation `\eqref{wexsoldot}` (`line 797`) writes $- c_{x-}$ on the second pure-$x$ weight, and
  `\eqref{wexsoldot++}` (`lines 824, 829`) writes $- c_{y2}$ and $- c_{z2}$ on the second pure-$y$
  and pure-$z$ weights (`printedK3PureAxisWeightsCMinus`, `erratum_k3_printed_cMinus_sign`); this
  sign propagates to $+ c_{x2}$ in `\eqref{eq:cond222}` (`line 812`) and $+ c_{x2}, + c_{y2},
  + c_{z2}$ in `\eqref{eqn:s_min}` (`line 856`), where the sixth denominator inside $\max(\dots)$ is
  also printed as $\alpha_z$ ($\frac{b_z + c_{z2}}{\alpha_z}$) rather than $a_z$. Appendix A
  (`line 1174`) writes $-\gamma |M_{111}|$ in $b_x$ (`printedK3ParamB`,
  `erratum_k3_printed_paramB_m111`). Using $+\gamma |M_{111}|$ in `k3ParamB`, $+ c_{a-}$ in
  `k3PureAxisWeights`, and $- c_{a-}$ with denominator $a_z = \mathrm{k3ParamA}(M_{101}, M_{011})$
  in `k3SpeedMin` restores exact solvability (`k3PureAxisWeights_one_pos_iff`, `k3SpeedMin_le_iff`).
- **Zero-numerator case in $\beta_a$ (`MainArticle.tex`, lines 788, 817, 860)**:
  Defining $\beta_x = \mathrm{sign}(\dots)$ yields $0 \notin \{1, -1\}$ when the numerator vanishes,
  collapsing `pureAxisBlock` to the zero matrix (`erratum_k3_real_sign_zero_singular`);
  `k3BetaChoice` uses `unitSign` to stay in $\{1, -1\}$ (`k3BetaChoice_mem`,
  `k3BetaChoice_eq_sign`).
- **Closed-form $K = 3$ origin weight $w_0$ and Appendix A parameter $b_0$ (`MainArticle.tex`,
  line 845, `\eqref{eqn:w0_formula}`, and Appendix A, line 1228)**:
  Equation `\eqref{eqn:w0_formula}` writes $(s^3 - a_0 s + b_0) / (2 s^3)$ (`printedK3OriginWeight`,
  `erratum_k3_printed_w0_formula`) and Appendix A (`line 1228`) writes $+\gamma(3 - \gamma^3)
  |M_{111}|$ in $b_0$ (`printedK3ParamB0`, `erratum_k3_printed_paramB0_gamma_cube`); the exact
  formulas are $(s^3 + a_0 s + b_0) / s^3$ (`k3OriginWeightFormula`) and $+\gamma(3 - \gamma^2)
  |M_{111}|$ (`k3ParamB0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13259

open scoped Matrix

/-! ### 1. Quadruplet, twin, and pure-axis weight positivity criteria -/

/-- Every quadruplet weight in `weightsK3Quad` is nonnegative when $s > 0$ and $\gamma > 0$. -/
theorem weightsK3Quad_nonneg (M111 : ℝ) {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (i : Fin 4) :
    0 ≤ weightsK3Quad M111 s γ i := by
  rw [weightsK3Quad_apply]
  have hsq : 0 < s / γ := div_pos hs hγ
  positivity

/-- Every quadruplet weight in `weightsK3Quad` is strictly positive iff $M_{111} \neq 0$ (assuming
$s > 0$ and $\gamma > 0$). -/
theorem weightsK3Quad_pos_iff (M111 : ℝ) {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (i : Fin 4) :
    0 < weightsK3Quad M111 s γ i ↔ M111 ≠ 0 := by
  rw [weightsK3Quad_apply, div_pos_iff_of_pos_right (by have := div_pos hs hγ; positivity), abs_pos]

/-- All six $xy$-twin weights in `weightsK3TwinsXY` are nonnegative when $s > 0$ and
$\delta > 0$. -/
theorem weightsK3TwinsXY_nonneg (M110 M120 M210 : ℝ) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (i : Fin 6) :
    0 ≤ weightsK3TwinsXY M110 M120 M210 s δ i := by
  have hst : 0 < s / δ := div_pos hs hδ
  rw [weightsK3TwinsXY_def]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    positivity

/-- All six $xz$-twin weights in `weightsK3TwinsXZ` are nonnegative when $s > 0$ and
$\delta > 0$. -/
theorem weightsK3TwinsXZ_nonneg (M101 M102 M201 : ℝ) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (i : Fin 6) :
    0 ≤ weightsK3TwinsXZ M101 M102 M201 s δ i := by
  have hst : 0 < s / δ := div_pos hs hδ
  rw [weightsK3TwinsXZ_def]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    positivity

/-- All six $yz$-twin weights in `weightsK3TwinsYZ` are nonnegative when $s > 0$ and
$\delta > 0$. -/
theorem weightsK3TwinsYZ_nonneg (M011 M012 M021 : ℝ) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (i : Fin 6) :
    0 ≤ weightsK3TwinsYZ M011 M012 M021 s δ i := by
  have hst : 0 < s / δ := div_pos hs hδ
  rw [weightsK3TwinsYZ_def]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    positivity

/-- Sharp positivity criterion for the first pure-axis weight: when $s > 0$,
`0 < w_a(0) ↔ b_a + c_{a+} < a_a * s`. -/
theorem k3PureAxisWeights_zero_pos_iff
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 : ℝ)
    {s : ℝ} (hs : 0 < s) (δ γ l β : ℝ) :
    0 < k3PureAxisWeights M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β 0 ↔
      k3ParamB M3a M3b M3other1 M3other2 M111 δ γ + k3ParamCPlus M3 M3a M3b δ l β <
        k3ParamA M2adj1 M2adj2 * s := by
  rw [k3PureAxisWeights_def, Matrix.cons_val_zero, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

/-- Nonnegativity criterion for the first pure-axis weight when $s > 0$:
`0 ≤ w_a(0) ↔ b_a + c_{a+} ≤ a_a * s`. -/
theorem k3PureAxisWeights_zero_nonneg_iff
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 : ℝ)
    {s : ℝ} (hs : 0 < s) (δ γ l β : ℝ) :
    0 ≤ k3PureAxisWeights M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β 0 ↔
      k3ParamB M3a M3b M3other1 M3other2 M111 δ γ + k3ParamCPlus M3 M3a M3b δ l β ≤
        k3ParamA M2adj1 M2adj2 * s := by
  rw [k3PureAxisWeights_def, Matrix.cons_val_zero, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Sharp repaired positivity criterion for the second pure-axis weight: when $s > 0$,
`0 < w_a(1) ↔ b_a - c_{a-} < a_a * s`. -/
theorem k3PureAxisWeights_one_pos_iff
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 : ℝ)
    {s : ℝ} (hs : 0 < s) (δ γ l β : ℝ) :
    0 < k3PureAxisWeights M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β 1 ↔
      k3ParamB M3a M3b M3other1 M3other2 M111 δ γ - k3ParamCMinus M3 M3a M3b δ l β <
        k3ParamA M2adj1 M2adj2 * s := by
  rw [k3PureAxisWeights_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

/-- Nonnegativity criterion for the second pure-axis weight when $s > 0$:
`0 ≤ w_a(1) ↔ b_a - c_{a-} ≤ a_a * s`. -/
theorem k3PureAxisWeights_one_nonneg_iff
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 : ℝ)
    {s : ℝ} (hs : 0 < s) (δ γ l β : ℝ) :
    0 ≤ k3PureAxisWeights M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β 1 ↔
      k3ParamB M3a M3b M3other1 M3other2 M111 δ γ - k3ParamCMinus M3 M3a M3b δ l β ≤
        k3ParamA M2adj1 M2adj2 * s := by
  rw [k3PureAxisWeights_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Nonvanishing unit-sign choice for the pure-axis orientation parameter $\beta_a \in \{1, -1\}$,
matching $\mathrm{sign}[(M_3 + (M_{3a} + M_{3b})(\delta^2 - 1)) / ((l^2 - 1) l s^3)]$ whenever the
numerator is nonzero while remaining in $\{1, -1\}$ when it vanishes. -/
def k3BetaChoice (M3 M3a M3b δ l : ℝ) : ℝ :=
  unitSign ((M3 + (M3a + M3b) * (δ ^ 2 - 1)) / (l ^ 2 - 1))

lemma k3BetaChoice_def (M3 M3a M3b δ l : ℝ) :
    k3BetaChoice M3 M3a M3b δ l =
      unitSign ((M3 + (M3a + M3b) * (δ ^ 2 - 1)) / (l ^ 2 - 1)) := by rfl

/-- `k3BetaChoice` always lies in `{1, -1}`. -/
theorem k3BetaChoice_mem (M3 M3a M3b δ l : ℝ) :
    k3BetaChoice M3 M3a M3b δ l ∈ ({1, -1} : Set ℝ) := by
  rcases unitSign_eq_one_or_neg_one ((M3 + (M3a + M3b) * (δ ^ 2 - 1)) / (l ^ 2 - 1)) with h | h <;>
    simp [k3BetaChoice, h]

@[simp]
lemma k3BetaChoice_sq (M3 M3a M3b δ l : ℝ) :
    k3BetaChoice M3 M3a M3b δ l ^ 2 = 1 :=
  unitSign_sq _

/-- When $s > 0$, $l > 0$, $l \neq 1$, and $M_3 + (M_{3a} + M_{3b})(\delta^2 - 1) \neq 0$,
`k3BetaChoice` coincides with `Real.sign` of the third pure-axis weight coefficient. -/
theorem k3BetaChoice_eq_sign {M3 M3a M3b δ l s : ℝ}
    (hs : 0 < s) (hl_pos : 0 < l) (hl_ne : l ≠ 1)
    (hnum : M3 + (M3a + M3b) * (δ ^ 2 - 1) ≠ 0) :
    k3BetaChoice M3 M3a M3b δ l =
      Real.sign ((M3 + (M3a + M3b) * (δ ^ 2 - 1)) / ((l ^ 2 - 1) * l * s ^ 3)) := by
  have hl2 : l ^ 2 - 1 ≠ 0 := by intro h; rcases hl_ne.lt_or_gt with hlt | hgt <;> nlinarith
  have hls3 : 0 < l * s ^ 3 := by positivity
  have hq_ne : (M3 + (M3a + M3b) * (δ ^ 2 - 1)) / (l ^ 2 - 1) ≠ 0 := div_ne_zero hnum hl2
  rw [k3BetaChoice_def, unitSign_eq_sign_of_ne_zero hq_ne]
  have heq : (M3 + (M3a + M3b) * (δ ^ 2 - 1)) / ((l ^ 2 - 1) * l * s ^ 3) =
      ((M3 + (M3a + M3b) * (δ ^ 2 - 1)) / (l ^ 2 - 1)) / (l * s ^ 3) := by
    rw [mul_assoc (l ^ 2 - 1) l (s ^ 3), div_div]
  rw [heq]
  rcases hq_ne.lt_or_gt with hneg | hpos
  · rw [Real.sign_of_neg hneg, Real.sign_of_neg (div_neg_of_neg_of_pos hneg hls3)]
  · rw [Real.sign_of_pos hpos, Real.sign_of_pos (div_pos hpos hls3)]

/-- With `β = k3BetaChoice M3 M3a M3b δ l`, the third pure-axis weight $w_{a,3}$ is nonnegative
for all $s > 0$ and $l > 0$. -/
theorem k3PureAxisWeights_two_nonneg
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 δ γ : ℝ)
    {s l : ℝ} (hs : 0 < s) (hl_pos : 0 < l) :
    0 ≤ k3PureAxisWeights M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l
      (k3BetaChoice M3 M3a M3b δ l) 2 := by
  let x := (M3 + (M3a + M3b) * (δ ^ 2 - 1)) / (l ^ 2 - 1)
  have hls3 : 0 < l * s ^ 3 := by positivity
  have hux : unitSign x * x = |x| := by
    nth_rw 2 [← unitSign_mul_abs x]
    rw [← mul_assoc, ← sq, unitSign_sq, one_mul]
  have heq : k3BetaChoice M3 M3a M3b δ l * (M3 + (M3a + M3b) * (δ ^ 2 - 1)) /
      ((l ^ 2 - 1) * l * s ^ 3) = |x| / (l * s ^ 3) := by
    rw [k3BetaChoice_def, mul_assoc (l ^ 2 - 1) l (s ^ 3), ← div_div, mul_div_assoc, hux]
  rw [k3PureAxisWeights_def]
  simp only [Matrix.cons_val]
  rw [heq]
  exact div_nonneg (abs_nonneg x) hls3.le

/-- With `β = k3BetaChoice M3 M3a M3b δ l`, the third pure-axis weight $w_{a,3}$ is strictly
positive iff $M_3 + (M_{3a} + M_{3b})(\delta^2 - 1) \neq 0$ (assuming $s > 0$ and $0 < l \neq
1$). -/
theorem k3PureAxisWeights_two_pos_iff
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 δ γ : ℝ)
    {s l : ℝ} (hs : 0 < s) (hl_pos : 0 < l) (hl_ne : l ≠ 1) :
    0 < k3PureAxisWeights M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l
      (k3BetaChoice M3 M3a M3b δ l) 2 ↔
      M3 + (M3a + M3b) * (δ ^ 2 - 1) ≠ 0 := by
  let x := (M3 + (M3a + M3b) * (δ ^ 2 - 1)) / (l ^ 2 - 1)
  have hl2 : l ^ 2 - 1 ≠ 0 := by intro h; rcases hl_ne.lt_or_gt with hlt | hgt <;> nlinarith
  have hls3 : 0 < l * s ^ 3 := by positivity
  have hux : unitSign x * x = |x| := by
    nth_rw 2 [← unitSign_mul_abs x]
    rw [← mul_assoc, ← sq, unitSign_sq, one_mul]
  have heq : k3BetaChoice M3 M3a M3b δ l * (M3 + (M3a + M3b) * (δ ^ 2 - 1)) /
      ((l ^ 2 - 1) * l * s ^ 3) = |x| / (l * s ^ 3) := by
    rw [k3BetaChoice_def, mul_assoc (l ^ 2 - 1) l (s ^ 3), ← div_div, mul_div_assoc, hux]
  rw [k3PureAxisWeights_def]
  simp only [Matrix.cons_val]
  rw [heq, div_pos_iff_of_pos_right hls3, abs_pos, div_ne_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hl2⟩⟩

/-- Repaired six-term minimum speed threshold $s_{\min}$, using $- c_{a-}$ in the second bound of
each coordinate axis and denominator $a_z$ on both $z$-axis bounds. -/
def k3SpeedMin
    (M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
      δ γ lx ly lz βx βy βz : ℝ) : ℝ :=
  let ax := k3ParamA M110 M101
  let ay := k3ParamA M110 M011
  let az := k3ParamA M101 M011
  let bx := k3ParamB M120 M102 M210 M201 M111 δ γ
  let by_ := k3ParamB M210 M012 M120 M021 M111 δ γ
  let bz := k3ParamB M201 M021 M102 M012 M111 δ γ
  let cpx := k3ParamCPlus M300 M120 M102 δ lx βx
  let cmx := k3ParamCMinus M300 M120 M102 δ lx βx
  let cpy := k3ParamCPlus M030 M210 M012 δ ly βy
  let cmy := k3ParamCMinus M030 M210 M012 δ ly βy
  let cpz := k3ParamCPlus M003 M201 M021 δ lz βz
  let cmz := k3ParamCMinus M003 M201 M021 δ lz βz
  max (max (max ((bx + cpx) / ax) ((bx - cmx) / ax))
           (max ((by_ + cpy) / ay) ((by_ - cmy) / ay)))
      (max ((bz + cpz) / az) ((bz - cmz) / az))

lemma k3SpeedMin_def
    (M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
      δ γ lx ly lz βx βy βz : ℝ) :
    k3SpeedMin M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
        δ γ lx ly lz βx βy βz =
      let ax := k3ParamA M110 M101
      let ay := k3ParamA M110 M011
      let az := k3ParamA M101 M011
      let bx := k3ParamB M120 M102 M210 M201 M111 δ γ
      let by_ := k3ParamB M210 M012 M120 M021 M111 δ γ
      let bz := k3ParamB M201 M021 M102 M012 M111 δ γ
      let cpx := k3ParamCPlus M300 M120 M102 δ lx βx
      let cmx := k3ParamCMinus M300 M120 M102 δ lx βx
      let cpy := k3ParamCPlus M030 M210 M012 δ ly βy
      let cmy := k3ParamCMinus M030 M210 M012 δ ly βy
      let cpz := k3ParamCPlus M003 M201 M021 δ lz βz
      let cmz := k3ParamCMinus M003 M201 M021 δ lz βz
      max (max (max ((bx + cpx) / ax) ((bx - cmx) / ax))
               (max ((by_ + cpy) / ay) ((by_ - cmy) / ay)))
          (max ((bz + cpz) / az) ((bz - cmz) / az)) := by rfl

/-- Exact equivalence between $s \ge s_{\min}$ (`k3SpeedMin`) and simultaneous nonnegativity of the
first two pure-axis weights along all three axes when $s > 0$ and $a_x, a_y, a_z > 0$. -/
theorem k3SpeedMin_le_iff
    (M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
      δ γ lx ly lz βx βy βz : ℝ)
    {s : ℝ} (hs : 0 < s)
    (hax : 0 < k3ParamA M110 M101) (hay : 0 < k3ParamA M110 M011) (haz : 0 < k3ParamA M101 M011) :
    k3SpeedMin M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
        δ γ lx ly lz βx βy βz ≤ s ↔
      0 ≤ k3PureAxisWeights M300 M120 M102 M110 M101 M210 M201 M111 s δ γ lx βx 0 ∧
      0 ≤ k3PureAxisWeights M300 M120 M102 M110 M101 M210 M201 M111 s δ γ lx βx 1 ∧
      0 ≤ k3PureAxisWeights M030 M210 M012 M110 M011 M120 M021 M111 s δ γ ly βy 0 ∧
      0 ≤ k3PureAxisWeights M030 M210 M012 M110 M011 M120 M021 M111 s δ γ ly βy 1 ∧
      0 ≤ k3PureAxisWeights M003 M201 M021 M101 M011 M102 M012 M111 s δ γ lz βz 0 ∧
      0 ≤ k3PureAxisWeights M003 M201 M021 M101 M011 M102 M012 M111 s δ γ lz βz 1 := by
  rw [k3SpeedMin_def]
  simp only [max_le_iff,
    k3PureAxisWeights_zero_nonneg_iff _ _ _ _ _ _ _ _ hs,
    k3PureAxisWeights_one_nonneg_iff _ _ _ _ _ _ _ _ hs,
    div_le_iff₀ hax, div_le_iff₀ hay, div_le_iff₀ haz, mul_comm s, and_assoc]

/-- Strict inequality form $s > s_{\min}$ characterizing strict positivity of the six
$\pm \beta_a s$ pure-axis weights when $s > 0$ and $a_x, a_y, a_z > 0$. -/
theorem k3SpeedMin_lt_iff
    (M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
      δ γ lx ly lz βx βy βz : ℝ)
    {s : ℝ} (hs : 0 < s)
    (hax : 0 < k3ParamA M110 M101) (hay : 0 < k3ParamA M110 M011) (haz : 0 < k3ParamA M101 M011) :
    k3SpeedMin M110 M101 M011 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
        δ γ lx ly lz βx βy βz < s ↔
      0 < k3PureAxisWeights M300 M120 M102 M110 M101 M210 M201 M111 s δ γ lx βx 0 ∧
      0 < k3PureAxisWeights M300 M120 M102 M110 M101 M210 M201 M111 s δ γ lx βx 1 ∧
      0 < k3PureAxisWeights M030 M210 M012 M110 M011 M120 M021 M111 s δ γ ly βy 0 ∧
      0 < k3PureAxisWeights M030 M210 M012 M110 M011 M120 M021 M111 s δ γ ly βy 1 ∧
      0 < k3PureAxisWeights M003 M201 M021 M101 M011 M102 M012 M111 s δ γ lz βz 0 ∧
      0 < k3PureAxisWeights M003 M201 M021 M101 M011 M102 M012 M111 s δ γ lz βz 1 := by
  rw [k3SpeedMin_def]
  simp only [max_lt_iff,
    k3PureAxisWeights_zero_pos_iff _ _ _ _ _ _ _ _ hs,
    k3PureAxisWeights_one_pos_iff _ _ _ _ _ _ _ _ hs,
    div_lt_iff₀ hax, div_lt_iff₀ hay, div_lt_iff₀ haz, mul_comm s, and_assoc]

/-- Parameter simplifications at the benchmark constants $\delta = \sqrt{2}$, $\gamma = \sqrt{3}$,
and $l = 1/2$: in standardized coordinates, $a_a = 1$, $a_0 = -3$, $\delta^2 l - 1 = 0$ cancels
$M_{3a} + M_{3b}$ from $c_{a+}$, $2 - \delta^2 = 0$ cancels the mixed $|M|$ sum from $b_0$, and
$3 - \gamma^2 = 0$ cancels $|M_{111}|$ from repaired $b_0$. -/
theorem k3BenchmarkParams_identities
    (M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 βx βy βz : ℝ) :
    k3ParamA 0 0 = 1 ∧
    k3ParamA0 0 0 0 (√2) = -3 ∧
    k3ParamCPlus M300 M120 M102 (√2) (1 / 2) βx = -2 * βx * M300 ∧
    k3ParamCMinus M300 M120 M102 (√2) (1 / 2) βx = 2 / 3 * βx * (2 * (M120 + M102) - M300) ∧
    k3ParamB0 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
      (√2) (√3) (1 / 2) (1 / 2) (1 / 2) βx βy βz =
      2 * βx * (M300 + M102 + M120) + 2 * βy * (M030 + M012 + M210) +
        2 * βz * (M003 + M021 + M201) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num [k3ParamA_def], by norm_num [k3ParamA0_def], ?_, ?_, ?_⟩
  · rw [k3ParamCPlus_def, h2]; ring
  · rw [k3ParamCMinus_def, h2]; ring
  · rw [k3ParamB0_def, h2, h3]; ring

/-! ### 2. Standardized and general-frame positive-weight cubic reductions -/

private lemma weightsK3Std26_zero_eq_originWeightFormula
    (M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 : ℝ)
    {s δ γ lx ly lz βx βy βz : ℝ} (hs : s ≠ 0) (hδ : δ ≠ 0) (hγ : γ ≠ 0)
    (hlx : lx ∉ ({0, 1, -1} : Set ℝ)) (hly : ly ∉ ({0, 1, -1} : Set ℝ))
    (hlz : lz ∉ ({0, 1, -1} : Set ℝ))
    (hβx : βx ^ 2 = 1) (hβy : βy ^ 2 = 1) (hβz : βz ^ 2 = 1) :
    weightsK3Std26 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
      s δ γ lx ly lz βx βy βz (Sum.inl ()) =
      k3OriginWeightFormula 0 0 0 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
        s δ γ lx ly lz βx βy βz := by
  rw [← weightsK3Expanded_zero_eq_originWeightFormula 0 0 0 M300 M030 M003 M120 M210 M102
    M201 M012 M021 M111 hs hδ hγ hlx hly hlz hβx hβy hβz]
  rw [weightsK3Std26_def, weightsK3Expanded_def, Sum.elim_inl, Sum.elim_inl]
  congr 1
  simp only [totalWeight_def, weightsK3NonOrigin_def, k3PureAxisWeightsGeneral_std,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    weightsK3TwinsXY_def, weightsK3TwinsXZ_def, weightsK3TwinsYZ_def]
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [abs_zero, zero_div, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]

/-- Existence of a positive speed parameter $s > 0$ and orientation signs
$\beta_x, \beta_y, \beta_z \in \{1, -1\}$ making all 26 standardized **K3** weights nonnegative,
the origin weight $w_0$ strictly positive, and all 26 weights strictly positive whenever the mixed
third-order moments and axial combinations are nonzero. -/
theorem exists_speed_weightsK3Std26_nonneg
    {δ γ lx ly lz : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlx_pos : 0 < lx) (hlx_ne : lx ≠ 1)
    (hly_pos : 0 < ly) (hly_ne : ly ≠ 1)
    (hlz_pos : 0 < lz) (hlz_ne : lz ≠ 1)
    (M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 : ℝ) :
    ∃ s βx βy βz : ℝ,
      0 < s ∧
      βx ∈ ({1, -1} : Set ℝ) ∧ βy ∈ ({1, -1} : Set ℝ) ∧ βz ∈ ({1, -1} : Set ℝ) ∧
      (∀ i : K3Std26Idx,
        0 ≤ weightsK3Std26 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
          s δ γ lx ly lz βx βy βz i) ∧
      0 < weightsK3Std26 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
        s δ γ lx ly lz βx βy βz (Sum.inl ()) ∧
      (M120 ≠ 0 → M210 ≠ 0 → M102 ≠ 0 → M201 ≠ 0 → M012 ≠ 0 → M021 ≠ 0 → M111 ≠ 0 →
        M300 + (M120 + M102) * (δ ^ 2 - 1) ≠ 0 →
        M030 + (M210 + M012) * (δ ^ 2 - 1) ≠ 0 →
        M003 + (M201 + M021) * (δ ^ 2 - 1) ≠ 0 →
        ∀ i : K3Std26Idx,
          0 < weightsK3Std26 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
            s δ γ lx ly lz βx βy βz i) := by
  let βx := k3BetaChoice M300 M120 M102 δ lx
  let βy := k3BetaChoice M030 M210 M012 δ ly
  let βz := k3BetaChoice M003 M201 M021 δ lz
  let b0 := k3ParamB0 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 δ γ lx ly lz βx βy βz
  let sMin := k3SpeedMin 0 0 0 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
    δ γ lx ly lz βx βy βz
  let s := 3 + |b0| + max 0 sMin
  have hs3 : 3 ≤ s := by
    have : 0 ≤ |b0| := abs_nonneg b0
    have : 0 ≤ max 0 sMin := le_max_left 0 sMin
    dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs_gt_min : sMin < s := by
    have : 0 ≤ |b0| := abs_nonneg b0
    have : sMin ≤ max 0 sMin := le_max_right 0 sMin
    dsimp [s]; linarith
  have ha0 : 0 < k3ParamA 0 0 := by norm_num [k3ParamA_def]
  rcases (k3SpeedMin_lt_iff 0 0 0 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
    δ γ lx ly lz βx βy βz hs_pos ha0 ha0 ha0).mp hs_gt_min with
    ⟨hwx0, hwx1, hwy0, hwy1, hwz0, hwz1⟩
  have hwx2_nn := k3PureAxisWeights_two_nonneg M300 M120 M102 0 0 M210 M201 M111 δ γ
    hs_pos hlx_pos
  have hwy2_nn := k3PureAxisWeights_two_nonneg M030 M210 M012 0 0 M120 M021 M111 δ γ
    hs_pos hly_pos
  have hwz2_nn := k3PureAxisWeights_two_nonneg M003 M201 M021 0 0 M102 M012 M111 δ γ
    hs_pos hlz_pos
  have hlx_valid : lx ∉ ({0, 1, -1} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hlx_pos.ne', hlx_ne, by linarith⟩
  have hly_valid : ly ∉ ({0, 1, -1} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hly_pos.ne', hly_ne, by linarith⟩
  have hlz_valid : lz ∉ ({0, 1, -1} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hlz_pos.ne', hlz_ne, by linarith⟩
  have hw0 : 0 < weightsK3Std26 M300 M030 M003 M120 M210 M102 M201 M012 M021 M111
      s δ γ lx ly lz βx βy βz (Sum.inl ()) := by
    rw [weightsK3Std26_zero_eq_originWeightFormula M300 M030 M003 M120 M210 M102 M201 M012 M021
      M111 hs_pos.ne' hδ.ne' hγ.ne' hlx_valid hly_valid hlz_valid
      (k3BetaChoice_sq _ _ _ _ _) (k3BetaChoice_sq _ _ _ _ _) (k3BetaChoice_sq _ _ _ _ _),
      k3OriginWeightFormula_def]
    have ha0_val : k3ParamA0 0 0 0 δ = -3 := by norm_num [k3ParamA0_def]
    rw [ha0_val]
    apply div_pos _ (pow_pos hs_pos 3)
    have hb0_le : |b0| ≤ s := by
      have : 0 ≤ max 0 sMin := le_max_left 0 sMin
      dsimp [s]; linarith
    have hb0_ge : -s ≤ b0 := by linarith [neg_abs_le b0]
    have hs2 : 9 ≤ s ^ 2 := by nlinarith
    have hcb : s ^ 3 = s * s ^ 2 := by ring
    change 0 < s ^ 3 + -3 * s + b0
    rw [hcb]; nlinarith
  have hst_pos : 0 < 2 * (s / δ) ^ 3 := by have := div_pos hs_pos hδ; positivity
  refine ⟨s, βx, βy, βz, hs_pos, k3BetaChoice_mem _ _ _ _ _, k3BetaChoice_mem _ _ _ _ _,
    k3BetaChoice_mem _ _ _ _ _, fun i ↦ ?_, hw0,
    fun h120 h210 h102 h201 h012 h021 h111 hx_num hy_num hz_num i ↦ ?_⟩
  · rcases i with ⟨⟩ | j | ((j | j | j) | j)
    · exact hw0.le
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr, Sum.elim_inl]
      fin_cases j
      exacts [hwx0.le, hwx1.le, hwx2_nn, hwy0.le, hwy1.le, hwy2_nn, hwz0.le, hwz1.le, hwz2_nn]
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr, Sum.elim_inl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> positivity
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr, Sum.elim_inl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> positivity
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr, Sum.elim_inl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> positivity
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr]
      exact weightsK3Quad_nonneg M111 hs_pos hγ j
  · have hwx2_pos := (k3PureAxisWeights_two_pos_iff M300 M120 M102 0 0 M210 M201 M111 δ γ
      hs_pos hlx_pos hlx_ne).mpr hx_num
    have hwy2_pos := (k3PureAxisWeights_two_pos_iff M030 M210 M012 0 0 M120 M021 M111 δ γ
      hs_pos hly_pos hly_ne).mpr hy_num
    have hwz2_pos := (k3PureAxisWeights_two_pos_iff M003 M201 M021 0 0 M102 M012 M111 δ γ
      hs_pos hlz_pos hlz_ne).mpr hz_num
    rcases i with ⟨⟩ | j | ((j | j | j) | j)
    · exact hw0
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr, Sum.elim_inl]
      fin_cases j
      exacts [hwx0, hwx1, hwx2_pos, hwy0, hwy1, hwy2_pos, hwz0, hwz1, hwz2_pos]
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr, Sum.elim_inl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, div_pos_iff_of_pos_right hst_pos, abs_pos]
      exacts [h120, h120, h210, h210]
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr, Sum.elim_inl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, div_pos_iff_of_pos_right hst_pos, abs_pos]
      exacts [h102, h102, h201, h201]
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr, Sum.elim_inl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, div_pos_iff_of_pos_right hst_pos, abs_pos]
      exacts [h012, h012, h021, h021]
    · rw [weightsK3Std26_def]; dsimp only [Sum.elim_inr]
      exact (weightsK3Quad_pos_iff M111 hs_pos hγ j).mpr h111

/-- For any standardized 3D ensemble (`IsStandardized3D vOrig wOrig`), omitting any zero-weight
particles from the 26-particle **K3** solution yields $1 \le m \le 26$ reduced particles with
strictly positive weights preserving all 20 velocity moments up to order $3$. -/
theorem exists_k3_std26_positive_reduction {ι : Type*} [Fintype ι]
    (vOrig : ι → EuclideanSpace ℝ (Fin 3)) (wOrig : ι → ℝ)
    (hStd : IsStandardized3D vOrig wOrig) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ 26)
      (uRed : Fin m → EuclideanSpace ℝ (Fin 3)) (wRed : Fin m → ℝ),
      (∀ i : Fin m, 0 < wRed i) ∧
      PreservesMomentsUpTo 3 vOrig wOrig uRed wRed := by
  classical
  have hδ : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hγ : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hl_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hl_ne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hl_valid : (1 / 2 : ℝ) ∉ ({0, 1, -1} : Set ℝ) := by norm_num
  obtain ⟨s, βx, βy, βz, hs_pos, hβx_mem, hβy_mem, hβz_mem, hw_nn, hw0_pos, -⟩ :=
    exists_speed_weightsK3Std26_nonneg hδ hγ hl_pos hl_ne hl_pos hl_ne hl_pos hl_ne
      (moment3D vOrig wOrig 3 0 0) (moment3D vOrig wOrig 0 3 0) (moment3D vOrig wOrig 0 0 3)
      (moment3D vOrig wOrig 1 2 0) (moment3D vOrig wOrig 2 1 0) (moment3D vOrig wOrig 1 0 2)
      (moment3D vOrig wOrig 2 0 1) (moment3D vOrig wOrig 0 1 2) (moment3D vOrig wOrig 0 2 1)
      (moment3D vOrig wOrig 1 1 1)
  have hβx_sq : βx ^ 2 = 1 := by rcases hβx_mem with rfl | rfl <;> norm_num
  have hβy_sq : βy ^ 2 = 1 := by rcases hβy_mem with rfl | rfl <;> norm_num
  have hβz_sq : βz ^ 2 = 1 := by rcases hβz_mem with rfl | rfl <;> norm_num
  let u26 := velocitiesK3Std26
    (moment3D vOrig wOrig 1 2 0) (moment3D vOrig wOrig 2 1 0) (moment3D vOrig wOrig 1 0 2)
    (moment3D vOrig wOrig 2 0 1) (moment3D vOrig wOrig 0 1 2) (moment3D vOrig wOrig 0 2 1)
    (moment3D vOrig wOrig 1 1 1) s (√2) (√3) (1 / 2) (1 / 2) (1 / 2) βx βy βz
  let w26 := weightsK3Std26
    (moment3D vOrig wOrig 3 0 0) (moment3D vOrig wOrig 0 3 0) (moment3D vOrig wOrig 0 0 3)
    (moment3D vOrig wOrig 1 2 0) (moment3D vOrig wOrig 2 1 0) (moment3D vOrig wOrig 1 0 2)
    (moment3D vOrig wOrig 2 0 1) (moment3D vOrig wOrig 0 1 2) (moment3D vOrig wOrig 0 2 1)
    (moment3D vOrig wOrig 1 1 1) s (√2) (√3) (1 / 2) (1 / 2) (1 / 2) βx βy βz
  have hpres26 := preservesMomentsUpTo_three_k3Std26 vOrig wOrig hStd
    hs_pos.ne' hδ.ne' hγ.ne' hl_valid hl_valid hl_valid hβx_sq hβy_sq hβz_sq
  let SubIdx := {i : K3Std26Idx // 0 < w26 i}
  let m := Fintype.card SubIdx
  have hm_pos : 1 ≤ m :=
    Nat.succ_le_of_lt (@Fintype.card_pos SubIdx _ ⟨⟨Sum.inl (), hw0_pos⟩⟩)
  have hm_le : m ≤ 26 := by
    calc
      m = Fintype.card SubIdx := rfl
      _ ≤ Fintype.card K3Std26Idx := Fintype.card_subtype_le _
      _ = 26 := card_k3Std26Idx
  let e : Fin m ≃ SubIdx := (Fintype.equivFin SubIdx).symm
  refine ⟨m, hm_pos, hm_le, fun j ↦ u26 (e j).1, fun j ↦ w26 (e j).1, fun j ↦ (e j).2, ?_⟩
  rw [preservesMomentsUpTo_iff]
  intro k hk
  have heq1 : particleMoment (fun j : Fin m ↦ u26 (e j).1) (fun j : Fin m ↦ w26 (e j).1) k =
      particleMoment (fun x : SubIdx ↦ u26 x.1) (fun x : SubIdx ↦ w26 x.1) k :=
    particleMoment_congr_equiv e (fun x : SubIdx ↦ u26 x.1) (fun x : SubIdx ↦ w26 x.1) k
  rw [heq1, particleMoment_subtype_pos_of_nonneg u26 hw_nn k]
  exact preservesMomentsUpTo_iff.mp hpres26 k hk

/-- End-to-end general-frame positive-weight cubic reduction theorem: for every finite 3D weighted
particle ensemble `(v, w)` with `0 < totalWeight w` and strictly positive definite empirical
covariance `(covarianceMatrix v w).PosDef`, combining 4-step standardization, **K3** reduction, and
inverse standardization produces $1 \le m \le 26$ reduced particles with strictly positive weights
preserving all 20 discrete velocity moments up to order $3$. -/
theorem exists_k3_positive_reduction_of_posDef {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ)
    (hw : 0 < totalWeight w) (hCov : (covarianceMatrix v w).PosDef) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ 26)
      (vRed : Fin m → EuclideanSpace ℝ (Fin 3)) (wRed : Fin m → ℝ),
      (∀ i : Fin m, 0 < wRed i) ∧
      PreservesMomentsUpTo 3 v w vRed wRed := by
  have hStd := isStandardized3D_standardize hw.ne' hCov
  obtain ⟨m, hm1, hm26, uRed, wRedStd, hwRedStd, hPresStd⟩ :=
    exists_k3_std26_positive_reduction (fun j ↦ standardizeVel v w hCov (v j))
      (normalizeWeights w) hStd
  rcases preservesMomentsUpTo_unstandardize_pos hw hCov hPresStd hwRedStd with ⟨hwPos, hPres⟩
  exact ⟨m, hm1, hm26, fun i ↦ unstandardizeVel v w hCov (uRed i),
    fun i ↦ totalWeight w * wRedStd i, hwPos, hPres⟩

/-! ### 3. Concrete intended-domain joint non-vacuity witnesses -/

private def octantWitnessVel : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![vel3 1 1 1, vel3 1 (-1) (-1), vel3 (-1) 1 (-1), vel3 (-1) (-1) 1]

private def octantWitnessWeights : Fin 4 → ℝ := fun _ ↦ 1 / 4

private lemma norm_vel3_le_seven {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 49) :
    vel3 x y z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖vel3 x y z‖ ^ 2 ≤ 7 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, vel3_apply_zero, vel3_apply_one, vel3_apply_two]
    linarith
  nlinarith [norm_nonneg (vel3 x y z)]

private lemma span_eq_top_of_coord_basis {ι : Type*}
    {u : ι → EuclideanSpace ℝ (Fin 3)}
    (hx : vel3 1 0 0 ∈ Submodule.span ℝ (Set.range u))
    (hy : vel3 0 1 0 ∈ Submodule.span ℝ (Set.range u))
    (hz : vel3 0 0 1 ∈ Submodule.span ℝ (Set.range u)) :
    Submodule.span ℝ (Set.range u) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx_eq : x = x 0 • vel3 1 0 0 + x 1 • vel3 0 1 0 + x 2 • vel3 0 0 1 := by
    ext a; fin_cases a <;> simp
  rw [hx_eq]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ (x 0) hx) (Submodule.smul_mem _ (x 1) hy))
    (Submodule.smul_mem _ (x 2) hz)

private lemma octantWitness_isStandardized3D :
    IsStandardized3D octantWitnessVel octantWitnessWeights := by
  rw [isStandardized3D_iff]
  simp only [moment3D_eq_sum, Fin.sum_univ_four, octantWitnessVel, octantWitnessWeights,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    vel3_apply_zero, vel3_apply_one, vel3_apply_two]
  norm_num

private lemma octantWitness_posDef :
    (covarianceMatrix octantWitnessVel octantWitnessWeights).PosDef := by
  apply covarianceMatrix_posDef_of_span_eq_top (fun _ ↦ by norm_num [octantWitnessWeights])
  have hd : driftVelocity octantWitnessVel octantWitnessWeights = 0 := by
    ext a
    have htw : totalWeight octantWitnessWeights = 1 := by
      rw [totalWeight_def, Fin.sum_univ_four]; norm_num [octantWitnessWeights]
    rw [driftVelocity_apply, htw]
    fin_cases a <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four, octantWitnessVel,
        octantWitnessWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vel3_apply_zero, vel3_apply_one, vel3_apply_two, PiLp.zero_apply]; norm_num)
  simp only [hd, sub_zero]
  have h0 : octantWitnessVel 0 ∈ Submodule.span ℝ (Set.range octantWitnessVel) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h1 : octantWitnessVel 1 ∈ Submodule.span ℝ (Set.range octantWitnessVel) :=
    Submodule.subset_span ⟨1, rfl⟩
  have h2 : octantWitnessVel 2 ∈ Submodule.span ℝ (Set.range octantWitnessVel) :=
    Submodule.subset_span ⟨2, rfl⟩
  have h3 : octantWitnessVel 3 ∈ Submodule.span ℝ (Set.range octantWitnessVel) :=
    Submodule.subset_span ⟨3, rfl⟩
  apply span_eq_top_of_coord_basis
  · have heq : vel3 1 0 0 = (1 / 2 : ℝ) • (octantWitnessVel 0 + octantWitnessVel 1) := by
      ext a; fin_cases a <;> norm_num [octantWitnessVel]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ h0 h1)
  · have heq : vel3 0 1 0 = (1 / 2 : ℝ) • (octantWitnessVel 0 + octantWitnessVel 2) := by
      ext a; fin_cases a <;> norm_num [octantWitnessVel]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ h0 h2)
  · have heq : vel3 0 0 1 = (1 / 2 : ℝ) • (octantWitnessVel 0 + octantWitnessVel 3) := by
      ext a; fin_cases a <;> norm_num [octantWitnessVel]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ h0 h3)

private def negCovWitnessVel : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![vel3 0 0 0, vel3 2 0 0, vel3 0 2 0, vel3 0 0 2, vel3 (-1) 2 1]

private def negCovWitnessWeights : Fin 5 → ℝ := fun _ ↦ 1 / 5

private lemma negCovWitness_posDef :
    (covarianceMatrix negCovWitnessVel negCovWitnessWeights).PosDef := by
  apply covarianceMatrix_posDef_of_span_eq_top (fun _ ↦ by norm_num [negCovWitnessWeights])
  let f := fun j : Fin 5 ↦ negCovWitnessVel j - driftVelocity negCovWitnessVel negCovWitnessWeights
  have hf : ∀ j : Fin 5, f j ∈ Submodule.span ℝ (Set.range f) :=
    fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  apply span_eq_top_of_coord_basis
  · have heq : vel3 1 0 0 = (1 / 2 : ℝ) • (f 1 - f 0) := by
      ext a; fin_cases a <;> simp [f, negCovWitnessVel]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hf 1) (hf 0))
  · have heq : vel3 0 1 0 = (1 / 2 : ℝ) • (f 2 - f 0) := by
      ext a; fin_cases a <;> simp [f, negCovWitnessVel]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hf 2) (hf 0))
  · have heq : vel3 0 0 1 = (1 / 2 : ℝ) • (f 3 - f 0) := by
      ext a; fin_cases a <;> simp [f, negCovWitnessVel]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hf 3) (hf 0))

/-- Joint non-vacuity witness inside the simulation ball `Metric.closedBall 0 7`: there exists a
finite 3D particle ensemble with strictly positive weights summing to $1$, velocities in
`Metric.closedBall 0 7`, strictly positive definite empirical covariance, nonzero mixed pair moment
$M_{110} < 0$, and nonzero triple moment $M_{111} \neq 0$, admitting a positive-weight **K3**
reduction of size $1 \le m \le 26$ preserving all 20 moments up to order $3$. -/
theorem exists_nondegenerate_ensemble_closedBall_k3 :
    ∃ (v : Fin 5 → EuclideanSpace ℝ (Fin 3)) (w : Fin 5 → ℝ),
      (∀ j, v j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7) ∧
      (∀ j, 0 < w j) ∧
      totalWeight w = 1 ∧
      (covarianceMatrix v w).PosDef ∧
      moment3D v w 1 1 0 < 0 ∧
      moment3D v w 1 1 1 ≠ 0 ∧
      ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ 26)
        (vRed : Fin m → EuclideanSpace ℝ (Fin 3)) (wRed : Fin m → ℝ),
        (∀ i : Fin m, 0 < wRed i) ∧
        PreservesMomentsUpTo 3 v w vRed wRed := by
  have htw : totalWeight negCovWitnessWeights = 1 := by
    rw [totalWeight_def, Fin.sum_univ_five]; norm_num [negCovWitnessWeights]
  have htw_pos : 0 < totalWeight negCovWitnessWeights := by linarith
  refine ⟨negCovWitnessVel, negCovWitnessWeights, ?_, ?_, htw, negCovWitness_posDef, ?_, ?_,
    exists_k3_positive_reduction_of_posDef negCovWitnessVel negCovWitnessWeights
      htw_pos negCovWitness_posDef⟩
  · intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      negCovWitnessVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact norm_vel3_le_seven (by norm_num)
  · intro j; norm_num [negCovWitnessWeights]
  · rw [moment3D_eq_sum, Fin.sum_univ_five]
    norm_num [negCovWitnessVel, negCovWitnessWeights]
  · rw [moment3D_eq_sum, Fin.sum_univ_five]
    norm_num [negCovWitnessVel, negCovWitnessWeights]

/-! ### 4. Source discrepancy counterexamples for order $K = 3$ -/

/-- Uncorrected $xy$-twin velocity formula omitting the sign factor
$\alpha_{110} = M_{110} / |M_{110}|$ on the first twin pair. -/
def printedVelocitiesK3TwinsXY (M120 M210 s δ : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  let st := s / δ
  ![vel3 st st 0, vel3 (-st) (-st) 0,
    vel3 (st * unitSign M120) st 0, vel3 (st * unitSign M120) (-st) 0,
    vel3 st (st * unitSign M210) 0, vel3 (-st) (st * unitSign M210) 0]

/-- Counterexample for the uncorrected $xy$-twin velocities: on a positive-weight 3D ensemble in
`Metric.closedBall 0 7` with `(covarianceMatrix v w).PosDef` and $M_{110} < 0$, omitting
$\alpha_{110}$ on the first twin pair violates quadrant sign-compatibility and produces
$|M_{110}| \neq M_{110}$ for all $s, \delta > 0$. -/
theorem erratum_k3_printed_twinsXY_m110_neg :
    ∃ (v : Fin 5 → EuclideanSpace ℝ (Fin 3)) (w : Fin 5 → ℝ),
      (∀ j, v j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7) ∧
      (∀ j, 0 < w j) ∧
      (covarianceMatrix v w).PosDef ∧
      moment3D v w 1 1 0 < 0 ∧
      ∀ {s δ : ℝ}, 0 < s → 0 < δ →
        ¬ IsSignCompatible
            (printedVelocitiesK3TwinsXY (moment3D v w 1 2 0) (moment3D v w 2 1 0) s δ 0)
            ![1, 1, 0] (moment3D v w 1 1 0) ∧
        moment3D (printedVelocitiesK3TwinsXY (moment3D v w 1 2 0) (moment3D v w 2 1 0) s δ)
          (weightsK3TwinsXY (moment3D v w 1 1 0) (moment3D v w 1 2 0) (moment3D v w 2 1 0) s δ)
          1 1 0 ≠ moment3D v w 1 1 0 := by
  refine ⟨negCovWitnessVel, negCovWitnessWeights, ?_, fun _ ↦ by norm_num [negCovWitnessWeights],
    negCovWitness_posDef, ?_, fun {s δ} hs hδ ↦ ⟨?_, ?_⟩⟩
  · intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      negCovWitnessVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact norm_vel3_le_seven (by norm_num)
  · rw [moment3D_eq_sum, Fin.sum_univ_five]; norm_num [negCovWitnessVel, negCovWitnessWeights]
  · have hm : moment3D negCovWitnessVel negCovWitnessWeights 1 1 0 = -2 / 5 := by
      rw [moment3D_eq_sum, Fin.sum_univ_five]; norm_num [negCovWitnessVel, negCovWitnessWeights]
    have hst : 0 < s / δ := div_pos hs hδ
    rw [hm, isSignCompatible_m110_neg_iff (by norm_num)]
    simp only [printedVelocitiesK3TwinsXY, Matrix.cons_val_zero, vel3_apply_zero, vel3_apply_one]
    intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  · have hm : moment3D negCovWitnessVel negCovWitnessWeights 1 1 0 = -2 / 5 := by
      rw [moment3D_eq_sum, Fin.sum_univ_five]; norm_num [negCovWitnessVel, negCovWitnessWeights]
    have hst : (s / δ) ≠ 0 := (div_pos hs hδ).ne'
    rw [hm, moment3D_eq_sum, Fin.sum_univ_six]
    simp only [printedVelocitiesK3TwinsXY, weightsK3TwinsXY_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, vel3_apply_zero, vel3_apply_one, pow_one, pow_zero,
      mul_one]
    have hval : |-2 / 5| / (2 * (s / δ) ^ 2) * (s / δ * (s / δ)) +
        |-2 / 5| / (2 * (s / δ) ^ 2) * (-(s / δ) * -(s / δ)) +
        |moment3D negCovWitnessVel negCovWitnessWeights 1 2 0| / (2 * (s / δ) ^ 3) *
          (s / δ * unitSign (moment3D negCovWitnessVel negCovWitnessWeights 1 2 0) * (s / δ)) +
        |moment3D negCovWitnessVel negCovWitnessWeights 1 2 0| / (2 * (s / δ) ^ 3) *
          (s / δ * unitSign (moment3D negCovWitnessVel negCovWitnessWeights 1 2 0) * -(s / δ)) +
        |moment3D negCovWitnessVel negCovWitnessWeights 2 1 0| / (2 * (s / δ) ^ 3) *
          (s / δ * (s / δ * unitSign (moment3D negCovWitnessVel negCovWitnessWeights 2 1 0))) +
        |moment3D negCovWitnessVel negCovWitnessWeights 2 1 0| / (2 * (s / δ) ^ 3) *
          (-(s / δ) * (s / δ * unitSign (moment3D negCovWitnessVel negCovWitnessWeights 2 1 0))) =
        2 / 5 := by
      rw [abs_of_neg (by norm_num : (-2 / 5 : ℝ) < 0)]
      field_simp
      ring
    rw [hval]; norm_num

/-- Uncorrected pure-axis mixed-cubic parameter $b_x$ with $-\gamma |M_{111}|$ instead of
$+\gamma |M_{111}|$. -/
def printedK3ParamB (M3adj1 M3adj2 M3adj3 M3adj4 M111 δ γ : ℝ) : ℝ :=
  δ * (|M3adj1| + |M3adj2| + |M3adj3| + |M3adj4|) - γ * |M111|

/-- Counterexample for `printedK3ParamB`: on a standardized 3D ensemble in `Metric.closedBall 0 7`
with `(covarianceMatrix v w).PosDef`, $M_{111} = 1$, and all other third moments zero (so
$c_{x\pm} = 0$), substituting `printedK3ParamB` into the pure-$x$ weight formula fails
$\mathbf{P}_x \mathbf{w}_x = \widetilde{\boldsymbol{\mu}}_x$ for all $s > 0$, $\gamma > 0$,
$l_x \notin \{0, 1, -1\}$, and $\beta_x \in \{1, -1\}$. -/
theorem erratum_k3_printed_paramB_m111 :
    ∃ (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → ℝ),
      (∀ j, v j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7) ∧
      (∀ j, 0 < w j) ∧
      IsStandardized3D v w ∧
      (covarianceMatrix v w).PosDef ∧
      ∀ {s δ γ lx βx : ℝ}, 0 < s → 0 < γ → βx ∈ ({1, -1} : Set ℝ) →
        let bxPrint := printedK3ParamB (moment3D v w 1 2 0) (moment3D v w 1 0 2)
          (moment3D v w 2 1 0) (moment3D v w 2 0 1) (moment3D v w 1 1 1) δ γ
        let cpx := k3ParamCPlus (moment3D v w 3 0 0) (moment3D v w 1 2 0) (moment3D v w 1 0 2)
          δ lx βx
        let cmx := k3ParamCMinus (moment3D v w 3 0 0) (moment3D v w 1 2 0) (moment3D v w 1 0 2)
          δ lx βx
        let ax := k3ParamA (moment3D v w 1 1 0) (moment3D v w 1 0 1)
        let wxPrint : Fin 3 → ℝ :=
          ![(ax * s - bxPrint - cpx) / (2 * s ^ 3),
            (ax * s - bxPrint - cmx) / (2 * s ^ 3),
            βx * (moment3D v w 3 0 0 + (moment3D v w 1 2 0 + moment3D v w 1 0 2) * (δ ^ 2 - 1)) /
              ((lx ^ 2 - 1) * lx * s ^ 3)]
        pureAxisBlock ![βx * s, -βx * s, βx * lx * s] *ᵥ wxPrint ≠
          modifiedMomentK3X (moment3D v w 1 0 0) (moment3D v w 2 0 0) (moment3D v w 3 0 0)
            (moment3D v w 1 1 0) (moment3D v w 1 0 1) (moment3D v w 1 2 0) (moment3D v w 2 1 0)
            (moment3D v w 1 0 2) (moment3D v w 2 0 1) (moment3D v w 1 1 1) s δ γ := by
  refine ⟨octantWitnessVel, octantWitnessWeights, ?_, fun _ ↦ by norm_num [octantWitnessWeights],
    octantWitness_isStandardized3D, octantWitness_posDef, ?_⟩
  · intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      octantWitnessVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact norm_vel3_le_seven (by norm_num)
  · intro s δ γ lx βx hs hγ hβx
    dsimp only
    intro heq
    have hrow := congr_fun heq 1
    have hmoms :
        moment3D octantWitnessVel octantWitnessWeights 1 0 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 2 0 0 = 1 ∧
        moment3D octantWitnessVel octantWitnessWeights 3 0 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 1 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 0 1 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 2 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 2 1 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 0 2 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 2 0 1 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 1 1 = 1 := by
      simp only [moment3D_eq_sum, Fin.sum_univ_four, octantWitnessVel, octantWitnessWeights,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vel3_apply_zero, vel3_apply_one, vel3_apply_two]
      norm_num
    rcases hmoms with ⟨m100, m200, m300, m110, m101, m120, m210, m102, m201, m111⟩
    rw [m100, m200, m300, m110, m101, m120, m210, m102, m201, m111] at hrow
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hrow
    simp only [pureAxisBlock_apply, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, modifiedMomentK3X_def, printedK3ParamB, k3ParamA_def, k3ParamCPlus_def,
      k3ParamCMinus_def, abs_zero, abs_one, add_zero, mul_zero, zero_mul, sub_zero, zero_sub,
      zero_div, mul_one] at hrow
    have hβ2 : βx ^ 2 = 1 := by rcases hβx with rfl | rfl <;> norm_num
    have hs_ne : s ≠ 0 := hs.ne'
    have hsimp : (βx * s) ^ (1 + 1) * ((1 * s - -γ) / (2 * s ^ 3)) +
        (-βx * s) ^ (1 + 1) * ((1 * s - -γ) / (2 * s ^ 3)) = 1 + γ / s := by
      calc
        (βx * s) ^ (1 + 1) * ((1 * s - -γ) / (2 * s ^ 3)) +
            (-βx * s) ^ (1 + 1) * ((1 * s - -γ) / (2 * s ^ 3))
          = βx ^ 2 * (s ^ 2 * ((s + γ) / (2 * s ^ 3)) + s ^ 2 * ((s + γ) / (2 * s ^ 3))) := by ring
        _ = 1 + γ / s := by rw [hβ2, one_mul]; field_simp; ring
    rw [hsimp] at hrow
    have hpos : 0 < γ / s := div_pos hγ hs
    linarith

private def axisWitnessVel : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![vel3 3 0 0, vel3 (-1) 0 0, vel3 0 3 0, vel3 0 (-1) 0, vel3 0 0 3, vel3 0 0 (-1)]

private def axisWitnessWeights : Fin 6 → ℝ :=
  ![1 / 12, 1 / 4, 1 / 12, 1 / 4, 1 / 12, 1 / 4]

private lemma axisWitness_isStandardized3D :
    IsStandardized3D axisWitnessVel axisWitnessWeights := by
  rw [isStandardized3D_iff]
  simp only [moment3D_eq_sum, Fin.sum_univ_six, axisWitnessVel, axisWitnessWeights,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    vel3_apply_zero, vel3_apply_one, vel3_apply_two]
  norm_num

private lemma axisWitness_posDef :
    (covarianceMatrix axisWitnessVel axisWitnessWeights).PosDef := by
  apply covarianceMatrix_posDef_of_span_eq_top
  · intro j; fin_cases j <;> norm_num [axisWitnessWeights]
  · have hd : driftVelocity axisWitnessVel axisWitnessWeights = 0 := by
      ext a
      have htw : totalWeight axisWitnessWeights = 1 := by
        rw [totalWeight_def, Fin.sum_univ_six]; norm_num [axisWitnessWeights]
      rw [driftVelocity_apply, htw]
      fin_cases a <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_six, axisWitnessVel,
          axisWitnessWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          vel3_apply_zero, vel3_apply_one, vel3_apply_two, PiLp.zero_apply]; norm_num)
    simp only [hd, sub_zero]
    apply span_eq_top_of_coord_basis
    · have heq : vel3 1 0 0 = (1 / 3 : ℝ) • axisWitnessVel 0 := by
        ext a; fin_cases a <;> norm_num [axisWitnessVel]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · have heq : vel3 0 1 0 = (1 / 3 : ℝ) • axisWitnessVel 2 := by
        ext a; fin_cases a <;> norm_num [axisWitnessVel]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · have heq : vel3 0 0 1 = (1 / 3 : ℝ) • axisWitnessVel 4 := by
        ext a; fin_cases a <;> norm_num [axisWitnessVel]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨4, rfl⟩)

/-- Uncorrected pure-axis weight vector using $- c_{a-}$ instead of $+ c_{a-}$ on the second
component (with $b_a$ otherwise repaired). -/
def printedK3PureAxisWeightsCMinus
    (M3 M3a M3b M2adj1 M2adj2 M3other1 M3other2 M111 s δ γ l β : ℝ) : Fin 3 → ℝ :=
  let a := k3ParamA M2adj1 M2adj2
  let b := k3ParamB M3a M3b M3other1 M3other2 M111 δ γ
  let cp := k3ParamCPlus M3 M3a M3b δ l β
  let cm := k3ParamCMinus M3 M3a M3b δ l β
  ![(a * s - b - cp) / (2 * s ^ 3),
    (a * s - b - cm) / (2 * s ^ 3),
    β * (M3 + (M3a + M3b) * (δ ^ 2 - 1)) / ((l ^ 2 - 1) * l * s ^ 3)]

/-- Counterexample for `printedK3PureAxisWeightsCMinus`: on a standardized 3D ensemble in
`Metric.closedBall 0 7` with `(covarianceMatrix v w).PosDef` and all mixed moments zero (so
$b_x = 0$), the `- c_{x-}` sign fails $\mathbf{P}_x \mathbf{w}_x = \widetilde{\boldsymbol{\mu}}_x$
for all $s > 0$, $0 < l_x \neq 1$, and $\beta_x \in \{1, -1\}$. -/
theorem erratum_k3_printed_cMinus_sign :
    ∃ (v : Fin 6 → EuclideanSpace ℝ (Fin 3)) (w : Fin 6 → ℝ),
      (∀ j, v j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7) ∧
      (∀ j, 0 < w j) ∧
      IsStandardized3D v w ∧
      (covarianceMatrix v w).PosDef ∧
      ∀ {s δ γ lx βx : ℝ}, 0 < s → 0 < lx → lx ≠ 1 → βx ∈ ({1, -1} : Set ℝ) →
        pureAxisBlock ![βx * s, -βx * s, βx * lx * s] *ᵥ
          printedK3PureAxisWeightsCMinus
            (moment3D v w 3 0 0) (moment3D v w 1 2 0) (moment3D v w 1 0 2)
            (moment3D v w 1 1 0) (moment3D v w 1 0 1) (moment3D v w 2 1 0) (moment3D v w 2 0 1)
            (moment3D v w 1 1 1) s δ γ lx βx ≠
          modifiedMomentK3X (moment3D v w 1 0 0) (moment3D v w 2 0 0) (moment3D v w 3 0 0)
            (moment3D v w 1 1 0) (moment3D v w 1 0 1) (moment3D v w 1 2 0) (moment3D v w 2 1 0)
            (moment3D v w 1 0 2) (moment3D v w 2 0 1) (moment3D v w 1 1 1) s δ γ := by
  refine ⟨axisWitnessVel, axisWitnessWeights, ?_, ?_,
    axisWitness_isStandardized3D, axisWitness_posDef, ?_⟩
  · intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      axisWitnessVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact norm_vel3_le_seven (by norm_num)
  · intro j; fin_cases j <;> norm_num [axisWitnessWeights]
  · intro s δ γ lx βx hs hlx_pos hlx_ne hβx heq
    have hrow := congr_fun heq 0
    have hmoms :
        moment3D axisWitnessVel axisWitnessWeights 1 0 0 = 0 ∧
        moment3D axisWitnessVel axisWitnessWeights 2 0 0 = 1 ∧
        moment3D axisWitnessVel axisWitnessWeights 3 0 0 = 2 ∧
        moment3D axisWitnessVel axisWitnessWeights 1 1 0 = 0 ∧
        moment3D axisWitnessVel axisWitnessWeights 1 0 1 = 0 ∧
        moment3D axisWitnessVel axisWitnessWeights 1 2 0 = 0 ∧
        moment3D axisWitnessVel axisWitnessWeights 2 1 0 = 0 ∧
        moment3D axisWitnessVel axisWitnessWeights 1 0 2 = 0 ∧
        moment3D axisWitnessVel axisWitnessWeights 2 0 1 = 0 ∧
        moment3D axisWitnessVel axisWitnessWeights 1 1 1 = 0 := by
      simp only [moment3D_eq_sum, Fin.sum_univ_six, axisWitnessVel, axisWitnessWeights,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vel3_apply_zero, vel3_apply_one, vel3_apply_two]
      norm_num
    rcases hmoms with ⟨m100, m200, m300, m110, m101, m120, m210, m102, m201, m111⟩
    rw [m100, m200, m300, m110, m101, m120, m210, m102, m201, m111] at hrow
    have hl_valid : lx ∉ ({0, 1, -1} : Set ℝ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hlx_pos.ne', hlx_ne, by linarith⟩
    have hβ2 : βx ^ 2 = 1 := by rcases hβx with rfl | rfl <;> norm_num
    have htrue := congr_fun
      (pureAxisBlock_mulVec_k3PureAxisWeights 2 0 0 0 0 0 0 0
        (δ := δ) (γ := γ) hs.ne' hl_valid hβ2) 0
    rw [← htrue] at hrow
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_three] at hrow
    simp only [pureAxisBlock_apply, Fin.val_zero, zero_add, pow_one,
      printedK3PureAxisWeightsCMinus, k3PureAxisWeights_def, k3ParamCMinus_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_zero, zero_mul, zero_sub] at hrow
    have hdiff : (-βx * s) * ((k3ParamA 0 0 * s - k3ParamB 0 0 0 0 0 δ γ -
          βx * -2 / (lx + 1)) / (2 * s ^ 3)) -
        (-βx * s) * ((k3ParamA 0 0 * s - k3ParamB 0 0 0 0 0 δ γ +
          βx * -2 / (lx + 1)) / (2 * s ^ 3)) = 0 := by linarith
    have hs_ne : s ≠ 0 := hs.ne'
    have hl1_pos : 0 < lx + 1 := by linarith
    have hl1_ne : lx + 1 ≠ 0 := hl1_pos.ne'
    have hsimp : (-βx * s) * ((k3ParamA 0 0 * s - k3ParamB 0 0 0 0 0 δ γ -
          βx * -2 / (lx + 1)) / (2 * s ^ 3)) -
        (-βx * s) * ((k3ParamA 0 0 * s - k3ParamB 0 0 0 0 0 δ γ +
          βx * -2 / (lx + 1)) / (2 * s ^ 3)) = -2 / ((lx + 1) * s ^ 2) := by
      calc
        (-βx * s) * ((k3ParamA 0 0 * s - k3ParamB 0 0 0 0 0 δ γ -
              βx * -2 / (lx + 1)) / (2 * s ^ 3)) -
            (-βx * s) * ((k3ParamA 0 0 * s - k3ParamB 0 0 0 0 0 δ γ +
              βx * -2 / (lx + 1)) / (2 * s ^ 3))
          = βx ^ 2 * (-2 * s / ((lx + 1) * (2 * s ^ 3))) -
              βx ^ 2 * (2 * s / ((lx + 1) * (2 * s ^ 3))) := by field_simp; ring
        _ = -2 / ((lx + 1) * s ^ 2) := by rw [hβ2, one_mul, one_mul]; field_simp; ring
    rw [hsimp] at hdiff
    have hneg : -2 / ((lx + 1) * s ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith

/-- Uncorrected closed-form origin weight expression $(s^3 - a_0 s + b_0) / (2 s^3)$. -/
def printedK3OriginWeight (a0 b0 s : ℝ) : ℝ :=
  (s ^ 3 - a0 * s + b0) / (2 * s ^ 3)

/-- Uncorrected origin-weight cubic parameter $b_0$ containing $+\gamma(3 - \gamma^3)|M_{111}|$
instead of $+\gamma(3 - \gamma^2)|M_{111}|$. -/
def printedK3ParamB0
    (M300 M030 M003 M120 M210 M102 M201 M012 M021 M111 δ γ lx ly lz βx βy βz : ℝ) : ℝ :=
  βx / lx * M300 + βy / ly * M030 + βz / lz * M003 + γ * (3 - γ ^ 3) * |M111| +
    (δ ^ 2 - 1) * (βx / lx * (M102 + M120) + βy / ly * (M012 + M210) +
      βz / lz * (M021 + M201)) +
    δ * (2 - δ ^ 2) * (|M012| + |M021| + |M102| + |M120| + |M201| + |M210|)

/-- Counterexample for `printedK3OriginWeight`: on a standardized 3D ensemble in
`Metric.closedBall 0 7` with `(covarianceMatrix v w).PosDef` and $M_{111} = 0$ (so
`printedK3ParamB0` and `k3ParamB0` agree), $(s^3 - a_0 s + b_0) / (2 s^3)$ disagrees with the
origin weight $1 - \mathbf{1}\cdot\mathbf{w}$. -/
theorem erratum_k3_printed_w0_formula :
    ∃ (v : Fin 6 → EuclideanSpace ℝ (Fin 3)) (w : Fin 6 → ℝ),
      (∀ j, v j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7) ∧
      (∀ j, 0 < w j) ∧
      IsStandardized3D v w ∧
      (covarianceMatrix v w).PosDef ∧
      printedK3OriginWeight (k3ParamA0 0 0 0 (√2))
        (printedK3ParamB0
          (moment3D v w 3 0 0) (moment3D v w 0 3 0) (moment3D v w 0 0 3)
          (moment3D v w 1 2 0) (moment3D v w 2 1 0) (moment3D v w 1 0 2)
          (moment3D v w 2 0 1) (moment3D v w 0 1 2) (moment3D v w 0 2 1)
          (moment3D v w 1 1 1) (√2) (√3) 2 2 2 1 1 1) 4 ≠
      weightsK3Std26
        (moment3D v w 3 0 0) (moment3D v w 0 3 0) (moment3D v w 0 0 3)
        (moment3D v w 1 2 0) (moment3D v w 2 1 0) (moment3D v w 1 0 2)
        (moment3D v w 2 0 1) (moment3D v w 0 1 2) (moment3D v w 0 2 1)
        (moment3D v w 1 1 1) 4 (√2) (√3) 2 2 2 1 1 1 (Sum.inl ()) := by
  refine ⟨axisWitnessVel, axisWitnessWeights, ?_, ?_,
    axisWitness_isStandardized3D, axisWitness_posDef, ?_⟩
  · intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      axisWitnessVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact norm_vel3_le_seven (by norm_num)
  · intro j; fin_cases j <;> norm_num [axisWitnessWeights]
  · have hδ : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hγ : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hl : (2 : ℝ) ∉ ({0, 1, -1} : Set ℝ) := by norm_num
    rw [weightsK3Std26_zero_eq_originWeightFormula _ _ _ _ _ _ _ _ _ _
      (by norm_num) hδ hγ hl hl hl (by norm_num) (by norm_num) (by norm_num)]
    simp only [moment3D_eq_sum, Fin.sum_univ_six, axisWitnessVel, axisWitnessWeights,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      vel3_apply_zero, vel3_apply_one, vel3_apply_two,
      printedK3OriginWeight, printedK3ParamB0, k3OriginWeightFormula_def,
      k3ParamA0_def, k3ParamB0_def]
    norm_num

/-- Counterexample for `printedK3ParamB0`: on a standardized 3D ensemble in `Metric.closedBall 0 7`
with `(covarianceMatrix v w).PosDef` and $M_{111} = 1$, at $\gamma = \sqrt{3}$ (and any $s > 0$),
substituting `printedK3ParamB0` (with $3 - \gamma^3$) into $(s^3 + a_0 s + b_0) / s^3$ disagrees
with the origin weight $1 - \mathbf{1}\cdot\mathbf{w}$. -/
theorem erratum_k3_printed_paramB0_gamma_cube :
    ∃ (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → ℝ),
      (∀ j, v j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7) ∧
      (∀ j, 0 < w j) ∧
      IsStandardized3D v w ∧
      (covarianceMatrix v w).PosDef ∧
      ∀ {s : ℝ}, 0 < s →
        (s ^ 3 + k3ParamA0 0 0 0 (√2) * s +
          printedK3ParamB0
            (moment3D v w 3 0 0) (moment3D v w 0 3 0) (moment3D v w 0 0 3)
            (moment3D v w 1 2 0) (moment3D v w 2 1 0) (moment3D v w 1 0 2)
            (moment3D v w 2 0 1) (moment3D v w 0 1 2) (moment3D v w 0 2 1)
            (moment3D v w 1 1 1) (√2) (√3) (1 / 2) (1 / 2) (1 / 2) 1 1 1) / s ^ 3 ≠
        weightsK3Std26
          (moment3D v w 3 0 0) (moment3D v w 0 3 0) (moment3D v w 0 0 3)
          (moment3D v w 1 2 0) (moment3D v w 2 1 0) (moment3D v w 1 0 2)
          (moment3D v w 2 0 1) (moment3D v w 0 1 2) (moment3D v w 0 2 1)
          (moment3D v w 1 1 1) s (√2) (√3) (1 / 2) (1 / 2) (1 / 2) 1 1 1 (Sum.inl ()) := by
  refine ⟨octantWitnessVel, octantWitnessWeights, ?_, fun _ ↦ by norm_num [octantWitnessWeights],
    octantWitness_isStandardized3D, octantWitness_posDef, ?_⟩
  · intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      octantWitnessVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact norm_vel3_le_seven (by norm_num)
  · intro s hs heq
    have hδ : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hγ_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hl : (1 / 2 : ℝ) ∉ ({0, 1, -1} : Set ℝ) := by norm_num
    rw [weightsK3Std26_zero_eq_originWeightFormula _ _ _ _ _ _ _ _ _ _
      hs.ne' hδ hγ_pos.ne' hl hl hl (by norm_num) (by norm_num) (by norm_num)] at heq
    have hmoms :
        moment3D octantWitnessVel octantWitnessWeights 3 0 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 0 3 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 0 0 3 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 2 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 2 1 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 0 2 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 2 0 1 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 0 1 2 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 0 2 1 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 1 1 = 1 := by
      simp only [moment3D_eq_sum, Fin.sum_univ_four, octantWitnessVel, octantWitnessWeights,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vel3_apply_zero, vel3_apply_one, vel3_apply_two]
      norm_num
    rcases hmoms with ⟨m300, m030, m003, m120, m210, m102, m201, m012, m021, m111⟩
    rw [m300, m030, m003, m120, m210, m102, m201, m012, m021, m111,
      k3OriginWeightFormula_def, printedK3ParamB0, k3ParamB0_def] at heq
    have hs3 : (0 : ℝ) < s ^ 3 := pow_pos hs 3
    have hnum := (div_left_inj₀ hs3.ne').mp heq
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcb3 : (√3 : ℝ) ^ 3 = 3 * √3 := by
      calc (√3 : ℝ) ^ 3 = (√3) ^ 2 * √3 := by ring
        _ = 3 * √3 := by rw [hsq3]
    simp only [abs_zero, abs_one, mul_zero, add_zero, zero_add, mul_one, hsq3, hcb3,
      sub_self] at hnum
    nlinarith [hγ_pos, hsq3]

/-- Counterexample for setting $\beta_x = \mathrm{sign}(\dots)$ via three-valued `Real.sign`: when
$M_{300} + (M_{102} + M_{120})(\delta^2 - 1) = 0$, `Real.sign` evaluates to $0 \notin \{1, -1\}$ and
collapses `pureAxisBlock` to the zero matrix so $\mathbf{P}_x \mathbf{w}_x =
\widetilde{\boldsymbol{\mu}}_x$ has no solution for any $s > \sqrt{3}$ at $\gamma = \sqrt{3}$. -/
theorem erratum_k3_real_sign_zero_singular :
    ∃ (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → ℝ),
      (∀ j, v j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7) ∧
      (∀ j, 0 < w j) ∧
      IsStandardized3D v w ∧
      (covarianceMatrix v w).PosDef ∧
      ∀ {s δ lx : ℝ}, √3 < s →
        let βPrint := Real.sign
          ((moment3D v w 3 0 0 +
              (moment3D v w 1 0 2 + moment3D v w 1 2 0) * (δ ^ 2 - 1)) /
            ((lx ^ 2 - 1) * lx * s ^ 3))
        βPrint ∉ ({1, -1} : Set ℝ) ∧
        ∀ wx : Fin 3 → ℝ,
          pureAxisBlock ![βPrint * s, -βPrint * s, βPrint * lx * s] *ᵥ wx ≠
            modifiedMomentK3X (moment3D v w 1 0 0) (moment3D v w 2 0 0) (moment3D v w 3 0 0)
              (moment3D v w 1 1 0) (moment3D v w 1 0 1) (moment3D v w 1 2 0) (moment3D v w 2 1 0)
              (moment3D v w 1 0 2) (moment3D v w 2 0 1) (moment3D v w 1 1 1) s δ (√3) := by
  refine ⟨octantWitnessVel, octantWitnessWeights, ?_, fun _ ↦ by norm_num [octantWitnessWeights],
    octantWitness_isStandardized3D, octantWitness_posDef, ?_⟩
  · intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      octantWitnessVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact norm_vel3_le_seven (by norm_num)
  · intro s δ lx hs
    have hγ_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hs_pos : 0 < s := hγ_pos.trans hs
    have hmoms :
        moment3D octantWitnessVel octantWitnessWeights 2 0 0 = 1 ∧
        moment3D octantWitnessVel octantWitnessWeights 3 0 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 1 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 0 1 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 2 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 2 1 0 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 0 2 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 2 0 1 = 0 ∧
        moment3D octantWitnessVel octantWitnessWeights 1 1 1 = 1 := by
      simp only [moment3D_eq_sum, Fin.sum_univ_four, octantWitnessVel, octantWitnessWeights,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vel3_apply_zero, vel3_apply_one, vel3_apply_two]
      norm_num
    rcases hmoms with ⟨m200, m300, m110, m101, m120, m210, m102, m201, m111⟩
    dsimp only
    rw [m300, m102, m120]
    simp only [add_zero, zero_mul, zero_div, Real.sign_zero, neg_zero]
    refine ⟨by norm_num, fun wx heq ↦ ?_⟩
    have hrow := congr_fun heq 1
    rw [m200, m110, m101, m210, m201, m111, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      at hrow
    simp only [pureAxisBlock_apply, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, modifiedMomentK3X_def, pow_succ, mul_zero, zero_mul, add_zero,
      abs_zero, abs_one, mul_one, sub_zero] at hrow
    have hlt : √3 / s < 1 := (div_lt_one hs_pos).mpr hs
    linarith

end Papers.arxiv_2509_13259

end

end
