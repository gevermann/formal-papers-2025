module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.Compact

/-!
# Preliminaries, Variational Inequalities, Noise Models, and Layer-Wise Quantization

Core mathematical carriers, assumptions, and preliminary results for `arXiv:2505.14371v1`
(*Layer-wise Quantization for Quantized Optimistic Dual Averaging*):

1. **Variational inequalities and operator regularity**: unconstrained variational inequality
   solutions (`IsVISolution`, `viSolutionSet`, `HasVISolution`), monotone operators
   (`IsMonotoneOperator`), $L$-Lipschitz operators (`IsLipschitzOperator`), $\beta$-cocoercive
   operators (`IsCocoerciveOperator`) with their Cauchy–Schwarz Lipschitz consequences, and the
   Nesterov restricted gap function (`restrictedGap`) together with nonnegativity and local
   characterization of solutions.
2. **Stochastic first-order oracles and noise models**: stochastic dual vectors
   $g(x; \omega) = A(x) + U(x; \omega)$ on probability spaces, absolute noise (`IsAbsoluteNoise`),
   relative noise (`IsRelativeNoise`), almost sure dual-vector boundedness (`IsAlmostSureBounded`),
   and the concrete Random Coordinate Descent (RCD) and Random Player Updating relative-noise
   constructions.
3. **Vector representation and layer-wise random quantization**: $\ell^q$ vector norms, coordinate
   signs, normalized coordinates $u_i = |v_i| / \|v\|_q \in [0, 1]$, strictly increasing level
   sequences $0 = \ell_0 < \ell_1 < \cdots < \ell_{\alpha+1} = 1$ (`QuantLevelSeq`), multi-layer
   quantization schemes (`LayerQuantScheme`), active bin lookup and interpolation weight, product
   Bernoulli random quantization $Q_{\mathbb{L}^M}(v, \varepsilon)$, exact coordinate and vector
   unbiasedness, exact variance decomposition, mean-squared quantization error
   decomposition, and dominance of layer-wise over global quantization.

## Main declarations

- **Variational inequalities and restricted gap**:
  `Papers.arxiv_2505_14371.IsVISolution`,
  `Papers.arxiv_2505_14371.isVISolution_iff_eq_zero`,
  `Papers.arxiv_2505_14371.isVISolution_iff_isVariationalInequalitySol`,
  `Papers.arxiv_2505_14371.viSolutionSet`,
  `Papers.arxiv_2505_14371.HasVISolution`,
  `Papers.arxiv_2505_14371.IsMonotoneOperator`,
  `Papers.arxiv_2505_14371.isMonotoneOperator_iff_isMonotoneOperatorOn`,
  `Papers.arxiv_2505_14371.IsLipschitzOperator`,
  `Papers.arxiv_2505_14371.isLipschitzOperator_iff_lipschitzWith`,
  `Papers.arxiv_2505_14371.IsCocoerciveOperator`,
  `Papers.arxiv_2505_14371.IsCocoerciveOperator.mul_norm_sub_sq_le_norm_mul_norm`,
  `Papers.arxiv_2505_14371.IsCocoerciveOperator.mul_sq_norm_sub_sq_le`,
  `Papers.arxiv_2505_14371.IsCocoerciveOperator.isLipschitzOperator`,
  `Papers.arxiv_2505_14371.restrictedGap`,
  `Papers.arxiv_2505_14371.restrictedGap_nonneg_of_mem`,
  `Papers.arxiv_2505_14371.restrictedGap_nonneg_of_isCompact`,
  `Papers.arxiv_2505_14371.isVISolution_of_restrictedGap_eq_zero`,
  `Papers.arxiv_2505_14371.isVISolution_of_restrictedGap_eq_zero_of_isLipschitzOperator`.
- **Stochastic first-order oracle and noise models**:
  `Papers.arxiv_2505_14371.stochasticDualVector`,
  `Papers.arxiv_2505_14371.IsAlmostSureBounded`,
  `Papers.arxiv_2505_14371.IsAlmostSureBounded.norm_operator_le`,
  `Papers.arxiv_2505_14371.IsAlmostSureBounded.ae_norm_noise_le`,
  `Papers.arxiv_2505_14371.IsAbsoluteNoise`,
  `Papers.arxiv_2505_14371.IsRelativeNoise`,
  `Papers.arxiv_2505_14371.rcdOracle`,
  `Papers.arxiv_2505_14371.rcdOracle_unbiased`,
  `Papers.arxiv_2505_14371.rcdOracle_relative_variance`,
  `Papers.arxiv_2505_14371.randomPlayerOracle`,
  `Papers.arxiv_2505_14371.randomPlayerOracle_unbiased`,
  `Papers.arxiv_2505_14371.randomPlayerOracle_relative_variance`.
- **Vector representation and layer-wise quantization**:
  `Papers.arxiv_2505_14371.vecLpNorm`,
  `Papers.arxiv_2505_14371.signReal`,
  `Papers.arxiv_2505_14371.normCoord`,
  `Papers.arxiv_2505_14371.normCoord_nonneg`,
  `Papers.arxiv_2505_14371.normCoord_le_one`,
  `Papers.arxiv_2505_14371.vecLpNorm_mul_signReal_mul_normCoord`,
  `Papers.arxiv_2505_14371.QuantLevelSeq`,
  `Papers.arxiv_2505_14371.LayerQuantScheme`,
  `Papers.arxiv_2505_14371.coordQuantVar`,
  `Papers.arxiv_2505_14371.layerQuantVec`,
  `Papers.arxiv_2505_14371.layerQuantProb`,
  `Papers.arxiv_2505_14371.sum_layerQuantProb`,
  `Papers.arxiv_2505_14371.expected_layerQuantVec`,
  `Papers.arxiv_2505_14371.layerQuantVariance`,
  `Papers.arxiv_2505_14371.expected_sq_dist_layerQuantVec`,
  `Papers.arxiv_2505_14371.expected_sq_dist_layerQuantVec_sub_operator`,
  `Papers.arxiv_2505_14371.layerQuantVariance_inf_le_global`.

## Source correspondence

- `preliminaries.tex`: `\label{sec:prelims}`, `\label{assumption:relative}`.
- `algorithm.tex`: `\label{sec:adative_quant}`, `\label{eq:min_var}`.
- `guarantees.tex`: `\label{assumption:coco}`.
- `asb_model.tex`: `\label{assumption:almostsure}`.
- `appendix.tex`: `\label{sec:gap}`,
  `\label{sec:rel_noise_eg}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open MeasureTheory

namespace Papers.arxiv_2505_14371

/-! ### 1. Variational Inequalities, Operator Assumptions, and Restricted Gap Function -/

section VariationalInequality

variable {E : Type*} [NormedAddCommGroup E]

section InnerProduct

variable [InnerProductSpace ℝ E]

/-- Unconstrained variational inequality solution:
$x^\star \in E$ solves $\langle A(x^\star), x - x^\star \rangle \ge 0$ for all $x \in E$. -/
def IsVISolution (A : E → E) (xStar : E) : Prop :=
  ∀ x : E, 0 ≤ ⟪A xStar, x - xStar⟫

/-- Definitional unfolding of `IsVISolution`. -/
lemma isVISolution_def (A : E → E) (xStar : E) :
    IsVISolution A xStar = (∀ x : E, 0 ≤ ⟪A xStar, x - xStar⟫) := rfl

/-- Characterization of `IsVISolution`. -/
@[simp, grind =]
lemma isVISolution_iff (A : E → E) (xStar : E) :
    IsVISolution A xStar ↔ ∀ x : E, 0 ≤ ⟪A xStar, x - xStar⟫ := Iff.rfl

/-- On an unconstrained real inner product space $E$, $x^\star$ solves `\label{eq:vi}` if and only
if $A(x^\star) = 0$. -/
theorem isVISolution_iff_eq_zero (A : E → E) (xStar : E) :
    IsVISolution A xStar ↔ A xStar = 0 := by
  constructor
  · intro h
    have hspec := h (xStar - A xStar)
    rw [sub_sub_cancel_left, inner_neg_right, Left.nonneg_neg_iff,
      real_inner_self_nonpos] at hspec
    exact hspec
  · rintro h x
    simp [h]

/-- Solution set $\mathcal{X}^\star = \{x^\star \in E \mid x^\star \text{ solves (VI)}\}$. -/
def viSolutionSet (A : E → E) : Set E :=
  {xStar : E | IsVISolution A xStar}

/-- Definitional unfolding of `viSolutionSet`. -/
lemma viSolutionSet_def (A : E → E) :
    viSolutionSet A = {xStar : E | IsVISolution A xStar} := rfl

/-- Membership in `viSolutionSet`. -/
@[simp, grind =]
lemma mem_viSolutionSet_iff (A : E → E) (xStar : E) :
    xStar ∈ viSolutionSet A ↔ IsVISolution A xStar := Iff.rfl

/-- Solution existence assumption:
$\mathcal{X}^\star \ne \emptyset$. -/
def HasVISolution (A : E → E) : Prop :=
  (viSolutionSet A).Nonempty

/-- Definitional unfolding of `HasVISolution`. -/
lemma hasVISolution_def (A : E → E) :
    HasVISolution A = (viSolutionSet A).Nonempty := rfl

/-- Existential characterization of `HasVISolution`. -/
@[simp, grind =]
lemma hasVISolution_iff (A : E → E) :
    HasVISolution A ↔ ∃ xStar : E, IsVISolution A xStar := Iff.rfl

/-- Operator monotonicity assumption:
$\langle A(x) - A(y), x - y \rangle \ge 0$ for all $x, y \in E$. -/
def IsMonotoneOperator (A : E → E) : Prop :=
  ∀ x y : E, 0 ≤ ⟪A x - A y, x - y⟫

/-- Definitional unfolding of `IsMonotoneOperator`. -/
lemma isMonotoneOperator_def (A : E → E) :
    IsMonotoneOperator A = (∀ x y : E, 0 ≤ ⟪A x - A y, x - y⟫) := rfl

/-- Pointwise characterization of `IsMonotoneOperator`. -/
@[simp, grind =]
lemma isMonotoneOperator_iff (A : E → E) :
    IsMonotoneOperator A ↔ ∀ x y : E, 0 ≤ ⟪A x - A y, x - y⟫ := Iff.rfl

/-- Equivalence between unconstrained `IsVISolution` and `GameTheory.IsVariationalInequalitySol`
on `Set.univ`. -/
theorem isVISolution_iff_isVariationalInequalitySol (A : E → E) (xStar : E) :
    IsVISolution A xStar ↔ GameTheory.IsVariationalInequalitySol Set.univ A xStar := by
  simp [isVISolution_iff, GameTheory.isVariationalInequalitySol_iff]

/-- Equivalence between `IsMonotoneOperator` and `GameTheory.IsMonotoneOperatorOn` on `Set.univ`. -/
theorem isMonotoneOperator_iff_isMonotoneOperatorOn (A : E → E) :
    IsMonotoneOperator A ↔ GameTheory.IsMonotoneOperatorOn Set.univ A := by
  simp [isMonotoneOperator_iff, GameTheory.isMonotoneOperatorOn_iff]

/-- For a monotone operator $A$, every VI solution $x^\star$ satisfies
$\langle A(x), x - x^\star \rangle \ge 0$ for all $x \in E$. -/
lemma IsMonotoneOperator.inner_nonneg_of_isVISolution {A : E → E} {xStar : E}
    (hmono : IsMonotoneOperator A) (hsol : IsVISolution A xStar) (x : E) :
    0 ≤ ⟪A x, x - xStar⟫ := by
  have h1 : 0 ≤ ⟪A x - A xStar, x - xStar⟫ := hmono x xStar
  have h2 : 0 ≤ ⟪A xStar, x - xStar⟫ := hsol x
  rw [inner_sub_left] at h1
  linarith

end InnerProduct

/-- $L$-Lipschitz operator assumption:
$L > 0$ and $\|A(x) - A(y)\| \le L \|x - y\|$ for all $x, y \in E$. -/
def IsLipschitzOperator (L : ℝ) (A : E → E) : Prop :=
  0 < L ∧ ∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `IsLipschitzOperator`. -/
lemma isLipschitzOperator_def (L : ℝ) (A : E → E) :
    IsLipschitzOperator L A = (0 < L ∧ ∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖) := rfl

/-- Characterization of `IsLipschitzOperator`. -/
@[simp, grind =]
lemma isLipschitzOperator_iff (L : ℝ) (A : E → E) :
    IsLipschitzOperator L A ↔ 0 < L ∧ ∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Equivalence between `IsLipschitzOperator L A` and `0 < L ∧ LipschitzWith (Real.toNNReal L) A`.
-/
theorem isLipschitzOperator_iff_lipschitzWith (L : ℝ) (A : E → E) :
    IsLipschitzOperator L A ↔ 0 < L ∧ LipschitzWith (Real.toNNReal L) A := by
  constructor
  · rintro ⟨hpos, hlip⟩
    refine ⟨hpos, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [Real.coe_toNNReal L hpos.le, dist_eq_norm, dist_eq_norm]
    exact hlip x y
  · rintro ⟨hpos, hlip⟩
    refine ⟨hpos, fun x y ↦ ?_⟩
    have h := lipschitzWith_iff_dist_le_mul.mp hlip x y
    rwa [Real.coe_toNNReal L hpos.le, dist_eq_norm, dist_eq_norm] at h

/-- Positivity of the Lipschitz constant in `IsLipschitzOperator`. -/
lemma IsLipschitzOperator.pos {L : ℝ} {A : E → E} (hL : IsLipschitzOperator L A) :
    0 < L := hL.1

/-- Norm difference bound from `IsLipschitzOperator`. -/
lemma IsLipschitzOperator.norm_sub_le {L : ℝ} {A : E → E} (hL : IsLipschitzOperator L A)
    (x y : E) : ‖A x - A y‖ ≤ L * ‖x - y‖ := hL.2 x y

/-- Squared norm difference bound from `IsLipschitzOperator`. -/
lemma IsLipschitzOperator.norm_sub_sq_le {L : ℝ} {A : E → E} (hL : IsLipschitzOperator L A)
    (x y : E) : ‖A x - A y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
  have h1 := hL.norm_sub_le x y
  have h0 : 0 ≤ ‖A x - A y‖ := norm_nonneg _
  have h2 : ‖A x - A y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg h0, abs_of_nonneg (mul_nonneg hL.pos.le (norm_nonneg _))]
    exact h1)
  linarith [mul_pow L ‖x - y‖ 2]

/-- Every $L$-Lipschitz operator is continuous. -/
lemma IsLipschitzOperator.continuous {L : ℝ} {A : E → E} (hL : IsLipschitzOperator L A) :
    Continuous A := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / L, div_pos hε hL.pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖A y - A x‖ ≤ L * ‖y - x‖ := hL.norm_sub_le y x
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL.pos
    _ = ε := mul_div_cancel₀ ε hL.pos.ne'

section CocoerciveAndGap

variable [InnerProductSpace ℝ E]

/-- $\beta$-cocoercivity assumption:
$\beta > 0$ and $\langle A(x) - A(y), x - y \rangle \ge \beta \|A(x) - A(y)\|^2$ for all
$x, y \in E$. -/
def IsCocoerciveOperator (β : ℝ) (A : E → E) : Prop :=
  0 < β ∧ ∀ x y : E, β * ‖A x - A y‖ ^ 2 ≤ ⟪A x - A y, x - y⟫

/-- Definitional unfolding of `IsCocoerciveOperator`. -/
lemma isCocoerciveOperator_def (β : ℝ) (A : E → E) :
    IsCocoerciveOperator β A =
      (0 < β ∧ ∀ x y : E, β * ‖A x - A y‖ ^ 2 ≤ ⟪A x - A y, x - y⟫) := rfl

/-- Characterization of `IsCocoerciveOperator`. -/
@[simp, grind =]
lemma isCocoerciveOperator_iff (β : ℝ) (A : E → E) :
    IsCocoerciveOperator β A ↔
      0 < β ∧ ∀ x y : E, β * ‖A x - A y‖ ^ 2 ≤ ⟪A x - A y, x - y⟫ := Iff.rfl

/-- Positivity of $\beta$ for a $\beta$-cocoercive operator. -/
lemma IsCocoerciveOperator.pos {β : ℝ} {A : E → E} (hβ : IsCocoerciveOperator β A) :
    0 < β := hβ.1

/-- Every $\beta$-cocoercive operator is monotone. -/
lemma IsCocoerciveOperator.isMonotoneOperator {β : ℝ} {A : E → E}
    (hβ : IsCocoerciveOperator β A) : IsMonotoneOperator A := by
  intro x y
  exact le_trans (mul_nonneg hβ.1.le (sq_nonneg _)) (hβ.2 x y)

/-- Cauchy–Schwarz consequence for $\beta$-cocoercive operators:
$\beta \|A(x) - A(y)\|^2 \le \|A(x) - A(y)\| \|x - y\|$. -/
theorem IsCocoerciveOperator.mul_norm_sub_sq_le_norm_mul_norm {β : ℝ} {A : E → E}
    (hβ : IsCocoerciveOperator β A) (x y : E) :
    β * ‖A x - A y‖ ^ 2 ≤ ‖A x - A y‖ * ‖x - y‖ :=
  le_trans (hβ.2 x y) (real_inner_le_norm (A x - A y) (x - y))

/-- For a $\beta$-cocoercive operator, $\beta \|A(x) - A(y)\| \le \|x - y\|$. -/
theorem IsCocoerciveOperator.mul_norm_sub_le {β : ℝ} {A : E → E}
    (hβ : IsCocoerciveOperator β A) (x y : E) :
    β * ‖A x - A y‖ ≤ ‖x - y‖ := by
  by_cases h0 : ‖A x - A y‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖A x - A y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs := hβ.mul_norm_sub_sq_le_norm_mul_norm x y
    have hrew : β * ‖A x - A y‖ ^ 2 = ‖A x - A y‖ * (β * ‖A x - A y‖) := by ring
    rw [hrew] at hcs
    exact le_of_mul_le_mul_left hcs hpos

/-- Squared Cauchy–Schwarz deduction for $\beta$-cocoercive operators:
$\beta^2 \|A(x) - A(y)\|^2 \le \|x - y\|^2$. -/
theorem IsCocoerciveOperator.mul_sq_norm_sub_sq_le {β : ℝ} {A : E → E}
    (hβ : IsCocoerciveOperator β A) (x y : E) :
    β ^ 2 * ‖A x - A y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have h1 := hβ.mul_norm_sub_le x y
  have h0 : 0 ≤ β * ‖A x - A y‖ := mul_nonneg hβ.1.le (norm_nonneg _)
  have h2 : (β * ‖A x - A y‖) ^ 2 ≤ ‖x - y‖ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg h0, abs_of_nonneg (norm_nonneg _)]
    exact h1)
  linarith [mul_pow β ‖A x - A y‖ 2]

/-- Every $\beta$-cocoercive operator is $(1/\beta)$-Lipschitz. -/
theorem IsCocoerciveOperator.isLipschitzOperator {β : ℝ} {A : E → E}
    (hβ : IsCocoerciveOperator β A) : IsLipschitzOperator (1 / β) A := by
  refine ⟨one_div_pos.mpr hβ.1, fun x y ↦ ?_⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hβ.1]
  exact hβ.mul_norm_sub_le x y

/-- Nesterov's restricted gap function:
$\mathrm{GAP}_{\mathcal{X}}(\hat{x}) = \sup_{x \in \mathcal{X}} \langle A(x), \hat{x} - x \rangle$.
-/
def restrictedGap (A : E → E) (X : Set E) (xHat : E) : ℝ :=
  sSup ((fun x ↦ ⟪A x, xHat - x⟫) '' X)

/-- Definitional unfolding of `restrictedGap`. -/
lemma restrictedGap_def (A : E → E) (X : Set E) (xHat : E) :
    restrictedGap A X xHat = sSup ((fun x ↦ ⟪A x, xHat - x⟫) '' X) := rfl

/-- For every $x \in \mathcal{X}$, $\langle A(x), \hat{x} - x \rangle \le
\mathrm{GAP}_{\mathcal{X}}(\hat{x})$ whenever the gap values on $\mathcal{X}$ are bounded above. -/
lemma le_restrictedGap_of_mem {A : E → E} {X : Set E} {xHat x : E} (hx : x ∈ X)
    (hbdd : BddAbove ((fun y ↦ ⟪A y, xHat - y⟫) '' X)) :
    ⟪A x, xHat - x⟫ ≤ restrictedGap A X xHat :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound criterion for `restrictedGap` on a nonempty test domain $\mathcal{X}$. -/
lemma restrictedGap_le_of_forall_le {A : E → E} {X : Set E} {xHat : E} {c : ℝ}
    (hX : X.Nonempty) (hle : ∀ x ∈ X, ⟪A x, xHat - x⟫ ≤ c) :
    restrictedGap A X xHat ≤ c := by
  refine csSup_le (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hle x hx

/-- On a compact test domain $\mathcal{X}$, if $A$ is continuous on $\mathcal{X}$, then the set of
gap evaluations $\{\langle A(x), \hat{x} - x \rangle \mid x \in \mathcal{X}\}$ is bounded above. -/
lemma bddAbove_restrictedGap_image_of_isCompact {A : E → E} {X : Set E} (hX : IsCompact X)
    (hA : ContinuousOn A X) (xHat : E) :
    BddAbove ((fun x ↦ ⟪A x, xHat - x⟫) '' X) := by
  refine (hX.image_of_continuousOn ?_).bddAbove
  exact hA.inner (continuousOn_const.sub continuousOn_id)

/-- First assertion of `\label{proposition:gap}`: for any $\hat{x} \in \mathcal{X}$,
$\mathrm{GAP}_{\mathcal{X}}(\hat{x}) \ge 0$ whenever the gap image on $\mathcal{X}$ is bounded
above. -/
theorem restrictedGap_nonneg_of_mem {A : E → E} {X : Set E} {xHat : E} (hx : xHat ∈ X)
    (hbdd : BddAbove ((fun x ↦ ⟪A x, xHat - x⟫) '' X)) :
    0 ≤ restrictedGap A X xHat := by
  have h0 : (0 : ℝ) = ⟪A xHat, xHat - xHat⟫ := by simp
  rw [h0]
  exact le_restrictedGap_of_mem hx hbdd

/-- First assertion of `\label{proposition:gap}` on a compact test domain $\mathcal{X}$:
if $A$ is continuous on $\mathcal{X}$, then $\mathrm{GAP}_{\mathcal{X}}(\hat{x}) \ge 0$ for all
$\hat{x} \in \mathcal{X}$. -/
theorem restrictedGap_nonneg_of_isCompact {A : E → E} {X : Set E} {xHat : E}
    (hX : IsCompact X) (hA : ContinuousOn A X) (hx : xHat ∈ X) :
    0 ≤ restrictedGap A X xHat :=
  restrictedGap_nonneg_of_mem hx (bddAbove_restrictedGap_image_of_isCompact hX hA xHat)

/-- Second assertion of `\label{proposition:gap}`: if $\mathrm{GAP}_{\mathcal{X}}(\hat{x}) = 0$,
$\mathcal{X}$ contains a neighborhood of $\hat{x}$, and $A$ is continuous at $\hat{x}$, then
$\hat{x}$ is a solution of `\label{eq:vi}`. -/
theorem isVISolution_of_restrictedGap_eq_zero {A : E → E} {X : Set E} {xHat : E}
    (hnhds : X ∈ 𝓝 xHat) (hA : ContinuousAt A xHat)
    (hbdd : BddAbove ((fun x ↦ ⟪A x, xHat - x⟫) '' X))
    (hgap : restrictedGap A X xHat = 0) :
    IsVISolution A xHat := by
  rw [isVISolution_iff_eq_zero]
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  by_contra hne
  have hnorm_pos : 0 < ‖A xHat‖ := norm_pos_iff.mpr hne
  have hcont : ContinuousAt (fun t : ℝ ↦ ⟪A (xHat - t • A xHat), A xHat⟫) 0 := by
    have hpath : ContinuousAt (fun t : ℝ ↦ xHat - t • A xHat) 0 := by
      fun_prop
    have hpath0 : (fun t : ℝ ↦ xHat - t • A xHat) 0 = xHat := by simp
    have hcomp : ContinuousAt (fun t : ℝ ↦ A (xHat - t • A xHat)) 0 :=
      ContinuousAt.comp (g := A) (f := fun t : ℝ ↦ xHat - t • A xHat)
        (by simpa [hpath0] using hA) hpath
    exact hcomp.inner continuousAt_const
  have hval0 : ⟪A (xHat - (0 : ℝ) • A xHat), A xHat⟫ = ‖A xHat‖ ^ 2 := by
    simp
  rcases Metric.continuousAt_iff.mp hcont (‖A xHat‖ ^ 2 / 2) (half_pos (sq_pos_of_pos hnorm_pos))
    with ⟨δ, hδ, hclose⟩
  let t : ℝ := min (δ / 2) (ε / (2 * ‖A xHat‖))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos hε (mul_pos zero_lt_two hnorm_pos))
  have ht_lt_δ : dist t 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hx_mem : xHat - t • A xHat ∈ X := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos]
    have hle : t * ‖A xHat‖ ≤ (ε / (2 * ‖A xHat‖)) * ‖A xHat‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
    have hhalf : (ε / (2 * ‖A xHat‖)) * ‖A xHat‖ = ε / 2 := by
      field_simp [hnorm_pos.ne']
    linarith
  have hle_gap := le_restrictedGap_of_mem hx_mem hbdd
  rw [hgap, sub_sub_cancel, inner_smul_right] at hle_gap
  have dinner : ⟪A (xHat - t • A xHat), A xHat⟫ ≤ 0 :=
    nonpos_of_mul_nonpos_right hle_gap ht_pos
  have hdist := hclose ht_lt_δ
  rw [Real.dist_eq, hval0] at hdist
  have hgt : ‖A xHat‖ ^ 2 / 2 < ⟪A (xHat - t • A xHat), A xHat⟫ := by
    linarith [(abs_lt.mp hdist).1]
  linarith [half_pos (sq_pos_of_pos hnorm_pos)]

/-- Specialization of `\label{proposition:gap}` part 2 under the paper's standing $L$-Lipschitz
assumption and compact test domain $\mathcal{X}$. -/
theorem isVISolution_of_restrictedGap_eq_zero_of_isLipschitzOperator {A : E → E} {X : Set E}
    {xHat : E} {L : ℝ} (hX : IsCompact X) (hL : IsLipschitzOperator L A)
    (hnhds : X ∈ 𝓝 xHat) (hgap : restrictedGap A X xHat = 0) :
    IsVISolution A xHat :=
  isVISolution_of_restrictedGap_eq_zero hnhds hL.continuous.continuousAt
    (bddAbove_restrictedGap_image_of_isCompact hX hL.continuous.continuousOn xHat) hgap

end CocoerciveAndGap

end VariationalInequality

/-! ### 2. Stochastic First-Order Oracles and Noise Models -/

section NoiseModels

variable {E : Type*} [NormedAddCommGroup E]

/-- Stochastic first-order oracle output:
$g(x; \omega) = A(x) + U(x; \omega)$. -/
def stochasticDualVector {Ω : Type*} (A : E → E) (U : E → Ω → E) (x : E) (ω : Ω) : E :=
  A x + U x ω

/-- Definitional unfolding of `stochasticDualVector`. -/
lemma stochasticDualVector_def {Ω : Type*} (A : E → E) (U : E → Ω → E) (x : E) (ω : Ω) :
    stochasticDualVector A U x ω = A x + U x ω := rfl

/-- Pointwise evaluation of `stochasticDualVector`. -/
@[simp, grind =]
lemma stochasticDualVector_apply {Ω : Type*} (A : E → E) (U : E → Ω → E) (x : E) (ω : Ω) :
    stochasticDualVector A U x ω = A x + U x ω := rfl

/-- Subtracting $A(x)$ from `stochasticDualVector A U x ω` recovers the noise $U(x; \omega)$. -/
@[grind =]
lemma stochasticDualVector_sub_operator {Ω : Type*} (A : E → E) (U : E → Ω → E) (x : E) (ω : Ω) :
    stochasticDualVector A U x ω - A x = U x ω :=
  add_sub_cancel_left (A x) (U x ω)

/-- Almost sure boundedness assumption:
$J > 0$ and $\|g(x; \omega)\| \le J$ almost surely for all $x \in E$. -/
def IsAlmostSureBounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : E → Ω → E) (J : ℝ) : Prop :=
  0 < J ∧ ∀ x : E, ∀ᵐ ω ∂μ, ‖g x ω‖ ≤ J

/-- Definitional unfolding of `IsAlmostSureBounded`. -/
lemma isAlmostSureBounded_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : E → Ω → E) (J : ℝ) :
    IsAlmostSureBounded μ g J = (0 < J ∧ ∀ x : E, ∀ᵐ ω ∂μ, ‖g x ω‖ ≤ J) := rfl

/-- Characterization of `IsAlmostSureBounded`. -/
@[simp, grind =]
lemma isAlmostSureBounded_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : E → Ω → E) (J : ℝ) :
    IsAlmostSureBounded μ g J ↔ 0 < J ∧ ∀ x : E, ∀ᵐ ω ∂μ, ‖g x ω‖ ≤ J := Iff.rfl

section InnerNoise

variable [InnerProductSpace ℝ E]

/-- Under `IsAlmostSureBounded` for an unbiased stochastic dual vector
$g(x; \omega) = A(x) + U(x; \omega)$ on a probability space, $\|A(x)\| \le J$ everywhere. -/
theorem IsAlmostSureBounded.norm_operator_le [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E → E} {U : E → Ω → E} {J : ℝ}
    (hJ : IsAlmostSureBounded μ (stochasticDualVector A U) J)
    (hint : ∀ x : E, Integrable (U x) μ) (hmean : ∀ x : E, ∫ ω, U x ω ∂μ = 0) (x : E) :
    ‖A x‖ ≤ J := by
  have hexp : (∫ ω, stochasticDualVector A U x ω ∂μ) = A x := by
    simp only [stochasticDualVector_apply]
    rw [integral_add (integrable_const (A x)) (hint x), integral_const,
      probReal_univ, one_smul, hmean x, add_zero]
  have hint_g : Integrable (stochasticDualVector A U x) μ :=
    (integrable_const (A x)).add (hint x)
  calc ‖A x‖ = ‖∫ ω, stochasticDualVector A U x ω ∂μ‖ := by rw [hexp]
    _ ≤ ∫ ω, ‖stochasticDualVector A U x ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, J ∂μ := integral_mono_ae hint_g.norm (integrable_const J) (hJ.2 x)
    _ = J := by rw [integral_const, probReal_univ, one_smul]

/-- Under `IsAlmostSureBounded` for an unbiased stochastic dual vector, $\|U(x; \omega)\| \le 2 J$
almost surely at every $x \in E$. -/
theorem IsAlmostSureBounded.ae_norm_noise_le [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E → E} {U : E → Ω → E} {J : ℝ}
    (hJ : IsAlmostSureBounded μ (stochasticDualVector A U) J)
    (hint : ∀ x : E, Integrable (U x) μ) (hmean : ∀ x : E, ∫ ω, U x ω ∂μ = 0) (x : E) :
    ∀ᵐ ω ∂μ, ‖U x ω‖ ≤ 2 * J := by
  have hA : ‖A x‖ ≤ J := hJ.norm_operator_le hint hmean x
  filter_upwards [hJ.2 x] with ω hω
  calc ‖U x ω‖ = ‖stochasticDualVector A U x ω - A x‖ := by rw [stochasticDualVector_sub_operator]
    _ ≤ ‖stochasticDualVector A U x ω‖ + ‖A x‖ := norm_sub_le _ _
    _ ≤ J + J := add_le_add hω hA
    _ = 2 * J := by ring

/-- Absolute noise assumption: at every $x \in E$, the noise
$U(x; \omega)$ is Bochner integrable with mean zero ($\mathbb{E}[g(x; \omega)] = A(x)$) and has
second moment bounded by $\sigma^2$ ($\mathbb{E}[\|U(x; \omega)\|^2] \le \sigma^2$). -/
structure IsAbsoluteNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : E → Ω → E) (σ : ℝ) : Prop where
  /-- Every noise fiber $U(x; \cdot)$ is Bochner integrable. -/
  integrable : ∀ x : E, Integrable (U x) μ
  /-- Every squared-norm fiber $\|U(x; \cdot)\|^2$ is integrable. -/
  integrable_norm_sq : ∀ x : E, Integrable (fun ω ↦ ‖U x ω‖ ^ 2) μ
  /-- The noise has zero expectation at every query point $x$. -/
  mean_zero : ∀ x : E, ∫ ω, U x ω ∂μ = 0
  /-- The second moment is uniformly bounded by $\sigma^2$. -/
  variance_le : ∀ x : E, (∫ ω, ‖U x ω‖ ^ 2 ∂μ) ≤ σ ^ 2

/-- Under `IsAbsoluteNoise`, the stochastic dual vector $g(x; \omega) = A(x) + U(x; \omega)$ is an
unbiased estimator of $A(x)$ when $E$ is complete. -/
lemma IsAbsoluteNoise.expected_stochasticDualVector [CompleteSpace E] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : E → Ω → E} {σ : ℝ}
    (h : IsAbsoluteNoise μ U σ) (A : E → E) (x : E) :
    (∫ ω, stochasticDualVector A U x ω ∂μ) = A x := by
  simp only [stochasticDualVector_apply]
  rw [integral_add (integrable_const (A x)) (h.integrable x), integral_const,
    probReal_univ, one_smul, h.mean_zero x, add_zero]

/-- Under `IsAbsoluteNoise`, the expected squared norm of $g(x; \omega)$ decomposes as
$\|A(x)\|^2 + \mathbb{E}[\|U(x; \omega)\|^2]$ and is bounded by $\|A(x)\|^2 + \sigma^2$. -/
lemma IsAbsoluteNoise.expected_norm_sq_stochasticDualVector_le [CompleteSpace E] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : E → Ω → E} {σ : ℝ}
    (h : IsAbsoluteNoise μ U σ) (A : E → E) (x : E) :
    (∫ ω, ‖stochasticDualVector A U x ω‖ ^ 2 ∂μ) ≤ ‖A x‖ ^ 2 + σ ^ 2 := by
  have hdecomp : (fun ω ↦ ‖stochasticDualVector A U x ω‖ ^ 2) =
      fun ω ↦ (‖A x‖ ^ 2 + 2 * ⟪A x, U x ω⟫) + ‖U x ω‖ ^ 2 := by
    ext ω
    simp only [stochasticDualVector_apply, norm_add_sq_real]
  rw [hdecomp]
  have hint_inner : Integrable (fun ω ↦ ⟪A x, U x ω⟫) μ :=
    (innerSL ℝ (A x)).integrable_comp (h.integrable x)
  have hint1 : Integrable (fun ω ↦ ‖A x‖ ^ 2 + 2 * ⟪A x, U x ω⟫) μ :=
    (integrable_const _).add (hint_inner.const_mul 2)
  rw [integral_add hint1 (h.integrable_norm_sq x),
    integral_add (integrable_const _) (hint_inner.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hinner0 : (∫ ω, ⟪A x, U x ω⟫ ∂μ) = 0 := by
    change (∫ ω, innerSL ℝ (A x) (U x ω) ∂μ) = 0
    rw [(innerSL ℝ (A x)).integral_comp_comm (h.integrable x), h.mean_zero x, map_zero]
  rw [hinner0, mul_zero, add_zero]
  exact add_le_add_right (h.variance_le x) (‖A x‖ ^ 2)

/-- Relative noise assumption: at every $x \in E$, the noise
$U(x; \omega)$ is Bochner integrable with mean zero and satisfies
$\mathbb{E}[\|U(x; \omega)\|^2] \le \sigma_R \|A(x)\|^2$ with $\sigma_R \ge 0$. -/
structure IsRelativeNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : E → E) (U : E → Ω → E) (σR : ℝ) : Prop where
  /-- Nonnegativity of the relative noise factor $\sigma_R$. -/
  nonneg : 0 ≤ σR
  /-- Every noise fiber $U(x; \cdot)$ is Bochner integrable. -/
  integrable : ∀ x : E, Integrable (U x) μ
  /-- Every squared-norm fiber $\|U(x; \cdot)\|^2$ is integrable. -/
  integrable_norm_sq : ∀ x : E, Integrable (fun ω ↦ ‖U x ω‖ ^ 2) μ
  /-- The noise has zero expectation at every query point $x$. -/
  mean_zero : ∀ x : E, ∫ ω, U x ω ∂μ = 0
  /-- The second moment is bounded by $\sigma_R \|A(x)\|^2$. -/
  variance_le : ∀ x : E, (∫ ω, ‖U x ω‖ ^ 2 ∂μ) ≤ σR * ‖A x‖ ^ 2

/-- Under `IsRelativeNoise`, the stochastic dual vector $g(x; \omega)$ is an unbiased estimator of
$A(x)$ when $E$ is complete. -/
lemma IsRelativeNoise.expected_stochasticDualVector [CompleteSpace E] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E → E} {U : E → Ω → E}
    {σR : ℝ} (h : IsRelativeNoise μ A U σR) (x : E) :
    (∫ ω, stochasticDualVector A U x ω ∂μ) = A x := by
  simp only [stochasticDualVector_apply]
  rw [integral_add (integrable_const (A x)) (h.integrable x), integral_const,
    probReal_univ, one_smul, h.mean_zero x, add_zero]

/-- Under `IsRelativeNoise`, the expected squared norm of $g(x; \omega)$ is bounded by
$(1 + \sigma_R) \|A(x)\|^2$. -/
lemma IsRelativeNoise.expected_norm_sq_stochasticDualVector_le [CompleteSpace E] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E → E} {U : E → Ω → E}
    {σR : ℝ} (h : IsRelativeNoise μ A U σR) (x : E) :
    (∫ ω, ‖stochasticDualVector A U x ω‖ ^ 2 ∂μ) ≤ (1 + σR) * ‖A x‖ ^ 2 := by
  have hdecomp : (fun ω ↦ ‖stochasticDualVector A U x ω‖ ^ 2) =
      fun ω ↦ (‖A x‖ ^ 2 + 2 * ⟪A x, U x ω⟫) + ‖U x ω‖ ^ 2 := by
    ext ω
    simp only [stochasticDualVector_apply, norm_add_sq_real]
  rw [hdecomp]
  have hint_inner : Integrable (fun ω ↦ ⟪A x, U x ω⟫) μ :=
    (innerSL ℝ (A x)).integrable_comp (h.integrable x)
  have hint1 : Integrable (fun ω ↦ ‖A x‖ ^ 2 + 2 * ⟪A x, U x ω⟫) μ :=
    (integrable_const _).add (hint_inner.const_mul 2)
  rw [integral_add hint1 (h.integrable_norm_sq x),
    integral_add (integrable_const _) (hint_inner.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hinner0 : (∫ ω, ⟪A x, U x ω⟫ ∂μ) = 0 := by
    change (∫ ω, innerSL ℝ (A x) (U x ω) ∂μ) = 0
    rw [(innerSL ℝ (A x)).integral_comp_comm (h.integrable x), h.mean_zero x, map_zero]
  rw [hinner0, mul_zero, add_zero]
  linarith [h.variance_le x]

end InnerNoise

/-- Random Coordinate Descent (RCD) stochastic oracle:
given gradient/operator $A : \mathbb{R}^d \to \mathbb{R}^d$ and sampled coordinate
$i \in \mathrm{Fin}\ d$, returns $d \cdot A(x)_i \cdot e_i$. -/
def rcdOracle {d : ℕ} (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if j = i then (d : ℝ) * (A x).ofLp i else 0)

/-- Coordinate evaluation of `rcdOracle`. -/
@[simp, grind =]
lemma rcdOracle_ofLp {d : ℕ} (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (rcdOracle A x i).ofLp j = if j = i then (d : ℝ) * (A x).ofLp i else 0 := rfl

/-- Unbiasedness of the Random Coordinate Descent oracle:
averaging `rcdOracle A x i` uniformly over $i \in \mathrm{Fin}\ d$ ($d > 0$) yields $A(x)$. -/
theorem rcdOracle_unbiased {d : ℕ} (hd : 0 < d)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (1 / (d : ℝ)) • (∑ i : Fin d, rcdOracle A x i) = A x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext j
  have hsum : (∑ i : Fin d, rcdOracle A x i).ofLp j = ∑ i : Fin d, (rcdOracle A x i).ofLp j := by
    simp
  rw [PiLp.smul_apply, hsum, smul_eq_mul]
  simp only [rcdOracle_ofLp, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp [hd_ne]

/-- Exact relative-noise variance identity for the Random Coordinate Descent oracle: under
uniform coordinate sampling on $\mathrm{Fin}\ d$ ($d > 0$),
$\frac{1}{d} \sum_{i=1}^d \|g_{\mathrm{RCD}}(x; i) - A(x)\|_2^2 = (d - 1) \|A(x)\|_2^2$. -/
theorem rcdOracle_relative_variance {d : ℕ} (hd : 0 < d)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (1 / (d : ℝ)) * (∑ i : Fin d, ‖rcdOracle A x i - A x‖ ^ 2) =
      ((d : ℝ) - 1) * ‖A x‖ ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hnorm_rcd : ∀ i : Fin d, ‖rcdOracle A x i‖ ^ 2 = (d : ℝ) ^ 2 * ((A x).ofLp i) ^ 2 := by
    intro i
    rw [EuclideanSpace.norm_sq_eq]
    simp only [rcdOracle_ofLp, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_eq_single i]
    · simp [mul_pow]
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hinner_rcd : ∀ i : Fin d, ⟪rcdOracle A x i, A x⟫ = (d : ℝ) * ((A x).ofLp i) ^ 2 := by
    intro i
    rw [PiLp.inner_apply]
    simp only [rcdOracle_ofLp, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hsum_sq : (∑ i : Fin d, ((A x).ofLp i) ^ 2) = ‖A x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin d, ‖rcdOracle A x i - A x‖ ^ 2 =
      ((d : ℝ) ^ 2 - 2 * (d : ℝ)) * ((A x).ofLp i) ^ 2 + ‖A x‖ ^ 2 := by
    intro i
    rw [norm_sub_sq_real, hnorm_rcd i, hinner_rcd i]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_ne]
  ring

/-- Random Player Updating oracle in an $N$-player game:
when player $i \in \mathrm{Fin}\ N$ is selected with probability $p_i > 0$, returns
$(1 / p_i) A_i(x) e_i$. -/
def randomPlayerOracle {N : ℕ} (p : Fin N → ℝ)
    (A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun j : Fin N ↦ if j = i then (A x).ofLp i / p i else 0)

/-- Coordinate evaluation of `randomPlayerOracle`. -/
@[simp, grind =]
lemma randomPlayerOracle_ofLp {N : ℕ} (p : Fin N → ℝ)
    (A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    (randomPlayerOracle p A x i).ofLp j = if j = i then (A x).ofLp i / p i else 0 := rfl

/-- Unbiasedness of the Random Player Updating oracle:
if $p_i > 0$ for all $i \in \mathrm{Fin}\ N$, then
$\sum_{i=1}^N p_i g_{\mathrm{player}}(x; i) = A(x)$. -/
theorem randomPlayerOracle_unbiased {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 < p i)
    (A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    (∑ i : Fin N, p i • randomPlayerOracle p A x i) = A x := by
  ext j
  have hsum : (∑ i : Fin N, p i • randomPlayerOracle p A x i).ofLp j =
      ∑ i : Fin N, p i * (randomPlayerOracle p A x i).ofLp j := by
    simp
  rw [hsum]
  simp only [randomPlayerOracle_ofLp, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  exact mul_div_cancel₀ _ (hp j).ne'

/-- Exact relative-noise variance identity for the Random Player Updating oracle: for selection
probabilities $p_i > 0$ with $\sum_{i=1}^N p_i = 1$,
$\sum_{i=1}^N p_i \|g_{\mathrm{player}}(x; i) - A(x)\|_2^2 =
\sum_{i=1}^N (1 / p_i - 1) (A(x)_i)^2$. -/
theorem randomPlayerOracle_relative_variance {N : ℕ} {p : Fin N → ℝ}
    (hp : ∀ i : Fin N, 0 < p i) (hsum_p : (∑ i : Fin N, p i) = 1)
    (A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    (∑ i : Fin N, p i * ‖randomPlayerOracle p A x i - A x‖ ^ 2) =
      ∑ i : Fin N, (1 / p i - 1) * ((A x).ofLp i) ^ 2 := by
  have hnorm_p : ∀ i : Fin N,
      ‖randomPlayerOracle p A x i‖ ^ 2 = ((A x).ofLp i) ^ 2 / (p i) ^ 2 := by
    intro i
    rw [EuclideanSpace.norm_sq_eq]
    simp only [randomPlayerOracle_ofLp, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_eq_single i]
    · simp [div_pow]
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hinner_p : ∀ i : Fin N,
      ⟪randomPlayerOracle p A x i, A x⟫ = ((A x).ofLp i) ^ 2 / p i := by
    intro i
    rw [PiLp.inner_apply]
    simp only [randomPlayerOracle_ofLp, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hsum_sq : ‖A x‖ ^ 2 = ∑ i : Fin N, ((A x).ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin N, p i * ‖randomPlayerOracle p A x i - A x‖ ^ 2 =
      (1 / p i) * ((A x).ofLp i) ^ 2 - 2 * ((A x).ofLp i) ^ 2 + p i * ‖A x‖ ^ 2 := by
    intro i
    have hpi : p i ≠ 0 := (hp i).ne'
    rw [norm_sub_sq_real, hnorm_p i, hinner_p i]
    field_simp [hpi]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsum_p, one_mul, hsum_sq, ← Finset.mul_sum]
  have hsub : (∑ x_1 : Fin N, 1 / p x_1 * ((A x).ofLp x_1) ^ 2) -
      2 * (∑ i : Fin N, ((A x).ofLp i) ^ 2) + (∑ i : Fin N, ((A x).ofLp i) ^ 2) =
      (∑ i : Fin N, 1 / p i * ((A x).ofLp i) ^ 2) - ∑ i : Fin N, ((A x).ofLp i) ^ 2 := by ring
  rw [hsub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end NoiseModels

/-! ### 3. Vector Representation and Layer-Wise Random Quantization -/

section LayerWiseQuantization

/-- Real vector $\ell^q$ norm $\|v\|_q = \left(\sum_{i=1}^d |v_i|^q\right)^{1/q}$ for $v \in
\mathbb{R}^d$. -/
def vecLpNorm {d : ℕ} (q : ℝ) (v : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, |v i| ^ q) ^ (1 / q)

/-- Definitional unfolding of `vecLpNorm`. -/
lemma vecLpNorm_def {d : ℕ} (q : ℝ) (v : Fin d → ℝ) :
    vecLpNorm q v = (∑ i : Fin d, |v i| ^ q) ^ (1 / q) := rfl

/-- Nonnegativity of `vecLpNorm`. -/
lemma vecLpNorm_nonneg {d : ℕ} (q : ℝ) (v : Fin d → ℝ) : 0 ≤ vecLpNorm q v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q) (1 / q)

/-- At $v = 0$ and $q > 0$, $\|0\|_q = 0$. -/
@[simp, grind =]
lemma vecLpNorm_zero {d : ℕ} {q : ℝ} (hq : 0 < q) :
    vecLpNorm q (0 : Fin d → ℝ) = 0 := by
  rw [vecLpNorm]
  simp [Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]

/-- For $q > 0$, $\|v\|_q ^ q = \sum_{i=1}^d |v_i|^q$. -/
lemma vecLpNorm_rpow {d : ℕ} {q : ℝ} (hq : 0 < q) (v : Fin d → ℝ) :
    vecLpNorm q v ^ q = ∑ i : Fin d, |v i| ^ q := by
  have hsum : 0 ≤ ∑ i : Fin d, |v i| ^ q :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  rw [vecLpNorm, ← Real.rpow_mul hsum, one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Every coordinate satisfies $|v_i| \le \|v\|_q$ for $q > 0$. -/
lemma abs_le_vecLpNorm {d : ℕ} {q : ℝ} (hq : 0 < q) (v : Fin d → ℝ) (i : Fin d) :
    |v i| ≤ vecLpNorm q v := by
  have hsum : |v i| ^ q ≤ ∑ j : Fin d, |v j| ^ q :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) q) (Finset.mem_univ i)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) q) hsum (one_div_pos.mpr hq).le
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- For $q > 0$, $\|v\|_q = 0$ if and only if $v = 0$. -/
lemma vecLpNorm_eq_zero_iff {d : ℕ} {q : ℝ} (hq : 0 < q) (v : Fin d → ℝ) :
    vecLpNorm q v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi := abs_le_vecLpNorm hq v i
    rw [h] at hi
    exact abs_nonpos_iff.mp hi
  · rintro rfl
    exact vecLpNorm_zero hq

/-- For $q = 2$, `vecLpNorm 2 v ^ 2` equals the sum of squared coordinates $\sum_i v_i^2$. -/
lemma vecLpNorm_two_sq {d : ℕ} (v : Fin d → ℝ) :
    vecLpNorm 2 v ^ 2 = ∑ i : Fin d, v i ^ 2 := by
  have h := vecLpNorm_rpow zero_lt_two v
  rw [Real.rpow_two] at h
  simpa [Real.rpow_two, sq_abs] using h

/-- Real sign function $\mathrm{sign}(x) \in \{-1, 0, 1\}$. -/
def signReal (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `signReal`. -/
lemma signReal_def (x : ℝ) :
    signReal x = (if 0 < x then 1 else if x < 0 then -1 else 0) := rfl

/-- For every real number $x$, $\mathrm{sign}(x) \cdot |x| = x$. -/
@[simp, grind =]
lemma signReal_mul_abs (x : ℝ) : signReal x * |x| = x := by
  rcases lt_trichotomy 0 x with hpos | rfl | hneg
  · simp [signReal, hpos, abs_of_pos hpos]
  · simp [signReal]
  · have hnp : ¬ 0 < x := not_lt.mpr hneg.le
    simp [signReal, hnp, hneg, abs_of_neg hneg]

/-- Normalized coordinate $u_i = |v_i| / \|v\|_q$. -/
def normCoord {d : ℕ} (q : ℝ) (v : Fin d → ℝ) (i : Fin d) : ℝ :=
  |v i| / vecLpNorm q v

/-- Definitional unfolding of `normCoord`. -/
lemma normCoord_def {d : ℕ} (q : ℝ) (v : Fin d → ℝ) (i : Fin d) :
    normCoord q v i = |v i| / vecLpNorm q v := rfl

/-- Pointwise evaluation of `normCoord`. -/
@[simp, grind =]
lemma normCoord_apply {d : ℕ} (q : ℝ) (v : Fin d → ℝ) (i : Fin d) :
    normCoord q v i = |v i| / vecLpNorm q v := rfl

/-- Every normalized coordinate satisfies $0 \le u_i$. -/
lemma normCoord_nonneg {d : ℕ} (q : ℝ) (v : Fin d → ℝ) (i : Fin d) :
    0 ≤ normCoord q v i :=
  div_nonneg (abs_nonneg _) (vecLpNorm_nonneg q v)

/-- Every normalized coordinate satisfies $u_i \le 1$ for $q > 0$. -/
lemma normCoord_le_one {d : ℕ} {q : ℝ} (hq : 0 < q) (v : Fin d → ℝ) (i : Fin d) :
    normCoord q v i ≤ 1 := by
  by_cases h0 : vecLpNorm q v = 0
  · simp [normCoord, h0]
  · have hpos : 0 < vecLpNorm q v := lt_of_le_of_ne (vecLpNorm_nonneg q v) (Ne.symm h0)
    rw [normCoord, div_le_one hpos]
    exact abs_le_vecLpNorm hq v i

/-- Vector reconstruction identity:
$\|v\|_q \cdot \mathrm{sign}(v_i) \cdot u_i = v_i$ for $q > 0$. -/
@[grind =]
theorem vecLpNorm_mul_signReal_mul_normCoord {d : ℕ} {q : ℝ} (hq : 0 < q)
    (v : Fin d → ℝ) (i : Fin d) :
    vecLpNorm q v * signReal (v i) * normCoord q v i = v i := by
  by_cases h0 : vecLpNorm q v = 0
  · have hv0 : v = 0 := (vecLpNorm_eq_zero_iff hq v).mp h0
    simp [hv0]
  · rw [normCoord, mul_comm (vecLpNorm q v), mul_assoc, mul_div_cancel₀ _ h0, signReal_mul_abs]

/-- A quantization level sequence $\bm{\ell} = (\ell_0, \ell_1, \ldots, \ell_{\alpha+1})$ with
$\alpha$ interior levels satisfying $0 = \ell_0 < \ell_1 < \cdots < \ell_{\alpha+1} = 1$. -/
structure QuantLevelSeq (α : ℕ) where
  /-- Level values $\ell_0, \ldots, \ell_{\alpha+1}$. -/
  level : Fin (α + 2) → ℝ
  /-- Left endpoint condition $\ell_0 = 0$. -/
  level_zero : level 0 = 0
  /-- Right endpoint condition $\ell_{\alpha+1} = 1$. -/
  level_last : level (Fin.last (α + 1)) = 1
  /-- Strict monotonicity $0 = \ell_0 < \ell_1 < \cdots < \ell_{\alpha+1} = 1$. -/
  strictMono : StrictMono level

namespace QuantLevelSeq

variable {α : ℕ} (L : QuantLevelSeq α)

/-- Monotonicity of a quantization level sequence. -/
lemma monotone : Monotone L.level := L.strictMono.monotone

/-- Nonnegativity of every quantization level $\ell_j \ge 0$. -/
lemma level_nonneg (j : Fin (α + 2)) : 0 ≤ L.level j := by
  rw [← L.level_zero]
  exact L.monotone (Fin.zero_le j)

/-- Upper bound $\ell_j \le 1$ on every quantization level. -/
lemma level_le_one (j : Fin (α + 2)) : L.level j ≤ 1 := by
  rw [← L.level_last]
  exact L.monotone (Fin.le_last j)

/-- Every interior or top level $\ell_{j+1}$ ($j \in \mathrm{Fin}(\alpha+1)$) is strictly positive.
-/
lemma level_succ_pos (j : Fin (α + 1)) : 0 < L.level j.succ := by
  rw [← L.level_zero]
  exact L.strictMono (Fin.succ_pos j)

/-- Every consecutive gap $\ell_{j+1} - \ell_j$ is strictly positive. -/
lemma sub_level_pos (j : Fin (α + 1)) : 0 < L.level j.succ - L.level j.castSucc :=
  sub_pos.mpr (L.strictMono Fin.castSucc_lt_succ)

/-- For any $u \in [0, 1]$, there exists a bin index $j \in \mathrm{Fin}(\alpha + 1)$ such that
$\ell_j \le u \le \ell_{j+1}$. -/
lemma exists_bin (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ j : Fin (α + 1), L.level j.castSucc ≤ u ∧ u ≤ L.level j.succ := by
  classical
  let S : Finset (Fin (α + 1)) :=
    Finset.univ.filter fun j : Fin (α + 1) ↦ L.level j.castSucc ≤ u
  have h0 : (0 : Fin (α + 1)) ∈ S := by
    simp [S, L.level_zero, hu0]
  let jMax : Fin (α + 1) := S.max' ⟨0, h0⟩
  have hjMax_mem : jMax ∈ S := Finset.max'_mem S ⟨0, h0⟩
  have hjMax_le : L.level jMax.castSucc ≤ u := (Finset.mem_filter.mp hjMax_mem).2
  refine ⟨jMax, hjMax_le, ?_⟩
  by_cases hlast : jMax.val = α
  · have hsucc : jMax.succ = Fin.last (α + 1) := by
      ext
      simp [Fin.val_succ, hlast]
    rw [hsucc, L.level_last]
    exact hu1
  · have hlt : jMax.val + 1 < α + 1 :=
      Nat.add_lt_add_right (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ jMax.isLt) hlast) 1
    let jNext : Fin (α + 1) := ⟨jMax.val + 1, hlt⟩
    have hjNext_not_mem : jNext ∉ S := by
      intro hmem
      have hle : jNext ≤ jMax := Finset.le_max' S jNext hmem
      change jMax.val + 1 ≤ jMax.val at hle
      omega
    have hnot : ¬ L.level jNext.castSucc ≤ u := by
      simpa [S] using hjNext_not_mem
    have heq : jNext.castSucc = jMax.succ := by
      ext
      rfl
    rw [← heq]
    exact le_of_lt (not_le.mp hnot)

/-- Active bin index $\tau(u) \in \mathrm{Fin}(\alpha + 1)$ for $u \in [0, 1]$, selecting the
largest $j \in \mathrm{Fin}(\alpha + 1)$ with
$\ell_j \le u$ on $[0, 1]$ and clamping to $0$ outside $[0, 1]$. -/
def binIndex (u : ℝ) : Fin (α + 1) := by
  classical
  exact if h : 0 ≤ u ∧ u ≤ 1 then
    (Finset.univ.filter fun j : Fin (α + 1) ↦ L.level j.castSucc ≤ u).max'
      ⟨0, by simp [L.level_zero, h.1]⟩
  else 0

/-- Definitional unfolding of `binIndex`. -/
lemma binIndex_def (u : ℝ) : L.binIndex u = by
    classical
    exact if h : 0 ≤ u ∧ u ≤ 1 then
      (Finset.univ.filter fun j : Fin (α + 1) ↦ L.level j.castSucc ≤ u).max'
        ⟨0, by simp [L.level_zero, h.1]⟩
    else 0 := rfl

/-- Lower bin bound $\ell_{\tau(u)} \le u$ for $u \in [0, 1]$. -/
lemma level_binIndex_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    L.level (L.binIndex u).castSucc ≤ u := by
  classical
  have h : 0 ≤ u ∧ u ≤ 1 := ⟨hu0, hu1⟩
  have hmem := Finset.max'_mem
    (Finset.univ.filter fun j : Fin (α + 1) ↦ L.level j.castSucc ≤ u)
    ⟨0, by simp [L.level_zero, hu0]⟩
  simpa [binIndex, h] using hmem

/-- Strict upper bin bound $u < \ell_{\tau(u)+1}$ when $u \in [0, 1]$ and $\tau(u) < \alpha$. -/
lemma lt_level_binIndex_succ_of_lt {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hlt : (L.binIndex u).val < α) :
    u < L.level (L.binIndex u).succ := by
  classical
  have h : 0 ≤ u ∧ u ≤ 1 := ⟨hu0, hu1⟩
  let S : Finset (Fin (α + 1)) :=
    Finset.univ.filter fun j : Fin (α + 1) ↦ L.level j.castSucc ≤ u
  have h0 : (0 : Fin (α + 1)) ∈ S := by simp [S, L.level_zero, hu0]
  have hbin : L.binIndex u = S.max' ⟨0, h0⟩ := by simp [binIndex, h, S]
  let jNext : Fin (α + 1) := ⟨(L.binIndex u).val + 1, Nat.add_lt_add_right hlt 1⟩
  have hjNext_not_mem : jNext ∉ S := by
    intro hmem
    have hle : jNext ≤ L.binIndex u := by rw [hbin]; exact Finset.le_max' S jNext hmem
    change (L.binIndex u).val + 1 ≤ (L.binIndex u).val at hle
    omega
  have hnot : ¬ L.level jNext.castSucc ≤ u := by simpa [S] using hjNext_not_mem
  have heq : jNext.castSucc = (L.binIndex u).succ := by ext; rfl
  rw [← heq]
  exact not_le.mp hnot

/-- Upper bin bound $u \le \ell_{\tau(u)+1}$ for $u \in [0, 1]$. -/
lemma le_level_binIndex_succ {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ≤ L.level (L.binIndex u).succ := by
  by_cases hlast : (L.binIndex u).val = α
  · have hsucc : (L.binIndex u).succ = Fin.last (α + 1) := by
      ext
      simp [Fin.val_succ, hlast]
    rw [hsucc, L.level_last]
    exact hu1
  · exact (L.lt_level_binIndex_succ_of_lt hu0 hu1
      (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (L.binIndex u).isLt) hlast)).le

/-- If $u < \ell_1$, then $\tau(u) = 0$ ($u \in \mathcal{B}_0 = [0, \ell_1)$). -/
lemma binIndex_eq_zero_of_lt_level_one {u : ℝ} (hu0 : 0 ≤ u)
    (hlt : u < L.level (0 : Fin (α + 1)).succ) :
    L.binIndex u = 0 := by
  have hu1 : u ≤ 1 := le_trans hlt.le (L.level_le_one _)
  have hle := L.level_binIndex_le hu0 hu1
  by_contra hne
  have hpos : (0 : Fin (α + 1)).succ ≤ (L.binIndex u).castSucc := by
    rw [Fin.le_iff_val_le_val]
    change 1 ≤ (L.binIndex u).val
    exact Nat.pos_of_ne_zero fun hval ↦ hne (Fin.ext hval)
  have hmono := L.monotone hpos
  linarith

/-- If $\tau(u) \ne 0$ for $u \in [0, 1]$, then $\ell_{\tau(u)} > 0$. -/
lemma level_binIndex_pos_of_ne_zero {u : ℝ} (hne : L.binIndex u ≠ 0) :
    0 < L.level (L.binIndex u).castSucc := by
  rw [← L.level_zero]
  apply L.strictMono
  rw [Fin.lt_def]
  exact Nat.pos_of_ne_zero fun hval ↦ hne (Fin.ext hval)

/-- Relative distance $\xi(u) = (u - \ell_{\tau(u)}) / (\ell_{\tau(u)+1} - \ell_{\tau(u)})$. -/
def relDist (u : ℝ) : ℝ :=
  let j := L.binIndex u
  (u - L.level j.castSucc) / (L.level j.succ - L.level j.castSucc)

/-- Definitional unfolding of `relDist`. -/
lemma relDist_def (u : ℝ) :
    L.relDist u =
      (u - L.level (L.binIndex u).castSucc) /
        (L.level (L.binIndex u).succ - L.level (L.binIndex u).castSucc) := rfl

/-- Nonnegativity $0 \le \xi(u)$ for $u \in [0, 1]$. -/
lemma relDist_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ L.relDist u :=
  div_nonneg (sub_nonneg.mpr (L.level_binIndex_le hu0 hu1))
    (L.sub_level_pos (L.binIndex u)).le

/-- Upper bound $\xi(u) \le 1$ for $u \in [0, 1]$. -/
lemma relDist_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : L.relDist u ≤ 1 := by
  rw [relDist_def, div_le_one (L.sub_level_pos (L.binIndex u))]
  exact sub_le_sub_right (L.le_level_binIndex_succ hu0 hu1) _

/-- Quantized coordinate value $q_{\bm{\ell}}(u, b)$ for outcome $b \in \mathrm{Bool}$:
$\ell_{\tau(u)}$ when $b = \mathrm{false}$ and
$\ell_{\tau(u)+1}$ when $b = \mathrm{true}$. -/
def quantVal (u : ℝ) (b : Bool) : ℝ :=
  if b then L.level (L.binIndex u).succ else L.level (L.binIndex u).castSucc

/-- Evaluation of `quantVal` at `false`. -/
@[simp, grind =]
lemma quantVal_false (u : ℝ) :
    L.quantVal u false = L.level (L.binIndex u).castSucc := rfl

/-- Evaluation of `quantVal` at `true`. -/
@[simp, grind =]
lemma quantVal_true (u : ℝ) :
    L.quantVal u true = L.level (L.binIndex u).succ := rfl

/-- Bernoulli quantization probability for $q_{\bm{\ell}}(u)$:
$1 - \xi(u)$ for $b = \mathrm{false}$ and $\xi(u)$ for $b = \mathrm{true}$. -/
def quantProb (u : ℝ) (b : Bool) : ℝ :=
  if b then L.relDist u else 1 - L.relDist u

/-- Evaluation of `quantProb` at `false`. -/
@[simp, grind =]
lemma quantProb_false (u : ℝ) : L.quantProb u false = 1 - L.relDist u := rfl

/-- Evaluation of `quantProb` at `true`. -/
@[simp, grind =]
lemma quantProb_true (u : ℝ) : L.quantProb u true = L.relDist u := rfl

/-- The two probabilities of `quantProb` sum to $1$. -/
@[grind =]
lemma sum_quantProb (u : ℝ) : (∑ b : Bool, L.quantProb u b) = 1 := by
  simp

/-- Nonnegativity of `quantProb` for $u \in [0, 1]$. -/
lemma quantProb_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (b : Bool) :
    0 ≤ L.quantProb u b := by
  cases b
  · simp [sub_nonneg, L.relDist_le_one hu0 hu1]
  · simp [L.relDist_nonneg hu0 hu1]

/-- Coordinate quantization is unbiased:
$\mathbb{E}[q_{\bm{\ell}}(u)] = (1 - \xi(u)) \ell_{\tau(u)} + \xi(u) \ell_{\tau(u)+1} = u$. -/
theorem expected_quantVal (u : ℝ) :
    (∑ b : Bool, L.quantProb u b * L.quantVal u b) = u := by
  have hpos : L.level (L.binIndex u).succ - L.level (L.binIndex u).castSucc ≠ 0 :=
    (L.sub_level_pos (L.binIndex u)).ne'
  simp only [Fintype.sum_bool, quantProb_true, quantVal_true, quantProb_false,
    quantVal_false, relDist_def]
  field_simp [hpos]
  ring

end QuantLevelSeq

/-- Single-coordinate quantization variance:
$\sigma_Q^2(u; \bm{\ell}) = (\ell_{\tau(u)+1} - u)(u - \ell_{\tau(u)})$. -/
def coordQuantVar {α : ℕ} (L : QuantLevelSeq α) (u : ℝ) : ℝ :=
  (L.level (L.binIndex u).succ - u) * (u - L.level (L.binIndex u).castSucc)

/-- Definitional unfolding of `coordQuantVar`. -/
lemma coordQuantVar_def {α : ℕ} (L : QuantLevelSeq α) (u : ℝ) :
    coordQuantVar L u =
      (L.level (L.binIndex u).succ - u) * (u - L.level (L.binIndex u).castSucc) := rfl

/-- Nonnegativity of `coordQuantVar` on $[0, 1]$. -/
lemma coordQuantVar_nonneg {α : ℕ} (L : QuantLevelSeq α) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ coordQuantVar L u :=
  mul_nonneg (sub_nonneg.mpr (L.le_level_binIndex_succ hu0 hu1))
    (sub_nonneg.mpr (L.level_binIndex_le hu0 hu1))

/-- Exact identity between the second central moment $\mathbb{E}[(q_{\bm{\ell}}(u) - u)^2]$ and
$(\ell_{\tau(u)+1} - u)(u - \ell_{\tau(u)})$. -/
theorem expected_sq_sub_quantVal {α : ℕ} (L : QuantLevelSeq α) (u : ℝ) :
    (∑ b : Bool, L.quantProb u b * (L.quantVal u b - u) ^ 2) = coordQuantVar L u := by
  have hpos : L.level (L.binIndex u).succ - L.level (L.binIndex u).castSucc ≠ 0 :=
    (L.sub_level_pos (L.binIndex u)).ne'
  simp only [Fintype.sum_bool, QuantLevelSeq.quantProb_true, QuantLevelSeq.quantVal_true,
    QuantLevelSeq.quantProb_false, QuantLevelSeq.quantVal_false, QuantLevelSeq.relDist_def,
    coordQuantVar_def]
  field_simp [hpos]
  ring

/-- A layer-wise quantization scheme $\mathbb{L}^M$ on $\mathbb{R}^d$ with $M$ layer types,
assigning each type $m \in \mathrm{Fin}\ M$ a number of interior
levels $\alpha_m$ and a strictly increasing level sequence $\bm{\ell}^m$, and assigning each
coordinate $i \in \mathrm{Fin}\ d$ a layer type $\mathrm{layerOf}(i) \in \mathrm{Fin}\ M$. -/
structure LayerQuantScheme (d M : ℕ) where
  /-- Number of interior quantization levels $\alpha_m$ for each type $m \in \mathrm{Fin}\ M$. -/
  numLevels : Fin M → ℕ
  /-- Quantization level sequence $\bm{\ell}^m$ for each type $m \in \mathrm{Fin}\ M$. -/
  seq : ∀ m : Fin M, QuantLevelSeq (numLevels m)
  /-- Layer type assigned to each coordinate $i \in \mathrm{Fin}\ d$. -/
  layerOf : Fin d → Fin M

namespace LayerQuantScheme

variable {d M : ℕ} (S : LayerQuantScheme d M)

/-- The set of coordinates $\mathbb{S}^m = \{i \in \mathrm{Fin}\ d \mid \mathrm{layerOf}(i) = m\}$
using type-$m$ quantization sequence $\bm{\ell}^m$. -/
def typeCoordFinset (m : Fin M) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ S.layerOf i = m

/-- Membership in `typeCoordFinset`. -/
@[simp, grind =]
lemma mem_typeCoordFinset_iff (m : Fin M) (i : Fin d) :
    i ∈ S.typeCoordFinset m ↔ S.layerOf i = m := by
  simp [typeCoordFinset]

/-- The sets $\mathbb{S}^m$ partition all $d$ coordinates:
$\sum_{m=1}^M |\mathbb{S}^m| = d$. -/
lemma sum_card_typeCoordFinset :
    (∑ m : Fin M, (S.typeCoordFinset m).card) = d := by
  simpa [typeCoordFinset] using
    (Finset.card_eq_sum_card_fiberwise (f := S.layerOf) (s := Finset.univ)
      (t := Finset.univ) (fun i _ ↦ Finset.mem_univ (S.layerOf i))).symm

/-- Proportion $\mu^m = |\mathbb{S}^m| / d$ of type-$m$ coordinates. -/
def typeProportion (m : Fin M) : ℝ :=
  ((S.typeCoordFinset m).card : ℝ) / (d : ℝ)

/-- Definitional unfolding of `typeProportion`. -/
lemma typeProportion_def (m : Fin M) :
    S.typeProportion m = ((S.typeCoordFinset m).card : ℝ) / (d : ℝ) := rfl

/-- When $d > 0$, $\mu^m \cdot d = |\mathbb{S}^m|$. -/
@[simp, grind =]
lemma typeProportion_mul_dim (hd : 0 < d) (m : Fin M) :
    S.typeProportion m * (d : ℝ) = ((S.typeCoordFinset m).card : ℝ) :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')

/-- When $d > 0$, the type proportions sum to $1$: $\sum_{m=1}^M \mu^m = 1$. -/
lemma sum_typeProportion (hd : 0 < d) :
    (∑ m : Fin M, S.typeProportion m) = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [typeProportion_def, ← Finset.sum_div]
  have hcard : (∑ m : Fin M, ((S.typeCoordFinset m).card : ℝ)) = (d : ℝ) := by
    exact_mod_cast S.sum_card_typeCoordFinset
  rw [hcard, div_self hd_ne]

end LayerQuantScheme

/-- Random layer-wise quantization vector $Q_{\mathbb{L}^M}(v, \varepsilon) \in \mathbb{R}^d$
for outcome $\varepsilon : \mathrm{Fin}\ d \to \mathrm{Bool}$:
$Q_{\mathbb{L}^M}(v, \varepsilon)_i = \|v\|_q \cdot \mathrm{sign}(v_i) \cdot
q_{\bm{\ell}^{m(i)}}(u_i, \varepsilon_i)$. -/
def layerQuantVec {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ)
    (ε : Fin d → Bool) (i : Fin d) : ℝ :=
  vecLpNorm q v * signReal (v i) *
    (S.seq (S.layerOf i)).quantVal (normCoord q v i) (ε i)

/-- Coordinate evaluation of `layerQuantVec`. -/
@[simp, grind =]
lemma layerQuantVec_apply {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ)
    (ε : Fin d → Bool) (i : Fin d) :
    layerQuantVec S q v ε i =
      vecLpNorm q v * signReal (v i) *
        (S.seq (S.layerOf i)).quantVal (normCoord q v i) (ε i) := rfl

/-- Product Bernoulli probability of quantization outcome $\varepsilon : \mathrm{Fin}\ d \to
\mathrm{Bool}$. -/
def layerQuantProb {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ)
    (ε : Fin d → Bool) : ℝ :=
  ∏ i : Fin d, (S.seq (S.layerOf i)).quantProb (normCoord q v i) (ε i)

/-- Definitional unfolding of `layerQuantProb`. -/
lemma layerQuantProb_def {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ)
    (ε : Fin d → Bool) :
    layerQuantProb S q v ε =
      ∏ i : Fin d, (S.seq (S.layerOf i)).quantProb (normCoord q v i) (ε i) := rfl

/-- The product quantization probabilities sum to $1$ over $\{0, 1\}^d$. -/
@[simp, grind =]
theorem sum_layerQuantProb {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ) :
    (∑ ε : Fin d → Bool, layerQuantProb S q v ε) = 1 := by
  simp only [layerQuantProb_def]
  rw [← Fintype.prod_sum]
  simp

/-- Marginalization of a single coordinate function over the independent product Bernoulli
distribution on $\mathrm{Fin}\ d \to \mathrm{Bool}$. -/
lemma sum_layerQuantProb_coord {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ)
    (i : Fin d) (f : Bool → ℝ) :
    (∑ ε : Fin d → Bool, layerQuantProb S q v ε * f (ε i)) =
      ∑ b : Bool, (S.seq (S.layerOf i)).quantProb (normCoord q v i) b * f b := by
  classical
  let g : ∀ j : Fin d, Bool → ℝ := fun j b ↦
    (S.seq (S.layerOf j)).quantProb (normCoord q v j) b * (if j = i then f b else 1)
  have hterm : ∀ ε : Fin d → Bool,
      layerQuantProb S q v ε * f (ε i) = ∏ j : Fin d, g j (ε j) := by
    intro ε
    simp only [g, Finset.prod_mul_distrib, layerQuantProb_def]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hterm]
  rw [← Fintype.prod_sum, Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hji
    simp [g, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Layer-wise random quantization is unbiased:
$\mathbb{E}_{q_{\mathbb{L}^M}}[Q_{\mathbb{L}^M}(v)] = v$ for all
$v \in \mathbb{R}^d$ and $q > 0$. -/
theorem expected_layerQuantVec {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ} (hq : 0 < q)
    (v : Fin d → ℝ) (i : Fin d) :
    (∑ ε : Fin d → Bool, layerQuantProb S q v ε * layerQuantVec S q v ε i) = v i := by
  simp only [layerQuantVec_apply]
  have h := sum_layerQuantProb_coord S q v i
    (fun b ↦ vecLpNorm q v * signReal (v i) *
      (S.seq (S.layerOf i)).quantVal (normCoord q v i) b)
  rw [h]
  have hpull : (∑ b : Bool,
      (S.seq (S.layerOf i)).quantProb (normCoord q v i) b *
        (vecLpNorm q v * signReal (v i) *
          (S.seq (S.layerOf i)).quantVal (normCoord q v i) b)) =
      vecLpNorm q v * signReal (v i) *
        (∑ b : Bool, (S.seq (S.layerOf i)).quantProb (normCoord q v i) b *
          (S.seq (S.layerOf i)).quantVal (normCoord q v i) b) := by
    simp only [Fintype.sum_bool]
    ring
  rw [hpull, QuantLevelSeq.expected_quantVal, vecLpNorm_mul_signReal_mul_normCoord hq v i]

/-- Layer-wise quantization variance formula:
$\|v\|_q^2 \sum_{m=1}^M \sum_{i \in \mathbb{S}^m} \sigma_Q^2(u_i; \bm{\ell}^m)$. -/
def layerQuantVariance {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ) : ℝ :=
  vecLpNorm q v ^ 2 *
    ∑ m : Fin M, ∑ i ∈ S.typeCoordFinset m, coordQuantVar (S.seq m) (normCoord q v i)

/-- Definitional unfolding of `layerQuantVariance`. -/
lemma layerQuantVariance_def {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ) (v : Fin d → ℝ) :
    layerQuantVariance S q v =
      vecLpNorm q v ^ 2 *
        ∑ m : Fin M, ∑ i ∈ S.typeCoordFinset m, coordQuantVar (S.seq m) (normCoord q v i) := rfl

/-- Coordinatewise reindexing of `layerQuantVariance` over all $i \in \mathrm{Fin}\ d$. -/
lemma layerQuantVariance_eq_sum_univ {d M : ℕ} (S : LayerQuantScheme d M) (q : ℝ)
    (v : Fin d → ℝ) :
    layerQuantVariance S q v =
      vecLpNorm q v ^ 2 *
        ∑ i : Fin d, coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i) := by
  rw [layerQuantVariance_def]
  congr 1
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := S.layerOf) (f := fun i : Fin d ↦ coordQuantVar (S.seq (S.layerOf i)) (normCoord q v i))
    (fun i _ ↦ Finset.mem_univ _)
  rw [← hpart]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hm : S.layerOf i = m := (Finset.mem_filter.mp hi).2
  rw [hm]

/-- Exact variance identity:
$\mathbb{E}_{q_{\mathbb{L}^M}}[\|Q_{\mathbb{L}^M}(v) - v\|_2^2] =
\|v\|_q^2 \sum_{m=1}^M \sum_{i \in \mathbb{S}^m} \sigma_Q^2(u_i; \bm{\ell}^m)$. -/
theorem expected_sq_dist_layerQuantVec {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ} (hq : 0 < q)
    (v : Fin d → ℝ) :
    (∑ ε : Fin d → Bool,
      layerQuantProb S q v ε * (∑ i : Fin d, (layerQuantVec S q v ε i - v i) ^ 2)) =
    layerQuantVariance S q v := by
  rw [layerQuantVariance_eq_sum_univ, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [layerQuantVec_apply]
  rw [sum_layerQuantProb_coord S q v i (fun b ↦ (vecLpNorm q v * signReal (v i) *
    (S.seq (S.layerOf i)).quantVal (normCoord q v i) b - v i) ^ 2)]
  by_cases hvi : v i = 0
  · have hu0 : normCoord q v i = 0 := by simp [normCoord, hvi]
    have hbin0 : (S.seq (S.layerOf i)).binIndex 0 = 0 :=
      (S.seq (S.layerOf i)).binIndex_eq_zero_of_lt_level_one le_rfl
        ((S.seq (S.layerOf i)).level_succ_pos 0)
    simp [hvi, signReal, coordQuantVar_def, hbin0, (S.seq (S.layerOf i)).level_zero]
  · have hsign_sq : signReal (v i) ^ 2 = 1 := by
      rcases lt_trichotomy 0 (v i) with hpos | heq | hneg
      · simp [signReal, hpos]
      · exact (hvi heq.symm).elim
      · have hnp : ¬ 0 < v i := not_lt.mpr hneg.le
        simp [signReal, hnp, hneg]
    have hrew : ∀ b : Bool,
        (vecLpNorm q v * signReal (v i) *
          (S.seq (S.layerOf i)).quantVal (normCoord q v i) b - v i) ^ 2 =
        vecLpNorm q v ^ 2 *
          ((S.seq (S.layerOf i)).quantVal (normCoord q v i) b - normCoord q v i) ^ 2 := by
      intro b
      have hrec := vecLpNorm_mul_signReal_mul_normCoord hq v i
      calc (vecLpNorm q v * signReal (v i) *
              (S.seq (S.layerOf i)).quantVal (normCoord q v i) b - v i) ^ 2
          = (vecLpNorm q v * signReal (v i) *
              (S.seq (S.layerOf i)).quantVal (normCoord q v i) b -
            vecLpNorm q v * signReal (v i) * normCoord q v i) ^ 2 := by
            rw [hrec]
        _ = vecLpNorm q v ^ 2 * signReal (v i) ^ 2 *
              ((S.seq (S.layerOf i)).quantVal (normCoord q v i) b - normCoord q v i) ^ 2 := by
            ring
        _ = vecLpNorm q v ^ 2 *
              ((S.seq (S.layerOf i)).quantVal (normCoord q v i) b - normCoord q v i) ^ 2 := by
            rw [hsign_sq, mul_one]
    simp_rw [hrew, ← mul_assoc, mul_comm (_ : ℝ) (vecLpNorm q v ^ 2), mul_assoc,
      ← Finset.mul_sum, expected_sq_sub_quantVal]

/-- Bias-variance decomposition for the minimum quantization variance objective: for any vector
$g \in \mathbb{R}^d$ and target $a \in \mathbb{R}^d$,
$\mathbb{E}_{q_{\mathbb{L}^M}}[\|Q_{\mathbb{L}^M}(g) - a\|_2^2] =
\mathbb{E}_{q_{\mathbb{L}^M}}[\|Q_{\mathbb{L}^M}(g) - g\|_2^2] + \|g - a\|_2^2$. -/
theorem expected_sq_dist_layerQuantVec_sub_operator {d M : ℕ} (S : LayerQuantScheme d M)
    {q : ℝ} (hq : 0 < q) (g a : Fin d → ℝ) :
    (∑ ε : Fin d → Bool,
      layerQuantProb S q g ε * (∑ i : Fin d, (layerQuantVec S q g ε i - a i) ^ 2)) =
    layerQuantVariance S q g + ∑ i : Fin d, (g i - a i) ^ 2 := by
  have hsplit : ∀ ε : Fin d → Bool, ∀ i : Fin d,
      (layerQuantVec S q g ε i - a i) ^ 2 =
        (layerQuantVec S q g ε i - g i) ^ 2 +
          2 * (g i - a i) * (layerQuantVec S q g ε i - g i) + (g i - a i) ^ 2 := by
    intro ε i
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, expected_sq_dist_layerQuantVec S hq g]
  have hconst : (∑ ε : Fin d → Bool, layerQuantProb S q g ε * ∑ i : Fin d, (g i - a i) ^ 2) =
      ∑ i : Fin d, (g i - a i) ^ 2 := by
    rw [← Finset.sum_mul, sum_layerQuantProb, one_mul]
  have hcross : (∑ ε : Fin d → Bool,
      layerQuantProb S q g ε *
        ∑ i : Fin d, 2 * (g i - a i) * (layerQuantVec S q g ε i - g i)) = 0 := by
    have hmul : ∀ ε : Fin d → Bool,
        layerQuantProb S q g ε *
          (∑ i : Fin d, 2 * (g i - a i) * (layerQuantVec S q g ε i - g i)) =
        ∑ i : Fin d, (2 * (g i - a i)) *
          (layerQuantProb S q g ε * layerQuantVec S q g ε i - layerQuantProb S q g ε * g i) := by
      intro ε
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      expected_layerQuantVec S hq g i, sum_layerQuantProb, one_mul, sub_self, mul_zero]
  rw [hcross, add_zero, hconst]

/-- Global quantization scheme $\mathbb{L}_{\mathrm{glb}}^M = \{\bm{\ell}_\ast, \ldots,
\bm{\ell}_\ast\}$ repeating a single global sequence $\bm{\ell}_\ast$ across all $M$ layer types. -/
def globalLayerQuantScheme {d M α : ℕ} (Lstar : QuantLevelSeq α) (layerOf : Fin d → Fin M) :
    LayerQuantScheme d M where
  numLevels := fun _ ↦ α
  seq := fun _ ↦ Lstar
  layerOf := layerOf

/-- Optimizing $M$ layer-wise quantization sequences over all schemes sharing the layer partition
`layerOf` always achieves quantization variance at most that of any global quantization scheme
$\mathbb{L}_{\mathrm{glb}}^M = \{\bm{\ell}_\ast, \ldots, \bm{\ell}_\ast\}$. -/
theorem layerQuantVariance_inf_le_global {d M α : ℕ} (Lstar : QuantLevelSeq α)
    (layerOf : Fin d → Fin M) {q : ℝ} (hq : 0 < q) (v : Fin d → ℝ) :
    sInf {val : ℝ | ∃ S : LayerQuantScheme d M, S.layerOf = layerOf ∧
      val = layerQuantVariance S q v} ≤
      layerQuantVariance (globalLayerQuantScheme Lstar layerOf) q v := by
  refine csInf_le ⟨0, ?_⟩ ⟨globalLayerQuantScheme Lstar layerOf, rfl, rfl⟩
  rintro _ ⟨S, -, rfl⟩
  rw [layerQuantVariance_eq_sum_univ]
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
    coordQuantVar_nonneg _ (normCoord_nonneg q v i) (normCoord_le_one hq v i))

end LayerWiseQuantization

end Papers.arxiv_2505_14371
