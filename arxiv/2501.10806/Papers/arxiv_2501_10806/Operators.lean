module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Parametric Fixed-Point Maps, Operator Equivalences, and Inexact KM Step

Banach fixed-point map API, monotone/cocoercive/contractive/non-expansive operator equivalences,
and the deterministic one-step residual bound for inexact Krasnoselskii–Mann iterations:

1. **Parametric Banach fixed-point map**: `fixedPointMap` via `ContractingWith.fixedPoint`,
   uniqueness, `(L / (1 - μ))`-Lipschitz stability, continuity, and projection composition.
2. **Operator equivalences**: strong monotonicity of `I - f`, equivalence between non-expansiveness
   of `h` and `(1/2)`-cocoercivity of `I - h`, contraction construction from strongly monotone
   Lipschitz operators, and non-expansiveness from cocoercive operators.
3. **Inexact Krasnoselskii–Mann residual step**: `inexact_km_residual_step`.

## Main declarations

* `Papers.arxiv_2501_10806.contractingWith_of_norm_sub_le`,
  `Papers.arxiv_2501_10806.fixedPointMap`, `Papers.arxiv_2501_10806.fixedPointMap_def`,
  `Papers.arxiv_2501_10806.fixedPointMap_eq`, `Papers.arxiv_2501_10806.fixedPointMap_unique`,
  `Papers.arxiv_2501_10806.norm_fixedPointMap_sub_le`,
  `Papers.arxiv_2501_10806.continuous_fixedPointMap`,
  `Papers.arxiv_2501_10806.comp_one_lipschitz_contraction`,
  `Papers.arxiv_2501_10806.comp_one_lipschitz_lipschitz`
* `Papers.arxiv_2501_10806.isStronglyMonotoneOperator_sub_of_contraction`,
  `Papers.arxiv_2501_10806.isCocoercive_sub_iff_nonexpansive`,
  `Papers.arxiv_2501_10806.contraction_sq_of_isStronglyMonotoneOperator_of_lipschitz`,
  `Papers.arxiv_2501_10806.contraction_of_isStronglyMonotoneOperator_of_lipschitz`,
  `Papers.arxiv_2501_10806.contraction_of_isStronglyMonotoneOperator_of_lipschitz_nontrivial`,
  `Papers.arxiv_2501_10806.nonexpansive_of_isCocoercive`
* `Papers.arxiv_2501_10806.inexact_km_residual_step`

## Source correspondence

All references are to `article_arXiv.tex`:

* `\label{lemma:h-results}` (part c, lines 808–833): `inexact_km_residual_step`.
* `\label{lemma:xstar-lip}` and `\label{app:projected-proof}` (line 895): `fixedPointMap`,
  `fixedPointMap_eq`, `fixedPointMap_unique`, `norm_fixedPointMap_sub_le`,
  `continuous_fixedPointMap`, `comp_one_lipschitz_contraction`, `comp_one_lipschitz_lipschitz`.
* `\label{sec:main}` (lines 143–147) and `\label{lemma:relations}`:
  `isStronglyMonotoneOperator_sub_of_contraction`, `isCocoercive_sub_iff_nonexpansive`,
  `contraction_sq_of_isStronglyMonotoneOperator_of_lipschitz`,
  `contraction_of_isStronglyMonotoneOperator_of_lipschitz`,
  `contraction_of_isStronglyMonotoneOperator_of_lipschitz_nontrivial`,
  `nonexpansive_of_isCocoercive`.

## Formalization Notes

* In `\label{lemma:relations}` (part a), `1 - c ^ 2 / l ^ 2 ≥ 0` requires `c ≤ l` (which holds
  automatically whenever `E` is nontrivial, since `c * ‖x - y‖ ≤ ‖h x - h y‖ ≤ l * ‖x - y‖`).
  We state the squared inequality without `c ≤ l`, and state the square-root contraction bound both
  under `c ≤ l` and under `[Nontrivial E]`.
-/

public section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2501_10806

/-! ### 5. Parametric Banach Fixed-Point Map and Lipschitz Stability -/

section ContractingHelper

/-- Certifies `ContractingWith` for a map `f (·, y)` that is `μ`-contractive in its first
argument. -/
lemma contractingWith_of_norm_sub_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    {f : E₁ → E₂ → E₁} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) (y : E₂) :
    ContractingWith ⟨μ, hμ0⟩ (fun x ↦ f x y) := by
  refine ⟨by exact_mod_cast hμ1, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact hμ x₁ x₂ y

end ContractingHelper

section FixedPointMap

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [CompleteSpace E₁]

/-- Unique fixed-point map `y ↦ x*(y)` associated with a parametric contraction `f : E₁ → E₂ → E₁`
via `ContractingWith.fixedPoint`. -/
@[expose] noncomputable def fixedPointMap (f : E₁ → E₂ → E₁) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) (y : E₂) : E₁ :=
  ContractingWith.fixedPoint (fun x ↦ f x y) (contractingWith_of_norm_sub_le hμ0 hμ1 hμ y)

/-- Definitional expansion of `fixedPointMap` in terms of `ContractingWith.fixedPoint`. -/
lemma fixedPointMap_def (f : E₁ → E₂ → E₁) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) (y : E₂) :
    fixedPointMap f hμ0 hμ1 hμ y =
      ContractingWith.fixedPoint (fun x ↦ f x y) (contractingWith_of_norm_sub_le hμ0 hμ1 hμ y) :=
  rfl

/-- Fixed-point equation `f (x*(y), y) = x*(y)` for `fixedPointMap`. -/
theorem fixedPointMap_eq (f : E₁ → E₂ → E₁) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) (y : E₂) :
    f (fixedPointMap f hμ0 hμ1 hμ y) y = fixedPointMap f hμ0 hμ1 hμ y :=
  (contractingWith_of_norm_sub_le hμ0 hμ1 hμ y).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point of `f (·, y)`. -/
theorem fixedPointMap_unique (f : E₁ → E₂ → E₁) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) {x : E₁} {y : E₂}
    (hx : f x y = x) :
    x = fixedPointMap f hμ0 hμ1 hμ y :=
  (contractingWith_of_norm_sub_le hμ0 hμ1 hμ y).fixedPoint_unique hx

variable [NormedAddCommGroup E₂]

/-- Lipschitz stability of the fixed-point map: if `f` is `μ`-contractive in `x` and `L`-Lipschitz
in `y`, then `fixedPointMap f` is `(L / (1 - μ))`-Lipschitz in `y`. -/
theorem norm_fixedPointMap_sub_le (f : E₁ → E₂ → E₁) {μ L : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L * ‖y₁ - y₂‖) (y₁ y₂ : E₂) :
    ‖fixedPointMap f hμ0 hμ1 hμ y₁ - fixedPointMap f hμ0 hμ1 hμ y₂‖ ≤
      (L / (1 - μ)) * ‖y₁ - y₂‖ := by
  set x₁ := fixedPointMap f hμ0 hμ1 hμ y₁
  set x₂ := fixedPointMap f hμ0 hμ1 hμ y₂
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have htri : ‖x₁ - x₂‖ ≤ μ * ‖x₁ - x₂‖ + L * ‖y₁ - y₂‖ := by
    calc
      ‖x₁ - x₂‖ = ‖f x₁ y₁ - f x₂ y₂‖ := by
        rw [fixedPointMap_eq f hμ0 hμ1 hμ y₁, fixedPointMap_eq f hμ0 hμ1 hμ y₂]
      _ = ‖(f x₁ y₁ - f x₂ y₁) + (f x₂ y₁ - f x₂ y₂)‖ := by abel_nf
      _ ≤ ‖f x₁ y₁ - f x₂ y₁‖ + ‖f x₂ y₁ - f x₂ y₂‖ := norm_add_le _ _
      _ ≤ μ * ‖x₁ - x₂‖ + L * ‖y₁ - y₂‖ := add_le_add (hμ x₁ x₂ y₁) (hL x₂ y₁ y₂)
  have hsub : (1 - μ) * ‖x₁ - x₂‖ ≤ L * ‖y₁ - y₂‖ := by linarith
  calc
    ‖x₁ - x₂‖ ≤ (L * ‖y₁ - y₂‖) / (1 - μ) := (le_div_iff₀ h1μ).mpr (by linarith)
    _ = (L / (1 - μ)) * ‖y₁ - y₂‖ := by ring

/-- Continuity of `fixedPointMap` under Lipschitz dependence on the parameter `y`. -/
theorem continuous_fixedPointMap (f : E₁ → E₂ → E₁) {μ L : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL0 : 0 ≤ L)
    (hL : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L * ‖y₁ - y₂‖) :
    Continuous (fixedPointMap f hμ0 hμ1 hμ) := by
  have hlip :
      LipschitzWith ⟨L / (1 - μ), div_nonneg hL0 (sub_pos.mpr hμ1).le⟩
        (fixedPointMap f hμ0 hμ1 hμ) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_fixedPointMap_sub_le f hμ0 hμ1 hμ hL y₁ y₂
  exact hlip.continuous

end FixedPointMap

section ProjectedComposition

/-- Composing a `μ`-contractive map `f (·, y)` with a `1`-Lipschitz map `P : E₁ → E₁` preserves
`μ`-contractivity in the first argument. -/
theorem comp_one_lipschitz_contraction {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    {f : E₁ → E₂ → E₁} {P : E₁ → E₁} {μ : ℝ}
    (hP : ∀ x₁ x₂, ‖P x₁ - P x₂‖ ≤ ‖x₁ - x₂‖)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) :
    ∀ x₁ x₂ y, ‖P (f x₁ y) - P (f x₂ y)‖ ≤ μ * ‖x₁ - x₂‖ :=
  fun x₁ x₂ y ↦ (hP (f x₁ y) (f x₂ y)).trans (hμ x₁ x₂ y)

/-- Composing an `L`-Lipschitz map `f (x, ·)` with a `1`-Lipschitz map `P : E₁ → E₁` preserves
`L`-Lipschitzness in the second argument. -/
theorem comp_one_lipschitz_lipschitz {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {P : E₁ → E₁} {L : ℝ}
    (hP : ∀ x₁ x₂, ‖P x₁ - P x₂‖ ≤ ‖x₁ - x₂‖)
    (hL : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ∀ x y₁ y₂, ‖P (f x y₁) - P (f x y₂)‖ ≤ L * ‖y₁ - y₂‖ :=
  fun x y₁ y₂ ↦ (hP (f x y₁) (f x y₂)).trans (hL x y₁ y₂)

end ProjectedComposition

/-! ### 6. Operator Equivalences -/

section OperatorEquivalences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `f : E → E` is `μ`-contractive, then `x ↦ x - f x` is `(1 - μ)`-strongly monotone. -/
theorem isStronglyMonotoneOperator_sub_of_contraction {f : E → E} {μ : ℝ}
    (hf : ∀ x₁ x₂, ‖f x₁ - f x₂‖ ≤ μ * ‖x₁ - x₂‖) :
    IsStronglyMonotoneOperator (1 - μ) (fun x ↦ x - f x) := by
  intro x₁ x₂
  have hsub : (x₁ - f x₁) - (x₂ - f x₂) = (x₁ - x₂) - (f x₁ - f x₂) := by abel
  rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq]
  have hcs : ⟪f x₁ - f x₂, x₁ - x₂⟫_ℝ ≤ μ * ‖x₁ - x₂‖ ^ 2 := by
    calc
      ⟪f x₁ - f x₂, x₁ - x₂⟫_ℝ ≤ ‖f x₁ - f x₂‖ * ‖x₁ - x₂‖ := real_inner_le_norm _ _
      _ ≤ (μ * ‖x₁ - x₂‖) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (hf x₁ x₂) (norm_nonneg _)
      _ = μ * ‖x₁ - x₂‖ ^ 2 := by ring
  linarith

/-- On a real inner product space, `y ↦ y - h y` is `(1 / 2)`-cocoercive if and only if `h` is
non-expansive. -/
theorem isCocoercive_sub_iff_nonexpansive {h : E → E} :
    IsCocoercive (1 / 2) (fun y ↦ y - h y) ↔ ∀ y₁ y₂, ‖h y₁ - h y₂‖ ≤ ‖y₁ - y₂‖ := by
  rw [isCocoercive_iff]
  refine forall₂_congr fun y₁ y₂ ↦ ?_
  have hsub : (y₁ - h y₁) - (y₂ - h y₂) = (y₁ - y₂) - (h y₁ - h y₂) := by abel
  have hexp : ‖(y₁ - y₂) - (h y₁ - h y₂)‖ ^ 2 =
      ‖y₁ - y₂‖ ^ 2 - 2 * ⟪h y₁ - h y₂, y₁ - y₂⟫_ℝ + ‖h y₁ - h y₂‖ ^ 2 := by
    rw [norm_sub_sq_real (y₁ - y₂) (h y₁ - h y₂), real_inner_comm]
  have hin : ⟪(y₁ - y₂) - (h y₁ - h y₂), y₁ - y₂⟫_ℝ =
      ‖y₁ - y₂‖ ^ 2 - ⟪h y₁ - h y₂, y₁ - y₂⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hsq_iff : ‖h y₁ - h y₂‖ ≤ ‖y₁ - y₂‖ ↔ ‖h y₁ - h y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    constructor
    · intro hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · intro hsq
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  rw [hsub, hexp, hin, hsq_iff]
  constructor <;> intro hle <;> linarith

/-- Squared contraction inequality for a `c`-strongly monotone and `l`-Lipschitz operator:
`‖(x₁ - (c / l ^ 2) • h x₁) - (x₂ - (c / l ^ 2) • h x₂)‖ ^ 2 ≤`
`(1 - c ^ 2 / l ^ 2) * ‖x₁ - x₂‖ ^ 2`. -/
theorem contraction_sq_of_isStronglyMonotoneOperator_of_lipschitz {h : E → E} {c l : ℝ}
    (hc : 0 < c) (hl : 0 < l)
    (hmono : IsStronglyMonotoneOperator c h)
    (hlip : ∀ x y, ‖h x - h y‖ ≤ l * ‖x - y‖) (x₁ x₂ : E) :
    ‖(x₁ - (c / l ^ 2) • h x₁) - (x₂ - (c / l ^ 2) • h x₂)‖ ^ 2 ≤
      (1 - c ^ 2 / l ^ 2) * ‖x₁ - x₂‖ ^ 2 := by
  have hsub :
      (x₁ - (c / l ^ 2) • h x₁) - (x₂ - (c / l ^ 2) • h x₂) =
        (x₁ - x₂) - (c / l ^ 2) • (h x₁ - h x₂) := by
    rw [smul_sub]
    abel
  have hα_pos : 0 < c / l ^ 2 := div_pos hc (sq_pos_of_pos hl)
  have hlip_sq : ‖h x₁ - h x₂‖ ^ 2 ≤ l ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hlip x₁ x₂) 2
    simpa only [mul_pow] using h1
  rw [hsub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (h x₁ - h x₂),
    norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
  have hinner : c * ‖x₁ - x₂‖ ^ 2 ≤ ⟪h x₁ - h x₂, x₁ - x₂⟫_ℝ := hmono x₁ x₂
  have h1 : (c / l ^ 2) ^ 2 * ‖h x₁ - h x₂‖ ^ 2 ≤ (c / l ^ 2) ^ 2 * (l ^ 2 * ‖x₁ - x₂‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg _)
  have h2 : 2 * ((c / l ^ 2) * (c * ‖x₁ - x₂‖ ^ 2)) ≤
      2 * ((c / l ^ 2) * ⟪h x₁ - h x₂, x₁ - x₂⟫_ℝ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner hα_pos.le) zero_le_two
  have halg :
      ‖x₁ - x₂‖ ^ 2 - 2 * ((c / l ^ 2) * (c * ‖x₁ - x₂‖ ^ 2)) +
        (c / l ^ 2) ^ 2 * (l ^ 2 * ‖x₁ - x₂‖ ^ 2) =
      (1 - c ^ 2 / l ^ 2) * ‖x₁ - x₂‖ ^ 2 := by
    field_simp [hl.ne']
    ring
  linarith

/-- Contraction bound for a `c`-strongly monotone and `l`-Lipschitz operator with `c ≤ l`:
`x ↦ x - (c / l ^ 2) • h x` is `√(1 - c ^ 2 / l ^ 2)`-contractive with contraction factor in
`[0, 1)`. -/
theorem contraction_of_isStronglyMonotoneOperator_of_lipschitz {h : E → E} {c l : ℝ}
    (hc : 0 < c) (hl : 0 < l) (hcl : c ≤ l)
    (hmono : IsStronglyMonotoneOperator c h)
    (hlip : ∀ x y, ‖h x - h y‖ ≤ l * ‖x - y‖) :
    0 ≤ Real.sqrt (1 - c ^ 2 / l ^ 2) ∧ Real.sqrt (1 - c ^ 2 / l ^ 2) < 1 ∧
      ∀ x₁ x₂, ‖(x₁ - (c / l ^ 2) • h x₁) - (x₂ - (c / l ^ 2) • h x₂)‖ ≤
        Real.sqrt (1 - c ^ 2 / l ^ 2) * ‖x₁ - x₂‖ := by
  have hfrac_pos : 0 < c ^ 2 / l ^ 2 := div_pos (sq_pos_of_pos hc) (sq_pos_of_pos hl)
  have hfrac_le : c ^ 2 / l ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hl)]
    exact pow_le_pow_left₀ hc.le hcl 2
  have hrad_nn : 0 ≤ 1 - c ^ 2 / l ^ 2 := sub_nonneg.mpr hfrac_le
  refine ⟨Real.sqrt_nonneg _, ?_, fun x₁ x₂ ↦ ?_⟩
  · rw [Real.sqrt_lt' zero_lt_one]
    linarith
  · have hsq := contraction_sq_of_isStronglyMonotoneOperator_of_lipschitz hc hl hmono hlip x₁ x₂
    have hrhs :
        (1 - c ^ 2 / l ^ 2) * ‖x₁ - x₂‖ ^ 2 = (Real.sqrt (1 - c ^ 2 / l ^ 2) * ‖x₁ - x₂‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_nn]
    rw [hrhs] at hsq
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at habs

/-- On a nontrivial real inner product space, `c ≤ l` follows automatically from `c`-strong
monotonicity and `l`-Lipschitzness, yielding the full contraction statement without assuming
`c ≤ l`. -/
theorem contraction_of_isStronglyMonotoneOperator_of_lipschitz_nontrivial [Nontrivial E]
    {h : E → E} {c l : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hmono : IsStronglyMonotoneOperator c h)
    (hlip : ∀ x y, ‖h x - h y‖ ≤ l * ‖x - y‖) :
    0 ≤ Real.sqrt (1 - c ^ 2 / l ^ 2) ∧ Real.sqrt (1 - c ^ 2 / l ^ 2) < 1 ∧
      ∀ x₁ x₂, ‖(x₁ - (c / l ^ 2) • h x₁) - (x₂ - (c / l ^ 2) • h x₂)‖ ≤
        Real.sqrt (1 - c ^ 2 / l ^ 2) * ‖x₁ - x₂‖ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hcl : c ≤ l :=
    le_of_mul_le_mul_right ((hmono.mul_norm_sub_le x y).trans (hlip x y)) hpos
  exact contraction_of_isStronglyMonotoneOperator_of_lipschitz hc hl hcl hmono hlip

/-- If `h : E → E` is `c`-cocoercive with `0 ≤ c`, then `x ↦ x - (2 * c) • h x` is
non-expansive. -/
theorem nonexpansive_of_isCocoercive {h : E → E} {c : ℝ}
    (hc : 0 ≤ c) (hco : IsCocoercive c h) (x₁ x₂ : E) :
    ‖(x₁ - (2 * c) • h x₁) - (x₂ - (2 * c) • h x₂)‖ ≤ ‖x₁ - x₂‖ := by
  have hsub :
      (x₁ - (2 * c) • h x₁) - (x₂ - (2 * c) • h x₂) =
        (x₁ - x₂) - (2 * c) • (h x₁ - h x₂) := by
    rw [smul_sub]
    abel
  have hsq : ‖(x₁ - x₂) - (2 * c) • (h x₁ - h x₂)‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (h x₁ - h x₂), norm_smul,
      Real.norm_of_nonneg (mul_nonneg zero_le_two hc), mul_pow]
    have h1 := mul_le_mul_of_nonneg_left (hco x₁ x₂) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc)
    linarith
  rw [hsub]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

end OperatorEquivalences

/-! ### 7. Inexact Krasnoselskii–Mann Deterministic Residual Step -/

section InexactKM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Deterministic one-step residual bound for an inexact Krasnoselskii–Mann update: if `h : E → E`
is non-expansive, `0 < β ≤ 1 / 2`, and `z₁ = z₀ + β • (h z₀ - z₀ + e)`, then
`‖h z₁ - z₁‖ ^ 2 ≤ ‖h z₀ - z₀‖ ^ 2 + 2 * β * ‖e‖ ^ 2`. -/
theorem inexact_km_residual_step {h : E → E}
    (hh : ∀ y₁ y₂, ‖h y₁ - h y₂‖ ≤ ‖y₁ - y₂‖)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    {z₀ z₁ e : E} (hz : z₁ = z₀ + β • (h z₀ - z₀ + e)) :
    ‖h z₁ - z₁‖ ^ 2 ≤ ‖h z₀ - z₀‖ ^ 2 + 2 * β * ‖e‖ ^ 2 := by
  set p₀ : E := h z₀ - z₀
  set p₁ : E := h z₁ - z₁
  have h1β : 0 < 1 - β := by linarith
  have hz_diff : z₁ - z₀ = β • (p₀ + e) := by
    rw [hz]
    abel
  have hp₀_eq : p₀ = β⁻¹ • (z₁ - z₀) - e := by
    rw [hz_diff, smul_smul, inv_mul_cancel₀ hβ0.ne', one_smul]
    abel
  have hinner_z : 2 * ⟪p₁ - p₀, z₁ - z₀⟫_ℝ ≤ -(‖p₁ - p₀‖ ^ 2) := by
    have hsub_p : p₁ - p₀ = (h z₁ - h z₀) - (z₁ - z₀) := by
      dsimp only [p₁, p₀]
      abel
    have hexp : ‖p₁ - p₀‖ ^ 2 =
        ‖h z₁ - h z₀‖ ^ 2 - 2 * ⟪h z₁ - h z₀, z₁ - z₀⟫_ℝ + ‖z₁ - z₀‖ ^ 2 := by
      rw [hsub_p, norm_sub_sq_real]
    have hin : ⟪p₁ - p₀, z₁ - z₀⟫_ℝ = ⟪h z₁ - h z₀, z₁ - z₀⟫_ℝ - ‖z₁ - z₀‖ ^ 2 := by
      rw [hsub_p, inner_sub_left, real_inner_self_eq_norm_sq]
    have hnonexp : ‖h z₁ - h z₀‖ ^ 2 ≤ ‖z₁ - z₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hh z₁ z₀) 2
    linarith
  have hp₁_expand : ‖p₁‖ ^ 2 = ‖p₀‖ ^ 2 + ‖p₁ - p₀‖ ^ 2 + 2 * ⟪p₁ - p₀, p₀⟫_ℝ := by
    have hadd : p₁ = p₀ + (p₁ - p₀) := by abel
    conv_lhs => rw [hadd, norm_add_sq_real]
    rw [real_inner_comm]
    ring
  have hinner_p₀ :
      2 * ⟪p₁ - p₀, p₀⟫_ℝ =
        β⁻¹ * (2 * ⟪p₁ - p₀, z₁ - z₀⟫_ℝ) - 2 * ⟪p₁ - p₀, e⟫_ℝ := by
    rw [hp₀_eq, inner_sub_right, real_inner_smul_right]
    ring
  have hstep1 :
      ‖p₁‖ ^ 2 ≤ ‖p₀‖ ^ 2 - ((1 - β) / β) * ‖p₁ - p₀‖ ^ 2 - 2 * ⟪p₁ - p₀, e⟫_ℝ := by
    have hmul : β⁻¹ * (2 * ⟪p₁ - p₀, z₁ - z₀⟫_ℝ) ≤ β⁻¹ * (-(‖p₁ - p₀‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hinner_z (inv_nonneg.mpr hβ0.le)
    have hcoeff : 1 - β⁻¹ = -((1 - β) / β) := by
      field_simp [hβ0.ne']
      ring
    linarith [hp₁_expand, hinner_p₀, hmul,
      show ‖p₁ - p₀‖ ^ 2 + β⁻¹ * -(‖p₁ - p₀‖ ^ 2) = -((1 - β) / β) * ‖p₁ - p₀‖ ^ 2 by
        linear_combination ‖p₁ - p₀‖ ^ 2 * hcoeff]
  have hcomp_sq :
      0 ≤ ((1 - β) / β) * ‖(p₁ - p₀) + (β / (1 - β)) • e‖ ^ 2 :=
    mul_nonneg (div_nonneg h1β.le hβ0.le) (sq_nonneg _)
  have hcomp_expand :
      ((1 - β) / β) * ‖(p₁ - p₀) + (β / (1 - β)) • e‖ ^ 2 =
        ((1 - β) / β) * ‖p₁ - p₀‖ ^ 2 + 2 * ⟪p₁ - p₀, e⟫_ℝ + (β / (1 - β)) * ‖e‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hβ0.le h1β.le), mul_pow]
    field_simp [hβ0.ne', h1β.ne']
  have hstep2 : ‖p₁‖ ^ 2 ≤ ‖p₀‖ ^ 2 + (β / (1 - β)) * ‖e‖ ^ 2 := by
    linarith
  have hcoef_le : β / (1 - β) ≤ 2 * β := by
    rw [div_le_iff₀ h1β]
    nlinarith
  calc
    ‖p₁‖ ^ 2 ≤ ‖p₀‖ ^ 2 + (β / (1 - β)) * ‖e‖ ^ 2 := hstep2
    _ ≤ ‖p₀‖ ^ 2 + (2 * β) * ‖e‖ ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)) _
    _ = ‖p₀‖ ^ 2 + 2 * β * ‖e‖ ^ 2 := by ring

end InexactKM

end Papers.arxiv_2501_10806
