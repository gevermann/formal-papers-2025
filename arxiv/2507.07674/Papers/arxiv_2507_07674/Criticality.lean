module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.SteepestDescent

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.StrictTangent
import TauCeti.Analysis.Convex.Strong

/-!
# Multi-Objective Pareto Criticality, Efficiency, and Gordan's Alternative (`arxiv-2507.07674`)

This module formalizes the Section 2 multi-objective optimality and criticality theory from
Barsha Shaw and Md Abu Talhamainuddin Ansary, *An Adaptive Order Caputo Fractional Gradient Descent
Method for Multi-objective Optimization Problems* (`arXiv:2507.07674v1`):

- **Directional-derivative Pareto criticality**: equivalence of
  `Multiobjective.IsParetoCritical J xStar` with the directional-derivative maximum inequality
  `∀ d, 0 ≤ sup' j, fderiv ℝ (fun y ↦ J y j) xStar d`.
- **Gordan's theorem of the alternative**: characterization of
  `(0 : E) ∈ convexHull ℝ (Set.range g)` via `∀ d, ∃ j, 0 ≤ ⟪g j, d⟫` and its minimax form on
  real inner product spaces.
- **Necessary and sufficient efficiency conditions**: necessity of the directional-derivative
  maximum inequality for unconstrained weak Pareto efficiency, sufficiency of `IsParetoCritical`
  for weak Pareto efficiency under `ConvexOn`, sufficiency for Pareto efficiency under
  `StrictConvexOn`, and a concrete `EuclideanSpace ℝ (Fin 2)` benchmark.

## Main declarations

- `Papers.arxiv_2507_07674.isParetoCritical_iff_forall_exists_fderiv_nonneg`,
  `Papers.arxiv_2507_07674.isParetoCritical_iff_forall_sup'_fderiv_nonneg`,
  `Papers.arxiv_2507_07674.zero_mem_convexHull_range_iff_forall_exists_inner_nonneg`,
  `Papers.arxiv_2507_07674.zero_mem_convexHull_range_iff_forall_sup'_inner_nonneg`.
- `Papers.arxiv_2507_07674.sup'_fderiv_nonneg_of_isWeaklyEfficient`,
  `Papers.arxiv_2507_07674.isWeaklyEfficient_univ_of_isParetoCritical_of_convexOn`,
  `Papers.arxiv_2507_07674.isEfficient_univ_of_isParetoCritical_of_strictConvexOn`.
- `Papers.arxiv_2507_07674.strictConvex_quad_efficient_benchmark`.

## Source correspondence

Anchored to `AOCFGD.tex` (Section 2, `\label{sec2}`,
`\label{crit1}`, lines 71–81):

- Directional-derivative criticality and Gordan's alternative:
  `isParetoCritical_iff_forall_exists_fderiv_nonneg`,
  `isParetoCritical_iff_forall_sup'_fderiv_nonneg`,
  `zero_mem_convexHull_range_iff_forall_exists_inner_nonneg`,
  `zero_mem_convexHull_range_iff_forall_sup'_inner_nonneg`.
- Necessity for weak efficiency and sufficiency under convexity / strict convexity:
  `sup'_fderiv_nonneg_of_isWeaklyEfficient`,
  `isWeaklyEfficient_univ_of_isParetoCritical_of_convexOn`,
  `isEfficient_univ_of_isParetoCritical_of_strictConvexOn`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Multiobjective
open scoped RealInnerProductSpace

/-! ### Private algebraic and convex-analytic helpers -/

private lemma exists_pos_of_nonneg_sum_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) : ∃ j₀, 0 < w j₀ := by
  by_contra hall
  push Not at hall
  have h0 : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hw_nn j)
  linarith

private lemma sum_mul_neg_of_forall_neg {ι : Type*} [Fintype ι] {w a : ι → ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (ha : ∀ j, a j < 0) :
    ∑ j, w j * a j < 0 := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_nonneg_sum_eq_one hw_nn hw_sum
  have hlt : ∑ j, w j * a j < ∑ _j : ι, (0 : ℝ) :=
    Finset.sum_lt_sum (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nn j) (ha j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_neg_of_pos_of_neg hj₀ (ha j₀)⟩
  simpa using hlt

private lemma fderiv_sub_le_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ) {xStar : E}
    (hdiff : DifferentiableAt ℝ φ xStar) (x : E) :
    fderiv ℝ φ xStar (x - xStar) ≤ φ x - φ xStar := by
  have hsc : StrongConvexOn Set.univ 0 φ := strongConvexOn_zero.mpr hconv
  have hle := hsc.add_add_le_of_hasFDerivWithinAt (Set.mem_univ xStar) (Set.mem_univ x)
    hdiff.hasFDerivAt.hasFDerivWithinAt
  linarith

private lemma fderiv_lt_sub_of_strictConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hstrict : StrictConvexOn ℝ Set.univ φ) {xStar x : E}
    (hdiff : DifferentiableAt ℝ φ xStar) (hne : x ≠ xStar) :
    fderiv ℝ φ xStar (x - xStar) < φ x - φ xStar :=
  hstrict.fderiv_lt_sub_of_mem_closure isOpen_univ
    (by rw [closure_univ]; exact hstrict.convexOn)
    (Set.mem_univ xStar) (by rw [closure_univ]; exact Set.mem_univ x) hne.symm hdiff

/-! ### Section 2: Criticality, Gordan's alternative, and convex optimality -/

section CriticalityAndAlternative

section NormedNonempty

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Nonempty ι]

/-- Equivalence between Pareto criticality `IsParetoCritical J xStar` and the directional-derivative
alternative `∀ d, ∃ j, 0 ≤ fderiv ℝ (fun y ↦ J y j) xStar d`. -/
theorem isParetoCritical_iff_forall_exists_fderiv_nonneg {J : E → ι → ℝ} {xStar : E} :
    IsParetoCritical J xStar ↔ ∀ d : E, ∃ j : ι, 0 ≤ fderiv ℝ (fun y ↦ J y j) xStar d := by
  constructor
  · intro hcrit d
    obtain ⟨w, hw_nn, hw_sum, hw0⟩ := isParetoCritical_iff.mp hcrit
    by_contra hall
    push Not at hall
    have hneg := sum_mul_neg_of_forall_neg hw_nn hw_sum hall
    have hzero : ∑ j, w j * fderiv ℝ (fun y ↦ J y j) xStar d = 0 := by
      have hcongr := DFunLike.congr_fun hw0 d
      simpa only [sum_apply, smul_apply, zero_apply, smul_eq_mul] using hcongr
    linarith
  · intro hfor
    have hno : ¬ ∃ d ∈ (Set.univ : Set E), ∀ j, fderiv ℝ (fun y ↦ J y j) xStar d < 0 := by
      rintro ⟨d, -, hd⟩
      obtain ⟨j, hj⟩ := hfor d
      exact not_lt_of_ge hj (hd j)
    have hconv : ∀ j, ConvexOn ℝ (Set.univ : Set E)
        (fun d ↦ fderiv ℝ (fun y ↦ J y j) xStar d) := fun j ↦
      ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
        simp only [map_add, map_smul, smul_eq_mul, le_rfl]⟩
    obtain ⟨w, hw_nn, hw_sum, hnonneg⟩ :=
      exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt convex_univ hconv hno
    refine isParetoCritical_iff.mpr ⟨w, hw_nn, hw_sum, ?_⟩
    ext d
    simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul]
    have hpos : 0 ≤ ∑ j, w j * fderiv ℝ (fun y ↦ J y j) xStar d := hnonneg d (Set.mem_univ d)
    have hneg : 0 ≤ ∑ j, w j * fderiv ℝ (fun y ↦ J y j) xStar (-d) :=
      hnonneg (-d) (Set.mem_univ (-d))
    simp only [map_neg, mul_neg, Finset.sum_neg_distrib] at hneg
    linarith

/-- Equivalence between Pareto criticality `IsParetoCritical J xStar` and the minimax
directional-derivative condition
`∀ d, 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ fderiv ℝ (fun y ↦ J y j) xStar d`. -/
theorem isParetoCritical_iff_forall_sup'_fderiv_nonneg {J : E → ι → ℝ} {xStar : E} :
    IsParetoCritical J xStar ↔
      ∀ d : E,
        0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ fderiv ℝ (fun y ↦ J y j) xStar d := by
  rw [isParetoCritical_iff_forall_exists_fderiv_nonneg]
  refine forall_congr' fun d ↦ ?_
  simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and]

/-- Necessary first-order condition for unconstrained weak Pareto efficiency: every weakly
efficient point at which each coordinate is Fréchet differentiable satisfies
`0 ≤ sup' j, fderiv ℝ (fun y ↦ J y j) xStar d` for every `d : E`. -/
theorem sup'_fderiv_nonneg_of_isWeaklyEfficient {J : E → ι → ℝ} {xStar : E}
    (hW : IsWeaklyEfficient Set.univ J xStar)
    (hdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ J y j) xStar) :
    ∀ d : E,
      0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ fderiv ℝ (fun y ↦ J y j) xStar d :=
  isParetoCritical_iff_forall_sup'_fderiv_nonneg.mp (hW.isParetoCritical hdiff)

end NormedNonempty

section InnerGordan

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gordan's theorem of the alternative** on real inner product spaces: `0` lies in the convex
hull of `{g j | j : ι}` if and only if for every direction `d : E` there exists `j : ι` with
`0 ≤ ⟪g j, d⟫`. -/
theorem zero_mem_convexHull_range_iff_forall_exists_inner_nonneg [Finite ι] {g : ι → E} :
    (0 : E) ∈ convexHull ℝ (Set.range g) ↔ ∀ d : E, ∃ j : ι, 0 ≤ ⟪g j, d⟫ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · constructor
    · intro h0
      have hr : Set.range g = ∅ := Set.range_eq_empty g
      rw [hr, convexHull_empty] at h0
      exact False.elim h0
    · intro hfor
      obtain ⟨j, _⟩ := hfor 0
      exact False.elim (hEmpty.false j)
  · let _ := Fintype.ofFinite ι
    constructor
    · intro h0 d
      obtain ⟨α, hα_nn, hα_sum, hsum⟩ := mem_convexHull_range_iff_simplex.mp h0
      by_contra hall
      push Not at hall
      have hneg := sum_mul_neg_of_forall_neg hα_nn hα_sum hall
      have hzero : ∑ j, α j * ⟪g j, d⟫ = 0 := by
        calc
          ∑ j, α j * ⟪g j, d⟫
              = ∑ j, ⟪α j • g j, d⟫ :=
                Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left (g j) d (α j)).symm
          _ = ⟪∑ j, α j • g j, d⟫ := (sum_inner Finset.univ (fun j ↦ α j • g j) d).symm
          _ = ⟪(0 : E), d⟫ := by rw [← hsum]
          _ = 0 := inner_zero_left d
      linarith
    · intro hfor
      by_contra hnot
      have hne : steepestDescentDir g ≠ 0 :=
        fun h0 ↦ hnot ((steepestDescentDir_eq_zero_iff g).mp h0)
      have hsq : 0 < ‖steepestDescentDir g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      obtain ⟨j, hj⟩ := hfor (steepestDescentDir g)
      have hle := inner_le_neg_norm_sq_steepestDescentDir g j
      linarith

/-- Minimax form of Gordan's theorem of the alternative on real inner product spaces:
`(0 : E) ∈ convexHull ℝ (Set.range g)` if and only if
`∀ d, 0 ≤ sup' j, ⟪g j, d⟫`. -/
theorem zero_mem_convexHull_range_iff_forall_sup'_inner_nonneg [Fintype ι] [Nonempty ι]
    {g : ι → E} :
    (0 : E) ∈ convexHull ℝ (Set.range g) ↔
      ∀ d : E, 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪g j, d⟫ := by
  rw [zero_mem_convexHull_range_iff_forall_exists_inner_nonneg]
  refine forall_congr' fun d ↦ ?_
  simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and]

end InnerGordan

section ConvexSufficiency

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Sufficiency of Pareto criticality for unconstrained weak Pareto efficiency under convexity:
if `xStar` is Pareto critical for `J`, each coordinate `J · j` is Fréchet differentiable at
`xStar`, and each coordinate `J · j` is convex on `Set.univ`, then `xStar` is weakly Pareto
efficient on `Set.univ`. -/
theorem isWeaklyEfficient_univ_of_isParetoCritical_of_convexOn {J : E → ι → ℝ} {xStar : E}
    (hcrit : IsParetoCritical J xStar)
    (hdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ J y j) xStar)
    (hconv : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ J y j)) :
    IsWeaklyEfficient Set.univ J xStar := by
  obtain ⟨w, hw_nn, hw_sum, hw0⟩ := isParetoCritical_iff.mp hcrit
  refine isWeaklyEfficient_univ_iff.mpr fun x hdom ↦ ?_
  have hlt : ∀ j, J x j - J xStar j < 0 := fun j ↦ sub_neg.mpr (hdom j)
  have hsum_neg : ∑ j, w j * (J x j - J xStar j) < 0 :=
    sum_mul_neg_of_forall_neg hw_nn hw_sum hlt
  have htan : ∑ j, w j * fderiv ℝ (fun y ↦ J y j) xStar (x - xStar) ≤
      ∑ j, w j * (J x j - J xStar j) :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (fderiv_sub_le_of_convexOn (hconv j) (hdiff j) x) (hw_nn j)
  have hzero : ∑ j, w j * fderiv ℝ (fun y ↦ J y j) xStar (x - xStar) = 0 := by
    have hcongr := DFunLike.congr_fun hw0 (x - xStar)
    simpa only [sum_apply, smul_apply, zero_apply, smul_eq_mul] using hcongr
  linarith

/-- Sufficiency of Pareto criticality for unconstrained Pareto efficiency under strict convexity:
if `xStar` is Pareto critical for `J`, each coordinate `J · j` is Fréchet differentiable at
`xStar`, and each coordinate `J · j` is strictly convex on `Set.univ`, then `xStar` is Pareto
efficient on `Set.univ`. -/
theorem isEfficient_univ_of_isParetoCritical_of_strictConvexOn {J : E → ι → ℝ} {xStar : E}
    (hcrit : IsParetoCritical J xStar)
    (hdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ J y j) xStar)
    (hstrict : ∀ j, StrictConvexOn ℝ Set.univ (fun y ↦ J y j)) :
    IsEfficient Set.univ J xStar := by
  obtain ⟨w, hw_nn, hw_sum, hw0⟩ := isParetoCritical_iff.mp hcrit
  refine isEfficient_univ_iff.mpr fun x hlt ↦ ?_
  have hne : x ≠ xStar := fun h ↦ hlt.ne (congrArg J h)
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_nonneg_sum_eq_one hw_nn hw_sum
  have htan : ∑ j, w j * fderiv ℝ (fun y ↦ J y j) xStar (x - xStar) <
      ∑ j, w j * (J x j - J xStar j) := by
    refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
      (fderiv_lt_sub_of_strictConvexOn (hstrict j) (hdiff j) hne).le (hw_nn j))
      ⟨j₀, Finset.mem_univ j₀,
        mul_lt_mul_of_pos_left (fderiv_lt_sub_of_strictConvexOn (hstrict j₀) (hdiff j₀) hne) hj₀⟩
  have hzero : ∑ j, w j * fderiv ℝ (fun y ↦ J y j) xStar (x - xStar) = 0 := by
    have hcongr := DFunLike.congr_fun hw0 (x - xStar)
    simpa only [sum_apply, smul_apply, zero_apply, smul_eq_mul] using hcongr
  have hsum_nonpos : ∑ j, w j * (J x j - J xStar j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nn j) (sub_nonpos.mpr (hlt.le j))
  linarith

end ConvexSufficiency

end CriticalityAndAlternative

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` efficiency benchmark -/

section EfficiencyBenchmark

private lemma strictConvexOn_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) : StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x - c‖ ^ 2) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x - c‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
    have heq : (fun x : E ↦ ‖x - c‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2) =
        fun x : E ↦ -2 * ⟪x, c⟫ + ‖c‖ ^ 2 := by
      ext x
      rw [norm_sub_sq_real]
      ring
    rw [heq]
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    have hconst : ‖c‖ ^ 2 = a * ‖c‖ ^ 2 + b * ‖c‖ ^ 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hsc : StrongConvexOn Set.univ 2 (fun x : E ↦ ‖x - c‖ ^ 2) :=
    strongConvexOn_iff_convex.mpr hconv
  exact hsc.strictConvexOn zero_lt_two

private lemma hasFDerivAt_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c x₀ : E) :
    HasFDerivAt (fun x : E ↦ ‖x - c‖ ^ 2) (2 • innerSL ℝ (x₀ - c)) x₀ := by
  have hsub : HasFDerivAt (fun x : E ↦ x - c) (ContinuousLinearMap.id ℝ E) x₀ :=
    (hasFDerivAt_id x₀).sub_const c
  have hcomp := (hasStrictFDerivAt_norm_sq (x₀ - c)).hasFDerivAt.comp x₀ hsub
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp

/-- Concrete non-degenerate `EuclideanSpace ℝ (Fin 2)` benchmark for
`isEfficient_univ_of_isParetoCritical_of_strictConvexOn`: opposing strictly convex quadratics
`‖x - (-1, 0)‖ ^ 2` and `‖x - (1, 0)‖ ^ 2` have nonzero opposite gradients at `0`, making `0`
Pareto critical and hence globally Pareto efficient on `Set.univ`. -/
theorem strictConvex_quad_efficient_benchmark :
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let J : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x ↦ ![‖x - a‖ ^ 2, ‖x - b‖ ^ 2]
    IsParetoCritical J 0 ∧ IsEfficient Set.univ J 0 := by
  intro a b J
  have hstrict : ∀ j : Fin 2, StrictConvexOn ℝ Set.univ (fun y ↦ J y j) := by
    intro j
    fin_cases j
    · exact strictConvexOn_norm_sub_sq a
    · exact strictConvexOn_norm_sub_sq b
  have hdiff0 : HasFDerivAt (fun y ↦ J y 0) (2 • innerSL ℝ (0 - a)) 0 :=
    hasFDerivAt_norm_sub_sq a 0
  have hdiff1 : HasFDerivAt (fun y ↦ J y 1) (2 • innerSL ℝ (0 - b)) 0 :=
    hasFDerivAt_norm_sub_sq b 0
  have hdiff : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ J y j) 0 := by
    intro j
    fin_cases j
    · exact hdiff0.differentiableAt
    · exact hdiff1.differentiableAt
  have hcrit : IsParetoCritical J 0 := by
    refine isParetoCritical_iff.mpr ⟨![1 / 2, 1 / 2],
      fun j ↦ by fin_cases j <;> norm_num,
      by rw [Fin.sum_univ_two]; norm_num, ?_⟩
    ext v
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
      zero_apply, hdiff0.fderiv, hdiff1.fderiv, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply,
      zero_sub]
    have hinner : ⟪-a, v⟫ + ⟪-b, v⟫ = 0 := by
      rw [← inner_add_left]
      have hab : -a + -b = 0 := by
        ext k
        fin_cases k <;> simp [a, b]
      rw [hab, inner_zero_left]
    linarith
  exact ⟨hcrit, isEfficient_univ_of_isParetoCritical_of_strictConvexOn hcrit hdiff hstrict⟩

end EfficiencyBenchmark

end Papers.arxiv_2507_07674
