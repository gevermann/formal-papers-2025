module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichao Cao, Shangzhi Zeng, Jin Zhang, "A
   Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth
   Approximation", arXiv:2509.26240, https://arxiv.org/abs/2509.26240. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_26240.Algorithm
public import Papers.arxiv_2509_26240.Asymptotic

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Concrete Non-Vacuity Witness and Synthetic Pessimistic Bilevel Optimization Example

Concrete two-dimensional intended-domain witness with non-singleton lower-level solution sets and
complete closed-form analysis of the `n`-dimensional synthetic pessimistic bilevel optimization
(PBO) problem from Cao, Zeng, and Zhang, *A Single-Loop Gradient Algorithm for Pessimistic Bilevel
Optimization via Smooth Approximation* (`arXiv:2509.26240`), proved under standard Lean axioms.

## Main declarations

- `witnessX`, `witnessY`, `witnessLowerObj`, `witnessUpperObj`: Concrete two-dimensional PBO
  instance on `EuclideanSpace ℝ (Fin 2)` simultaneously satisfying all standing assumptions with
  genuinely non-singleton lower-level solution sets `S(x)`.
- `witness_lowerSolSet_eq`, `witness_lowerSolSet_nontrivial`, `isLowerPboObjective_witness`,
  `isUpperPboObjective_witness`, `witness_upperOpt_eq`, `witness_pboValue_eq`,
  `lowerSemicontinuousOn_witness_pboValue`, `bddBelow_witness_pboValue`,
  `witness_smooth_and_asymptotic`, `isSipbaSeq_witness`: Joint verification of all standing
  hypotheses, closed-form `y*(x)` and `φ(x)`, smoothed differentiability, asymptotic convergence,
  and SiPBA trajectory well-posedness.
- `onesVec`, `syntheticX`, `syntheticY`, `syntheticUpperObj`, `syntheticLowerObj`,
  `syntheticUpperOptFormula`, `syntheticOptX`, `syntheticOptY`: The `n`-dimensional synthetic PBO
  benchmark problem and its closed-form solution selector.
- `synthetic_upperOpt_eq`, `synthetic_pboValue_eq`, `synthetic_pboValue_lt_of_ne`,
  `isMinOn_syntheticOptX`, `mem_syntheticX_and_isMinOn_iff`, `existsUnique_synthetic_opt`: Exact
  closed-form lower-level maximizer `y*(x)`, value function `φ_p(x)`, and unique global optimality
  of `(x*, y*) = (e / 2, e / (2 √n))` for `n ≥ 2`.

## Source correspondence

- Standing assumptions and smooth/asymptotic theorems instantiated in Part 1: `neurips_2025.tex`
  Assumptions 1–4, Theorem 2.1, Proposition 2.3, Theorem 2.6, and Algorithm 1.
- Synthetic `n`-dimensional PBO example in Part 2: `neurips_2025.tex` lines 416–425 and
  `appendix.tex` lines 7–15.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_26240

open Set Filter Topology Optimization GameTheory
open scoped InnerProductSpace

/-! ### Part 1: Two-dimensional intended-domain non-vacuity witness -/

section Witness2D

/-- Upper-level feasible set `X = {x ∈ ℝ² | ‖x‖ ≤ 1}` for the concrete two-dimensional witness. -/
noncomputable def witnessX : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
theorem witnessX_def : witnessX = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl
@[simp, grind =] theorem mem_witnessX_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ witnessX ↔ ‖x‖ ≤ 1 := by simp [witnessX_def]

/-- Lower-level feasible set `Y = {y ∈ ℝ² | ‖y‖ ≤ 2}` for the concrete two-dimensional witness. -/
noncomputable def witnessY : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
theorem witnessY_def : witnessY = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := rfl
@[simp, grind =] theorem mem_witnessY_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ witnessY ↔ ‖y‖ ≤ 2 := by simp [witnessY_def]

/-- Lower-level objective `f(x, y) = (1 / 2) (y₀ - x₀)²` on `ℝ² × ℝ²`. -/
noncomputable def witnessLowerObj (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (y 0 - x 0) ^ 2
theorem witnessLowerObj_def (x y : EuclideanSpace ℝ (Fin 2)) :
    witnessLowerObj x y = (1 / 2) * (y 0 - x 0) ^ 2 := rfl

/-- Upper-level objective `F(x, y) = x₀ y₀ + y₁ - (1 / 2) ‖y‖²` on `ℝ² × ℝ²`. -/
noncomputable def witnessUpperObj (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * y 0 + y 1 - (1 / 2) * ‖y‖ ^ 2
theorem witnessUpperObj_def (x y : EuclideanSpace ℝ (Fin 2)) :
    witnessUpperObj x y = x 0 * y 0 + y 1 - (1 / 2) * ‖y‖ ^ 2 := rfl

/-- Compactness of `witnessX`. -/
theorem isCompact_witnessX : IsCompact witnessX :=
  isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
/-- Closedness of `witnessX`. -/
theorem isClosed_witnessX : IsClosed witnessX := Metric.isClosed_closedBall
/-- Nonemptiness of `witnessX`. -/
theorem nonempty_witnessX : witnessX.Nonempty := ⟨0, by simp⟩
/-- Convexity of `witnessX`. -/
theorem convex_witnessX : Convex ℝ witnessX :=
  convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
/-- Closedness of `witnessY`. -/
theorem isClosed_witnessY : IsClosed witnessY := Metric.isClosed_closedBall
/-- Nonemptiness of `witnessY`. -/
theorem nonempty_witnessY : witnessY.Nonempty := ⟨0, by simp⟩
/-- Convexity of `witnessY`. -/
theorem convex_witnessY : Convex ℝ witnessY :=
  convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, real_inner_eq_re_inner, real_inner_eq_re_inner]
  simp [mul_comm]

private lemma coord_zero_sq_le_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ witnessX) :
    (x 0) ^ 2 ≤ 1 := by
  have hnorm : ‖x‖ ≤ 1 := mem_witnessX_iff.mp hx
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  rw [norm_sq_fin2] at hsq
  nlinarith [sq_nonneg (x 1)]

private lemma toLp_pair_mem_witnessY {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ witnessX)
    {t : ℝ} (ht : t ^ 2 ≤ 3) : WithLp.toLp 2 ![x 0, t] ∈ witnessY := by
  rw [mem_witnessY_iff]
  have hx0 := coord_zero_sq_le_one hx
  have hsq : ‖(WithLp.toLp 2 ![x 0, t] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_fin2]; change (x 0) ^ 2 + t ^ 2 ≤ 2 ^ 2; linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, t] : EuclideanSpace ℝ (Fin 2))]

/-- Explicit description of the lower-level solution set `S(x) = {y ∈ Y | y₀ = x₀}` for every
`x ∈ witnessX`. -/
theorem witness_lowerSolSet_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ witnessX) :
    lowerSolSet witnessLowerObj witnessY x = {y ∈ witnessY | y 0 = x 0} := by
  ext y
  simp only [mem_lowerSolSet_iff, mem_ofPred_eq, IsMinOn, IsMinFilter, eventually_principal]
  constructor
  · rintro ⟨hy, hmin⟩
    have hle := hmin (WithLp.toLp 2 ![x 0, 0]) (toLp_pair_mem_witnessY hx (by norm_num))
    change (1 / 2 : ℝ) * (y 0 - x 0) ^ 2 ≤ (1 / 2) * (x 0 - x 0) ^ 2 at hle
    exact ⟨hy, by linarith [sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (y 0 - x 0)))]⟩
  · rintro ⟨hy, hy0⟩
    refine ⟨hy, fun z _ ↦ ?_⟩
    change (1 / 2 : ℝ) * (y 0 - x 0) ^ 2 ≤ (1 / 2) * (z 0 - x 0) ^ 2
    rw [hy0, sub_self]; nlinarith [sq_nonneg (z 0 - x 0)]

/-- Genuine non-singleton lower-level solution set: for every `x ∈ witnessX`, `S(x)` contains at
least two distinct solutions. -/
theorem witness_lowerSolSet_nontrivial {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ witnessX) :
    ∃ y₁ ∈ lowerSolSet witnessLowerObj witnessY x,
      ∃ y₂ ∈ lowerSolSet witnessLowerObj witnessY x, y₁ ≠ y₂ := by
  rw [witness_lowerSolSet_eq hx]
  refine ⟨WithLp.toLp 2 ![x 0, 0], ⟨toLp_pair_mem_witnessY hx (by norm_num), rfl⟩,
    WithLp.toLp 2 ![x 0, 1], ⟨toLp_pair_mem_witnessY hx (by norm_num), rfl⟩, fun h ↦ ?_⟩
  have h1 : (WithLp.toLp 2 ![x 0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 =
      (WithLp.toLp 2 ![x 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun v ↦ v 1) h
  norm_num at h1

private abbrev WitnessProd := WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))

private noncomputable def projFstCLM (i : Fin 2) : WitnessProd →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap)

private noncomputable def projSndCLM (i : Fin 2) : WitnessProd →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap)

@[simp] private lemma projFstCLM_apply (i : Fin 2) (p : WitnessProd) :
    projFstCLM i p = p.fst i := rfl
@[simp] private lemma projSndCLM_apply (i : Fin 2) (p : WitnessProd) :
    projSndCLM i p = p.snd i := rfl

private lemma gradient_uncurryLp_witnessLowerObj (p : WitnessProd) :
    gradient (uncurryLp witnessLowerObj) p =
      WithLp.toLp 2 (WithLp.toLp 2 ![p.fst 0 - p.snd 0, 0],
        WithLp.toLp 2 ![p.snd 0 - p.fst 0, 0]) := by
  set L : WitnessProd →L[ℝ] ℝ := projSndCLM 0 - projFstCLM 0
  set g : WitnessProd :=
    WithLp.toLp 2 (WithLp.toLp 2 ![p.fst 0 - p.snd 0, 0],
      WithLp.toLp 2 ![p.snd 0 - p.fst 0, 0])
  have hfd_sq := ((L.hasFDerivAt (x := p)).mul (L.hasFDerivAt (x := p))).const_mul (1 / 2 : ℝ)
  have hfun_eq : uncurryLp witnessLowerObj = fun q : WitnessProd ↦ (1 / 2 : ℝ) * (L q * L q) := by
    ext q; simp [uncurryLp_apply, witnessLowerObj_def, L, sq]
  have hfd : HasFDerivAt (uncurryLp witnessLowerObj) (innerSL ℝ g) p := by
    rw [hfun_eq]
    refine hfd_sq.congr_fderiv ?_
    ext v
    rw [innerSL_apply_apply, WithLp.prod_inner_apply, inner_fin2, inner_fin2]
    simp only [L, sub_apply, add_apply, smul_apply, projFstCLM_apply, projSndCLM_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * ((p.snd 0 - p.fst 0) * (v.snd 0 - v.fst 0) +
        (p.snd 0 - p.fst 0) * (v.snd 0 - v.fst 0)) =
      ((p.fst 0 - p.snd 0) * v.fst 0 + 0 * v.fst 1) +
        ((p.snd 0 - p.fst 0) * v.snd 0 + 0 * v.snd 1)
    ring
  exact ((Optimization.hasGradientAt_iff_hasFDerivAt_innerSL).mpr hfd).gradient

/-- Standing lower-level PBO assumption (`IsLowerPboObjective`) on the two-dimensional witness with
Lipschitz constant `L_f = 2`. -/
theorem isLowerPboObjective_witness :
    IsLowerPboObjective witnessX witnessY witnessLowerObj 2 where
  L_nonneg := by norm_num
  contDiff := by
    set L : WitnessProd →L[ℝ] ℝ := projSndCLM 0 - projFstCLM 0
    have heq : uncurryLp witnessLowerObj = fun p : WitnessProd ↦ (1 / 2 : ℝ) * (L p * L p) := by
      ext p; simp [uncurryLp_apply, witnessLowerObj_def, L, sq]
    rw [heq]; exact contDiff_const.mul (L.contDiff.mul L.contDiff)
  grad_lip := by
    intro p _ q _
    rw [gradient_uncurryLp_witnessLowerObj p, gradient_uncurryLp_witnessLowerObj q]
    set dx0 : ℝ := p.fst 0 - q.fst 0; set dx1 : ℝ := p.fst 1 - q.fst 1
    set dy0 : ℝ := p.snd 0 - q.snd 0; set dy1 : ℝ := p.snd 1 - q.snd 1
    have hpq_sq : ‖p - q‖ ^ 2 = dx0 ^ 2 + dx1 ^ 2 + dy0 ^ 2 + dy1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_fin2, norm_sq_fin2]
      change dx0 ^ 2 + dx1 ^ 2 + (dy0 ^ 2 + dy1 ^ 2) = _; ring
    set gDiff : WitnessProd :=
      WithLp.toLp 2 (WithLp.toLp 2 ![p.fst 0 - p.snd 0, 0],
        WithLp.toLp 2 ![p.snd 0 - p.fst 0, 0]) -
      WithLp.toLp 2 (WithLp.toLp 2 ![q.fst 0 - q.snd 0, 0],
        WithLp.toLp 2 ![q.snd 0 - q.fst 0, 0])
    have hg_sq : ‖gDiff‖ ^ 2 = 2 * (dx0 - dy0) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_fin2, norm_sq_fin2]
      change ((p.fst 0 - p.snd 0) - (q.fst 0 - q.snd 0)) ^ 2 + ((0 : ℝ) - 0) ^ 2 +
        (((p.snd 0 - p.fst 0) - (q.snd 0 - q.fst 0)) ^ 2 + ((0 : ℝ) - 0) ^ 2) =
        2 * ((p.fst 0 - q.fst 0) - (p.snd 0 - q.snd 0)) ^ 2
      ring
    have hle_sq : ‖gDiff‖ ^ 2 ≤ (2 * ‖p - q‖) ^ 2 := by
      rw [hg_sq, mul_pow, hpq_sq]
      nlinarith [sq_nonneg (dx0 + dy0), sq_nonneg dx1, sq_nonneg dy1]
    nlinarith [norm_nonneg gDiff, norm_nonneg (p - q)]
  convexOn := by
    intro x _
    refine ⟨convex_witnessY, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [witnessLowerObj_def, smul_eq_mul]
    change (1 / 2 : ℝ) * ((a * y₁ 0 + b * y₂ 0) - x 0) ^ 2 ≤
      a * ((1 / 2) * (y₁ 0 - x 0) ^ 2) + b * ((1 / 2) * (y₂ 0 - x 0) ^ 2)
    have hid : a * ((1 / 2) * (y₁ 0 - x 0) ^ 2) + b * ((1 / 2) * (y₂ 0 - x 0) ^ 2) -
        (1 / 2) * ((a * y₁ 0 + b * y₂ 0) - (a + b) * x 0) ^ 2 =
        (1 / 2) * (a * b) * (y₁ 0 - y₂ 0) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; ring
    rw [hab, one_mul] at hid
    nlinarith [mul_nonneg ha hb, sq_nonneg (y₁ 0 - y₂ 0)]
  sol_nonempty := fun x hx ↦ by
    rw [witness_lowerSolSet_eq hx]
    exact ⟨WithLp.toLp 2 ![x 0, 0], toLp_pair_mem_witnessY hx (by norm_num), rfl⟩
  sol_bdd_intersect := fun B hB _ ↦
    ⟨witnessY, Metric.isBounded_closedBall, fun x hxB ↦ by
      have hx : x ∈ witnessX := hB hxB
      refine ⟨WithLp.toLp 2 ![x 0, 0], ?_, toLp_pair_mem_witnessY hx (by norm_num)⟩
      rw [witness_lowerSolSet_eq hx]
      exact ⟨toLp_pair_mem_witnessY hx (by norm_num), rfl⟩⟩

private lemma uncurryLp_witnessUpperObj_eq :
    uncurryLp witnessUpperObj = fun p : WitnessProd ↦
      projFstCLM 0 p * projSndCLM 0 p + projSndCLM 1 p -
        (1 / 2 : ℝ) * (projSndCLM 0 p * projSndCLM 0 p + projSndCLM 1 p * projSndCLM 1 p) := by
  ext p; rw [uncurryLp_apply, witnessUpperObj_def, norm_sq_fin2]; simp [sq]

private lemma gradient_uncurryLp_witnessUpperObj (p : WitnessProd) :
    gradient (uncurryLp witnessUpperObj) p =
      WithLp.toLp 2 (WithLp.toLp 2 ![p.snd 0, 0],
        WithLp.toLp 2 ![p.fst 0 - p.snd 0, 1 - p.snd 1]) := by
  set g : WitnessProd :=
    WithLp.toLp 2 (WithLp.toLp 2 ![p.snd 0, 0],
      WithLp.toLp 2 ![p.fst 0 - p.snd 0, 1 - p.snd 1])
  have hmul := ((projFstCLM 0).hasFDerivAt (x := p)).mul ((projSndCLM 0).hasFDerivAt (x := p))
  have hsq0 := ((projSndCLM 0).hasFDerivAt (x := p)).mul ((projSndCLM 0).hasFDerivAt (x := p))
  have hsq1 := ((projSndCLM 1).hasFDerivAt (x := p)).mul ((projSndCLM 1).hasFDerivAt (x := p))
  have htot := ((hmul.add ((projSndCLM 1).hasFDerivAt (x := p))).sub
    ((hsq0.add hsq1).const_mul (1 / 2 : ℝ)))
  have hfd : HasFDerivAt (uncurryLp witnessUpperObj) (innerSL ℝ g) p := by
    rw [uncurryLp_witnessUpperObj_eq]
    refine htot.congr_fderiv ?_
    ext v
    rw [innerSL_apply_apply, WithLp.prod_inner_apply, inner_fin2, inner_fin2]
    simp only [sub_apply, add_apply, smul_apply, projFstCLM_apply, projSndCLM_apply, smul_eq_mul]
    change (p.fst 0 * v.snd 0 + p.snd 0 * v.fst 0 + v.snd 1) -
      (1 / 2 : ℝ) * ((p.snd 0 * v.snd 0 + p.snd 0 * v.snd 0) +
        (p.snd 1 * v.snd 1 + p.snd 1 * v.snd 1)) =
      (p.snd 0 * v.fst 0 + 0 * v.fst 1) +
        ((p.fst 0 - p.snd 0) * v.snd 0 + (1 - p.snd 1) * v.snd 1)
    ring
  exact ((Optimization.hasGradientAt_iff_hasFDerivAt_innerSL).mpr hfd).gradient

/-- Standing upper-level PBO assumption (`IsUpperPboObjective`) on the two-dimensional witness with
Lipschitz constant `L_F = 2` and strong concavity modulus `μ = 1`. -/
theorem isUpperPboObjective_witness :
    IsUpperPboObjective witnessX witnessY witnessUpperObj 2 1 where
  L_nonneg := by norm_num
  mu_pos := by norm_num
  contDiff := by
    rw [uncurryLp_witnessUpperObj_eq]
    exact (((projFstCLM 0).contDiff.mul (projSndCLM 0).contDiff).add (projSndCLM 1).contDiff).sub
      (contDiff_const.mul (((projSndCLM 0).contDiff.mul (projSndCLM 0).contDiff).add
        ((projSndCLM 1).contDiff.mul (projSndCLM 1).contDiff)))
  grad_lip := by
    intro p _ q _
    rw [gradient_uncurryLp_witnessUpperObj p, gradient_uncurryLp_witnessUpperObj q]
    set dx0 : ℝ := p.fst 0 - q.fst 0; set dx1 : ℝ := p.fst 1 - q.fst 1
    set dy0 : ℝ := p.snd 0 - q.snd 0; set dy1 : ℝ := p.snd 1 - q.snd 1
    have hpq_sq : ‖p - q‖ ^ 2 = dx0 ^ 2 + dx1 ^ 2 + dy0 ^ 2 + dy1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_fin2, norm_sq_fin2]
      change dx0 ^ 2 + dx1 ^ 2 + (dy0 ^ 2 + dy1 ^ 2) = _; ring
    set gDiff : WitnessProd :=
      WithLp.toLp 2 (WithLp.toLp 2 ![p.snd 0, 0],
        WithLp.toLp 2 ![p.fst 0 - p.snd 0, 1 - p.snd 1]) -
      WithLp.toLp 2 (WithLp.toLp 2 ![q.snd 0, 0],
        WithLp.toLp 2 ![q.fst 0 - q.snd 0, 1 - q.snd 1])
    have hg_sq : ‖gDiff‖ ^ 2 = dy0 ^ 2 + (dx0 - dy0) ^ 2 + (-dy1) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_fin2, norm_sq_fin2]
      change (p.snd 0 - q.snd 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 +
        (((p.fst 0 - p.snd 0) - (q.fst 0 - q.snd 0)) ^ 2 +
          ((1 - p.snd 1) - (1 - q.snd 1)) ^ 2) =
        (p.snd 0 - q.snd 0) ^ 2 + ((p.fst 0 - q.fst 0) - (p.snd 0 - q.snd 0)) ^ 2 +
          (-(p.snd 1 - q.snd 1)) ^ 2
      ring
    have hle_sq : ‖gDiff‖ ^ 2 ≤ (2 * ‖p - q‖) ^ 2 := by
      rw [hg_sq, mul_pow, hpq_sq]
      nlinarith [sq_nonneg (dx0 + dy0), sq_nonneg dx0, sq_nonneg dx1, sq_nonneg dy0, sq_nonneg dy1]
    nlinarith [norm_nonneg gDiff, norm_nonneg (p - q)]
  strongConcave := by
    intro x _
    rw [strongConcaveOn_iff_convex]
    refine ⟨convex_witnessY, fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩
    simp only [witnessUpperObj_def, smul_eq_mul]
    have h1 : x 0 * (a • y₁ + b • y₂) 0 + (a • y₁ + b • y₂) 1 - (1 / 2) * ‖a • y₁ + b • y₂‖ ^ 2 +
        1 / 2 * ‖a • y₁ + b • y₂‖ ^ 2 =
        a * (x 0 * y₁ 0 + y₁ 1 - (1 / 2) * ‖y₁‖ ^ 2 + 1 / 2 * ‖y₁‖ ^ 2) +
          b * (x 0 * y₂ 0 + y₂ 1 - (1 / 2) * ‖y₂‖ ^ 2 + 1 / 2 * ‖y₂‖ ^ 2) := by
      change x 0 * (a * y₁ 0 + b * y₂ 0) + (a * y₁ 1 + b * y₂ 1) -
          (1 / 2) * ‖a • y₁ + b • y₂‖ ^ 2 + 1 / 2 * ‖a • y₁ + b • y₂‖ ^ 2 = _
      ring
    linarith

/-- Closed-form upper-level lower-solution selector `y*(x) = (x₀, 1)` for `x ∈ witnessX`. -/
theorem witness_upperOpt_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ witnessX) :
    upperOpt witnessUpperObj witnessLowerObj witnessY x = WithLp.toLp 2 ![x 0, 1] := by
  symm
  refine eq_upperOpt_of_isMaxOn isClosed_witnessY isUpperPboObjective_witness
    isLowerPboObjective_witness hx ?_ ?_
  · rw [witness_lowerSolSet_eq hx]; exact ⟨toLp_pair_mem_witnessY hx (by norm_num), rfl⟩
  · intro y hy
    rw [witness_lowerSolSet_eq hx] at hy
    change witnessUpperObj x y ≤ witnessUpperObj x (WithLp.toLp 2 ![x 0, 1])
    rw [witnessUpperObj_def, witnessUpperObj_def, norm_sq_fin2, norm_sq_fin2, hy.2]
    change x 0 * x 0 + y 1 - (1 / 2) * ((x 0) ^ 2 + (y 1) ^ 2) ≤
      x 0 * x 0 + 1 - (1 / 2) * ((x 0) ^ 2 + 1 ^ 2)
    nlinarith [sq_nonneg (y 1 - 1)]

/-- Closed-form pessimistic value function `φ(x) = (1 / 2) x₀² + 1 / 2` for `x ∈ witnessX`. -/
theorem witness_pboValue_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ witnessX) :
    pboValue witnessUpperObj witnessLowerObj witnessY x = (1 / 2) * (x 0) ^ 2 + 1 / 2 := by
  rw [pboValue_eq_eval_upperOpt isClosed_witnessY isUpperPboObjective_witness
      isLowerPboObjective_witness hx, witness_upperOpt_eq hx, witnessUpperObj_def, norm_sq_fin2]
  change x 0 * x 0 + 1 - (1 / 2) * ((x 0) ^ 2 + 1 ^ 2) = (1 / 2) * (x 0) ^ 2 + 1 / 2
  ring

/-- Lower semicontinuity of `pboValue` on `witnessX`. -/
theorem lowerSemicontinuousOn_witness_pboValue :
    LowerSemicontinuousOn (pboValue witnessUpperObj witnessLowerObj witnessY) witnessX := by
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + 1 / 2)
      witnessX :=
    ((continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2)).add
      continuous_const).continuousOn
  exact (hcont.congr fun x hx ↦ witness_pboValue_eq hx).lowerSemicontinuousOn

/-- Boundedness below of `pboValue` on `witnessX`. -/
theorem bddBelow_witness_pboValue :
    BddBelow ((pboValue witnessUpperObj witnessLowerObj witnessY) '' witnessX) := by
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; rw [witness_pboValue_eq hx]; nlinarith [sq_nonneg (x 0)]

/-- Exact minimum value `inf_{x ∈ witnessX} φ(x) = 1 / 2`, attained at `0`. -/
theorem sInf_witness_pboValue :
    sInf ((pboValue witnessUpperObj witnessLowerObj witnessY) '' witnessX) = 1 / 2 := by
  apply le_antisymm
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessX := by simp
    calc sInf ((pboValue witnessUpperObj witnessLowerObj witnessY) '' witnessX)
        ≤ pboValue witnessUpperObj witnessLowerObj witnessY 0 :=
          csInf_le bddBelow_witness_pboValue ⟨0, h0, rfl⟩
      _ = 1 / 2 := by
          rw [witness_pboValue_eq h0]; change (1 / 2 : ℝ) * 0 ^ 2 + 1 / 2 = 1 / 2; norm_num
  · refine le_csInf (nonempty_witnessX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; rw [witness_pboValue_eq hx]; nlinarith [sq_nonneg (x 0)]

/-- Concrete unconditional instantiation of smooth differentiability, optimal-value convergence, and
saddle-point trajectory convergence on `(witnessX, witnessY, witnessUpperObj, witnessLowerObj)`
along `ρ_k = k + 1` and `σ_k = 1 / (k + 1)`. -/
theorem witness_smooth_and_asymptotic :
    (∀ ρ > 0, ∀ σ > 0, ∀ x ∈ witnessX,
      HasFDerivWithinAt (smoothPhi witnessUpperObj witnessLowerObj witnessY ρ σ)
        (innerSL ℝ (gradSmoothPhi witnessUpperObj witnessLowerObj witnessY ρ σ x))
        witnessX x) ∧
    Tendsto (fun k : ℕ ↦ sInf ((smoothPhi witnessUpperObj witnessLowerObj witnessY
        ((k : ℝ) + 1) (1 / ((k : ℝ) + 1))) '' witnessX)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun k : ℕ ↦ yStar witnessUpperObj witnessLowerObj witnessY
        ((k : ℝ) + 1) (1 / ((k : ℝ) + 1)) 0) atTop
      (𝓝 (WithLp.toLp 2 ![0, 1])) ∧
    Tendsto (fun k : ℕ ↦ zStar witnessUpperObj witnessLowerObj witnessY
        ((k : ℝ) + 1) (1 / ((k : ℝ) + 1)) 0) atTop
      (𝓝 (WithLp.toLp 2 ![0, 1])) := by
  have hσ_pos : ∀ k : ℕ, 0 < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by positivity
  have hρ_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hσ_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessX := by simp
  have hopt0 : upperOpt witnessUpperObj witnessLowerObj witnessY 0 = WithLp.toLp 2 ![0, 1] := by
    rw [witness_upperOpt_eq h0_mem]; ext i; fin_cases i <;> simp
  have hyz := tendsto_yStar_zStar_upperOpt isClosed_witnessY convex_witnessY
    isUpperPboObjective_witness isLowerPboObjective_witness hσ_pos hρ_lim hσ_lim
    lowerSemicontinuousOn_witness_pboValue (fun _ ↦ h0_mem) h0_mem tendsto_const_nhds
  rw [hopt0] at hyz
  refine ⟨fun ρ hρ σ hσ x hx ↦ hasFDerivWithinAt_smoothPhi convex_witnessX isClosed_witnessY
      convex_witnessY isUpperPboObjective_witness isLowerPboObjective_witness hρ hσ hx,
    ?_, hyz.1, hyz.2⟩
  rw [← sInf_witness_pboValue]
  exact tendsto_sInf_smoothPhi isClosed_witnessY convex_witnessY isUpperPboObjective_witness
    isLowerPboObjective_witness hσ_pos hρ_lim hσ_lim nonempty_witnessX bddBelow_witness_pboValue
    (Or.inl isCompact_witnessX.isBounded)

/-- Concrete SiPBA trajectory well-posedness and domain invariance starting from `(0, 0, 0)` on the
two-dimensional witness problem. -/
theorem isSipbaSeq_witness (α β ρ σ : ℕ → ℝ) :
    IsSipbaSeq witnessX witnessY witnessUpperObj witnessLowerObj α β ρ σ
      (sipbaX witnessX witnessY witnessUpperObj witnessLowerObj α β ρ σ 0 0 0)
      (sipbaY witnessX witnessY witnessUpperObj witnessLowerObj α β ρ σ 0 0 0)
      (sipbaZ witnessX witnessY witnessUpperObj witnessLowerObj α β ρ σ 0 0 0) ∧
    ∀ k : ℕ,
      sipbaX witnessX witnessY witnessUpperObj witnessLowerObj α β ρ σ 0 0 0 k ∈ witnessX ∧
      sipbaY witnessX witnessY witnessUpperObj witnessLowerObj α β ρ σ 0 0 0 k ∈ witnessY ∧
      sipbaZ witnessX witnessY witnessUpperObj witnessLowerObj α β ρ σ 0 0 0 k ∈ witnessY := by
  have hseq := isSipbaSeq_sipbaSeq (X := witnessX) (Y := witnessY)
    witnessUpperObj witnessLowerObj α β ρ σ (x₀ := 0) (y₀ := 0) (z₀ := 0)
    (by simp) (by simp) (by simp)
  exact ⟨hseq, mem_of_isSipbaSeq isClosed_witnessX convex_witnessX isClosed_witnessY
    convex_witnessY hseq⟩

end Witness2D

/-! ### Part 2: `n`-dimensional synthetic PBO benchmark problem and closed-form solution -/

section SyntheticExample

/-- The all-ones vector `e = (1, …, 1)` in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := rfl
@[simp] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

/-- Squared Euclidean norm `‖e‖² = n` of the all-ones vector. -/
theorem norm_onesVec_sq (n : ℕ) : ‖onesVec n‖ ^ 2 = (n : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]; simp

/-- Euclidean norm `‖e‖ = √n` of the all-ones vector. -/
theorem norm_onesVec (n : ℕ) : ‖onesVec n‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_onesVec_sq]

/-- Inner product `⟪e, y⟫ = ∑ i, y_i` with the all-ones vector on the left. -/
theorem inner_onesVec_left (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪onesVec n, y⟫_ℝ = ∑ i : Fin n, y i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Upper-level box constraint set `X = [1/10, 10]^n` of the synthetic PBO problem. -/
def syntheticX (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (1 / 10 : ℝ) ≤ x i ∧ x i ≤ 10}
theorem syntheticX_def (n : ℕ) :
    syntheticX n = {x | ∀ i : Fin n, (1 / 10 : ℝ) ≤ x i ∧ x i ≤ 10} := rfl
@[simp, grind =] theorem mem_syntheticX_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ syntheticX n ↔ ∀ i : Fin n, (1 / 10 : ℝ) ≤ x i ∧ x i ≤ 10 := Iff.rfl

/-- Lower-level orthant constraint set `Y = [1 / (2 √n), ∞)^n` of the synthetic PBO problem. -/
noncomputable def syntheticY (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i : Fin n, 1 / (2 * Real.sqrt n) ≤ y i}
theorem syntheticY_def (n : ℕ) :
    syntheticY n = {y | ∀ i : Fin n, 1 / (2 * Real.sqrt n) ≤ y i} := rfl
@[simp, grind =] theorem mem_syntheticY_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ syntheticY n ↔ ∀ i : Fin n, 1 / (2 * Real.sqrt n) ≤ y i := Iff.rfl

/-- Upper-level objective `(1 / n) ‖x - e‖² - ‖y - e‖²` of the synthetic PBO problem. -/
noncomputable def syntheticUpperObj (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (n : ℝ)) * ‖x - onesVec n‖ ^ 2 - ‖y - onesVec n‖ ^ 2
theorem syntheticUpperObj_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    syntheticUpperObj n x y = (1 / (n : ℝ)) * ‖x - onesVec n‖ ^ 2 - ‖y - onesVec n‖ ^ 2 := rfl

/-- Lower-level objective `(⟪e, y⟫ - ‖x‖)²` of the synthetic PBO problem. -/
noncomputable def syntheticLowerObj (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⟪onesVec n, y⟫_ℝ - ‖x‖) ^ 2
theorem syntheticLowerObj_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    syntheticLowerObj n x y = (⟪onesVec n, y⟫_ℝ - ‖x‖) ^ 2 := rfl

/-- Piecewise closed-form formula for the pessimistic lower-level selector `y*(x)`:
`(‖x‖ / n) e` when `‖x‖ > √n / 2`, and `(1 / (2 √n)) e` when `‖x‖ ≤ √n / 2`. -/
noncomputable def syntheticUpperOptFormula (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if Real.sqrt n / 2 < ‖x‖ then (‖x‖ / (n : ℝ)) • onesVec n
  else (1 / (2 * Real.sqrt n)) • onesVec n
theorem syntheticUpperOptFormula_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    syntheticUpperOptFormula n x =
      if Real.sqrt n / 2 < ‖x‖ then (‖x‖ / (n : ℝ)) • onesVec n
      else (1 / (2 * Real.sqrt n)) • onesVec n := rfl

/-- Closed-form global optimal upper-level solution `x* = (1 / 2) e`. -/
noncomputable def syntheticOptX (n : ℕ) : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • onesVec n
theorem syntheticOptX_def (n : ℕ) : syntheticOptX n = (1 / 2 : ℝ) • onesVec n := rfl

/-- Closed-form global optimal lower-level response `y* = (1 / (2 √n)) e`. -/
noncomputable def syntheticOptY (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (1 / (2 * Real.sqrt n)) • onesVec n
theorem syntheticOptY_def (n : ℕ) :
    syntheticOptY n = (1 / (2 * Real.sqrt n)) • onesVec n := rfl

/-- Closedness of `syntheticX n`. -/
theorem isClosed_syntheticX (n : ℕ) : IsClosed (syntheticX n) := by
  have heq : syntheticX n = ⋂ i : Fin n,
      {x : EuclideanSpace ℝ (Fin n) | (1 / 10 : ℝ) ≤ x i} ∩
        {x : EuclideanSpace ℝ (Fin n) | x i ≤ 10} := by ext x; simp [syntheticX_def]
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
      (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)

/-- Compactness of `syntheticX n`. -/
theorem isCompact_syntheticX (n : ℕ) : IsCompact (syntheticX n) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (10 * Real.sqrt n)).of_isClosed_subset
    (isClosed_syntheticX n) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (10 * Real.sqrt n) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖x i‖ ^ 2 ≤ (10 : ℝ) ^ 2 := fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx i]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _ : Fin n, (10 : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = 10 ^ 2 * (n : ℝ) := by simp [mul_comm]
  have hr : 0 ≤ 10 * Real.sqrt n := by positivity
  nlinarith [norm_nonneg x]

/-- Convexity of `syntheticX n`. -/
theorem convex_syntheticX (n : ℕ) : Convex ℝ (syntheticX n) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i; have hyi := hy i
  change (1 / 10 : ℝ) ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 10
  constructor <;> nlinarith

/-- Closedness of `syntheticY n`. -/
theorem isClosed_syntheticY (n : ℕ) : IsClosed (syntheticY n) := by
  have heq : syntheticY n =
      ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | 1 / (2 * Real.sqrt n) ≤ y i} := by
    ext y; simp [syntheticY_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous

/-- Convexity of `syntheticY n`. -/
theorem convex_syntheticY (n : ℕ) : Convex ℝ (syntheticY n) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i; have hyi := hy i
  change 1 / (2 * Real.sqrt n) ≤ a * x i + b * y i
  have hc : a * (1 / (2 * Real.sqrt n)) + b * (1 / (2 * Real.sqrt n)) =
      1 / (2 * Real.sqrt n) := by rw [← add_mul, hab, one_mul]
  nlinarith

private lemma nat_mul_inv_two_sqrt {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (1 / (2 * Real.sqrt n)) = Real.sqrt n / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  calc (n : ℝ) * (1 / (2 * Real.sqrt n))
      = (Real.sqrt n * Real.sqrt n) * (1 / (2 * Real.sqrt n)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
    _ = Real.sqrt n / 2 := by field_simp

private lemma inner_onesVec_ge_of_mem_syntheticY {n : ℕ} (hn : 0 < n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ syntheticY n) :
    Real.sqrt n / 2 ≤ ⟪onesVec n, y⟫_ℝ := by
  rw [inner_onesVec_left, ← nat_mul_inv_two_sqrt hn]
  calc (n : ℝ) * (1 / (2 * Real.sqrt n))
      = ∑ _ : Fin n, (1 / (2 * Real.sqrt n)) := by simp
    _ ≤ ∑ i : Fin n, y i := Finset.sum_le_sum fun i _ ↦ hy i

private lemma eq_syntheticOptY_of_inner_le {n : ℕ} (hn : 0 < n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ syntheticY n)
    (hle : ⟪onesVec n, y⟫_ℝ ≤ Real.sqrt n / 2) :
    y = syntheticOptY n := by
  rw [inner_onesVec_left, ← nat_mul_inv_two_sqrt hn] at hle
  have hsum_eq : ∑ _ : Fin n, (1 / (2 * Real.sqrt n)) = ∑ i : Fin n, y i := by
    have h1 : (n : ℝ) * (1 / (2 * Real.sqrt n)) = ∑ _ : Fin n, (1 / (2 * Real.sqrt n)) := by simp
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hy i]
  have hall := (Finset.sum_eq_sum_iff_of_le (f := fun _ : Fin n ↦ 1 / (2 * Real.sqrt n))
    (g := fun i : Fin n ↦ y i) (fun i _ ↦ hy i)).mp hsum_eq
  ext i; rw [syntheticOptY_def]; simpa using (hall i (Finset.mem_univ i)).symm

private lemma synthetic_max_unique_aux {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    syntheticUpperOptFormula n x ∈ lowerSolSet (syntheticLowerObj n) (syntheticY n) x ∧
    IsMaxOn (syntheticUpperObj n x) (lowerSolSet (syntheticLowerObj n) (syntheticY n) x)
      (syntheticUpperOptFormula n x) ∧
    ∀ y ∈ lowerSolSet (syntheticLowerObj n) (syntheticY n) x,
      IsMaxOn (syntheticUpperObj n x) (lowerSolSet (syntheticLowerObj n) (syntheticY n) x) y →
        y = syntheticUpperOptFormula n x := by
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  by_cases hgt : Real.sqrt n / 2 < ‖x‖
  · set y₀ : EuclideanSpace ℝ (Fin n) := (‖x‖ / (n : ℝ)) • onesVec n
    have hform : syntheticUpperOptFormula n x = y₀ := by
      rw [syntheticUpperOptFormula_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hgt).elim]
    rw [hform]
    have hy₀_mem : y₀ ∈ syntheticY n := fun i ↦ by
      change 1 / (2 * Real.sqrt n) ≤ (‖x‖ / (n : ℝ)) * 1; rw [mul_one]
      have hdiv : (Real.sqrt n / 2) / (n : ℝ) = 1 / (2 * Real.sqrt n) := by
        rw [← nat_mul_inv_two_sqrt hn_pos_nat, mul_div_cancel_left₀ _ hn_ne]
      rw [← hdiv]; exact div_le_div_of_nonneg_right hgt.le hn_pos.le
    have hy₀_inner : ⟪onesVec n, y₀⟫_ℝ = ‖x‖ := by
      rw [inner_onesVec_left]
      change ∑ _ : Fin n, (‖x‖ / (n : ℝ)) * 1 = ‖x‖
      simp [div_eq_mul_inv, mul_comm, hn_ne]
    have hy₀_zero : syntheticLowerObj n x y₀ = 0 := by
      rw [syntheticLowerObj_def, hy₀_inner, sub_self, sq, mul_zero]
    have hy₀_sol : y₀ ∈ lowerSolSet (syntheticLowerObj n) (syntheticY n) x := by
      refine ⟨hy₀_mem, fun z _ ↦ ?_⟩
      change syntheticLowerObj n x y₀ ≤ syntheticLowerObj n x z
      rw [hy₀_zero, syntheticLowerObj_def]; exact sq_nonneg _
    have hstrict : ∀ y ∈ lowerSolSet (syntheticLowerObj n) (syntheticY n) x,
        ‖y - onesVec n‖ ^ 2 = ‖y - y₀‖ ^ 2 + ‖y₀ - onesVec n‖ ^ 2 := by
      intro y hy
      have hle0 : syntheticLowerObj n x y ≤ 0 := hy₀_zero ▸ hy.2 hy₀_mem
      rw [syntheticLowerObj_def] at hle0
      have hy_inner : ⟪onesVec n, y⟫_ℝ = ‖x‖ := by
        linarith [sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))]
      have horth : ⟪y - y₀, y₀ - onesVec n⟫_ℝ = 0 := by
        have hdiff : y₀ - onesVec n = (‖x‖ / (n : ℝ) - 1) • onesVec n := by
          dsimp only [y₀]; module
        rw [hdiff, real_inner_smul_right, real_inner_comm, inner_sub_right, hy_inner, hy₀_inner,
          sub_self, mul_zero]
      have hsplit : y - onesVec n = (y - y₀) + (y₀ - onesVec n) := by abel
      rw [hsplit, norm_add_sq_real, horth]; ring
    have hy₀_max : IsMaxOn (syntheticUpperObj n x)
        (lowerSolSet (syntheticLowerObj n) (syntheticY n) x) y₀ := by
      intro y hy
      change syntheticUpperObj n x y ≤ syntheticUpperObj n x y₀
      rw [syntheticUpperObj_def, syntheticUpperObj_def, hstrict y hy]
      nlinarith [sq_nonneg ‖y - y₀‖]
    refine ⟨hy₀_sol, hy₀_max, fun y hy hmax ↦ ?_⟩
    have hge : syntheticUpperObj n x y₀ ≤ syntheticUpperObj n x y := hmax hy₀_sol
    rw [syntheticUpperObj_def, syntheticUpperObj_def, hstrict y hy] at hge
    have heq0 : ‖y - y₀‖ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp heq0)
  · have hle : ‖x‖ ≤ Real.sqrt n / 2 := not_lt.mp hgt
    have hform : syntheticUpperOptFormula n x = syntheticOptY n := by
      rw [syntheticUpperOptFormula_def, ite_eq_right_iff.mpr fun hlt ↦ (hgt hlt).elim,
        syntheticOptY_def]
    rw [hform]
    have hy₀_mem : syntheticOptY n ∈ syntheticY n := fun i ↦ by simp [syntheticOptY_def]
    have hy₀_inner : ⟪onesVec n, syntheticOptY n⟫_ℝ = Real.sqrt n / 2 := by
      rw [syntheticOptY_def, inner_onesVec_left]
      calc ∑ i : Fin n, ((1 / (2 * Real.sqrt n)) • onesVec n) i
          = ∑ _ : Fin n, (1 / (2 * Real.sqrt n)) := by simp
        _ = (n : ℝ) * (1 / (2 * Real.sqrt n)) := by simp
        _ = Real.sqrt n / 2 := nat_mul_inv_two_sqrt hn_pos_nat
    have hy₀_sol : syntheticOptY n ∈ lowerSolSet (syntheticLowerObj n) (syntheticY n) x := by
      refine ⟨hy₀_mem, fun z hz ↦ ?_⟩
      change syntheticLowerObj n x (syntheticOptY n) ≤ syntheticLowerObj n x z
      rw [syntheticLowerObj_def, syntheticLowerObj_def, hy₀_inner]
      have hz_ge := inner_onesVec_ge_of_mem_syntheticY hn_pos_nat hz
      nlinarith
    have hsol_singleton : ∀ y ∈ lowerSolSet (syntheticLowerObj n) (syntheticY n) x,
        y = syntheticOptY n := by
      intro y hy
      have hmin_le : syntheticLowerObj n x y ≤ syntheticLowerObj n x (syntheticOptY n) :=
        hy.2 hy₀_mem
      rw [syntheticLowerObj_def, syntheticLowerObj_def, hy₀_inner] at hmin_le
      have hy_ge := inner_onesVec_ge_of_mem_syntheticY hn_pos_nat hy.1
      exact eq_syntheticOptY_of_inner_le hn_pos_nat hy.1 (by nlinarith)
    refine ⟨hy₀_sol, ?_, fun y hy _ ↦ hsol_singleton y hy⟩
    intro y hy
    change syntheticUpperObj n x y ≤ syntheticUpperObj n x (syntheticOptY n)
    rw [hsol_singleton y hy]

/-- Membership of `syntheticUpperOptFormula n x` in `lowerSolSet` and upper-level optimality on
`lowerSolSet` for `n ≥ 2`. -/
theorem syntheticUpperOptFormula_mem_and_isMaxOn {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    syntheticUpperOptFormula n x ∈ lowerSolSet (syntheticLowerObj n) (syntheticY n) x ∧
    IsMaxOn (syntheticUpperObj n x) (lowerSolSet (syntheticLowerObj n) (syntheticY n) x)
      (syntheticUpperOptFormula n x) :=
  ⟨(synthetic_max_unique_aux hn x).1, (synthetic_max_unique_aux hn x).2.1⟩

/-- Closed-form identity `upperOpt = syntheticUpperOptFormula` for the synthetic PBO problem when
`n ≥ 2`. -/
theorem synthetic_upperOpt_eq {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    upperOpt (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) x =
      syntheticUpperOptFormula n x := by
  obtain ⟨hmem, hmax, huniq⟩ := synthetic_max_unique_aux hn x
  have hex : ∃ y, y ∈ lowerSolSet (syntheticLowerObj n) (syntheticY n) x ∧
      IsMaxOn (syntheticUpperObj n x) (lowerSolSet (syntheticLowerObj n) (syntheticY n) x) y :=
    ⟨syntheticUpperOptFormula n x, hmem, hmax⟩
  rw [upperOpt_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact huniq hex.choose hex.choose_spec.1 hex.choose_spec.2

/-- Closed-form pessimistic value function
`φ_p(x) = (1 / n) ‖x - e‖² - ‖y*(x) - e‖²` for the synthetic PBO problem when `n ≥ 2`. -/
theorem synthetic_pboValue_eq {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) x =
      (1 / (n : ℝ)) * ‖x - onesVec n‖ ^ 2 - ‖syntheticUpperOptFormula n x - onesVec n‖ ^ 2 := by
  obtain ⟨hmem, hmax⟩ := syntheticUpperOptFormula_mem_and_isMaxOn hn x
  rw [pboValue_def, Optimization.sSup_image_eq_of_isMaxOn hmem hmax, syntheticUpperObj_def]

/-- Feasibility `syntheticOptX n ∈ syntheticX n` of `x* = (1 / 2) e`. -/
theorem syntheticOptX_mem_syntheticX (n : ℕ) : syntheticOptX n ∈ syntheticX n := fun i ↦ by
  change (1 / 10 : ℝ) ≤ (1 / 2 : ℝ) * 1 ∧ (1 / 2 : ℝ) * 1 ≤ 10; norm_num

/-- Norm `‖x*‖ = √n / 2` of `syntheticOptX n`. -/
theorem norm_syntheticOptX (n : ℕ) : ‖syntheticOptX n‖ = Real.sqrt n / 2 := by
  have hnn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [syntheticOptX_def, norm_smul, norm_onesVec, Real.norm_of_nonneg hnn]; ring

/-- At `x* = (1 / 2) e`, the upper-level lower-solution selector equals `y* = (1 / (2 √n)) e`
for `n ≥ 2`. -/
theorem synthetic_upperOpt_optX {n : ℕ} (hn : 2 ≤ n) :
    upperOpt (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) (syntheticOptX n) =
      syntheticOptY n := by
  rw [synthetic_upperOpt_eq hn, syntheticUpperOptFormula_def, norm_syntheticOptX,
    ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl _ hlt).elim, syntheticOptY_def]

/-- Exact optimal value `φ_p(x*) = √n - n` of the synthetic PBO problem at `x* = (1 / 2) e`
for `n ≥ 2`. -/
theorem synthetic_pboValue_optX {n : ℕ} (hn : 2 ≤ n) :
    pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) (syntheticOptX n) =
      Real.sqrt n - (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set s := Real.sqrt n
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hform : syntheticUpperOptFormula n (syntheticOptX n) = syntheticOptY n := by
    rw [← synthetic_upperOpt_eq hn, synthetic_upperOpt_optX hn]
  rw [synthetic_pboValue_eq hn, hform]
  have hx_diff : syntheticOptX n - onesVec n = (-1 / 2 : ℝ) • onesVec n := by
    rw [syntheticOptX_def]; module
  have hx_sq : ‖syntheticOptX n - onesVec n‖ ^ 2 = (n : ℝ) / 4 := by
    rw [hx_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_onesVec_sq]; ring
  have hy_diff : syntheticOptY n - onesVec n = (1 / (2 * s) - 1) • onesVec n := by
    rw [syntheticOptY_def]; module
  have hy_sq : ‖syntheticOptY n - onesVec n‖ ^ 2 = (1 / 2 - s) ^ 2 := by
    rw [hy_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_onesVec_sq, ← hs_sq, ← mul_pow]
    congr 1; field_simp
  rw [hx_sq, hy_sq]
  have h1 : (1 / (n : ℝ)) * ((n : ℝ) / 4) = 1 / 4 := by field_simp
  have h2 : (1 / 2 - s) ^ 2 = 1 / 4 - s + s ^ 2 := by ring
  rw [h1, h2, hs_sq]; ring

/-- Strict global optimality `φ_p(x*) < φ_p(x)` for every `x ≠ x*` when `n ≥ 2`. -/
theorem synthetic_pboValue_lt_of_ne {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hne : x ≠ syntheticOptX n) :
    pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) (syntheticOptX n) <
      pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set s := Real.sqrt n
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hs_gt_one : 1 < s := by
    have h2 : (1 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one h2
  by_cases hgt : s / 2 < ‖x‖
  · set r := ‖x‖
    have hform : syntheticUpperOptFormula n x = (r / (n : ℝ)) • onesVec n := by
      rw [syntheticUpperOptFormula_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hgt).elim]
    rw [synthetic_pboValue_optX hn, synthetic_pboValue_eq hn, hform]
    have hy_diff : (r / (n : ℝ)) • onesVec n - onesVec n = (r / (n : ℝ) - 1) • onesVec n := by
      module
    have hy_sq :
        ‖(r / (n : ℝ)) • onesVec n - onesVec n‖ ^ 2 = (1 / (n : ℝ)) * (r - (n : ℝ)) ^ 2 := by
      rw [hy_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_onesVec_sq]; field_simp
    have hcs : ⟪x, onesVec n⟫_ℝ ≤ r * s := by
      simpa only [r, norm_onesVec] using real_inner_le_norm x (onesVec n)
    have hx_sq : (r - s) ^ 2 ≤ ‖x - onesVec n‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_onesVec_sq, ← hs_sq]; dsimp only [r]; nlinarith
    rw [hy_sq]
    have hdiff_ge : (1 / (n : ℝ)) * ((r - s) ^ 2 - (r - (n : ℝ)) ^ 2) ≤
        (1 / (n : ℝ)) * ‖x - onesVec n‖ ^ 2 - (1 / (n : ℝ)) * (r - (n : ℝ)) ^ 2 := by
      have hpos_inv : 0 ≤ 1 / (n : ℝ) := by positivity
      nlinarith
    have hid : ((r - s) ^ 2 - (r - s ^ 2) ^ 2) - s ^ 2 * (s - s ^ 2) =
        2 * s * (s - 1) * (r - s / 2) := by ring
    have hnum_pos : 0 < ((r - s) ^ 2 - (r - (n : ℝ)) ^ 2) - (n : ℝ) * (s - (n : ℝ)) := by
      rw [← hs_sq, hid]
      have h1 : 0 < s - 1 := sub_pos.mpr hs_gt_one
      have h2 : 0 < r - s / 2 := sub_pos.mpr hgt
      positivity
    have hdiv_gt : s - (n : ℝ) < (1 / (n : ℝ)) * ((r - s) ^ 2 - (r - (n : ℝ)) ^ 2) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hn_pos]; linarith
    exact hdiv_gt.trans_le hdiff_ge
  · have hle : ‖x‖ ≤ s / 2 := not_lt.mp hgt
    have hform : syntheticUpperOptFormula n x = syntheticOptY n := by
      rw [syntheticUpperOptFormula_def, ite_eq_right_iff.mpr fun hlt ↦ (hgt hlt).elim,
        syntheticOptY_def]
    have hform_opt : syntheticUpperOptFormula n (syntheticOptX n) = syntheticOptY n := by
      rw [← synthetic_upperOpt_eq hn, synthetic_upperOpt_optX hn]
    rw [synthetic_pboValue_eq hn, synthetic_pboValue_eq hn, hform, hform_opt]
    have hx_opt_diff : syntheticOptX n - onesVec n = (-1 / 2 : ℝ) • onesVec n := by
      rw [syntheticOptX_def]; module
    have hx_opt_sq : ‖syntheticOptX n - onesVec n‖ ^ 2 = (n : ℝ) / 4 := by
      rw [hx_opt_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_onesVec_sq]; ring
    have hnn : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hmagic : ‖x - onesVec n‖ ^ 2 - (n : ℝ) / 4 =
        2 * ‖x - syntheticOptX n‖ ^ 2 + ((n : ℝ) / 4 - ‖x‖ ^ 2) := by
      rw [norm_sub_sq_real, syntheticOptX_def, norm_sub_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_of_nonneg hnn, mul_pow, norm_onesVec_sq]
      ring
    have hnorm_sq_le : ‖x‖ ^ 2 ≤ (n : ℝ) / 4 := by
      have h1 : ‖x‖ ^ 2 ≤ (s / 2) ^ 2 := by nlinarith [norm_nonneg x]
      rw [div_pow, hs_sq] at h1; linarith
    have hpos_sub : 0 < ‖x - syntheticOptX n‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hgt_sq : ‖syntheticOptX n - onesVec n‖ ^ 2 < ‖x - onesVec n‖ ^ 2 := by
      rw [hx_opt_sq]; linarith
    linarith [mul_lt_mul_of_pos_left hgt_sq (one_div_pos.mpr hn_pos)]

/-- Global lower bound `φ_p(x*) ≤ φ_p(x)` for `n ≥ 2`. -/
theorem synthetic_pboValue_le {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) (syntheticOptX n) ≤
      pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) x := by
  by_cases h : x = syntheticOptX n
  · rw [h]
  · exact (synthetic_pboValue_lt_of_ne hn h).le

/-- Uniqueness characterization `φ_p(x) = φ_p(x*) ↔ x = x*` for `n ≥ 2`. -/
theorem synthetic_pboValue_eq_iff {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) x =
      pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n) (syntheticOptX n) ↔
      x = syntheticOptX n := by
  constructor
  · intro heq; by_contra hne; linarith [synthetic_pboValue_lt_of_ne hn hne]
  · rintro rfl; rfl

/-- Global optimality `IsMinOn` of `x* = (1 / 2) e` on `syntheticX n` for `n ≥ 2`. -/
theorem isMinOn_syntheticOptX {n : ℕ} (hn : 2 ≤ n) :
    IsMinOn (pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n))
      (syntheticX n) (syntheticOptX n) :=
  fun x _ ↦ synthetic_pboValue_le hn x

/-- Exact characterization of constrained global minimizers of the synthetic PBO problem on
`syntheticX n` for `n ≥ 2`: `x ∈ syntheticX n` minimizes `φ_p` on `syntheticX n` if and only if
`x = (1 / 2) e`. -/
theorem mem_syntheticX_and_isMinOn_iff {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ syntheticX n ∧
      IsMinOn (pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n))
        (syntheticX n) x ↔
      x = syntheticOptX n := by
  constructor
  · rintro ⟨_, hmin⟩
    have hle := hmin (syntheticOptX_mem_syntheticX n)
    exact (synthetic_pboValue_eq_iff hn x).mp (le_antisymm hle (synthetic_pboValue_le hn x))
  · rintro rfl; exact ⟨syntheticOptX_mem_syntheticX n, isMinOn_syntheticOptX hn⟩

/-- Existence and uniqueness of the global optimal solution `x* = (1 / 2) e` of the synthetic PBO
problem on `syntheticX n` for `n ≥ 2`. -/
theorem existsUnique_synthetic_opt {n : ℕ} (hn : 2 ≤ n) :
    ∃! x, x ∈ syntheticX n ∧
      IsMinOn (pboValue (syntheticUpperObj n) (syntheticLowerObj n) (syntheticY n))
        (syntheticX n) x := by
  refine ⟨syntheticOptX n, ⟨syntheticOptX_mem_syntheticX n, isMinOn_syntheticOptX hn⟩, ?_⟩
  intro x hx; exact (mem_syntheticX_and_isMinOn_iff hn).mp hx

end SyntheticExample

end Papers.arxiv_2509_26240
