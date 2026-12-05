module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi
   Ma, "A Surrogate Value Function Formulation for Bilevel Optimization", arXiv:2510.16818 (v1),
   https://arxiv.org/abs/2510.16818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2510_16818.Stationarity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Lower-Level Value Function Regularity and Clarke Subdifferential Characterizations

Lower-level NLP embeddings, constraint qualifications (`HasLowerMFCQ`, `HasLowerLICQ`,
`HasJointLowerAbadieCQ`), solution inner semicontinuity, uniform feasible-set boundedness,
parametric feasible perturbation bounds, Clarke subdifferential inclusions/identities for `V(x)`,
a counterexample for the fixed-subscript typo in Proposition 2.1(ii), and singleton-multiplier
regularity for "A Surrogate Value Function Formulation for Bilevel Optimization" (Xu, Dai, Liu, and
Ma, `arXiv:2510.16818v1`), formalized under standard Lean axioms.

## Main declarations
- `BilevelProgram.toLowerNLP`, `BilevelProgram.toLowerNLP_isFeasible_iff`,
  `BilevelProgram.toLowerNLP_feasibleSet`, `BilevelProgram.toLowerNLP_activeSet`,
  `BilevelProgram.toLowerNLP_isKKTPoint_iff`, `BilevelProgram.toJointLowerNLP`,
  `BilevelProgram.toJointLowerNLP_isFeasible_iff`, `BilevelProgram.toJointLowerNLP_activeSet`,
  `BilevelProgram.HasLowerMFCQ`, `BilevelProgram.hasLowerMFCQ_iff_exists_neg`,
  `BilevelProgram.HasLowerLICQ`, `BilevelProgram.HasLowerLICQ.hasLowerMFCQ`,
  `BilevelProgram.HasJointLowerAbadieCQ`, `BilevelProgram.HasLowerMFCQ.hasJointLowerAbadieCQ`,
  `BilevelProgram.IsInnerSemicontinuousAt`, `BilevelProgram.IsUniformlyBoundedAround`.
- `BilevelProgram.exists_strict_feasible_curve_of_hasLowerMFCQ`,
  `BilevelProgram.isLocallyLipschitzAt_and_clarkeSubdiff_subset_of_innerSemicontinuous`,
  `BilevelProgram.isLocallyLipschitzAt_and_clarkeSubdiff_subset_of_uniformlyBounded`,
  `prop2_1_ii_fixed_subscript_counterexample`, `BilevelProgram.convex_epigraphSet_lowerValueEReal`,
  `BilevelProgram.convex_epigraphSet_and_subdifferential_eq_of_jointQuasiconvex_abadie`,
  `BilevelProgram.convexOn_and_clarkeSubdiffVec_eq_of_jointQuasiconvex_abadie`,
  `BilevelProgram.clarkeSubdiffVec_lowerValue_eq_singleton_of_unique_multiplier`.

## Source correspondence & errata
- Section 2.1 (`\label{partialV}`, Proposition 2.1(i)–(iii)) and Section 3.2 (`\label{optvp}`,
  Theorem 3.6(ii) bridge) of `SPALapproxVP-251019.tex`.
- In Proposition 2.1(ii) (`SPALapproxVP-251019.tex`, line 724, `arXiv:2510.16818v1`), the display
  writes `\partial^c V(x^*) \subseteq co \bigcup_{y \in S(x^*)} W_{y^*}(x^*)` with a fixed
  subscript `y^*` instead of `W_y(x^*)`; see `prop2_1_ii_fixed_subscript_counterexample`.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise NNReal

namespace Papers.arxiv_2510_16818
private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private lemma fderiv_neg_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (z : E) : fderiv ℝ (fun p ↦ -φ p) z = -fderiv ℝ φ z := fderiv_fun_neg
private lemma add_smul_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (z₀ z : E) (t : ℝ) :
    z₀ + t • (z - z₀) = (1 - t) • z₀ + t • z := by rw [sub_smul, one_smul, smul_sub]; abel
private lemma continuous_grad₁_of_contDiff {d l : ℕ} {φ : Vec d × Vec l → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (fun p : Vec d × Vec l ↦ grad₁ φ p.1 p.2) := by
  have heq : (fun p : Vec d × Vec l ↦ grad₁ φ p.1 p.2) = fun p ↦ (EuclideanSpace.equiv
      (Fin d) ℝ).symm fun r ↦ fderiv ℝ φ p (EuclideanSpace.single r 1, 0) := by
    ext p r; simpa [EuclideanSpace.inner_single_right] using
      (fderiv_prod_eq_inner_grad (hφ.differentiable one_ne_zero p)
        (EuclideanSpace.single r (1 : ℝ)) 0).symm
  rw [heq]; exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp <| continuous_pi fun r ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1, 0)).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
private lemma continuous_grad₂_of_contDiff {d l : ℕ} {φ : Vec d × Vec l → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (fun p : Vec d × Vec l ↦ grad₂ φ p.1 p.2) := by
  have heq : (fun p : Vec d × Vec l ↦ grad₂ φ p.1 p.2) = fun p ↦ (EuclideanSpace.equiv
      (Fin l) ℝ).symm fun r ↦ fderiv ℝ φ p (0, EuclideanSpace.single r 1) := by
    ext p r; simpa [EuclideanSpace.inner_single_right] using
      (fderiv_prod_eq_inner_grad (hφ.differentiable one_ne_zero p)
        0 (EuclideanSpace.single r (1 : ℝ))).symm
  rw [heq]; exact (EuclideanSpace.equiv (Fin l) ℝ).symm.continuous.comp <| continuous_pi fun r ↦
    (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single r 1)).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
private lemma mvt_segment_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {z₀ z₁ : E} {B : ℝ}
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ φ (z₀ + s • (z₁ - z₀)) (z₁ - z₀) ≤ B) :
    φ z₁ - φ z₀ ≤ B := by
  let γ : ℝ → E := fun s ↦ z₀ + s • (z₁ - z₀)
  have hψ : ∀ s : ℝ, HasDerivAt (fun t ↦ φ (γ t)) (fderiv ℝ φ (γ s) (z₁ - z₀)) s := fun s ↦
    (hφ.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (by
      simpa [γ] using ((hasDerivAt_id s).smul_const (z₁ - z₀)).const_add z₀)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ φ (γ t)) _ zero_lt_one
    (fun s _ ↦ (hψ s).continuousAt.continuousWithinAt) (fun s _ ↦ hψ s)
  rw [sub_zero, div_one] at hc_eq
  rw [← show γ 1 = z₁ by simp [γ], ← show γ 0 = z₀ by simp [γ], ← hc_eq]
  exact hB c (Ioo_subset_Icc_self hc)
private lemma tendsto_ball_shrink_zero {d : ℕ} {xStar : Vec d} {xSeq : ℕ → Vec d}
    (hx : ∀ k : ℕ, xSeq k ∈ Metric.ball xStar ((k : ℝ) + 1)⁻¹) :
    Tendsto xSeq atTop (𝓝 xStar) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ (Metric.mem_ball.1 (hx k)).trans_le ?_⟩
  have h2 : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  exact h2.trans (by simpa [one_div] using hN.le)
private lemma localLipschitzAt_of_one_sided_bound {d : ℕ} {f : Vec d → ℝ} {xStar : Vec d}
    {V : Set (Vec d)} {M : ℝ} (hV : V ∈ 𝓝 xStar) (hM : 0 ≤ M)
    (hone : ∀ a ∈ V, ∀ b ∈ V, f b - f a ≤ M * ‖b - a‖) :
    VariationalAnalysis.IsLocallyLipschitzAt f xStar :=
  ⟨M, hM, V, hV, fun x hx z hz ↦ abs_sub_le_iff.2
    ⟨hone z hz x hx, by simpa only [norm_sub_rev] using hone x hx z hz⟩⟩

namespace BilevelProgram
variable {d l m : ℕ}
private lemma lowerSolSet_subset_feasibleSet (P : BilevelProgram d l m) (x : Vec d) :
    P.lowerSolSet x ⊆ P.lowerFeasibleSet x :=
  fun y hy ↦ (P.mem_lowerFeasibleSet_iff x y).2 ((P.mem_lowerSolSet_iff x y).1 hy).1
private lemma lowerSolSet_isLowerFeasible {P : BilevelProgram d l m} {x : Vec d} {y : Vec l}
    (hy : y ∈ P.lowerSolSet x) : P.IsLowerFeasible x y := ((P.mem_lowerSolSet_iff x y).1 hy).1

/-! ### Canonical `Optimization.NonlinearProgram` Embeddings and Constraint Qualifications -/
/-- Canonical `Optimization.NonlinearProgram` representation of `(P_x)`. -/
def toLowerNLP (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin l)) (Fin 0) (Fin m) where
  obj y := P.lowerObj (x, y); eqCon := Fin.elim0; ineqCon i y := -P.lowerCon i (x, y)
@[simp, grind =] theorem toLowerNLP_obj (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : (P.toLowerNLP x).obj y = P.lowerObj (x, y) := rfl
@[simp, grind =] theorem toLowerNLP_eqCon (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin 0) : (P.toLowerNLP x).eqCon i = i.elim0 := rfl
@[simp, grind =] theorem toLowerNLP_ineqCon (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) (y : EuclideanSpace ℝ (Fin l)) :
    (P.toLowerNLP x).ineqCon i y = -P.lowerCon i (x, y) := rfl
private lemma toLowerNLP_gradient_ineqCon (P : BilevelProgram d l m) (x : Vec d) (i : Fin m)
    (y : Vec l) : gradient ((P.toLowerNLP x).ineqCon i) y = -P.lowerConGradY i x y := by
  rw [lowerConGradY_def, grad₂_def]
  change (InnerProductSpace.toDual ℝ (Vec l)).symm (fderiv ℝ (fun y' ↦ -P.lowerCon i (x, y')) y) = _
  rw [fderiv_fun_neg, map_neg]; rfl
/-- Feasibility of `y` in `P.toLowerNLP x` coincides with `P.IsLowerFeasible x y`. -/
theorem toLowerNLP_isFeasible_iff (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : (P.toLowerNLP x).IsFeasible y ↔ P.IsLowerFeasible x y := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isLowerFeasible_def]
  exact ⟨fun ⟨_, h⟩ i ↦ neg_nonneg.1 (h i), fun h ↦ ⟨fun i ↦ i.elim0, fun i ↦ neg_nonneg.2 (h i)⟩⟩
/-- Feasible set of `P.toLowerNLP x` equals `P.lowerFeasibleSet x`. -/
@[simp, grind =] theorem toLowerNLP_feasibleSet (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) : (P.toLowerNLP x).feasibleSet = P.lowerFeasibleSet x := by
  ext y; rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, toLowerNLP_isFeasible_iff,
    mem_lowerFeasibleSet_iff]
/-- Active inequality set of `P.toLowerNLP x` at `y` equals `(P.activeSet x y : Set (Fin m))`. -/
@[simp, grind =] theorem toLowerNLP_activeSet (P : BilevelProgram d l m)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    (P.toLowerNLP x).activeSet y = (P.activeSet x y : Set (Fin m)) := by
  ext i; rw [Optimization.NonlinearProgram.mem_activeSet_iff, toLowerNLP_ineqCon, neg_eq_zero,
    Finset.mem_coe, mem_activeSet_iff]
/-- KKT optimality for `P.toLowerNLP x` coincides with `P.IsLowerKKTPair x y s`. -/
theorem toLowerNLP_isKKTPoint_iff (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) (μ : Fin 0 → ℝ) (s : EuclideanSpace ℝ (Fin m)) :
    (P.toLowerNLP x).IsKKTPoint y μ (fun i ↦ s i) ↔ P.IsLowerKKTPair x y s := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient, toLowerNLP_isFeasible_iff,
    isLowerKKTPair_iff, show gradient (P.toLowerNLP x).obj y - (∑ i : Fin 0, μ i • gradient
      ((P.toLowerNLP x).eqCon i) y) - (∑ j : Fin m, s j • gradient
      ((P.toLowerNLP x).ineqCon j) y) = P.kktMapY x y s by
      change P.lowerGradY x y - _ - _ = _
      rw [Fintype.sum_empty, sub_zero, kktMapY_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg (P.lowerGradY x y + ·) (Finset.sum_congr rfl fun i _ ↦ by
        rw [P.toLowerNLP_gradient_ineqCon x i y, smul_neg, neg_neg])]
  exact ⟨fun ⟨hf, hs, hc, hk⟩ ↦ ⟨hf, hk, hs, fun i ↦ by
      have hi := hc i; rw [toLowerNLP_ineqCon, mul_neg, neg_eq_zero] at hi; exact hi⟩,
    fun ⟨hf, hk, hs, hc⟩ ↦ ⟨hf, hs, fun i ↦ by
      rw [toLowerNLP_ineqCon, mul_neg, hc i, neg_zero], hk⟩⟩
/-- Joint `Optimization.NonlinearProgram` over `(x, y) ∈ ℝ^d × ℝ^l`. -/
def toJointLowerNLP (P : BilevelProgram d l m) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))
      (Fin 0) (Fin m) where
  obj := P.lowerObj; eqCon := Fin.elim0; ineqCon i p := -P.lowerCon i p
@[simp, grind =] theorem toJointLowerNLP_obj (P : BilevelProgram d l m)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) :
    P.toJointLowerNLP.obj p = P.lowerObj p := rfl
@[simp, grind =] theorem toJointLowerNLP_eqCon (P : BilevelProgram d l m) (i : Fin 0) :
    P.toJointLowerNLP.eqCon i = i.elim0 := rfl
@[simp, grind =] theorem toJointLowerNLP_ineqCon (P : BilevelProgram d l m) (i : Fin m)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) :
    P.toJointLowerNLP.ineqCon i p = -P.lowerCon i p := rfl
/-- Feasibility of `p` in `P.toJointLowerNLP` coincides with `p.2 ∈ P.lowerFeasibleSet p.1`. -/
theorem toJointLowerNLP_isFeasible_iff (P : BilevelProgram d l m)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) :
    P.toJointLowerNLP.IsFeasible p ↔ p.2 ∈ P.lowerFeasibleSet p.1 := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, mem_lowerFeasibleSet_iff, isLowerFeasible_def]
  exact ⟨fun ⟨_, h⟩ i ↦ neg_nonneg.1 (h i), fun h ↦ ⟨fun i ↦ i.elim0, fun i ↦ neg_nonneg.2 (h i)⟩⟩
/-- Active set of `P.toJointLowerNLP` at `p` equals `(P.activeSet p.1 p.2 : Set (Fin m))`. -/
@[simp, grind =] theorem toJointLowerNLP_activeSet (P : BilevelProgram d l m)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) :
    P.toJointLowerNLP.activeSet p = (P.activeSet p.1 p.2 : Set (Fin m)) := by
  ext i; rw [Optimization.NonlinearProgram.mem_activeSet_iff, toJointLowerNLP_ineqCon, neg_eq_zero,
    Finset.mem_coe, mem_activeSet_iff]
/-- Mangasarian–Fromovitz constraint qualification (MFCQ) for `(P_x)` at `y`. -/
def HasLowerMFCQ (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Prop := (P.toLowerNLP x).HasMFCQ y
theorem hasLowerMFCQ_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.HasLowerMFCQ x y ↔ (P.toLowerNLP x).HasMFCQ y := Iff.rfl
/-- Strict inner-product characterization of `HasLowerMFCQ`. -/
theorem hasLowerMFCQ_iff_exists_neg (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.HasLowerMFCQ x y ↔ ∃ dy : EuclideanSpace ℝ (Fin l),
      ∀ i ∈ P.activeSet x y, ⟪P.lowerConGradY i x y, dy⟫_ℝ < 0 := by
  rw [hasLowerMFCQ_def, Optimization.NonlinearProgram.hasMFCQ_iff_gradient, toLowerNLP_activeSet]
  exact ⟨fun ⟨_, dy, _, h⟩ ↦ ⟨dy, fun i hi ↦ by
      have hi' := h i hi; rw [P.toLowerNLP_gradient_ineqCon x i y, inner_neg_left, neg_pos] at hi'
      exact hi'⟩,
    fun ⟨dy, h⟩ ↦ ⟨linearIndependent_empty_type, dy, fun i ↦ i.elim0, fun i hi ↦ by
      rw [P.toLowerNLP_gradient_ineqCon x i y, inner_neg_left, neg_pos]; exact h i hi⟩⟩
/-- Linear independence constraint qualification (LICQ) for `(P_x)` at `y`. -/
def HasLowerLICQ (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Prop := (P.toLowerNLP x).HasLICQ y
theorem hasLowerLICQ_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.HasLowerLICQ x y ↔ (P.toLowerNLP x).HasLICQ y := Iff.rfl
/-- Lower-level LICQ implies lower-level MFCQ. -/
theorem HasLowerLICQ.hasLowerMFCQ {P : BilevelProgram d l m} {x : EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin l)} (hlicq : P.HasLowerLICQ x y) : P.HasLowerMFCQ x y :=
  Optimization.NonlinearProgram.HasLICQ.hasMFCQ hlicq
/-- Joint Abadie constraint qualification for `g(x, y) ≤ 0` at `(x, y)`. -/
def HasJointLowerAbadieCQ (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : Prop :=
  tangentConeAt ℝ≥0 P.toJointLowerNLP.feasibleSet (x, y) =
    P.toJointLowerNLP.linearizedFeasibleCone (x, y)
theorem hasJointLowerAbadieCQ_def (P : BilevelProgram d l m) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.HasJointLowerAbadieCQ x y ↔
      tangentConeAt ℝ≥0 P.toJointLowerNLP.feasibleSet (x, y) =
        P.toJointLowerNLP.linearizedFeasibleCone (x, y) := Iff.rfl
/-- `HasLowerMFCQ x y` implies joint MFCQ `P.toJointLowerNLP.HasMFCQ (x, y)`. -/
theorem HasLowerMFCQ.toJointLowerNLP_hasMFCQ {P : BilevelProgram d l m}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hg : ∀ i, DifferentiableAt ℝ (P.lowerCon i) (x, y)) (hmfcq : P.HasLowerMFCQ x y) :
    P.toJointLowerNLP.HasMFCQ (x, y) := by
  obtain ⟨dy, hdy⟩ := (P.hasLowerMFCQ_iff_exists_neg x y).1 hmfcq
  rw [Optimization.NonlinearProgram.hasMFCQ_iff, toJointLowerNLP_activeSet]
  refine ⟨linearIndependent_empty_type, (0, dy), fun i ↦ i.elim0, fun i hi ↦ ?_⟩
  rw [show fderiv ℝ (P.toJointLowerNLP.ineqCon i) (x, y) = -fderiv ℝ (P.lowerCon i) (x, y) from
    fderiv_neg_fun _ _, neg_apply, fderiv_prod_eq_inner_grad (hg i) 0 dy, inner_zero_right,
    zero_add, neg_pos, ← lowerConGradY_def]; exact hdy i hi
/-- Lower-level MFCQ implies the joint Abadie constraint qualification. -/
theorem HasLowerMFCQ.hasJointLowerAbadieCQ {P : BilevelProgram d l m}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hg : ∀ i, DifferentiableAt ℝ (P.lowerCon i) (x, y)) (hy : y ∈ P.lowerFeasibleSet x)
    (hmfcq : P.HasLowerMFCQ x y) : P.HasJointLowerAbadieCQ x y :=
  P.toJointLowerNLP.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasMFCQ
    ((P.toJointLowerNLP_isFeasible_iff (x, y)).2 hy) (fun i ↦ i.elim0)
    (fun j ↦ (hg j).neg) (hmfcq.toJointLowerNLP_hasMFCQ hg)
/-- Inner semicontinuity of `S` at `xStar` for `yStar ∈ S(xStar)`. -/
def IsInnerSemicontinuousAt (P : BilevelProgram d l m) (xStar : EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin l)) : Prop :=
  yStar ∈ P.lowerSolSet xStar ∧ ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin d),
    Tendsto xSeq atTop (𝓝 xStar) → ∃ ySeq : ℕ → EuclideanSpace ℝ (Fin l),
      (∀ k, ySeq k ∈ P.lowerSolSet (xSeq k)) ∧ Tendsto ySeq atTop (𝓝 yStar)
theorem isInnerSemicontinuousAt_def (P : BilevelProgram d l m) (xStar : EuclideanSpace ℝ (Fin d))
    (yStar : EuclideanSpace ℝ (Fin l)) : P.IsInnerSemicontinuousAt xStar yStar ↔
      yStar ∈ P.lowerSolSet xStar ∧ ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin d),
        Tendsto xSeq atTop (𝓝 xStar) → ∃ ySeq : ℕ → EuclideanSpace ℝ (Fin l),
          (∀ k, ySeq k ∈ P.lowerSolSet (xSeq k)) ∧ Tendsto ySeq atTop (𝓝 yStar) := Iff.rfl
/-- Uniform boundedness of the lower-level feasible mapping `Y(x)` around `xStar`. -/
def IsUniformlyBoundedAround (P : BilevelProgram d l m) (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ U ∈ 𝓝 xStar, Bornology.IsBounded (⋃ x ∈ U, P.lowerFeasibleSet x)
theorem isUniformlyBoundedAround_def (P : BilevelProgram d l m)
    (xStar : EuclideanSpace ℝ (Fin d)) : P.IsUniformlyBoundedAround xStar ↔
      ∃ U ∈ 𝓝 xStar, Bornology.IsBounded (⋃ x ∈ U, P.lowerFeasibleSet x) := Iff.rfl

/-! ### Parametric Strict Feasibility Curve Lemma -/
/-- Parametric lower-level feasible perturbation bound under `HasLowerMFCQ`. -/
theorem exists_strict_feasible_curve_of_hasLowerMFCQ {P : BilevelProgram d l m}
    {x₀ : EuclideanSpace ℝ (Fin d)} {y₀ : EuclideanSpace ℝ (Fin l)}
    (hf_sm : ContDiff ℝ 1 P.lowerObj) (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i))
    (hy₀ : y₀ ∈ P.lowerFeasibleSet x₀) (hmfcq : P.HasLowerMFCQ x₀ y₀) :
    ∃ (d_dir : EuclideanSpace ℝ (Fin l)) (δ C M : ℝ), 0 < δ ∧ 0 < C ∧ 0 < M ∧
      ∀ x ∈ Metric.ball x₀ δ, ∀ x' ∈ Metric.ball x₀ δ,
        ∀ y ∈ P.lowerFeasibleSet x ∩ Metric.ball y₀ δ,
          P.IsLowerFeasible x' (y + (C * ‖x' - x‖) • d_dir) ∧
            P.lowerObj (x', y + (C * ‖x' - x‖) • d_dir) - P.lowerObj (x, y) ≤ M * ‖x' - x‖ := by
  classical
  obtain ⟨dy, hd⟩ := (P.hasLowerMFCQ_iff_exists_neg x₀ y₀).1 hmfcq
  let A := P.activeSet x₀ y₀
  let η : ℝ := if hA : A.Nonempty then
    (A.inf' hA fun i ↦ -⟪P.lowerConGradY i x₀ y₀, dy⟫_ℝ) / 2 else 1
  have hη_pos : 0 < η := if hA : A.Nonempty then by
    rw [show η = _ from dite_eq_left hA]
    exact half_pos ((Finset.lt_inf'_iff hA).2 fun i hi ↦ neg_pos.2 (hd i hi))
  else by rw [show η = 1 from dite_eq_right hA]; exact zero_lt_one
  have hη_act : ∀ i ∈ A, fderiv ℝ (P.lowerCon i) (x₀, y₀) (0, dy) ≤ -2 * η := fun i hi ↦ by
    rw [fderiv_prod_eq_inner_grad ((hg_sm i).differentiable one_ne_zero (x₀, y₀)) 0 dy,
      inner_zero_right, zero_add, ← lowerConGradY_def, show η = _ from dite_eq_left ⟨i, hi⟩]
    linarith [Finset.inf'_le (f := fun j ↦ -⟪P.lowerConGradY j x₀ y₀, dy⟫_ℝ) hi]
  let L : ℝ := ‖fderiv ℝ P.lowerObj (x₀, y₀)‖ + (∑ i, ‖fderiv ℝ (P.lowerCon i) (x₀, y₀)‖) + 1
  have hsum_nn : 0 ≤ ∑ i : Fin m, ‖fderiv ℝ (P.lowerCon i) (x₀, y₀)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL_pos : 0 < L := by have := norm_nonneg (fderiv ℝ P.lowerObj (x₀, y₀)); dsimp [L]; linarith
  have hev_f : ∀ᶠ z in 𝓝 (x₀, y₀), ‖fderiv ℝ P.lowerObj z‖ ≤ L :=
    ((continuous_norm.comp (hf_sm.continuous_fderiv one_ne_zero)).tendsto
      (x₀, y₀)).eventually (Iio_mem_nhds (by dsimp [L]; linarith)) |>.mono fun _ h ↦ h.le
  have hev_g : ∀ᶠ z in 𝓝 (x₀, y₀), ∀ i : Fin m, ‖fderiv ℝ (P.lowerCon i) z‖ ≤ L ∧
      (i ∈ A → fderiv ℝ (P.lowerCon i) z (0, dy) ≤ -η) ∧ (i ∉ A → P.lowerCon i z < 0) :=
    Filter.eventually_all.2 fun i ↦ by
      have hlt : ‖fderiv ℝ (P.lowerCon i) (x₀, y₀)‖ < L := by
        have := Finset.single_le_sum (f := fun j ↦ ‖fderiv ℝ (P.lowerCon j) (x₀, y₀)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
        have := norm_nonneg (fderiv ℝ P.lowerObj (x₀, y₀)); dsimp [L]; linarith
      have h1 := ((continuous_norm.comp ((hg_sm i).continuous_fderiv one_ne_zero)).tendsto
        (x₀, y₀)).eventually (Iio_mem_nhds hlt) |>.mono fun _ h ↦ h.le
      have h2 : ∀ᶠ z in 𝓝 (x₀, y₀), i ∈ A → fderiv ℝ (P.lowerCon i) z (0, dy) ≤ -η :=
        if hi : i ∈ A then (((ContinuousLinearMap.apply ℝ ℝ (0, dy)).continuous.comp
          ((hg_sm i).continuous_fderiv one_ne_zero)).tendsto (x₀, y₀)).eventually
          (Iio_mem_nhds (by dsimp; linarith [hη_act i hi])) |>.mono fun _ h _ ↦ h.le
        else Filter.Eventually.of_forall fun _ hi' ↦ absurd hi' hi
      have h3 : ∀ᶠ z in 𝓝 (x₀, y₀), i ∉ A → P.lowerCon i z < 0 :=
        if hi : i ∈ A then Filter.Eventually.of_forall fun _ hi' ↦ absurd hi hi'
        else ((hg_sm i).continuous.tendsto (x₀, y₀)).eventually (Iio_mem_nhds (lt_of_le_of_ne
          ((P.isLowerFeasible_def x₀ y₀).1 ((P.mem_lowerFeasibleSet_iff x₀ y₀).1 hy₀) i)
          (by rwa [mem_activeSet_iff] at hi))) |>.mono fun _ h _ ↦ h
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3 using ⟨hz1, hz2, hz3⟩
  obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.mem_nhds_iff.1 (hev_f.and hev_g)
  let C : ℝ := (L + 1) / η; have hC_pos : 0 < C := div_pos (by linarith) hη_pos
  let δ : ℝ := δ₁ / (2 + 4 * C * (‖dy‖ + 1))
  have hden : 0 < 2 + 4 * C * (‖dy‖ + 1) := by positivity
  have hδ_pos : 0 < δ := div_pos hδ₁_pos hden
  let M : ℝ := L * (1 + C * (‖dy‖ + 1))
  refine ⟨dy, δ, C, M, hδ_pos, hC_pos, mul_pos hL_pos (by positivity),
    fun x hx x' hx' y ⟨hy_feas, hy_ball⟩ ↦ ?_⟩
  set t : ℝ := C * ‖x' - x‖; have ht_nn : 0 ≤ t := mul_nonneg hC_pos.le (norm_nonneg _)
  set y' : Vec l := y + t • dy
  have hδ_lt : 2 * δ < δ₁ := by
    dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [show (0 : ℝ) < 4 * C * (‖dy‖ + 1) by positivity]
  have hxx' : ‖x' - x‖ < 2 * δ := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle_right x' x x₀).trans_lt (add_lt_add (Metric.mem_ball.1 hx')
      (Metric.mem_ball.1 hx))
  have hxy_ball : (x, y) ∈ Metric.ball (x₀, y₀) δ₁ := Metric.mem_ball.2 <| by
    rw [Prod.dist_eq]; exact max_lt ((Metric.mem_ball.1 hx).trans_le (by linarith))
      ((Metric.mem_ball.1 hy_ball).trans_le (by linarith))
  have hx'y'_ball : (x', y') ∈ Metric.ball (x₀, y₀) δ₁ := Metric.mem_ball.2 <| by
    rw [Prod.dist_eq]; refine max_lt ((Metric.mem_ball.1 hx').trans_le (by linarith)) ?_
    rw [dist_eq_norm]
    have hy0 : ‖y - y₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy_ball
    have htd : ‖t • dy‖ ≤ 2 * δ * C * ‖dy‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_nn]
      nlinarith [mul_le_mul_of_nonneg_left hxx'.le hC_pos.le, norm_nonneg dy]
    have h1 : ‖y' - y₀‖ < δ + 2 * δ * C * ‖dy‖ :=
      (by dsimp [y']; abel_nf : ‖y' - y₀‖ = ‖(y - y₀) + t • dy‖) ▸
        (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hy0 htd)
    have h2 : δ * (1 + 2 * C * (‖dy‖ + 1)) < δ₁ := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
    nlinarith [mul_pos hδ_pos hC_pos]
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (x, y) + s • ((x', y') - (x, y)) ∈ Metric.ball (x₀, y₀) δ₁ :=
    fun s ⟨hs0, hs1⟩ ↦ by rw [add_smul_sub_eq]; exact
      (convex_ball (x₀, y₀) δ₁) hxy_ball hx'y'_ball (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 s)
  have hdiff : (x', y') - (x, y) = (x' - x, t • dy) := by dsimp [y']; ext <;> simp
  refine ⟨(P.isLowerFeasible_def x' y').2 fun i ↦ ?_, mvt_segment_le hf_sm fun s hs ↦ ?_⟩
  · if hi : i ∈ A then
      have h0 := (P.isLowerFeasible_def x y).1 ((P.mem_lowerFeasibleSet_iff x y).1 hy_feas) i
      have hinc : P.lowerCon i (x', y') - P.lowerCon i (x, y) ≤ 0 :=
        mvt_segment_le (hg_sm i) fun s hs ↦ by
        set z_s := (x, y) + s • ((x', y') - (x, y))
        obtain ⟨hL_bd, hact_bd, _⟩ := (hball (hseg s hs)).2 i
        have hp1 : fderiv ℝ (P.lowerCon i) z_s (x' - x, 0) ≤ L * ‖x' - x‖ := by
          have hn : ‖(x' - x, (0 : Vec l))‖ = ‖x' - x‖ := by
            rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
          exact ((le_abs_self _).trans ((fderiv ℝ (P.lowerCon i) z_s).le_opNorm _)).trans <|
            hn ▸ mul_le_mul_of_nonneg_right hL_bd (norm_nonneg _)
        have hp2 : t * fderiv ℝ (P.lowerCon i) z_s (0, dy) ≤ -(L + 1) * ‖x' - x‖ := by
          have := mul_le_mul_of_nonneg_left (hact_bd hi) ht_nn
          have : t * (-η) = -(L + 1) * ‖x' - x‖ := by dsimp [t, C]; field_simp
          linarith
        rw [show (x', y') - (x, y) = (x' - x, 0) + t • ((0 : Vec d), dy) by
          rw [hdiff]; ext <;> simp, map_add, map_smul, smul_eq_mul]; linarith [norm_nonneg (x' - x)]
      linarith
    else exact ((hball hx'y'_ball).2 i).2.2 hi |>.le
  · set z_s := (x, y) + s • ((x', y') - (x, y))
    have hns : ‖(x', y') - (x, y)‖ ≤ (1 + C * (‖dy‖ + 1)) * ‖x' - x‖ := by
      rw [hdiff, Prod.norm_def, norm_smul, Real.norm_of_nonneg ht_nn]
      refine max_le ?_ (by dsimp [t]; nlinarith [norm_nonneg (x' - x), hC_pos])
      nlinarith [norm_nonneg (x' - x), mul_pos hC_pos (by positivity : (0 : ℝ) < ‖dy‖ + 1)]
    exact ((le_abs_self _).trans ((fderiv ℝ P.lowerObj z_s).le_opNorm _)).trans <|
      (mul_le_mul (hball (hseg s hs)).1 hns (norm_nonneg _) hL_pos.le).trans
        (by dsimp [M]; ring_nf; rfl)

/-! ### Private Joint-KKT and Multiplier-Extraction Helpers -/
private lemma hasLowerMFCQ_eventually_of_tendsto {P : BilevelProgram d l m}
    (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i)) {xStar : Vec d} {yStar : Vec l}
    {xSeq : ℕ → Vec d} {ySeq : ℕ → Vec l} (hx : Tendsto xSeq atTop (𝓝 xStar))
    (hy : Tendsto ySeq atTop (𝓝 yStar)) (hmfcq : P.HasLowerMFCQ xStar yStar) :
    ∀ᶠ k in atTop, P.HasLowerMFCQ (xSeq k) (ySeq k) := by
  obtain ⟨dy, hd⟩ := (P.hasLowerMFCQ_iff_exists_neg xStar yStar).1 hmfcq
  have hxy := hx.prodMk_nhds hy
  have hsub : ∀ᶠ k in atTop, P.activeSet (xSeq k) (ySeq k) ⊆ P.activeSet xStar yStar :=
    (Filter.eventually_all.2 fun i ↦ if hi : P.lowerCon i (xStar, yStar) = 0 then
      Filter.Eventually.of_forall fun _ _ ↦ hi
    else ((((hg_sm i).continuous.tendsto (xStar, yStar)).comp hxy).eventually
      (isOpen_ne.mem_nhds hi)).mono fun _ hk h0 ↦ absurd h0 hk).mono fun k hk i hi ↦ by
        rw [mem_activeSet_iff] at hi ⊢; exact hk i hi
  have hneg : ∀ᶠ k in atTop, ∀ i ∈ P.activeSet xStar yStar,
      ⟪P.lowerConGradY i (xSeq k) (ySeq k), dy⟫_ℝ < 0 :=
    Filter.eventually_all.2 fun i ↦ if hi : i ∈ P.activeSet xStar yStar then
      have hc : Continuous fun p : Vec d × Vec l ↦ ⟪P.lowerConGradY i p.1 p.2, dy⟫_ℝ :=
        Continuous.inner (𝕜 := ℝ) (by
          simpa only [lowerConGradY_def] using continuous_grad₂_of_contDiff (hg_sm i))
          continuous_const
      (((hc.tendsto (xStar, yStar)).comp hxy).eventually (Iio_mem_nhds (hd i hi))).mono
        fun _ h _ ↦ h
    else Filter.Eventually.of_forall fun _ hi' ↦ absurd hi' hi
  filter_upwards [hsub, hneg] with k hsubk hnegk
  exact (P.hasLowerMFCQ_iff_exists_neg (xSeq k) (ySeq k)).2 ⟨dy, fun i hi ↦ hnegk i (hsubk hi)⟩
private lemma kkt_eq_of_joint_fderiv_sum {P : BilevelProgram d l m} {x : Vec d} {y : Vec l}
    (hf_diff : DifferentiableAt ℝ P.lowerObj (x, y))
    (hg_diff : ∀ i, DifferentiableAt ℝ (P.lowerCon i) (x, y)) {v : Vec d} {s : Vec m}
    (hsum : ∀ (dx : Vec d) (dy : Vec l), fderiv ℝ P.lowerObj (x, y) (dx, dy) - ⟪v, dx⟫_ℝ +
      ∑ i : Fin m, s i * fderiv ℝ (P.lowerCon i) (x, y) (dx, dy) = 0) :
    P.kktMapY x y s = 0 ∧ v = P.lowerGradX x y + ∑ i, s i • P.lowerConGradX i x y := by
  have hpair : ∀ (dx : Vec d) (dy : Vec l),
      ⟪P.lowerGradX x y - v + ∑ i, s i • P.lowerConGradX i x y, dx⟫_ℝ +
      ⟪P.lowerGradY x y + ∑ i, s i • P.lowerConGradY i x y, dy⟫_ℝ = 0 := fun dx dy ↦ by
    have h0 := hsum dx dy
    rw [fderiv_prod_eq_inner_grad hf_diff dx dy, ← lowerGradX_def, ← lowerGradY_def] at h0
    simp_rw [fderiv_prod_eq_inner_grad (hg_diff _) dx dy, ← lowerConGradX_def, ← lowerConGradY_def,
      mul_add, Finset.sum_add_distrib] at h0
    rw [inner_add_left, inner_sub_left, inner_add_left, sum_inner, sum_inner]
    simp only [real_inner_smul_left]; linarith
  exact ⟨ext_inner_right ℝ fun dy ↦ by rw [kktMapY_def]; simpa using hpair 0 dy,
    sub_eq_zero.1 (ext_inner_right ℝ fun dx ↦ by
      rw [inner_zero_left]; have h0 := hpair dx 0; simp only [inner_zero_right, add_zero] at h0
      rwa [sub_add_eq_add_sub] at h0) |>.symm⟩
private lemma exists_lowerMultiplier_of_diff_lowerValue_at {P : BilevelProgram d l m}
    (hf_sm : ContDiff ℝ 1 P.lowerObj) (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i))
    {u : Vec d} {y : Vec l} (hsol : y ∈ P.lowerSolSet u) (hmfcq : P.HasLowerMFCQ u y)
    (hdiffV : DifferentiableAt ℝ P.lowerValue u)
    (hfeas_near : ∀ᶠ x in 𝓝 u, (P.lowerFeasibleSet x).Nonempty)
    (hbdd_near : ∀ᶠ x in 𝓝 u, BddBelow ((fun y' ↦ P.lowerObj (x, y')) '' P.lowerFeasibleSet x)) :
    ∃ s : Vec m, s ∈ P.lowerMultiplierSet u y ∧
      gradient P.lowerValue u = P.lowerGradX u y + ∑ i, s i • P.lowerConGradX i u y := by
  let Φ : Vec d × Vec l → ℝ := fun p ↦ P.lowerObj p - P.lowerValue p.1
  have hf_diff := hf_sm.differentiable one_ne_zero (u, y)
  have hg_diff : ∀ i, DifferentiableAt ℝ (P.lowerCon i) (u, y) :=
    fun i ↦ (hg_sm i).differentiable one_ne_zero (u, y)
  have hV_comp : DifferentiableAt ℝ (P.lowerValue ∘ Prod.fst : Vec d × Vec l → ℝ) (u, y) :=
    hdiffV.comp (u, y) differentiableAt_fst
  have hmin : IsLocalMinOn Φ P.toJointLowerNLP.feasibleSet (u, y) := by
    change ∀ᶠ p in 𝓝[P.toJointLowerNLP.feasibleSet] (u, y), Φ (u, y) ≤ Φ p
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (u, y)).eventually
      (hfeas_near.and hbdd_near)] with p ⟨_, hbddp⟩ hp
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, toJointLowerNLP_isFeasible_iff] at hp
    have hV_le : P.lowerValue p.1 ≤ P.lowerObj p := by
      rw [lowerValue_def]; exact csInf_le hbddp ⟨p.2, hp, rfl⟩
    have hV_eq := (lowerValue_eq_of_mem_lowerSolSet hsol).2.1; dsimp [Φ]; linarith
  let Q : Optimization.NonlinearProgram (Vec d × Vec l) (Fin 0) (Fin m) :=
    ⟨Φ, Fin.elim0, P.toJointLowerNLP.ineqCon⟩
  obtain ⟨_, lam, hkkt⟩ := Q.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ
    ((P.toJointLowerNLP_isFeasible_iff (u, y)).2 (P.lowerSolSet_subset_feasibleSet u hsol))
    hmin (hf_diff.sub hV_comp) (fun i ↦ i.elim0) (fun i ↦ (hg_diff i).neg)
    (hmfcq.toJointLowerNLP_hasMFCQ hg_diff)
  let s : Vec m := (EuclideanSpace.equiv (Fin m) ℝ).symm lam
  obtain ⟨hkktY, hgrad⟩ := kkt_eq_of_joint_fderiv_sum hf_diff hg_diff (v := gradient P.lowerValue u)
    (s := s) fun dx dy ↦ by
    have h0 := congr_arg (fun L : StrongDual ℝ _ ↦ L (dx, dy)) hkkt.stationarity
    have hΦ_fderiv : fderiv ℝ Φ (u, y) = fderiv ℝ P.lowerObj (u, y) -
        (fderiv ℝ P.lowerValue u).comp (ContinuousLinearMap.fst ℝ _ _) := by
      change fderiv ℝ (P.lowerObj - P.lowerValue ∘ Prod.fst) (u, y) = _
      rw [fderiv_sub hf_diff hV_comp, (hdiffV.hasFDerivAt.comp (u, y) hasFDerivAt_fst).fderiv]
    have hsum : (∑ i : Fin m, lam i • fderiv ℝ (Q.ineqCon i) (u, y)) (dx, dy) =
        -∑ i : Fin m, s i * fderiv ℝ (P.lowerCon i) (u, y) (dx, dy) := by
      rw [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          show fderiv ℝ (Q.ineqCon i) (u, y) = -fderiv ℝ (P.lowerCon i) (u, y) from
            fderiv_neg_fun _ _, neg_apply, mul_neg]; rfl
    rw [sub_apply, sub_apply, Fintype.sum_empty, zero_apply, sub_zero, hsum, sub_neg_eq_add,
      hΦ_fderiv, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      show fderiv ℝ P.lowerValue u dx = ⟪gradient P.lowerValue u, dx⟫_ℝ by
        rw [gradient, InnerProductSpace.toDual_symm_apply]] at h0
    exact h0
  exact ⟨s, (P.mem_lowerMultiplierSet_iff u y s).2 ⟨hkktY, hkkt.2.1, Finset.sum_eq_zero fun i _ ↦ by
      have hci := hkkt.2.2.1 i; change lam i * -P.lowerCon i (u, y) = 0 at hci
      change P.lowerCon i (u, y) * lam i = 0; linarith⟩, hgrad⟩
private lemma tendsto_sum_smul_coord {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ → Vec m} {sStar : Vec m} {g : Fin m → ℕ → E} {gStar : Fin m → E}
    (hs : Tendsto s atTop (𝓝 sStar)) (hg : ∀ i, Tendsto (g i) atTop (𝓝 (gStar i))) :
    Tendsto (fun n ↦ ∑ i : Fin m, s n i • g i n) atTop (𝓝 (∑ i : Fin m, sStar i • gStar i)) :=
  tendsto_finsetSum Finset.univ fun i _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.tendsto sStar).comp hs).smul (hg i)
private lemma exists_multiplier_subseq_limit_of_tendsto {P : BilevelProgram d l m}
    (hf_sm : ContDiff ℝ 1 P.lowerObj) (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i))
    {xStar : Vec d} {yStar : Vec l} {u : ℕ → Vec d} {y : ℕ → Vec l} {s : ℕ → Vec m} {v : Vec d}
    (hyStar : P.IsLowerFeasible xStar yStar) (hmfcq : P.HasLowerMFCQ xStar yStar)
    (hu : Tendsto u atTop (𝓝 xStar)) (hy : Tendsto y atTop (𝓝 yStar))
    (hy_feas : ∀ k, P.IsLowerFeasible (u k) (y k))
    (hs_mem : ∀ k, s k ∈ P.lowerMultiplierSet (u k) (y k))
    (hgrad_lim : Tendsto (fun k ↦ P.lowerGradX (u k) (y k) +
      ∑ i, s k i • P.lowerConGradX i (u k) (y k)) atTop (𝓝 v)) :
    v ∈ P.valueSubgradSet xStar yStar := by
  have hxy := hu.prodMk_nhds hy
  have hcfY : Continuous fun p : Vec d × Vec l ↦ P.lowerGradY p.1 p.2 := by
    simpa only [lowerGradY_def] using continuous_grad₂_of_contDiff hf_sm
  have hcfX : Continuous fun p : Vec d × Vec l ↦ P.lowerGradX p.1 p.2 := by
    simpa only [lowerGradX_def] using continuous_grad₁_of_contDiff hf_sm
  have hcgY : ∀ i, Continuous fun p : Vec d × Vec l ↦ P.lowerConGradY i p.1 p.2 := fun i ↦ by
    simpa only [lowerConGradY_def] using continuous_grad₂_of_contDiff (hg_sm i)
  have hcgX : ∀ i, Continuous fun p : Vec d × Vec l ↦ P.lowerConGradX i p.1 p.2 := fun i ↦ by
    simpa only [lowerConGradX_def] using continuous_grad₁_of_contDiff (hg_sm i)
  have hbdd : ∃ R : ℝ, ∀ᶠ k in atTop, ‖s k‖ ≤ R := by
    by_contra hnot; push Not at hnot
    choose φ_raw hφ_ge hφ_gt using fun N : ℕ ↦ Filter.frequently_atTop.1 (hnot ((N : ℝ) + 1)) N
    let ψ : ℕ → ℕ := Nat.rec (φ_raw 0) fun n prev ↦ φ_raw (max (prev + 1) (n + 1))
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
      lt_of_lt_of_le (lt_max_of_lt_left (Nat.lt_succ_self (ψ n))) (hφ_ge _)
    have hψ_norm : ∀ n : ℕ, (n : ℝ) + 1 < ‖s (ψ n)‖ := fun n ↦ by
      cases n with
      | zero => exact hφ_gt 0
      | succ k =>
        have hc : ((k + 1 : ℕ) : ℝ) ≤ ((max (ψ k + 1) (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast le_max_right (ψ k + 1) (k + 1)
        exact lt_of_le_of_lt (by push_cast at hc ⊢; linarith) (hφ_gt _)
    let sb : ℕ → Vec m := fun n ↦ (‖s (ψ n)‖)⁻¹ • s (ψ n)
    have hsb_norm : ∀ n, ‖sb n‖ = 1 := fun n ↦ by
      dsimp [sb]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (lt_trans (by positivity) (hψ_norm n)).ne']
    obtain ⟨sBar, _, α, hα_strict, hsb_lim⟩ := (isCompact_closedBall (0 : Vec m) 1).tendsto_subseq
      fun n ↦ Metric.mem_closedBall.2 (by rw [dist_zero_right, hsb_norm n])
    have hsBar_norm : ‖sBar‖ = 1 := tendsto_nhds_unique
      (continuous_norm.tendsto sBar |>.comp hsb_lim)
      (tendsto_const_nhds.congr fun n ↦ (hsb_norm (α n)).symm)
    have hsBar_nn : ∀ i, 0 ≤ sBar i := fun i ↦ ge_of_tendsto
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.tendsto sBar |>.comp hsb_lim)
      (Filter.Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.2 (norm_nonneg _))
        (((P.mem_lowerMultiplierSet_iff _ _ _).1 (hs_mem (ψ (α n)))).2.1 i))
    have hxy_sub := hxy.comp (hψ_strict.comp hα_strict).tendsto_atTop
    have hinact : ∀ i, i ∉ P.activeSet xStar yStar → sBar i = 0 := fun i hi ↦ tendsto_nhds_unique
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.tendsto sBar |>.comp hsb_lim)
      (tendsto_const_nhds.congr' (((((hg_sm i).continuous.tendsto (xStar, yStar)).comp
        hxy_sub).eventually (Iio_mem_nhds (lt_of_le_of_ne ((P.isLowerFeasible_def xStar yStar).1
          hyStar i) (by rwa [mem_activeSet_iff] at hi)))).mono fun n hni ↦ by
            have hcomp := ((P.isLowerKKTPair_iff _ _ _).1 ((P.isLowerKKTPair_def _ _ _).2
              ⟨hy_feas (ψ (α n)), hs_mem (ψ (α n))⟩)).2.2.2 i
            change (0 : ℝ) = (‖s (ψ (α n))‖)⁻¹ * s (ψ (α n)) i
            rw [(mul_eq_zero.1 hcomp).resolve_right hni.ne, mul_zero]))
    have hgrad_zero : ∑ i : Fin m, sBar i • P.lowerConGradY i xStar yStar = 0 := by
      have hinv0 : Tendsto (fun n ↦ (‖s (ψ (α n))‖)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ by
          have : (n : ℝ) ≤ (α n : ℝ) := by exact_mod_cast hα_strict.id_le n
          linarith [hψ_norm (α n)]) tendsto_natCast_atTop_atTop)
      refine tendsto_nhds_unique (by simpa using (by simpa using hinv0.smul ((hcfY.tendsto
          (xStar, yStar)).comp hxy_sub) : Tendsto (fun n ↦ (‖s (ψ (α n))‖)⁻¹ • P.lowerGradY
          (u (ψ (α n))) (y (ψ (α n)))) atTop (𝓝 (0 : Vec l))).add (tendsto_sum_smul_coord hsb_lim
          fun i ↦ ((hcgY i).tendsto (xStar, yStar)).comp hxy_sub))
        (tendsto_const_nhds.congr fun n ↦ ?_)
      symm; have hk := ((P.mem_lowerMultiplierSet_iff _ _ _).1 (hs_mem (ψ (α n)))).1
      rw [kktMapY_def] at hk; have hsc := congr_arg ((‖s (ψ (α n))‖)⁻¹ • ·) hk
      rw [smul_add, Finset.smul_sum, smul_zero] at hsc
      exact (congrArg _ (Finset.sum_congr rfl fun i _ ↦ by dsimp [sb]; rw [smul_smul])).trans hsc
    obtain ⟨d, hd⟩ := (P.hasLowerMFCQ_iff_exists_neg xStar yStar).1 hmfcq
    rw [(Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [hinact i hi, zero_smul]).symm] at hgrad_zero
    have hd0 := congr_arg (⟪·, d⟫_ℝ) hgrad_zero
    rw [sum_inner, inner_zero_left] at hd0; simp only [real_inner_smul_left] at hd0
    have hsBar0 : sBar = 0 := by
      ext i; exact if hi : i ∈ P.activeSet xStar yStar then
        (mul_eq_zero.1 (neg_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
          neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hsBar_nn j) (hd j hj).le)).1
            (by rw [Finset.sum_neg_distrib, hd0, neg_zero]) i hi))).resolve_right (hd i hi).ne
      else hinact i hi
    rw [hsBar0, norm_zero] at hsBar_norm; exact zero_ne_one hsBar_norm
  obtain ⟨R, hR⟩ := hbdd; obtain ⟨N, hN⟩ := eventually_atTop.1 hR
  obtain ⟨sStar, _, φ, hφ_strict, hs_lim⟩ := (isCompact_closedBall (0 : Vec m) R).tendsto_subseq
    fun n ↦ Metric.mem_closedBall.2 (dist_zero_right (s (n + N)) ▸ hN (n + N) (Nat.le_add_left N n))
  let θ : ℕ → ℕ := fun n ↦ φ n + N
  have hθ_strict : StrictMono θ := fun a b hab ↦ Nat.add_lt_add_right (hφ_strict hab) N
  have hxy_θ := hxy.comp hθ_strict.tendsto_atTop
  refine (P.mem_valueSubgradSet_iff xStar yStar v).2 ⟨sStar,
    (P.mem_lowerMultiplierSet_iff xStar yStar sStar).2 ⟨?_, fun i ↦ ge_of_tendsto
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.tendsto sStar |>.comp hs_lim)
      (Filter.Eventually.of_forall fun n ↦
        ((P.mem_lowerMultiplierSet_iff _ _ _).1 (hs_mem (θ n))).2.1 i),
      tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ ↦
        (((hg_sm i).continuous.tendsto (xStar, yStar)).comp hxy_θ).mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).continuous.tendsto sStar).comp hs_lim))
        (tendsto_const_nhds.congr fun n ↦
          ((P.mem_lowerMultiplierSet_iff _ _ _).1 (hs_mem (θ n))).2.2.symm)⟩,
    tendsto_nhds_unique (hgrad_lim.comp hθ_strict.tendsto_atTop)
      (((hcfX.tendsto (xStar, yStar)).comp hxy_θ).add
        (tendsto_sum_smul_coord hs_lim fun i ↦ ((hcgX i).tendsto (xStar, yStar)).comp hxy_θ))⟩
  rw [kktMapY_def]; exact tendsto_nhds_unique (((hcfY.tendsto (xStar, yStar)).comp hxy_θ).add
    (tendsto_sum_smul_coord hs_lim fun i ↦ ((hcgY i).tendsto (xStar, yStar)).comp hxy_θ))
    (tendsto_const_nhds.congr fun n ↦ by
      have hk := ((P.mem_lowerMultiplierSet_iff _ _ _).1 (hs_mem (θ n))).1
      rw [kktMapY_def] at hk; exact hk.symm)
private lemma bouligandSubdiff_mem_valueSubgradSet_of_seq {P : BilevelProgram d l m}
    (hf_sm : ContDiff ℝ 1 P.lowerObj) (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i))
    {xStar : Vec d} {yBar : Vec l} {uSeq : ℕ → Vec d} {ySeq : ℕ → Vec l} {v : Vec d}
    (hyBar : P.IsLowerFeasible xStar yBar) (hmfcq : P.HasLowerMFCQ xStar yBar)
    (hu_lim : Tendsto uSeq atTop (𝓝 xStar)) (hy_lim : Tendsto ySeq atTop (𝓝 yBar))
    (hu_diff : ∀ k, DifferentiableAt ℝ P.lowerValue (uSeq k))
    (hu_grad : Tendsto (fun k ↦ gradient P.lowerValue (uSeq k)) atTop (𝓝 v))
    (hy_sol : ∀ k, ySeq k ∈ P.lowerSolSet (uSeq k))
    (hfeas_near : ∀ᶠ x in 𝓝 xStar, (P.lowerFeasibleSet x).Nonempty)
    (hbdd_near : ∀ᶠ x in 𝓝 xStar,
      BddBelow ((fun y' ↦ P.lowerObj (x, y')) '' P.lowerFeasibleSet x)) :
    v ∈ P.valueSubgradSet xStar yBar := by
  have hall_ev : ∀ᶠ k in atTop, ∃ s : Vec m, s ∈ P.lowerMultiplierSet (uSeq k) (ySeq k) ∧
      gradient P.lowerValue (uSeq k) = P.lowerGradX (uSeq k) (ySeq k) +
        ∑ i, s i • P.lowerConGradX i (uSeq k) (ySeq k) := by
    filter_upwards [hasLowerMFCQ_eventually_of_tendsto hg_sm hu_lim hy_lim hmfcq,
      hu_lim.eventually (eventually_eventually_nhds.2 hfeas_near),
      hu_lim.eventually (eventually_eventually_nhds.2 hbdd_near)] with k hmk hfk hbk
    exact exists_lowerMultiplier_of_diff_lowerValue_at hf_sm hg_sm (hy_sol k) hmk (hu_diff k)
      hfk hbk
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall_ev
  choose sSeq hs_mem hs_grad using fun k ↦ hN (k + N) (Nat.le_add_left N k)
  have hshift := tendsto_add_atTop_nat N
  exact exists_multiplier_subseq_limit_of_tendsto hf_sm hg_sm hyBar hmfcq (hu_lim.comp hshift)
    (hy_lim.comp hshift) (fun k ↦ lowerSolSet_isLowerFeasible (hy_sol (k + N))) hs_mem
    ((hu_grad.comp hshift).congr fun k ↦ hs_grad k)

/-! ### Proposition 2.1(i): Inner Semicontinuity Case -/
/-- **Proposition 2.1(i)**: If `f` and `g_i` are `C^1`, `S` is inner semicontinuous at `xStar`
for `yStar ∈ S(xStar)`, and `HasLowerMFCQ xStar yStar` holds, then `P.lowerValue` is locally
Lipschitz at `xStar` and
`clarkeSubdiffVec P.lowerValue xStar ⊆ convexHull ℝ (P.valueSubgradSet xStar yStar)`. -/
theorem isLocallyLipschitzAt_and_clarkeSubdiff_subset_of_innerSemicontinuous
    {P : BilevelProgram d l m} (hf_sm : ContDiff ℝ 1 P.lowerObj)
    (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i))
    {xStar : EuclideanSpace ℝ (Fin d)} {yStar : EuclideanSpace ℝ (Fin l)}
    (hisc : P.IsInnerSemicontinuousAt xStar yStar) (hmfcq : P.HasLowerMFCQ xStar yStar) :
    VariationalAnalysis.IsLocallyLipschitzAt P.lowerValue xStar ∧
      clarkeSubdiffVec P.lowerValue xStar ⊆ convexHull ℝ (P.valueSubgradSet xStar yStar) := by
  have hyStar_feas := P.lowerSolSet_subset_feasibleSet xStar hisc.1
  obtain ⟨_, δ, _, M, hδ_pos, _, hM_pos, hcurve⟩ :=
    P.exists_strict_feasible_curve_of_hasLowerMFCQ hf_sm hg_sm hyStar_feas hmfcq
  have hsol_near : ∃ r > 0, r ≤ δ ∧ ∀ x ∈ Metric.ball xStar r,
      (P.lowerSolSet x ∩ Metric.ball yStar δ).Nonempty := by
    by_contra hnot; push Not at hnot
    have hseq : ∀ k : ℕ, ∃ x ∈ Metric.ball xStar (min δ ((k : ℝ) + 1)⁻¹),
        ¬ (P.lowerSolSet x ∩ Metric.ball yStar δ).Nonempty := fun k ↦ by
      obtain ⟨x, hx, hne⟩ := hnot (min δ ((k : ℝ) + 1)⁻¹) (lt_min hδ_pos (by positivity))
        (min_le_left _ _)
      exact ⟨x, hx, fun h ↦ by simp [hne] at h⟩
    choose xSeq hx_ball hx_empty using hseq
    obtain ⟨ySeq, hy_sol, hy_lim⟩ := hisc.2 xSeq
      (tendsto_ball_shrink_zero fun k ↦ (Metric.mem_ball.1 (hx_ball k)).trans_le (min_le_right _ _))
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hy_lim.eventually (Metric.ball_mem_nhds yStar hδ_pos))
    exact hx_empty k ⟨ySeq k, hy_sol k, hk k le_rfl⟩
  obtain ⟨r, hr_pos, hr_le, hsol_ball⟩ := hsol_near
  refine ⟨localLipschitzAt_of_one_sided_bound (Metric.ball_mem_nhds xStar hr_pos) hM_pos.le
    fun a ha b hb ↦ by
      obtain ⟨ya, hya_sol, hya_ball⟩ := hsol_ball a ha; obtain ⟨yb, hyb_sol, _⟩ := hsol_ball b hb
      obtain ⟨hy'_feas, hf_le⟩ := hcurve a (Metric.ball_subset_ball hr_le ha) b
        (Metric.ball_subset_ball hr_le hb) ya ⟨P.lowerSolSet_subset_feasibleSet a hya_sol, hya_ball⟩
      linarith [(lowerValue_eq_of_mem_lowerSolSet hya_sol).2.1,
        (lowerValue_eq_of_mem_lowerSolSet hyb_sol).2.1,
        ((P.mem_lowerSolSet_iff b yb).1 hyb_sol).2 _ hy'_feas], ?_⟩
  rw [clarkeSubdiffVec_def]; refine convexHull_mono fun v hv ↦ ?_
  rw [mem_bouligandSubdiff_iff] at hv; obtain ⟨uSeq, hu_lim, hu_diff, hu_grad⟩ := hv
  obtain ⟨ySeq, hy_sol, hy_lim⟩ := hisc.2 uSeq hu_lim
  exact bouligandSubdiff_mem_valueSubgradSet_of_seq hf_sm hg_sm hyStar_feas hmfcq hu_lim hy_lim
    hu_diff hu_grad hy_sol
    (by filter_upwards [Metric.ball_mem_nhds xStar hr_pos] with x hx
        obtain ⟨y, hy, _⟩ := hsol_ball x hx; exact ⟨y, P.lowerSolSet_subset_feasibleSet x hy⟩)
    (by filter_upwards [Metric.ball_mem_nhds xStar hr_pos] with x hx
        obtain ⟨_, hy, _⟩ := hsol_ball x hx; exact (lowerValue_eq_of_mem_lowerSolSet hy).1)

/-! ### Proposition 2.1(ii): Uniformly Bounded Feasible Set Case and Erratum Counterexample -/
/-- **Proposition 2.1(ii) (repaired subscript)**: If `f` and `g_i` are `C^1`, `Y(x)` is uniformly
bounded around `xStar`, `Y(xStar)` is nonempty, and `HasLowerMFCQ xStar y` holds for all
`y ∈ S(xStar)`, then `P.lowerValue` is locally Lipschitz at `xStar` and
`clarkeSubdiffVec P.lowerValue xStar ⊆ convexHull ℝ (⋃ y ∈ S(xStar), P.valueSubgradSet xStar y)`. -/
theorem isLocallyLipschitzAt_and_clarkeSubdiff_subset_of_uniformlyBounded
    {P : BilevelProgram d l m} (hf_sm : ContDiff ℝ 1 P.lowerObj)
    (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hub : P.IsUniformlyBoundedAround xStar)
    (hne : (P.lowerFeasibleSet xStar).Nonempty)
    (hmfcq : ∀ y ∈ P.lowerSolSet xStar, P.HasLowerMFCQ xStar y) :
    VariationalAnalysis.IsLocallyLipschitzAt P.lowerValue xStar ∧
      clarkeSubdiffVec P.lowerValue xStar ⊆
        convexHull ℝ (⋃ y ∈ P.lowerSolSet xStar, P.valueSubgradSet xStar y) := by
  classical
  obtain ⟨U, hU_nhds, hU_bdd⟩ := hub
  have hY_closed : ∀ x, IsClosed (P.lowerFeasibleSet x) := fun x ↦ by
    rw [show P.lowerFeasibleSet x = ⋂ i : Fin m, {y | P.lowerCon i (x, y) ≤ 0} by
      ext y; simp [mem_lowerFeasibleSet_iff, isLowerFeasible_def]]
    exact isClosed_iInter fun i ↦ isClosed_le
      ((hg_sm i).continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hY_compact : ∀ x ∈ U, IsCompact (P.lowerFeasibleSet x) := fun x hx ↦
    hU_bdd.subset (subset_biUnion_of_mem hx) |>.isCompact_closure.of_isClosed_subset
      (hY_closed x) subset_closure
  have hS_ne_of_feas : ∀ x ∈ U, (P.lowerFeasibleSet x).Nonempty →
      (P.lowerSolSet x).Nonempty := fun x hx hne_x ↦ by
    obtain ⟨y, hy_mem, hy_min⟩ := (hY_compact x hx).exists_isMinOn hne_x
      (hf_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨y, (P.mem_lowerSolSet_iff x y).2
      ⟨(P.mem_lowerFeasibleSet_iff x y).1 hy_mem, fun y' hy' ↦ hy_min hy'⟩⟩
  obtain ⟨yStar0, hyStar0_sol⟩ := hS_ne_of_feas xStar (mem_of_mem_nhds hU_nhds) hne
  have hyStar0_feas := P.lowerSolSet_subset_feasibleSet xStar hyStar0_sol
  obtain ⟨d₀, δ₀, C₀, _, hδ₀_pos, _, _, hcurve₀⟩ :=
    P.exists_strict_feasible_curve_of_hasLowerMFCQ hf_sm hg_sm hyStar0_feas
      (hmfcq yStar0 hyStar0_sol)
  have hfeas_near : ∀ᶠ x in 𝓝 xStar, (P.lowerFeasibleSet x).Nonempty := by
    filter_upwards [Metric.ball_mem_nhds xStar hδ₀_pos] with x hx
    exact ⟨yStar0 + (C₀ * ‖x - xStar‖) • d₀, (P.mem_lowerFeasibleSet_iff x _).2
      (hcurve₀ xStar (Metric.mem_ball_self hδ₀_pos) x hx yStar0
        ⟨hyStar0_feas, Metric.mem_ball_self hδ₀_pos⟩).1⟩
  have hS_near : ∀ᶠ x in 𝓝 xStar, (P.lowerSolSet x).Nonempty := by
    filter_upwards [hU_nhds, hfeas_near] with x hxU hxne using hS_ne_of_feas x hxU hxne
  have hS_compact : IsCompact (P.lowerSolSet xStar) :=
    (hY_compact xStar (mem_of_mem_nhds hU_nhds)).of_isClosed_subset (by
      rw [show P.lowerSolSet xStar = P.lowerFeasibleSet xStar ∩
          {y | P.lowerObj (xStar, y) ≤ P.lowerObj (xStar, yStar0)} by
        ext y; simp only [mem_lowerSolSet_iff, mem_inter_iff, mem_lowerFeasibleSet_iff,
          mem_ofPred_eq]
        exact ⟨fun ⟨hy, hm⟩ ↦ ⟨hy, hm yStar0 hyStar0_feas⟩, fun ⟨hy, hle⟩ ↦ ⟨hy, fun y' hy' ↦
          hle.trans (((P.mem_lowerSolSet_iff xStar yStar0).1 hyStar0_sol).2 y' hy')⟩⟩]
      exact (hY_closed xStar).inter (isClosed_le
        (hf_sm.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const))
      (P.lowerSolSet_subset_feasibleSet xStar)
  have husc : ∀ (xSeq : ℕ → Vec d) (ySeq : ℕ → Vec l), Tendsto xSeq atTop (𝓝 xStar) →
      (∀ k, ySeq k ∈ P.lowerSolSet (xSeq k)) → ∃ yBar ∈ P.lowerSolSet xStar,
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ ySeq (φ n)) atTop (𝓝 yBar) :=
    fun xSeq ySeq hx hy ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 <| (hx.eventually hU_nhds).mono fun k hk ↦
        subset_closure (mem_biUnion hk (P.lowerSolSet_subset_feasibleSet _ (hy k)))
      obtain ⟨yBar, _, φ, hφ_strict, hy_lim⟩ :=
        hU_bdd.isCompact_closure.tendsto_subseq (fun n ↦ hN (n + N) (Nat.le_add_left N n))
      let θ : ℕ → ℕ := fun n ↦ φ n + N
      have hθ_strict : StrictMono θ := fun a b hab ↦ Nat.add_lt_add_right (hφ_strict hab) N
      have hx_θ := hx.comp hθ_strict.tendsto_atTop; have hxy_θ := hx_θ.prodMk_nhds hy_lim
      have hyBar_feas : P.IsLowerFeasible xStar yBar := fun i ↦ le_of_tendsto
        (((hg_sm i).continuous.tendsto (xStar, yBar)).comp hxy_θ)
        (Filter.Eventually.of_forall fun n ↦ lowerSolSet_isLowerFeasible (hy (θ n)) i)
      have hy'_lim : Tendsto (fun n ↦ yStar0 + (C₀ * ‖xSeq (θ n) - xStar‖) • d₀) atTop
          (𝓝 yStar0) := by
        have hn := tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hx_θ.sub_const xStar)
        simpa using tendsto_const_nhds.add ((by simpa using hn.const_mul C₀ :
          Tendsto (fun n ↦ C₀ * ‖xSeq (θ n) - xStar‖) atTop (𝓝 0)).smul_const d₀)
      have hyBar_le := le_of_tendsto_of_tendsto
        ((hf_sm.continuous.tendsto (xStar, yBar)).comp hxy_θ)
        ((hf_sm.continuous.tendsto (xStar, yStar0)).comp (hx_θ.prodMk_nhds hy'_lim))
        ((hx_θ.eventually (Metric.ball_mem_nhds xStar hδ₀_pos)).mono fun n hn ↦
          ((P.mem_lowerSolSet_iff _ _).1 (hy (θ n))).2 _
            (hcurve₀ xStar (Metric.mem_ball_self hδ₀_pos) (xSeq (θ n)) hn yStar0
              ⟨hyStar0_feas, Metric.mem_ball_self hδ₀_pos⟩).1)
      exact ⟨yBar, (P.mem_lowerSolSet_iff xStar yBar).2 ⟨hyBar_feas, fun y' hy' ↦
        hyBar_le.trans (((P.mem_lowerSolSet_iff xStar yStar0).1 hyStar0_sol).2 y' hy')⟩,
        θ, hθ_strict, hy_lim⟩
  choose df δf Cf Mf hδf _ hMf hcf using fun y : P.lowerSolSet xStar ↦
    P.exists_strict_feasible_curve_of_hasLowerMFCQ hf_sm hg_sm
      (P.lowerSolSet_subset_feasibleSet xStar y.2) (hmfcq y.1 y.2)
  obtain ⟨T, hT_cov⟩ := hS_compact.elim_finite_subcover
    (fun y : P.lowerSolSet xStar ↦ Metric.ball y.1 (δf y)) (fun _ ↦ Metric.isOpen_ball)
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hδf ⟨y, hy⟩)⟩
  let O_sol : Set (Vec l) := ⋃ y ∈ T, Metric.ball y.1 (δf y)
  have husc_open : ∀ᶠ x in 𝓝 xStar, P.lowerSolSet x ⊆ O_sol := by
    by_contra hnot
    choose xSeq hx_ball hx_nsub using fun k : ℕ ↦ Filter.frequently_iff.1
      (Filter.not_eventually.1 hnot)
      (Metric.ball_mem_nhds xStar (inv_pos.2 (Nat.cast_add_one_pos k)))
    choose ySeq hy_sol hy_nout using fun k ↦ Set.not_subset.1 (hx_nsub k)
    obtain ⟨yBar, hyBar_sol, φ, _, hy_lim⟩ :=
      husc xSeq ySeq (tendsto_ball_shrink_zero hx_ball) hy_sol
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hy_lim.eventually
      ((isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).mem_nhds (hT_cov hyBar_sol)))
    exact hy_nout (φ n) (hn n le_rfl)
  let r_ball : ℝ := if hT : T.Nonempty then T.inf' hT fun y ↦ δf y else δ₀
  have hr_pos : 0 < r_ball := if hT : T.Nonempty then by
    rw [show r_ball = _ from dite_eq_left hT]; exact (Finset.lt_inf'_iff hT).2 fun y _ ↦ hδf y
  else by rw [show r_ball = δ₀ from dite_eq_right hT]; exact hδ₀_pos
  let M_bd : ℝ := (∑ y ∈ T, Mf y) + 1
  refine ⟨localLipschitzAt_of_one_sided_bound (Filter.inter_mem (Filter.inter_mem
    (Metric.ball_mem_nhds xStar hr_pos) husc_open) hS_near)
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun y _ ↦ (hMf y).le) zero_lt_one).le
    fun a ha b hb ↦ by
      obtain ⟨ya, hya_sol⟩ := ha.2; obtain ⟨yb, hyb_sol⟩ := hb.2
      have hya_O := ha.1.2 hya_sol; simp only [O_sol, mem_iUnion] at hya_O
      obtain ⟨yT, hyT, hya_ball⟩ := hya_O
      have hr_le : r_ball ≤ δf yT := by
        rw [show r_ball = _ from dite_eq_left ⟨yT, hyT⟩]; exact Finset.inf'_le (f := δf) hyT
      obtain ⟨hy'_feas, hf_le⟩ := hcf yT a (Metric.ball_subset_ball hr_le ha.1.1) b
        (Metric.ball_subset_ball hr_le hb.1.1) ya
        ⟨P.lowerSolSet_subset_feasibleSet a hya_sol, hya_ball⟩
      have hM_le : Mf yT ≤ M_bd := by
        have := Finset.single_le_sum (fun y _ ↦ (hMf y).le) hyT; dsimp [M_bd]; linarith
      nlinarith [(lowerValue_eq_of_mem_lowerSolSet hya_sol).2.1,
        (lowerValue_eq_of_mem_lowerSolSet hyb_sol).2.1,
        ((P.mem_lowerSolSet_iff b yb).1 hyb_sol).2 _ hy'_feas, norm_nonneg (b - a)], ?_⟩
  rw [clarkeSubdiffVec_def]; refine convexHull_mono fun v hv ↦ ?_
  rw [mem_bouligandSubdiff_iff] at hv; obtain ⟨uSeq, hu_lim, hu_diff, hu_grad⟩ := hv
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hu_lim.eventually hS_near)
  let u₀ : ℕ → Vec d := fun k ↦ uSeq (k + N₀)
  have hu₀_lim : Tendsto u₀ atTop (𝓝 xStar) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  choose ySeq hy_sol using fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  obtain ⟨yBar, hyBar_sol, φ, hφ_strict, hy_lim⟩ := husc u₀ ySeq hu₀_lim hy_sol
  have hθ_strict : StrictMono (fun n ↦ φ n + N₀) := fun a b hab ↦
    Nat.add_lt_add_right (hφ_strict hab) N₀
  exact mem_biUnion hyBar_sol (bouligandSubdiff_mem_valueSubgradSet_of_seq hf_sm hg_sm
    (lowerSolSet_isLowerFeasible hyBar_sol) (hmfcq yBar hyBar_sol)
    (hu₀_lim.comp hφ_strict.tendsto_atTop) hy_lim (fun n ↦ hu_diff (φ n + N₀))
    (hu_grad.comp hθ_strict.tendsto_atTop) (fun n ↦ hy_sol (φ n)) hfeas_near
    (hS_near.mono fun _ ⟨_, hy⟩ ↦ (lowerValue_eq_of_mem_lowerSolSet hy).1))

end BilevelProgram

private abbrev R1 := Vec 1
private noncomputable def r1 (c : ℝ) : R1 := WithLp.toLp 2 ![c]
private lemma r1_single (s : ℝ) : r1 s = s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext j; fin_cases j; simp [r1]
private noncomputable def proj0R1 : R1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
private lemma gradient_eq_r1_of_hasFDerivAt {φ : R1 → ℝ} {y : R1} {c : ℝ}
    (hf : HasFDerivAt φ (c • proj0R1) y) : gradient φ y = r1 c := by
  ext j; fin_cases j
  have h1 : fderiv ℝ φ y (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      ⟪gradient φ y, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, hf.fderiv] at h1
  simp [proj0R1] at h1; exact h1.symm
private noncomputable def counterexampleP : BilevelProgram 1 1 2 where
  upperObj _ := 0; lowerObj p := ((p.2 0) ^ 2 - 1) ^ 2 + (p.1 0) * (p.2 0)
  lowerCon i p := Fin.cases (p.2 0 - 1) (fun _ ↦ -p.2 0 - 1) i
private lemma counterexampleP_con_fderiv (i : Fin 2) (x y : R1) :
    HasFDerivAt (fun y' : R1 ↦ counterexampleP.lowerCon i (x, y'))
      ((if i = 0 then (1 : ℝ) else -1) • proj0R1) y := by
  fin_cases i
  · change HasFDerivAt (fun y' : R1 ↦ proj0R1 y' - 1) ((1 : ℝ) • proj0R1) y
    simpa using proj0R1.hasFDerivAt.sub_const (1 : ℝ)
  · change HasFDerivAt (fun y' : R1 ↦ -proj0R1 y' - 1) ((-1 : ℝ) • proj0R1) y
    simpa using proj0R1.hasFDerivAt.neg.sub_const (1 : ℝ)
private lemma counterexampleP_isSmooth : counterexampleP.IsSmooth := by
  have hcx : ContDiff ℝ 1 (fun p : R1 × R1 ↦ p.1 0) := proj0R1.contDiff.comp contDiff_fst
  have hcy : ContDiff ℝ 1 (fun p : R1 × R1 ↦ p.2 0) := proj0R1.contDiff.comp contDiff_snd
  refine ⟨contDiff_const, ((hcy.pow 2).sub contDiff_const).pow 2 |>.add (hcx.mul hcy),
    fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact hcy.sub contDiff_const
    · exact hcy.neg.sub contDiff_const
  · have heq : (fun p : R1 × R1 ↦ grad₂ counterexampleP.lowerObj p.1 p.2) = fun p ↦
        (EuclideanSpace.equiv (Fin 1) ℝ).symm
          ![(2 * ((p.2 0) ^ 2 - 1) * (2 * (p.2 0) ^ 1)) + p.1 0] := by
      ext p i; fin_cases i
      have hd : HasFDerivAt (fun y : R1 ↦ counterexampleP.lowerObj (p.1, y))
          (((2 * ((p.2 0) ^ 2 - 1) * (2 * (p.2 0) ^ 1)) + p.1 0) • proj0R1) p.2 := by
        change HasFDerivAt (fun y : R1 ↦ (proj0R1 y ^ 2 - 1) ^ 2 + p.1.ofLp 0 * proj0R1 y) _ p.2
        convert (((proj0R1.hasFDerivAt.pow 2).sub_const (1 : ℝ)).pow 2).add
          (proj0R1.hasFDerivAt.const_mul (p.1.ofLp 0)) using 1; ext v; simp [proj0R1]; ring
      rw [grad₂_def, gradient_eq_r1_of_hasFDerivAt hd]; rfl
    rw [heq]; exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp <| contDiff_pi.2 fun i ↦ by
      fin_cases i; exact (((contDiff_const.mul ((hcy.pow 2).sub contDiff_const)).mul
        (contDiff_const.mul (hcy.pow 1))).add hcx)
  · have hc : (fun p : R1 × R1 ↦ grad₂ (counterexampleP.lowerCon i) p.1 p.2) =
        fun _ ↦ r1 (if i = 0 then 1 else -1) := funext fun p ↦ by
      rw [grad₂_def, gradient_eq_r1_of_hasFDerivAt (counterexampleP_con_fderiv i p.1 p.2)]
    rw [hc]; exact contDiff_const
private lemma counterexampleP_feas_iff (x y : R1) :
    y ∈ counterexampleP.lowerFeasibleSet x ↔ -1 ≤ y 0 ∧ y 0 ≤ 1 := by
  rw [counterexampleP.mem_lowerFeasibleSet_iff, counterexampleP.isLowerFeasible_def,
    Fin.forall_fin_two]
  change (y.ofLp 0 - 1 ≤ 0 ∧ -y.ofLp 0 - 1 ≤ 0) ↔ -1 ≤ y.ofLp 0 ∧ y.ofLp 0 ≤ 1
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma counterexampleP_norm_eq (z : R1) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private lemma counterexampleP_lowerValue (x : R1) : counterexampleP.lowerValue x = -|x 0| := by
  have hvm1 : counterexampleP.lowerObj (x, r1 (-1)) = -x 0 := by dsimp [counterexampleP, r1]; ring
  have hvp1 : counterexampleP.lowerObj (x, r1 1) = x 0 := by dsimp [counterexampleP, r1]; ring
  let yx : R1 := if 0 ≤ x 0 then r1 (-1) else r1 1
  have hyx_sol : yx ∈ counterexampleP.lowerSolSet x := by
    rw [counterexampleP.mem_lowerSolSet_iff]
    refine ⟨(counterexampleP.mem_lowerFeasibleSet_iff x yx).1 ((counterexampleP_feas_iff x yx).2
      (by dsimp [yx]; split_ifs <;> simp [r1])), fun y' hy' ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := (counterexampleP_feas_iff x y').1
      ((counterexampleP.mem_lowerFeasibleSet_iff x y').2 hy')
    have hxy' : -|x 0| ≤ x 0 * y' 0 := (neg_le_neg (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨hlo, hhi⟩))).trans
      (neg_abs_le _)
    have hsq : 0 ≤ ((y' 0) ^ 2 - 1) ^ 2 := sq_nonneg _
    dsimp [yx]; split_ifs with hx0
    · rw [hvm1]; rw [abs_of_nonneg hx0] at hxy'; dsimp [counterexampleP]; linarith
    · push Not at hx0; rw [hvp1]; rw [abs_of_neg hx0] at hxy'; dsimp [counterexampleP]; linarith
  rw [(BilevelProgram.lowerValue_eq_of_mem_lowerSolSet hyx_sol).2.1]
  dsimp [yx]; split_ifs with hx0
  · rw [hvm1, abs_of_nonneg hx0]
  · push Not at hx0; rw [hvp1, abs_of_neg hx0, neg_neg]
private lemma counterexampleP_lowerSolSet0 : counterexampleP.lowerSolSet 0 = {r1 (-1), r1 1} := by
  ext y; rw [counterexampleP.mem_lowerSolSet_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have h1 : (y.ofLp 0) ^ 2 - 1 = 0 := by
      simpa [counterexampleP, r1] using hmin (r1 1)
        ((counterexampleP.mem_lowerFeasibleSet_iff 0 _).1
          ((counterexampleP_feas_iff 0 _).2 (by simp [r1])))
    rcases mul_eq_zero.1 (show (y 0 - 1) * (y 0 + 1) = 0 by linear_combination h1) with h1' | hm1
    · right; ext i; fin_cases i; change y 0 = 1; linarith
    · left; ext i; fin_cases i; change y 0 = -1; linarith
  · rintro (rfl | rfl) <;>
      refine ⟨(counterexampleP.mem_lowerFeasibleSet_iff 0 _).1
        ((counterexampleP_feas_iff 0 _).2 (by simp [r1])), fun y' _ ↦ ?_⟩ <;>
      · have := sq_nonneg ((y' 0) ^ 2 - 1); dsimp [counterexampleP]; simp [r1]; linarith
private lemma counterexampleP_mem_clarkeSubdiff0 {c : ℝ} (hc : c = -1 ∨ c = 1) :
    r1 c ∈ clarkeSubdiffVec counterexampleP.lowerValue 0 := by
  apply bouligandSubdiff_subset_clarkeSubdiffVec; rw [mem_bouligandSubdiff_iff]
  let uSeq : ℕ → R1 := fun k ↦ r1 ((-c) * (((k : ℝ) + 1)⁻¹ / 2))
  have hu_lim : Tendsto uSeq atTop (𝓝 0) := tendsto_ball_shrink_zero fun k ↦ by
    rw [Metric.mem_ball, dist_zero_right, counterexampleP_norm_eq]
    have hc_abs : |-c| = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hk_inv : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (Nat.cast_add_one_pos k)
    change |(-c) * (((k : ℝ) + 1)⁻¹ / 2)| < _
    rw [abs_mul, hc_abs, one_mul, abs_of_pos (half_pos hk_inv)]; exact half_lt_self hk_inv
  have hev_lin : ∀ k : ℕ, counterexampleP.lowerValue =ᶠ[𝓝 (uSeq k)] fun z ↦ c * z 0 := fun k ↦ by
    filter_upwards [Metric.ball_mem_nhds (uSeq k)
      (half_pos (half_pos (inv_pos.2 (Nat.cast_add_one_pos k))))] with z hz
    rw [Metric.mem_ball, dist_eq_norm, counterexampleP_norm_eq] at hz
    have huk0 : uSeq k 0 = (-c) * (((k : ℝ) + 1)⁻¹ / 2) := rfl
    rw [counterexampleP_lowerValue]
    rcases hc with rfl | rfl
    · norm_num at huk0; rw [PiLp.sub_apply, abs_lt] at hz; rw [abs_of_pos (by linarith)]; ring
    · norm_num at huk0; rw [PiLp.sub_apply, abs_lt] at hz; rw [abs_of_neg (by linarith)]; ring
  refine ⟨uSeq, hu_lim, fun k ↦
    (proj0R1.hasFDerivAt.const_mul c).differentiableAt.congr_of_eventuallyEq (hev_lin k), ?_⟩
  simp_rw [fun k ↦ gradient_eq_r1_of_hasFDerivAt
    ((proj0R1.hasFDerivAt.const_mul c).congr_of_eventuallyEq (hev_lin k))]
  exact tendsto_const_nhds

/-- Concrete counterexample to the fixed-subscript formula `∂^c V(x^*) ⊆ co W_{y^*}(x^*)` printed
in Proposition 2.1(ii) (`SPALapproxVP-251019.tex`, line 724, `arXiv:2510.16818v1`). -/
theorem prop2_1_ii_fixed_subscript_counterexample :
    ∃ (P : BilevelProgram 1 1 2),
      P.IsSmooth ∧ P.IsUniformlyBoundedAround 0 ∧ (P.lowerFeasibleSet 0).Nonempty ∧
      (∀ y ∈ P.lowerSolSet 0, P.HasLowerMFCQ 0 y) ∧
      P.lowerSolSet 0 = {WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1]} ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), |x 0| ≤ 2 → P.lowerValue x = -|x 0|) ∧
      WithLp.toLp 2 ![-1] ∈ clarkeSubdiffVec P.lowerValue 0 ∧
      WithLp.toLp 2 ![1] ∈ clarkeSubdiffVec P.lowerValue 0 ∧
      ∀ yStar ∈ P.lowerSolSet 0,
        ¬ (clarkeSubdiffVec P.lowerValue 0 ⊆ convexHull ℝ (P.valueSubgradSet 0 yStar)) := by
  refine ⟨counterexampleP, counterexampleP_isSmooth,
    (counterexampleP.isUniformlyBoundedAround_def 0).2 ⟨Set.univ, Filter.univ_mem,
      (Metric.isBounded_closedBall (x := (0 : R1)) (r := 1)).subset fun y hy ↦ by
        simp only [mem_iUnion, mem_univ, exists_true_left] at hy
        obtain ⟨x, hx⟩ := hy; obtain ⟨hlo, hhi⟩ := (counterexampleP_feas_iff x y).1 hx
        rw [Metric.mem_closedBall, dist_zero_right, counterexampleP_norm_eq]
        exact abs_le.2 ⟨hlo, hhi⟩⟩,
    ⟨r1 0, (counterexampleP_feas_iff 0 _).2 (by simp [r1])⟩, fun y hy ↦ by
      rw [counterexampleP_lowerSolSet0, mem_insert_iff, mem_singleton_iff] at hy
      rw [counterexampleP.hasLowerMFCQ_iff_exists_neg]
      rcases hy with rfl | rfl
      · refine ⟨r1 1, fun i hi ↦ ?_⟩; rw [counterexampleP.mem_activeSet_iff] at hi; fin_cases i
        · change (r1 (-1)).ofLp 0 - 1 = 0 at hi; simp [r1] at hi; norm_num at hi
        · change ⟪counterexampleP.lowerConGradY 1 0 (r1 (-1)), r1 1⟫_ℝ < 0
          rw [counterexampleP.lowerConGradY_def, grad₂_def,
            gradient_eq_r1_of_hasFDerivAt (counterexampleP_con_fderiv 1 0 (r1 (-1)))]
          simp only [one_ne_zero, ↓reduceIte]; rw [r1_single (-1), r1_single 1]; simp
      · refine ⟨r1 (-1), fun i hi ↦ ?_⟩; rw [counterexampleP.mem_activeSet_iff] at hi; fin_cases i
        · change ⟪counterexampleP.lowerConGradY 0 0 (r1 1), r1 (-1)⟫_ℝ < 0
          rw [counterexampleP.lowerConGradY_def, grad₂_def,
            gradient_eq_r1_of_hasFDerivAt (counterexampleP_con_fderiv 0 0 (r1 1))]
          simp only [↓reduceIte]; rw [r1_single 1, r1_single (-1)]; simp
        · change -(r1 1).ofLp 0 - 1 = 0 at hi; simp [r1] at hi; norm_num at hi,
    counterexampleP_lowerSolSet0, fun x _ ↦ counterexampleP_lowerValue x,
    counterexampleP_mem_clarkeSubdiff0 (Or.inl rfl),
    counterexampleP_mem_clarkeSubdiff0 (Or.inr rfl), fun yStar hyStar hsub ↦ ?_⟩
  have hco_sub : convexHull ℝ (counterexampleP.valueSubgradSet 0 yStar) ⊆ {r1 (yStar 0)} :=
    convexHull_min (fun v hv ↦ by
      obtain ⟨s, _, rfl⟩ := (counterexampleP.mem_valueSubgradSet_iff 0 yStar v).1 hv
      have hgx : counterexampleP.lowerGradX 0 yStar = r1 (yStar 0) := by
        rw [counterexampleP.lowerGradX_def, grad₁_def]; refine gradient_eq_r1_of_hasFDerivAt ?_
        change HasFDerivAt
          (fun x' : R1 ↦ ((yStar.ofLp 0) ^ 2 - 1) ^ 2 + proj0R1 x' * yStar.ofLp 0) _ 0
        simpa using (proj0R1.hasFDerivAt.mul_const (yStar.ofLp 0)).const_add
          (((yStar.ofLp 0) ^ 2 - 1) ^ 2)
      have hgcx : ∀ i : Fin 2, counterexampleP.lowerConGradX i 0 yStar = 0 := fun i ↦ by
        rw [counterexampleP.lowerConGradX_def, grad₁_def]
        rw [show (fun x' ↦ counterexampleP.lowerCon i (x', yStar)) =
          fun _ ↦ counterexampleP.lowerCon i (0, yStar) by ext x'; fin_cases i <;> rfl]; simp
      rw [mem_singleton_iff, hgx]; simp [hgcx]) (convex_singleton _)
  rw [counterexampleP_lowerSolSet0, mem_insert_iff, mem_singleton_iff] at hyStar
  rcases hyStar with rfl | rfl
  · have h0 := congrArg (fun z : R1 ↦ z 0)
      (mem_singleton_iff.1 (hco_sub (hsub (counterexampleP_mem_clarkeSubdiff0 (Or.inr rfl)))))
    simp [r1] at h0; norm_num at h0
  · have h0 := congrArg (fun z : R1 ↦ z 0)
      (mem_singleton_iff.1 (hco_sub (hsub (counterexampleP_mem_clarkeSubdiff0 (Or.inl rfl)))))
    simp [r1] at h0; norm_num at h0

/-! ### Proposition 2.1(iii) and Singleton-Multiplier Regularity Bridge -/
private lemma sum_ite_active {m : ℕ} (A : Finset (Fin m)) (g : A → ℝ) (h : Fin m → ℝ) :
    ∑ i : Fin m, (if hi : i ∈ A then g ⟨i, hi⟩ else 0) * h i = ∑ i : A, g i * h i.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  have hnotA : ∑ i ∈ Finset.filter (fun x ↦ x ∉ A) Finset.univ,
      (if hi : i ∈ A then g ⟨i, hi⟩ else 0) * h i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [dite_eq_right (Finset.mem_filter.1 hi).2, zero_mul]
  rw [hnotA, add_zero]
  exact Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.1 hi).2⟩ : A))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun i hi ↦ by rw [dite_eq_left (Finset.mem_filter.1 hi).2])
private lemma tendsto_slope_line_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {z₀ z : E} (hdiff : DifferentiableAt ℝ φ z₀) :
    Tendsto (slope (φ ∘ fun t : ℝ ↦ z₀ + t • (z - z₀)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ φ z₀ (z - z₀))) := by
  have hγ : HasDerivAt (fun t : ℝ ↦ z₀ + t • (z - z₀)) (z - z₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - z₀)).const_add z₀
  have hf0 : HasFDerivAt φ (fderiv ℝ φ z₀) (z₀ + (0 : ℝ) • (z - z₀)) := by
    simpa using hdiff.hasFDerivAt
  exact (hasDerivAt_iff_tendsto_slope.1 (hf0.comp_hasDerivAt 0 hγ)).mono_left
    (nhdsWithin_mono 0 fun (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) ↦ (ne_of_gt hx : x ∈ ({0} : Set ℝ)ᶜ))
private lemma convexOn_fderiv_le_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {φ : E → ℝ} (hcv : ConvexOn ℝ U φ) {z₀ z : E} (hz₀ : z₀ ∈ U) (hz : z ∈ U)
    (hdiff : DifferentiableAt ℝ φ z₀) : fderiv ℝ φ z₀ (z - z₀) ≤ φ z - φ z₀ := by
  refine le_of_tendsto (tendsto_slope_line_zero hdiff) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, zero_smul, add_zero, sub_zero,
    div_le_iff₀ ht0]
  have hq := hcv.2 hz₀ hz (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
  rw [← add_smul_sub_eq, smul_eq_mul, smul_eq_mul] at hq; linarith
private lemma quasiconvex_fderiv_nonpos_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hq : QuasiconvexOn ℝ Set.univ φ) {z₀ z : E}
    (hdiff : DifferentiableAt ℝ φ z₀) (hle : φ z ≤ φ z₀) : fderiv ℝ φ z₀ (z - z₀) ≤ 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨t, ⟨ht_pos, ht_lt1⟩, ht_sl⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
    ((tendsto_slope_line_zero hdiff).eventually (lt_mem_nhds hnot))).exists
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, zero_smul, add_zero, sub_zero,
    div_pos_iff_of_pos_right ht_pos] at ht_sl
  have hq_le := (quasiconvexOn_iff_le_max.1 hq).2 (mem_univ z₀) (mem_univ z)
    (sub_nonneg.2 ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
  rw [← add_smul_sub_eq, max_eq_left hle] at hq_le; linarith
namespace BilevelProgram
variable {d l m : ℕ}
private lemma comb_mem_lowerFeasibleSet_of_quasiconvex {P : BilevelProgram d l m}
    (hg : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i)) {x₁ x₂ : Vec d} {y₁ y₂ : Vec l}
    (hy₁ : y₁ ∈ P.lowerFeasibleSet x₁) (hy₂ : y₂ ∈ P.lowerFeasibleSet x₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • y₁ + b • y₂ ∈ P.lowerFeasibleSet (a • x₁ + b • x₂) := by
  rw [P.mem_lowerFeasibleSet_iff, P.isLowerFeasible_def]; intro i
  rw [show (a • x₁ + b • x₂, a • y₁ + b • y₂) = a • (x₁, y₁) + b • (x₂, y₂) by ext <;> simp]
  exact ((hg i 0) ⟨mem_univ _, (P.isLowerFeasible_def x₁ y₁).1
    ((P.mem_lowerFeasibleSet_iff x₁ y₁).1 hy₁) i⟩ ⟨mem_univ _,
    (P.isLowerFeasible_def x₂ y₂).1 ((P.mem_lowerFeasibleSet_iff x₂ y₂).1 hy₂) i⟩ ha hb hab).2
/-- **Proposition 2.1(iii) (epigraph convexity)**: if `f` is convex and each `g_i` is
quasiconvex, then `epigraphSet P.lowerValueEReal` is convex. -/
theorem convex_epigraphSet_lowerValueEReal (P : BilevelProgram d l m)
    (hf : ConvexOn ℝ Set.univ P.lowerObj) (hg : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i)) :
    Convex ℝ (VariationalAnalysis.epigraphSet P.lowerValueEReal) := by
  rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
  rw [VariationalAnalysis.mem_epigraphSet_iff, lowerValueEReal_def] at hr₁ hr₂ ⊢
  rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk]; dsimp only at hr₁ hr₂ ⊢
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (EReal.tendsto_coe.2 <| by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)))
    (Filter.Eventually.of_forall fun k : ℕ ↦ ?_)
  let δ : ℝ := ((k : ℝ) + 1)⁻¹ / 2
  have hδ : 0 < δ := half_pos (inv_pos.2 (Nat.cast_add_one_pos k))
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_lt⟩ := sInf_lt_iff.1
    (hr₁.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith : r₁ < r₁ + δ)))
  obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hy₂_lt⟩ := sInf_lt_iff.1
    (hr₂.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith : r₂ < r₂ + δ)))
  rw [EReal.coe_lt_coe_iff] at hy₁_lt hy₂_lt
  refine (sInf_le (mem_image_of_mem _
    (comb_mem_lowerFeasibleSet_of_quasiconvex hg hy₁ hy₂ ha hb hab))).trans
    (EReal.coe_le_coe_iff.2 ?_)
  rw [show (a • x₁ + b • x₂, a • y₁ + b • y₂) = a • (x₁, y₁) + b • (x₂, y₂) by ext <;> simp]
  have hcv := hf.2 (mem_univ (x₁, y₁)) (mem_univ (x₂, y₂)) ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hcv
  have hsum : a * (r₁ + δ) + b * (r₂ + δ) = a * r₁ + b * r₂ + δ := by
    rw [show a * (r₁ + δ) + b * (r₂ + δ) = a * r₁ + b * r₂ + (a + b) * δ by ring, hab, one_mul]
  have h2δ : δ ≤ ((k : ℝ) + 1)⁻¹ := by dsimp [δ] at hδ ⊢; linarith
  nlinarith [mul_le_mul_of_nonneg_left hy₁_lt.le ha, mul_le_mul_of_nonneg_left hy₂_lt.le hb]

/-- **Proposition 2.1(iii) (extended-real convex subdifferential)**: under convexity of `f`,
quasiconvexity of `g_i`, `y^* ∈ S(x^*)`, and joint Abadie CQ, `epigraphSet V` is convex and the
extended-real convex subdifferential of `lowerValueEReal` at `x^*` equals `W_{y^*}(x^*)`. -/
theorem convex_epigraphSet_and_subdifferential_eq_of_jointQuasiconvex_abadie
    (P : BilevelProgram d l m) (hf_sm : ContDiff ℝ 1 P.lowerObj)
    (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i)) (hf_cvx : ConvexOn ℝ Set.univ P.lowerObj)
    (hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i))
    {xStar : EuclideanSpace ℝ (Fin d)} {yStar : EuclideanSpace ℝ (Fin l)}
    (hyStar : yStar ∈ P.lowerSolSet xStar) (habadie : P.HasJointLowerAbadieCQ xStar yStar) :
    Convex ℝ (VariationalAnalysis.epigraphSet P.lowerValueEReal) ∧
      {v : EuclideanSpace ℝ (Fin d) | ∀ x,
        ((P.lowerValue xStar + ⟪v, x - xStar⟫_ℝ : ℝ) : EReal) ≤ P.lowerValueEReal x} =
        P.valueSubgradSet xStar yStar := by
  refine ⟨P.convex_epigraphSet_lowerValueEReal hf_cvx hg_qcvx, ?_⟩
  have hV_star := (lowerValue_eq_of_mem_lowerSolSet hyStar).2.1
  have hyStar_feas : P.toJointLowerNLP.IsFeasible (xStar, yStar) :=
    (P.toJointLowerNLP_isFeasible_iff (xStar, yStar)).2
      (P.lowerSolSet_subset_feasibleSet xStar hyStar)
  ext v; simp only [mem_ofPred_eq]; constructor
  · intro hv
    let Ψ : Vec d × Vec l → ℝ := fun p ↦ P.lowerObj p - ⟪v, p.1 - xStar⟫_ℝ
    have hΨ_min : IsLocalMinOn Ψ P.toJointLowerNLP.feasibleSet (xStar, yStar) :=
      IsMinOn.isLocalMinOn fun p hp ↦ by
        have hle := EReal.coe_le_coe_iff.1 ((hv p.1).trans (by
          rw [lowerValueEReal_def]
          exact sInf_le ⟨p.2, (P.toJointLowerNLP_isFeasible_iff p).1 hp, rfl⟩))
        dsimp [Ψ]; rw [sub_self, inner_zero_right, sub_zero, ← hV_star]; linarith
    let L_v : StrongDual ℝ (Vec d × Vec l) :=
      (InnerProductSpace.toDual ℝ (Vec d) v).comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec l))
    have hΨ_diff : HasFDerivAt Ψ (fderiv ℝ P.lowerObj (xStar, yStar) - L_v) (xStar, yStar) :=
      (hf_sm.differentiable one_ne_zero (xStar, yStar)).hasFDerivAt.sub (by
        convert L_v.hasFDerivAt.sub_const ⟪v, xStar⟫_ℝ using 1; ext p; simp [L_v, inner_sub_right])
    have hnorm := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      hyStar_feas hΨ_min hΨ_diff
    obtain ⟨c, hc_nn, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg
      (fun i : P.activeSet xStar yStar ↦ fderiv ℝ (P.toJointLowerNLP.ineqCon i.1) (xStar, yStar))
      (fderiv ℝ Ψ (xStar, yStar)) fun w hw ↦ by
        rw [hΨ_diff.fderiv]
        simpa using VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
          hnorm <| (P.hasJointLowerAbadieCQ_def xStar yStar).1 habadie ▸ ⟨fun i ↦ i.elim0,
            fun j hj ↦ by rw [P.toJointLowerNLP_activeSet, Finset.mem_coe] at hj; exact hw ⟨j, hj⟩⟩
    let s : Vec m := (EuclideanSpace.equiv (Fin m) ℝ).symm
      fun i ↦ if hi : i ∈ P.activeSet xStar yStar then c ⟨i, hi⟩ else 0
    have hs_at : ∀ i : Fin m, s i = if hi : i ∈ P.activeSet xStar yStar then c ⟨i, hi⟩ else 0 :=
      fun _ ↦ rfl
    obtain ⟨hkktY, hv_eq⟩ := kkt_eq_of_joint_fderiv_sum
      (hf_sm.differentiable one_ne_zero (xStar, yStar))
      (fun i ↦ (hg_sm i).differentiable one_ne_zero (xStar, yStar)) (v := v) (s := s) fun dx dy ↦ by
      have h1 := congrArg (fun L : StrongDual ℝ _ ↦ L (dx, dy)) hcsum
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul] at h1
      simp_rw [show ∀ j, fderiv ℝ (P.toJointLowerNLP.ineqCon j) (xStar, yStar) (dx, dy) =
          -fderiv ℝ (P.lowerCon j) (xStar, yStar) (dx, dy) from fun j ↦ by
        rw [show fderiv ℝ (P.toJointLowerNLP.ineqCon j) (xStar, yStar) =
          -fderiv ℝ (P.lowerCon j) (xStar, yStar) from fderiv_neg_fun _ _, neg_apply],
        mul_neg, Finset.sum_neg_distrib] at h1
      have hbij := sum_ite_active (P.activeSet xStar yStar) c
        (fun i ↦ fderiv ℝ (P.lowerCon i) (xStar, yStar) (dx, dy))
      simp_rw [← hs_at] at hbij; rw [← hbij, hΨ_diff.fderiv] at h1
      simp only [sub_apply, L_v, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        InnerProductSpace.toDual_apply_apply] at h1; linarith
    exact (P.mem_valueSubgradSet_iff xStar yStar v).2 ⟨s,
      (P.mem_lowerMultiplierSet_iff xStar yStar s).2 ⟨hkktY,
        fun i ↦ if hi : i ∈ P.activeSet xStar yStar then
          by rw [hs_at, dite_eq_left hi]; exact hc_nn ⟨i, hi⟩
        else by rw [hs_at, dite_eq_right hi],
        Finset.sum_eq_zero fun i _ ↦ if hi : i ∈ P.activeSet xStar yStar then
          by rw [(P.mem_activeSet_iff xStar yStar i).1 hi, zero_mul]
        else by rw [hs_at, dite_eq_right hi, mul_zero]⟩, hv_eq⟩
  · intro hv x; obtain ⟨s, hs_mem, rfl⟩ := (P.mem_valueSubgradSet_iff xStar yStar v).1 hv
    obtain ⟨_, hkkt_y, hs_nn, hs_comp⟩ := (P.isLowerKKTPair_iff xStar yStar s).1
      ((P.isLowerKKTPair_def xStar yStar s).2 ⟨lowerSolSet_isLowerFeasible hyStar, hs_mem⟩)
    rw [lowerValueEReal_def]; refine le_sInf ?_; rintro _ ⟨y, hy_feas, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hf_sub := convexOn_fderiv_le_sub hf_cvx (mem_univ (xStar, yStar)) (mem_univ (x, y))
      (hf_sm.differentiable one_ne_zero (xStar, yStar))
    have hg_nonpos : ∑ i : Fin m,
        s i * fderiv ℝ (P.lowerCon i) (xStar, yStar) ((x, y) - (xStar, yStar)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ if hi : i ∈ P.activeSet xStar yStar then
        mul_nonpos_of_nonneg_of_nonpos (hs_nn i) (quasiconvex_fderiv_nonpos_of_le (hg_qcvx i)
          ((hg_sm i).differentiable one_ne_zero (xStar, yStar)) (by
            rw [(P.mem_activeSet_iff xStar yStar i).1 hi]
            exact (P.isLowerFeasible_def x y).1 ((P.mem_lowerFeasibleSet_iff x y).1 hy_feas) i))
      else by
        rw [(mul_eq_zero.1 (hs_comp i)).resolve_right (by rwa [mem_activeSet_iff] at hi), zero_mul]
    have hdiff_pair : (x, y) - (xStar, yStar) = (x - xStar, y - yStar) := rfl
    rw [hdiff_pair, fderiv_prod_eq_inner_grad (hf_sm.differentiable one_ne_zero (xStar, yStar))
      (x - xStar) (y - yStar), ← lowerGradX_def, ← lowerGradY_def] at hf_sub
    simp_rw [hdiff_pair,
      fderiv_prod_eq_inner_grad ((hg_sm _).differentiable one_ne_zero (xStar, yStar))
        (x - xStar) (y - yStar), ← lowerConGradX_def, ← lowerConGradY_def,
      mul_add, Finset.sum_add_distrib] at hg_nonpos
    have hy_orth := congrArg (⟪·, y - yStar⟫_ℝ) hkkt_y
    rw [kktMapY_def, inner_add_left, sum_inner, inner_zero_left] at hy_orth
    simp only [real_inner_smul_left] at hy_orth
    rw [inner_add_left, sum_inner]; simp only [real_inner_smul_left]; linarith [hV_star]

/-- **Proposition 2.1(iii) (convexity and exact Clarke subdifferential on an open convex set)**:
on any open convex `U ∋ x^*` with `Y(x)` nonempty, `V` is convex on `U`, locally Lipschitz at
`x^*`, and `∂^c V(x^*) = co W_{y^*}(x^*)`. -/
theorem convexOn_and_clarkeSubdiffVec_eq_of_jointQuasiconvex_abadie
    (P : BilevelProgram d l m) (hf_sm : ContDiff ℝ 1 P.lowerObj)
    (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i)) (hf_cvx : ConvexOn ℝ Set.univ P.lowerObj)
    (hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_cvx : Convex ℝ U)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ U)
    (hne : ∀ x ∈ U, (P.lowerFeasibleSet x).Nonempty) {yStar : EuclideanSpace ℝ (Fin l)}
    (hyStar : yStar ∈ P.lowerSolSet xStar) (habadie : P.HasJointLowerAbadieCQ xStar yStar) :
    ConvexOn ℝ U P.lowerValue ∧ VariationalAnalysis.IsLocallyLipschitzAt P.lowerValue xStar ∧
      clarkeSubdiffVec P.lowerValue xStar = convexHull ℝ (P.valueSubgradSet xStar yStar) := by
  obtain ⟨hepi, hsub_eq⟩ := P.convex_epigraphSet_and_subdifferential_eq_of_jointQuasiconvex_abadie
    hf_sm hg_sm hf_cvx hg_qcvx hyStar habadie
  have hbdd_U : ∀ x ∈ U, BddBelow ((fun y ↦ P.lowerObj (x, y)) '' P.lowerFeasibleSet x) :=
    fun x _ ↦ by
      have hc0 : Continuous fun t : ℝ ↦ xStar - t • (x - xStar) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      obtain ⟨t, htU, ht_pos⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
        ((hc0.tendsto 0).eventually (hU_open.mem_nhds (by simpa using hxStar)))).and
          self_mem_nhdsWithin).exists
      obtain ⟨y', hy'⟩ := hne _ htU
      let a : ℝ := t / (1 + t); let b : ℝ := 1 / (1 + t)
      have ha_pos : 0 < a := by positivity
      have hb_pos : 0 < b := by positivity
      have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
      have hx_comb : a • x + b • (xStar - t • (x - xStar)) = xStar := by
        rw [show a • x + b • (xStar - t • (x - xStar)) = (a - b * t) • x + (b + b * t) • xStar by
          module, show b * t = a by dsimp [a, b]; ring, sub_self, add_comm b a, hab, zero_smul,
          zero_add, one_smul]
      refine ⟨(P.lowerValue xStar - b * P.lowerObj (xStar - t • (x - xStar), y')) / a, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hcomb_p : (xStar, a • y + b • y') =
          a • (x, y) + b • (xStar - t • (x - xStar), y') := by ext <;> simp [hx_comb]
      have hV_le : P.lowerValue xStar ≤ P.lowerObj (xStar, a • y + b • y') :=
        (lowerValue_eq_of_mem_lowerSolSet hyStar).2.1 ▸
          ((P.mem_lowerSolSet_iff xStar yStar).1 hyStar).2 _ ((P.mem_lowerFeasibleSet_iff xStar _).1
            (hx_comb ▸ comb_mem_lowerFeasibleSet_of_quasiconvex hg_qcvx hy hy' ha_pos.le hb_pos.le
              hab))
      have hcv := hf_cvx.2 (mem_univ (x, y)) (mem_univ (xStar - t • (x - xStar), y'))
        ha_pos.le hb_pos.le hab
      rw [← hcomb_p, smul_eq_mul, smul_eq_mul] at hcv; rw [div_le_iff₀ ha_pos]; linarith
  have hcoe : ∀ x ∈ U, (P.lowerValue x : EReal) = P.lowerValueEReal x := fun x hx ↦
    coe_lowerValue_eq_lowerValueEReal (hne x hx) (hbdd_U x hx)
  have hV_cvx : ConvexOn ℝ U P.lowerValue := ⟨hU_cvx, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    have hm := hepi
      ((VariationalAnalysis.mem_epigraphSet_iff (p := (x₁, P.lowerValue x₁))).2 (hcoe x₁ hx₁).ge)
      ((VariationalAnalysis.mem_epigraphSet_iff (p := (x₂, P.lowerValue x₂))).2 (hcoe x₂ hx₂).ge)
      ha hb hab
    rw [VariationalAnalysis.mem_epigraphSet_iff, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk,
      ← hcoe _ (hU_cvx hx₁ hx₂ ha hb hab), EReal.coe_le_coe_iff] at hm
    simpa [smul_eq_mul] using hm⟩
  have hcont : ContinuousOn P.lowerValue U := by
    simpa only [hU_open.interior_eq] using hV_cvx.continuousOn_interior
  have hlipOn : LocallyLipschitzOn U P.lowerValue :=
    ((ConvexOn.continuousOn_tfae hU_open ⟨xStar, hxStar⟩ hV_cvx).out 2 1).mp hcont
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt P.lowerValue xStar := by
    obtain ⟨K, s, hs, hKs⟩ := hlipOn hxStar
    exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨s, by rwa [nhdsWithin_eq_nhds.2 (hU_open.mem_nhds hxStar)] at hs, hKs⟩⟩
  refine ⟨hV_cvx, hlip, Subset.antisymm ?_ ?_⟩
  · rw [clarkeSubdiffVec_def]; refine convexHull_mono fun v hv ↦ ?_
    rw [mem_bouligandSubdiff_iff] at hv; obtain ⟨uSeq, hu_lim, hu_diff, hu_grad⟩ := hv
    have hloc_sub : ∀ z ∈ U, P.lowerValue xStar + ⟪v, z - xStar⟫_ℝ ≤ P.lowerValue z := fun z hz ↦
      le_of_tendsto (((hcont.continuousAt (hU_open.mem_nhds hxStar)).tendsto.comp hu_lim).add
        (hu_grad.inner (tendsto_const_nhds.sub hu_lim))) <| by
        filter_upwards [hu_lim.eventually (hU_open.mem_nhds hxStar)] with k hk
        have hle := convexOn_fderiv_le_sub hV_cvx hk hz (hu_diff k)
        have hgr : ⟪gradient P.lowerValue (uSeq k), z - uSeq k⟫_ℝ =
            fderiv ℝ P.lowerValue (uSeq k) (z - uSeq k) := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        change P.lowerValue (uSeq k) + ⟪gradient P.lowerValue (uSeq k), z - uSeq k⟫_ℝ ≤ _; linarith
    rw [← hsub_eq, mem_ofPred_eq]; intro x; rw [lowerValueEReal_def]; refine le_sInf ?_
    rintro _ ⟨y, hy_feas, rfl⟩; rw [EReal.coe_le_coe_iff]
    have hc1 : Continuous fun t : ℝ ↦ (1 - t) • xStar + t • x :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    obtain ⟨t, htU, ht_pos, ht_lt1⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
      ((hc1.tendsto 0).eventually (hU_open.mem_nhds (by simpa using hxStar)))).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
    set xt : Vec d := (1 - t) • xStar + t • x
    have hmt := hepi ((VariationalAnalysis.mem_epigraphSet_iff (p := (xStar, P.lowerValue xStar))).2
        (hcoe xStar hxStar).ge)
      ((VariationalAnalysis.mem_epigraphSet_iff (p := (x, P.lowerObj (x, y)))).2 (by
        rw [lowerValueEReal_def]; exact sInf_le ⟨y, hy_feas, rfl⟩))
      (sub_nonneg.2 ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
    rw [VariationalAnalysis.mem_epigraphSet_iff, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk,
      ← hcoe xt htU, EReal.coe_le_coe_iff] at hmt; dsimp only at hmt
    have hloc := hloc_sub xt htU
    rw [show xt - xStar = t • (x - xStar) by dsimp [xt]; rw [sub_smul, one_smul, smul_sub]; abel,
      inner_smul_right] at hloc
    rw [smul_eq_mul, smul_eq_mul] at hmt; exact le_of_mul_le_mul_left (by linarith) ht_pos
  · rw [clarkeSubdiffVec_eq_clarkeGradSubdiff hlip]
    refine convexHull_min (fun w hw ↦ ?_) (VariationalAnalysis.convex_clarkeGradSubdiff _ _)
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]; intro dir
    let g : Vec d × ℝ → EReal := fun p ↦
      (((P.lowerValue (p.1 + p.2 • dir) - P.lowerValue p.1) / p.2 : ℝ) : EReal)
    have hline : ∀ᶠ t : ℝ in 𝓝[>] 0, ((⟪w, dir⟫_ℝ : ℝ) : EReal) ≤ g (xStar, t) := by
      have hc2 : Continuous fun t : ℝ ↦ xStar + t • dir :=
        continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
        ((hc2.tendsto 0).eventually (hU_open.mem_nhds (by simpa using hxStar))),
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t htU ht_pos
      have hle_er := (Set.ext_iff.1 hsub_eq w).2 hw (xStar + t • dir)
      rw [← hcoe (xStar + t • dir) htU, EReal.coe_le_coe_iff, add_sub_cancel_left,
        inner_smul_right] at hle_er
      change ((⟪w, dir⟫_ℝ : ℝ) : EReal) ≤
        (((P.lowerValue (xStar + t • dir) - P.lowerValue xStar) / t : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff, le_div_iff₀ (show (0 : ℝ) < t from ht_pos)]; linarith
    have hlim_le : ((⟪w, dir⟫_ℝ : ℝ) : EReal) ≤
        Filter.limsup (fun t ↦ g (xStar, t)) (𝓝[>] 0) := by
      rw [Filter.limsup_eq]
      exact le_sInf fun _ hb ↦ let ⟨_, h1, h2⟩ := (hline.and hb).exists; h1.trans h2
    refine hlim_le.trans ?_
    rw [VariationalAnalysis.clarkeDirDeriv_def P.lowerValue xStar dir,
      Filter.limsup_eq, Filter.limsup_eq]
    refine le_sInf fun b hb ↦ sInf_le ?_
    obtain ⟨_, hU₁, _, hI₁, hsub_b⟩ := Filter.mem_prod_iff.1 hb
    filter_upwards [hI₁] with t ht using hsub_b ⟨mem_of_mem_nhds hU₁, ht⟩
/-- **Singleton-multiplier regularity bridge (Theorem 3.6(ii))**: if `f` and `g_i` are `C^1`, `f`
is convex, each `g_i` is quasiconvex, `y^* ∈ S(x^*)`, and `M(x^*, y^*) = {s^*}` is a singleton,
then lower-level MFCQ and joint Abadie CQ hold at `(x^*, y^*)`, `V` is locally Lipschitz around
`x^*`, `∂^c V(x^*) = {∇_1 f(x^*, y^*) + ∑_{i ∈ I(x^*, y^*)} s^*_i ∇_1 g_i(x^*, y^*)}`, and
`MemValueClarkeSubdiff P x^* y^* s^*` holds. -/
theorem clarkeSubdiffVec_lowerValue_eq_singleton_of_unique_multiplier
    (P : BilevelProgram d l m) (hf_sm : ContDiff ℝ 1 P.lowerObj)
    (hg_sm : ∀ i, ContDiff ℝ 1 (P.lowerCon i)) (hf_cvx : ConvexOn ℝ Set.univ P.lowerObj)
    (hg_qcvx : ∀ i, QuasiconvexOn ℝ Set.univ (P.lowerCon i))
    {xStar : EuclideanSpace ℝ (Fin d)} {yStar : EuclideanSpace ℝ (Fin l)}
    {sStar : EuclideanSpace ℝ (Fin m)} (hyStar : yStar ∈ P.lowerSolSet xStar)
    (huniq : P.lowerMultiplierSet xStar yStar = {sStar}) :
    P.HasLowerMFCQ xStar yStar ∧ P.HasJointLowerAbadieCQ xStar yStar ∧
      VariationalAnalysis.IsLocallyLipschitzAt P.lowerValue xStar ∧
      clarkeSubdiffVec P.lowerValue xStar = {P.lowerGradX xStar yStar +
        (∑ i ∈ P.activeSet xStar yStar, sStar i • P.lowerConGradX i xStar yStar)} ∧
      P.MemValueClarkeSubdiff xStar yStar sStar := by
  have hyStar_feas : P.IsLowerFeasible xStar yStar := lowerSolSet_isLowerFeasible hyStar
  have hsStar_kkt : P.IsLowerKKTPair xStar yStar sStar :=
    (P.isLowerKKTPair_def xStar yStar sStar).2 ⟨hyStar_feas, by rw [huniq]; exact mem_singleton _⟩
  have hmfcq : P.HasLowerMFCQ xStar yStar := by
    rw [P.hasLowerMFCQ_iff_exists_neg]; by_contra hnot
    let A := P.activeSet xStar yStar
    let f : Option A → StrongDual ℝ (Vec l × ℝ) := fun j ↦ match j with
      | none => ContinuousLinearMap.snd ℝ (Vec l) ℝ
      | some i => -(InnerProductSpace.toDual ℝ (Vec l) (P.lowerConGradY i.1 xStar yStar)).comp
          (ContinuousLinearMap.fst ℝ (Vec l) ℝ) - ContinuousLinearMap.snd ℝ (Vec l) ℝ
    let g : StrongDual ℝ (Vec l × ℝ) := -ContinuousLinearMap.snd ℝ (Vec l) ℝ
    obtain ⟨c, hc_nn, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f g
      fun ⟨dy, t⟩ hp ↦ by
        have hle : t ≤ 0 := by
          by_contra hpos; push Not at hpos; refine hnot ⟨dy, fun i hi ↦ ?_⟩
          have h1 := hp (some ⟨i, hi⟩)
          simp only [f, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            InnerProductSpace.toDual_apply_apply] at h1; linarith
        simp only [g, neg_apply, ContinuousLinearMap.coe_snd']; linarith
    have hev01 := congrArg (fun L : StrongDual ℝ (Vec l × ℝ) ↦ L (0, 1)) hcsum
    simp only [Fintype.sum_option, f, g, add_apply, smul_apply, sum_apply, sub_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, map_zero, neg_zero, zero_sub, mul_one, mul_neg_one,
      Finset.sum_neg_distrib] at hev01
    let cVec : Vec m := (EuclideanSpace.equiv (Fin m) ℝ).symm
      fun i ↦ if hi : i ∈ A then c (some ⟨i, hi⟩) else 0
    have hcVec_at : ∀ i : Fin m, cVec i = if hi : i ∈ A then c (some ⟨i, hi⟩) else 0 := fun _ ↦ rfl
    have hcVec_kkt : P.IsLowerKKTPair xStar yStar (sStar + cVec) := by
      obtain ⟨_, hkkt_y, hs_nn, hs_comp⟩ := (P.isLowerKKTPair_iff xStar yStar sStar).1 hsStar_kkt
      refine (P.isLowerKKTPair_iff xStar yStar (sStar + cVec)).2
        ⟨hyStar_feas, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hcy_zero : ∑ i : Fin m, cVec i • P.lowerConGradY i xStar yStar = 0 :=
          ext_inner_right ℝ fun dy ↦ by
            have hevdy := congrArg (fun L : StrongDual ℝ (Vec l × ℝ) ↦ L (dy, 0)) hcsum
            simp only [Fintype.sum_option, f, g, add_apply, smul_apply, sum_apply, sub_apply,
              neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', InnerProductSpace.toDual_apply_apply, smul_eq_mul,
              mul_zero, zero_add, sub_zero, neg_zero, mul_neg, Finset.sum_neg_distrib] at hevdy
            rw [sum_inner, inner_zero_left]; simp only [real_inner_smul_left]
            have hbij := sum_ite_active A (fun i ↦ c (some i))
              (fun i ↦ ⟪P.lowerConGradY i xStar yStar, dy⟫_ℝ)
            simp_rw [← hcVec_at] at hbij; rw [hbij]; linarith
        rw [kktMapY_def] at hkkt_y ⊢; simp_rw [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        rw [← add_assoc, hkkt_y, zero_add, hcy_zero]
      · rw [PiLp.add_apply, hcVec_at]
        exact add_nonneg (hs_nn i) (if hi : i ∈ A then by rw [dite_eq_left hi]; exact hc_nn _
          else by rw [dite_eq_right hi])
      · rw [PiLp.add_apply, add_mul, hs_comp i, zero_add, hcVec_at]
        exact if hi : i ∈ A then by
          rw [dite_eq_left hi, (P.mem_activeSet_iff xStar yStar i).1 hi, mul_zero]
        else by rw [dite_eq_right hi, zero_mul]
    have hcVec_mem : sStar + cVec ∈ P.lowerMultiplierSet xStar yStar :=
      ((P.isLowerKKTPair_def xStar yStar _).1 hcVec_kkt).2
    rw [huniq, mem_singleton_iff] at hcVec_mem
    have hcVec0 : cVec = 0 := by simpa using congrArg (· - sStar) hcVec_mem
    have hsum0 : ∑ i : A, c (some i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have h0 := congrArg (fun z : Vec m ↦ z i.1) hcVec0; rwa [hcVec_at, dite_eq_left i.2] at h0
    linarith [hc_nn none]
  have habadie : P.HasJointLowerAbadieCQ xStar yStar :=
    hmfcq.hasJointLowerAbadieCQ (fun i ↦ (hg_sm i).differentiable one_ne_zero (xStar, yStar))
      ((P.mem_lowerFeasibleSet_iff xStar yStar).2 hyStar_feas)
  obtain ⟨d₀, δ₀, C₀, _, hδ₀_pos, _, _, hcurve₀⟩ :=
    P.exists_strict_feasible_curve_of_hasLowerMFCQ hf_sm hg_sm hyStar_feas hmfcq
  obtain ⟨_, hlip, hclarke_eq⟩ := P.convexOn_and_clarkeSubdiffVec_eq_of_jointQuasiconvex_abadie
    hf_sm hg_sm hf_cvx hg_qcvx Metric.isOpen_ball (convex_ball xStar δ₀)
    (Metric.mem_ball_self hδ₀_pos) (fun x hx ↦ ⟨yStar + (C₀ * ‖x - xStar‖) • d₀,
      (P.mem_lowerFeasibleSet_iff x _).2 (hcurve₀ xStar (Metric.mem_ball_self hδ₀_pos) x hx yStar
        ⟨hyStar_feas, Metric.mem_ball_self hδ₀_pos⟩).1⟩) hyStar habadie
  have hsum_act := (P.sum_activeSet_smul_eq_sum
    ((P.isLowerKKTPair_iff xStar yStar sStar).1 hsStar_kkt).2.2.2
    (fun i ↦ P.lowerConGradX i xStar yStar)).symm
  have hclarke_sing : clarkeSubdiffVec P.lowerValue xStar = {P.lowerGradX xStar yStar +
      (∑ i ∈ P.activeSet xStar yStar, sStar i • P.lowerConGradX i xStar yStar)} := by
    rw [hclarke_eq, show P.valueSubgradSet xStar yStar = {_} by
      ext v; rw [P.mem_valueSubgradSet_iff, mem_singleton_iff, huniq]
      exact ⟨fun ⟨s, hs, hv⟩ ↦ by rw [hv, mem_singleton_iff.1 hs, hsum_act],
        fun hv ↦ ⟨sStar, mem_singleton sStar, by rw [hv, hsum_act]⟩⟩, convexHull_singleton]
  exact ⟨hmfcq, habadie, hlip, hclarke_sing, by
    rw [P.memValueClarkeSubdiff_def, hclarke_sing]; exact mem_singleton _⟩
end BilevelProgram
end Papers.arxiv_2510_16818
