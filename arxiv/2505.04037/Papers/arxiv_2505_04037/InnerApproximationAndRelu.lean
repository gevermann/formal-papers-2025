module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kang Liu, Wei Peng, and Jianchen Hu, "Learning
based convex approximation for constrained parametric optimization", arXiv:2505.04037 (v1),
https://arxiv.org/abs/2505.04037v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Papers.arxiv_2505_04037.ProblemAndMethodology

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# ICNN Inner Approximation Accuracy and Nonsmooth ReLU Subdifferential Calculus

Inner-loop augmented Lagrangian approximation theory and nonsmooth ReLU composition calculus for
Liu, Peng, and Hu, *"Learning based convex approximation for constrained parametric optimization"*
(`arXiv:2505.04037v1`, Appendix A.1.1 and Appendix A.1.3):

1. **Uniform approximation to objective-value approximation**: pointwise and compact-domain bounds
   showing `|L y - f y| ≤ δ` across `Y` implies `L y_k - L yStar ≤ 2 * δ` and
   `L y_k ≤ sInf (L '' Y) + 2 * δ` for minimizers `y_k` of `f` and `yStar` of `L` on `Y`.
2. **ICNN inner approximation accuracy**:
   - Explicit width-`1` nonnegative-weight ReLU `Ficnn` realizing `y ↦ ‖WithLp.ofLp (y - yStar)‖`
     centered at any `yStar` (`pointInfNormFicnn`), uniquely minimized at `yStar` in every `n : ℕ`.
   - Unconditional inner minimization accuracy for ALN and classical augmented Lagrangians
     (`exists_ficnn_exact_min_aln`, `exists_ficnn_exact_min_classical`,
     `exists_ficnn_inner_approx_aln`, `exists_ficnn_inner_approx_classical`) under only
     `HasCompactFeasible` and `HasSmoothFunctions`.
   - Structural convexity (`convexOn_alnAugLagrangian`, `convexOn_classicalAugLagrangian`) and
     simultaneous uniform `ε / 2` + inner `ε` approximation under convexity
     (`exists_ficnn_uniform_and_inner_approx_of_convexOn`,
     `exists_ficnn_uniform_and_inner_approx_aln`,
     `exists_ficnn_uniform_and_inner_approx_classical`), paired with `nonconvexConcave1DProgram`
     refuting nonconvex uniform approximation within `< 1 / 2`
     (`counterexample_nonconvex_augLagrangian_uniform_approx`).
3. **First-order calculus of ReLU compositions**: open-neighborhood vanishing (`φ yBar < 0`),
   open-neighborhood identity (`0 < φ yBar`), active-boundary non-differentiability (`φ yBar = 0`,
   `∇ φ yBar ≠ 0`), and Fréchet/Clarke subdifferentials `{α • fderiv ℝ φ yBar | α ∈ [0, 1]}`.

## Main declarations

- `sub_le_two_mul_of_uniform_approx`, `le_sInf_add_two_mul_of_uniform_approx`,
  `exists_isMinOn_and_sub_le_two_mul`.
- `pointInfNormFicnn`, `isNonnegWeights_pointInfNormFicnn`,
  `evalFicnnEuclidean_pointInfNormFicnn`, `evalFicnnEuclidean_pointInfNormFicnn_nonneg`,
  `evalFicnnEuclidean_pointInfNormFicnn_self`, `evalFicnnEuclidean_pointInfNormFicnn_eq_zero_iff`,
  `eq_of_isMinOn_pointInfNormFicnn`, `exists_ficnn_exact_min_aln`,
  `exists_ficnn_exact_min_classical`, `exists_ficnn_inner_approx_aln`,
  `exists_ficnn_inner_approx_classical`.
- `convexOn_alnAugLagrangian`, `convexOn_classicalAugLagrangian`,
  `exists_ficnn_uniform_and_inner_approx_of_convexOn`,
  `exists_ficnn_uniform_and_inner_approx_aln`,
  `exists_ficnn_uniform_and_inner_approx_classical`, `nonconvexConcave1DProgram`,
  `hasCompactFeasible_nonconvexConcave1DProgram`, `hasSmoothFunctions_nonconvexConcave1DProgram`,
  `hasLICQOnFeasible_nonconvexConcave1DProgram`, `hasMFCQOnFeasible_nonconvexConcave1DProgram`,
  `counterexample_nonconvex_augLagrangian_uniform_approx`.
- `relu_comp_neg_nhds`, `relu_comp_pos_nhds`, `relu_comp_zero_apply`,
  `relu_comp_zero_not_differentiableAt`, `relu_comp_zero_frechetSubdiff`,
  `relu_comp_zero_clarkeSubdiff`, `relu_comp_zero_clarkeSubdiff_gradient`.

## Source correspondence

Formalizes compiled material from `arXiv:2505.04037v1` (`neurips_2025.tex`):

- Appendix A.1.1 (`\label{lemma:uniform_approx_app}`, lines 569–596):
  `sub_le_two_mul_of_uniform_approx`, `le_sInf_add_two_mul_of_uniform_approx`,
  `exists_isMinOn_and_sub_le_two_mul`.
- Appendix A.1.1 (`\label{thm:icnn_accuracy_app}`, lines 600–625):
  `pointInfNormFicnn`, `isNonnegWeights_pointInfNormFicnn`,
  `evalFicnnEuclidean_pointInfNormFicnn`, `evalFicnnEuclidean_pointInfNormFicnn_nonneg`,
  `evalFicnnEuclidean_pointInfNormFicnn_self`, `evalFicnnEuclidean_pointInfNormFicnn_eq_zero_iff`,
  `eq_of_isMinOn_pointInfNormFicnn`, `exists_ficnn_exact_min_aln`,
  `exists_ficnn_exact_min_classical`, `exists_ficnn_inner_approx_aln`,
  `exists_ficnn_inner_approx_classical`, `convexOn_alnAugLagrangian`,
  `convexOn_classicalAugLagrangian`, `exists_ficnn_uniform_and_inner_approx_of_convexOn`,
  `exists_ficnn_uniform_and_inner_approx_aln`, `exists_ficnn_uniform_and_inner_approx_classical`,
  `nonconvexConcave1DProgram`, `counterexample_nonconvex_augLagrangian_uniform_approx`.
- Appendix A.1.3 (`\label{lemma:relu_app}`, lines 691–702):
  `relu_comp_neg_nhds`, `relu_comp_pos_nhds`, `relu_comp_zero_apply`,
  `relu_comp_zero_not_differentiableAt`, `relu_comp_zero_frechetSubdiff`,
  `relu_comp_zero_clarkeSubdiff`, `relu_comp_zero_clarkeSubdiff_gradient`.

## Formalization Notes

- **Appendix A.1.1, Proof of `\label{thm:icnn_accuracy_app}` (`arXiv:2505.04037v1`,
  `neurips_2025.tex` lines 611–614) — implicit convexity assumption in the uniform-approximation
  proof step**: Lines 611–614 invoke uniform approximation of $L_\rho$ on the compact set
  $\mathcal{Y}$ within $\epsilon / 2$ by a nonnegative-weight ReLU input convex neural network.
  Because every nonnegative-weight ReLU `Ficnn` is convex in $y$, arbitrary-accuracy uniform
  approximation on a convex domain $\mathcal{Y}$ requires $L_\rho(\cdot; x, \mu, \lambda)$ itself to
  be convex on $\mathcal{Y}$ (`counterexample_nonconvex_augLagrangian_uniform_approx` exhibits
  `nonconvexConcave1DProgram` on $\mathcal{Y} = [-1, 1]$ satisfying Assumptions A.1–A.3, whose ALN
  and classical augmented Lagrangians equal $-y_0^2$ on $\mathcal{Y}$ and incur uniform error
  $\ge 1 / 2$ against every nonnegative-weight ReLU `Ficnn`). The theorem statement itself
  nevertheless holds unconditionally (`exists_ficnn_inner_approx_aln`,
  `exists_ficnn_inner_approx_classical`) via `pointInfNormFicnn` centered at a minimizer
  $y^* \in \mathcal{Y}$, and the uniform-approximation proof path holds verbatim whenever $L_\rho$
  is convex on $\mathcal{Y}$ (`exists_ficnn_uniform_and_inner_approx_aln`,
  `exists_ficnn_uniform_and_inner_approx_classical`).
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2505_04037

open Optimization

/-! ### 1. Uniform Approximation Implies Objective Value Approximation -/

section UniformApproximation

private lemma csInf_image_eq_of_isMinOn {α : Type*} {Y : Set α} {L : α → ℝ} {yStar : α}
    (hyStar : yStar ∈ Y) (hmin : IsMinOn L Y yStar) : sInf (L '' Y) = L yStar := by
  have hbdd : BddBelow (L '' Y) := ⟨L yStar, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  have hne : (L '' Y).Nonempty := ⟨L yStar, yStar, hyStar, rfl⟩
  exact le_antisymm (csInf_le hbdd ⟨yStar, hyStar, rfl⟩)
    (le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))

/-- **Pointwise objective suboptimality under uniform approximation**: if `|L y - f y| ≤ δ` for all
`y ∈ Y` and `y_k ∈ Y` minimizes `f` over `Y`, then `L y_k - L yStar ≤ 2 * δ` for every
`yStar ∈ Y`. -/
theorem sub_le_two_mul_of_uniform_approx {α : Type*} {Y : Set α} {L f : α → ℝ} {δ : ℝ}
    {y_k yStar : α} (hy_k : y_k ∈ Y) (hyStar : yStar ∈ Y)
    (hunif : ∀ y ∈ Y, |L y - f y| ≤ δ) (hmin : IsMinOn f Y y_k) :
    L y_k - L yStar ≤ 2 * δ := by
  have h1 : L y_k - f y_k ≤ δ := (le_abs_self _).trans (hunif y_k hy_k)
  have h2 : f y_k ≤ f yStar := hmin hyStar
  have h3 : f yStar - L yStar ≤ δ :=
    (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hunif yStar hyStar))
  linarith

/-- **Objective value bound relative to `sInf (L '' Y)` under uniform approximation**: if
`|L y - f y| ≤ δ` across `Y`, `y_k ∈ Y` minimizes `f` on `Y`, and `yStar ∈ Y` minimizes `L` on `Y`,
then `L y_k - L yStar ≤ 2 * δ` and `L y_k ≤ sInf (L '' Y) + 2 * δ`. -/
theorem le_sInf_add_two_mul_of_uniform_approx {α : Type*} {Y : Set α} {L f : α → ℝ} {δ : ℝ}
    {y_k yStar : α} (hy_k : y_k ∈ Y) (hyStar : yStar ∈ Y)
    (hunif : ∀ y ∈ Y, |L y - f y| ≤ δ) (hmin_f : IsMinOn f Y y_k) (hmin_L : IsMinOn L Y yStar) :
    L y_k - L yStar ≤ 2 * δ ∧ L y_k ≤ sInf (L '' Y) + 2 * δ := by
  have hsub := sub_le_two_mul_of_uniform_approx hy_k hyStar hunif hmin_f
  refine ⟨hsub, ?_⟩
  rw [csInf_image_eq_of_isMinOn hyStar hmin_L]
  linarith

/-- **Compact-domain existence and `2 * δ` suboptimality under uniform approximation**: on a
nonempty compact set `Y`, continuous functions `L, f : E → ℝ` satisfying `|L y - f y| ≤ δ` on `Y`
both attain their minima on `Y`, and every minimizer `y_k` of `f` and `yStar` of `L` on `Y` satisfy
`L y_k - L yStar ≤ 2 * δ` and `L y_k ≤ sInf (L '' Y) + 2 * δ`. -/
theorem exists_isMinOn_and_sub_le_two_mul {E : Type*} [TopologicalSpace E] {Y : Set E}
    {L f : E → ℝ} {δ : ℝ} (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty)
    (hL_cont : ContinuousOn L Y) (hf_cont : ContinuousOn f Y)
    (hunif : ∀ y ∈ Y, |L y - f y| ≤ δ) :
    (∃ y_k ∈ Y, IsMinOn f Y y_k) ∧
      (∃ yStar ∈ Y, IsMinOn L Y yStar) ∧
      ∀ y_k ∈ Y, IsMinOn f Y y_k → ∀ yStar ∈ Y, IsMinOn L Y yStar →
        L y_k - L yStar ≤ 2 * δ ∧ L y_k ≤ sInf (L '' Y) + 2 * δ :=
  ⟨hY_comp.exists_isMinOn hY_ne hf_cont,
    hY_comp.exists_isMinOn hY_ne hL_cont,
    fun _ hy_k hmin_f _ hyStar hmin_L ↦
      le_sInf_add_two_mul_of_uniform_approx hy_k hyStar hunif hmin_f hmin_L⟩

end UniformApproximation

/-! ### 2. Explicit `ℓ^∞`-Cone `Ficnn` and Unconditional Inner Approximation Accuracy -/

section PointInfNormAndUnconditional

/-- Explicit width-`1` single-output ReLU `Ficnn` of hidden-depth index
`maxAffineHiddenDepth (2 * n)` centered at `yStar : EuclideanSpace ℝ (Fin n)`, constructed from the
`2 * n + 1` affine pieces `0`, `y_i - yStar_i`, and `-(y_i - yStar_i)` (`i : Fin n`). -/
def pointInfNormFicnn {n : ℕ} (yStar : EuclideanSpace ℝ (Fin n)) :
    Ficnn (k := maxAffineHiddenDepth (2 * n)) n 1 (fun _ ↦ 1) :=
  Ficnn.ofMaxAffineScalar (2 * n)
    (fun r ↦ if h0 : r.val = 0 then 0 else if h1 : r.val ≤ n then Pi.single ⟨r.val - 1, by omega⟩ 1
      else Pi.single ⟨r.val - (n + 1), by omega⟩ (-1))
    (fun r ↦ if h0 : r.val = 0 then 0 else if h1 : r.val ≤ n then -yStar ⟨r.val - 1, by omega⟩
      else yStar ⟨r.val - (n + 1), by omega⟩)
theorem pointInfNormFicnn_def {n : ℕ} (yStar : EuclideanSpace ℝ (Fin n)) :
    pointInfNormFicnn yStar = Ficnn.ofMaxAffineScalar (2 * n)
      (fun r ↦ if h0 : r.val = 0 then 0
        else if h1 : r.val ≤ n then Pi.single ⟨r.val - 1, by omega⟩ 1
        else Pi.single ⟨r.val - (n + 1), by omega⟩ (-1))
      (fun r ↦ if h0 : r.val = 0 then 0 else if h1 : r.val ≤ n then -yStar ⟨r.val - 1, by omega⟩
        else yStar ⟨r.val - (n + 1), by omega⟩) := rfl

/-- `pointInfNormFicnn yStar` has entrywise nonnegative inter-layer and output weights. -/
theorem isNonnegWeights_pointInfNormFicnn {n : ℕ} (yStar : EuclideanSpace ℝ (Fin n)) :
    (pointInfNormFicnn yStar).IsNonnegWeights :=
  Ficnn.isNonnegWeights_ofMaxAffineScalar (2 * n) _ _

private lemma single_dotProduct_apply {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    dotProduct (Pi.single i c) x = c * x i := by simp [dotProduct, Pi.single_apply]

/-- Exact evaluation formula: `evalFicnnEuclidean (pointInfNormFicnn yStar) y` equals the `ℓ^∞`
norm `‖WithLp.ofLp (y - yStar)‖` for every `n : ℕ` and all `y, yStar : EuclideanSpace ℝ (Fin n)`. -/
theorem evalFicnnEuclidean_pointInfNormFicnn {n : ℕ} (yStar y : EuclideanSpace ℝ (Fin n)) :
    evalFicnnEuclidean (pointInfNormFicnn yStar) y = ‖WithLp.ofLp (y - yStar)‖ := by
  rw [evalFicnnEuclidean_apply, pointInfNormFicnn_def, Ficnn.evalScalar_ofMaxAffineScalar_relu]
  let g : Fin (2 * n + 1) → ℝ := fun r ↦
    dotProduct
      (if h0 : r.val = 0 then 0
        else if h1 : r.val ≤ n then Pi.single ⟨r.val - 1, by omega⟩ 1
        else Pi.single ⟨r.val - (n + 1), by omega⟩ (-1))
      (WithLp.ofLp y) +
    (if h0 : r.val = 0 then 0
      else if h1 : r.val ≤ n then -yStar ⟨r.val - 1, by omega⟩
      else yStar ⟨r.val - (n + 1), by omega⟩)
  change Finset.univ.sup' Finset.univ_nonempty g = ‖WithLp.ofLp (y - yStar)‖
  have hg0 : g 0 = 0 := by simp [g]
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty g :=
    hg0 ▸ Finset.le_sup' g (Finset.mem_univ 0)
  refine le_antisymm ?_ ?_
  · refine (Finset.sup'_le_iff Finset.univ_nonempty g).mpr fun r _ ↦ ?_
    dsimp only [g]
    split_ifs with h0 h1
    · simp only [zero_dotProduct, add_zero]; exact norm_nonneg _
    · let idx : Fin n := ⟨r.val - 1, by omega⟩
      have hval : dotProduct (Pi.single idx (1 : ℝ)) (WithLp.ofLp y) + (-yStar idx) =
          (WithLp.ofLp (y - yStar)) idx := by
        rw [single_dotProduct_apply]; simp [idx, sub_eq_add_neg]
      rw [hval]
      exact (le_abs_self _).trans
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (WithLp.ofLp (y - yStar)) idx)
    · let idx : Fin n := ⟨r.val - (n + 1), by omega⟩
      have hval : dotProduct (Pi.single idx (-1 : ℝ)) (WithLp.ofLp y) + yStar idx =
          -(WithLp.ofLp (y - yStar) idx) := by
        rw [single_dotProduct_apply]; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
      rw [hval]
      exact (neg_le_abs _).trans
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (WithLp.ofLp (y - yStar)) idx)
  · refine (pi_norm_le_iff_of_nonneg hsup_nonneg).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]
    refine abs_le.mpr ⟨?_, ?_⟩
    · let rNeg : Fin (2 * n + 1) := ⟨n + 1 + i.val, by omega⟩
      have hrNeg : g rNeg = -(y i - yStar i) := by
        have h0 : ¬ rNeg.val = 0 := by dsimp [rNeg]; omega
        have h1 : ¬ rNeg.val ≤ n := by dsimp [rNeg]; omega
        have hidx : (⟨rNeg.val - (n + 1), by omega⟩ : Fin n) = i := by ext; dsimp [rNeg]; omega
        simp only [g, h0, h1, ↓reduceDIte, hidx, single_dotProduct_apply]; ring
      linarith [Finset.le_sup' g (Finset.mem_univ rNeg)]
    · let rPos : Fin (2 * n + 1) := ⟨i.val + 1, by omega⟩
      have hrPos : g rPos = y i - yStar i := by
        have h0 : ¬ rPos.val = 0 := by dsimp [rPos]; omega
        have h1 : rPos.val ≤ n := by dsimp [rPos]; omega
        have hidx : (⟨rPos.val - 1, by omega⟩ : Fin n) = i := by ext; simp [rPos]
        simp only [g, h0, h1, ↓reduceDIte, hidx, single_dotProduct_apply]; ring
      linarith [Finset.le_sup' g (Finset.mem_univ rPos)]

/-- `evalFicnnEuclidean (pointInfNormFicnn yStar) y` is nonnegative for all `yStar, y`. -/
theorem evalFicnnEuclidean_pointInfNormFicnn_nonneg {n : ℕ} (yStar y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ evalFicnnEuclidean (pointInfNormFicnn yStar) y := by
  rw [evalFicnnEuclidean_pointInfNormFicnn]; exact norm_nonneg _
/-- `pointInfNormFicnn yStar` evaluates to `0` at its center `yStar`. -/
theorem evalFicnnEuclidean_pointInfNormFicnn_self {n : ℕ} (yStar : EuclideanSpace ℝ (Fin n)) :
    evalFicnnEuclidean (pointInfNormFicnn yStar) yStar = 0 := by
  rw [evalFicnnEuclidean_pointInfNormFicnn, sub_self, WithLp.ofLp_zero, norm_zero]
/-- `evalFicnnEuclidean (pointInfNormFicnn yStar) y = 0` holds iff `y = yStar` (valid for all
`n : ℕ`, including `n = 0`). -/
theorem evalFicnnEuclidean_pointInfNormFicnn_eq_zero_iff {n : ℕ}
    {yStar y : EuclideanSpace ℝ (Fin n)} :
    evalFicnnEuclidean (pointInfNormFicnn yStar) y = 0 ↔ y = yStar := by
  rw [evalFicnnEuclidean_pointInfNormFicnn, norm_eq_zero]
  exact ⟨fun h ↦ sub_eq_zero.mp ((WithLp.ofLp_injective 2) h),
    fun h ↦ by rw [h, sub_self, WithLp.ofLp_zero]⟩
/-- Any minimizer `y_k` of `evalFicnnEuclidean (pointInfNormFicnn yStar)` over `S` containing
`yStar` equals `yStar`. -/
theorem eq_of_isMinOn_pointInfNormFicnn {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {yStar y_k : EuclideanSpace ℝ (Fin n)} (hyStar : yStar ∈ S)
    (hmin : IsMinOn (evalFicnnEuclidean (pointInfNormFicnn yStar)) S y_k) : y_k = yStar :=
  evalFicnnEuclidean_pointInfNormFicnn_eq_zero_iff.mp (le_antisymm
    ((hmin hyStar).trans_eq (evalFicnnEuclidean_pointInfNormFicnn_self yStar))
    (evalFicnnEuclidean_pointInfNormFicnn_nonneg yStar y_k))

private lemma exists_ficnn_exact_min_of_continuousOn {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty) (hL_cont : ContinuousOn L Y) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) n 1 width),
      net.IsNonnegWeights ∧
      (∃ y_k ∈ Y, IsMinOn (evalFicnnEuclidean net) Y y_k) ∧
      ∀ y_k ∈ Y, IsMinOn (evalFicnnEuclidean net) Y y_k →
        IsMinOn L Y y_k ∧ L y_k = sInf (L '' Y) := by
  obtain ⟨yStar, hyStar, hmin_L⟩ := hY_comp.exists_isMinOn hY_ne hL_cont
  refine ⟨maxAffineHiddenDepth (2 * n), fun _ ↦ 1, pointInfNormFicnn yStar,
    isNonnegWeights_pointInfNormFicnn yStar,
    ⟨yStar, hyStar, fun y _ ↦ by
      rw [evalFicnnEuclidean_pointInfNormFicnn_self]
      exact evalFicnnEuclidean_pointInfNormFicnn_nonneg yStar y⟩,
    fun y_k _ hmin_net ↦ ?_⟩
  obtain rfl := eq_of_isMinOn_pointInfNormFicnn hyStar hmin_net
  exact ⟨hmin_L, (csInf_image_eq_of_isMinOn hyStar hmin_L).symm⟩

/-- **Exact inner minimization of the ALN augmented Lagrangian by a ReLU `Ficnn`**: under only
`P.HasCompactFeasible x` and `P.HasSmoothFunctions x` (requiring neither convexity nor constraint
qualifications), there exists a nonnegative-weight ReLU `Ficnn` attaining its minimum on `P.domain`
whose minimizers all achieve the exact minimum `sInf (P.alnAugLagrangian x ρ μ lam '' P.domain)`. -/
theorem exists_ficnn_exact_min_aln {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) n 1 width),
      net.IsNonnegWeights ∧
      (∃ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k) ∧
      ∀ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k →
        IsMinOn (P.alnAugLagrangian x ρ μ lam) P.domain y_k ∧
        P.alnAugLagrangian x ρ μ lam y_k = sInf (P.alnAugLagrangian x ρ μ lam '' P.domain) :=
  exists_ficnn_exact_min_of_continuousOn hcomp.1 hcomp.domain_nonempty
    (P.continuous_alnAugLagrangian_of_hasSmoothFunctions hsmooth ρ μ lam).continuousOn

/-- **Exact inner minimization of the classical augmented Lagrangian by a ReLU `Ficnn`**: under
`P.HasCompactFeasible x`, `P.HasSmoothFunctions x`, and `0 < ρ`, there exists a nonnegative-weight
ReLU `Ficnn` attaining its minimum on `P.domain` whose minimizers all achieve the exact minimum
`sInf (P.classicalAugLagrangian x ρ μ lam '' P.domain)`. -/
theorem exists_ficnn_exact_min_classical {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) (lam : Fin q → ℝ) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) n 1 width),
      net.IsNonnegWeights ∧
      (∃ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k) ∧
      ∀ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k →
        IsMinOn (P.classicalAugLagrangian x ρ μ lam) P.domain y_k ∧
        P.classicalAugLagrangian x ρ μ lam y_k =
          sInf (P.classicalAugLagrangian x ρ μ lam '' P.domain) :=
  exists_ficnn_exact_min_of_continuousOn hcomp.1 hcomp.domain_nonempty
    (P.contDiff_classicalAugLagrangian hρ μ lam hsmooth).continuous.continuousOn

/-- **Unconditional ICNN inner approximation accuracy for the ALN augmented Lagrangian**: under
`P.HasCompactFeasible x` and `P.HasSmoothFunctions x` (holding even without constraint
qualifications), for every `0 < ε` and multipliers `ρ, μ, lam`, there exists a nonnegative-weight
ReLU `Ficnn` attaining its minimum on `P.domain` such that every minimizer `y_k ∈ P.domain`
satisfies `P.alnAugLagrangian x ρ μ lam y_k ≤ sInf (P.alnAugLagrangian x ρ μ lam '' P.domain) + ε`.
-/
theorem exists_ficnn_inner_approx_aln {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    (ρ : ℝ) (μ : Fin p → ℝ) (lam : Fin q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) n 1 width),
      net.IsNonnegWeights ∧
      (∃ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k) ∧
      ∀ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k →
        P.alnAugLagrangian x ρ μ lam y_k ≤ sInf (P.alnAugLagrangian x ρ μ lam '' P.domain) + ε := by
  obtain ⟨k, width, net, hW, hex, hmin⟩ := exists_ficnn_exact_min_aln P hcomp hsmooth ρ μ lam
  exact ⟨k, width, net, hW, hex, fun y_k hy_k hm ↦
    ((hmin y_k hy_k hm).2.trans_lt (lt_add_of_pos_right _ hε)).le⟩

/-- **Unconditional ICNN inner approximation accuracy for the classical augmented Lagrangian**:
under `P.HasCompactFeasible x`, `P.HasSmoothFunctions x`, and `0 < ρ` (holding even without
constraint qualifications), for every `0 < ε` and multipliers `μ, lam`, there exists a
nonnegative-weight ReLU `Ficnn` attaining its minimum on `P.domain` such that every minimizer
`y_k ∈ P.domain` satisfies
`P.classicalAugLagrangian x ρ μ lam y_k ≤
  sInf (P.classicalAugLagrangian x ρ μ lam '' P.domain) + ε`. -/
theorem exists_ficnn_inner_approx_classical {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) (lam : Fin q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) n 1 width),
      net.IsNonnegWeights ∧
      (∃ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k) ∧
      ∀ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k →
        P.classicalAugLagrangian x ρ μ lam y_k ≤
          sInf (P.classicalAugLagrangian x ρ μ lam '' P.domain) + ε := by
  obtain ⟨k, width, net, hW, hex, hmin⟩ := exists_ficnn_exact_min_classical P hcomp hsmooth hρ μ lam
  exact ⟨k, width, net, hW, hex, fun y_k hy_k hm ↦
    ((hmin y_k hy_k hm).2.trans_lt (lt_add_of_pos_right _ hε)).le⟩

end PointInfNormAndUnconditional

/-! ### 3. Convex Augmented Lagrangian Uniform Approximation and Nonconvex Counterexample -/

section ConvexAndCounterexample

private lemma convexOn_relu_sq : ConvexOn ℝ Set.univ (fun z : ℝ ↦ (Real.relu z) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hrelu := convexOn_relu.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hrelu ⊢
  refine (pow_le_pow_left₀ (Real.relu_nonneg _) hrelu 2).trans ?_
  have ha' : a * (Real.relu u) ^ 2 = a * (a + b) * (Real.relu u) ^ 2 := by rw [hab, mul_one]
  have hb' : b * (Real.relu v) ^ 2 = b * (a + b) * (Real.relu v) ^ 2 := by rw [hab, mul_one]
  nlinarith [sq_nonneg (Real.relu u - Real.relu v), mul_nonneg ha hb]
private lemma monotone_relu_sq : Monotone (fun z : ℝ ↦ (Real.relu z) ^ 2) :=
  fun _ _ huv ↦ pow_le_pow_left₀ (Real.relu_nonneg _) (Real.relu_mono huv) 2
private lemma affine_comb_of_eq_inner_add {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hS : Convex ℝ S)
    (haff : ∃ a : EuclideanSpace ℝ (Fin n), ∃ c : ℝ, ∀ y ∈ S, h y = ⟪a, y⟫_ℝ + c)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ S) (hv : v ∈ S) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    h (s • u + t • v) = s * h u + t * h v := by
  obtain ⟨a, c, hac⟩ := haff
  rw [hac (s • u + t • v) (hS hu hv hs ht hst), hac u hu, hac v hv,
    inner_add_right, inner_smul_right, inner_smul_right]
  have hc : c = (s + t) * c := by rw [hst, one_mul]
  linarith
private lemma convexOn_mul_of_eq_affine {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (α : ℝ) (hS : Convex ℝ S)
    (haff : ∃ a : EuclideanSpace ℝ (Fin n), ∃ c : ℝ, ∀ y ∈ S, h y = ⟪a, y⟫_ℝ + c) :
    ConvexOn ℝ S (fun y ↦ α * h y) :=
  ⟨hS, fun u hu v hv s t hs ht hst ↦ by
    simp only [smul_eq_mul]; rw [affine_comb_of_eq_inner_add hS haff hu hv hs ht hst]; ring_nf; rfl⟩
private lemma convexOn_sq_of_eq_affine {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hS : Convex ℝ S)
    (haff : ∃ a : EuclideanSpace ℝ (Fin n), ∃ c : ℝ, ∀ y ∈ S, h y = ⟪a, y⟫_ℝ + c) :
    ConvexOn ℝ S (fun y ↦ (h y) ^ 2) :=
  ⟨hS, fun u hu v hv s t hs ht hst ↦ by
    simp only [smul_eq_mul]; rw [affine_comb_of_eq_inner_add hS haff hu hv hs ht hst]
    have hs' : s * (h u) ^ 2 = s * (s + t) * (h u) ^ 2 := by rw [hst, mul_one]
    have ht' : t * (h v) ^ 2 = t * (s + t) * (h v) ^ 2 := by rw [hst, mul_one]
    nlinarith [sq_nonneg (h u - h v), mul_nonneg hs ht]⟩
private lemma convexOn_finset_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ i ∈ s, ConvexOn ℝ S (g i)) : ConvexOn ℝ S (fun y ↦ ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | insert i s hi ih =>
    rw [show (fun y ↦ ∑ j ∈ insert i s, g j y) = fun y ↦ g i y + ∑ j ∈ s, g j y from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- **Structural convexity of the ALN ReLU augmented Lagrangian**: if `P.domain` is convex,
`P.obj x` and all inequality constraints `P.ineqCon x · j` are convex on `P.domain`, all equality
constraints `P.eqCon x · i` are affine on `P.domain`, `0 ≤ μ j` for all `j`, and `0 ≤ ρ`, then
`P.alnAugLagrangian x ρ μ lam` is convex on `P.domain`. -/
theorem convexOn_alnAugLagrangian {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X} {ρ : ℝ} {μ : Fin p → ℝ} (lam : Fin q → ℝ)
    (hdom : Convex ℝ P.domain) (hobj : ConvexOn ℝ P.domain (P.obj x))
    (hineq : ∀ j, ConvexOn ℝ P.domain (fun y ↦ P.ineqCon x y j))
    (heq : ∀ i, ∃ a : EuclideanSpace ℝ (Fin n), ∃ c : ℝ,
      ∀ y ∈ P.domain, P.eqCon x y i = ⟪a, y⟫_ℝ + c)
    (hμ : ∀ j, 0 ≤ μ j) (hρ : 0 ≤ ρ) :
    ConvexOn ℝ P.domain (P.alnAugLagrangian x ρ μ lam) := by
  rw [P.alnAugLagrangian_def]
  have h1 : ConvexOn ℝ P.domain (fun y ↦ ∑ j, μ j * Real.relu (P.ineqCon x y j)) :=
    convexOn_finset_sum hdom Finset.univ fun j _ ↦
      (icnn_convex_composition convexOn_relu Real.relu_mono (hineq j)).smul (hμ j)
  have h2 : ConvexOn ℝ P.domain (fun y ↦ ∑ i, lam i * P.eqCon x y i) :=
    convexOn_finset_sum hdom Finset.univ fun i _ ↦
      convexOn_mul_of_eq_affine (lam i) hdom (heq i)
  have h3 : ConvexOn ℝ P.domain (fun y ↦ ∑ j, almIneqPenalty (P.ineqCon x y j)) :=
    convexOn_finset_sum hdom Finset.univ fun j _ ↦ by
      simpa only [almIneqPenalty_apply] using
        icnn_convex_composition convexOn_relu_sq monotone_relu_sq (hineq j)
  have h4 : ConvexOn ℝ P.domain (fun y ↦ ∑ i, almEqPenalty (P.eqCon x y i)) :=
    convexOn_finset_sum hdom Finset.univ fun i _ ↦ by
      simpa only [almEqPenalty_apply] using convexOn_sq_of_eq_affine hdom (heq i)
  exact ((hobj.add h1).add h2).add ((h3.add h4).smul (by positivity))

/-- **Structural convexity of the classical augmented Lagrangian**: if `P.domain` is convex,
`P.obj x` and all inequality constraints `P.ineqCon x · j` are convex on `P.domain`, all equality
constraints `P.eqCon x · i` are affine on `P.domain`, and `0 < ρ`, then
`P.classicalAugLagrangian x ρ μ lam` is convex on `P.domain` for arbitrary multipliers `μ` and
`lam`. -/
theorem convexOn_classicalAugLagrangian {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X} {ρ : ℝ} (μ : Fin p → ℝ) (lam : Fin q → ℝ)
    (hdom : Convex ℝ P.domain) (hobj : ConvexOn ℝ P.domain (P.obj x))
    (hineq : ∀ j, ConvexOn ℝ P.domain (fun y ↦ P.ineqCon x y j))
    (heq : ∀ i, ∃ a : EuclideanSpace ℝ (Fin n), ∃ c : ℝ,
      ∀ y ∈ P.domain, P.eqCon x y i = ⟪a, y⟫_ℝ + c)
    (hρ : 0 < ρ) :
    ConvexOn ℝ P.domain (P.classicalAugLagrangian x ρ μ lam) := by
  rw [P.classicalAugLagrangian_def]
  have h1 : ConvexOn ℝ P.domain
      (fun y ↦ ∑ j, ((max 0 (μ j + ρ * P.ineqCon x y j)) ^ 2 - (μ j) ^ 2)) :=
    convexOn_finset_sum hdom Finset.univ fun j _ ↦ by
      have hshift : ConvexOn ℝ P.domain (fun y ↦ μ j + ρ * P.ineqCon x y j) :=
        (convexOn_const (μ j) hdom).add ((hineq j).smul hρ.le)
      have hpen : ConvexOn ℝ P.domain (fun y ↦ (max 0 (μ j + ρ * P.ineqCon x y j)) ^ 2) := by
        have heq_relu : (fun y ↦ (max 0 (μ j + ρ * P.ineqCon x y j)) ^ 2) =
            fun y ↦ (Real.relu (μ j + ρ * P.ineqCon x y j)) ^ 2 :=
          funext fun y ↦ by rw [Real.relu_def]
        rw [heq_relu]
        exact icnn_convex_composition convexOn_relu_sq monotone_relu_sq hshift
      exact hpen.add (convexOn_const (-(μ j) ^ 2) hdom)
  have h2 : ConvexOn ℝ P.domain (fun y ↦ ∑ i, lam i * P.eqCon x y i) :=
    convexOn_finset_sum hdom Finset.univ fun i _ ↦
      convexOn_mul_of_eq_affine (lam i) hdom (heq i)
  have h3 : ConvexOn ℝ P.domain (fun y ↦ ∑ i, (P.eqCon x y i) ^ 2) :=
    convexOn_finset_sum hdom Finset.univ fun i _ ↦ convexOn_sq_of_eq_affine hdom (heq i)
  exact ((hobj.add (h1.smul (by positivity))).add h2).add (h3.smul (by positivity))

/-- **Simultaneous uniform `ε / 2` approximation and `ε`-accurate minimization on compact convex
Euclidean sets**: for any nonempty compact `Y : Set (EuclideanSpace ℝ (Fin n))`, `ConvexOn ℝ Y L`,
`ContinuousOn L Y`, and `0 < ε`, there exists a width-`1` nonnegative-weight ReLU `Ficnn` achieving
both `∀ y ∈ Y, |L y - evalFicnnEuclidean net y| ≤ ε / 2` and
`∀ y_k ∈ Y, IsMinOn (evalFicnnEuclidean net) Y y_k → L y_k ≤ sInf (L '' Y) + ε`. -/
theorem exists_ficnn_uniform_and_inner_approx_of_convexOn {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {L : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty) (hL_conv : ConvexOn ℝ Y L)
    (hL_cont : ContinuousOn L Y) (hε : 0 < ε) :
    ∃ (k : ℕ) (net : Ficnn (k := k) n 1 (fun _ ↦ 1)),
      net.IsNonnegWeights ∧
      (∀ y ∈ Y, |L y - evalFicnnEuclidean net y| ≤ ε / 2) ∧
      (∃ y_k ∈ Y, IsMinOn (evalFicnnEuclidean net) Y y_k) ∧
      ∀ y_k ∈ Y, IsMinOn (evalFicnnEuclidean net) Y y_k → L y_k ≤ sInf (L '' Y) + ε := by
  let K : Set (Fin n → ℝ) := WithLp.ofLp '' Y
  let f : (Fin n → ℝ) → ℝ := fun u ↦ L (WithLp.toLp 2 u)
  have hK_comp : IsCompact K := hY_comp.image (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
  have hmem_toLp : ∀ {u : Fin n → ℝ}, u ∈ K → WithLp.toLp 2 u ∈ Y := by
    rintro u ⟨y, hy, rfl⟩; simpa using hy
  have hf_conv : ConvexOn ℝ K f := by
    refine ⟨fun u hu v hv a b ha hb hab ↦ ?_, fun u hu v hv a b ha hb hab ↦ ?_⟩
    · refine ⟨a • WithLp.toLp 2 u + b • WithLp.toLp 2 v,
        hL_conv.1 (hmem_toLp hu) (hmem_toLp hv) ha hb hab, ?_⟩
      simp
    · simpa [f] using hL_conv.2 (hmem_toLp hu) (hmem_toLp hv) ha hb hab
  have hf_cont : ContinuousOn f K :=
    hL_cont.comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousOn fun _ hu ↦ hmem_toLp hu
  obtain ⟨k, net, hW, -, habs⟩ :=
    exists_ficnn_width_one_lt_and_abs_sub_lt_of_convexOn_compact hK_comp hf_conv hf_cont
      (half_pos hε)
  have hunif : ∀ y ∈ Y, |L y - evalFicnnEuclidean net y| ≤ ε / 2 := fun y hy ↦ by
    rw [abs_sub_comm]; exact (habs (WithLp.ofLp y) ⟨y, hy, rfl⟩).le
  obtain ⟨hex_f, ⟨yStar, hyStar, hmin_L⟩, hbound⟩ := exists_isMinOn_and_sub_le_two_mul hY_comp
    hY_ne hL_cont (continuous_evalFicnnEuclidean net).continuousOn hunif
  refine ⟨k, net, hW, hunif, hex_f, fun y_k hy_k hmin_f ↦ ?_⟩
  linarith [(hbound y_k hy_k hmin_f yStar hyStar hmin_L).2]

/-- **Convex-case uniform and inner-approximation accuracy (ALN augmented Lagrangian)**: when
`P.HasCompactFeasible x`, `P.HasSmoothFunctions x`, and `ConvexOn ℝ P.domain (P.alnAugLagrangian x
ρ μ lam)`, for any `0 < ε` there exists a width-`1` nonnegative-weight ReLU `Ficnn` satisfying both
uniform `ε / 2` approximation on `P.domain` and `ε`-accurate inner minimization. -/
theorem exists_ficnn_uniform_and_inner_approx_aln {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    {ρ : ℝ} {μ : Fin p → ℝ} {lam : Fin q → ℝ}
    (hconv : ConvexOn ℝ P.domain (P.alnAugLagrangian x ρ μ lam))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (net : Ficnn (k := k) n 1 (fun _ ↦ 1)),
      net.IsNonnegWeights ∧
      (∀ y ∈ P.domain, |P.alnAugLagrangian x ρ μ lam y - evalFicnnEuclidean net y| ≤ ε / 2) ∧
      (∃ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k) ∧
      ∀ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k →
        P.alnAugLagrangian x ρ μ lam y_k ≤ sInf (P.alnAugLagrangian x ρ μ lam '' P.domain) + ε :=
  exists_ficnn_uniform_and_inner_approx_of_convexOn hcomp.1 hcomp.domain_nonempty hconv
    (P.continuous_alnAugLagrangian_of_hasSmoothFunctions hsmooth ρ μ lam).continuousOn hε

/-- **Convex-case uniform and inner-approximation accuracy (classical augmented Lagrangian)**: when
`P.HasCompactFeasible x`, `P.HasSmoothFunctions x`, `0 < ρ`, and
`ConvexOn ℝ P.domain (P.classicalAugLagrangian x ρ μ lam)`, for any `0 < ε` there exists a width-`1`
nonnegative-weight ReLU `Ficnn` satisfying both uniform `ε / 2` approximation on `P.domain` and
`ε`-accurate inner minimization. -/
theorem exists_ficnn_uniform_and_inner_approx_classical {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    {ρ : ℝ} (hρ : 0 < ρ) {μ : Fin p → ℝ} {lam : Fin q → ℝ}
    (hconv : ConvexOn ℝ P.domain (P.classicalAugLagrangian x ρ μ lam))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (net : Ficnn (k := k) n 1 (fun _ ↦ 1)),
      net.IsNonnegWeights ∧
      (∀ y ∈ P.domain,
        |P.classicalAugLagrangian x ρ μ lam y - evalFicnnEuclidean net y| ≤ ε / 2) ∧
      (∃ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k) ∧
      ∀ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k →
        P.classicalAugLagrangian x ρ μ lam y_k ≤
          sInf (P.classicalAugLagrangian x ρ μ lam '' P.domain) + ε :=
  exists_ficnn_uniform_and_inner_approx_of_convexOn hcomp.1 hcomp.domain_nonempty hconv
    (P.contDiff_classicalAugLagrangian hρ μ lam hsmooth).continuous.continuousOn hε

/-- Concrete 1D smooth concave constrained program on `domain = {y | y 0 ∈ [-1, 1]}` with objective
`-(y 0)^2`, inequality constraint `(y 0)^2 - 1 ≤ 0`, and zero equality constraints. -/
def nonconvexConcave1DProgram : ParametricConstrainedProgram Unit 1 1 0 where
  domain := {y | y 0 ∈ Set.Icc (-1 : ℝ) 1}
  obj := fun _ y ↦ -(y 0) ^ 2
  ineqCon := fun _ y _ ↦ (y 0) ^ 2 - 1
  eqCon := fun _ _ ↦ Fin.elim0
theorem nonconvexConcave1DProgram_def :
    nonconvexConcave1DProgram =
      ⟨{y | y 0 ∈ Set.Icc (-1 : ℝ) 1}, fun _ y ↦ -(y 0) ^ 2,
        fun _ y _ ↦ (y 0) ^ 2 - 1, fun _ _ ↦ Fin.elim0⟩ := rfl
@[simp, grind =] theorem nonconvexConcave1DProgram_domain :
    nonconvexConcave1DProgram.domain = {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (-1 : ℝ) 1} :=
  rfl
@[simp, grind =] theorem nonconvexConcave1DProgram_obj (x : Unit) (y : EuclideanSpace ℝ (Fin 1)) :
    nonconvexConcave1DProgram.obj x y = -(y 0) ^ 2 := rfl
@[simp, grind =] theorem nonconvexConcave1DProgram_ineqCon (x : Unit)
    (y : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    nonconvexConcave1DProgram.ineqCon x y j = (y 0) ^ 2 - 1 := rfl
@[simp, grind =] theorem nonconvexConcave1DProgram_eqCon (x : Unit)
    (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 0) :
    nonconvexConcave1DProgram.eqCon x y i = i.elim0 := rfl

private lemma feasibleSet_nonconvexConcave1DProgram :
    nonconvexConcave1DProgram.feasibleSet () = nonconvexConcave1DProgram.domain := by
  ext y; simp only [ParametricConstrainedProgram.mem_feasibleSet_iff,
    ParametricConstrainedProgram.isFeasible_iff, nonconvexConcave1DProgram_domain,
    nonconvexConcave1DProgram_ineqCon, Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, fun _ ↦ by nlinarith, fun i ↦ i.elim0⟩⟩

/-- `nonconvexConcave1DProgram` satisfies `HasCompactFeasible ()`. -/
theorem hasCompactFeasible_nonconvexConcave1DProgram :
    nonconvexConcave1DProgram.HasCompactFeasible () := by
  have hdom_eq : nonconvexConcave1DProgram.domain =
      (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc (-1 : ℝ) 1 := by
    ext y
    simp only [nonconvexConcave1DProgram_domain, Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hy ↦ ⟨y 0, hy, ?_⟩, ?_⟩
    · ext i; rw [Fin.eq_zero i]
    · rintro ⟨t, ht, rfl⟩; exact ht
  have hcomp_dom : IsCompact nonconvexConcave1DProgram.domain := by
    rw [hdom_eq]
    exact isCompact_Icc.image
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))
  rw [ParametricConstrainedProgram.hasCompactFeasible_iff, feasibleSet_nonconvexConcave1DProgram]
  exact ⟨hcomp_dom, ⟨0, by simp⟩, hcomp_dom⟩

/-- `nonconvexConcave1DProgram` satisfies `HasSmoothFunctions ()`. -/
theorem hasSmoothFunctions_nonconvexConcave1DProgram :
    nonconvexConcave1DProgram.HasSmoothFunctions () := by
  have hcoord : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact ⟨(hcoord.pow 2).neg, fun _ ↦ (hcoord.pow 2).sub contDiff_const, fun i ↦ i.elim0⟩

/-- `nonconvexConcave1DProgram` satisfies `HasLICQOnFeasible ()`. -/
theorem hasLICQOnFeasible_nonconvexConcave1DProgram :
    nonconvexConcave1DProgram.HasLICQOnFeasible () := by
  intro y _
  let Q := nonconvexConcave1DProgram.toNonlinearProgram ()
  rw [Q.hasLICQ_iff_forall_sum_eq_zero y]
  intro ν lam hzero hsum
  have hν : ν = 0 := funext fun i ↦ i.elim0
  refine ⟨hν, funext fun j ↦ ?_⟩
  rw [Fin.eq_zero j, Pi.zero_apply]
  by_cases hact : (0 : Fin 1) ∈ Q.activeSet y
  · have hy_sq : (y 0) ^ 2 - 1 = 0 :=
      (nonconvexConcave1DProgram.mem_activeSet_toNonlinearProgram_iff ()).mp hact
    have hy_ne : y 0 ≠ 0 := by intro h0; rw [h0] at hy_sq; norm_num at hy_sq
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hfd_g : HasFDerivAt (Q.ineqCon 0) (-((2 * y 0) • L)) y := by
      have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2)
          ((2 * y 0) • L) y := by
        simpa [L, pow_one] using (L.hasFDerivAt (x := y)).pow 2
      exact (hsq.sub_const 1).neg
    have heval := DFunLike.congr_fun hsum (EuclideanSpace.single 0 1)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_one, hfd_g.fderiv]
      at heval
    change lam 0 * (-((2 * y 0) * L (EuclideanSpace.single 0 1))) = 0 at heval
    have hL1 : L (EuclideanSpace.single 0 1) = 1 := by simp [L]
    rw [hL1, mul_one] at heval
    rcases mul_eq_zero.mp heval with hlam0 | h2y
    · exact hlam0
    · exact absurd (by linarith : y 0 = 0) hy_ne
  · exact hzero 0 hact

/-- `nonconvexConcave1DProgram` satisfies `HasMFCQOnFeasible ()`. -/
theorem hasMFCQOnFeasible_nonconvexConcave1DProgram :
    nonconvexConcave1DProgram.HasMFCQOnFeasible () :=
  hasLICQOnFeasible_nonconvexConcave1DProgram.hasMFCQOnFeasible

/-- **Sharpness counterexample to nonconvex uniform ICNN approximation of the augmented
Lagrangian**: `nonconvexConcave1DProgram` satisfies all standing regularity assumptions
(`HasCompactFeasible`, `HasSmoothFunctions`, `HasLICQOnFeasible`, and `HasMFCQOnFeasible`), yet at
`ρ = 1, μ = 0, lam = Fin.elim0`, no nonnegative-weight ReLU `Ficnn` of any depth or width achieves
uniform error `< 1 / 2` on `domain` against either `alnAugLagrangian` or
`classicalAugLagrangian`. -/
theorem counterexample_nonconvex_augLagrangian_uniform_approx :
    nonconvexConcave1DProgram.HasCompactFeasible () ∧
    nonconvexConcave1DProgram.HasSmoothFunctions () ∧
    nonconvexConcave1DProgram.HasLICQOnFeasible () ∧
    nonconvexConcave1DProgram.HasMFCQOnFeasible () ∧
    (¬ ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) 1 1 width),
      net.IsNonnegWeights ∧
      ∀ y ∈ nonconvexConcave1DProgram.domain,
        |nonconvexConcave1DProgram.alnAugLagrangian () 1 0 Fin.elim0 y -
          evalFicnnEuclidean net y| < 1 / 2) ∧
    (¬ ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) 1 1 width),
      net.IsNonnegWeights ∧
      ∀ y ∈ nonconvexConcave1DProgram.domain,
        |nonconvexConcave1DProgram.classicalAugLagrangian () 1 0 Fin.elim0 y -
          evalFicnnEuclidean net y| < 1 / 2) := by
  refine ⟨hasCompactFeasible_nonconvexConcave1DProgram,
    hasSmoothFunctions_nonconvexConcave1DProgram,
    hasLICQOnFeasible_nonconvexConcave1DProgram,
    hasMFCQOnFeasible_nonconvexConcave1DProgram, ?_, ?_⟩
  · rintro ⟨k, width, net, hW, hlt⟩
    refine not_exists_ficnn_approx_neg_sq ⟨k, width, net, hW, fun u hu ↦ ?_⟩
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 u
    have hy_dom : y ∈ nonconvexConcave1DProgram.domain := hu
    have hy_feas : nonconvexConcave1DProgram.IsFeasible () y := by
      rw [← nonconvexConcave1DProgram.mem_feasibleSet_iff, feasibleSet_nonconvexConcave1DProgram]
      exact hy_dom
    have haln : nonconvexConcave1DProgram.alnAugLagrangian () 1 0 Fin.elim0 y = -(u 0) ^ 2 := by
      rw [nonconvexConcave1DProgram.alnAugLagrangian_eq_obj_of_isFeasible 1 0 Fin.elim0 hy_feas]
      rfl
    have hbound := hlt y hy_dom
    rw [haln, evalFicnnEuclidean_apply, WithLp.ofLp_toLp, abs_sub_comm] at hbound
    exact hbound
  · rintro ⟨k, width, net, hW, hlt⟩
    refine not_exists_ficnn_approx_neg_sq ⟨k, width, net, hW, fun u hu ↦ ?_⟩
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 u
    have hy_dom : y ∈ nonconvexConcave1DProgram.domain := hu
    have hle : (u 0) ^ 2 - 1 ≤ 0 := by nlinarith [hu.1, hu.2]
    have hcl :
        nonconvexConcave1DProgram.classicalAugLagrangian () 1 0 Fin.elim0 y = -(u 0) ^ 2 := by
      simp only [ParametricConstrainedProgram.classicalAugLagrangian_apply,
        nonconvexConcave1DProgram_obj, nonconvexConcave1DProgram_ineqCon, Pi.zero_apply, zero_add,
        one_mul, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty]
      rw [max_eq_left hle]
      ring
    have hbound := hlt y hy_dom
    rw [hcl, evalFicnnEuclidean_apply, WithLp.ofLp_toLp, abs_sub_comm] at hbound
    exact hbound

end ConvexAndCounterexample

/-! ### 4. Nonsmooth First-Order Properties of ReLU Compositions -/

section ReluComposition

private lemma tendsto_line_nhdsGT {n : ℕ} (yBar v : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ ↦ yBar + t • v) (𝓝[>] (0 : ℝ)) (𝓝 yBar) := by
  have hc : Continuous (fun t : ℝ ↦ yBar + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (by simpa using hc.tendsto (0 : ℝ) :
    Tendsto (fun t : ℝ ↦ yBar + t • v) (𝓝 0) (𝓝 yBar)).mono_left nhdsWithin_le_nhds

/-- **Inactive negative branch of ReLU composition**: if `φ` is continuous at `yBar` and
`φ yBar < 0`, then `Real.relu (φ yBar) = 0` and there exists an open neighborhood `U` of `yBar` on
which `φ y < 0`, `Real.relu (φ y) = 0`, `HasFDerivAt (fun z ↦ Real.relu (φ z)) 0 y`, and
`∇ (fun z ↦ Real.relu (φ z)) y = 0`. -/
theorem relu_comp_neg_nhds {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {yBar : EuclideanSpace ℝ (Fin n)} (hcont : ContinuousAt φ yBar) (hneg : φ yBar < 0) :
    Real.relu (φ yBar) = 0 ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ yBar ∈ U ∧
        ∀ y ∈ U, φ y < 0 ∧ Real.relu (φ y) = 0 ∧
          HasFDerivAt (fun z ↦ Real.relu (φ z)) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y ∧
          ∇ (fun z ↦ Real.relu (φ z)) y = 0 := by
  refine ⟨Real.relu_of_nonpos hneg.le, ?_⟩
  obtain ⟨U, hUS, hU_open, hyU⟩ := mem_nhds_iff.mp (hcont.eventually (gt_mem_nhds hneg))
  refine ⟨U, hU_open, hyU, fun y hy ↦ ?_⟩
  have hy_neg : φ y < 0 := hUS hy
  have hev : (fun z ↦ Real.relu (φ z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU_open.mem_nhds hy] with z hz; exact Real.relu_of_nonpos (hUS hz).le
  have hfd : HasFDerivAt (fun z ↦ Real.relu (φ z)) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev
  have hgrad : ∇ (fun z ↦ Real.relu (φ z)) y = 0 :=
    (hasGradientAt_iff_hasFDerivAt.mpr (by simpa only [map_zero] using hfd)).gradient
  exact ⟨hy_neg, Real.relu_of_nonpos hy_neg.le, hfd, hgrad⟩

/-- **Strictly positive branch of ReLU composition**: if `ContDiffAt ℝ 1 φ yBar` and `0 < φ yBar`,
then `Real.relu (φ yBar) = φ yBar > 0` and there exists an open neighborhood `U` of `yBar` on which
`0 < φ y`, `Real.relu (φ y) = φ y`, `HasFDerivAt (fun z ↦ Real.relu (φ z)) (fderiv ℝ φ y) y`, and
`∇ (fun z ↦ Real.relu (φ z)) y = ∇ φ y`. -/
theorem relu_comp_pos_nhds {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {yBar : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 1 φ yBar) (hpos : 0 < φ yBar) :
    (Real.relu (φ yBar) = φ yBar ∧ 0 < Real.relu (φ yBar)) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ yBar ∈ U ∧
        ∀ y ∈ U, 0 < φ y ∧ Real.relu (φ y) = φ y ∧
          HasFDerivAt (fun z ↦ Real.relu (φ z)) (fderiv ℝ φ y) y ∧
          ∇ (fun z ↦ Real.relu (φ z)) y = ∇ φ y := by
  have hval : Real.relu (φ yBar) = φ yBar := Real.relu_of_nonneg hpos.le
  refine ⟨⟨hval, by rwa [hval]⟩, ?_⟩
  obtain ⟨U, hUS, hU_open, hyU⟩ := mem_nhds_iff.mp
    ((hφ.continuousAt.eventually (lt_mem_nhds hpos)).and
      ((hφ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero))
  refine ⟨U, hU_open, hyU, fun y hy ↦ ?_⟩
  obtain ⟨hy_pos, hy_diff⟩ := hUS hy
  have hev : (fun z ↦ Real.relu (φ z)) =ᶠ[𝓝 y] φ := by
    filter_upwards [hU_open.mem_nhds hy] with z hz; exact Real.relu_of_nonneg (hUS hz).1.le
  exact ⟨hy_pos, Real.relu_of_nonneg hy_pos.le,
    hy_diff.hasFDerivAt.congr_of_eventuallyEq hev,
    (hasGradientAt_iff_hasFDerivAt.mpr
      (hy_diff.hasGradientAt.hasFDerivAt.congr_of_eventuallyEq hev)).gradient⟩

/-- **Active-boundary value of ReLU composition**: if `φ yBar = 0`, then `Real.relu (φ yBar) = 0`.
-/
theorem relu_comp_zero_apply {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {yBar : EuclideanSpace ℝ (Fin n)} (h0 : φ yBar = 0) :
    Real.relu (φ yBar) = 0 := by rw [h0, Real.relu_zero]

/-- **Active-boundary non-differentiability of ReLU composition**: if `φ yBar = 0`, `φ` is
differentiable at `yBar`, and `∇ φ yBar ≠ 0`, then `y ↦ Real.relu (φ y)` is not differentiable at
`yBar`. -/
theorem relu_comp_zero_not_differentiableAt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {yBar : EuclideanSpace ℝ (Fin n)} (h0 : φ yBar = 0)
    (hdiff : DifferentiableAt ℝ φ yBar) (hgrad : ∇ φ yBar ≠ 0) :
    ¬ DifferentiableAt ℝ (fun y ↦ Real.relu (φ y)) yBar := by
  intro hR
  let v : EuclideanSpace ℝ (Fin n) := ∇ φ yBar
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hgrad
  have hvv_eq : ⟪∇ φ yBar, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  let ε : ℝ := ‖v‖ / 4
  have hε : 0 < ε := div_pos hv_pos (by norm_num)
  have hφ_fd := hdiff.hasGradientAt.hasFDerivAt
  have hR_fd := hR.hasFDerivAt
  let R' := fderiv ℝ (fun y ↦ Real.relu (φ y)) yBar
  have hev_all :=
    (((((tendsto_line_nhdsGT yBar v).eventually (hφ_fd.isLittleO.bound hε)).and
        ((tendsto_line_nhdsGT yBar v).eventually (hR_fd.isLittleO.bound hε))).and
      (((tendsto_line_nhdsGT yBar (-v)).eventually (hφ_fd.isLittleO.bound hε)).and
        ((tendsto_line_nhdsGT yBar (-v)).eventually (hR_fd.isLittleO.bound hε)))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))
  obtain ⟨t, ⟨⟨⟨hφp, hRp⟩, ⟨hφm, hRm⟩⟩, ht_pos⟩⟩ := hev_all.exists
  have ht0 : 0 < t := ht_pos
  simp only [add_sub_cancel_left, smul_neg, h0, Real.relu_zero, sub_zero,
    ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul,
    InnerProductSpace.toDual_apply_apply, hvv_eq, smul_eq_mul, norm_neg, norm_smul,
    Real.norm_of_nonneg ht0.le, Real.norm_eq_abs] at hφp hRp hφm hRm
  have hφm_nonpos : φ (yBar + -(t • v)) ≤ 0 := by
    dsimp only [ε] at hφm; nlinarith [abs_le.mp hφm, mul_pos ht0 (sq_pos_of_pos hv_pos)]
  rw [Real.relu_of_nonpos hφm_nonpos] at hRm
  have hφp_nonneg : 0 ≤ φ (yBar + t • v) := by
    dsimp only [ε] at hφp; nlinarith [abs_le.mp hφp, mul_pos ht0 (sq_pos_of_pos hv_pos)]
  rw [Real.relu_of_nonneg hφp_nonneg] at hRp
  have h1 : t * R' v ≤ t * (‖v‖ ^ 2 / 4) := by
    dsimp only [R', ε] at hRm ⊢; nlinarith [abs_le.mp hRm]
  have h2 : t * (‖v‖ ^ 2 / 2) ≤ t * R' v := by
    dsimp only [R', ε] at hφp hRp ⊢; nlinarith [abs_le.mp hφp, abs_le.mp hRp]
  nlinarith [mul_pos ht0 (sq_pos_of_pos hv_pos)]

private lemma mul_le_relu_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    α * z ≤ Real.relu z := by
  rcases le_total z 0 with hz | hz
  · rw [Real.relu_of_nonpos hz]; exact mul_nonpos_of_nonneg_of_nonpos hα.1 hz
  · rw [Real.relu_of_nonneg hz]; nlinarith [hα.2]
private lemma relu_add_le_of_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.relu (a + b) ≤ Real.relu a + b := by
  rw [Real.relu_def, Real.relu_def]
  exact max_le (by linarith [le_max_left (0 : ℝ) a]) (by linarith [le_max_right (0 : ℝ) a])
private lemma relu_mul_of_pos {t : ℝ} (ht : 0 < t) (z : ℝ) :
    Real.relu (t * z) = t * Real.relu z := by
  rcases le_total z 0 with hz | hz
  · rw [Real.relu_of_nonpos hz, mul_zero,
      Real.relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le hz)]
  · rw [Real.relu_of_nonneg hz, Real.relu_of_nonneg (mul_nonneg ht.le hz)]
private lemma relu_sub_relu_le (a b : ℝ) : Real.relu a - Real.relu b ≤ Real.relu (a - b) := by
  refine sub_le_iff_le_add.mpr ?_; rw [Real.relu_def]
  refine max_le (add_nonneg (Real.relu_nonneg _) (Real.relu_nonneg _)) ?_
  have hab : a - b ≤ Real.relu (a - b) := by rw [Real.relu_def]; exact le_max_right 0 (a - b)
  have hb : b ≤ Real.relu b := by rw [Real.relu_def]; exact le_max_right 0 b
  linarith
private lemma exists_mem_Icc_smul_of_forall_le_relu {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ξ φ' : E →L[ℝ] ℝ}
    (hle : ∀ v : E, ξ v ≤ Real.relu (φ' v)) : ∃ α ∈ Set.Icc (0 : ℝ) 1, ξ = α • φ' := by
  by_cases hzero : ∀ w : E, φ' w = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [zero_smul]; ext v
    have hpos : ξ v ≤ 0 := by simpa [hzero v] using hle v
    have hneg : -ξ v ≤ 0 := by simpa [ξ.map_neg, hzero (-v)] using hle (-v)
    change ξ v = 0; linarith
  · push Not at hzero; obtain ⟨w, hw⟩ := hzero
    let v₀ : E := (φ' w)⁻¹ • w
    have hφ'v₀ : φ' v₀ = 1 := by simp [v₀, inv_mul_cancel₀ hw]
    let α : ℝ := ξ v₀
    have hα_hi : α ≤ 1 := by have h1 := hle v₀; rwa [hφ'v₀, Real.relu_of_nonneg zero_le_one] at h1
    have hα_lo : 0 ≤ α := by
      have hm1 := hle (-v₀)
      rw [ξ.map_neg, φ'.map_neg, hφ'v₀, Real.relu_of_nonpos (by norm_num)] at hm1
      dsimp [α]; linarith
    refine ⟨α, ⟨hα_lo, hα_hi⟩, ?_⟩; ext v
    let u : E := v - (φ' v) • v₀
    have hφ'u : φ' u = 0 := by simp [u, hφ'v₀]
    have hu_pos : ξ u ≤ 0 := by simpa [hφ'u] using hle u
    have hu_neg : -ξ u ≤ 0 := by
      have h := hle (-u); rwa [ξ.map_neg, φ'.map_neg, hφ'u, neg_zero, Real.relu_zero] at h
    have hξu : ξ u = 0 := le_antisymm hu_pos (by linarith)
    have hdecomp : ξ u = ξ v - φ' v * α := by simp [u, α]
    change ξ v = α * φ' v; linarith

/-- **Fréchet subdifferential of ReLU composition at an active boundary point**: if `φ yBar = 0`
and `HasFDerivAt φ φ' yBar`, then
`VariationalAnalysis.frechetSubdiff (fun y ↦ (Real.relu (φ y) : EReal)) yBar =
  {ξ | ∃ α ∈ Set.Icc (0 : ℝ) 1, ξ = α • φ'}`. -/
theorem relu_comp_zero_frechetSubdiff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {yBar : EuclideanSpace ℝ (Fin n)}
    (h0 : φ yBar = 0) (hφ : HasFDerivAt φ φ' yBar) :
    VariationalAnalysis.frechetSubdiff (fun y ↦ (Real.relu (φ y) : EReal)) yBar =
      {ξ | ∃ α ∈ Set.Icc (0 : ℝ) 1, ξ = α • φ'} := by
  ext ξ
  simp only [VariationalAnalysis.mem_frechetSubdiff_coe_iff, Set.mem_ofPred_eq,
    relu_comp_zero_apply h0, zero_add]
  refine ⟨fun hξ ↦ exists_mem_Icc_smul_of_forall_le_relu fun v ↦ ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (2 * (‖v‖ + 1))
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hline := tendsto_line_nhdsGT yBar v
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (ξ ((yBar + t • v) - yBar) - ε * ‖(yBar + t • v) - yBar‖ ≤
          Real.relu (φ (yBar + t • v)) ∧
        ‖φ (yBar + t • v) - φ yBar - φ' ((yBar + t • v) - yBar)‖ ≤
          ε * ‖(yBar + t • v) - yBar‖) ∧ 0 < t :=
      ((hline.eventually (hξ ε hε)).and (hline.eventually (hφ.isLittleO.bound hε))).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    obtain ⟨t, ⟨⟨hsub, hlin⟩, ht_pos⟩⟩ := hev.exists
    rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hsub
    rw [add_sub_cancel_left, h0, sub_zero, φ'.map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs] at hlin
    have hφ_le : φ (yBar + t • v) ≤ t * φ' v + ε * (t * ‖v‖) := by linarith [abs_le.mp hlin]
    have hrelu_le : Real.relu (φ (yBar + t • v)) ≤ t * Real.relu (φ' v) + ε * (t * ‖v‖) :=
      (Real.relu_mono hφ_le).trans
        ((relu_add_le_of_nonneg _ (by positivity)).trans_eq (by rw [relu_mul_of_pos ht_pos]))
    have ht_ineq : t * ξ v ≤ t * (Real.relu (φ' v) + 2 * ε * ‖v‖) := by linarith
    have hξv : ξ v ≤ Real.relu (φ' v) + 2 * ε * ‖v‖ := le_of_mul_le_mul_left ht_ineq ht_pos
    have h2ε : 2 * ε * ‖v‖ ≤ δ := by
      dsimp [ε]
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    linarith
  · rintro ⟨α, hα, rfl⟩ ε hε
    filter_upwards [hφ.isLittleO.bound hε] with y hy
    rw [h0, sub_zero, Real.norm_eq_abs] at hy
    have hdiff : φ' (y - yBar) - φ y ≤ ε * ‖y - yBar‖ := by linarith [abs_le.mp hy]
    have hα_diff : α * φ' (y - yBar) - α * φ y ≤ ε * ‖y - yBar‖ := by
      calc α * φ' (y - yBar) - α * φ y = α * (φ' (y - yBar) - φ y) := (mul_sub _ _ _).symm
        _ ≤ α * (ε * ‖y - yBar‖) := mul_le_mul_of_nonneg_left hdiff hα.1
        _ ≤ 1 * (ε * ‖y - yBar‖) :=
            mul_le_mul_of_nonneg_right hα.2 (mul_nonneg hε.le (norm_nonneg _))
        _ = ε * ‖y - yBar‖ := one_mul _
    change α * φ' (y - yBar) - ε * ‖y - yBar‖ ≤ Real.relu (φ y)
    linarith [mul_le_relu_of_mem_Icc hα (φ y)]

/-- **Clarke generalized gradient of ReLU composition at an active boundary point**: if
`φ yBar = 0` and `ContDiffAt ℝ 1 φ yBar`, then
`VariationalAnalysis.clarkeSubdiff (fun y ↦ Real.relu (φ y)) yBar =
  {ξ | ∃ α ∈ Set.Icc (0 : ℝ) 1, ξ = α • fderiv ℝ φ yBar}`. -/
theorem relu_comp_zero_clarkeSubdiff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {yBar : EuclideanSpace ℝ (Fin n)} (h0 : φ yBar = 0) (hφ : ContDiffAt ℝ 1 φ yBar) :
    VariationalAnalysis.clarkeSubdiff (fun y ↦ Real.relu (φ y)) yBar =
      {ξ | ∃ α ∈ Set.Icc (0 : ℝ) 1, ξ = α • fderiv ℝ φ yBar} := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_) ?_
  · rw [Set.mem_ofPred_eq]
    have hsf := hφ.hasStrictFDerivAt_fderiv one_ne_zero
    refine exists_mem_Icc_smul_of_forall_le_relu fun v ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (‖v‖ + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hψ : Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1 + p.2 • v, p.1))
        (𝓝 yBar ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (yBar, yBar)) := by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1 + p.2 • v, p.1)) :=
        (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
      exact (by simpa using hc.tendsto (yBar, (0 : ℝ)) :
        Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1 + p.2 • v, p.1)) (𝓝 (yBar, 0))
          (𝓝 (yBar, yBar))).mono_left
        (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
    have hev : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 yBar ×ˢ 𝓝[>] (0 : ℝ),
        ((((Real.relu (φ (p.1 + p.2 • v)) - Real.relu (φ p.1)) / p.2 : ℝ) : EReal)) ≤
          ((Real.relu (fderiv ℝ φ yBar v) + δ : ℝ) : EReal) := by
      filter_upwards [hψ.eventually (hsf.isLittleO.bound hε),
        prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hbd hp_pos
      have ht_pos : 0 < p.2 := hp_pos.2
      change ‖φ (p.1 + p.2 • v) - φ p.1 - fderiv ℝ φ yBar (p.1 + p.2 • v - p.1)‖ ≤
        ε * ‖p.1 + p.2 • v - p.1‖ at hbd
      rw [add_sub_cancel_left, (fderiv ℝ φ yBar).map_smul, smul_eq_mul, Real.norm_eq_abs,
        norm_smul, Real.norm_of_nonneg ht_pos.le] at hbd
      have hq_le : (φ (p.1 + p.2 • v) - φ p.1) / p.2 ≤ fderiv ℝ φ yBar v + δ := by
        rw [div_le_iff₀ ht_pos]
        have hεv : ε * ‖v‖ ≤ δ := by
          dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
        nlinarith [abs_le.mp hbd, mul_le_mul_of_nonneg_left hεv ht_pos.le]
      rw [EReal.coe_le_coe_iff]
      calc (Real.relu (φ (p.1 + p.2 • v)) - Real.relu (φ p.1)) / p.2
          ≤ Real.relu (φ (p.1 + p.2 • v) - φ p.1) / p.2 :=
            div_le_div_of_nonneg_right (relu_sub_relu_le _ _) ht_pos.le
        _ = Real.relu ((φ (p.1 + p.2 • v) - φ p.1) / p.2) := by
            rw [div_eq_inv_mul, div_eq_inv_mul, relu_mul_of_pos (inv_pos.mpr ht_pos)]
        _ ≤ Real.relu (fderiv ℝ φ yBar v + δ) := Real.relu_mono hq_le
        _ ≤ Real.relu (fderiv ℝ φ yBar v) + δ := relu_add_le_of_nonneg _ hδ.le
    have hlimsup : VariationalAnalysis.clarkeDirDeriv (fun y ↦ Real.relu (φ y)) yBar v ≤
        ((Real.relu (fderiv ℝ φ yBar v) + δ : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      refine le_of_le_of_eq ?_ (Filter.limsup_const (f := 𝓝 yBar ×ˢ 𝓝[>] (0 : ℝ))
        ((Real.relu (fderiv ℝ φ yBar v) + δ : ℝ) : EReal))
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun _ hc ↦ (hev.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂
    exact EReal.coe_le_coe_iff.mp
      ((VariationalAnalysis.mem_clarkeSubdiff_iff.mp hξ v).trans hlimsup)
  · rw [← relu_comp_zero_frechetSubdiff h0 (hφ.differentiableAt one_ne_zero).hasFDerivAt]
    exact VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff _ yBar

/-- **Hilbert-space gradient form of the Clarke subdifferential of ReLU composition at `0`**: if
`φ yBar = 0` and `ContDiffAt ℝ 1 φ yBar`, then every Clarke generalized gradient of
`y ↦ Real.relu (φ y)` at `yBar` is the Riesz dual of `α • ∇ φ yBar` for some `α ∈ [0, 1]`. -/
theorem relu_comp_zero_clarkeSubdiff_gradient {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {yBar : EuclideanSpace ℝ (Fin n)} (h0 : φ yBar = 0) (hφ : ContDiffAt ℝ 1 φ yBar) :
    VariationalAnalysis.clarkeSubdiff (fun y ↦ Real.relu (φ y)) yBar =
      {ξ | ∃ α ∈ Set.Icc (0 : ℝ) 1,
        ξ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (α • ∇ φ yBar)} := by
  rw [relu_comp_zero_clarkeSubdiff h0 hφ]
  have hfderiv := (hφ.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt.fderiv
  ext ξ; simp only [Set.mem_ofPred_eq, hfderiv, map_smul]

end ReluComposition

end Papers.arxiv_2505_04037
