module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis and Panos Parpas,
"Convergence rates of Newton's method for strongly self-concordant minimization",
arXiv:2507.23558 (v1), https://arxiv.org/abs/2507.23558. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.SelfConcordant.Defs

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import PaperLib.Optimization.SelfConcordant.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularized Log-Sum-Exp Strong Self-Concordance Analysis (`arXiv:2507.23558v1`)

Formalization under standard Lean axioms of the regularized log-sum-exp example in Section 2 of
Nick Tsipinakis and Panos Parpas, *Convergence rates of Newton's method for strongly
self-concordant minimization* (`arXiv:2507.23558v1`, <https://arxiv.org/abs/2507.23558>,
`sn-article.tex`, `\eqref{eq: example strong self concordance}`,
lines 223–227):

1. **Exact paper objective (`Papers.arxiv_2507_23558.paperLogSumExpObj`)**: `C^∞` (hence `C^2`
   and `C^3`) smoothness, `Finset.logSumExp` and `Fin m` / `Fin n` dot-product bridges,
   softmax-variance Hessian quadratic form, `ℓ₂ • 1` Loewner lower bound, `PosDef` Hessian,
   global strict convexity, boundedness below, and unique global minimizer attainment for
   `[Nonempty κ]` and `0 < ℓ₂`.
2. **Counterexamples for unconstrained `a_i` on `\eqref{eq: example strong self concordance}`**:
   concrete 2D objective `Papers.arxiv_2507_23558.erratum1PaperLogSumExpObj` satisfying all
   standing assumptions (`ℓ₂ = 1 > 0`, `C^∞`, strictly convex, `PosDef` Hessian, unique minimizer)
   while refuting `IsStronglySelfConcordant · 2`, plus
   `Papers.arxiv_2507_23558.not_exists_universal_isStronglySelfConcordant_paperLogSumExpObj`
   showing no `a`-independent parameter `M` holds without norm bounds or quadratic data
   regularization.
3. **Norm-bounded strong self-concordance (`Papers.arxiv_2507_23558.paperLogSumExpObj`)**:
   `2 R^3`-Lipschitz Hessian quadratic-form bound under `∀ i, ‖a i‖ ≤ R`, strong self-concordance
   with `M = 2 * R ^ 3 / ℓ₂ ^ (3 / 2)`, and exact `M = 2` specialization when `∀ i, ‖a i‖ ≤ √ℓ₂`.
4. **Rodomanov–Nesterov quadratic-regularized objective
   (`Papers.arxiv_2507_23558.quadRegLogSumExpObj`)**: restoring `(1 / 2) * ∑ i, ⟪a i, x⟫_ℝ ^ 2`
   yields `C^∞` smoothness, `PosDef` Hessians, strict convexity, unique minimizer attainment, and
   unconditional `2`-strong self-concordance (and `1`-self-concordance) for all `a`, `b`, and
   `0 < ℓ₂`.

## Main declarations

* **Exact paper objective and standing assumptions**:
  `Papers.arxiv_2507_23558.paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.paperLogSumExpObj_def`,
  `Papers.arxiv_2507_23558.paperLogSumExpObj_eq_logSumExp`,
  `Papers.arxiv_2507_23558.paperLogSumExpObj_fin_eq_dotProduct`,
  `Papers.arxiv_2507_23558.contDiff_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.contDiff_two_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.contDiff_three_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.dotProduct_hessianMat_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.loewner_le_hessianMat_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.posDef_hessianMat_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.strictConvexOn_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.bddBelow_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.existsUnique_isMinOn_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.paperLogSumExpObj_fin_standing_assumptions`.
* **Counterexamples**:
  `Papers.arxiv_2507_23558.erratum1PaperVec`,
  `Papers.arxiv_2507_23558.erratum1PaperLogSumExpObj`,
  `Papers.arxiv_2507_23558.not_isStronglySelfConcordant_erratum1PaperLogSumExpObj_two`,
  `Papers.arxiv_2507_23558.erratum1_paperLogSumExpObj_counterexample`,
  `Papers.arxiv_2507_23558.not_exists_universal_isStronglySelfConcordant_paperLogSumExpObj`.
* **Norm-bounded repair**:
  `Papers.arxiv_2507_23558.abs_dotProduct_hessianMat_sub_paperLogSumExpObj_le`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_of_norm_le`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_two_of_norm_le_sqrt`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_fin_of_norm_le`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_fin_two_of_norm_le_sqrt`.
* **Quadratic-regularized repair**:
  `Papers.arxiv_2507_23558.quadRegLogSumExpObj`,
  `Papers.arxiv_2507_23558.quadRegLogSumExpObj_def`,
  `Papers.arxiv_2507_23558.quadRegLogSumExpObj_eq_logSumExp`,
  `Papers.arxiv_2507_23558.quadRegLogSumExpObj_fin_eq_dotProduct`,
  `Papers.arxiv_2507_23558.contDiff_quadRegLogSumExpObj`,
  `Papers.arxiv_2507_23558.dotProduct_hessianMat_quadRegLogSumExpObj`,
  `Papers.arxiv_2507_23558.loewner_le_hessianMat_quadRegLogSumExpObj`,
  `Papers.arxiv_2507_23558.posDef_hessianMat_quadRegLogSumExpObj`,
  `Papers.arxiv_2507_23558.strictConvexOn_quadRegLogSumExpObj`,
  `Papers.arxiv_2507_23558.bddBelow_quadRegLogSumExpObj`,
  `Papers.arxiv_2507_23558.existsUnique_isMinOn_quadRegLogSumExpObj`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_quadRegLogSumExpObj_two`,
  `Papers.arxiv_2507_23558.isSelfConcordant_quadRegLogSumExpObj_one`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_quadRegLogSumExpObj_fin_two`.

## Source correspondence

Read against `sn-article.tex` (Section 2, lines 184–227):

* Standing minimization assumptions (lines 184–193):
  `Papers.arxiv_2507_23558.contDiff_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.posDef_hessianMat_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.strictConvexOn_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.bddBelow_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.existsUnique_isMinOn_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.paperLogSumExpObj_fin_standing_assumptions`.
* `\eqref{eq: example strong self concordance}` (lines 224–227):
  `Papers.arxiv_2507_23558.paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.paperLogSumExpObj_eq_logSumExp`,
  `Papers.arxiv_2507_23558.paperLogSumExpObj_fin_eq_dotProduct`,
  `Papers.arxiv_2507_23558.dotProduct_hessianMat_paperLogSumExpObj`,
  `Papers.arxiv_2507_23558.erratum1_paperLogSumExpObj_counterexample`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_of_norm_le`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_paperLogSumExpObj_two_of_norm_le_sqrt`,
  `Papers.arxiv_2507_23558.quadRegLogSumExpObj`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_quadRegLogSumExpObj_two`.

## Formalization notes

* Lines 224–227 (`\eqref{eq: example strong self concordance}`): the displayed log-sum-exp example
  writes a linear middle term `(1 / 2) ∑_{i=1}^m a_i^T x` alongside `(ℓ₂ / 2) ‖x‖^2` and states
  strong self-concordance with `M = 2` for arbitrary `a_i ∈ ℝ^n` and `ℓ₂ > 0` (citing Rodomanov
  and Nesterov, 2021). Because the linear sum has zero Hessian, the written objective need not
  satisfy `IsStronglySelfConcordant · 2` when `a_i` is unconstrained: on `ℝ^2` with `m = 2`,
  `ℓ₂ = 1`, `b = 0`, and `a = ![![5, 0], ![-5, 0]]`, testing `(x, y, z, w) = (e₀, 0, e₀, e₀)` along
  `e₀ = ![1, 0]` refutes `M = 2`
  (`Papers.arxiv_2507_23558.erratum1_paperLogSumExpObj_counterexample`), and rescaling `a`
  refutes any fixed `a`-independent `M`
  (`Papers.arxiv_2507_23558.not_exists_universal_isStronglySelfConcordant_paperLogSumExpObj`).
  Two complementary resolutions hold: bounding `∀ i, ‖a i‖ ≤ R` (`0 < R`) gives strong
  `paperLogSumExpObj` with `M = 2 * R ^ 3 / ℓ₂ ^ (3 / 2)` (and `M = 2` when `∀ i, ‖a i‖ ≤ √ℓ₂`),
  while restoring `(1 / 2) ∑_{i=1}^m (a_i^T x)^2`
  (`Papers.arxiv_2507_23558.quadRegLogSumExpObj`) gives `M = 2` unconditionally for all `a_i`,
  `b_i`, and `ℓ₂ > 0`.
-/

public section

namespace Papers.arxiv_2507_23558

open Filter InnerProductSpace MeasureTheory Optimization Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

/-! ### Private calculus, softmax-variance, and coercivity helpers -/

section PrivateHelpers

private lemma log_sum_exp_eq_logSumExp {κ : Type*} [Fintype κ] (g : κ → ℝ) :
    Real.log (∑ i : κ, Real.exp (g i)) = Finset.univ.logSumExp g := by
  rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · rw [← Finset.exp_logSumExp hne g, Real.log_exp]

private lemma continuous_sum_finset {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun t : ℝ ↦ ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

section FiniteIndex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private noncomputable def affineLogSumExp (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (∑ i : κ, Real.exp (⟪a i, x⟫_ℝ + b i))

private noncomputable def affineSoftmax (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) (i : κ) : ℝ :=
  Finset.univ.softmax (fun j : κ ↦ ⟪a j, x⟫_ℝ + b j) i

private lemma affineSoftmax_le_one (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) (i : κ) : affineSoftmax a b x i ≤ 1 :=
  Finset.softmax_le_one (fun j : κ ↦ ⟪a j, x⟫_ℝ + b j) (Finset.mem_univ i)

private lemma softmax_variance_eq_sub_sq {p γ : κ → ℝ} (hp : ∑ i : κ, p i = 1) :
    (∑ i : κ, p i * (γ i - ∑ j : κ, p j * γ j) ^ 2) =
      (∑ i : κ, p i * γ i ^ 2) - (∑ j : κ, p j * γ j) ^ 2 := by
  set μ : ℝ := ∑ j : κ, p j * γ j
  calc ∑ i : κ, p i * (γ i - μ) ^ 2
      = ∑ i : κ, (p i * γ i ^ 2 - 2 * μ * (p i * γ i) + μ ^ 2 * p i) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i : κ, p i * γ i ^ 2) - 2 * μ * (∑ i : κ, p i * γ i) + μ ^ 2 * (∑ i : κ, p i) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i : κ, p i * γ i ^ 2) - μ ^ 2 := by rw [hp]; dsimp [μ]; ring

private lemma softmax_variance_le_sum_sq {p γ : κ → ℝ} (hp : ∑ i : κ, p i = 1) :
    (∑ i : κ, p i * (γ i - ∑ j : κ, p j * γ j) ^ 2) ≤ ∑ i : κ, p i * γ i ^ 2 := by
  rw [softmax_variance_eq_sub_sq hp]; linarith [sq_nonneg (∑ j : κ, p j * γ j)]

private lemma abs_sum_softmax_cubic_le {p γ δ : κ → ℝ} {C : ℝ}
    (hp_nn : ∀ i : κ, 0 ≤ p i) (hp_sum : ∑ i : κ, p i = 1) (hδ : ∀ i : κ, |δ i| ≤ C) :
    |∑ i : κ, p i * (δ i - ∑ j : κ, p j * δ j) * (γ i - ∑ j : κ, p j * γ j) ^ 2| ≤
      (2 * C) * (∑ i : κ, p i * (γ i - ∑ j : κ, p j * γ j) ^ 2) := by
  have hmean : |∑ j : κ, p j * δ j| ≤ C := by
    calc |∑ j : κ, p j * δ j|
        ≤ ∑ j : κ, |p j * δ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : κ, p j * C := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hp_nn j)]; exact mul_le_mul_of_nonneg_left (hδ j) (hp_nn j)
      _ = C := by rw [← Finset.sum_mul, hp_sum, one_mul]
  have hdiff : ∀ i : κ, |δ i - ∑ j : κ, p j * δ j| ≤ 2 * C := fun i ↦ by
    linarith [abs_sub (δ i) (∑ j : κ, p j * δ j), hδ i, hmean]
  calc |∑ i : κ, p i * (δ i - ∑ j : κ, p j * δ j) * (γ i - ∑ j : κ, p j * γ j) ^ 2|
      ≤ ∑ i : κ, |p i * (δ i - ∑ j : κ, p j * δ j) * (γ i - ∑ j : κ, p j * γ j) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : κ, p i * (2 * C) * (γ i - ∑ j : κ, p j * γ j) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        set s := (γ i - ∑ j : κ, p j * γ j) ^ 2
        have hs_nn : 0 ≤ s := sq_nonneg _
        rw [abs_mul, abs_of_nonneg hs_nn, abs_mul, abs_of_nonneg (hp_nn i)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdiff i) (hp_nn i)) hs_nn
    _ = (2 * C) * (∑ i : κ, p i * (γ i - ∑ j : κ, p j * γ j) ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma loewner_le_hessianMat_of_quad_ge [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) {ℓ₂ : ℝ} {x : EuclideanSpace ℝ ι}
    (hge : ∀ u : EuclideanSpace ℝ ι, ℓ₂ * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp)) :
    ℓ₂ • (1 : Matrix ι ι ℝ) ≤ hessianMat f x := by
  rw [Matrix.IsSymm.le_iff_dotProduct_mulVec (Matrix.isSymm_one.smul ℓ₂)
    (isSymm_hessianMat hf.contDiffAt)]
  intro v
  set u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hsq : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    show v = u.ofLp from rfl, hsq]
  exact hge u

private lemma fderiv_fderiv_half_norm_sq_apply (ℓ₂ : ℝ) (x v u : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ (ℓ₂ / 2) * ‖z‖ ^ 2)) x v u =
      ℓ₂ * ⟪v, u⟫_ℝ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    ℓ₂ • (innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ))
  have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ (ℓ₂ / 2) * ‖z‖ ^ 2) = ⇑L := by
    ext z w
    rw [((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (ℓ₂ / 2)).fderiv]
    simp only [L, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    change (ℓ₂ / 2) * (2 * ⟪z, w⟫_ℝ) = ℓ₂ * ⟪z, w⟫_ℝ; ring
  rw [hf1, L.fderiv]; simp only [L, smul_apply, smul_eq_mul]; rfl

private lemma fderiv_fderiv_linear_sum_apply (a : κ → EuclideanSpace ℝ ι)
    (x v u : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, z⟫_ℝ))) x v u =
      0 := by
  let c : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • ∑ i : κ, a i
  have hfn : (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, z⟫_ℝ)) = ⇑(innerSL ℝ c) :=
    funext fun z ↦ by simp [c]
  rw [hfn, show fderiv ℝ ⇑(innerSL ℝ c) = fun _ ↦ innerSL ℝ c from
    funext fun _ ↦ (innerSL ℝ c).fderiv, fderiv_const_apply]; simp

private lemma fderiv_fderiv_quad_sum_apply (a : κ → EuclideanSpace ℝ ι)
    (x v u : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, z⟫_ℝ ^ 2))) x v u = ∑ i : κ, ⟪a i, v⟫_ℝ * ⟪a i, u⟫_ℝ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    ∑ i : κ, (innerSL ℝ (a i)).smulRight (innerSL ℝ (a i))
  have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, z⟫_ℝ ^ 2)) = ⇑L := by
    funext z
    have hterm : ∀ i : κ, HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ⟪a i, w⟫_ℝ ^ 2)
        ((2 * ⟪a i, z⟫_ℝ) • innerSL ℝ (a i)) z := fun i ↦ by
      rw [show (fun w : EuclideanSpace ℝ ι ↦ ⟪a i, w⟫_ℝ ^ 2) = fun w ↦ (innerSL ℝ (a i) w) ^ 2 from
        funext fun _ ↦ rfl]
      refine ((innerSL ℝ (a i)).hasFDerivAt.pow 2).congr_fderiv (by ext w; simp [smul_eq_mul])
    have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ∑ i : κ, ⟪a i, w⟫_ℝ ^ 2)
        (∑ i : κ, (2 * ⟪a i, z⟫_ℝ) • innerSL ℝ (a i)) z := by
      simpa only [Finset.sum_fn] using HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    change fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ∑ i : κ, ⟪a i, w⟫_ℝ ^ 2) z = L z
    rw [(hsum.const_mul (1 / 2 : ℝ)).fderiv]; ext w; simp [L, Finset.mul_sum, mul_assoc]
  rw [hf1, L.fderiv]; simp [L]

private lemma fderiv_fderiv_add_apply {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v u : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (fun z ↦ f z + g z)) x v u =
      fderiv ℝ (fderiv ℝ f) x v u + fderiv ℝ (fderiv ℝ g) x v u := by
  have hd1 : fderiv ℝ (f + g) = fderiv ℝ f + fderiv ℝ g :=
    funext fun z ↦ ((hf.differentiable (by norm_num) z).hasFDerivAt.add
      (hg.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  change fderiv ℝ (fderiv ℝ (f + g)) x v u = _
  rw [hd1, (hdf.hasFDerivAt.add hdg.hasFDerivAt).fderiv]; simp

private lemma bddBelow_and_existsUnique_isMinOn_of_quad_lower {f : EuclideanSpace ℝ ι → ℝ}
    (hcont : Continuous f) (hstrict : StrictConvexOn ℝ Set.univ f)
    {v₀ : EuclideanSpace ℝ ι} {c₀ ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂)
    (hlow : ∀ x : EuclideanSpace ℝ ι, ⟪v₀, x⟫_ℝ + c₀ + (ℓ₂ / 2) * ‖x‖ ^ 2 ≤ f x) :
    BddBelow (Set.range f) ∧ ∃! xStar : EuclideanSpace ℝ ι, IsMinOn f Set.univ xStar := by
  have hsq_low : ∀ x : EuclideanSpace ℝ ι,
      c₀ - ‖v₀‖ ^ 2 / (2 * ℓ₂) + (ℓ₂ / 2) * (‖x‖ - ‖v₀‖ / ℓ₂) ^ 2 ≤ f x := fun x ↦ by
    have hcs : -‖v₀‖ * ‖x‖ ≤ ⟪v₀, x⟫_ℝ := by linarith [(abs_le.mp (abs_real_inner_le_norm v₀ x)).1]
    have hid : c₀ - ‖v₀‖ ^ 2 / (2 * ℓ₂) + (ℓ₂ / 2) * (‖x‖ - ‖v₀‖ / ℓ₂) ^ 2 =
        -‖v₀‖ * ‖x‖ + c₀ + (ℓ₂ / 2) * ‖x‖ ^ 2 := by field_simp [hℓ₂.ne']; ring
    linarith [hlow x]
  refine ⟨⟨c₀ - ‖v₀‖ ^ 2 / (2 * ℓ₂), by
    rintro _ ⟨x, rfl⟩
    linarith [hsq_low x, (by positivity : 0 ≤ (ℓ₂ / 2) * (‖x‖ - ‖v₀‖ / ℓ₂) ^ 2)]⟩, ?_⟩
  let B : ℝ := max (f 0 - (c₀ - ‖v₀‖ ^ 2 / (2 * ℓ₂))) 0
  let R : ℝ := ‖v₀‖ / ℓ₂ + Real.sqrt (2 * B / ℓ₂) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨xStar, -, hxStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont.continuousOn
  have hf0_ge : f xStar ≤ f 0 :=
    isMinOn_iff.mp hxStar_min 0 (Metric.mem_closedBall_self hR_pos.le)
  have hglob : IsMinOn f Set.univ xStar := isMinOn_iff.mpr fun x _ ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R
    · exact isMinOn_iff.mp hxStar_min x hx
    · rw [Metric.mem_closedBall, dist_zero_right] at hx; push Not at hx
      have hdiff_gt : Real.sqrt (2 * B / ℓ₂) < ‖x‖ - ‖v₀‖ / ℓ₂ := by dsimp [R] at hx; linarith
      have hB_nn : 0 ≤ 2 * B / ℓ₂ := by dsimp [B]; positivity
      have hsq_gt : 2 * B / ℓ₂ < (‖x‖ - ‖v₀‖ / ℓ₂) ^ 2 := by
        have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hdiff_gt
        rwa [Real.mul_self_sqrt hB_nn, ← sq] at h1
      have hmul_gt : B < (ℓ₂ / 2) * (‖x‖ - ‖v₀‖ / ℓ₂) ^ 2 := by
        have h1 := mul_lt_mul_of_pos_left hsq_gt (half_pos hℓ₂)
        rwa [show (ℓ₂ / 2) * (2 * B / ℓ₂) = B by field_simp [hℓ₂.ne']] at h1
      linarith [hsq_low x, hf0_ge, le_max_left (f 0 - (c₀ - ‖v₀‖ ^ 2 / (2 * ℓ₂))) 0]
  refine ⟨xStar, hglob, fun y hy ↦ ?_⟩
  by_contra hne
  have hmid := hstrict.2 (mem_univ y) (mem_univ xStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  linarith [isMinOn_iff.mp hglob ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar) (mem_univ _),
    isMinOn_iff.mp hy xStar (mem_univ _), isMinOn_iff.mp hglob y (mem_univ _)]

end FiniteIndex

section NonemptyIndex

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

private lemma sum_exp_affine_pos (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) : 0 < ∑ i : κ, Real.exp (⟪a i, x⟫_ℝ + b i) :=
  Finset.sum_exp_pos Finset.univ_nonempty (fun i : κ ↦ ⟪a i, x⟫_ℝ + b i)

private lemma affineSoftmax_pos (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) (i : κ) : 0 < affineSoftmax a b x i :=
  Finset.softmax_pos Finset.univ_nonempty (fun j : κ ↦ ⟪a j, x⟫_ℝ + b j) i

private lemma affineSoftmax_nonneg (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) (i : κ) : 0 ≤ affineSoftmax a b x i :=
  (affineSoftmax_pos a b x i).le

private lemma sum_affineSoftmax (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) : ∑ i : κ, affineSoftmax a b x i = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (fun j : κ ↦ ⟪a j, x⟫_ℝ + b j)

private lemma affineSoftmax_eq_exp_sub (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) (i : κ) :
    affineSoftmax a b x i = Real.exp (⟪a i, x⟫_ℝ + b i - affineLogSumExp a b x) := by
  dsimp [affineSoftmax, affineLogSumExp]
  rw [Finset.softmax_apply, Real.exp_sub, Real.exp_log (sum_exp_affine_pos a b x)]

private lemma contDiff_affineLogSumExp (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) :
    ContDiff ℝ ⊤ (affineLogSumExp a b) :=
  (ContDiff.sum fun _ _ ↦ ((contDiff_const.inner ℝ contDiff_id).add contDiff_const).exp).log
    fun x ↦ (sum_exp_affine_pos a b x).ne'

private lemma hasFDerivAt_affine_inner (v : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ⟪v, z⟫_ℝ + c) (innerSL ℝ v) x :=
  (show (fun z : EuclideanSpace ℝ ι ↦ ⟪v, z⟫_ℝ + c) = fun z ↦ innerSL ℝ v z + c from rfl) ▸
    (innerSL ℝ v).hasFDerivAt.add_const c

private lemma hasFDerivAt_affineLogSumExp (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (affineLogSumExp a b) (∑ i : κ, affineSoftmax a b x i • innerSL ℝ (a i)) x := by
  have hexp : ∀ i : κ, HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ Real.exp (⟪a i, z⟫_ℝ + b i))
      (Real.exp (⟪a i, x⟫_ℝ + b i) • innerSL ℝ (a i)) x := fun i ↦
    ((Real.hasDerivAt_exp _).comp_hasFDerivAt x
      (hasFDerivAt_affine_inner (a i) (b i) x)).congr_fderiv (by ext u; simp [mul_comm])
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ∑ i : κ, Real.exp (⟪a i, z⟫_ℝ + b i))
      (∑ i : κ, Real.exp (⟪a i, x⟫_ℝ + b i) • innerSL ℝ (a i)) x := by
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hexp i
  refine ((Real.hasDerivAt_log (sum_exp_affine_pos a b x).ne').comp_hasFDerivAt x hsum).congr_fderiv
    ?_
  ext u
  simp only [sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, Finset.mul_sum,
    affineSoftmax, Finset.softmax_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasFDerivAt_affineSoftmax (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x : EuclideanSpace ℝ ι) (i : κ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ affineSoftmax a b z i)
      (affineSoftmax a b x i •
        (innerSL ℝ (a i) - ∑ j : κ, affineSoftmax a b x j • innerSL ℝ (a j))) x := by
  rw [funext fun z ↦ affineSoftmax_eq_exp_sub a b z i]
  have hexp := (Real.hasDerivAt_exp (⟪a i, x⟫_ℝ + b i - affineLogSumExp a b x)).comp_hasFDerivAt
    x ((hasFDerivAt_affine_inner (a i) (b i) x).sub (hasFDerivAt_affineLogSumExp a b x))
  rw [← affineSoftmax_eq_exp_sub a b x i] at hexp
  exact hexp.congr_fderiv (by ext u; simp)

private lemma fderiv_fderiv_affineLogSumExp_self (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x u : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (affineLogSumExp a b)) x u u =
      ∑ i : κ, affineSoftmax a b x i *
        (⟪a i, u⟫_ℝ - ∑ j : κ, affineSoftmax a b x j * ⟪a j, u⟫_ℝ) ^ 2 := by
  let g' : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    fun z ↦ ∑ i : κ, affineSoftmax a b z i • innerSL ℝ (a i)
  have hf1 : fderiv ℝ (affineLogSumExp a b) = g' :=
    funext fun z ↦ (hasFDerivAt_affineLogSumExp a b z).fderiv
  have hd2 : HasFDerivAt g' (∑ i : κ, (affineSoftmax a b x i •
      (innerSL ℝ (a i) - ∑ j : κ, affineSoftmax a b x j • innerSL ℝ (a j))).smulRight
        (innerSL ℝ (a i))) x := by
    simpa only [g', Finset.sum_fn] using HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hasFDerivAt_affineSoftmax a b x i).smul_const (innerSL ℝ (a i))
  rw [hf1, hd2.fderiv, softmax_variance_eq_sub_sq (sum_affineSoftmax a b x)]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, sub_apply,
    innerSL_apply_apply, smul_eq_mul]
  set α : ℝ := ∑ j : κ, affineSoftmax a b x j * ⟪a j, u⟫_ℝ
  calc ∑ i : κ, affineSoftmax a b x i * (⟪a i, u⟫_ℝ - α) * ⟪a i, u⟫_ℝ
      = ∑ i : κ, (affineSoftmax a b x i * ⟪a i, u⟫_ℝ ^ 2 - α * (affineSoftmax a b x i * ⟪a i, u⟫_ℝ))
          := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i : κ, affineSoftmax a b x i * ⟪a i, u⟫_ℝ ^ 2) - α ^ 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp [α]; ring

private lemma hasDerivAt_softmax_variance_line (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x h u : EuclideanSpace ℝ ι) (t : ℝ) :
    let p := affineSoftmax a b (x + t • h)
    HasDerivAt
      (fun s : ℝ ↦ ∑ i : κ, affineSoftmax a b (x + s • h) i *
        (⟪a i, u⟫_ℝ - ∑ j : κ, affineSoftmax a b (x + s • h) j * ⟪a j, u⟫_ℝ) ^ 2)
      (∑ i : κ, p i * (⟪a i, h⟫_ℝ - ∑ j : κ, p j * ⟪a j, h⟫_ℝ) *
        (⟪a i, u⟫_ℝ - ∑ j : κ, p j * ⟪a j, u⟫_ℝ) ^ 2) t := by
  intro p
  set ξ := x + t • h
  set α := ∑ j : κ, p j * ⟪a j, u⟫_ℝ
  set β := ∑ j : κ, p j * ⟪a j, h⟫_ℝ
  rw [funext fun s ↦ softmax_variance_eq_sub_sq (sum_affineSoftmax a b (x + s • h))]
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hp_deriv : ∀ i : κ, HasDerivAt (fun s : ℝ ↦ affineSoftmax a b (x + s • h) i)
      (p i * (⟪a i, h⟫_ℝ - β)) t := fun i ↦ by
    have hc := (hasFDerivAt_affineSoftmax a b ξ i).comp_hasDerivAt t hγ
    exact hc.congr_deriv (by simp [p, ξ, β, smul_eq_mul])
  have hd_quad : HasDerivAt (fun s : ℝ ↦ ∑ i : κ, affineSoftmax a b (x + s • h) i * ⟪a i, u⟫_ℝ ^ 2)
      (∑ i : κ, p i * (⟪a i, h⟫_ℝ - β) * ⟪a i, u⟫_ℝ ^ 2) t := by
    simpa only [Finset.sum_fn] using HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hp_deriv i).mul_const (⟪a i, u⟫_ℝ ^ 2)
  have hd_mean : HasDerivAt (fun s : ℝ ↦ ∑ j : κ, affineSoftmax a b (x + s • h) j * ⟪a j, u⟫_ℝ)
      (∑ i : κ, p i * (⟪a i, h⟫_ℝ - β) * ⟪a i, u⟫_ℝ) t := by
    simpa only [Finset.sum_fn] using HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hp_deriv i).mul_const ⟪a i, u⟫_ℝ
  have hd_sq : HasDerivAt (fun s : ℝ ↦ (∑ j : κ, affineSoftmax a b (x + s • h) j * ⟪a j, u⟫_ℝ) ^ 2)
      (2 * α * ∑ i : κ, p i * (⟪a i, h⟫_ℝ - β) * ⟪a i, u⟫_ℝ) t := by
    convert hd_mean.pow 2 using 1; dsimp [α, p, ξ]; ring
  refine (hd_quad.sub hd_sq).congr_deriv ?_
  have hzero : ∑ i : κ, p i * (⟪a i, h⟫_ℝ - β) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      show ∑ i : κ, p i = 1 from sum_affineSoftmax a b ξ]
    dsimp [β]; ring
  calc (∑ i : κ, p i * (⟪a i, h⟫_ℝ - β) * ⟪a i, u⟫_ℝ ^ 2) -
          2 * α * (∑ i : κ, p i * (⟪a i, h⟫_ℝ - β) * ⟪a i, u⟫_ℝ)
      = (∑ i : κ, p i * (⟪a i, h⟫_ℝ - β) * ⟪a i, u⟫_ℝ ^ 2) -
          (∑ i : κ, (2 * α) * (p i * (⟪a i, h⟫_ℝ - β) * ⟪a i, u⟫_ℝ)) +
          (∑ i : κ, α ^ 2 * (p i * (⟪a i, h⟫_ℝ - β))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hzero, mul_zero, add_zero]
    _ = ∑ i : κ, p i * (⟪a i, h⟫_ℝ - β) * (⟪a i, u⟫_ℝ - α) ^ 2 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma softmax_variance_sub_eq_integral (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (x y u : EuclideanSpace ℝ ι) :
    (∑ i : κ, affineSoftmax a b y i *
        (⟪a i, u⟫_ℝ - ∑ j : κ, affineSoftmax a b y j * ⟪a j, u⟫_ℝ) ^ 2) -
      (∑ i : κ, affineSoftmax a b x i *
        (⟪a i, u⟫_ℝ - ∑ j : κ, affineSoftmax a b x j * ⟪a j, u⟫_ℝ) ^ 2) =
      ∫ t in (0 : ℝ)..1,
        let p := affineSoftmax a b (x + t • (y - x))
        (∑ i : κ, p i * (⟪a i, y - x⟫_ℝ - ∑ j : κ, p j * ⟪a j, y - x⟫_ℝ) *
          (⟪a i, u⟫_ℝ - ∑ j : κ, p j * ⟪a j, u⟫_ℝ) ^ 2) := by
  have hseg : Continuous (fun t : ℝ ↦ x + t • (y - x)) := by fun_prop
  have hp_cont : ∀ i : κ, Continuous (fun t : ℝ ↦ affineSoftmax a b (x + t • (y - x)) i) :=
    fun i ↦ by
      rw [funext fun t ↦ affineSoftmax_eq_exp_sub a b (x + t • (y - x)) i]
      exact Real.continuous_exp.comp ((((innerSL ℝ (a i)).continuous.comp hseg).add
        continuous_const).sub ((contDiff_affineLogSumExp a b).continuous.comp hseg))
  have hsum_h : Continuous (fun t : ℝ ↦
      ∑ j : κ, affineSoftmax a b (x + t • (y - x)) j * ⟪a j, y - x⟫_ℝ) :=
    continuous_sum_finset Finset.univ _ fun j _ ↦ (hp_cont j).mul continuous_const
  have hsum_u : Continuous (fun t : ℝ ↦
      ∑ j : κ, affineSoftmax a b (x + t • (y - x)) j * ⟪a j, u⟫_ℝ) :=
    continuous_sum_finset Finset.univ _ fun j _ ↦ (hp_cont j).mul continuous_const
  have hcont_int : Continuous (fun t : ℝ ↦
      let p := affineSoftmax a b (x + t • (y - x))
      ∑ i : κ, p i * (⟪a i, y - x⟫_ℝ - ∑ j : κ, p j * ⟪a j, y - x⟫_ℝ) *
        (⟪a i, u⟫_ℝ - ∑ j : κ, p j * ⟪a j, u⟫_ℝ) ^ 2) :=
    continuous_sum_finset Finset.univ _ fun i _ ↦
      ((hp_cont i).mul (continuous_const.sub hsum_h)).mul ((continuous_const.sub hsum_u).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_softmax_variance_line a b x (y - x) u t)
    (hcont_int.intervalIntegrable 0 1)
  rw [show x + (1 : ℝ) • (y - x) = y by simp, show x + (0 : ℝ) • (y - x) = x by simp] at hftc
  exact hftc.symm

end NonemptyIndex

end PrivateHelpers

/-! ### 1. Exact Paper Log-Sum-Exp Objective and Standing Assumptions -/

section PaperLogSumExpObj

section General

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Regularized log-sum-exp objective with linear middle term as displayed in `arXiv:2507.23558v1`:
`f(x) = log (∑ i, exp (⟪a i, x⟫_ℝ + b i)) + (1 / 2) * (∑ i, ⟪a i, x⟫_ℝ) + (ℓ₂ / 2) * ‖x‖ ^ 2`. -/
@[expose] noncomputable def paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (∑ i : κ, Real.exp (⟪a i, x⟫_ℝ + b i)) +
    (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, x⟫_ℝ) + (ℓ₂ / 2) * ‖x‖ ^ 2

/-- Definitional expansion of `Papers.arxiv_2507_23558.paperLogSumExpObj`. -/
theorem paperLogSumExpObj_def (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    paperLogSumExpObj a b ℓ₂ x =
      Real.log (∑ i : κ, Real.exp (⟪a i, x⟫_ℝ + b i)) +
        (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, x⟫_ℝ) + (ℓ₂ / 2) * ‖x‖ ^ 2 := rfl

/-- Representation of `Papers.arxiv_2507_23558.paperLogSumExpObj` in terms of
`Finset.univ.logSumExp`. -/
theorem paperLogSumExpObj_eq_logSumExp (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    paperLogSumExpObj a b ℓ₂ x =
      Finset.univ.logSumExp (fun i : κ ↦ ⟪a i, x⟫_ℝ + b i) +
        (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, x⟫_ℝ) + (ℓ₂ / 2) * ‖x‖ ^ 2 := by
  rw [paperLogSumExpObj_def, log_sum_exp_eq_logSumExp]

section Nonempty

variable [Nonempty κ]

/-- `Papers.arxiv_2507_23558.paperLogSumExpObj a b ℓ₂` is smooth (`ContDiff ℝ ⊤`) whenever `κ` is
nonempty. -/
theorem contDiff_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ) :
    ContDiff ℝ ⊤ (paperLogSumExpObj a b ℓ₂) :=
  ((contDiff_affineLogSumExp a b).add
    (contDiff_const.mul (ContDiff.sum fun _ _ ↦ contDiff_const.inner ℝ contDiff_id))).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- `Papers.arxiv_2507_23558.paperLogSumExpObj a b ℓ₂` is `C²` whenever `κ` is nonempty. -/
theorem contDiff_two_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ) :
    ContDiff ℝ 2 (paperLogSumExpObj a b ℓ₂) :=
  (contDiff_paperLogSumExpObj a b ℓ₂).of_le le_top

/-- `Papers.arxiv_2507_23558.paperLogSumExpObj a b ℓ₂` is `C³` whenever `κ` is nonempty. -/
theorem contDiff_three_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ) :
    ContDiff ℝ 3 (paperLogSumExpObj a b ℓ₂) :=
  (contDiff_paperLogSumExpObj a b ℓ₂).of_le le_top

section Decidable

variable [DecidableEq ι]

/-- Explicit softmax-variance formula for the Hessian quadratic form of `paperLogSumExpObj`:
for `p := Finset.univ.softmax (fun j ↦ ⟪a j, x⟫_ℝ + b j)` and `ᾱ := ∑ i, p i * ⟪a i, u⟫_ℝ`,
the linear middle term vanishes in the second derivative and
`uᵀ ∇²f(x) u = (∑ i, p i * (⟪a i, u⟫_ℝ - ᾱ) ^ 2) + ℓ₂ * ‖u‖ ^ 2`. -/
theorem dotProduct_hessianMat_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (ℓ₂ : ℝ) (x u : EuclideanSpace ℝ ι) :
    let p : κ → ℝ := Finset.univ.softmax (fun j : κ ↦ ⟪a j, x⟫_ℝ + b j)
    let αBar : ℝ := ∑ i : κ, p i * ⟪a i, u⟫_ℝ
    (∀ i : κ, 0 < p i) ∧ ∑ i : κ, p i = 1 ∧
      u.ofLp ⬝ᵥ (hessianMat (paperLogSumExpObj a b ℓ₂) x *ᵥ u.ofLp) =
        (∑ i : κ, p i * (⟪a i, u⟫_ℝ - αBar) ^ 2) + ℓ₂ * ‖u‖ ^ 2 := by
  intro p αBar
  refine ⟨fun i ↦ Finset.softmax_pos Finset.univ_nonempty _ i,
    Finset.sum_softmax Finset.univ_nonempty _, ?_⟩
  have hcd_g : ContDiff ℝ 2 (affineLogSumExp a b) :=
    (contDiff_affineLogSumExp a b).of_le le_top
  have hcd_l : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ∑ i : κ, ⟪a i, z⟫_ℝ) :=
    (contDiff_const.mul (ContDiff.sum fun _ _ ↦ contDiff_const.inner ℝ contDiff_id)).of_le le_top
  have hcd_q : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ ι ↦ (ℓ₂ / 2) * ‖z‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).of_le le_top
  rw [dotProduct_hessianMat_mulVec, show paperLogSumExpObj a b ℓ₂ = fun z ↦
      (affineLogSumExp a b z + (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, z⟫_ℝ)) + (ℓ₂ / 2) * ‖z‖ ^ 2 from rfl,
    fderiv_fderiv_add_apply (hcd_g.add hcd_l) hcd_q, fderiv_fderiv_add_apply hcd_g hcd_l,
    fderiv_fderiv_affineLogSumExp_self, fderiv_fderiv_linear_sum_apply,
    fderiv_fderiv_half_norm_sq_apply, add_zero, real_inner_self_eq_norm_sq]
  rfl

/-- Loewner lower bound `ℓ₂ • 1 ≤ ∇²f(x)` for `Papers.arxiv_2507_23558.paperLogSumExpObj`. -/
theorem loewner_le_hessianMat_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (ℓ₂ : ℝ) (x : EuclideanSpace ℝ ι) :
    ℓ₂ • (1 : Matrix ι ι ℝ) ≤ hessianMat (paperLogSumExpObj a b ℓ₂) x :=
  loewner_le_hessianMat_of_quad_ge (contDiff_two_paperLogSumExpObj a b ℓ₂) fun u ↦ by
    obtain ⟨hp_pos, -, hquad⟩ := dotProduct_hessianMat_paperLogSumExpObj a b ℓ₂ x u
    rw [hquad]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hp_pos i).le
      (sq_nonneg (⟪a i, u⟫_ℝ - ∑ j : κ, Finset.univ.softmax (fun k ↦ ⟪a k, x⟫_ℝ + b k) j *
        ⟪a j, u⟫_ℝ))]

/-- Positive definiteness of `hessianMat (paperLogSumExpObj a b ℓ₂) x` when `0 < ℓ₂`. -/
theorem posDef_hessianMat_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) (x : EuclideanSpace ℝ ι) :
    (hessianMat (paperLogSumExpObj a b ℓ₂) x).PosDef := by
  simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hℓ₂).add_posSemidef
    (Matrix.le_iff.mp (loewner_le_hessianMat_paperLogSumExpObj a b ℓ₂ x))

end Decidable

/-- Global strict convexity of `Papers.arxiv_2507_23558.paperLogSumExpObj a b ℓ₂` on `Set.univ`
for `0 < ℓ₂`. -/
theorem strictConvexOn_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) : StrictConvexOn ℝ Set.univ (paperLogSumExpObj a b ℓ₂) := by
  classical
  exact strictConvexOn_univ_of_posDef_hessianMat (contDiff_two_paperLogSumExpObj a b ℓ₂)
    (posDef_hessianMat_paperLogSumExpObj a b hℓ₂)

private lemma quad_lower_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ) :
    ∃ (v₀ : EuclideanSpace ℝ ι) (c₀ : ℝ), ∀ x : EuclideanSpace ℝ ι,
      ⟪v₀, x⟫_ℝ + c₀ + (ℓ₂ / 2) * ‖x‖ ^ 2 ≤ paperLogSumExpObj a b ℓ₂ x := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  refine ⟨a i₀ + (1 / 2 : ℝ) • ∑ i : κ, a i, b i₀, fun x ↦ ?_⟩
  rw [paperLogSumExpObj_eq_logSumExp, inner_add_left, real_inner_smul_left, sum_inner]
  linarith [Finset.le_logSumExp (fun i : κ ↦ ⟪a i, x⟫_ℝ + b i) (Finset.mem_univ i₀)]

/-- `Papers.arxiv_2507_23558.paperLogSumExpObj a b ℓ₂` is bounded from below on
`EuclideanSpace ℝ ι` whenever `κ` is nonempty and `0 < ℓ₂`. -/
theorem bddBelow_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) : BddBelow (Set.range (paperLogSumExpObj a b ℓ₂)) := by
  obtain ⟨v₀, c₀, hlow⟩ := quad_lower_paperLogSumExpObj a b ℓ₂
  exact (bddBelow_and_existsUnique_isMinOn_of_quad_lower
    (contDiff_paperLogSumExpObj a b ℓ₂).continuous
    (strictConvexOn_paperLogSumExpObj a b hℓ₂) hℓ₂ hlow).1

/-- `Papers.arxiv_2507_23558.paperLogSumExpObj a b ℓ₂` attains a unique global minimizer on
`Set.univ` whenever `κ` is nonempty and `0 < ℓ₂`. -/
theorem existsUnique_isMinOn_paperLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) :
    ∃! xStar : EuclideanSpace ℝ ι, IsMinOn (paperLogSumExpObj a b ℓ₂) Set.univ xStar := by
  obtain ⟨v₀, c₀, hlow⟩ := quad_lower_paperLogSumExpObj a b ℓ₂
  exact (bddBelow_and_existsUnique_isMinOn_of_quad_lower
    (contDiff_paperLogSumExpObj a b ℓ₂).continuous
    (strictConvexOn_paperLogSumExpObj a b hℓ₂) hℓ₂ hlow).2

end Nonempty

end General

/-- Coordinate dot-product formula for `Papers.arxiv_2507_23558.paperLogSumExpObj` on
`EuclideanSpace ℝ (Fin n)` with `m` exponential terms:
`f(x) = log (∑ i : Fin m, exp (a_iᵀ x + b_i)) + (1 / 2) * (∑ i : Fin m, a_iᵀ x) + (ℓ₂ / 2) ‖x‖²`. -/
theorem paperLogSumExpObj_fin_eq_dotProduct {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (ℓ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    paperLogSumExpObj a b ℓ₂ x =
      Real.log (∑ i : Fin m, Real.exp ((a i).ofLp ⬝ᵥ x.ofLp + b i)) +
        (1 / 2 : ℝ) * (∑ i : Fin m, (a i).ofLp ⬝ᵥ x.ofLp) + (ℓ₂ / 2) * ‖x‖ ^ 2 := by
  rw [paperLogSumExpObj_def]
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm x.ofLp]

/-- Bundled standing-assumption verification for `Papers.arxiv_2507_23558.paperLogSumExpObj` on
`EuclideanSpace ℝ (Fin n)` with `Fin m` (`[NeZero m]`) and `0 < ℓ₂`. -/
theorem paperLogSumExpObj_fin_standing_assumptions {m n : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) :
    ContDiff ℝ ⊤ (paperLogSumExpObj a b ℓ₂) ∧
      (∀ x, ℓ₂ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMat (paperLogSumExpObj a b ℓ₂) x) ∧
      (∀ x, (hessianMat (paperLogSumExpObj a b ℓ₂) x).PosDef) ∧
      StrictConvexOn ℝ Set.univ (paperLogSumExpObj a b ℓ₂) ∧
      BddBelow (Set.range (paperLogSumExpObj a b ℓ₂)) ∧
      (∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (paperLogSumExpObj a b ℓ₂) Set.univ xStar) :=
  ⟨contDiff_paperLogSumExpObj a b ℓ₂, loewner_le_hessianMat_paperLogSumExpObj a b ℓ₂,
    posDef_hessianMat_paperLogSumExpObj a b hℓ₂, strictConvexOn_paperLogSumExpObj a b hℓ₂,
    bddBelow_paperLogSumExpObj a b hℓ₂, existsUnique_isMinOn_paperLogSumExpObj a b hℓ₂⟩

end PaperLogSumExpObj

/-! ### 2. Counterexamples to Unconstrained `M = 2` on the Paper's Objective -/

section Counterexample

/-- Two-vector data family `a 0 = ![5, 0]`, `a 1 = ![-5, 0]` in `EuclideanSpace ℝ (Fin 2)` for the
counterexample to unconstrained `M = 2` strong self-concordance. -/
@[expose] noncomputable def erratum1PaperVec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![5, 0], WithLp.toLp 2 ![-5, 0]]

/-- Definitional expansion of `Papers.arxiv_2507_23558.erratum1PaperVec`. -/
theorem erratum1PaperVec_def :
    erratum1PaperVec = ![WithLp.toLp 2 ![5, 0], WithLp.toLp 2 ![-5, 0]] := rfl

@[simp, grind =]
theorem erratum1PaperVec_zero : erratum1PaperVec 0 = WithLp.toLp 2 ![5, 0] := rfl

@[simp, grind =]
theorem erratum1PaperVec_one : erratum1PaperVec 1 = WithLp.toLp 2 ![-5, 0] := rfl

/-- Concrete 2D instance `paperLogSumExpObj erratum1PaperVec 0 1` on `EuclideanSpace ℝ (Fin 2)`
with `m = 2`, `b = 0`, and `ℓ₂ = 1 > 0`. -/
@[expose] noncomputable def erratum1PaperLogSumExpObj : EuclideanSpace ℝ (Fin 2) → ℝ :=
  paperLogSumExpObj erratum1PaperVec 0 1

/-- Definitional expansion of `Papers.arxiv_2507_23558.erratum1PaperLogSumExpObj`. -/
theorem erratum1PaperLogSumExpObj_def :
    erratum1PaperLogSumExpObj = paperLogSumExpObj erratum1PaperVec 0 1 := rfl

private lemma not_isStronglySelfConcordant_symmetric_two_vec {M K : ℝ} (hK5 : 5 ≤ K)
    (hKM : 8 * M + 4 ≤ K ^ 2) :
    ¬ IsStronglySelfConcordant
      (paperLogSumExpObj ![WithLp.toLp 2 ![K, 0], WithLp.toLp 2 ![-K, 0]] 0 1) M := by
  intro hf
  have hM_pos : 0 < M := hf.pos
  set a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![K, 0], WithLp.toLp 2 ![-K, 0]]
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := paperLogSumExpObj a 0 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [e₀, dotProduct, Fin.sum_univ_two]
  have ha0 : ⟪a 0, e₀⟫_ℝ = K := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [a, e₀, dotProduct, Fin.sum_univ_two]
  have ha1 : ⟪a 1, e₀⟫_ℝ = -K := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [a, e₀, dotProduct, Fin.sum_univ_two]
  obtain ⟨-, -, hq0⟩ := dotProduct_hessianMat_paperLogSumExpObj a 0 1 0 e₀
  obtain ⟨-, hp_sum, hq1⟩ := dotProduct_hessianMat_paperLogSumExpObj a 0 1 e₀ e₀
  have h0_eq : e₀.ofLp ⬝ᵥ (hessianMat f 0 *ᵥ e₀.ofLp) = K ^ 2 + 1 := by
    rw [hq0, he₀_norm]
    have hp0 : Finset.univ.softmax (fun j : Fin 2 ↦ ⟪a j, (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ +
        (0 : Fin 2 → ℝ) j) = fun _ ↦ (2 : ℝ)⁻¹ := by
      ext i; simpa using Finset.softmax_const Finset.univ_nonempty 0 i
    simp only [hp0, Fin.sum_univ_two, ha0, ha1]; ring
  set p := Finset.univ.softmax (fun j : Fin 2 ↦ ⟪a j, e₀⟫_ℝ + (0 : Fin 2 → ℝ) j)
  have hp01_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp_sum
  have hvar_eq : (∑ i : Fin 2, p i * (⟪a i, e₀⟫_ℝ - ∑ j : Fin 2, p j * ⟪a j, e₀⟫_ℝ) ^ 2) =
      4 * K ^ 2 * (p 0 * p 1) := by
    simp only [Fin.sum_univ_two, ha0, ha1]; rw [show p 1 = 1 - p 0 by linarith]; ring
  have hexp_K : (1 + K / 2) ^ 2 ≤ Real.exp K := by
    have h1 : 1 + K / 2 ≤ Real.exp (K / 2) := by linarith [Real.add_one_le_exp (K / 2)]
    have hmul := mul_self_le_mul_self (by linarith) h1
    rwa [← sq, ← Real.exp_add, add_halves] at hmul
  have hZ : p 0 * p 1 = 1 / (Real.exp K + Real.exp (-K)) ^ 2 := by
    simp only [p, Finset.softmax_apply, Fin.sum_univ_two, ha0, ha1, Pi.zero_apply, add_zero]
    have hprod : Real.exp K * Real.exp (-K) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [(by positivity : Real.exp K + Real.exp (-K) ≠ 0)]; linarith
  have hdenom : (6 : ℝ) / 5 * K < Real.exp K + Real.exp (-K) := by
    have hgap : 0 < (1 + K / 2) ^ 2 - (6 : ℝ) / 5 * K := by
      rw [show (1 + K / 2) ^ 2 - (6 : ℝ) / 5 * K = (K / 2 - 1 / 5) ^ 2 + 24 / 25 by ring]
      positivity
    linarith [Real.exp_pos (-K)]
  have hsq_denom : (36 : ℝ) / 25 * K ^ 2 < (Real.exp K + Real.exp (-K)) ^ 2 := by
    nlinarith [show 0 < (6 : ℝ) / 5 * K by positivity]
  have hq1_lt : e₀.ofLp ⬝ᵥ (hessianMat f e₀ *ᵥ e₀.ofLp) < 4 := by
    have hprod_lt : 4 * K ^ 2 * (p 0 * p 1) < 3 := by
      rw [hZ, mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos (by positivity : 0 < K)]
    rw [hq1, he₀_norm, hvar_eq]; linarith
  set q₁ : ℝ := e₀.ofLp ⬝ᵥ (hessianMat f e₀ *ᵥ e₀.ofLp)
  have hH_pd := posDef_hessianMat_paperLogSumExpObj a 0 one_pos e₀
  have hq1_nn : 0 ≤ q₁ := by
    have hraw := hH_pd.posSemidef.dotProduct_mulVec_nonneg e₀.ofLp; rwa [star_trivial] at hraw
  have hnorm_lt : hessianLocalNorm f e₀ (e₀ - 0) < 2 := by
    rw [sub_zero]
    have hsq : hessianLocalNorm f e₀ e₀ ^ 2 < 2 ^ 2 := by
      rw [sq_hessianLocalNorm_of_posSemidef hH_pd.posSemidef e₀]; linarith
    nlinarith [hessianLocalNorm_nonneg f e₀ e₀]
  have hlo := Matrix.dotProduct_mulVec_le_of_loewner (hf.hessianMat_sub_le e₀ 0 e₀ e₀) e₀.ofLp
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hlo
  rw [h0_eq, show e₀.ofLp ⬝ᵥ (hessianMat f e₀ *ᵥ e₀.ofLp) = q₁ from rfl] at hlo
  have hprod_rq : hessianLocalNorm f e₀ (e₀ - 0) * q₁ < 8 := by
    nlinarith [hessianLocalNorm_nonneg f e₀ (e₀ - 0)]
  linarith [mul_lt_mul_of_pos_left hprod_rq hM_pos]

/-- `Papers.arxiv_2507_23558.erratum1PaperLogSumExpObj` is not strongly self-concordant with
parameter `M = 2`. -/
theorem not_isStronglySelfConcordant_erratum1PaperLogSumExpObj_two :
    ¬ IsStronglySelfConcordant erratum1PaperLogSumExpObj 2 := by
  rw [erratum1PaperLogSumExpObj_def, erratum1PaperVec_def]
  exact not_isStronglySelfConcordant_symmetric_two_vec (le_refl 5) (by norm_num)

/-- Concrete 2D counterexample on `EuclideanSpace ℝ (Fin 2)` (`m = 2`, `ℓ₂ = 1 > 0`, `b = 0`)
satisfying all standing smoothness, strict convexity, positive-definiteness, and global-minimizer
assumptions while refuting `IsStronglySelfConcordant erratum1PaperLogSumExpObj 2`. -/
theorem erratum1_paperLogSumExpObj_counterexample :
    (0 : ℝ) < 1 ∧
      ContDiff ℝ ⊤ erratum1PaperLogSumExpObj ∧
      StrictConvexOn ℝ Set.univ erratum1PaperLogSumExpObj ∧
      (∀ x, (hessianMat erratum1PaperLogSumExpObj x).PosDef) ∧
      (∃! xStar, IsMinOn erratum1PaperLogSumExpObj Set.univ xStar) ∧
      ¬ IsStronglySelfConcordant erratum1PaperLogSumExpObj 2 :=
  ⟨one_pos, contDiff_paperLogSumExpObj erratum1PaperVec 0 1,
    strictConvexOn_paperLogSumExpObj erratum1PaperVec 0 one_pos,
    posDef_hessianMat_paperLogSumExpObj erratum1PaperVec 0 one_pos,
    existsUnique_isMinOn_paperLogSumExpObj erratum1PaperVec 0 one_pos,
    not_isStronglySelfConcordant_erratum1PaperLogSumExpObj_two⟩

/-- No universal parameter `M : ℝ` independent of the vectors `a` makes
`paperLogSumExpObj a 0 1` on `EuclideanSpace ℝ (Fin 2)` strongly self-concordant. -/
theorem not_exists_universal_isStronglySelfConcordant_paperLogSumExpObj (M : ℝ) :
    ∃ a : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ¬ IsStronglySelfConcordant (paperLogSumExpObj a 0 1) M := by
  let K : ℝ := max 5 (8 * M + 4)
  have hK5 : 5 ≤ K := le_max_left _ _
  have hKM : 8 * M + 4 ≤ K ^ 2 := by have := le_max_right 5 (8 * M + 4); dsimp [K] at *; nlinarith
  exact ⟨![WithLp.toLp 2 ![K, 0], WithLp.toLp 2 ![-K, 0]],
    not_isStronglySelfConcordant_symmetric_two_vec hK5 hKM⟩

end Counterexample

/-! ### 3. Repaired Strong Self-Concordance of Norm-Bounded `paperLogSumExpObj` -/

section NormBoundedPaperLogSumExp

section General

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]

/-- Lipschitz bound `2 * R ^ 3` on the Hessian quadratic form of `paperLogSumExpObj a b ℓ₂`
whenever `0 ≤ R` and `∀ i, ‖a i‖ ≤ R`. -/
theorem abs_dotProduct_hessianMat_sub_paperLogSumExpObj_le {a : κ → EuclideanSpace ℝ ι}
    (b : κ → ℝ) (ℓ₂ : ℝ) {R : ℝ} (hR : 0 ≤ R) (ha : ∀ i : κ, ‖a i‖ ≤ R)
    (x y u : EuclideanSpace ℝ ι) :
    |u.ofLp ⬝ᵥ ((hessianMat (paperLogSumExpObj a b ℓ₂) y -
        hessianMat (paperLogSumExpObj a b ℓ₂) x) *ᵥ u.ofLp)| ≤
      2 * R ^ 3 * ‖x - y‖ * ‖u‖ ^ 2 := by
  obtain ⟨-, -, hqy⟩ := dotProduct_hessianMat_paperLogSumExpObj a b ℓ₂ y u
  obtain ⟨-, -, hqx⟩ := dotProduct_hessianMat_paperLogSumExpObj a b ℓ₂ x u
  rw [Matrix.sub_mulVec, dotProduct_sub, hqy, hqx]
  change |((∑ i : κ, affineSoftmax a b y i *
        (⟪a i, u⟫_ℝ - ∑ j : κ, affineSoftmax a b y j * ⟪a j, u⟫_ℝ) ^ 2) + ℓ₂ * ‖u‖ ^ 2) -
      ((∑ i : κ, affineSoftmax a b x i *
        (⟪a i, u⟫_ℝ - ∑ j : κ, affineSoftmax a b x j * ⟪a j, u⟫_ℝ) ^ 2) + ℓ₂ * ‖u‖ ^ 2)| ≤ _
  rw [add_sub_add_right_eq_sub, softmax_variance_sub_eq_integral, ← Real.norm_eq_abs]
  set h : EuclideanSpace ℝ ι := y - x
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖let p := affineSoftmax a b (x + t • h)
       ∑ i : κ, p i * (⟪a i, h⟫_ℝ - ∑ j : κ, p j * ⟪a j, h⟫_ℝ) *
         (⟪a i, u⟫_ℝ - ∑ j : κ, p j * ⟪a j, u⟫_ℝ) ^ 2‖ ≤
        2 * R ^ 3 * ‖x - y‖ * ‖u‖ ^ 2 := fun t _ ↦ by
    set p := affineSoftmax a b (x + t • h)
    have hp_nn : ∀ i : κ, 0 ≤ p i := affineSoftmax_nonneg a b (x + t • h)
    have hp_sum : ∑ i : κ, p i = 1 := sum_affineSoftmax a b (x + t • h)
    have hah : ∀ i : κ, |⟪a i, h⟫_ℝ| ≤ R * ‖x - y‖ := fun i ↦ by
      rw [← norm_sub_rev y x]
      exact (abs_real_inner_le_norm (a i) h).trans
        (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg h))
    have hvar : (∑ i : κ, p i * (⟪a i, u⟫_ℝ - ∑ j : κ, p j * ⟪a j, u⟫_ℝ) ^ 2) ≤
        R ^ 2 * ‖u‖ ^ 2 := by
      refine (softmax_variance_le_sum_sq hp_sum).trans ?_
      calc ∑ i : κ, p i * ⟪a i, u⟫_ℝ ^ 2
          ≤ ∑ i : κ, p i * (R ^ 2 * ‖u‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (hp_nn i)
            have hau := (abs_real_inner_le_norm (a i) u).trans
              (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg u))
            have hsq := mul_self_le_mul_self (abs_nonneg _) hau
            rwa [← sq, sq_abs, ← sq, mul_pow] at hsq
        _ = R ^ 2 * ‖u‖ ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
    rw [Real.norm_eq_abs]
    calc |∑ i : κ, p i * (⟪a i, h⟫_ℝ - ∑ j : κ, p j * ⟪a j, h⟫_ℝ) *
            (⟪a i, u⟫_ℝ - ∑ j : κ, p j * ⟪a j, u⟫_ℝ) ^ 2|
        ≤ (2 * (R * ‖x - y‖)) * (∑ i : κ, p i * (⟪a i, u⟫_ℝ - ∑ j : κ, p j * ⟪a j, u⟫_ℝ) ^ 2) :=
          abs_sum_softmax_cubic_le hp_nn hp_sum hah
      _ ≤ (2 * (R * ‖x - y‖)) * (R ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = 2 * R ^ 3 * ‖x - y‖ * ‖u‖ ^ 2 := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

/-- Norm-bounded strong self-concordance of `Papers.arxiv_2507_23558.paperLogSumExpObj`: when
`0 < ℓ₂`, `0 < R`, and `∀ i, ‖a i‖ ≤ R`, `paperLogSumExpObj a b ℓ₂` is strongly self-concordant
with parameter `2 * R ^ 3 / ℓ₂ ^ (3 / 2)`. -/
theorem isStronglySelfConcordant_paperLogSumExpObj_of_norm_le {a : κ → EuclideanSpace ℝ ι}
    (b : κ → ℝ) {ℓ₂ R : ℝ} (hℓ₂ : 0 < ℓ₂) (hR : 0 < R) (ha : ∀ i : κ, ‖a i‖ ≤ R) :
    IsStronglySelfConcordant (paperLogSumExpObj a b ℓ₂) (2 * R ^ 3 / ℓ₂ ^ ((3 : ℝ) / 2)) :=
  isStronglySelfConcordant_of_stronglyConvex_lipschitzHessian hℓ₂ (by positivity)
    (contDiff_two_paperLogSumExpObj a b ℓ₂)
    (loewner_le_hessianMat_paperLogSumExpObj a b ℓ₂)
    (abs_dotProduct_hessianMat_sub_paperLogSumExpObj_le b ℓ₂ hR.le ha)

/-- When `0 < ℓ₂` and `∀ i, ‖a i‖ ≤ Real.sqrt ℓ₂`,
`Papers.arxiv_2507_23558.paperLogSumExpObj a b ℓ₂` is strongly self-concordant with parameter
`M = 2`. -/
theorem isStronglySelfConcordant_paperLogSumExpObj_two_of_norm_le_sqrt
    {a : κ → EuclideanSpace ℝ ι} (b : κ → ℝ) {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂)
    (ha : ∀ i : κ, ‖a i‖ ≤ Real.sqrt ℓ₂) :
    IsStronglySelfConcordant (paperLogSumExpObj a b ℓ₂) 2 := by
  have hsc := isStronglySelfConcordant_paperLogSumExpObj_of_norm_le b hℓ₂
    (Real.sqrt_pos.mpr hℓ₂) ha
  have hpow : (Real.sqrt ℓ₂) ^ 3 = ℓ₂ ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hℓ₂.le]; norm_num
  rwa [hpow, mul_div_cancel_right₀ 2 (Real.rpow_pos_of_pos hℓ₂ _).ne'] at hsc

end General

/-- Specialization of `isStronglySelfConcordant_paperLogSumExpObj_of_norm_le` to
`EuclideanSpace ℝ (Fin n)` with `Fin m` (`[NeZero m]`). -/
theorem isStronglySelfConcordant_paperLogSumExpObj_fin_of_norm_le {m n : ℕ} [NeZero m]
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (b : Fin m → ℝ) {ℓ₂ R : ℝ}
    (hℓ₂ : 0 < ℓ₂) (hR : 0 < R) (ha : ∀ i : Fin m, ‖a i‖ ≤ R) :
    IsStronglySelfConcordant (paperLogSumExpObj a b ℓ₂) (2 * R ^ 3 / ℓ₂ ^ ((3 : ℝ) / 2)) :=
  isStronglySelfConcordant_paperLogSumExpObj_of_norm_le b hℓ₂ hR ha

/-- Specialization of `isStronglySelfConcordant_paperLogSumExpObj_two_of_norm_le_sqrt` to
`EuclideanSpace ℝ (Fin n)` with `Fin m` (`[NeZero m]`). -/
theorem isStronglySelfConcordant_paperLogSumExpObj_fin_two_of_norm_le_sqrt {m n : ℕ} [NeZero m]
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (b : Fin m → ℝ) {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂)
    (ha : ∀ i : Fin m, ‖a i‖ ≤ Real.sqrt ℓ₂) :
    IsStronglySelfConcordant (paperLogSumExpObj a b ℓ₂) 2 :=
  isStronglySelfConcordant_paperLogSumExpObj_two_of_norm_le_sqrt b hℓ₂ ha

end NormBoundedPaperLogSumExp

/-! ### 4. Rodomanov–Nesterov Quadratic-Regularized Log-Sum-Exp (`quadRegLogSumExpObj`) -/

section QuadRegLogSumExp

section General

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Rodomanov–Nesterov quadratic-regularized log-sum-exp objective restoring `(a_iᵀ x)^2`:
`f(x) = log (∑ i, exp (⟪a i, x⟫_ℝ + b i)) + (1 / 2) * (∑ i, ⟪a i, x⟫_ℝ ^ 2) + (ℓ₂ / 2) * ‖x‖ ^ 2`.
-/
@[expose] noncomputable def quadRegLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (∑ i : κ, Real.exp (⟪a i, x⟫_ℝ + b i)) +
    (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, x⟫_ℝ ^ 2) + (ℓ₂ / 2) * ‖x‖ ^ 2

/-- Definitional expansion of `Papers.arxiv_2507_23558.quadRegLogSumExpObj`. -/
theorem quadRegLogSumExpObj_def (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    quadRegLogSumExpObj a b ℓ₂ x =
      Real.log (∑ i : κ, Real.exp (⟪a i, x⟫_ℝ + b i)) +
        (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, x⟫_ℝ ^ 2) + (ℓ₂ / 2) * ‖x‖ ^ 2 := rfl

/-- Representation of `Papers.arxiv_2507_23558.quadRegLogSumExpObj` via
`Finset.univ.logSumExp`. -/
theorem quadRegLogSumExpObj_eq_logSumExp (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    quadRegLogSumExpObj a b ℓ₂ x =
      Finset.univ.logSumExp (fun i : κ ↦ ⟪a i, x⟫_ℝ + b i) +
        (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, x⟫_ℝ ^ 2) + (ℓ₂ / 2) * ‖x‖ ^ 2 := by
  rw [quadRegLogSumExpObj_def, log_sum_exp_eq_logSumExp]

section Nonempty

variable [Nonempty κ]

/-- `Papers.arxiv_2507_23558.quadRegLogSumExpObj a b ℓ₂` is `C^∞` (`ContDiff ℝ ⊤`) whenever `κ`
is nonempty. -/
theorem contDiff_quadRegLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ) :
    ContDiff ℝ ⊤ (quadRegLogSumExpObj a b ℓ₂) :=
  ((contDiff_affineLogSumExp a b).add
    (contDiff_const.mul (ContDiff.sum fun _ _ ↦ (contDiff_const.inner ℝ contDiff_id).pow 2))).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

section Decidable

variable [DecidableEq ι]

/-- Explicit Hessian quadratic-form formula for `Papers.arxiv_2507_23558.quadRegLogSumExpObj`:
`uᵀ ∇²f(x) u = (∑ i, p i * (⟪a i, u⟫_ℝ - ᾱ) ^ 2) + (∑ i, ⟪a i, u⟫_ℝ ^ 2) + ℓ₂ * ‖u‖ ^ 2`. -/
theorem dotProduct_hessianMat_quadRegLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (ℓ₂ : ℝ) (x u : EuclideanSpace ℝ ι) :
    let p : κ → ℝ := Finset.univ.softmax (fun j : κ ↦ ⟪a j, x⟫_ℝ + b j)
    let αBar : ℝ := ∑ i : κ, p i * ⟪a i, u⟫_ℝ
    u.ofLp ⬝ᵥ (hessianMat (quadRegLogSumExpObj a b ℓ₂) x *ᵥ u.ofLp) =
      (∑ i : κ, p i * (⟪a i, u⟫_ℝ - αBar) ^ 2) +
        (∑ i : κ, ⟪a i, u⟫_ℝ ^ 2) + ℓ₂ * ‖u‖ ^ 2 := by
  intro p αBar
  have hcd_g : ContDiff ℝ 2 (affineLogSumExp a b) :=
    (contDiff_affineLogSumExp a b).of_le le_top
  have hcd_d : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ∑ i : κ, ⟪a i, z⟫_ℝ ^ 2) :=
    (contDiff_const.mul
      (ContDiff.sum fun _ _ ↦ (contDiff_const.inner ℝ contDiff_id).pow 2)).of_le le_top
  have hcd_q : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ ι ↦ (ℓ₂ / 2) * ‖z‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).of_le le_top
  rw [dotProduct_hessianMat_mulVec, show quadRegLogSumExpObj a b ℓ₂ = fun z ↦
      (affineLogSumExp a b z + (1 / 2 : ℝ) * (∑ i : κ, ⟪a i, z⟫_ℝ ^ 2)) + (ℓ₂ / 2) * ‖z‖ ^ 2
      from rfl, fderiv_fderiv_add_apply (hcd_g.add hcd_d) hcd_q,
    fderiv_fderiv_add_apply hcd_g hcd_d, fderiv_fderiv_affineLogSumExp_self,
    fderiv_fderiv_quad_sum_apply, fderiv_fderiv_half_norm_sq_apply, real_inner_self_eq_norm_sq]
  simp only [sq]; rfl

/-- Loewner lower bound `ℓ₂ • 1 ≤ ∇²f(x)` for `Papers.arxiv_2507_23558.quadRegLogSumExpObj`. -/
theorem loewner_le_hessianMat_quadRegLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    (ℓ₂ : ℝ) (x : EuclideanSpace ℝ ι) :
    ℓ₂ • (1 : Matrix ι ι ℝ) ≤ hessianMat (quadRegLogSumExpObj a b ℓ₂) x :=
  loewner_le_hessianMat_of_quad_ge ((contDiff_quadRegLogSumExpObj a b ℓ₂).of_le le_top) fun u ↦ by
    have hquad := dotProduct_hessianMat_quadRegLogSumExpObj a b ℓ₂ x u
    dsimp only at hquad; rw [hquad]
    have h1 : 0 ≤ ∑ i : κ, Finset.univ.softmax (fun j : κ ↦ ⟪a j, x⟫_ℝ + b j) i *
        (⟪a i, u⟫_ℝ - ∑ j : κ, Finset.univ.softmax (fun k ↦ ⟪a k, x⟫_ℝ + b k) j * ⟪a j, u⟫_ℝ) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Finset.softmax_nonneg _ _ i) (sq_nonneg _)
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ⟪a i, u⟫_ℝ]

/-- Positive definiteness of `hessianMat (quadRegLogSumExpObj a b ℓ₂) x` when `0 < ℓ₂`. -/
theorem posDef_hessianMat_quadRegLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) (x : EuclideanSpace ℝ ι) :
    (hessianMat (quadRegLogSumExpObj a b ℓ₂) x).PosDef := by
  simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hℓ₂).add_posSemidef
    (Matrix.le_iff.mp (loewner_le_hessianMat_quadRegLogSumExpObj a b ℓ₂ x))

/-- Unconditional `2`-strong self-concordance of `Papers.arxiv_2507_23558.quadRegLogSumExpObj`:
for any nonempty finite index set `κ`, `0 < ℓ₂`, and unrestricted `a : κ → EuclideanSpace ℝ ι`
and `b : κ → ℝ`, `quadRegLogSumExpObj a b ℓ₂` is strongly self-concordant with parameter `M = 2`. -/
theorem isStronglySelfConcordant_quadRegLogSumExpObj_two (a : κ → EuclideanSpace ℝ ι)
    (b : κ → ℝ) {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) :
    IsStronglySelfConcordant (quadRegLogSumExpObj a b ℓ₂) 2 := by
  set f := quadRegLogSumExpObj a b ℓ₂
  have hf2 : ContDiff ℝ 2 f := (contDiff_quadRegLogSumExpObj a b ℓ₂).of_le le_top
  have hstrict : StrictConvexOn ℝ Set.univ f :=
    strictConvexOn_univ_of_posDef_hessianMat hf2 (posDef_hessianMat_quadRegLogSumExpObj a b hℓ₂)
  refine ⟨zero_lt_two, hf2, hstrict.convexOn, fun x y z w ↦ ?_⟩
  rw [Matrix.IsSymm.le_iff_dotProduct_mulVec
    ((isSymm_hessianMat hf2.contDiffAt).sub (isSymm_hessianMat hf2.contDiffAt))
    ((isSymm_hessianMat hf2.contDiffAt).smul _)]
  intro v
  set u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  set h : EuclideanSpace ℝ ι := y - x
  have hsum_le_hess : ∀ q p : EuclideanSpace ℝ ι,
      ∑ i : κ, ⟪a i, p⟫_ℝ ^ 2 ≤ p.ofLp ⬝ᵥ (hessianMat f q *ᵥ p.ofLp) := fun q p ↦ by
    have hq := dotProduct_hessianMat_quadRegLogSumExpObj a b ℓ₂ q p
    dsimp only at hq; rw [hq]
    have hvar_nn : 0 ≤ ∑ i : κ, Finset.univ.softmax (fun j : κ ↦ ⟪a j, q⟫_ℝ + b j) i *
        (⟪a i, p⟫_ℝ - ∑ j : κ, Finset.univ.softmax (fun k ↦ ⟪a k, q⟫_ℝ + b k) j * ⟪a j, p⟫_ℝ) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Finset.softmax_nonneg _ _ i) (sq_nonneg _)
    linarith [mul_nonneg hℓ₂.le (sq_nonneg ‖p‖)]
  set r : ℝ := hessianLocalNorm f z h
  have hr_nn : 0 ≤ r := hessianLocalNorm_nonneg f z h
  have hah : ∀ i : κ, |⟪a i, h⟫_ℝ| ≤ r := fun i ↦ (sq_le_sq₀ (abs_nonneg _) hr_nn).mp <| by
    rw [sq_abs, sq_hessianLocalNorm_of_posSemidef
      (posDef_hessianMat_quadRegLogSumExpObj a b hℓ₂ z).posSemidef h]
    exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg ⟪a j, h⟫_ℝ) (Finset.mem_univ i)).trans
      (hsum_le_hess z h)
  have hqy := dotProduct_hessianMat_quadRegLogSumExpObj a b ℓ₂ y u
  have hqx := dotProduct_hessianMat_quadRegLogSumExpObj a b ℓ₂ x u
  dsimp only at hqy hqx
  have hdiff_eq : v ⬝ᵥ ((hessianMat f y - hessianMat f x) *ᵥ v) =
      (∑ i : κ, affineSoftmax a b y i *
        (⟪a i, u⟫_ℝ - ∑ j : κ, affineSoftmax a b y j * ⟪a j, u⟫_ℝ) ^ 2) -
      (∑ i : κ, affineSoftmax a b x i *
        (⟪a i, u⟫_ℝ - ∑ j : κ, affineSoftmax a b x j * ⟪a j, u⟫_ℝ) ^ 2) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, show v = u.ofLp from rfl, hqy, hqx]
    dsimp only [affineSoftmax]; ring
  rw [hdiff_eq, softmax_variance_sub_eq_integral, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hessianLocalNorm_sub_comm f z x y, show v = u.ofLp from rfl]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖let p := affineSoftmax a b (x + t • h)
       ∑ i : κ, p i * (⟪a i, h⟫_ℝ - ∑ j : κ, p j * ⟪a j, h⟫_ℝ) *
         (⟪a i, u⟫_ℝ - ∑ j : κ, p j * ⟪a j, u⟫_ℝ) ^ 2‖ ≤
        (2 * r) * (u.ofLp ⬝ᵥ (hessianMat f w *ᵥ u.ofLp)) := fun t _ ↦ by
    set p := affineSoftmax a b (x + t • h)
    have hp_sum : ∑ i : κ, p i = 1 := sum_affineSoftmax a b (x + t • h)
    have hp_sq_le : ∑ i : κ, p i * ⟪a i, u⟫_ℝ ^ 2 ≤ ∑ i : κ, ⟪a i, u⟫_ℝ ^ 2 := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_right (affineSoftmax_le_one a b (x + t • h) i) (sq_nonneg _)
    have hvar_le := (softmax_variance_le_sum_sq hp_sum).trans (hp_sq_le.trans (hsum_le_hess w u))
    rw [Real.norm_eq_abs]
    exact (abs_sum_softmax_cubic_le (affineSoftmax_nonneg a b (x + t • h)) hp_sum hah).trans
      (mul_le_mul_of_nonneg_left hvar_le (by positivity))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

/-- Unconditional standard self-concordance (`Msc = 1`) of
`Papers.arxiv_2507_23558.quadRegLogSumExpObj` for any `0 < ℓ₂` and unrestricted `a, b`. -/
theorem isSelfConcordant_quadRegLogSumExpObj_one (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) : IsSelfConcordant (quadRegLogSumExpObj a b ℓ₂) 1 := by
  simpa using (isStronglySelfConcordant_quadRegLogSumExpObj_two a b hℓ₂).isSelfConcordant
    ((contDiff_quadRegLogSumExpObj a b ℓ₂).of_le le_top)

end Decidable

/-- Global strict convexity of `Papers.arxiv_2507_23558.quadRegLogSumExpObj a b ℓ₂` on `Set.univ`
for `0 < ℓ₂`. -/
theorem strictConvexOn_quadRegLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) : StrictConvexOn ℝ Set.univ (quadRegLogSumExpObj a b ℓ₂) := by
  classical
  exact strictConvexOn_univ_of_posDef_hessianMat
    ((contDiff_quadRegLogSumExpObj a b ℓ₂).of_le le_top)
    (posDef_hessianMat_quadRegLogSumExpObj a b hℓ₂)

private lemma quad_lower_quadRegLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ) (ℓ₂ : ℝ) :
    ∃ (v₀ : EuclideanSpace ℝ ι) (c₀ : ℝ), ∀ x : EuclideanSpace ℝ ι,
      ⟪v₀, x⟫_ℝ + c₀ + (ℓ₂ / 2) * ‖x‖ ^ 2 ≤ quadRegLogSumExpObj a b ℓ₂ x := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  refine ⟨a i₀, b i₀, fun x ↦ ?_⟩
  rw [quadRegLogSumExpObj_eq_logSumExp]
  linarith [Finset.le_logSumExp (fun i : κ ↦ ⟪a i, x⟫_ℝ + b i) (Finset.mem_univ i₀),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ⟪a i, x⟫_ℝ)]

/-- `Papers.arxiv_2507_23558.quadRegLogSumExpObj a b ℓ₂` is bounded from below whenever `κ` is
nonempty and `0 < ℓ₂`. -/
theorem bddBelow_quadRegLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) : BddBelow (Set.range (quadRegLogSumExpObj a b ℓ₂)) := by
  obtain ⟨v₀, c₀, hlow⟩ := quad_lower_quadRegLogSumExpObj a b ℓ₂
  exact (bddBelow_and_existsUnique_isMinOn_of_quad_lower
    (contDiff_quadRegLogSumExpObj a b ℓ₂).continuous
    (strictConvexOn_quadRegLogSumExpObj a b hℓ₂) hℓ₂ hlow).1

/-- `Papers.arxiv_2507_23558.quadRegLogSumExpObj a b ℓ₂` attains a unique global minimizer on
`Set.univ` whenever `κ` is nonempty and `0 < ℓ₂`. -/
theorem existsUnique_isMinOn_quadRegLogSumExpObj (a : κ → EuclideanSpace ℝ ι) (b : κ → ℝ)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) :
    ∃! xStar : EuclideanSpace ℝ ι, IsMinOn (quadRegLogSumExpObj a b ℓ₂) Set.univ xStar := by
  obtain ⟨v₀, c₀, hlow⟩ := quad_lower_quadRegLogSumExpObj a b ℓ₂
  exact (bddBelow_and_existsUnique_isMinOn_of_quad_lower
    (contDiff_quadRegLogSumExpObj a b ℓ₂).continuous
    (strictConvexOn_quadRegLogSumExpObj a b hℓ₂) hℓ₂ hlow).2

end Nonempty

end General

/-- Coordinate dot-product formula for `Papers.arxiv_2507_23558.quadRegLogSumExpObj` on
`EuclideanSpace ℝ (Fin n)` with `m` exponential terms:
`f(x) = log (∑ i, exp (a_iᵀ x + b_i)) + (1 / 2) * (∑ i, (a_iᵀ x) ^ 2) + (ℓ₂ / 2) * ‖x‖ ^ 2`. -/
theorem quadRegLogSumExpObj_fin_eq_dotProduct {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (ℓ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadRegLogSumExpObj a b ℓ₂ x =
      Real.log (∑ i : Fin m, Real.exp ((a i).ofLp ⬝ᵥ x.ofLp + b i)) +
        (1 / 2 : ℝ) * (∑ i : Fin m, ((a i).ofLp ⬝ᵥ x.ofLp) ^ 2) + (ℓ₂ / 2) * ‖x‖ ^ 2 := by
  rw [quadRegLogSumExpObj_def]
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm x.ofLp]

/-- Unconditional `2`-strong self-concordance of `Papers.arxiv_2507_23558.quadRegLogSumExpObj` on
`EuclideanSpace ℝ (Fin n)` with `Fin m` (`[NeZero m]`) and `0 < ℓ₂`. -/
theorem isStronglySelfConcordant_quadRegLogSumExpObj_fin_two {m n : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) :
    IsStronglySelfConcordant (quadRegLogSumExpObj a b ℓ₂) 2 :=
  isStronglySelfConcordant_quadRegLogSumExpObj_two a b hℓ₂

end QuadRegLogSumExp

end Papers.arxiv_2507_23558

