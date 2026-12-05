module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.ObjectivePerturbation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_09388.LinkModel
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Convex.Hessian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fintype.BigOperators

/-!
# Edge-DP and Individual-DP Negative Log-Likelihoods and Perturbed MLEs

Defines the edge-DP and individual-DP negative log-likelihoods $\mathcal{L}(\theta; Y)$ and
$\mathcal{L}(\theta; D)$, proves their $C^2$ regularity, convexity, exact gradient and
rank-one-sum Hessian formulas, and defines the perturbed regularized MLEs (Algorithm 1 and
Section 3.2) for *Optimal Differentially Private Ranking from Pairwise Comparisons*
(`arXiv:2507.09388`).

## Main declarations

- `Papers.arxiv_2507_09388.edgeTermLoss`, `edgeTermScore`, `edgeTermCurv`, `edgeNegLogLik`,
  `edgePerturbedMLE`, `edgePerturbedMLELaw`.
- `Papers.arxiv_2507_09388.indivNegLogLik`, `indivPerturbedMLE`, `indivPerturbedMLELaw`.
- Exact calculus theorems: `contDiff_edgeNegLogLik`, `convexOn_edgeNegLogLik`,
  `gradient_edgeNegLogLik`, `hessianMatrix_edgeNegLogLik`, `sum_gradient_edgeNegLogLik_eq_zero`,
  `contDiff_indivNegLogLik`, `convexOn_indivNegLogLik`, `gradient_indivNegLogLik`,
  `hessianMatrix_indivNegLogLik`, `sum_gradient_indivNegLogLik_eq_zero`.

## Source correspondence

From `arXiv:2507.09388`:
- `2_Edge_Privacy.tex`, Equation `\eqref{eq: ranking likelihood equation}`,
  Algorithm `\label{alg: DP parametric ranking}`, Equation `\eqref{eq: ranking MLE definition}`.
- `3_Individual_Privacy.tex`, Section `\label{sec: individual parametric ranking}`.
- `6_Proofs_Edge_Privacy.tex`, Equations `\eqref{eq: likelihood gradient}` and
  `\eqref{eq: likelihood hessian}`.
- `7_Proofs_Individual_Privacy.tex`,
  Equations `\eqref{eq: individual dp ranking likelihood equation}` and
  `\eqref{eq: individual privacy likelihood gradient eq 2}`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_09388

/-! ### Composition calculus for `g (⟪u, θ⟫)` on `EuclideanSpace ℝ (Fin n)` -/

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ a ∈ s, ConvexOn ℝ Set.univ (f a)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma contDiff_comp_inner {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (u : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin n) ↦ g (inner ℝ u θ)) :=
  hg.comp (innerSL ℝ u).contDiff

private lemma convexOn_comp_inner {n : ℕ} {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (u : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin n) ↦ g (inner ℝ u θ)) :=
  hg.comp_linearMap ((innerSL ℝ u : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)

private lemma hasGradientAt_comp_inner {n : ℕ} {g : ℝ → ℝ} {u θ : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (inner ℝ u θ)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin n) ↦ g (inner ℝ u v))
      (deriv g (inner ℝ u θ) • u) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun v ↦ g (inner ℝ u v))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g (inner ℝ u θ))).comp
        (innerSL ℝ u)) θ :=
    (hg.hasDerivAt.hasFDerivAt).comp θ (innerSL ℝ u).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp [mul_comm]

private lemma hessianMatrix_comp_inner {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (u θ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
      (fun v : EuclideanSpace ℝ (Fin n) ↦ g (inner ℝ u v)) θ =
      deriv (deriv g) (inner ℝ u θ) • Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u) := by
  have hf1 : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin n) ↦ g (inner ℝ u v)) =
      fun v ↦ deriv g (inner ℝ u v) • innerSL ℝ u := by
    ext v w
    have hcomp : HasFDerivAt (fun x ↦ g (inner ℝ u x))
        (deriv g (inner ℝ u v) • innerSL ℝ u) v := by
      have h0 := (((hg.differentiable (by norm_num) (inner ℝ u v)).hasDerivAt).hasFDerivAt).comp v
        (innerSL ℝ u).hasFDerivAt
      refine h0.congr_fderiv ?_
      ext z; simp [mul_comm]
    rw [hcomp.fderiv]
  have hf2 : HasFDerivAt (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin n) ↦ g (inner ℝ u v)))
      ((innerSL ℝ u).smulRight (deriv (deriv g) (inner ℝ u θ) • innerSL ℝ u)) θ := by
    rw [hf1]
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ deriv g (inner ℝ u v))
        (deriv (deriv g) (inner ℝ u θ) • innerSL ℝ u) θ := by
      have h0 := ((hg.differentiable_deriv_two (inner ℝ u θ)).hasDerivAt.hasFDerivAt).comp θ
        (innerSL ℝ u).hasFDerivAt
      refine h0.congr_fderiv ?_
      ext z; simp [mul_comm]
    have h2 := h1.smul_const (innerSL ℝ u)
    refine h2.congr_fderiv ?_
    ext v w
    simp [smul_smul, mul_comm]
  ext i j
  rw [TauCeti.hessianMatrix_apply, hf2.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, Matrix.smul_apply, Matrix.vecMulVec_apply]
  have hinner : ∀ k : Fin n, inner ℝ u (EuclideanSpace.basisFun (Fin n) ℝ k) = u k := fun k ↦ by
    rw [real_inner_comm, EuclideanSpace.basisFun_inner]
  rw [hinner i, hinner j]
  ring

private lemma hasGradientAt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {g : ι → EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin n)} (h : ∀ a ∈ s, HasGradientAt (f a) (g a) θ) :
    HasGradientAt (fun v ↦ ∑ a ∈ s, f a v) (∑ a ∈ s, g a) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [hasGradientAt_iff_hasFDerivAt] using hasFDerivAt_const (0 : ℝ) θ
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    have hsum : (fun v ↦ ∑ x ∈ insert a s, f x v) = fun v ↦ f a v + ∑ x ∈ s, f x v := by
      ext v; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha, hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.mp h1).add (hasGradientAt_iff_hasFDerivAt.mp h2)

private lemma hessianMatrix_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ a ∈ s, ContDiff ℝ 2 (f a)) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
      (fun v ↦ ∑ a ∈ s, f a v) θ =
      ∑ a ∈ s, TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (f a) θ := by
  classical
  have hf1 : fderiv ℝ (fun v ↦ ∑ a ∈ s, f a v) = fun v ↦ ∑ a ∈ s, fderiv ℝ (f a) v := by
    ext v : 1
    exact (HasFDerivAt.fun_sum fun a ha ↦
      ((hf a ha).differentiable (by norm_num) v).hasFDerivAt).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (fun v ↦ ∑ a ∈ s, f a v)) θ =
      ∑ a ∈ s, fderiv ℝ (fderiv ℝ (f a)) θ := by
    rw [hf1]
    have hdiff : ∀ a ∈ s, DifferentiableAt ℝ (fderiv ℝ (f a)) θ := fun a ha ↦
      ((hf a ha).fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) θ
    exact (HasFDerivAt.fun_sum fun a ha ↦ (hdiff a ha).hasFDerivAt).fderiv
  ext i j
  rw [TauCeti.hessianMatrix_apply, hf2, sum_apply, sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [TauCeti.hessianMatrix_apply]

/-! ### Edge-DP negative log-likelihood, derivatives, and perturbed MLE (Algorithm 1) -/

/-- Single-pair contribution to the edge-DP negative log-likelihood. -/
noncomputable def edgeTermLoss {n : ℕ} (F : ℝ → ℝ) (obs : EdgeObs) (e : Pair n)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  match obs with
  | .unobserved => 0
  | .firstWins => pairLoss F true (inner ℝ (pairDiffVec e) θ)
  | .secondWins => pairLoss F false (inner ℝ (pairDiffVec e) θ)

lemma edgeTermLoss_def {n : ℕ} (F : ℝ → ℝ) (obs : EdgeObs) (e : Pair n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    edgeTermLoss F obs e θ = match obs with
      | .unobserved => 0
      | .firstWins => pairLoss F true (inner ℝ (pairDiffVec e) θ)
      | .secondWins => pairLoss F false (inner ℝ (pairDiffVec e) θ) := by rfl

/-- Scalar score coefficient of a single edge observation at `θ`. -/
noncomputable def edgeTermScore {n : ℕ} (F : ℝ → ℝ) (obs : EdgeObs) (e : Pair n)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  match obs with
  | .unobserved => 0
  | .firstWins => deriv (pairLoss F true) (θ e.fst - θ e.snd)
  | .secondWins => deriv (pairLoss F false) (θ e.fst - θ e.snd)

lemma edgeTermScore_def {n : ℕ} (F : ℝ → ℝ) (obs : EdgeObs) (e : Pair n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    edgeTermScore F obs e θ = match obs with
      | .unobserved => 0
      | .firstWins => deriv (pairLoss F true) (θ e.fst - θ e.snd)
      | .secondWins => deriv (pairLoss F false) (θ e.fst - θ e.snd) := by rfl

/-- Scalar Hessian weight of a single edge observation at `θ`. -/
noncomputable def edgeTermCurv {n : ℕ} (F : ℝ → ℝ) (obs : EdgeObs) (e : Pair n)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  match obs with
  | .unobserved => 0
  | .firstWins => deriv (deriv (pairLoss F true)) (θ e.fst - θ e.snd)
  | .secondWins => deriv (deriv (pairLoss F false)) (θ e.fst - θ e.snd)

lemma edgeTermCurv_def {n : ℕ} (F : ℝ → ℝ) (obs : EdgeObs) (e : Pair n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    edgeTermCurv F obs e θ = match obs with
      | .unobserved => 0
      | .firstWins => deriv (deriv (pairLoss F true)) (θ e.fst - θ e.snd)
      | .secondWins => deriv (deriv (pairLoss F false)) (θ e.fst - θ e.snd) := by rfl

lemma abs_edgeTermScore_le {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (obs : EdgeObs) (e : Pair n) (θ : EuclideanSpace ℝ (Fin n)) :
    |edgeTermScore F obs e θ| ≤ κ₁ := by
  cases obs with
  | unobserved => simp [edgeTermScore, le_of_lt hF.κ₁_pos]
  | firstWins => exact abs_deriv_pairLoss_le hF true _
  | secondWins => exact abs_deriv_pairLoss_le hF false _

lemma edgeTermCurv_bounds {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (obs : EdgeObs) (e : Pair n) (θ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ edgeTermCurv F obs e θ ∧ edgeTermCurv F obs e θ ≤ κ₂ := by
  cases obs with
  | unobserved => exact ⟨le_rfl, le_of_lt hF.κ₂_pos⟩
  | firstWins =>
    have h := deriv2_pairLoss_bounds hF true (θ e.fst - θ e.snd)
    exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  | secondWins =>
    have h := deriv2_pairLoss_bounds hF false (θ e.fst - θ e.snd)
    exact ⟨le_of_lt h.1, le_of_lt h.2⟩

/-- Edge-DP negative log-likelihood $\mathcal{L}(\theta; Y)$. -/
noncomputable def edgeNegLogLik {n : ℕ} (F : ℝ → ℝ) (Y : EdgeDataset n)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ e : Pair n, edgeTermLoss F (Y e) e θ

lemma edgeNegLogLik_def {n : ℕ} (F : ℝ → ℝ) (Y : EdgeDataset n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    edgeNegLogLik F Y θ = ∑ e : Pair n, edgeTermLoss F (Y e) e θ := by rfl

/-- `edgeTermLoss` is $C^2$. -/
lemma contDiff_edgeTermLoss {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (obs : EdgeObs) (e : Pair n) : ContDiff ℝ 2 (edgeTermLoss F obs e) := by
  have heq : edgeTermLoss F obs e = fun θ ↦ match obs with
      | .unobserved => 0
      | .firstWins => pairLoss F true (inner ℝ (pairDiffVec e) θ)
      | .secondWins => pairLoss F false (inner ℝ (pairDiffVec e) θ) :=
    funext (edgeTermLoss_def F obs e)
  rw [heq]
  cases obs
  · exact contDiff_const
  · exact contDiff_comp_inner (contDiff_pairLoss hF true) (pairDiffVec e)
  · exact contDiff_comp_inner (contDiff_pairLoss hF false) (pairDiffVec e)

/-- `edgeTermLoss` is convex on `Set.univ`. -/
lemma convexOn_edgeTermLoss {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (obs : EdgeObs) (e : Pair n) : ConvexOn ℝ Set.univ (edgeTermLoss F obs e) := by
  have heq : edgeTermLoss F obs e = fun θ ↦ match obs with
      | .unobserved => 0
      | .firstWins => pairLoss F true (inner ℝ (pairDiffVec e) θ)
      | .secondWins => pairLoss F false (inner ℝ (pairDiffVec e) θ) :=
    funext (edgeTermLoss_def F obs e)
  rw [heq]
  cases obs
  · exact convexOn_const 0 convex_univ
  · exact convexOn_comp_inner (convexOn_pairLoss hF true) (pairDiffVec e)
  · exact convexOn_comp_inner (convexOn_pairLoss hF false) (pairDiffVec e)

/-- `edgeNegLogLik F Y` is $C^2$. -/
theorem contDiff_edgeNegLogLik {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (Y : EdgeDataset n) : ContDiff ℝ 2 (edgeNegLogLik F Y) := by
  have heq : edgeNegLogLik F Y = fun θ ↦ ∑ e : Pair n, edgeTermLoss F (Y e) e θ :=
    funext (edgeNegLogLik_def F Y)
  rw [heq]
  exact ContDiff.sum fun e _ ↦ contDiff_edgeTermLoss hF (Y e) e

/-- `edgeNegLogLik F Y` is convex on `Set.univ`. -/
theorem convexOn_edgeNegLogLik {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (Y : EdgeDataset n) : ConvexOn ℝ Set.univ (edgeNegLogLik F Y) := by
  have heq : edgeNegLogLik F Y = fun θ ↦ ∑ e : Pair n, edgeTermLoss F (Y e) e θ :=
    funext (edgeNegLogLik_def F Y)
  rw [heq]
  exact convexOn_finset_sum Finset.univ fun e _ ↦ convexOn_edgeTermLoss hF (Y e) e

/-- Exact gradient of `edgeNegLogLik F Y`. -/
theorem gradient_edgeNegLogLik {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (Y : EdgeDataset n) (θ : EuclideanSpace ℝ (Fin n)) :
    gradient (edgeNegLogLik F Y) θ = ∑ e : Pair n, edgeTermScore F (Y e) e θ • pairDiffVec e := by
  have heq : edgeNegLogLik F Y = fun v ↦ ∑ e : Pair n, edgeTermLoss F (Y e) e v :=
    funext (edgeNegLogLik_def F Y)
  rw [heq]
  refine (hasGradientAt_finset_sum Finset.univ fun e _ ↦ ?_).gradient
  have hteq : edgeTermLoss F (Y e) e = fun v ↦ match Y e with
      | .unobserved => 0
      | .firstWins => pairLoss F true (inner ℝ (pairDiffVec e) v)
      | .secondWins => pairLoss F false (inner ℝ (pairDiffVec e) v) :=
    funext (edgeTermLoss_def F (Y e) e)
  rw [hteq]
  cases hYe : Y e
  · simpa [edgeTermScore, hYe, hasGradientAt_iff_hasFDerivAt] using hasFDerivAt_const (0 : ℝ) θ
  · have h := hasGradientAt_comp_inner (u := pairDiffVec e) (θ := θ)
      ((contDiff_pairLoss hF true).differentiable (by norm_num) (inner ℝ (pairDiffVec e) θ))
    simpa only [edgeTermScore, hYe, inner_pairDiffVec] using h
  · have h := hasGradientAt_comp_inner (u := pairDiffVec e) (θ := θ)
      ((contDiff_pairLoss hF false).differentiable (by norm_num) (inner ℝ (pairDiffVec e) θ))
    simpa only [edgeTermScore, hYe, inner_pairDiffVec] using h

/-- Exact Hessian matrix of `edgeNegLogLik F Y` as a sum of rank-one terms. -/
theorem hessianMatrix_edgeNegLogLik {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (Y : EdgeDataset n) (θ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (edgeNegLogLik F Y) θ =
      ∑ e : Pair n, edgeTermCurv F (Y e) e θ •
        Matrix.vecMulVec (WithLp.ofLp (pairDiffVec e)) (WithLp.ofLp (pairDiffVec e)) := by
  have heq : edgeNegLogLik F Y = fun v ↦ ∑ e : Pair n, edgeTermLoss F (Y e) e v :=
    funext (edgeNegLogLik_def F Y)
  rw [heq, hessianMatrix_finset_sum Finset.univ fun e _ ↦ contDiff_edgeTermLoss hF (Y e) e]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hteq : edgeTermLoss F (Y e) e = fun v ↦ match Y e with
      | .unobserved => 0
      | .firstWins => pairLoss F true (inner ℝ (pairDiffVec e) v)
      | .secondWins => pairLoss F false (inner ℝ (pairDiffVec e) v) :=
    funext (edgeTermLoss_def F (Y e) e)
  rw [hteq]
  cases hYe : Y e
  · ext i j
    simp [edgeTermCurv, TauCeti.hessianMatrix_apply]
  · simpa only [edgeTermCurv, inner_pairDiffVec] using
      hessianMatrix_comp_inner (contDiff_pairLoss hF true) (pairDiffVec e) θ
  · simpa only [edgeTermCurv, inner_pairDiffVec] using
      hessianMatrix_comp_inner (contDiff_pairLoss hF false) (pairDiffVec e) θ

private lemma euclideanSpace_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  simp

/-- Coordinate sum of the edge-DP likelihood gradient vanishes identically:
$\mathbf{1}^\top \nabla \mathcal{L}(\theta; Y) = 0$. -/
theorem sum_gradient_edgeNegLogLik_eq_zero {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (Y : EdgeDataset n) (θ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, gradient (edgeNegLogLik F Y) θ i = 0 := by
  rw [gradient_edgeNegLogLik hF Y θ]
  simp_rw [euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.mul_sum, sum_pairDiffVec, mul_zero]

/-- Algorithm 1 perturbed regularized MLE $\widetilde{\theta}(Y, w)$. -/
noncomputable def edgePerturbedMLE {n : ℕ} (F : ℝ → ℝ) (γ : ℝ) (Y : EdgeDataset n)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  objPerturbMinimizer (edgeNegLogLik F Y) γ w

lemma edgePerturbedMLE_def {n : ℕ} (F : ℝ → ℝ) (γ : ℝ) (Y : EdgeDataset n)
    (w : EuclideanSpace ℝ (Fin n)) :
    edgePerturbedMLE F γ Y w = objPerturbMinimizer (edgeNegLogLik F Y) γ w := by rfl

/-- Algorithm 1 output distribution for fixed dataset `Y` with Laplace noise scale `lam`. -/
noncomputable def edgePerturbedMLELaw {n : ℕ} (F : ℝ → ℝ) (γ lam : ℝ) (Y : EdgeDataset n) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam).map (edgePerturbedMLE F γ Y)

lemma edgePerturbedMLELaw_def {n : ℕ} (F : ℝ → ℝ) (γ lam : ℝ) (Y : EdgeDataset n) :
    edgePerturbedMLELaw F γ lam Y =
      (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam).map
        (edgePerturbedMLE F γ Y) := by rfl

/-! ### Individual-DP negative log-likelihood, derivatives, and perturbed MLE -/

/-- Individual-DP negative log-likelihood $\mathcal{L}(\theta; D)$ over `m` users and `L` draws. -/
noncomputable def indivNegLogLik {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin m, ∑ l : Fin L, pairLoss F (D k l).2 (inner ℝ (pairDiffVec (D k l).1) θ)

lemma indivNegLogLik_def {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L)
    (θ : EuclideanSpace ℝ (Fin n)) :
    indivNegLogLik F D θ =
      ∑ k : Fin m, ∑ l : Fin L, pairLoss F (D k l).2 (inner ℝ (pairDiffVec (D k l).1) θ) := by rfl

/-- `indivNegLogLik F D` is $C^2$. -/
theorem contDiff_indivNegLogLik {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (D : IndivDataset n m L) : ContDiff ℝ 2 (indivNegLogLik F D) := by
  have heq : indivNegLogLik F D =
      fun θ ↦ ∑ k : Fin m, ∑ l : Fin L, pairLoss F (D k l).2 (inner ℝ (pairDiffVec (D k l).1) θ) :=
    funext (indivNegLogLik_def F D)
  rw [heq]
  exact ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
    contDiff_comp_inner (contDiff_pairLoss hF (D k l).2) (pairDiffVec (D k l).1)

/-- `indivNegLogLik F D` is convex on `Set.univ`. -/
theorem convexOn_indivNegLogLik {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (D : IndivDataset n m L) : ConvexOn ℝ Set.univ (indivNegLogLik F D) := by
  have heq : indivNegLogLik F D =
      fun θ ↦ ∑ k : Fin m, ∑ l : Fin L, pairLoss F (D k l).2 (inner ℝ (pairDiffVec (D k l).1) θ) :=
    funext (indivNegLogLik_def F D)
  rw [heq]
  exact convexOn_finset_sum Finset.univ fun k _ ↦ convexOn_finset_sum Finset.univ fun l _ ↦
    convexOn_comp_inner (convexOn_pairLoss hF (D k l).2) (pairDiffVec (D k l).1)

/-- Exact gradient of `indivNegLogLik F D`. -/
theorem gradient_indivNegLogLik {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (D : IndivDataset n m L) (θ : EuclideanSpace ℝ (Fin n)) :
    gradient (indivNegLogLik F D) θ =
      ∑ k : Fin m, ∑ l : Fin L,
        deriv (pairLoss F (D k l).2) (θ (D k l).1.fst - θ (D k l).1.snd) •
          pairDiffVec (D k l).1 := by
  have heq : indivNegLogLik F D =
      fun v ↦ ∑ k : Fin m, ∑ l : Fin L, pairLoss F (D k l).2 (inner ℝ (pairDiffVec (D k l).1) v) :=
    funext (indivNegLogLik_def F D)
  rw [heq]
  refine (hasGradientAt_finset_sum Finset.univ fun k _ ↦
    hasGradientAt_finset_sum Finset.univ fun l _ ↦ ?_).gradient
  have h := hasGradientAt_comp_inner (u := pairDiffVec (D k l).1) (θ := θ)
    ((contDiff_pairLoss hF (D k l).2).differentiable (by norm_num)
      (inner ℝ (pairDiffVec (D k l).1) θ))
  simpa only [inner_pairDiffVec] using h

/-- Exact Hessian matrix of `indivNegLogLik F D` as a sum of rank-one terms. -/
theorem hessianMatrix_indivNegLogLik {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) (θ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (indivNegLogLik F D) θ =
      ∑ k : Fin m, ∑ l : Fin L,
        deriv (deriv (pairLoss F (D k l).2)) (θ (D k l).1.fst - θ (D k l).1.snd) •
          Matrix.vecMulVec (WithLp.ofLp (pairDiffVec (D k l).1))
            (WithLp.ofLp (pairDiffVec (D k l).1)) := by
  have heq : indivNegLogLik F D =
      fun v ↦ ∑ k : Fin m, ∑ l : Fin L, pairLoss F (D k l).2 (inner ℝ (pairDiffVec (D k l).1) v) :=
    funext (indivNegLogLik_def F D)
  rw [heq, hessianMatrix_finset_sum Finset.univ fun k _ ↦ ContDiff.sum fun l _ ↦
    contDiff_comp_inner (contDiff_pairLoss hF (D k l).2) (pairDiffVec (D k l).1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hessianMatrix_finset_sum Finset.univ fun l _ ↦
    contDiff_comp_inner (contDiff_pairLoss hF (D k l).2) (pairDiffVec (D k l).1)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simpa only [inner_pairDiffVec] using
    hessianMatrix_comp_inner (contDiff_pairLoss hF (D k l).2) (pairDiffVec (D k l).1) θ

/-- Coordinate sum of the individual-DP likelihood gradient vanishes identically. -/
theorem sum_gradient_indivNegLogLik_eq_zero {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) (θ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, gradient (indivNegLogLik F D) θ i = 0 := by
  rw [gradient_indivNegLogLik hF D θ]
  simp_rw [euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← Finset.mul_sum, sum_pairDiffVec, mul_zero]

/-- Individual-DP perturbed regularized MLE $\widetilde{\theta}(D, w)$. -/
noncomputable def indivPerturbedMLE {n m L : ℕ} (F : ℝ → ℝ) (γ : ℝ) (D : IndivDataset n m L)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  objPerturbMinimizer (indivNegLogLik F D) γ w

lemma indivPerturbedMLE_def {n m L : ℕ} (F : ℝ → ℝ) (γ : ℝ) (D : IndivDataset n m L)
    (w : EuclideanSpace ℝ (Fin n)) :
    indivPerturbedMLE F γ D w = objPerturbMinimizer (indivNegLogLik F D) γ w := by rfl

/-- Individual-DP perturbed MLE output distribution for fixed dataset `D`. -/
noncomputable def indivPerturbedMLELaw {n m L : ℕ} (F : ℝ → ℝ) (γ lam : ℝ)
    (D : IndivDataset n m L) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam).map (indivPerturbedMLE F γ D)

lemma indivPerturbedMLELaw_def {n m L : ℕ} (F : ℝ → ℝ) (γ lam : ℝ) (D : IndivDataset n m L) :
    indivPerturbedMLELaw F γ lam D =
      (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam).map
        (indivPerturbedMLE F γ D) := by rfl

end Papers.arxiv_2507_09388
