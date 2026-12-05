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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_09388.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators

/-!
# Parametric Link Functions, Pairwise Log-Loss, and Pair Difference Vectors

Formalizes regularity conditions (A0)–(A2) on the link function $F$, verifies them for the
standard logistic (Bradley–Terry–Luce) link, defines the parametric probability matrix and
parameter spaces $\Theta_0, \Theta$, and establishes $C^2$ regularity, convexity, and derivative
bounds for the scalar pairwise negative log-likelihood `pairLoss` and pair difference vectors
`pairDiffVec` in *Optimal Differentially Private Ranking from Pairwise Comparisons*
(`arXiv:2507.09388`).

## Main declarations

- `Papers.arxiv_2507_09388.IsRegularLink`, `logisticLink`, `isRegularLink_logisticLink`,
  `parametricProbMatrix`, `isPairwiseProbMatrix_parametric`, `avgWinProb_parametric_le_iff`.
- `Papers.arxiv_2507_09388.ParamBall`, `UncenteredParamBall`.
- `Papers.arxiv_2507_09388.pairLoss`, `contDiff_pairLoss`, `convexOn_pairLoss`,
  `deriv_pairLoss`, `abs_deriv_pairLoss_le`, `deriv2_pairLoss_bounds`, `inv_lt_deriv2_pairLoss`.
- `Papers.arxiv_2507_09388.pairDiffVec`, `inner_pairDiffVec`, `sum_abs_pairDiffVec`,
  `sum_sq_pairDiffVec`, `sum_pairDiffVec`.

## Source correspondence

From `arXiv:2507.09388`:
- `2_Edge_Privacy.tex`, Section `\label{sec: ranking upper bound}` (conditions (A0)–(A2),
  Equations `\eqref{eq: F assumption 1}` and `\eqref{eq: F assumption 2}`).

## Formalization Notes

None in this module.
-/

public section

open Set Finset
open scoped BigOperators

namespace Papers.arxiv_2507_09388

/-! ### Link-function regularity conditions (A0)–(A2) and BTL witness -/

/-- Regularity conditions (A0), (A1), and (A2) for a pairwise comparison link function $F$. -/
structure IsRegularLink (F : ℝ → ℝ) (κ₁ κ₂ : ℝ) : Prop where
  /-- (A0): $F$ is strictly increasing. -/
  strictMono : StrictMono F
  /-- (A0): $F$ maps $\mathbb{R}$ into $(0, 1)$. -/
  range_open : ∀ x, 0 < F x ∧ F x < 1
  /-- (A0): Symmetry $F(x) = 1 - F(-x)$. -/
  symm : ∀ x, F x = 1 - F (-x)
  /-- $F$ is twice continuously differentiable on $\mathbb{R}$. -/
  contDiff : ContDiff ℝ 2 F
  /-- $\kappa_1 > 0$. -/
  κ₁_pos : 0 < κ₁
  /-- $\kappa_2 > 0$. -/
  κ₂_pos : 0 < κ₂
  /-- (A1): Uniform score bound $\frac{F'(x)}{F(x)(1 - F(x))} < \kappa_1$. -/
  score_lt : ∀ x, deriv F x / (F x * (1 - F x)) < κ₁
  /-- (A2): Strict convexity of $-\log F(x)$ everywhere. -/
  negLog_hess_pos : ∀ x, 0 < deriv (deriv (fun t ↦ -Real.log (F t))) x
  /-- (A2): Uniform upper curvature bound $(-\log F)''(x) < \kappa_2$. -/
  negLog_hess_lt : ∀ x, deriv (deriv (fun t ↦ -Real.log (F t))) x < κ₂
  /-- (A2): Local lower curvature bound on $[-4, 4]$. -/
  negLog_hess_gt_on : ∀ x, |x| ≤ 4 → 1 / κ₂ < deriv (deriv (fun t ↦ -Real.log (F t))) x

/-- Symmetry at `0`: $F(0) = 1 / 2$. -/
lemma IsRegularLink.apply_zero {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) :
    F 0 = 1 / 2 := by
  have h := hF.symm 0
  simp only [neg_zero] at h
  linarith

/-- Nonnegativity of `deriv F x` from strict monotonicity. -/
lemma IsRegularLink.deriv_nonneg {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (x : ℝ) :
    0 ≤ deriv F x :=
  hF.strictMono.monotone.deriv_nonneg

/-- Evenness of `deriv F`: $F'(-x) = F'(x)$. -/
lemma IsRegularLink.deriv_neg {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (x : ℝ) :
    deriv F (-x) = deriv F x := by
  have hdiff : Differentiable ℝ F := hF.contDiff.differentiable (by norm_num)
  have hfun : (fun t ↦ 1 - F (-t)) = F := funext fun t ↦ (hF.symm t).symm
  have hcomp : HasDerivAt (fun t ↦ F (-t)) (deriv F (-x) * (-1)) x :=
    (hdiff (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  have h1 : HasDerivAt (fun t ↦ 1 - F (-t)) (0 - deriv F (-x) * (-1)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hcomp
  rw [hfun] at h1
  have hd := h1.deriv
  linarith

/-- `F x * (1 - F x) ≤ 1 / 4` and hence `deriv F x ≤ κ₁ / 4`. -/
lemma IsRegularLink.deriv_le {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (x : ℝ) :
    deriv F x ≤ κ₁ / 4 := by
  have hpos : 0 < F x * (1 - F x) :=
    mul_pos (hF.range_open x).1 (sub_pos.mpr (hF.range_open x).2)
  have hq : F x * (1 - F x) ≤ 1 / 4 := by nlinarith [sq_nonneg (F x - 1 / 2)]
  have h1 : deriv F x < κ₁ * (F x * (1 - F x)) := (div_lt_iff₀ hpos).mp (hF.score_lt x)
  nlinarith [hF.κ₁_pos]

/-- Global `(κ₁ / 4)`-Lipschitz bound for `F`. -/
lemma IsRegularLink.abs_sub_le {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (x y : ℝ) :
    |F x - F y| ≤ (κ₁ / 4) * |x - y| := by
  have hdiff : Differentiable ℝ F := hF.contDiff.differentiable (by norm_num)
  have hbound : ∀ z : ℝ, ‖deriv F z‖ ≤ κ₁ / 4 := fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF.deriv_nonneg z)]
    exact hF.deriv_le z
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hdiff z)
    (fun z _ ↦ hbound z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hlip

/-- Second derivative of `-log (1 - F x)` equals second derivative of `-log (F (-x))`. -/
lemma IsRegularLink.negLog_one_sub_hess {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (x : ℝ) :
    deriv (deriv (fun t ↦ -Real.log (1 - F t))) x =
      deriv (deriv (fun t ↦ -Real.log (F t))) (-x) := by
  have hlog : ContDiff ℝ 2 (fun t ↦ -Real.log (F t)) :=
    (hF.contDiff.log fun t ↦ ne_of_gt (hF.range_open t).1).neg
  have h1 : (fun t ↦ -Real.log (1 - F t)) = (fun t ↦ -Real.log (F (-t))) := by
    ext t
    have hs := hF.symm t
    have : 1 - F t = F (-t) := by linarith
    rw [this]
  rw [h1]
  have hd1 : deriv (fun t ↦ -Real.log (F (-t))) =
      fun t ↦ -deriv (fun u ↦ -Real.log (F u)) (-t) := by
    ext t
    have hcomp : HasDerivAt (fun u ↦ -Real.log (F (-u)))
        (deriv (fun u ↦ -Real.log (F u)) (-t) * (-1)) t :=
      (hlog.differentiable (by norm_num) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
    have hd := hcomp.deriv
    linarith
  rw [hd1]
  have hd1_diff : Differentiable ℝ (deriv (fun u ↦ -Real.log (F u))) :=
    hlog.differentiable_deriv_two
  have hcomp2 : HasDerivAt (fun t ↦ -deriv (fun u ↦ -Real.log (F u)) (-t))
      (-(deriv (deriv (fun u ↦ -Real.log (F u))) (-x) * (-1))) x :=
    ((hd1_diff (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
  have hd2 := hcomp2.deriv
  linarith

/-- Convexity of `-log (F x)` on `ℝ`. -/
lemma IsRegularLink.convexOn_negLog {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) :
    ConvexOn ℝ Set.univ (fun t ↦ -Real.log (F t)) := by
  have hlog : ContDiff ℝ 2 (fun t ↦ -Real.log (F t)) :=
    (hF.contDiff.log fun t ↦ ne_of_gt (hF.range_open t).1).neg
  exact convexOn_of_deriv2_nonneg convex_univ hlog.continuous.continuousOn
    (hlog.differentiable (by norm_num)).differentiableOn
    hlog.differentiable_deriv_two.differentiableOn
    fun x _ ↦ le_of_lt (hF.negLog_hess_pos x)

/-- Convexity of `-log (1 - F x)` on `ℝ`. -/
lemma IsRegularLink.convexOn_negLog_one_sub {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) :
    ConvexOn ℝ Set.univ (fun t ↦ -Real.log (1 - F t)) := by
  have h1 : (fun t ↦ -Real.log (1 - F t)) = (fun t ↦ -Real.log (F (-t))) := by
    ext t
    have hs := hF.symm t
    have : 1 - F t = F (-t) := by linarith
    rw [this]
  rw [h1]
  exact hF.convexOn_negLog.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)

/-- Standard logistic CDF $F(x) = (1 + e^{-x})^{-1}$ (the Bradley–Terry–Luce link). -/
noncomputable def logisticLink (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

lemma logisticLink_def (x : ℝ) : logisticLink x = (1 + Real.exp (-x))⁻¹ := by rfl

/-- The standard logistic CDF satisfies (A0)–(A2) with $\kappa_1 = 2$ and $\kappa_2 = 100$. -/
theorem isRegularLink_logisticLink : IsRegularLink logisticLink 2 100 := by
  have hpos_den : ∀ x : ℝ, 0 < 1 + Real.exp (-x) := fun x ↦ by positivity
  have hopen : ∀ x : ℝ, 0 < logisticLink x ∧ logisticLink x < 1 := fun x ↦ by
    rw [logisticLink_def]
    refine ⟨inv_pos.mpr (hpos_den x), inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-x)])⟩
  have hsymm : ∀ x : ℝ, logisticLink x = 1 - logisticLink (-x) := fun x ↦ by
    rw [logisticLink_def, logisticLink_def, neg_neg]
    have h1 : 1 + Real.exp (-x) ≠ 0 := ne_of_gt (hpos_den x)
    have h2 : 1 + Real.exp x ≠ 0 := ne_of_gt (by positivity)
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp
    linarith [hexp]
  have hcd : ContDiff ℝ 2 logisticLink := by
    have heq : logisticLink = fun x ↦ (1 + Real.exp (-x))⁻¹ := funext logisticLink_def
    rw [heq]
    exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv fun x ↦
      ne_of_gt (hpos_den x)
  have hderiv : ∀ x : ℝ, deriv logisticLink x = logisticLink x * (1 - logisticLink x) := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (0 + Real.exp (-x) * (-1)) x :=
      (hasDerivAt_const x (1 : ℝ)).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
    have h2 : HasDerivAt (fun t ↦ (1 + Real.exp (-t))⁻¹)
        (-(0 + Real.exp (-x) * (-1)) / (1 + Real.exp (-x)) ^ 2) x :=
      h1.inv (ne_of_gt (hpos_den x))
    have hfun : (fun t ↦ (1 + Real.exp (-t))⁻¹) = logisticLink :=
      funext fun t ↦ (logisticLink_def t).symm
    rw [hfun] at h2
    rw [h2.deriv, logisticLink_def]
    have hd : 1 + Real.exp (-x) ≠ 0 := ne_of_gt (hpos_den x)
    field_simp
    ring
  have hneglog_d1 : deriv (fun t ↦ -Real.log (logisticLink t)) = fun t ↦ logisticLink t - 1 := by
    ext x
    have h1 : HasDerivAt (fun t ↦ -Real.log (logisticLink t))
        (-(deriv logisticLink x / logisticLink x)) x :=
      ((hcd.differentiable (by norm_num) x).hasDerivAt.log (ne_of_gt (hopen x).1)).neg
    rw [h1.deriv, hderiv x]
    have hp : logisticLink x ≠ 0 := ne_of_gt (hopen x).1
    field_simp
    ring
  have hneglog_d2 : ∀ x : ℝ, deriv (deriv (fun t ↦ -Real.log (logisticLink t))) x =
      logisticLink x * (1 - logisticLink x) := fun x ↦ by
    rw [hneglog_d1]
    have h1 : HasDerivAt (fun t ↦ logisticLink t - 1) (deriv logisticLink x - 0) x :=
      (hcd.differentiable (by norm_num) x).hasDerivAt.sub (hasDerivAt_const x (1 : ℝ))
    rw [h1.deriv, sub_zero, hderiv x]
  refine ⟨?_, hopen, hsymm, hcd, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [logisticLink_def, logisticLink_def]
    exact inv_strictAnti₀ (hpos_den y) (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)])
  · intro x
    rw [hderiv x]
    have hp : logisticLink x * (1 - logisticLink x) ≠ 0 :=
      ne_of_gt (mul_pos (hopen x).1 (sub_pos.mpr (hopen x).2))
    rw [div_self hp]
    norm_num
  · intro x
    rw [hneglog_d2 x]
    exact mul_pos (hopen x).1 (sub_pos.mpr (hopen x).2)
  · intro x
    rw [hneglog_d2 x]
    nlinarith [sq_nonneg (logisticLink x - 1 / 2)]
  · intro x hx
    rw [hneglog_d2 x, logisticLink_def]
    have he4 : Real.exp 4 < 56 := by
      have h1e : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hsq : (Real.exp 1) ^ 2 < 2.72 ^ 2 := by nlinarith [Real.exp_pos 1]
      rw [h4]
      nlinarith [sq_nonneg (Real.exp 1)]
    have hprod : (1 + Real.exp (-x))⁻¹ * (1 - (1 + Real.exp (-x))⁻¹) =
        Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by
      have hd : 1 + Real.exp (-x) ≠ 0 := ne_of_gt (hpos_den x)
      field_simp
      ring
    rw [hprod]
    have hsym_eq : Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 =
        Real.exp (-|x|) / (1 + Real.exp (-|x|)) ^ 2 := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_neg hx0, neg_neg]
        have hd1 : 1 + Real.exp (-x) ≠ 0 := ne_of_gt (hpos_den x)
        have hd2 : 1 + Real.exp x ≠ 0 := ne_of_gt (by positivity)
        have hexp : Real.exp (-x) * Real.exp x = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hnum : Real.exp (-x) * (1 + Real.exp x) ^ 2 =
            (1 + Real.exp (-x)) ^ 2 * Real.exp x := by
          calc Real.exp (-x) * (1 + Real.exp x) ^ 2
              = Real.exp (-x) + 2 * (Real.exp (-x) * Real.exp x) +
                  (Real.exp (-x) * Real.exp x) * Real.exp x := by ring
            _ = Real.exp (-x) + 2 + Real.exp x := by rw [hexp]; ring
            _ = Real.exp x + 2 * (Real.exp (-x) * Real.exp x) +
                  Real.exp (-x) * (Real.exp (-x) * Real.exp x) := by rw [hexp]; ring
            _ = (1 + Real.exp (-x)) ^ 2 * Real.exp x := by ring
        rw [div_eq_div_iff (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2)]
        linarith [hnum]
    rw [hsym_eq]
    have hden_le : 1 + Real.exp (-|x|) ≤ 2 := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))]
    have hnum_ge : (Real.exp 4)⁻¹ ≤ Real.exp (-|x|) := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hinv : (56 : ℝ)⁻¹ < (Real.exp 4)⁻¹ := inv_strictAnti₀ (Real.exp_pos 4) he4
    have hden_sq : (1 + Real.exp (-|x|)) ^ 2 ≤ 4 := by nlinarith [Real.exp_pos (-|x|)]
    have hden_pos : 0 < (1 + Real.exp (-|x|)) ^ 2 := by positivity
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) hden_pos]
    have hbound : (56 : ℝ)⁻¹ < Real.exp (-|x|) := lt_of_lt_of_le hinv hnum_ge
    nlinarith [hden_sq, hbound]

/-- Parametric pairwise probability matrix $\rho_{ij} = F(\theta_i - \theta_j)$. -/
def parametricProbMatrix {n : ℕ} (F : ℝ → ℝ) (θ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  F (θ i - θ j)

lemma parametricProbMatrix_def {n : ℕ} (F : ℝ → ℝ) (θ : Fin n → ℝ) (i j : Fin n) :
    parametricProbMatrix F θ i j = F (θ i - θ j) := by rfl

/-- Any regular link function generates a valid pairwise probability matrix. -/
theorem isPairwiseProbMatrix_parametric {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (θ : Fin n → ℝ) :
    IsPairwiseProbMatrix (parametricProbMatrix F θ) := by
  refine ⟨fun i j ↦ le_of_lt (hF.range_open _).1, fun i j ↦ le_of_lt (hF.range_open _).2,
    fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [parametricProbMatrix_def]
    have h := hF.symm (θ i - θ j)
    rw [neg_sub] at h
    linarith
  · simp only [parametricProbMatrix_def, sub_self, hF.apply_zero]

/-- Under a strictly increasing link `F`, average winning probabilities induce the exact same
order as latent parameters `θ`. -/
lemma avgWinProb_parametric_le_iff {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ} (hF : StrictMono F)
    (θ : Fin n → ℝ) (i j : Fin n) :
    avgWinProb (parametricProbMatrix F θ) i ≤ avgWinProb (parametricProbMatrix F θ) j ↔
      θ i ≤ θ j := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [avgWinProb_def, avgWinProb_def, mul_le_mul_iff_right₀ (inv_pos.mpr hn')]
  constructor
  · intro hsum
    by_contra hlt
    push Not at hlt
    have hstrict : ∑ k : Fin n, F (θ j - θ k) < ∑ k : Fin n, F (θ i - θ k) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k _ ↦
        hF (by linarith)
    exact not_lt_of_ge hsum hstrict
  · intro hle
    exact Finset.sum_le_sum fun k _ ↦ hF.monotone (by linarith)

/-- Centered parametric ball $\Theta_0 = \{\theta \in \mathbb{R}^n : \|\theta\|_\infty \le 1,\;
\mathbf{1}^\top \theta = 0\}$. -/
def ParamBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { θ | (∀ i, |θ i| ≤ 1) ∧ ∑ i : Fin n, θ i = 0 }

/-- Uncentered parametric box $\Theta = \{\theta \in \mathbb{R}^n : \|\theta\|_\infty \le 1\}$. -/
def UncenteredParamBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { θ | ∀ i, |θ i| ≤ 1 }

@[simp] lemma mem_paramBall_iff {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ ParamBall n ↔ (∀ i, |θ i| ≤ 1) ∧ ∑ i : Fin n, θ i = 0 := Iff.rfl

@[simp] lemma mem_uncenteredParamBall_iff {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ UncenteredParamBall n ↔ ∀ i, |θ i| ≤ 1 := Iff.rfl

/-! ### Scalar pairwise log-loss and pair difference vectors -/

/-- Single-comparison negative log-likelihood $-\log F(t)$ (if `y = true`) or
$-\log(1 - F(t))$ (if `y = false`). -/
noncomputable def pairLoss (F : ℝ → ℝ) (y : Bool) (t : ℝ) : ℝ :=
  if y then -Real.log (F t) else -Real.log (1 - F t)

lemma pairLoss_def (F : ℝ → ℝ) (y : Bool) (t : ℝ) :
    pairLoss F y t = if y then -Real.log (F t) else -Real.log (1 - F t) := by rfl

/-- `pairLoss F y` is $C^2$ for every regular link `F`. -/
lemma contDiff_pairLoss {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (y : Bool) :
    ContDiff ℝ 2 (pairLoss F y) := by
  have heq : pairLoss F y = fun t ↦ if y then -Real.log (F t) else -Real.log (1 - F t) :=
    funext (pairLoss_def F y)
  rw [heq]
  cases y
  · simpa using ((contDiff_const.sub hF.contDiff).log fun t ↦
      ne_of_gt (sub_pos.mpr (hF.range_open t).2)).neg
  · simpa using (hF.contDiff.log fun t ↦ ne_of_gt (hF.range_open t).1).neg

/-- `pairLoss F y` is convex on `ℝ`. -/
lemma convexOn_pairLoss {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (y : Bool) :
    ConvexOn ℝ Set.univ (pairLoss F y) := by
  have heq : pairLoss F y = fun t ↦ if y then -Real.log (F t) else -Real.log (1 - F t) :=
    funext (pairLoss_def F y)
  rw [heq]
  cases y
  · simpa using hF.convexOn_negLog_one_sub
  · simpa using hF.convexOn_negLog

/-- Exact first derivative of `pairLoss F y`:
$(F(t) - y) \frac{F'(t)}{F(t)(1 - F(t))}$. -/
lemma deriv_pairLoss {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (y : Bool) (t : ℝ) :
    deriv (pairLoss F y) t =
      (F t - if y then 1 else 0) * (deriv F t / (F t * (1 - F t))) := by
  have heq : pairLoss F y = fun s ↦ if y then -Real.log (F s) else -Real.log (1 - F s) :=
    funext (pairLoss_def F y)
  have hdiff : DifferentiableAt ℝ F t := hF.contDiff.differentiable (by norm_num) t
  have hpos1 : F t ≠ 0 := ne_of_gt (hF.range_open t).1
  have hpos2 : 1 - F t ≠ 0 := ne_of_gt (sub_pos.mpr (hF.range_open t).2)
  rw [heq]
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    have h1 : HasDerivAt (fun s ↦ 1 - F s) (0 - deriv F t) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hdiff.hasDerivAt
    have h2 : HasDerivAt (fun s ↦ -Real.log (1 - F s)) (-((0 - deriv F t) / (1 - F t))) t :=
      (h1.log hpos2).neg
    rw [h2.deriv]
    field_simp
    ring
  · simp only [↓reduceIte]
    have h2 : HasDerivAt (fun s ↦ -Real.log (F s)) (-(deriv F t / F t)) t :=
      (hdiff.hasDerivAt.log hpos1).neg
    rw [h2.deriv]
    field_simp
    ring

/-- Uniform first-derivative bound `|deriv (pairLoss F y) t| ≤ κ₁`. -/
lemma abs_deriv_pairLoss_le {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (y : Bool) (t : ℝ) : |deriv (pairLoss F y) t| ≤ κ₁ := by
  rw [deriv_pairLoss hF y t, abs_mul]
  have hscore_nn : 0 ≤ deriv F t / (F t * (1 - F t)) :=
    div_nonneg (hF.deriv_nonneg t)
      (mul_nonneg (le_of_lt (hF.range_open t).1) (sub_nonneg.mpr (le_of_lt (hF.range_open t).2)))
  rw [abs_of_nonneg hscore_nn]
  have hdiff_le : |F t - if y then 1 else 0| ≤ 1 := by
    have h0 := (hF.range_open t).1
    have h1 := (hF.range_open t).2
    cases y <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] <;>
      rw [abs_le] <;> constructor <;> linarith
  calc |F t - if y then 1 else 0| * (deriv F t / (F t * (1 - F t)))
      ≤ 1 * (deriv F t / (F t * (1 - F t))) :=
        mul_le_mul_of_nonneg_right hdiff_le hscore_nn
    _ ≤ κ₁ := by rw [one_mul]; exact le_of_lt (hF.score_lt t)

/-- Second-derivative bounds for `pairLoss F y`. -/
lemma deriv2_pairLoss_bounds {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (y : Bool) (t : ℝ) :
    0 < deriv (deriv (pairLoss F y)) t ∧ deriv (deriv (pairLoss F y)) t < κ₂ := by
  have heq : pairLoss F y = fun s ↦ if y then -Real.log (F s) else -Real.log (1 - F s) :=
    funext (pairLoss_def F y)
  rw [heq]
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, hF.negLog_one_sub_hess]
    exact ⟨hF.negLog_hess_pos (-t), hF.negLog_hess_lt (-t)⟩
  · simp only [↓reduceIte]
    exact ⟨hF.negLog_hess_pos t, hF.negLog_hess_lt t⟩

/-- Local lower curvature bound for `pairLoss F y` when `|t| ≤ 4`. -/
lemma inv_lt_deriv2_pairLoss {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (y : Bool) {t : ℝ} (ht : |t| ≤ 4) :
    1 / κ₂ < deriv (deriv (pairLoss F y)) t := by
  have heq : pairLoss F y = fun s ↦ if y then -Real.log (F s) else -Real.log (1 - F s) :=
    funext (pairLoss_def F y)
  rw [heq]
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, hF.negLog_one_sub_hess]
    exact hF.negLog_hess_gt_on (-t) (by simpa [abs_neg] using ht)
  · simp only [↓reduceIte]
    exact hF.negLog_hess_gt_on t ht

/-- Standard basis difference vector $\mathbf{e}_i - \mathbf{e}_j \in \ell_2(\mathrm{Fin}\,n)$
for an ordered pair $e = (i, j)$. -/
noncomputable def pairDiffVec {n : ℕ} (e : Pair n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.basisFun (Fin n) ℝ e.fst - EuclideanSpace.basisFun (Fin n) ℝ e.snd

lemma pairDiffVec_def {n : ℕ} (e : Pair n) :
    pairDiffVec e =
      EuclideanSpace.basisFun (Fin n) ℝ e.fst - EuclideanSpace.basisFun (Fin n) ℝ e.snd := by rfl

/-- Coordinate value of `pairDiffVec e`. -/
lemma pairDiffVec_apply {n : ℕ} (e : Pair n) (k : Fin n) :
    pairDiffVec e k = (if k = e.fst then 1 else 0) - (if k = e.snd then 1 else 0) := by
  rw [pairDiffVec_def]
  simp [EuclideanSpace.basisFun_apply]

/-- Inner product `⟪pairDiffVec e, θ⟫ = θ e.fst - θ e.snd`. -/
lemma inner_pairDiffVec {n : ℕ} (e : Pair n) (θ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (pairDiffVec e) θ = θ e.fst - θ e.snd := by
  rw [pairDiffVec_def, inner_sub_left, EuclideanSpace.basisFun_inner,
    EuclideanSpace.basisFun_inner]

/-- $\ell_1$ norm of `pairDiffVec e` equals `2`. -/
lemma sum_abs_pairDiffVec {n : ℕ} (e : Pair n) :
    ∑ k : Fin n, |pairDiffVec e k| = 2 := by
  have hne : e.fst ≠ e.snd := e.ne
  calc ∑ k : Fin n, |pairDiffVec e k|
      = ∑ k : Fin n, (if k = e.fst then (1 : ℝ) else if k = e.snd then 1 else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pairDiffVec_apply]
        by_cases h1 : k = e.fst
        · rw [h1]; simp only [↓reduceIte, hne, sub_zero, abs_one]
        · by_cases h2 : k = e.snd
          · rw [h2]; simp only [hne.symm, ↓reduceIte, zero_sub, abs_neg, abs_one]
          · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
    _ = 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.fst)]
        simp only [↓reduceIte]
        have hrest : ∑ k ∈ Finset.univ.erase e.fst,
            (if k = e.fst then (1 : ℝ) else if k = e.snd then 1 else 0) = 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e.snd⟩)]
          have h1 : (if e.snd = e.fst then (1 : ℝ) else if e.snd = e.snd then 1 else 0) = 1 := by
            simp only [hne.symm, ↓reduceIte]
          have h2 : ∑ k ∈ (Finset.univ.erase e.fst).erase e.snd,
              (if k = e.fst then (1 : ℝ) else if k = e.snd then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk2 : k ≠ e.snd := (Finset.mem_erase.mp hk).1
            have hk1 : k ≠ e.fst := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp only [hk1, hk2, ↓reduceIte]
          linarith
        linarith

/-- Squared $\ell_2$ norm of `pairDiffVec e` equals `2`. -/
lemma sum_sq_pairDiffVec {n : ℕ} (e : Pair n) :
    ∑ k : Fin n, (pairDiffVec e k) ^ 2 = 2 := by
  have hne : e.fst ≠ e.snd := e.ne
  calc ∑ k : Fin n, (pairDiffVec e k) ^ 2
      = ∑ k : Fin n, |pairDiffVec e k| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pairDiffVec_apply]
        by_cases h1 : k = e.fst
        · rw [h1]; simp only [↓reduceIte, hne, sub_zero, one_pow, abs_one]
        · by_cases h2 : k = e.snd
          · rw [h2]
            simp only [hne.symm, ↓reduceIte, zero_sub, neg_sq, one_pow, abs_neg, abs_one]
          · simp only [h1, h2, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, abs_zero]
    _ = 2 := sum_abs_pairDiffVec e

/-- Coordinate sum of `pairDiffVec e` equals `0`. -/
lemma sum_pairDiffVec {n : ℕ} (e : Pair n) :
    ∑ k : Fin n, pairDiffVec e k = 0 := by
  simp only [pairDiffVec_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sub_self]

end Papers.arxiv_2507_09388
