/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sarit Khirirat, Peter
   Richtárik, "Smoothed Normalization for Efficient Distributed Private Optimization",
   arXiv:2502.13482 (v1), https://arxiv.org/abs/2502.13482. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2502_13482.Operators

/-!
# Finite-Sum Optimization Problem, Smoothness Assumptions, and DP-SGD Counterexample

Formalizes the distributed finite-sum problem, the smoothness and
lower-bound assumptions, the `DP-SGD` iteration, and the non-convergence counterexample for
unsmoothed ($\alpha = 0$) normalized gradient descent from `arXiv:2502.13482v1`, Section 3.

## Main declarations

* `Papers.arxiv_2502_13482.finiteSumObj`: finite-sum objective
  $f(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$ (Eq. `\label{eqn:problem}`).
* `Papers.arxiv_2502_13482.IsFiniteSumSmoothLowerBounded`,
  `exists_smooth_avg_lt_component_lip`: Assumption 1: $f(x) \ge f^{\inf}$, $L$-smoothness of
  $f$, and $L_i$-smoothness
  of each component $f_i$ expressed via `TauCeti.HasLipschitzGrad`, plus a genuine-carrier witness
  where $L < L_i$.
* `Papers.arxiv_2502_13482.HasBoundedClientGradients`,
  `Papers.arxiv_2502_13482.not_hasBoundedClientGradients_counterexample`: bounded gradient norm
  condition (Eq. `\label{eq:bounded_grad}`) and proof that quadratic objectives over unbounded
  domains violate it (`main.tex:242`).
* `Papers.arxiv_2502_13482.dpSgdStep`, `Papers.arxiv_2502_13482.dpSgdIter`: `DP-SGD` update
  and recursion (Eq. `\label{eqn:DP_biased_GD}`).
* `Papers.arxiv_2502_13482.Ef21DistState`, `Papers.arxiv_2502_13482.ef21DistStep`,
  `Papers.arxiv_2502_13482.ef21DistIter`, `Papers.arxiv_2502_13482.ef21DistIter_g_succ`:
  distributed `EF21` mechanism (Eqs. `\label{eqn:g_i_k_dist_biased_gradient}`).
* `Papers.arxiv_2502_13482.counterexampleComp`, `Papers.arxiv_2502_13482.counterexampleX0`,
  `Papers.arxiv_2502_13482.isFiniteSumSmoothLowerBounded_counterexample`,
  `Papers.arxiv_2502_13482.dpSgdIter_counterexample_eq`,
  `Papers.arxiv_2502_13482.not_tendsto_dpSgdIter_counterexample`: Example 1.

## Source correspondence

* Eq. `\label{eqn:problem}`: `finiteSumObj`.
* Assumption 1: `IsFiniteSumSmoothLowerBounded`,
  `exists_smooth_avg_lt_component_lip`.
* Eq. `\label{eqn:DP_biased_GD}`: `dpSgdStep`, `dpSgdIter`.
* Eq. `\label{eq:bounded_grad}`: `HasBoundedClientGradients`,
  `not_hasBoundedClientGradients_counterexample`.
* Example 1: `counterexampleComp`, `counterexampleX0`,
  `isFiniteSumSmoothLowerBounded_counterexample`, `dpSgdIter_counterexample_eq`,
  `not_tendsto_dpSgdIter_counterexample`.
* Eqs. `\label{eqn:g_i_k_dist_biased_gradient}`–`\label{eqn:x_dist_biased_gradient}`:
  `Ef21DistState`, `ef21DistStep`, `ef21DistIter`, `ef21DistIter_g_succ`.

## Formalization Notes

* Assumption 1 item 2 (`main.tex:216`) states "Let $f_i$ be $L_i$-smooth, i.e.,
  $\|\nabla f_i(x) - \nabla f_i(y)\| \le L \|x - y\|$"; `IsFiniteSumSmoothLowerBounded` uses the
  intended component Lipschitz constant $L_i$ (as required by $L_{\max} = \max_{i \in [1,n]} L_i$
  in Theorems 1 and 2, and separated from $L$ by `exists_smooth_avg_lt_component_lip`).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_13482

/-! ### Finite-sum objective and Assumption 1 -/

section ProblemFormulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Finite-sum objective** (`\label{eqn:problem}`, Eq. (1)):
$f(x) = \frac{1}{n}\sum_{i=1}^n f_i(x)$. -/
noncomputable def finiteSumObj {n : ℕ} (f_i : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f_i i x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Unfolding formula for `finiteSumObj`. -/
lemma finiteSumObj_def {n : ℕ} (f_i : Fin n → E → ℝ) (x : E) :
    finiteSumObj f_i x = (n : ℝ)⁻¹ * ∑ i : Fin n, f_i i x := rfl

/-- **Assumption 1**: for $n \ge 1$, the finite-sum objective
$f(x) = \frac{1}{n}\sum_{i=1}^n f_i(x)$ is bounded below by $f^{\inf} \in \mathbb{R}$ and
$L$-smooth (`TauCeti.HasLipschitzGrad L f (gradient f)`), and each client objective $f_i$ is
$L_i$-smooth (`TauCeti.HasLipschitzGrad (L_i i) (f_i i) (gradient (f_i i))`). -/
def IsFiniteSumSmoothLowerBounded {n : ℕ} (f_i : Fin n → E → ℝ) (f_inf L : ℝ)
    (L_i : Fin n → ℝ) : Prop :=
  0 < n ∧
    (∀ x : E, f_inf ≤ finiteSumObj f_i x) ∧
    TauCeti.HasLipschitzGrad L (finiteSumObj f_i) (gradient (finiteSumObj f_i)) ∧
    ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f_i i) (gradient (f_i i))

/-- Unfolding formula for `IsFiniteSumSmoothLowerBounded`. -/
lemma isFiniteSumSmoothLowerBounded_def {n : ℕ} (f_i : Fin n → E → ℝ) (f_inf L : ℝ)
    (L_i : Fin n → ℝ) :
    IsFiniteSumSmoothLowerBounded f_i f_inf L L_i =
      (0 < n ∧
        (∀ x : E, f_inf ≤ finiteSumObj f_i x) ∧
        TauCeti.HasLipschitzGrad L (finiteSumObj f_i) (gradient (finiteSumObj f_i)) ∧
        ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f_i i) (gradient (f_i i))) := rfl

/-- Characterization of `IsFiniteSumSmoothLowerBounded`. -/
@[simp, grind =]
lemma isFiniteSumSmoothLowerBounded_iff {n : ℕ} {f_i : Fin n → E → ℝ} {f_inf L : ℝ}
    {L_i : Fin n → ℝ} :
    IsFiniteSumSmoothLowerBounded f_i f_inf L L_i ↔
      0 < n ∧
        (∀ x : E, f_inf ≤ finiteSumObj f_i x) ∧
        TauCeti.HasLipschitzGrad L (finiteSumObj f_i) (gradient (finiteSumObj f_i)) ∧
        ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f_i i) (gradient (f_i i)) := Iff.rfl

/-- Under Assumption 1, the gradient of the finite-sum objective equals the average of the
component gradients: $\nabla f(x) = \frac{1}{n}\sum_{i=1}^n \nabla f_i(x)$. -/
theorem IsFiniteSumSmoothLowerBounded.gradient_finiteSumObj {n : ℕ} {f_i : Fin n → E → ℝ}
    {f_inf L : ℝ} {L_i : Fin n → ℝ}
    (h : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i) (x : E) :
    gradient (finiteSumObj f_i) x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f_i i) x :=
  PaperLib.Optimization.gradient_avg f_i fun i ↦
    PaperLib.Optimization.HasLipschitzGrad.differentiable (h.2.2.2 i) x

end ProblemFormulation

/-! ### DP-SGD recursion (Eq. (2)) -/

section DPSGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **One step of `DP-SGD`** (`\label{eqn:DP_biased_GD}`, Eq. (2)):
$x^{k+1} = x^k - \gamma \left(\frac{1}{|B|} \sum_{i \in B} \Psi(\nabla f_i(x^k)) + z^k\right)$. -/
noncomputable def dpSgdStep {n : ℕ} (Ψ : E → E) (γ : ℝ) (f_i : Fin n → E → ℝ)
    (B : Finset (Fin n)) (z x : E) : E :=
  x - γ • ((B.card : ℝ)⁻¹ • ∑ i ∈ B, Ψ (gradient (f_i i) x) + z)

/-- Unfolding formula for `dpSgdStep`. -/
lemma dpSgdStep_def {n : ℕ} (Ψ : E → E) (γ : ℝ) (f_i : Fin n → E → ℝ)
    (B : Finset (Fin n)) (z x : E) :
    dpSgdStep Ψ γ f_i B z x =
      x - γ • ((B.card : ℝ)⁻¹ • ∑ i ∈ B, Ψ (gradient (f_i i) x) + z) := rfl

/-- **`DP-SGD` iterate sequence** (`\label{eqn:DP_biased_GD}`, Eq. (2)):
iterates `dpSgdStep` starting from $x^0 \in E$ with mini-batches $B^k$ and noise $z^k$. -/
noncomputable def dpSgdIter {n : ℕ} (Ψ : E → E) (γ : ℝ) (f_i : Fin n → E → ℝ)
    (B : ℕ → Finset (Fin n)) (z : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => dpSgdStep Ψ γ f_i (B k) (z k) (dpSgdIter Ψ γ f_i B z x₀ k)

/-- Base case evaluation of `dpSgdIter`. -/
@[simp]
lemma dpSgdIter_zero {n : ℕ} (Ψ : E → E) (γ : ℝ) (f_i : Fin n → E → ℝ)
    (B : ℕ → Finset (Fin n)) (z : ℕ → E) (x₀ : E) :
    dpSgdIter Ψ γ f_i B z x₀ 0 = x₀ := rfl

/-- Recursive step evaluation of `dpSgdIter`. -/
@[simp]
lemma dpSgdIter_succ {n : ℕ} (Ψ : E → E) (γ : ℝ) (f_i : Fin n → E → ℝ)
    (B : ℕ → Finset (Fin n)) (z : ℕ → E) (x₀ : E) (k : ℕ) :
    dpSgdIter Ψ γ f_i B z x₀ (k + 1) =
      dpSgdStep Ψ γ f_i (B k) (z k) (dpSgdIter Ψ γ f_i B z x₀ k) := rfl

end DPSGD

/-! ### Example 1: Non-convergence of unsmoothed ($\alpha = 0$) normalized gradient descent -/

section Counterexample

/-- Component losses of Example 1 (`\label{ex:counter}`, `main.tex:289`):
$f_1(x) = \frac{1}{2}(x - 3)^2$ and $f_2(x) = \frac{1}{2}(x + 3)^2$ on $\mathbb{R}^1$. -/
noncomputable def counterexampleComp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (x 0 - if i = 0 then (3 : ℝ) else (-3 : ℝ)) ^ 2

/-- Initial point $x^0 = 2$ of Example 1. -/
noncomputable def counterexampleX0 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)

/-- Global minimizer $x^\star = 0$ of Example 1. -/
noncomputable def counterexampleXStar : EuclideanSpace ℝ (Fin 1) := 0

private lemma hasFDerivAt_counterexampleComp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (counterexampleComp i)
      (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦
        x 0 - if i = 0 then (3 : ℝ) else (-3 : ℝ))) x := by
  let c : ℝ := if i = 0 then (3 : ℝ) else (-3 : ℝ)
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - c)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sub_const c
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2)
      ((2 * (x 0 - c)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x := by
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) * (y 0 - c))
        ((x 0 - c) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap +
          (x 0 - c) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x :=
      hcoord.mul hcoord
    simpa [sq, two_mul, add_smul] using hmul
  have hhalf : HasFDerivAt (counterexampleComp i)
      ((1 / 2 : ℝ) •
        ((2 * (x 0 - c)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap)) x :=
    hsq.const_smul (1 / 2 : ℝ)
  refine hhalf.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, smul_eq_mul]
  ring

private lemma gradient_counterexampleComp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (counterexampleComp i) x =
      WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 - if i = 0 then (3 : ℝ) else (-3 : ℝ) :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_counterexampleComp i x).congr_fderiv (by ext v; simp))).gradient

private lemma hasLipschitzGrad_counterexampleComp (i : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (counterexampleComp i) (gradient (counterexampleComp i)) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_counterexampleComp]
    exact hasFDerivAt_counterexampleComp i x
  · rw [gradient_counterexampleComp, gradient_counterexampleComp, EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]

/-- **Assumption 1 holds for Example 1**:
$f(x) = \frac{1}{2}(f_1(x) + f_2(x)) = \frac{1}{2}(x^2 + 9)$ satisfies
`IsFiniteSumSmoothLowerBounded counterexampleComp 0 1 (fun _ ↦ 1)`, attains its global minimum at
$x^\star = 0$ with $\nabla f(0) = 0$, and has non-stationary gradient $\|\nabla f(x^0)\| = 2$ at
$x^0 = 2$. -/
theorem isFiniteSumSmoothLowerBounded_counterexample :
    IsFiniteSumSmoothLowerBounded counterexampleComp 0 1 (fun _ ↦ 1) ∧
      IsMinOn (finiteSumObj counterexampleComp) Set.univ counterexampleXStar ∧
      gradient (finiteSumObj counterexampleComp) counterexampleXStar = 0 ∧
      ‖gradient (finiteSumObj counterexampleComp) counterexampleX0‖ = 2 := by
  have hobj : ∀ x : EuclideanSpace ℝ (Fin 1),
      finiteSumObj counterexampleComp x = (1 / 2 : ℝ) * (x 0 ^ 2 + 9) := fun x ↦ by
    rw [finiteSumObj_def, Fin.sum_univ_two]
    simp only [counterexampleComp, ↓reduceIte, one_ne_zero, Nat.cast_ofNat]
    ring
  have hsmooth : TauCeti.HasLipschitzGrad 1 (finiteSumObj counterexampleComp)
      (gradient (finiteSumObj counterexampleComp)) :=
    PaperLib.Optimization.hasLipschitzGrad_avg zero_le_one hasLipschitzGrad_counterexampleComp
  have hlow : ∀ x : EuclideanSpace ℝ (Fin 1), (0 : ℝ) ≤ finiteSumObj counterexampleComp x := by
    intro x
    rw [hobj x]
    positivity
  have hmin : IsMinOn (finiteSumObj counterexampleComp) Set.univ counterexampleXStar := by
    intro x _
    dsimp only [Set.mem_ofPred_eq]
    rw [hobj x, hobj counterexampleXStar]
    simp only [counterexampleXStar, PiLp.zero_apply]
    nlinarith [sq_nonneg (x 0)]
  have hgrad0 : gradient (finiteSumObj counterexampleComp) counterexampleXStar = 0 :=
    hsmooth.grad_eq_zero_of_isMin hmin
  have hgrad_x0 : ‖gradient (finiteSumObj counterexampleComp) counterexampleX0‖ = 2 := by
    have hgrad_avg : gradient (finiteSumObj counterexampleComp) counterexampleX0 =
        (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradient (counterexampleComp i) counterexampleX0 :=
      PaperLib.Optimization.gradient_avg counterexampleComp fun i ↦
        PaperLib.Optimization.HasLipschitzGrad.differentiable
          (hasLipschitzGrad_counterexampleComp i) counterexampleX0
    rw [hgrad_avg, Fin.sum_univ_two, gradient_counterexampleComp, gradient_counterexampleComp,
      EuclideanSpace.norm_eq]
    simp only [Fin.isValue, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      counterexampleX0, ↓reduceIte, one_ne_zero, Real.norm_eq_abs]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  exact ⟨⟨by norm_num, hlow, hsmooth, hasLipschitzGrad_counterexampleComp⟩, hmin, hgrad0, hgrad_x0⟩

/-- **Example 1 (`\label{ex:counter}`, stationary trap)**: with $\alpha = 0$, full batch
$B^k = \{0, 1\}$, and zero DP noise $z^k = 0$, the smoothed-normalized gradients at $x^0 = 2$
cancel exactly: $\mathrm{Norm}_0(\nabla f_1(x^0)) + \mathrm{Norm}_0(\nabla f_2(x^0)) = 0$.
Hence $x^k = x^0$ for every $k \in \mathbb{N}$ and every stepsize $\gamma \in \mathbb{R}$. -/
theorem dpSgdIter_counterexample_eq (γ : ℝ) (k : ℕ) :
    dpSgdIter (smoothedNorm 0) γ counterexampleComp (fun _ ↦ Finset.univ)
      (fun _ ↦ 0) counterexampleX0 k = counterexampleX0 := by
  have hstep : dpSgdStep (smoothedNorm 0) γ counterexampleComp Finset.univ 0 counterexampleX0 =
      counterexampleX0 := by
    rw [dpSgdStep_def, Fin.sum_univ_two, gradient_counterexampleComp, gradient_counterexampleComp]
    have h0 :
        (WithLp.toLp 2 fun _ : Fin 1 ↦
          counterexampleX0 0 - if (0 : Fin 2) = 0 then 3 else -3) =
        WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ) := by
      ext i; fin_cases i; simp [counterexampleX0]; norm_num
    have h1 :
        (WithLp.toLp 2 fun _ : Fin 1 ↦
          counterexampleX0 0 - if (1 : Fin 2) = 0 then 3 else -3) =
        WithLp.toLp 2 fun _ : Fin 1 ↦ (5 : ℝ) := by
      ext i; fin_cases i; simp [counterexampleX0]; norm_num
    rw [h0, h1]
    have hn0 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp
    have hn1 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ (5 : ℝ))‖ = 5 := by
      rw [EuclideanSpace.norm_eq]; simp
    have hsum : smoothedNorm 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) +
        smoothedNorm 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ (5 : ℝ)) = 0 := by
      ext i
      fin_cases i
      simp [smoothedNorm_def, hn0, hn1]
    rw [hsum, smul_zero, add_zero, smul_zero, sub_zero]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dpSgdIter_succ, ih, hstep]

/-- **Example 1 (`\label{ex:counter}`, failure of convergence)**: for every stepsize
$\gamma \in \mathbb{R}$, the iterates of `DP-SGD` with unsmoothed normalization ($\alpha = 0$)
and zero noise on Example 1 never converge to the global minimizer $x^\star = 0$. -/
theorem not_tendsto_dpSgdIter_counterexample (γ : ℝ) :
    ¬ Tendsto
        (dpSgdIter (smoothedNorm 0) γ counterexampleComp (fun _ ↦ Finset.univ)
          (fun _ ↦ 0) counterexampleX0)
        atTop (nhds counterexampleXStar) := by
  intro ht
  have hconst : Tendsto
      (fun _ : ℕ ↦ counterexampleX0) atTop (nhds counterexampleXStar) :=
    ht.congr (fun k ↦ dpSgdIter_counterexample_eq γ k)
  have heq : counterexampleX0 = counterexampleXStar := tendsto_const_nhds_iff.mp hconst
  have h0 : counterexampleX0 0 = counterexampleXStar 0 := congrArg (fun x ↦ x 0) heq
  simp [counterexampleX0, counterexampleXStar] at h0

/-- **Bounded client gradient norm condition (`\label{eq:bounded_grad}`, Eq. (4), `main.tex:238`)**:
$\|\nabla f_i(x)\| \le \Phi$ for all $i \in [1, n]$ and $x \in E$. -/
def HasBoundedClientGradients {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (f_i : Fin n → E → ℝ) (Φ : ℝ) : Prop :=
  ∀ (i : Fin n) (x : E), ‖gradient (f_i i) x‖ ≤ Φ

lemma hasBoundedClientGradients_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (f_i : Fin n → E → ℝ) (Φ : ℝ) :
    HasBoundedClientGradients f_i Φ = ∀ (i : Fin n) (x : E), ‖gradient (f_i i) x‖ ≤ Φ := rfl

@[simp, grind =]
lemma hasBoundedClientGradients_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {f_i : Fin n → E → ℝ} {Φ : ℝ} :
    HasBoundedClientGradients f_i Φ ↔ ∀ (i : Fin n) (x : E), ‖gradient (f_i i) x‖ ≤ Φ := Iff.rfl

/-- **Quadratic losses violate bounded gradient norms (`main.tex:242`)**:
for every finite bound $\Phi \in \mathbb{R}$, Example 1's smooth quadratic objective violates
`HasBoundedClientGradients counterexampleComp Φ`. -/
theorem not_hasBoundedClientGradients_counterexample (Φ : ℝ) :
    ¬ HasBoundedClientGradients counterexampleComp Φ := by
  intro hB
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ max Φ 0 + 4
  have hx := hB 0 x
  rw [gradient_counterexampleComp, EuclideanSpace.norm_eq] at hx
  simp only [Fin.isValue, ↓reduceIte, Real.norm_eq_abs, sq_abs, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq_eq_abs, x] at hx
  have hpos : 0 < max Φ 0 + 1 := by positivity
  have habs : |max Φ 0 + 4 - 3| = max Φ 0 + 1 := by
    rw [show max Φ 0 + 4 - 3 = max Φ 0 + 1 by ring, abs_of_pos hpos]
  rw [habs] at hx
  linarith [le_max_left Φ 0]

/-- **Witness separating global $L$-smoothness from component $L_i$-smoothness (`main.tex:216`)**:
on $n = 2, d = 1$ with $f_0(x) = x^2$ and $f_1(x) = 0$, the average objective
$f(x) = \frac{1}{2} x^2$ is $1$-smooth (`L = 1`) and bounded below by $0$, while $f_0$ is
$2$-smooth (`L_0 = 2`) and fails $1$-smoothness ($\|\nabla f_0(1) - \nabla f_0(0)\| = 2 > 1$). -/
theorem exists_smooth_avg_lt_component_lip :
    let f_i : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ if i = 0 then (x 0) ^ 2 else 0
    IsFiniteSumSmoothLowerBounded f_i 0 1 (fun i ↦ if i = 0 then 2 else 0) ∧
      ¬ TauCeti.HasLipschitzGrad 1 (f_i 0) (gradient (f_i 0)) := by
  intro f_i
  have hf0_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (f_i 0) (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * x 0)) x := by
    intro x
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * y 0)
        (x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap +
          x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x :=
      hcoord.mul hcoord
    have hsq : HasFDerivAt (f_i 0)
        ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x := by
      simpa [f_i, sq, two_mul, add_smul] using hmul
    refine hsq.congr_fderiv ?_
    ext v
    simp [PiLp.inner_apply, smul_eq_mul]
    ring
  have hf0_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient (f_i 0) x = WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * x 0 := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((hf0_fderiv x).congr_fderiv (by ext v; simp))).gradient
  have hf0_lip : TauCeti.HasLipschitzGrad 2 (f_i 0) (gradient (f_i 0)) := by
    refine ⟨zero_le_two, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf0_grad]; exact hf0_fderiv x
    · rw [hf0_grad, hf0_grad, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp only [Fin.isValue, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
      rw [show 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0) by ring, abs_mul, abs_of_nonneg zero_le_two]
  have hf1_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (f_i 1) (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 1))) x := fun x ↦ by
    have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x := hasFDerivAt_const 0 x
    have hc' : HasFDerivAt (f_i 1) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x := by
      simpa [f_i] using hc
    exact hc'.congr_fderiv (by ext v; simp)
  have hf1_grad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient (f_i 1) x = 0 := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((hf1_fderiv x).congr_fderiv (by ext v; simp))).gradient
  have hf1_lip : TauCeti.HasLipschitzGrad 0 (f_i 1) (gradient (f_i 1)) := by
    refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf1_grad]; exact hf1_fderiv x
    · simp [hf1_grad]
  have havg_eq : finiteSumObj f_i =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2 := by
    ext x
    rw [finiteSumObj_def, Fin.sum_univ_two]
    simp [f_i]
  have havg_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (finiteSumObj f_i)
        (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ x 0)) x := fun x ↦ by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * f_i 0 y)
        ((1 / 2 : ℝ) • innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * x 0)) x :=
      (hf0_fderiv x).const_mul (1 / 2 : ℝ)
    have hfun : finiteSumObj f_i = fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * f_i 0 y := by
      ext y; rw [havg_eq]; simp [f_i]
    rw [← hfun] at h
    refine h.congr_fderiv ?_
    ext v
    simp [PiLp.inner_apply]
    ring
  have havg_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient (finiteSumObj f_i) x = WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((havg_fderiv x).congr_fderiv (by ext v; simp))).gradient
  have havg_lip : TauCeti.HasLipschitzGrad 1 (finiteSumObj f_i)
      (gradient (finiteSumObj f_i)) := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [havg_grad]; exact havg_fderiv x
    · rw [havg_grad, havg_grad, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs]
  refine ⟨⟨zero_lt_two, fun x ↦ by rw [havg_eq]; positivity, havg_lip, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · simpa using hf0_lip
    · simpa using hf1_lip
  · intro h1
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    have hlip := h1.lipschitz x₁ 0
    rw [hf0_grad, hf0_grad, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at hlip
    simp [x₁] at hlip

end Counterexample

/-! ### Distributed `EF21` mechanism (Section 3.5, Eqs. (9)–(11)) -/

section DistributedEF21

/-- **State of the distributed `EF21` mechanism** (`main.tex:340-350`):
holds model iterate $x^k$ and client error-feedback vectors $(g_i^k)_{i \in [1,n]}$. -/
@[ext]
structure Ef21DistState (n : ℕ) (E : Type*) where
  /-- Current model iterate $x^k$. -/
  x : E
  /-- Local client error-feedback vectors $g_i^k$. -/
  g_i : Fin n → E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **One iteration of distributed `EF21`** (Eqs. `\label{eqn:g_i_k_dist_biased_gradient}` and
`\label{eqn:x_dist_biased_gradient}`, `main.tex:340-350`):
updates $g_i^{k+1} = g_i^k + \beta\,\Psi(\nabla f_i(x^k) - g_i^k)$ and
$x^{k+1} = x^k - \gamma g^{k+1}$ where $g^{k+1} = \frac{1}{n}\sum_{i=1}^n g_i^{k+1}$. -/
noncomputable def ef21DistStep {n : ℕ} (Ψ : E → E) (β γ : ℝ) (f_i : Fin n → E → ℝ)
    (st : Ef21DistState n E) : Ef21DistState n E :=
  let gNext : Fin n → E := fun i ↦ st.g_i i + β • Ψ (gradient (f_i i) st.x - st.g_i i)
  let gAvgNext : E := (n : ℝ)⁻¹ • ∑ i : Fin n, gNext i
  { x := st.x - γ • gAvgNext
    g_i := gNext }

@[simp]
lemma ef21DistStep_x {n : ℕ} (Ψ : E → E) (β γ : ℝ) (f_i : Fin n → E → ℝ)
    (st : Ef21DistState n E) :
    (ef21DistStep Ψ β γ f_i st).x =
      st.x - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (st.g_i i + β • Ψ (gradient (f_i i) st.x - st.g_i i))) := rfl

@[simp]
lemma ef21DistStep_g_i {n : ℕ} (Ψ : E → E) (β γ : ℝ) (f_i : Fin n → E → ℝ)
    (st : Ef21DistState n E) (i : Fin n) :
    (ef21DistStep Ψ β γ f_i st).g_i i =
      st.g_i i + β • Ψ (gradient (f_i i) st.x - st.g_i i) := rfl

/-- **Distributed `EF21` iterate sequence** (`main.tex:340-350`) from $(x^0, g^0)$. -/
noncomputable def ef21DistIter {n : ℕ} (Ψ : E → E) (β γ : ℝ) (f_i : Fin n → E → ℝ)
    (x₀ : E) (g₀ : Fin n → E) : ℕ → Ef21DistState n E
  | 0 => ⟨x₀, g₀⟩
  | k + 1 => ef21DistStep Ψ β γ f_i (ef21DistIter Ψ β γ f_i x₀ g₀ k)

@[simp]
lemma ef21DistIter_zero {n : ℕ} (Ψ : E → E) (β γ : ℝ) (f_i : Fin n → E → ℝ)
    (x₀ : E) (g₀ : Fin n → E) :
    ef21DistIter Ψ β γ f_i x₀ g₀ 0 = ⟨x₀, g₀⟩ := rfl

@[simp]
lemma ef21DistIter_succ {n : ℕ} (Ψ : E → E) (β γ : ℝ) (f_i : Fin n → E → ℝ)
    (x₀ : E) (g₀ : Fin n → E) (k : ℕ) :
    ef21DistIter Ψ β γ f_i x₀ g₀ (k + 1) =
      ef21DistStep Ψ β γ f_i (ef21DistIter Ψ β γ f_i x₀ g₀ k) := rfl

/-- **Server aggregate recursion (`\label{eqn:g_k_dist_biased_gradient}`, Eq. (10),
`main.tex:345`)**: the global estimator $g^k := \frac{1}{n}\sum_{i=1}^n g_i^k$ satisfies
$g^{k+1} = g^k + \frac{\beta}{n}\sum_{i=1}^n \Psi(\nabla f_i(x^k) - g_i^k)$. -/
theorem ef21DistIter_g_succ {n : ℕ} (Ψ : E → E) (β γ : ℝ) (f_i : Fin n → E → ℝ)
    (x₀ : E) (g₀ : Fin n → E) (k : ℕ) :
    let stk := ef21DistIter Ψ β γ f_i x₀ g₀ k
    let stk1 := ef21DistIter Ψ β γ f_i x₀ g₀ (k + 1)
    (n : ℝ)⁻¹ • ∑ i : Fin n, stk1.g_i i =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, stk.g_i i) +
        (β / (n : ℝ)) • ∑ i : Fin n, Ψ (gradient (f_i i) stk.x - stk.g_i i) := by
  intro stk stk1
  simp only [stk1, ef21DistIter_succ, ef21DistStep, stk, Finset.sum_add_distrib, smul_add,
    ← Finset.smul_sum, smul_smul, div_eq_inv_mul]

end DistributedEF21

end Papers.arxiv_2502_13482
