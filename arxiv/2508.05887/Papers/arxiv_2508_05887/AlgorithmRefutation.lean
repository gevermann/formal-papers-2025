module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Nicola Bastianello,
   Themistoklis Charalambous, Karl H. Johansson, "Distributed Optimization and Learning for
   Automated Stepsize Selection with Finite Time Coordination", arXiv:2508.05887 (v1),
   https://arxiv.org/abs/2508.05887, DOI: https://doi.org/10.1109/CDC57313.2025.11312517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05887.Convergence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Verbatim Algorithm 1 (DLAS-R-FTC) Execution and Refutation of Theorem 1

This module formalizes the complete iterative execution of Algorithm 1 (DLAS-R-FTC, lines 539–576
of `arXiv:2508.05887v1`) using exact FTERC coordination (`ftercRatio (outDegreeWeightMatrix D)`),
establishes joint non-vacuity of Operational Assumptions 1–4 on an unbalanced 3-node strongly
connected digraph, and proves two independent refutations of the compiled statement of Theorem 1
(lines 655–662, Equation (13)) strictly under standard Lean axioms:

1. **Verbatim Algorithm 1 Execution**:
   With the exact paper parameters $\eta_i^{[0]} = 10^{-10}$ (`dlasInitEta`), $\kappa = 0.4$
   (`dlasKappa`), $\theta_i^{[0]} = +\infty$ (`⊤ : WithTop ℝ`), $\lambda_i^{[0]} = \eta_i^{[0]}$,
   and arbitrary $\alpha > 0$, we define the recursive trajectory (`dlasX`, `dlasL`, `dlasLTilde`,
   `dlasEta`, `dlasLambda`, `dlasTheta`) implementing steps 1–14 of Algorithm 1 verbatim.
2. **Refutation of Theorem 1 via Stepsize Blowup and Divergence
   (`theorem_convergence_Alg1_refuted_divergence`)**:
   For **every** $\alpha > 0$, on the 3-node unbalanced loopless strongly connected digraph
   `unbalancedThreeNodeDigraph` ($N = 3$, $n' = 3$), there exist finite-sum quadratic local cost
   functions (Equation (9)) satisfying Assumption 2 ($0 < \mu < L$) and noiseless exact gradients
   satisfying Assumption 3 ($\sigma = 0$) such that Algorithm 1 executes with strictly nonzero
   denominators at every iteration $k \ge 1$, violates $\zeta^{[k]} \in (0, 1)$ for every $k \ge 1$
   and every valid global smoothness constant $L$ of $F$, violates Theorem 1 Equation (13) for
   every sequence $\zeta^{[t]} \in (0, 1)$, and diverges exponentially
   ($\|\mathbf{x}^{[k+1]} - \mathbf{x}^*\| \ge 3 \|\mathbf{x}^{[k]} - \mathbf{x}^*\| \to \infty$).
   The root cause is structural: Algorithm 1 coordinates local stepsizes $\eta_i^{[k]} \approx
   \alpha / L_i$ by arithmetic mean $\frac{1}{N}\sum_i \eta_i^{[k]}$, which can exceed
   $2 / L_{\mathrm{global}}$ by an arbitrarily large factor when local smoothness constants $L_i$
   differ across nodes.
3. **Refutation of Theorem 1 Equation (13) at $k = 0$ under Per-Node Assumption 3
   (`theorem_convergence_Alg1_refuted_noise_bound_at_zero`)**:
   Even at $k = 0$—before the adaptive stepsize rule executes, with deterministic
   $\lambda^{[0]} = 10^{-10}$ and strict $\zeta^{[0]} \in (0, 1)$—on `unbalancedThreeNodeDigraph`
   with finite-sum quadratic local costs ($m_i = 4$ samples per node), Assumption 2
   ($0 < \mu = 1 < L = 2 \le \sum_i L_i = 4$), unique consensus minimizer $\mathbf{x}^* = 0$, and
   **independent**, unbiased, single-sample per-node stochastic gradients satisfying Assumption 3
   with $\sigma = 1$, Equation (13) fails strictly at $k = 0$:
   $\mathbb{E}[\|\mathbf{x}^{[1]} - \mathbf{x}^*\|] = \frac{15}{8\sqrt{3}} \cdot 10^{-10} >
   10^{-10} = \zeta^{[0]} \mathbb{E}[\|\mathbf{x}^{[0]} - \mathbf{x}^*\|] + \sigma \lambda^{[0]}$.
4. **Standing-Hypothesis Non-Vacuity (`standing_assumptions_nonvacuity`)**:
   Jointly inhabits Assumptions 1–4, finite-sum local costs Equation (9), Proposition 1, Lemma 1,
   Algorithm 2 FTERC, unique consensus minimizer $\mathbf{x}^* \in C$, and $\zeta^{[0]} \in (0, 1)$
   on `unbalancedThreeNodeDigraph`.

## Main declarations

- `Papers.«arxiv-2508.05887».dlasInitEta`,
  `Papers.«arxiv-2508.05887».dlasKappa`,
  `Papers.«arxiv-2508.05887».dlasAdaptiveEta`,
  `Papers.«arxiv-2508.05887».dlasX`,
  `Papers.«arxiv-2508.05887».dlasL`,
  `Papers.«arxiv-2508.05887».dlasLTilde`,
  `Papers.«arxiv-2508.05887».dlasEta`,
  `Papers.«arxiv-2508.05887».dlasLambda`,
  `Papers.«arxiv-2508.05887».dlasTheta`
- `Papers.«arxiv-2508.05887».fourPointNoise`,
  `Papers.«arxiv-2508.05887».theorem_convergence_Alg1_refuted_divergence`,
  `Papers.«arxiv-2508.05887».theorem_convergence_Alg1_refuted_noise_bound_at_zero`,
  `Papers.«arxiv-2508.05887».standing_assumptions_nonvacuity`

## Source correspondence

- `main_old7_UPLOAD_Arxiv.tex` (`arXiv:2508.05887v1`):
  - Section V.A, Algorithm 1 (lines 539–576): `dlasInitEta`, `dlasKappa`, `dlasAdaptiveEta`,
    `dlasX`, `dlasL`, `dlasLTilde`, `dlasEta`, `dlasLambda`, `dlasTheta`.
  - Section V.B, Theorem 1 (lines 655–662, Equation (13)): refuted by
    `theorem_convergence_Alg1_refuted_divergence` and
    `theorem_convergence_Alg1_refuted_noise_bound_at_zero`.
  - Section IV, Operational Assumptions 1–4 (lines 481–501): joint non-vacuity proved in
    `standing_assumptions_nonvacuity`.

## Formalization notes

See `Papers/arxiv-2508.05887/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for the refutation of Theorem 1 and omission of downstream Remark 2.
-/

public section

namespace Papers.arxiv_2508_05887

open Filter Finset Matrix MeasureTheory Set TauCeti
open scoped ENNReal InnerProductSpace

/-! ### 1. Verbatim Iterative Execution of Algorithm 1 (DLAS-R-FTC) -/

section Algorithm1Execution

/-- Initial stepsize $\eta_i^{[0]} = 10^{-10}$ specified in Algorithm 1 line 543. -/
noncomputable def dlasInitEta : ℝ := (10 : ℝ)⁻¹ ^ 10

/-- Definitional unfolding of `dlasInitEta`. -/
lemma dlasInitEta_def : dlasInitEta = (10 : ℝ)⁻¹ ^ 10 := by
  simp only [dlasInitEta]

/-- `dlasInitEta` is strictly positive. -/
theorem dlasInitEta_pos : 0 < dlasInitEta := by
  rw [dlasInitEta_def]
  positivity

/-- Exponential moving average filter weight $\kappa = 0.4$ specified in Algorithm 1 line 543. -/
noncomputable def dlasKappa : ℝ := (2 : ℝ) / 5

/-- Definitional unfolding of `dlasKappa`. -/
lemma dlasKappa_def : dlasKappa = (2 : ℝ) / 5 := by
  simp only [dlasKappa]

/-- Algorithm 1 step 10 adaptive stepsize update (line 559) supporting $\theta_i^{[0]} = +\infty$
(`⊤ : WithTop ℝ`), where $\min(\sqrt{1 + \infty}\,\eta_i^{[0]}, \alpha / \widetilde{L}_i^{[1]}) =
\alpha / \widetilde{L}_i^{[1]}$. -/
noncomputable def dlasAdaptiveEta (α : ℝ) (θ_prev : WithTop ℝ) (η_prev L_tilde : ℝ) : ℝ :=
  match θ_prev with
  | ⊤ => α / L_tilde
  | (t : ℝ) => localAdaptiveStepsize α t η_prev L_tilde

/-- At $\theta_{\mathrm{prev}} = +\infty$ (`⊤`), `dlasAdaptiveEta` equals $\alpha / \widetilde{L}$.
-/
@[simp] theorem dlasAdaptiveEta_top (α η_prev L_tilde : ℝ) :
    dlasAdaptiveEta α ⊤ η_prev L_tilde = α / L_tilde := by
  simp only [dlasAdaptiveEta]

/-- At finite $\theta_{\mathrm{prev}} = t$, `dlasAdaptiveEta` equals `localAdaptiveStepsize`. -/
@[simp] theorem dlasAdaptiveEta_coe (α t η_prev L_tilde : ℝ) :
    dlasAdaptiveEta α (t : WithTop ℝ) η_prev L_tilde =
      localAdaptiveStepsize α t η_prev L_tilde := by
  simp only [dlasAdaptiveEta]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Private tuple storing `(x^[k], x^[k+1], η^[k], λ^[k], L̃^[k], θ^[k])` after iteration `k` of
Algorithm 1 on scalar node states `V → ℝ`, using exact FTERC coordination (`ftercRatio`) at
steps 4, 11, and 13. -/
private noncomputable def dlasRec (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) :
    ℕ → (PiLp 2 fun _ : V ↦ ℝ) × (PiLp 2 fun _ : V ↦ ℝ) × (V → ℝ) × (V → ℝ) × (V → ℝ) ×
        (V → WithTop ℝ)
  | 0 =>
    let η0 : V → ℝ := fun _ ↦ dlasInitEta
    let lam0 : V → ℝ := η0
    let xHalf0 : V → ℝ := fun i ↦ localStochGradStep (x0 i) (lam0 i) (gHat 0 i (x0 i))
    let x1 : PiLp 2 fun _ : V ↦ ℝ := WithLp.toLp 2 fun i ↦ ftercRatio P xHalf0 i
    let Ltilde0 : V → ℝ := fun _ ↦ 0
    let θ0 : V → WithTop ℝ := fun _ ↦ ⊤
    (x0, x1, η0, lam0, Ltilde0, θ0)
  | k + 1 =>
    let prev := dlasRec P α x0 gHat k
    let xPrev := prev.1
    let xCurr := prev.2.1
    let ηPrev := prev.2.2.1
    let LtildePrev := prev.2.2.2.2.1
    let θPrev := prev.2.2.2.2.2
    let LCurr : V → ℝ := fun i ↦
      localLipschitzEst (xCurr i) (xPrev i) (gHat (k + 1) i (xCurr i)) (gHat k i (xPrev i))
    let LtildeCurr : V → ℝ := fun i ↦ filteredLipschitzEst dlasKappa (LCurr i) (LtildePrev i)
    let ηCurr : V → ℝ := fun i ↦ dlasAdaptiveEta α (θPrev i) (ηPrev i) (LtildeCurr i)
    let lamCurr : V → ℝ := fun i ↦ ftercRatio P ηCurr i
    let xHalfCurr : V → ℝ := fun i ↦
      localStochGradStep (xCurr i) (lamCurr i) (gHat (k + 1) i (xCurr i))
    let xNext : PiLp 2 fun _ : V ↦ ℝ := WithLp.toLp 2 fun i ↦ ftercRatio P xHalfCurr i
    let θCurr : V → WithTop ℝ := fun i ↦ (stepsizeRatio (ηCurr i) (ηPrev i) : WithTop ℝ)
    (xCurr, xNext, ηCurr, lamCurr, LtildeCurr, θCurr)

/-- Algorithm 1 state iterate $\mathbf{x}^{[k]} \in \mathrm{PiLp}\ 2\ (\mathrm{fun}\ \_ : V
\mapsto \mathbb{R})$ at iteration $k \in \mathbb{N}$. -/
noncomputable def dlasX (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) : ℕ → PiLp 2 fun _ : V ↦ ℝ
  | 0 => x0
  | k + 1 => (dlasRec P α x0 gHat k).2.1

/-- Algorithm 1 local adaptive stepsize $\eta_i^{[k]}$ at iteration $k$ and node $i$. -/
noncomputable def dlasEta (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) : V → ℝ :=
  (dlasRec P α x0 gHat k).2.2.1

/-- Algorithm 1 FTERC-coordinated stepsize $\lambda_i^{[k]}$ at iteration $k$ and node $i$. -/
noncomputable def dlasLambda (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) : V → ℝ :=
  (dlasRec P α x0 gHat k).2.2.2.1

/-- Algorithm 1 filtered Lipschitz estimate $\widetilde{L}_i^{[k]}$ at iteration $k$ and node $i$.
-/
noncomputable def dlasLTilde (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) : V → ℝ :=
  (dlasRec P α x0 gHat k).2.2.2.2.1

/-- Algorithm 1 stepsize ratio $\theta_i^{[k]} \in \mathbb{R} \cup \{+\infty\}$ at iteration $k$
and node $i$. -/
noncomputable def dlasTheta (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) : V → WithTop ℝ :=
  (dlasRec P α x0 gHat k).2.2.2.2.2

/-- Algorithm 1 local Lipschitz estimate $L_i^{[k+1]}$ (step 8, line 557) for $k + 1 \ge 1$. -/
noncomputable def dlasL (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) (i : V) : ℝ :=
  localLipschitzEst (dlasX P α x0 gHat (k + 1) i) (dlasX P α x0 gHat k i)
    (gHat (k + 1) i (dlasX P α x0 gHat (k + 1) i)) (gHat k i (dlasX P α x0 gHat k i))

private lemma dlasRec_fst_eq_dlasX (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) :
    (dlasRec P α x0 gHat k).1 = dlasX P α x0 gHat k := by
  cases k <;> rfl

/-- At $k = 0$, $\mathbf{x}^{[0]} = x_0$. -/
@[simp] theorem dlasX_zero (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) :
    dlasX P α x0 gHat 0 = x0 := by
  simp only [dlasX]

/-- At $k = 0$, $\eta_i^{[0]} = 10^{-10}$. -/
@[simp] theorem dlasEta_zero (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (i : V) :
    dlasEta P α x0 gHat 0 i = dlasInitEta := by
  simp only [dlasEta, dlasRec]

/-- At $k = 0$, $\lambda_i^{[0]} = \eta_i^{[0]} = 10^{-10}$. -/
@[simp] theorem dlasLambda_zero (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (i : V) :
    dlasLambda P α x0 gHat 0 i = dlasInitEta := by
  simp only [dlasLambda, dlasRec]

/-- At $k = 0$, $\widetilde{L}_i^{[0]} = 0$ (step 5, line 553). -/
@[simp] theorem dlasLTilde_zero (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (i : V) :
    dlasLTilde P α x0 gHat 0 i = 0 := by
  simp only [dlasLTilde, dlasRec]

/-- At $k = 0$, $\theta_i^{[0]} = +\infty$ (line 543). -/
@[simp] theorem dlasTheta_zero (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (i : V) :
    dlasTheta P α x0 gHat 0 i = ⊤ := by
  simp only [dlasTheta, dlasRec]

/-- Steps 3–4 (lines 549–552):
$x_i^{[1]} = \mathrm{FTERC}(x^{[0]} - \lambda^{[0]} \hat{g}^{[0]})_i$. -/
theorem dlasX_one_apply (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (i : V) :
    dlasX P α x0 gHat 1 i =
      ftercRatio P (fun j ↦ localStochGradStep (x0 j) dlasInitEta (gHat 0 j (x0 j))) i := by
  simp only [dlasX, dlasRec]

/-- Step 9 (line 558): $\widetilde{L}_i^{[k+1]} = (1 - \kappa) L_i^{[k+1]} + \kappa
\widetilde{L}_i^{[k]}$. -/
theorem dlasLTilde_succ (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) (i : V) :
    dlasLTilde P α x0 gHat (k + 1) i =
      filteredLipschitzEst dlasKappa (dlasL P α x0 gHat k i) (dlasLTilde P α x0 gHat k i) := by
  simp only [dlasLTilde, dlasL, dlasX, dlasRec, dlasRec_fst_eq_dlasX]

/-- Step 10 (line 559): $\eta_i^{[k+1]} = \min(\sqrt{1 + \theta_i^{[k]}} \eta_i^{[k]},
\alpha / \widetilde{L}_i^{[k+1]})$. -/
theorem dlasEta_succ (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) (i : V) :
    dlasEta P α x0 gHat (k + 1) i =
      dlasAdaptiveEta α (dlasTheta P α x0 gHat k i) (dlasEta P α x0 gHat k i)
        (dlasLTilde P α x0 gHat (k + 1) i) := by
  simp only [dlasEta, dlasTheta, dlasLTilde, dlasRec]

/-- Step 11 (line 561): $\lambda_i^{[k+1]} = \mathrm{FTERC}(\bm{\eta}^{[k+1]})_i$. -/
theorem dlasLambda_succ (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) (i : V) :
    dlasLambda P α x0 gHat (k + 1) i = ftercRatio P (dlasEta P α x0 gHat (k + 1)) i := by
  simp only [dlasLambda, dlasEta, dlasRec]

/-- Steps 12–13 (lines 565–569):
$x_i^{[k+2]} = \mathrm{FTERC}(x^{[k+1]} - \lambda^{[k+1]} \hat{g}^{[k+1]})_i$. -/
theorem dlasX_succ_succ_apply (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) (i : V) :
    dlasX P α x0 gHat (k + 2) i =
      ftercRatio P (fun j ↦ localStochGradStep (dlasX P α x0 gHat (k + 1) j)
        (dlasLambda P α x0 gHat (k + 1) j)
        (gHat (k + 1) j (dlasX P α x0 gHat (k + 1) j))) i := by
  simp only [dlasX, dlasLambda, dlasRec]

/-- Step 14 (line 571): $\theta_i^{[k+1]} = \eta_i^{[k+1]} / \eta_i^{[k]}$. -/
theorem dlasTheta_succ (P : Matrix V V ℝ) (α : ℝ) (x0 : PiLp 2 fun _ : V ↦ ℝ)
    (gHat : ℕ → V → ℝ → ℝ) (k : ℕ) (i : V) :
    dlasTheta P α x0 gHat (k + 1) i =
      (stepsizeRatio (dlasEta P α x0 gHat (k + 1) i) (dlasEta P α x0 gHat k i) : WithTop ℝ) := by
  simp only [dlasTheta, dlasEta, dlasRec]

end Algorithm1Execution

/-! ### 2. Refutation 1A: Algorithm 1 Violates $\zeta^{[k]} \in (0, 1)$ and Diverges for Every
$\alpha > 0$ -/

section DivergenceRefutation

private lemma hasLipschitzGrad_quad_real {c : ℝ} (hc : 0 ≤ c) :
    HasLipschitzGrad c (fun x : ℝ ↦ c / 2 * x ^ 2) (fun x : ℝ ↦ c * x) := by
  have h1 := hasLipschitzGrad_half_norm_sq (E := ℝ)
  refine ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd := HasFDerivAt.const_mul (h1.hasFDerivAt x) c
    have hfn : (fun z : ℝ ↦ c * (‖z‖ ^ 2 / 2)) = fun z : ℝ ↦ c / 2 * z ^ 2 := by
      ext z
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [hfn] at hfd
    refine hfd.congr_fderiv ?_
    ext
    simp [mul_comm]
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hc]

private lemma strongConvexOn_quad_real (c : ℝ) :
    StrongConvexOn univ c (fun x : ℝ ↦ c / 2 * x ^ 2) := by
  have hfn : (fun x : ℝ ↦ c / 2 * ‖x‖ ^ 2) = fun x : ℝ ↦ c / 2 * x ^ 2 := by
    ext x
    rw [Real.norm_eq_abs, sq_abs]
  rw [← hfn]
  exact strongConvexOn_half_mul_norm_sq c

private lemma ftercRatio_unbalancedThreeNode (y0 : Fin 3 → ℝ) (i : Fin 3) :
    ftercRatio (outDegreeWeightMatrix unbalancedThreeNodeDigraph) y0 i =
      (y0 0 + y0 1 + y0 2) / 3 := by
  have hcol := outDegreeWeightMatrix_mem_colStochastic isLoopless_unbalancedThreeNodeDigraph
  have hprim := isPrimitive_outDegreeWeightMatrix isStronglyConnected_unbalancedThreeNodeDigraph
  rw [(ftercRatio_eq_average hcol hprim y0 i).2, Fin.sum_univ_three]
  norm_num

private lemma norm_constConsensusVec_fin3 (u : ℝ) :
    ‖constConsensusVec (Fin 3) u‖ = Real.sqrt 3 * |u| := by
  have hsq : ‖constConsensusVec (Fin 3) u‖ ^ 2 = (Real.sqrt 3 * |u|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [constConsensusVec_apply, Real.norm_eq_abs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Refutation of Theorem 1 (lines 655–662) via Stepsize Blowup and Divergence**:
For **every** algorithm hyperparameter $\alpha > 0$, on the 3-node unbalanced loopless strongly
connected digraph `unbalancedThreeNodeDigraph` ($N = 3$, $n' = 3$, satisfying Assumptions 1 and 4),
there exist finite-sum local cost functions $f_i$ (Equation (9), $m_i = 1$) with local smoothness
and strong convexity constants $L_i = \mu_i > 0$ (satisfying Assumption 2 with global $0 < \mu < L$
and unique consensus minimizer $\mathbf{x}^* = \mathbf{0} \in C$), noiseless exact gradients
$\hat{\nabla} f_i = \nabla f_i$ (satisfying Assumption 3 with $\sigma = 0$), and consensus
initialization $\mathbf{x}^{[0]} = \mathbf{1} \in C$, such that executing Algorithm 1 verbatim:
1. Never encounters division by zero at any step $k \ge 1$ ($x_i^{[k]} \ne x_i^{[k-1]}$,
   $\widetilde{L}_i^{[k]} > 0$, $\eta_i^{[k-1]} > 0$).
2. Violates $\zeta^{[k]} \in (0, 1)$ for **every** $k \ge 1$ and **every** valid global smoothness
   constant $L$ of $F$.
3. Violates Theorem 1 Equation (13) at **every** $k \ge 1$ for any sequence
   $\zeta^{[t]} \in (0, 1)$.
4. Diverges exponentially: $\|\mathbf{x}^{[k+1]} - \mathbf{x}^*\| \ge 3 \|\mathbf{x}^{[k]} -
   \mathbf{x}^*\|$ for all $k \ge 1$, hence $\|\mathbf{x}^{[k]} - \mathbf{x}^*\| \to +\infty$. -/
theorem theorem_convergence_Alg1_refuted_divergence {α : ℝ} (hα : 0 < α) :
    let D := unbalancedThreeNodeDigraph
    let P := outDegreeWeightMatrix D
    let c : ℝ := min ((1 : ℝ) / 2) (α / 18)
    let coeff : Fin 3 → ℝ := ![c, c, 1]
    let loss : Fin 3 → Fin 1 → ℝ → ℝ → ℝ := fun i _ z ξ ↦ coeff i / 2 * ‖z - ξ‖ ^ 2
    let f : Fin 3 → ℝ → ℝ := finiteSumLocalCost loss (fun _ _ ↦ (0 : ℝ))
    let g : Fin 3 → ℝ → ℝ := fun i z ↦ coeff i * z
    let gHat : ℕ → Fin 3 → ℝ → ℝ := fun _ i z ↦ g i z
    let x0 : PiLp 2 fun _ : Fin 3 ↦ ℝ := constConsensusVec (Fin 3) 1
    let xStar : PiLp 2 fun _ : Fin 3 ↦ ℝ := 0
    let x := dlasX P α x0 gHat
    let Ltilde := dlasLTilde P α x0 gHat
    let η := dlasEta P α x0 gHat
    let lam := dlasLambda P α x0 gHat
    -- Standing Assumptions 1–4 hold:
    D.IsLoopless ∧ D.IsStronglyConnected ∧ Fintype.card (Fin 3) ≤ 3 ∧
      0 < c ∧ c < 1 ∧
      (∀ i : Fin 3, HasLipschitzGrad (coeff i) (f i) (g i) ∧
        StrongConvexOn univ (coeff i) (f i)) ∧
      HasLipschitzGrad 1 (globalCost f) (globalGrad g) ∧
      StrongConvexOn univ c (globalCost f) ∧
      xStar ∈ consensusSubspace (Fin 3) ℝ ∧
      IsMinOn (globalCost f) (consensusSubspace (Fin 3) ℝ) xStar ∧
      (∀ k i z, (∫ _ : Unit, gHat k i z ∂Measure.dirac ()) = g i z ∧
        (∫ _ : Unit, ‖gHat k i z - g i z‖ ∂Measure.dirac ()) ≤ (0 : ℝ)) ∧
      -- Zero division-by-zero in Algorithm 1 at every k ≥ 1:
      (∀ k : ℕ, ∀ i : Fin 3,
        x (k + 1) i ≠ x k i ∧ 0 < Ltilde (k + 1) i ∧ 0 < η k i) ∧
      -- Refutation of ζ^[k] ∈ (0, 1) for every valid global smoothness constant L and every k ≥ 1:
      (∀ L : ℝ, HasLipschitzGrad L (globalCost f) (globalGrad g) →
        ∀ k : ℕ, ∀ i : Fin 3, 1 < contractionFactor L c (lam (k + 1) i)) ∧
      -- Refutation of Eq. (13) for any ζ^[t] ∈ (0, 1) and exponential divergence of Algorithm 1:
      (∀ k : ℕ, 1 ≤ k →
        3 * ‖x k - xStar‖ ≤ ‖x (k + 1) - xStar‖ ∧
        ∀ ζ : ℕ → ℝ, (∀ t, ζ t ∈ Set.Ioo (0 : ℝ) 1) →
          (∏ t ∈ range (k + 1), ζ t) * ‖x 0 - xStar‖ + (0 : ℝ) < ‖x (k + 1) - xStar‖) ∧
      Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop atTop := by
  intro D P c coeff loss f g gHat x0 xStar x Ltilde η lam
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le_half : c ≤ (1 : ℝ) / 2 := min_le_left _ _
  have hc_le_α : c ≤ α / 18 := min_le_right _ _
  have hc_lt_one : c < 1 := by linarith
  have hcoeff_pos : ∀ i : Fin 3, 0 < coeff i := by
    intro i; fin_cases i <;> simp [coeff, hc_pos]
  have hf_eq : ∀ i : Fin 3, f i = fun z : ℝ ↦ coeff i / 2 * z ^ 2 := by
    intro i; ext z
    simp [f, finiteSumLocalCost_def, loss, Real.norm_eq_abs, sq_abs]
  have hloc : ∀ i : Fin 3, HasLipschitzGrad (coeff i) (f i) (g i) ∧
      StrongConvexOn univ (coeff i) (f i) := fun i ↦ by
    rw [hf_eq i]
    exact ⟨hasLipschitzGrad_quad_real (hcoeff_pos i).le, strongConvexOn_quad_real (coeff i)⟩
  have hglob_smooth : HasLipschitzGrad 1 (globalCost f) (globalGrad g) := by
    refine hasLipschitzGrad_globalCost_of_le (by norm_num) (fun i ↦ (hloc i).1) fun i ↦ ?_
    fin_cases i <;> simp [coeff, hc_lt_one.le]
  have hglob_sc : StrongConvexOn univ c (globalCost f) := by
    refine strongConvexOn_globalCost_of_le (fun i ↦ (hloc i).2) fun i ↦ ?_
    fin_cases i <;> simp [coeff, hc_lt_one.le]
  have hxStar_mem : xStar ∈ consensusSubspace (Fin 3) ℝ := Submodule.zero_mem _
  have hxStar_min : IsMinOn (globalCost f) (consensusSubspace (Fin 3) ℝ) xStar := by
    rw [isMinOn_iff]
    intro y _
    simp only [globalCost_apply, xStar, PiLp.zero_apply, hf_eq]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := (hcoeff_pos i).le
    nlinarith [sq_nonneg (y i)]
  have hgrad_assump : ∀ k i z, (∫ _ : Unit, gHat k i z ∂Measure.dirac ()) = g i z ∧
      (∫ _ : Unit, ‖gHat k i z - g i z‖ ∂Measure.dirac ()) ≤ (0 : ℝ) := fun k i z ↦ by
    simp [gHat]
  -- Closed-form scalar sequence u k with x k = constConsensusVec (Fin 3) (u k)
  let s : ℝ := (2 * c + 1) / 3
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_gt : (1 : ℝ) / 3 < s := by dsimp [s]; linarith
  have hs_le : s ≤ (2 : ℝ) / 3 := by dsimp [s]; linarith
  let Λ : ℕ → ℝ := fun k ↦
    if k = 0 then dlasInitEta else α / (3 * (1 - ((2 : ℝ) / 5) ^ k)) * (2 / c + 1)
  have hpow_lt_one : ∀ k : ℕ, ((2 : ℝ) / 5) ^ (k + 1) < 1 := fun k ↦
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  have hdenom_pos : ∀ k : ℕ, 0 < 1 - ((2 : ℝ) / 5) ^ (k + 1) := fun k ↦
    sub_pos.mpr (hpow_lt_one k)
  have hΛ_gt : ∀ k : ℕ, 12 < Λ (k + 1) := fun k ↦ by
    have hd_pos : 0 < 1 - ((2 : ℝ) / 5) ^ (k + 1) := hdenom_pos k
    have hd_lt : 1 - ((2 : ℝ) / 5) ^ (k + 1) < 1 := by
      have : (0 : ℝ) < ((2 : ℝ) / 5) ^ (k + 1) := by positivity
      linarith
    have hαc : 18 ≤ α / c := (le_div_iff₀ hc_pos).mpr (by linarith)
    have hfrac : α / 3 < α / (3 * (1 - ((2 : ℝ) / 5) ^ (k + 1))) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hmul : α / 3 * (2 / c + 1) < Λ (k + 1) := by
      dsimp only [Λ]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact mul_lt_mul_of_pos_right hfrac (by positivity)
    have h12 : 12 < α / 3 * (2 / c + 1) := by
      have h1 : α / 3 * (2 / c) = 2 / 3 * (α / c) := by ring
      have h2 : 0 < α / 3 := by positivity
      linarith [show 12 ≤ 2 / 3 * (α / c) by linarith,
        show α / 3 * (2 / c + 1) = α / 3 * (2 / c) + α / 3 by ring]
    exact h12.trans hmul
  have hΛs_gt : ∀ k : ℕ, 4 < Λ (k + 1) * s := fun k ↦ by
    have h1 := hΛ_gt k
    nlinarith
  let u : ℕ → ℝ := Nat.rec 1 (fun k uk ↦ (1 - Λ k * s) * uk)
  have hu0 : u 0 = 1 := rfl
  have hu1 : u 1 = 1 - dlasInitEta * s := by
    change (1 - Λ 0 * s) * 1 = 1 - dlasInitEta * s
    simp [Λ]
  have hu1_gt_half : (1 : ℝ) / 2 < u 1 := by
    rw [hu1, dlasInitEta_def]
    have h1 : ((10 : ℝ)⁻¹ ^ 10) * s ≤ ((10 : ℝ)⁻¹ ^ 10) * (2 / 3) :=
      mul_le_mul_of_nonneg_left hs_le (by positivity)
    norm_num at h1 ⊢
    linarith
  have hu1_lt_one : u 1 < 1 := by
    rw [hu1]
    have h1 : 0 < dlasInitEta * s := mul_pos dlasInitEta_pos hs_pos
    linarith
  have hu_step : ∀ k : ℕ, u (k + 1) = (1 - Λ k * s) * u k := fun _ ↦ rfl
  have hu_grow : ∀ k : ℕ, 3 * |u (k + 1)| ≤ |u (k + 2)| := fun k ↦ by
    rw [hu_step (k + 1), abs_mul (1 - Λ (k + 1) * s)]
    have hgt := hΛs_gt k
    have habs : 3 ≤ |1 - Λ (k + 1) * s| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hu_ge_pow : ∀ k : ℕ, (3 : ℝ) ^ k * |u 1| ≤ |u (k + 1)| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (3 : ℝ) ^ (k + 1) * |u 1|
          = 3 * ((3 : ℝ) ^ k * |u 1|) := by rw [pow_succ']; ring
        _ ≤ 3 * |u (k + 1)| := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ |u (k + 2)| := hu_grow k
  have hu_ne_prev : ∀ k : ℕ, u (k + 1) ≠ u k := by
    intro k
    cases k with
    | zero =>
      rw [hu0]
      exact hu1_lt_one.ne
    | succ k =>
      have hpos : 0 < |u (k + 1)| := by
        have h1 : (0 : ℝ) < (3 : ℝ) ^ k * |u 1| := by
          have : (0 : ℝ) < |u 1| := abs_pos.mpr (by linarith)
          positivity
        exact h1.trans_le (hu_ge_pow k)
      have hlt : |u (k + 1)| < |u (k + 2)| := by linarith [hu_grow k]
      intro heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
  -- Main induction linking verbatim Algorithm 1 to the closed-form trajectory
  have hinv : ∀ k : ℕ,
      x k = constConsensusVec (Fin 3) (u k) ∧
      x (k + 1) = constConsensusVec (Fin 3) (u (k + 1)) ∧
      (∀ i : Fin 3, Ltilde k i = (1 - ((2 : ℝ) / 5) ^ k) * coeff i) ∧
      (∀ j ≤ k, ∀ i : Fin 3, 0 < η j i) ∧
      (∀ m : ℕ, k = m + 1 → ∀ i : Fin 3,
        η k i = α / ((1 - ((2 : ℝ) / 5) ^ k) * coeff i) ∧
        lam k i = Λ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_, fun i ↦ by simp [Ltilde],
        fun j hj i ↦ by
          obtain rfl : j = 0 := Nat.le_zero.mp hj
          simpa [η] using dlasInitEta_pos,
        fun m hm ↦ by omega⟩
      ext i
      dsimp only [x]
      rw [dlasX_one_apply, ftercRatio_unbalancedThreeNode, constConsensusVec_apply,
        show u (0 + 1) = u 1 from rfl, hu1]
      simp only [localStochGradStep_def, gHat, g, x0, constConsensusVec_apply, smul_eq_mul,
        coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      dsimp only [s]
      ring
    | succ k ih =>
      obtain ⟨hxk, hxk1, hLtk, hηk_pos, hηk_form⟩ := ih
      have hLk : ∀ i : Fin 3, dlasL P α x0 gHat k i = coeff i := fun i ↦ by
        dsimp only [x] at hxk hxk1
        simp only [dlasL, localLipschitzEst_def]
        rw [hxk, hxk1, constConsensusVec_apply, constConsensusVec_apply]
        simp only [gHat, g, Real.norm_eq_abs, ← mul_sub, abs_mul,
          abs_of_nonneg (hcoeff_pos i).le]
        exact mul_div_cancel_right₀ (coeff i) (abs_ne_zero.mpr (sub_ne_zero.mpr (hu_ne_prev k)))
      have hLtk1 : ∀ i : Fin 3, Ltilde (k + 1) i = (1 - ((2 : ℝ) / 5) ^ (k + 1)) * coeff i :=
        fun i ↦ by
          dsimp only [Ltilde] at hLtk ⊢
          rw [dlasLTilde_succ, filteredLipschitzEst_def, dlasKappa_def, hLk i, hLtk i, pow_succ]
          ring
      have hηk1 : ∀ i : Fin 3, η (k + 1) i = α / ((1 - ((2 : ℝ) / 5) ^ (k + 1)) * coeff i) := by
        intro i
        dsimp only [η, Ltilde] at hLtk1 ⊢
        rw [dlasEta_succ, hLtk1 i]
        cases k with
        | zero =>
          rw [dlasTheta_zero, dlasAdaptiveEta_top]
        | succ m =>
          rw [dlasTheta_succ, dlasAdaptiveEta_coe, localAdaptiveStepsize_def, stepsizeRatio_def]
          have hηm1 : η (m + 1) i = α / ((1 - ((2 : ℝ) / 5) ^ (m + 1)) * coeff i) :=
            (hηk_form m rfl i).1
          have hθ_pos : 0 < η (m + 1) i / η m i :=
            div_pos (hηk_pos (m + 1) le_rfl i) (hηk_pos m (Nat.le_succ m) i)
          have hsqrt_ge : 1 ≤ Real.sqrt (1 + η (m + 1) i / η m i) := by
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (1 + η (m + 1) i / η m i) := Real.sqrt_le_sqrt (by linarith)
          have hle_eta : α / ((1 - ((2 : ℝ) / 5) ^ (m + 2)) * coeff i) ≤ η (m + 1) i := by
            rw [hηm1]
            refine div_le_div_of_nonneg_left hα.le (mul_pos (hdenom_pos m) (hcoeff_pos i)) ?_
            refine mul_le_mul_of_nonneg_right ?_ (hcoeff_pos i).le
            have hpow_le : ((2 : ℝ) / 5) ^ (m + 2) ≤ ((2 : ℝ) / 5) ^ (m + 1) := by
              rw [pow_succ]
              have hnn : (0 : ℝ) ≤ ((2 : ℝ) / 5) ^ (m + 1) := by positivity
              nlinarith
            linarith
          have hmin : α / ((1 - ((2 : ℝ) / 5) ^ (m + 2)) * coeff i) ≤
              Real.sqrt (1 + η (m + 1) i / η m i) * η (m + 1) i :=
            hle_eta.trans (le_mul_of_one_le_left (hηk_pos (m + 1) le_rfl i).le hsqrt_ge)
          exact min_eq_right hmin
      have hηk1_pos : ∀ j ≤ k + 1, ∀ i : Fin 3, 0 < η j i := by
        intro j hj i
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rw [hηk1 i]
          exact div_pos hα (mul_pos (hdenom_pos k) (hcoeff_pos i))
        · exact hηk_pos j (Nat.lt_succ_iff.mp hlt) i
      have hlamk1 : ∀ i : Fin 3, lam (k + 1) i = Λ (k + 1) := fun i ↦ by
        dsimp only [η] at hηk1
        dsimp only [lam, Λ]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [dlasLambda_succ, ftercRatio_unbalancedThreeNode, hηk1 0, hηk1 1, hηk1 2]
        simp only [coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
        have hd_ne : 1 - ((2 : ℝ) / 5) ^ (k + 1) ≠ 0 := (hdenom_pos k).ne'
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp
        ring
      have hxk2 : x (k + 2) = constConsensusVec (Fin 3) (u (k + 2)) := by
        ext i
        dsimp only [x, lam] at hxk1 hlamk1 ⊢
        rw [dlasX_succ_succ_apply, ftercRatio_unbalancedThreeNode, constConsensusVec_apply,
          hu_step (k + 1)]
        rw [hxk1, hlamk1 0, hlamk1 1, hlamk1 2]
        simp only [localStochGradStep_def, gHat, g, constConsensusVec_apply, smul_eq_mul,
          coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
        dsimp only [s]
        ring
      exact ⟨hxk1, hxk2, hLtk1, hηk1_pos, fun m hm i ↦ ⟨hηk1 i, hlamk1 i⟩⟩
  refine ⟨isLoopless_unbalancedThreeNodeDigraph, isStronglyConnected_unbalancedThreeNodeDigraph,
    by decide, hc_pos, hc_lt_one, hloc, hglob_smooth, hglob_sc, hxStar_mem, hxStar_min,
    hgrad_assump, ?_, ?_, ?_, ?_⟩
  · -- Zero division-by-zero at every k ≥ 1
    intro k i
    obtain ⟨hxk, hxk1, _, hηk_pos, _⟩ := hinv k
    obtain ⟨_, _, hLtk1, _, _⟩ := hinv (k + 1)
    refine ⟨?_, ?_, hηk_pos k le_rfl i⟩
    · rw [hxk, hxk1, constConsensusVec_apply, constConsensusVec_apply]
      exact hu_ne_prev k
    · rw [hLtk1 i]
      exact mul_pos (hdenom_pos k) (hcoeff_pos i)
  · -- Violation of ζ^[k] ∈ (0, 1) for every valid global smoothness constant L and every k ≥ 1
    intro L hLsmooth k i
    have hL_ge_one : 1 ≤ L := by
      let e2 : PiLp 2 fun _ : Fin 3 ↦ ℝ := WithLp.toLp 2 (Pi.single 2 (1 : ℝ))
      have hlip := hLsmooth.lipschitz e2 0
      have hnorm_e2 : ‖e2 - 0‖ = 1 := by
        rw [sub_zero]
        have hsq : ‖e2‖ ^ 2 = 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp [e2]
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      have hnorm_g : ‖globalGrad g e2 - globalGrad g 0‖ = 1 := by
        have hsq : ‖globalGrad g e2 - globalGrad g 0‖ ^ 2 = 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp [globalGrad_apply, g, e2, coeff]
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      rw [hnorm_e2, hnorm_g, mul_one] at hlip
      exact hlip
    have hlam_eq : lam (k + 1) i = Λ (k + 1) := ((hinv (k + 1)).2.2.2.2 k rfl i).2
    rw [hlam_eq, contractionFactor_def]
    have hprod : 12 < Λ (k + 1) * L := by nlinarith [hΛ_gt k]
    have habs : 1 < |1 - Λ (k + 1) * L| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact lt_max_of_lt_left habs
  · -- Exponential growth & violation of Eq. (13) for all k ≥ 1
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hnorm_k : ∀ n : ℕ, ‖x n - xStar‖ = Real.sqrt 3 * |u n| := fun n ↦ by
      rw [show x n - xStar = x n from sub_zero _, (hinv n).1, norm_constConsensusVec_fin3]
    refine ⟨?_, fun ζ hζ ↦ ?_⟩
    · rw [hnorm_k (m + 1), hnorm_k (m + 2)]
      have hg := hu_grow m
      have hsq : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      nlinarith
    · have hprod_all : ∀ n : ℕ, (∏ t ∈ range n, ζ t) ≤ 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ]
          have h0 : 0 ≤ ∏ t ∈ range n, ζ t := Finset.prod_nonneg fun t _ ↦ (hζ t).1.le
          have h1 := (hζ n).1.le
          have h2 := (hζ n).2.le
          nlinarith
      have hprod_le : (∏ t ∈ range (m + 2), ζ t) ≤ 1 := hprod_all (m + 2)
      have hnorm0 : ‖x 0 - xStar‖ = Real.sqrt 3 := by
        rw [hnorm_k 0, hu0, abs_one, mul_one]
      have hnorm_next : 3 / 2 * Real.sqrt 3 < ‖x (m + 2) - xStar‖ := by
        rw [hnorm_k (m + 2)]
        have h3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hu_m1 : (1 : ℝ) / 2 < |u (m + 1)| := by
          have h1 : |u 1| ≤ |u (m + 1)| := by
            calc |u 1| = 1 * |u 1| := (one_mul _).symm
              _ ≤ (3 : ℝ) ^ m * |u 1| := mul_le_mul_of_nonneg_right h3m (abs_nonneg _)
              _ ≤ |u (m + 1)| := hu_ge_pow m
          rw [abs_of_pos (by linarith : 0 < u 1)] at h1
          linarith
        have hu_m2 : 3 / 2 < |u (m + 2)| := by linarith [hu_grow m]
        have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith
      have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [hnorm0, add_zero]
      nlinarith
  · -- Divergence to +∞
    have hnorm_k : ∀ n : ℕ, ‖x n - xStar‖ = Real.sqrt 3 * |u n| := fun n ↦ by
      rw [show x n - xStar = x n from sub_zero _, (hinv n).1, norm_constConsensusVec_fin3]
    rw [tendsto_atTop_atTop]
    intro B
    have hpow_tend : Tendsto (fun k : ℕ ↦ (3 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hconst_pos : 0 < Real.sqrt 3 * (1 / 2) := by positivity
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hpow_tend) (B / (Real.sqrt 3 * (1 / 2)))
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm : N ≤ m := by omega
    have h3m : B / (Real.sqrt 3 * (1 / 2)) ≤ (3 : ℝ) ^ m := hN m hm
    have hB : B ≤ (3 : ℝ) ^ m * (Real.sqrt 3 * (1 / 2)) := (div_le_iff₀ hconst_pos).mp h3m
    rw [hnorm_k (m + 1)]
    have hu1_abs : (1 : ℝ) / 2 ≤ |u 1| := by
      rw [abs_of_pos (by linarith : 0 < u 1)]
      exact hu1_gt_half.le
    have hsq_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hstep1 : (3 : ℝ) ^ m * (Real.sqrt 3 * (1 / 2)) ≤ Real.sqrt 3 * ((3 : ℝ) ^ m * |u 1|) := by
      have : (3 : ℝ) ^ m * (1 / 2) ≤ (3 : ℝ) ^ m * |u 1| :=
        mul_le_mul_of_nonneg_left hu1_abs (by positivity)
      nlinarith
    have hstep2 : Real.sqrt 3 * ((3 : ℝ) ^ m * |u 1|) ≤ Real.sqrt 3 * |u (m + 1)| :=
      mul_le_mul_of_nonneg_left (hu_ge_pow m) hsq_nonneg
    exact hB.trans (hstep1.trans hstep2)

end DivergenceRefutation

/-! ### 3. Refutation 1B: Failure of Theorem 1 Equation (13) at $k = 0$ under Per-Node Assumption 3
-/

section NoiseBoundRefutation

/-- Four-point symmetric noise vector `(2, -2, 0, 0) : Fin 4 → ℝ` with zero mean and unit mean
absolute value, used to construct independent per-node stochastic gradients in
`theorem_convergence_Alg1_refuted_noise_bound_at_zero`. -/
def fourPointNoise : Fin 4 → ℝ := ![2, -2, 0, 0]

private lemma sum_fourPointNoise : ∑ a : Fin 4, fourPointNoise a = 0 := by
  rw [Fin.sum_univ_four]
  simp only [fourPointNoise, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma sum_abs_fourPointNoise : ∑ a : Fin 4, |fourPointNoise a| = 4 := by
  rw [Fin.sum_univ_four]
  simp only [fourPointNoise, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma sum_sq_fourPointNoise : ∑ a : Fin 4, (fourPointNoise a) ^ 2 = 8 := by
  rw [Fin.sum_univ_four]
  simp only [fourPointNoise, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma sum_abs_sum_fourPointNoise_fin3 :
    ∑ ω : Fin 3 → Fin 4, |∑ j : Fin 3, fourPointNoise (ω j)| = 120 := by
  let e : (Fin 3 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun ω ↦ (ω 0, ω 1, ω 2)
      invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun ω ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fin.sum_univ_three, e, Equiv.coe_fn_symm_mk]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, fourPointNoise, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

private lemma integral_uniform_fin3_fin4 (h : (Fin 3 → Fin 4) → ℝ) :
    let _ : MeasurableSpace (Fin 3 → Fin 4) := ⊤
    let ℙ : Measure (Fin 3 → Fin 4) := ((64 : ℝ≥0∞)⁻¹) • Measure.count
    ∫ ω, h ω ∂ℙ = (64 : ℝ)⁻¹ * ∑ ω : Fin 3 → Fin 4, h ω := by
  let _ : MeasurableSpace (Fin 3 → Fin 4) := ⊤
  dsimp only
  rw [integral_smul_measure, integral_fintype Integrable.of_finite]
  simp [Measure.real_def, ENNReal.toReal_inv]

/-- **Refutation of Theorem 1 (lines 655–662, Equation (13)) at $k = 0$ under Per-Node
Assumption 3**:
Even at iteration $k = 0$—where $\lambda^{[0]} = 10^{-10}$ is deterministic and
$\zeta^{[0]} \in (0, 1)$ strictly—on `unbalancedThreeNodeDigraph` ($N = 3$, $n' = 3$) with
finite-sum quadratic local costs $f_i(x_i) = \frac{1}{4}\sum_{h=1}^4 \frac{c_i}{2}(x_i +
\xi_h / c_i)^2$ ($c = (1, 1, 2)$, so $0 < \mu = 1 < L = 2 \le \sum_i L_i = 4$ and unique consensus
minimizer $\mathbf{x}^* = \mathbf{0} \in C$) and **independent**, unbiased, single-sample per-node
stochastic gradients on the uniform probability space `Fin 3 → Fin 4` satisfying Assumption 3 with
$\sigma = 1$, Equation (13) fails strictly at $k = 0$:
$$\zeta^{[0]} \mathbb{E}[\|\mathbf{x}^{[0]} - \mathbf{x}^*\|] + \sigma \lambda^{[0]} =
  10^{-10} < \frac{15}{8\sqrt{3}} \cdot 10^{-10} = \mathbb{E}[\|\mathbf{x}^{[1]} - \mathbf{x}^*\|].
$$ -/
theorem theorem_convergence_Alg1_refuted_noise_bound_at_zero :
    let _ : MeasurableSpace (Fin 3 → Fin 4) := ⊤
    let ℙ : Measure (Fin 3 → Fin 4) := ((64 : ℝ≥0∞)⁻¹) • Measure.count
    let D := unbalancedThreeNodeDigraph
    let P := outDegreeWeightMatrix D
    let coeff : Fin 3 → ℝ := ![1, 1, 2]
    let loss : Fin 3 → Fin 4 → ℝ → ℝ → ℝ :=
      fun i _ z ξ ↦ coeff i / 2 * (z + ξ / coeff i) ^ 2
    let f : Fin 3 → ℝ → ℝ := finiteSumLocalCost loss (fun _ ↦ fourPointNoise)
    let g : Fin 3 → ℝ → ℝ := fun i z ↦ coeff i * z
    let gHat : (Fin 3 → Fin 4) → ℕ → Fin 3 → ℝ → ℝ :=
      fun ω _ i z ↦ coeff i * z + fourPointNoise (ω i)
    let x0 : PiLp 2 fun _ : Fin 3 ↦ ℝ := 0
    let xStar : PiLp 2 fun _ : Fin 3 ↦ ℝ := 0
    let x1 : (Fin 3 → Fin 4) → PiLp 2 fun _ : Fin 3 ↦ ℝ :=
      fun ω ↦ dlasX P 1 x0 (gHat ω) 1
    -- Genuine probability space and standing Assumptions 1–4:
    IsProbabilityMeasure ℙ ∧
      D.IsLoopless ∧ D.IsStronglyConnected ∧ Fintype.card (Fin 3) ≤ 3 ∧
      (∀ i : Fin 3, HasLipschitzGrad (coeff i) (f i) (g i) ∧
        StrongConvexOn univ (coeff i) (f i)) ∧
      HasLipschitzGrad 2 (globalCost f) (globalGrad g) ∧
      StrongConvexOn univ 1 (globalCost f) ∧
      xStar ∈ consensusSubspace (Fin 3) ℝ ∧
      IsMinOn (globalCost f) (consensusSubspace (Fin 3) ℝ) xStar ∧
      -- Exact per-node Assumption 3 with σ = 1 (unbiased and E[‖gHat_i - g_i‖] = 1):
      (∀ i : Fin 3, ∀ z : ℝ,
        (∫ ω, gHat ω 0 i z ∂ℙ) = g i z ∧
        (∫ ω, ‖gHat ω 0 i z - g i z‖ ∂ℙ) = 1) ∧
      -- Contraction factor strictly in (0, 1) for both L = 2 and L = ∑ L_i = 4:
      contractionFactor 2 1 dlasInitEta ∈ Set.Ioo (0 : ℝ) 1 ∧
      contractionFactor 4 1 dlasInitEta ∈ Set.Ioo (0 : ℝ) 1 ∧
      -- Strict failure of Theorem 1 Equation (13) at k = 0:
      contractionFactor 2 1 dlasInitEta * (∫ _ : Fin 3 → Fin 4, ‖x0 - xStar‖ ∂ℙ) +
          (1 : ℝ) * dlasInitEta <
        ∫ ω, ‖x1 ω - xStar‖ ∂ℙ := by
  intro _ ℙ D P coeff loss f g gHat x0 xStar x1
  have hprob : IsProbabilityMeasure ℙ := by
    refine ⟨?_⟩
    have hcard : Fintype.card (Fin 3 → Fin 4) = 64 := by decide
    simp only [ℙ, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, hcard, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (ENNReal.natCast_ne_top 64)
  have hcoeff_pos : ∀ i : Fin 3, 0 < coeff i := by
    intro i; fin_cases i <;> simp [coeff]
  have hf_eq : ∀ i : Fin 3, f i = fun z : ℝ ↦ coeff i / 2 * z ^ 2 + (coeff i)⁻¹ := by
    intro i; ext z
    have hci : coeff i ≠ 0 := (hcoeff_pos i).ne'
    simp only [f, finiteSumLocalCost_def, loss, Fintype.card_fin]
    have hexp : ∑ h : Fin 4, coeff i / 2 * (z + fourPointNoise h / coeff i) ^ 2 =
        coeff i / 2 * (4 * z ^ 2 + 2 * z / coeff i * ∑ h : Fin 4, fourPointNoise h +
          (coeff i ^ 2)⁻¹ * ∑ h : Fin 4, (fourPointNoise h) ^ 2) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      field_simp
      ring
    rw [hexp, sum_fourPointNoise, sum_sq_fourPointNoise]
    field_simp
    ring
  have hloc : ∀ i : Fin 3, HasLipschitzGrad (coeff i) (f i) (g i) ∧
      StrongConvexOn univ (coeff i) (f i) := fun i ↦ by
    rw [hf_eq i]
    have hq := hasLipschitzGrad_quad_real (hcoeff_pos i).le
    have hsc := strongConvexOn_quad_real (coeff i)
    refine ⟨⟨hq.nonneg, fun z ↦ HasFDerivAt.add_const (coeff i)⁻¹ (hq.hasFDerivAt z),
      hq.lipschitz⟩, ?_⟩
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    have hi := hsc.2 (mem_univ a) (mem_univ b) hu hv huv
    have hadd : u * (coeff i)⁻¹ + v * (coeff i)⁻¹ = (coeff i)⁻¹ := by
      rw [← add_mul, huv, one_mul]
    simp only [smul_eq_mul] at hi ⊢
    linarith
  have hglob_smooth : HasLipschitzGrad 2 (globalCost f) (globalGrad g) := by
    refine hasLipschitzGrad_globalCost_of_le (L_loc := coeff) (by norm_num)
      (fun i ↦ (hloc i).1) fun i ↦ ?_
    fin_cases i <;> simp [coeff]
  have hglob_sc : StrongConvexOn univ 1 (globalCost f) := by
    refine strongConvexOn_globalCost_of_le (μ_loc := coeff) (fun i ↦ (hloc i).2) fun i ↦ ?_
    fin_cases i <;> simp [coeff]
  have hxStar_mem : xStar ∈ consensusSubspace (Fin 3) ℝ := Submodule.zero_mem _
  have hxStar_min : IsMinOn (globalCost f) (consensusSubspace (Fin 3) ℝ) xStar := by
    rw [isMinOn_iff]
    intro y _
    simp only [globalCost_apply, xStar, PiLp.zero_apply, hf_eq]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := (hcoeff_pos i).le
    nlinarith [sq_nonneg (y i)]
  have hcoord_sum : ∀ (i : Fin 3) (ψ : Fin 4 → ℝ),
      ∑ ω : Fin 3 → Fin 4, ψ (ω i) = 16 * ∑ a : Fin 4, ψ a := by
    intro i ψ
    let e : (Fin 3 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 :=
      { toFun := fun ω ↦ (ω 0, ω 1, ω 2)
        invFun := fun p j ↦ match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        left_inv := fun ω ↦ by ext j; fin_cases j <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm]
    simp_rw [Fintype.sum_prod_type]
    fin_cases i <;> simp only [e, Equiv.coe_fn_symm_mk, Fin.sum_univ_four] <;> ring
  have hassump3 : ∀ i : Fin 3, ∀ z : ℝ,
      (∫ ω, gHat ω 0 i z ∂ℙ) = g i z ∧ (∫ ω, ‖gHat ω 0 i z - g i z‖ ∂ℙ) = 1 := by
    intro i z
    refine ⟨?_, ?_⟩
    · rw [integral_uniform_fin3_fin4]
      simp only [gHat, g, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul]
      rw [hcoord_sum i fourPointNoise, sum_fourPointNoise]
      ring
    · rw [integral_uniform_fin3_fin4]
      simp only [gHat, g, add_sub_cancel_left, Real.norm_eq_abs]
      rw [hcoord_sum i (fun a ↦ |fourPointNoise a|), sum_abs_fourPointNoise]
      norm_num
  have hζ2 : contractionFactor 2 1 dlasInitEta ∈ Set.Ioo (0 : ℝ) 1 :=
    contractionFactor_mem_Ioo zero_lt_one (by norm_num) dlasInitEta_pos (by
      rw [dlasInitEta_def]; norm_num)
  have hζ4 : contractionFactor 4 1 dlasInitEta ∈ Set.Ioo (0 : ℝ) 1 :=
    contractionFactor_mem_Ioo zero_lt_one (by norm_num) dlasInitEta_pos (by
      rw [dlasInitEta_def]; norm_num)
  have hx1_norm : ∀ ω : Fin 3 → Fin 4,
      ‖x1 ω - xStar‖ = dlasInitEta / Real.sqrt 3 * |∑ j : Fin 3, fourPointNoise (ω j)| := by
    intro ω
    have hconst : x1 ω = constConsensusVec (Fin 3)
        (-(dlasInitEta / 3 * ∑ j : Fin 3, fourPointNoise (ω j))) := by
      ext i
      dsimp only [x1, x0, gHat]
      rw [dlasX_one_apply, ftercRatio_unbalancedThreeNode, constConsensusVec_apply,
        Fin.sum_univ_three]
      simp only [localStochGradStep_def, PiLp.zero_apply, mul_zero, zero_add, smul_eq_mul]
      ring
    rw [show x1 ω - xStar = x1 ω from sub_zero _, hconst, norm_constConsensusVec_fin3,
      abs_neg, abs_mul, abs_of_pos (div_pos dlasInitEta_pos (by norm_num))]
    have hsq3 : Real.sqrt 3 * (dlasInitEta / 3) = dlasInitEta / Real.sqrt 3 := by
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 3 * (dlasInitEta / 3)
          = Real.sqrt 3 * (dlasInitEta / (Real.sqrt 3 * Real.sqrt 3)) := by rw [h3]
        _ = dlasInitEta / Real.sqrt 3 := by field_simp
    rw [← mul_assoc, hsq3]
  have hint_x1 : (∫ ω, ‖x1 ω - xStar‖ ∂ℙ) = (15 : ℝ) / (8 * Real.sqrt 3) * dlasInitEta := by
    rw [integral_uniform_fin3_fin4]
    simp_rw [hx1_norm, ← mul_sum, sum_abs_sum_fourPointNoise_fin3]
    ring
  have hstrict : (1 : ℝ) * dlasInitEta < (15 : ℝ) / (8 * Real.sqrt 3) * dlasInitEta := by
    have hgt1 : (1 : ℝ) < (15 : ℝ) / (8 * Real.sqrt 3) := by
      rw [one_lt_div (by positivity)]
      have hsq : (8 * Real.sqrt 3) ^ 2 < (15 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      nlinarith [Real.sqrt_nonneg 3]
    exact mul_lt_mul_of_pos_right hgt1 dlasInitEta_pos
  refine ⟨hprob, isLoopless_unbalancedThreeNodeDigraph,
    isStronglyConnected_unbalancedThreeNodeDigraph, by decide, hloc, hglob_smooth, hglob_sc,
    hxStar_mem, hxStar_min, hassump3, hζ2, hζ4, ?_⟩
  rw [hint_x1]
  simpa [x0, xStar] using hstrict

end NoiseBoundRefutation

/-! ### 4. Joint Standing-Hypothesis Non-Vacuity Theorem -/

section StandingNonVacuity

/-- **Standing-Hypothesis Non-Vacuity Theorem**:
On the 3-node unbalanced loopless strongly connected digraph `unbalancedThreeNodeDigraph` with
finite-sum local costs $f_i(x_i) = \frac{c_i}{2} x_i^2$ ($c = (1, 1, 2)$) on $\mathbb{R}$,
Operational Assumptions 1–4, Proposition 1, Lemma 1, Algorithm 2 FTERC, existence and uniqueness
of the consensus minimizer $\mathbf{x}^* = \mathbf{0} \in C$, and strict contraction factor
$\zeta^{[0]} \in (0, 1)$ are jointly satisfied on a genuine non-degenerate object. -/
theorem standing_assumptions_nonvacuity :
    let D := unbalancedThreeNodeDigraph
    let P := outDegreeWeightMatrix D
    let coeff : Fin 3 → ℝ := ![1, 1, 2]
    let f : Fin 3 → ℝ → ℝ :=
      finiteSumLocalCost (fun i (_ : Fin 1) z ξ ↦ coeff i / 2 * ‖z - ξ‖ ^ 2) (fun _ _ ↦ (0 : ℝ))
    let g : Fin 3 → ℝ → ℝ := fun i z ↦ coeff i * z
    D.IsLoopless ∧ D.IsStronglyConnected ∧ D.outDegree 0 = 2 ∧ D.inDegree 0 = 1 ∧
      Fintype.card (Fin 3) ≤ 3 ∧
      P ∈ colStochastic ℝ (Fin 3) ∧ P.IsPrimitive ∧
      HasLipschitzGrad 2 (globalCost f) (globalGrad g) ∧
      StrongConvexOn univ 1 (globalCost f) ∧
      (∃! xStar : PiLp 2 fun _ : Fin 3 ↦ ℝ,
        xStar ∈ consensusSubspace (Fin 3) ℝ ∧
        IsMinOn (globalCost f) (consensusSubspace (Fin 3) ℝ) xStar) ∧
      contractionFactor 2 1 dlasInitEta ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ (y0 : Fin 3 → ℝ) (i : Fin 3),
        ftercRatio P y0 i = (∑ j : Fin 3, y0 j) / 3) := by
  intro D P coeff f g
  have hloop := isLoopless_unbalancedThreeNodeDigraph
  have hconn := isStronglyConnected_unbalancedThreeNodeDigraph
  have hunb := unbalancedThreeNodeDigraph_unbalanced
  have hcol := outDegreeWeightMatrix_mem_colStochastic hloop
  have hprim := isPrimitive_outDegreeWeightMatrix hconn
  have hcoeff_pos : ∀ i : Fin 3, 0 < coeff i := by
    intro i; fin_cases i <;> simp [coeff]
  have hf_eq : ∀ i : Fin 3, f i = fun z : ℝ ↦ coeff i / 2 * z ^ 2 := by
    intro i; ext z
    simp [f, finiteSumLocalCost_def, Real.norm_eq_abs, sq_abs]
  have hsmooth : HasLipschitzGrad 2 (globalCost f) (globalGrad g) := by
    refine hasLipschitzGrad_globalCost_of_le (L_loc := coeff) (by norm_num)
      (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [hf_eq i]; exact hasLipschitzGrad_quad_real (hcoeff_pos i).le
    · fin_cases i <;> simp [coeff]
  have hsc : StrongConvexOn univ 1 (globalCost f) := by
    refine strongConvexOn_globalCost_of_le (μ_loc := coeff) (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [hf_eq i]; exact strongConvexOn_quad_real (coeff i)
    · fin_cases i <;> simp [coeff]
  have hmin : ∃! xStar : PiLp 2 fun _ : Fin 3 ↦ ℝ,
      xStar ∈ consensusSubspace (Fin 3) ℝ ∧
      IsMinOn (globalCost f) (consensusSubspace (Fin 3) ℝ) xStar :=
    existsUnique_isMinOn_consensusSubspace zero_lt_one hsc hsmooth
  have hζ : contractionFactor 2 1 dlasInitEta ∈ Set.Ioo (0 : ℝ) 1 :=
    contractionFactor_mem_Ioo zero_lt_one (by norm_num) dlasInitEta_pos (by
      rw [dlasInitEta_def]; norm_num)
  refine ⟨hloop, hconn, hunb.1, hunb.2, by decide, hcol, hprim, hsmooth, hsc, hmin, hζ,
    fun y0 i ↦ ?_⟩
  simpa using (ftercRatio_eq_average hcol hprim y0 i).2

end StandingNonVacuity

end Papers.arxiv_2508_05887
