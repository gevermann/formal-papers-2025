module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Othmane, Kathrin Flaßkamp, "Neural
   network-enhanced integrators for simulating ordinary differential equations",
   arXiv:2504.05493v2, https://arxiv.org/abs/2504.05493v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05493.ProblemSetup

import Mathlib.Analysis.Calculus.Taylor

/-!
# Hybrid Enhanced Integrators with Mitigated Generalization Risk

Formalizes Section 3.5 (`\label{sec:safety_net}`), Algorithm 1 (`\label{alg:safety_net}`),
Remark 1, and Example 3 (`\label{exmp:embedded_heun}`) of Othmane and Flaßkamp
(`arXiv:2504.05493`) under standard Lean axioms.

## Main declarations

- `localErrorEstimate`, `norm_localErrorEstimate_sub_localError_le`, `toleranceScale`,
  `nnDiscrepancy`, `normalizedDiscrepancy`, `avgL2Norm`, `safetyThreshold`,
  `normalizedDiscrepancy_le_safetyThreshold_of_mem`: embedded local error estimator, componentwise
  mixed absolute/relative tolerance scaling, neural-network discrepancy, and dataset safety
  threshold.
- `maxNorm_normalizedDiscrepancy_le_iff`, `avgL2Norm_normalizedDiscrepancy_le_iff`: Remark 1
  componentwise and mean-square discrepancy characterizations under the maximum and averaged
  `ℓ²` norms.
- `verbatimAlg1Step`, `verbatimAlg1Step_counterexample`: literal transcription of Algorithm 1
  (which omits `h^(p+1)` in Step 6 and `{}_p Φ_h` in Step 9) together with an explicit ODE
  counterexample on `dx/dt = 1`.
- `hybridDiscreteFlow`, `hybridTrajectory`, `hybridDiscreteFlow_sub_succ_componentwise_le`,
  `hybridDiscreteFlow_localError_le`, `hybridTrajectory_globalError_le`: repaired hybrid
  integrator switching between the neural-network-corrected order-`p` scheme and the fallback
  order-`(p + 1)` scheme, with single-step and order-`(p + 1)` global convergence guarantees.
- `embeddedHeunRK3Tableau`, `embeddedHeunRK3Step`, `embeddedHeunRK3Tableau_explicitStep_eq`,
  `embeddedHeunRK3Tableau_isExplicit`, `embeddedHeunRK3Tableau_isNodeConsistent`,
  `embeddedHeunRK3Tableau_isOrderThree`, `embeddedHeunRK3Tableau_explicitStages_zero_eq`,
  `embeddedHeunRK3Tableau_explicitStages_one_eq`, `embeddedHeunRK3Step_eq_heunStep_add`,
  `norm_embeddedHeunRK3Step_localError_le`, `hasIntegratorOrder_embeddedHeunRK3Step`: three-stage
  third-order embedded Runge–Kutta extension of Heun's method, exact two-stage reuse, and
  fourth-order local truncation error bound.

## Formalization notes

In `main.tex` (`arXiv:2504.05493`), Algorithm 1 has two typographical omissions relative to the
surrounding text:
1. Step 6 writes `δ(k, \tilde{x}_k, p₀) ← {}_p ε(\tilde{x}_k) - N(\tilde{x}_k, p₀)`, omitting the
   step-size scaling factor `h^(p+1)` present in the discrepancy definition.
2. Step 9 writes `\tilde{x}_{k+1} ← \tilde{x}_k + h^(p+1) N(\tilde{x}_k, p₀)`, omitting the base
   discrete flow `{}_p Φ_h` present in the enhanced integrator definition.

`verbatimAlg1Step_counterexample` demonstrates that the verbatim update stalls at `0` on
`dx/dt = 1` with `N = 0`, whereas `hybridDiscreteFlow` repairs both steps and preserves
order-`(p + 1)` convergence.
-/

namespace Papers.arxiv_2504_05493

open scoped NNReal Nat

@[expose] public section

/-! ### Local Error Estimation, Tolerance Scaling, and Safety Threshold -/

section SafetyThreshold

variable {E P : Type*}

/-- Embedded local error estimate `{}_p ε(x) = η_succ h x - η_p h x` comparing an order-`(p + 1)`
scheme `η_succ` against an order-`p` scheme `η_p` (`\eqref{eq:error_p_p+1}`). -/
def localErrorEstimate [Sub E] (η_p η_succ : ℝ → E → E) (h : ℝ) (x : E) : E :=
  η_succ h x - η_p h x

/-- Definitional unfolding of `localErrorEstimate`. -/
lemma localErrorEstimate_def [Sub E] (η_p η_succ : ℝ → E → E) :
    localErrorEstimate η_p η_succ = fun h x ↦ η_succ h x - η_p h x := rfl

/-- Evaluation formula for `localErrorEstimate`. -/
@[simp, grind =]
lemma localErrorEstimate_apply [Sub E] (η_p η_succ : ℝ → E → E) (h : ℝ) (x : E) :
    localErrorEstimate η_p η_succ h x = η_succ h x - η_p h x := rfl

/-- The difference between `localErrorEstimate η_p η_succ h x` and the true single-step local
truncation error `ν h x - η_p h x` has the exact same norm as `ν h x - η_succ h x`. -/
theorem norm_localErrorEstimate_sub_localError_le [NormedAddCommGroup E]
    (ν η_p η_succ : ℝ → E → E) (h : ℝ) (x : E) :
    ‖localErrorEstimate η_p η_succ h x - (ν h x - η_p h x)‖ = ‖ν h x - η_succ h x‖ := by
  rw [localErrorEstimate_apply]
  have hsub : (η_succ h x - η_p h x) - (ν h x - η_p h x) = -(ν h x - η_succ h x) := by abel
  rw [hsub, norm_neg]

/-- Componentwise mixed absolute/relative tolerance scaling factor
`sc_i = atol_i + max(|x_i|, |(η_succ h x)_i|) * rtol_i` (`\eqref{eq:scaling}`). -/
noncomputable def toleranceScale {n : ℕ} (atol rtol : Fin n → ℝ)
    (η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  atol i + max |x i| |η_succ h x i| * rtol i

/-- Definitional unfolding of `toleranceScale`. -/
lemma toleranceScale_def {n : ℕ} (atol rtol : Fin n → ℝ)
    (η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (x : Fin n → ℝ) :
    toleranceScale atol rtol η_succ h x =
      fun i ↦ atol i + max |x i| |η_succ h x i| * rtol i := rfl

/-- Evaluation formula for `toleranceScale`. -/
@[simp, grind =]
lemma toleranceScale_apply {n : ℕ} (atol rtol : Fin n → ℝ)
    (η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    toleranceScale atol rtol η_succ h x i = atol i + max |x i| |η_succ h x i| * rtol i := rfl

/-- Nonnegativity of `toleranceScale` when `0 ≤ atol i` and `0 ≤ rtol i`. -/
theorem toleranceScale_nonneg {n : ℕ} {atol rtol : Fin n → ℝ}
    (η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (x : Fin n → ℝ) {i : Fin n}
    (hatol : 0 ≤ atol i) (hrtol : 0 ≤ rtol i) :
    0 ≤ toleranceScale atol rtol η_succ h x i :=
  add_nonneg hatol (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hrtol)

/-- Strict positivity of `toleranceScale` when `0 < atol i` and `0 ≤ rtol i`. -/
theorem toleranceScale_pos {n : ℕ} {atol rtol : Fin n → ℝ}
    (η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (x : Fin n → ℝ) {i : Fin n}
    (hatol : 0 < atol i) (hrtol : 0 ≤ rtol i) :
    0 < toleranceScale atol rtol η_succ h x i :=
  add_pos_of_pos_of_nonneg hatol (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hrtol)

/-- Purely relative tolerance scaling when `atol = 0`. -/
theorem toleranceScale_zero_atol {n : ℕ} (rtol : Fin n → ℝ)
    (η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    toleranceScale 0 rtol η_succ h x i = max |x i| |η_succ h x i| * rtol i := by simp

/-- Purely absolute tolerance scaling when `rtol = 0`. -/
theorem toleranceScale_zero_rtol {n : ℕ} (atol : Fin n → ℝ)
    (η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    toleranceScale atol 0 η_succ h x i = atol i := by simp

/-- Discrepancy `δ(x, p₀) = {}_p ε(x) - h^(p + 1) • N(x, p₀)` between the embedded local error
estimate and the neural-network correction. -/
def nnDiscrepancy [AddCommGroup E] [Module ℝ E]
    (η_p η_succ : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) (x : E) : E :=
  localErrorEstimate η_p η_succ h x - h ^ (p + 1) • N x p₀

/-- Definitional unfolding of `nnDiscrepancy`. -/
lemma nnDiscrepancy_def [AddCommGroup E] [Module ℝ E]
    (η_p η_succ : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) :
    nnDiscrepancy η_p η_succ N p h p₀ =
      fun x ↦ localErrorEstimate η_p η_succ h x - h ^ (p + 1) • N x p₀ := rfl

/-- Evaluation formula for `nnDiscrepancy`. -/
@[simp, grind =]
lemma nnDiscrepancy_apply [AddCommGroup E] [Module ℝ E]
    (η_p η_succ : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) (x : E) :
    nnDiscrepancy η_p η_succ N p h p₀ x =
      localErrorEstimate η_p η_succ h x - h ^ (p + 1) • N x p₀ := rfl

/-- Componentwise normalized discrepancy `\tilde{δ}_i(x, p₀) = δ_i(x, p₀) / sc_i`. -/
noncomputable def normalizedDiscrepancy {n : ℕ} (atol rtol : Fin n → ℝ)
    (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (N : (Fin n → ℝ) → P → (Fin n → ℝ))
    (p : ℕ) (h : ℝ) (p₀ : P) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  nnDiscrepancy η_p η_succ N p h p₀ x i / toleranceScale atol rtol η_succ h x i

/-- Definitional unfolding of `normalizedDiscrepancy`. -/
lemma normalizedDiscrepancy_def {n : ℕ} (atol rtol : Fin n → ℝ)
    (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (N : (Fin n → ℝ) → P → (Fin n → ℝ))
    (p : ℕ) (h : ℝ) (p₀ : P) (x : Fin n → ℝ) :
    normalizedDiscrepancy atol rtol η_p η_succ N p h p₀ x =
      fun i ↦ nnDiscrepancy η_p η_succ N p h p₀ x i / toleranceScale atol rtol η_succ h x i := rfl

/-- Evaluation formula for `normalizedDiscrepancy`. -/
@[simp, grind =]
lemma normalizedDiscrepancy_apply {n : ℕ} (atol rtol : Fin n → ℝ)
    (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (N : (Fin n → ℝ) → P → (Fin n → ℝ))
    (p : ℕ) (h : ℝ) (p₀ : P) (x : Fin n → ℝ) (i : Fin n) :
    normalizedDiscrepancy atol rtol η_p η_succ N p h p₀ x i =
      nnDiscrepancy η_p η_succ N p h p₀ x i / toleranceScale atol rtol η_succ h x i := rfl

/-- Averaged `ℓ²` norm `‖v‖_2 = ((1 / n) ∑_{i=1}^n v_i^2)^{1/2}` on `Fin n → ℝ` (Remark 1). -/
noncomputable def avgL2Norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin n, v i ^ 2) / (n : ℝ))

/-- Definitional unfolding of `avgL2Norm`. -/
lemma avgL2Norm_def (n : ℕ) :
    avgL2Norm (n := n) = fun v ↦ Real.sqrt ((∑ i : Fin n, v i ^ 2) / (n : ℝ)) := rfl

/-- Evaluation formula for `avgL2Norm`. -/
@[simp, grind =]
lemma avgL2Norm_apply {n : ℕ} (v : Fin n → ℝ) :
    avgL2Norm v = Real.sqrt ((∑ i : Fin n, v i ^ 2) / (n : ℝ)) := rfl

/-- Nonnegativity of `avgL2Norm`. -/
theorem avgL2Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ avgL2Norm v := Real.sqrt_nonneg _

/-- Training-dataset safety threshold
`δ_max = κ * max_{i ∈ D} normFn(\tilde{δ}(x_i, p_i))` (with default `0` when `D = ∅`). -/
noncomputable def safetyThreshold {ι : Type*} {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (κ : ℝ)
    (D : Finset ι) (sample : ι → (Fin n → ℝ) × P) (atol rtol : Fin n → ℝ)
    (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (N : (Fin n → ℝ) → P → (Fin n → ℝ))
    (p : ℕ) (h : ℝ) : ℝ :=
  if hD : D.Nonempty then
    κ * D.sup' hD (fun i ↦
      normFn (normalizedDiscrepancy atol rtol η_p η_succ N p h (sample i).2 (sample i).1))
  else 0

/-- Definitional unfolding of `safetyThreshold`. -/
lemma safetyThreshold_def {ι : Type*} {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (κ : ℝ)
    (D : Finset ι) (sample : ι → (Fin n → ℝ) × P) (atol rtol : Fin n → ℝ)
    (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (N : (Fin n → ℝ) → P → (Fin n → ℝ))
    (p : ℕ) :
    safetyThreshold normFn κ D sample atol rtol η_p η_succ N p = fun h ↦
      if hD : D.Nonempty then
        κ * D.sup' hD (fun i ↦
          normFn (normalizedDiscrepancy atol rtol η_p η_succ N p h (sample i).2 (sample i).1))
      else 0 := rfl

/-- Evaluation formula for `safetyThreshold`. -/
@[simp, grind =]
lemma safetyThreshold_apply {ι : Type*} {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (κ : ℝ)
    (D : Finset ι) (sample : ι → (Fin n → ℝ) × P) (atol rtol : Fin n → ℝ)
    (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (N : (Fin n → ℝ) → P → (Fin n → ℝ))
    (p : ℕ) (h : ℝ) :
    safetyThreshold normFn κ D sample atol rtol η_p η_succ N p h =
      if hD : D.Nonempty then
        κ * D.sup' hD (fun i ↦
          normFn (normalizedDiscrepancy atol rtol η_p η_succ N p h (sample i).2 (sample i).1))
      else 0 := rfl

/-- Every training sample `i ∈ D` with nonnegative norm value satisfies
`normFn(\tilde{δ}(x_i, p_i)) ≤ safetyThreshold ...` whenever `1 ≤ κ`. -/
theorem normalizedDiscrepancy_le_safetyThreshold_of_mem {ι : Type*} {n : ℕ}
    {normFn : (Fin n → ℝ) → ℝ} {κ : ℝ} {D : Finset ι} {sample : ι → (Fin n → ℝ) × P}
    {atol rtol : Fin n → ℝ} {η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {N : (Fin n → ℝ) → P → (Fin n → ℝ)} {p : ℕ} {h : ℝ} {i : ι} (hκ : 1 ≤ κ)
    (hnonneg : 0 ≤ normFn (normalizedDiscrepancy atol rtol η_p η_succ N p h
      (sample i).2 (sample i).1))
    (hi : i ∈ D) :
    normFn (normalizedDiscrepancy atol rtol η_p η_succ N p h (sample i).2 (sample i).1) ≤
      safetyThreshold normFn κ D sample atol rtol η_p η_succ N p h := by
  rw [safetyThreshold_apply]
  split_ifs with hD
  · let f : ι → ℝ := fun j ↦
      normFn (normalizedDiscrepancy atol rtol η_p η_succ N p h (sample j).2 (sample j).1)
    calc
      f i = 1 * f i := (one_mul _).symm
      _ ≤ κ * f i := mul_le_mul_of_nonneg_right hκ hnonneg
      _ ≤ κ * D.sup' hD f := mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) (zero_le_one.trans hκ)
  · exact (hD ⟨i, hi⟩).elim

end SafetyThreshold

/-! ### Remark 1: Maximum and Averaged Euclidean Norm Characterizations -/

section RemarkOne

variable {P : Type*}

/-- Remark 1 (maximum norm): for `0 ≤ δ_max` and positive `toleranceScale ... i`,
`‖\tilde{δ}(x, p₀)‖_∞ ≤ δ_max` holds if and only if `|δ_i(x, p₀)| ≤ δ_max * sc_i` for every
coordinate `i : Fin n`. -/
theorem maxNorm_normalizedDiscrepancy_le_iff {n : ℕ} {atol rtol : Fin n → ℝ}
    {η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {N : (Fin n → ℝ) → P → (Fin n → ℝ)}
    {p : ℕ} {h : ℝ} {p₀ : P} {x : Fin n → ℝ} {δ_max : ℝ} (hδ : 0 ≤ δ_max)
    (hsc : ∀ i : Fin n, 0 < toleranceScale atol rtol η_succ h x i) :
    ‖normalizedDiscrepancy atol rtol η_p η_succ N p h p₀ x‖ ≤ δ_max ↔
      ∀ i : Fin n,
        |nnDiscrepancy η_p η_succ N p h p₀ x i| ≤
          δ_max * toleranceScale atol rtol η_succ h x i := by
  rw [pi_norm_le_iff_of_nonneg hδ]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, normalizedDiscrepancy_apply, abs_div,
    abs_of_pos (hsc i), div_le_iff₀ (hsc i)]

/-- Remark 1 (averaged `ℓ²` norm): for `0 ≤ δ_max`, `avgL2Norm(\tilde{δ}(x, p₀)) ≤ δ_max` holds
if and only if `(∑ i, (δ_i(x, p₀) / sc_i)^2) / n ≤ δ_max^2`. -/
theorem avgL2Norm_normalizedDiscrepancy_le_iff {n : ℕ}
    {atol rtol : Fin n → ℝ} {η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {N : (Fin n → ℝ) → P → (Fin n → ℝ)} {p : ℕ} {h : ℝ} {p₀ : P} {x : Fin n → ℝ} {δ_max : ℝ}
    (hδ : 0 ≤ δ_max) :
    avgL2Norm (normalizedDiscrepancy atol rtol η_p η_succ N p h p₀ x) ≤ δ_max ↔
      (∑ i : Fin n,
        (nnDiscrepancy η_p η_succ N p h p₀ x i / toleranceScale atol rtol η_succ h x i) ^ 2) /
          (n : ℝ) ≤ δ_max ^ 2 := by
  rw [avgL2Norm_apply, Real.sqrt_le_left hδ]
  rfl

end RemarkOne

/-! ### Algorithm 1 Counterexample and Repaired Hybrid Solver -/

section HybridSolver

variable {P : Type*}

/-- Literal step of Algorithm 1 (`\label{alg:safety_net}`, lines 555–564 of `main.tex`), which
computes `δ := ε - N x p₀` (missing `h^(p+1)` in Step 6) and updates by `x + h^(p+1) • N x p₀`
(missing `η_p h x` in Step 9) when the normalized discrepancy norm is at most `δ_max`. -/
noncomputable def verbatimAlg1Step {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (δ_max : ℝ)
    (atol rtol : Fin n → ℝ) (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (N : (Fin n → ℝ) → P → (Fin n → ℝ)) (p : ℕ) (p₀ : P) (h : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  let ε := localErrorEstimate η_p η_succ h x
  let δ := ε - N x p₀
  let δ_tilde : Fin n → ℝ := fun i ↦ δ i / toleranceScale atol rtol η_succ h x i
  if normFn δ_tilde ≤ δ_max then x + h ^ (p + 1) • N x p₀ else η_succ h x

/-- Definitional unfolding of `verbatimAlg1Step`. -/
lemma verbatimAlg1Step_def {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (δ_max : ℝ)
    (atol rtol : Fin n → ℝ) (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (N : (Fin n → ℝ) → P → (Fin n → ℝ)) (p : ℕ) (p₀ : P) :
    verbatimAlg1Step normFn δ_max atol rtol η_p η_succ N p p₀ = fun h x ↦
      let ε := localErrorEstimate η_p η_succ h x
      let δ := ε - N x p₀
      let δ_tilde : Fin n → ℝ := fun i ↦ δ i / toleranceScale atol rtol η_succ h x i
      if normFn δ_tilde ≤ δ_max then x + h ^ (p + 1) • N x p₀ else η_succ h x := rfl

/-- Evaluation formula for `verbatimAlg1Step`. -/
@[simp, grind =]
lemma verbatimAlg1Step_apply {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (δ_max : ℝ)
    (atol rtol : Fin n → ℝ) (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (N : (Fin n → ℝ) → P → (Fin n → ℝ)) (p : ℕ) (p₀ : P) (h : ℝ) (x : Fin n → ℝ) :
    verbatimAlg1Step normFn δ_max atol rtol η_p η_succ N p p₀ h x =
      if normFn (fun i ↦
          (localErrorEstimate η_p η_succ h x - N x p₀) i / toleranceScale atol rtol η_succ h x i) ≤
          δ_max then
        x + h ^ (p + 1) • N x p₀
      else η_succ h x := rfl

/-- Repaired hybrid discrete flow: uses the neural-network-corrected order-`p` scheme
`η_p h x + h^(p + 1) • N x p₀` when `normFn(\tilde{δ}(x, p₀)) ≤ δ_max`, and otherwise falls back
to the higher-order classical scheme `η_succ h x`. -/
noncomputable def hybridDiscreteFlow {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (δ_max : ℝ)
    (atol rtol : Fin n → ℝ) (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (N : (Fin n → ℝ) → P → (Fin n → ℝ)) (p : ℕ) (p₀ : P) (h : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  if normFn (normalizedDiscrepancy atol rtol η_p η_succ N p h p₀ x) ≤ δ_max then
    η_p h x + h ^ (p + 1) • N x p₀
  else η_succ h x

/-- Definitional unfolding of `hybridDiscreteFlow`. -/
lemma hybridDiscreteFlow_def {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (δ_max : ℝ)
    (atol rtol : Fin n → ℝ) (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (N : (Fin n → ℝ) → P → (Fin n → ℝ)) (p : ℕ) (p₀ : P) :
    hybridDiscreteFlow normFn δ_max atol rtol η_p η_succ N p p₀ = fun h x ↦
      if normFn (normalizedDiscrepancy atol rtol η_p η_succ N p h p₀ x) ≤ δ_max then
        η_p h x + h ^ (p + 1) • N x p₀
      else η_succ h x := rfl

/-- Evaluation formula for `hybridDiscreteFlow`. -/
@[simp, grind =]
lemma hybridDiscreteFlow_apply {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (δ_max : ℝ)
    (atol rtol : Fin n → ℝ) (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (N : (Fin n → ℝ) → P → (Fin n → ℝ)) (p : ℕ) (p₀ : P) (h : ℝ) (x : Fin n → ℝ) :
    hybridDiscreteFlow normFn δ_max atol rtol η_p η_succ N p p₀ h x =
      if normFn (normalizedDiscrepancy atol rtol η_p η_succ N p h p₀ x) ≤ δ_max then
        η_p h x + h ^ (p + 1) • N x p₀
      else η_succ h x := rfl

/-- Trajectory generated by iterating `hybridDiscreteFlow` via `discreteTrajectory`. -/
noncomputable def hybridTrajectory {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (δ_max : ℝ)
    (atol rtol : Fin n → ℝ) (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (N : (Fin n → ℝ) → P → (Fin n → ℝ)) (p : ℕ) (p₀ : P) (h : ℝ) (x₀ : Fin n → ℝ)
    (k : ℕ) : Fin n → ℝ :=
  discreteTrajectory (hybridDiscreteFlow normFn δ_max atol rtol η_p η_succ N p p₀) h x₀ k

/-- Definitional unfolding of `hybridTrajectory`. -/
lemma hybridTrajectory_def {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (δ_max : ℝ)
    (atol rtol : Fin n → ℝ) (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (N : (Fin n → ℝ) → P → (Fin n → ℝ)) (p : ℕ) (p₀ : P) :
    hybridTrajectory normFn δ_max atol rtol η_p η_succ N p p₀ = fun h x₀ k ↦
      discreteTrajectory (hybridDiscreteFlow normFn δ_max atol rtol η_p η_succ N p p₀) h x₀ k :=
  rfl

/-- Evaluation formula for `hybridTrajectory`. -/
@[simp, grind =]
lemma hybridTrajectory_apply {n : ℕ} (normFn : (Fin n → ℝ) → ℝ) (δ_max : ℝ)
    (atol rtol : Fin n → ℝ) (η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (N : (Fin n → ℝ) → P → (Fin n → ℝ)) (p : ℕ) (p₀ : P) (h : ℝ) (x₀ : Fin n → ℝ)
    (k : ℕ) :
    hybridTrajectory normFn δ_max atol rtol η_p η_succ N p p₀ h x₀ k =
      discreteTrajectory (hybridDiscreteFlow normFn δ_max atol rtol η_p η_succ N p p₀) h x₀ k :=
  rfl

/-- Counterexample to the verbatim transcription `verbatimAlg1Step` of Algorithm 1:
on `dx/dt = 1` (`Fin 1 → ℝ`) with Forward Euler (`p = 1`), Heun (`p + 1 = 2`), `N = 0`, and
`δ_max = 0`, at `h = 1 / 2` and `x₀ = 0`, `verbatimAlg1Step` stays at `0 ≠ 1 / 2 = ν (1 / 2) 0`,
whereas the repaired `hybridDiscreteFlow` equals `ν (1 / 2) 0`. -/
theorem verbatimAlg1Step_counterexample :
    let f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 1
    let p₀ : Fin 1 → ℝ := 0
    let hf : LipschitzWith 0 (fun y ↦ f (y, p₀)) := LipschitzWith.const' 1
    let η_p := eulerDiscreteFlow f p₀
    let η_succ := heunDiscreteFlow f p₀
    let N : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let atol : Fin 1 → ℝ := fun _ ↦ 1
    let rtol : Fin 1 → ℝ := 0
    verbatimAlg1Step norm 0 atol rtol η_p η_succ N 1 p₀ (1 / 2) 0 = 0 ∧
      paramFlow f p₀ hf (1 / 2) 0 = (fun _ ↦ 1 / 2) ∧
      verbatimAlg1Step norm 0 atol rtol η_p η_succ N 1 p₀ (1 / 2) 0 ≠
        paramFlow f p₀ hf (1 / 2) 0 ∧
      hybridDiscreteFlow norm 0 atol rtol η_p η_succ N 1 p₀ (1 / 2) 0 =
        paramFlow f p₀ hf (1 / 2) 0 := by
  intro f p₀ hf η_p η_succ N atol rtol
  have hflow : paramFlow f p₀ hf (1 / 2) 0 = (fun _ ↦ 1 / 2) := by
    have hsol : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ s • (1 : Fin 1 → ℝ)) (f (t • 1, p₀)) t := fun t ↦
      ((hasDerivAt_id t).smul_const (1 : Fin 1 → ℝ)).congr_deriv (by ext; simp [f])
    have heq := (eq_paramFlow f p₀ hf hsol (1 / 2)).symm
    rw [zero_smul] at heq
    exact heq.trans (by ext; simp)
  have hverb : verbatimAlg1Step norm 0 atol rtol η_p η_succ N 1 p₀ (1 / 2) 0 = 0 := by
    ext i
    simp [verbatimAlg1Step, η_p, η_succ, N, atol, rtol, f]
  have hhyb : hybridDiscreteFlow norm 0 atol rtol η_p η_succ N 1 p₀ (1 / 2) 0 =
      (fun _ ↦ 1 / 2) := by
    ext i
    simp [hybridDiscreteFlow, η_p, η_succ, N, atol, rtol, f]
    split_ifs <;> norm_num
  have hne : verbatimAlg1Step norm 0 atol rtol η_p η_succ N 1 p₀ (1 / 2) 0 ≠
      paramFlow f p₀ hf (1 / 2) 0 := by
    rw [hverb, hflow]
    intro heq
    have h0 := congrFun heq 0
    norm_num at h0
  exact ⟨hverb, hflow, hne, hhyb.trans hflow.symm⟩

/-- Under the maximum norm, each coordinate of `hybridDiscreteFlow ... h x - η_succ h x` is bounded
by `δ_max * toleranceScale atol rtol η_succ h x i`. -/
theorem hybridDiscreteFlow_sub_succ_componentwise_le {n : ℕ} {δ_max : ℝ}
    {atol rtol : Fin n → ℝ} {η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {N : (Fin n → ℝ) → P → (Fin n → ℝ)} {p : ℕ} {p₀ : P} {h : ℝ} {x : Fin n → ℝ}
    (hδ : 0 ≤ δ_max) (hsc : ∀ i : Fin n, 0 < toleranceScale atol rtol η_succ h x i) :
    ∀ i : Fin n,
      |hybridDiscreteFlow norm δ_max atol rtol η_p η_succ N p p₀ h x i - η_succ h x i| ≤
        δ_max * toleranceScale atol rtol η_succ h x i := by
  intro i
  rw [hybridDiscreteFlow_apply]
  split_ifs with hcond
  · have hcomp := (maxNorm_normalizedDiscrepancy_le_iff hδ hsc).mp hcond i
    have heq : (η_p h x + h ^ (p + 1) • N x p₀) i - η_succ h x i =
        -(nnDiscrepancy η_p η_succ N p h p₀ x i) := by
      simp [nnDiscrepancy, localErrorEstimate]; ring
    rw [heq, abs_neg]
    exact hcomp
  · rw [sub_self, abs_zero]
    exact mul_nonneg hδ (hsc i).le

private lemma hybridDiscreteFlow_norm_sub_succ_le {n : ℕ} {δ_max M_sc : ℝ}
    {atol rtol : Fin n → ℝ} {η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {N : (Fin n → ℝ) → P → (Fin n → ℝ)} {p : ℕ} {p₀ : P} {h : ℝ} {x : Fin n → ℝ}
    (hδ : 0 ≤ δ_max) (hM : 0 ≤ M_sc)
    (hsc_pos : ∀ i : Fin n, 0 < toleranceScale atol rtol η_succ h x i)
    (hsc_le : ∀ i : Fin n, toleranceScale atol rtol η_succ h x i ≤ M_sc) :
    ‖hybridDiscreteFlow norm δ_max atol rtol η_p η_succ N p p₀ h x - η_succ h x‖ ≤
      δ_max * M_sc := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hδ hM)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (hybridDiscreteFlow_sub_succ_componentwise_le hδ hsc_pos i).trans
    (mul_le_mul_of_nonneg_left (hsc_le i) hδ)

/-- Single-step local truncation error bound for `hybridDiscreteFlow` relative to `ν h x`:
`‖ν h x - hybridDiscreteFlow ... h x‖ ≤ ‖ν h x - η_succ h x‖ + δ_max * M_sc`. -/
theorem hybridDiscreteFlow_localError_le {n : ℕ} {δ_max M_sc : ℝ}
    {atol rtol : Fin n → ℝ} {ν η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {N : (Fin n → ℝ) → P → (Fin n → ℝ)} {p : ℕ} {p₀ : P} {h : ℝ} {x : Fin n → ℝ}
    (hδ : 0 ≤ δ_max) (hM : 0 ≤ M_sc)
    (hsc_pos : ∀ i : Fin n, 0 < toleranceScale atol rtol η_succ h x i)
    (hsc_le : ∀ i : Fin n, toleranceScale atol rtol η_succ h x i ≤ M_sc) :
    ‖ν h x - hybridDiscreteFlow norm δ_max atol rtol η_p η_succ N p p₀ h x‖ ≤
      ‖ν h x - η_succ h x‖ + δ_max * M_sc := by
  let Φ := hybridDiscreteFlow norm δ_max atol rtol η_p η_succ N p p₀
  have hsplit : ν h x - Φ h x = (ν h x - η_succ h x) + (η_succ h x - Φ h x) := by abel
  have htri := hsplit ▸ norm_add_le (ν h x - η_succ h x) (η_succ h x - Φ h x)
  rw [norm_sub_rev (η_succ h x) (Φ h x)] at htri
  exact htri.trans (add_le_add le_rfl (hybridDiscreteFlow_norm_sub_succ_le hδ hM hsc_pos hsc_le))

private lemma mul_geom_sum_le_gronwallEnvelope_local {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (n : ℕ) :
    h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ (n * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · have hhΛ_pos : 0 < h * Λ := mul_pos hh_pos hΛ_pos
      rw [geom_sum_eq (by linarith), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := calc
        (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
        _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

/-- Global convergence bound of order `p + 1` for `hybridTrajectory` along a flow `ν`:
whenever `η_succ h` is `L_succ`-Lipschitz, `η_succ` has local truncation error at most
`C_succ * h^(p + 2)` along `ν`, and `δ_max * M_sc ≤ C_δ * h^(p + 2)`, the global error at
step `k` satisfies
`‖hybridTrajectory ... h y₀ k - ν (k * h) x₀‖ ≤`
`exp(Λ * k * h) * ‖y₀ - x₀‖ + (C_succ + C_δ) * h^(p + 1) * gronwallEnvelope Λ (k * h)`
with `Λ = max (L_succ - 1) 0 / h`. -/
theorem hybridTrajectory_globalError_le {n : ℕ} {δ_max M_sc L_succ C_succ C_δ h : ℝ}
    {atol rtol : Fin n → ℝ} {ν η_p η_succ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {N : (Fin n → ℝ) → P → (Fin n → ℝ)} {p k : ℕ} {p₀ : P} (y₀ x₀ : Fin n → ℝ)
    (hh : 0 < h) (hδ : 0 ≤ δ_max) (hM : 0 ≤ M_sc) (hC : 0 ≤ C_succ)
    (hlip : ∀ u v : Fin n → ℝ, ‖η_succ h u - η_succ h v‖ ≤ L_succ * ‖u - v‖)
    (hflow0 : ν 0 x₀ = x₀)
    (hflow_add : ∀ m < k, ν (((m : ℝ) + 1) * h) x₀ = ν h (ν (m * h) x₀))
    (hloc : ∀ m < k, ‖ν h (ν (m * h) x₀) - η_succ h (ν (m * h) x₀)‖ ≤ C_succ * h ^ (p + 2))
    (hsc_pos : ∀ m < k, ∀ i : Fin n,
      0 < toleranceScale atol rtol η_succ h
        (hybridTrajectory norm δ_max atol rtol η_p η_succ N p p₀ h y₀ m) i)
    (hsc_le : ∀ m < k, ∀ i : Fin n,
      toleranceScale atol rtol η_succ h
        (hybridTrajectory norm δ_max atol rtol η_p η_succ N p p₀ h y₀ m) i ≤ M_sc)
    (hdisc : δ_max * M_sc ≤ C_δ * h ^ (p + 2)) :
    let Λ : ℝ := max (L_succ - 1) 0 / h
    ‖hybridTrajectory norm δ_max atol rtol η_p η_succ N p p₀ h y₀ k - ν (k * h) x₀‖ ≤
      Real.exp (Λ * (k * h)) * ‖y₀ - x₀‖ +
        (C_succ + C_δ) * h ^ (p + 1) * gronwallEnvelope Λ (k * h) := by
  intro Λ
  let Φ := hybridDiscreteFlow norm δ_max atol rtol η_p η_succ N p p₀
  have hΛ_nn : 0 ≤ Λ := div_nonneg (le_max_right _ _) hh.le
  have hL_le : L_succ ≤ 1 + h * Λ := by
    have hmax : L_succ - 1 ≤ max (L_succ - 1) 0 := le_max_left _ _
    have hmul : h * Λ = max (L_succ - 1) 0 := mul_div_cancel₀ _ hh.ne'
    linarith
  have hCδ_nn : 0 ≤ C_δ :=
    nonneg_of_mul_nonneg_left ((mul_nonneg hδ hM).trans hdisc) (pow_pos hh (p + 2))
  have hCtot_nn : 0 ≤ C_succ + C_δ := add_nonneg hC hCδ_nn
  have hgeom : ∀ m ≤ k,
      ‖hybridTrajectory norm δ_max atol rtol η_p η_succ N p p₀ h y₀ m - ν (m * h) x₀‖ ≤
        (1 + h * Λ) ^ m * ‖y₀ - x₀‖ +
          (C_succ + C_δ) * h ^ (p + 2) * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j := by
    intro m hm
    induction m with
    | zero => simp [hflow0]
    | succ r ih =>
      have hrk : r < k := Nat.lt_of_succ_le hm
      have ihr := ih hrk.le
      rw [hybridTrajectory_apply, discreteTrajectory_succ, Nat.cast_add, Nat.cast_one,
        hflow_add r hrk]
      let xr := hybridTrajectory norm δ_max atol rtol η_p η_succ N p p₀ h y₀ r
      let yr := ν (r * h) x₀
      have hsplit : Φ h xr - ν h yr =
          (Φ h xr - η_succ h xr) + (η_succ h xr - η_succ h yr) + (η_succ h yr - ν h yr) := by
        abel
      have htri1 := hsplit ▸ norm_add_le
        ((Φ h xr - η_succ h xr) + (η_succ h xr - η_succ h yr)) (η_succ h yr - ν h yr)
      have htri2 := norm_add_le (Φ h xr - η_succ h xr) (η_succ h xr - η_succ h yr)
      have h1 : ‖Φ h xr - η_succ h xr‖ ≤ δ_max * M_sc :=
        hybridDiscreteFlow_norm_sub_succ_le hδ hM (hsc_pos r hrk) (hsc_le r hrk)
      have h2 : ‖η_succ h xr - η_succ h yr‖ ≤ (1 + h * Λ) * ‖xr - yr‖ :=
        (hlip xr yr).trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
      have h3 : ‖η_succ h yr - ν h yr‖ ≤ C_succ * h ^ (p + 2) := by
        rw [norm_sub_rev]
        exact hloc r hrk
      have hstep : ‖Φ h xr - ν h yr‖ ≤
          (1 + h * Λ) * ‖xr - yr‖ + (C_succ + C_δ) * h ^ (p + 2) := by linarith
      calc
        ‖Φ h xr - ν h yr‖
            ≤ (1 + h * Λ) * ‖xr - yr‖ + (C_succ + C_δ) * h ^ (p + 2) := hstep
        _ ≤ (1 + h * Λ) * ((1 + h * Λ) ^ r * ‖y₀ - x₀‖ +
              (C_succ + C_δ) * h ^ (p + 2) * ∑ j ∈ Finset.range r, (1 + h * Λ) ^ j) +
            (C_succ + C_δ) * h ^ (p + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left ihr (by positivity)) le_rfl
        _ = (1 + h * Λ) ^ (r + 1) * ‖y₀ - x₀‖ +
              (C_succ + C_δ) * h ^ (p + 2) * ∑ j ∈ Finset.range (r + 1), (1 + h * Λ) ^ j := by
          rw [Finset.sum_range_succ']
          simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
          ring
  have hk := hgeom k le_rfl
  have hpow : (1 + h * Λ) ^ k ≤ Real.exp (Λ * (k * h)) := calc
    (1 + h * Λ) ^ k ≤ (Real.exp (h * Λ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) k
    _ = Real.exp (Λ * (k * h)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc
    ‖hybridTrajectory norm δ_max atol rtol η_p η_succ N p p₀ h y₀ k - ν (k * h) x₀‖
        ≤ (1 + h * Λ) ^ k * ‖y₀ - x₀‖ +
            (C_succ + C_δ) * h ^ (p + 1) * (h * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j) := by
          refine hk.trans_eq ?_
          rw [show p + 2 = (p + 1) + 1 by ring, pow_succ]
          ring
    _ ≤ Real.exp (Λ * (k * h)) * ‖y₀ - x₀‖ +
          (C_succ + C_δ) * h ^ (p + 1) * gronwallEnvelope Λ (k * h) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (mul_geom_sum_le_gronwallEnvelope_local hh.le hΛ_nn k)
          (mul_nonneg hCtot_nn (pow_nonneg hh.le (p + 1))))

end HybridSolver

/-! ### Example 3: Embedded Three-Stage Third-Order Heun Runge–Kutta Method -/

section EmbeddedHeunRK3

/-- Three-stage third-order explicit Runge–Kutta Butcher tableau extending Heun's method
(Example 3, `\label{exmp:embedded_heun}`):
`A = ![![0, 0, 0], ![1, 0, 0], ![1 / 4, 1 / 4, 0]]`, `b = ![1 / 6, 1 / 6, 2 / 3]`,
`c = ![0, 1, 1 / 2]`. -/
noncomputable def embeddedHeunRK3Tableau : ButcherTableau 3 where
  matrix := ![![0, 0, 0], ![1, 0, 0], ![1 / 4, 1 / 4, 0]]
  weights := ![1 / 6, 1 / 6, 2 / 3]
  nodes := ![0, 1, 1 / 2]

/-- Definitional unfolding of `embeddedHeunRK3Tableau`. -/
lemma embeddedHeunRK3Tableau_def :
    embeddedHeunRK3Tableau =
      ⟨![![0, 0, 0], ![1, 0, 0], ![1 / 4, 1 / 4, 0]],
        ![1 / 6, 1 / 6, 2 / 3], ![0, 1, 1 / 2]⟩ := rfl

/-- Upper-triangular entries `i ≤ j` of `embeddedHeunRK3Tableau.matrix` vanish. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_matrix_of_le {i j : Fin 3} (hij : i ≤ j) :
    embeddedHeunRK3Tableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [embeddedHeunRK3Tableau]

/-- Subdiagonal matrix entry `a_{10} = 1` of `embeddedHeunRK3Tableau`. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_matrix_one_zero : embeddedHeunRK3Tableau.matrix 1 0 = 1 := rfl

/-- Subdiagonal matrix entry `a_{20} = 1 / 4` of `embeddedHeunRK3Tableau`. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_matrix_two_zero :
    embeddedHeunRK3Tableau.matrix 2 0 = 1 / 4 := rfl

/-- Subdiagonal matrix entry `a_{21} = 1 / 4` of `embeddedHeunRK3Tableau`. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_matrix_two_one :
    embeddedHeunRK3Tableau.matrix 2 1 = 1 / 4 := rfl

/-- Quadrature weight `b_0 = 1 / 6` of `embeddedHeunRK3Tableau`. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_weights_zero : embeddedHeunRK3Tableau.weights 0 = 1 / 6 := rfl

/-- Quadrature weight `b_1 = 1 / 6` of `embeddedHeunRK3Tableau`. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_weights_one : embeddedHeunRK3Tableau.weights 1 = 1 / 6 := rfl

/-- Quadrature weight `b_2 = 2 / 3` of `embeddedHeunRK3Tableau`. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_weights_two : embeddedHeunRK3Tableau.weights 2 = 2 / 3 := rfl

/-- Stage node `c_0 = 0` of `embeddedHeunRK3Tableau`. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_nodes_zero : embeddedHeunRK3Tableau.nodes 0 = 0 := rfl

/-- Stage node `c_1 = 1` of `embeddedHeunRK3Tableau`. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_nodes_one : embeddedHeunRK3Tableau.nodes 1 = 1 := rfl

/-- Stage node `c_2 = 1 / 2` of `embeddedHeunRK3Tableau`. -/
@[simp, grind =]
lemma embeddedHeunRK3Tableau_nodes_two : embeddedHeunRK3Tableau.nodes 2 = 1 / 2 := rfl

/-- `embeddedHeunRK3Tableau` coincides with `shuOsherRK3Tableau`. -/
theorem embeddedHeunRK3Tableau_eq_shuOsherRK3Tableau :
    embeddedHeunRK3Tableau = shuOsherRK3Tableau := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp
  · fin_cases i <;> simp

/-- `embeddedHeunRK3Tableau` is explicit (`a_{ij} = 0` for `i ≤ j`). -/
theorem embeddedHeunRK3Tableau_isExplicit : embeddedHeunRK3Tableau.IsExplicit :=
  fun _ _ hij ↦ embeddedHeunRK3Tableau_matrix_of_le hij

/-- `embeddedHeunRK3Tableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem embeddedHeunRK3Tableau_isNodeConsistent : embeddedHeunRK3Tableau.IsNodeConsistent := by
  rw [embeddedHeunRK3Tableau_eq_shuOsherRK3Tableau]
  exact shuOsherRK3Tableau_isNodeConsistent

/-- `embeddedHeunRK3Tableau` satisfies all four order-3 Butcher conditions (`IsOrderThree`). -/
theorem embeddedHeunRK3Tableau_isOrderThree : embeddedHeunRK3Tableau.IsOrderThree := by
  rw [embeddedHeunRK3Tableau_eq_shuOsherRK3Tableau]
  exact shuOsherRK3Tableau_isOrderThree

/-- Closed-form one-step map of the 3-stage embedded Heun RK3 method (Example 3,
`\label{exmp:embedded_heun}`). -/
noncomputable def embeddedHeunRK3Step {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (h : ℝ) (x : E) : E :=
  let k₁ := f x
  let k₂ := f (x + h • k₁)
  let k₃ := f (x + (h / 4) • (k₁ + k₂))
  x + h • ((1 / 6 : ℝ) • k₁ + (1 / 6 : ℝ) • k₂ + (2 / 3 : ℝ) • k₃)

/-- Definitional unfolding of `embeddedHeunRK3Step`. -/
lemma embeddedHeunRK3Step_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (h : ℝ) :
    embeddedHeunRK3Step f h = fun x ↦
      x + h • ((1 / 6 : ℝ) • f x + (1 / 6 : ℝ) • f (x + h • f x) +
        (2 / 3 : ℝ) • f (x + (h / 4) • (f x + f (x + h • f x)))) := rfl

/-- Evaluation formula for `embeddedHeunRK3Step`. -/
@[simp, grind =]
lemma embeddedHeunRK3Step_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (h : ℝ) (x : E) :
    embeddedHeunRK3Step f h x =
      x + h • ((1 / 6 : ℝ) • f x + (1 / 6 : ℝ) • f (x + h • f x) +
        (2 / 3 : ℝ) • f (x + (h / 4) • (f x + f (x + h • f x)))) := rfl

/-- Exact stage-0 reuse between `embeddedHeunRK3Tableau` and `heunTableau`. -/
theorem embeddedHeunRK3Tableau_explicitStages_zero_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (h : ℝ) (x : E) :
    embeddedHeunRK3Tableau.explicitStages f h x 0 = heunTableau.explicitStages f h x 0 := by
  simp

/-- Exact stage-1 reuse between `embeddedHeunRK3Tableau` and `heunTableau`. -/
theorem embeddedHeunRK3Tableau_explicitStages_one_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (h : ℝ) (x : E) :
    embeddedHeunRK3Tableau.explicitStages f h x 1 = heunTableau.explicitStages f h x 1 := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
  simp [heunTableau_explicitStages_one]

/-- Stage 2 of `embeddedHeunRK3Tableau.explicitStages f h x` evaluates at the trapezoidal
midpoint predictor `x + (h / 4) • (f x + f (x + h • f x))`. -/
@[simp, grind =]
theorem embeddedHeunRK3Tableau_explicitStages_two {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (h : ℝ) (x : E) :
    embeddedHeunRK3Tableau.explicitStages f h x 2 =
      x + (h / 4) • (f x + f (x + h • f x)) := by
  have h0 : embeddedHeunRK3Tableau.explicitStages f h x 0 = x := by simp
  have h1 : embeddedHeunRK3Tableau.explicitStages f h x 1 = x + h • f x := by
    rw [embeddedHeunRK3Tableau_explicitStages_one_eq, heunTableau_explicitStages_one]
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
  simp [h0, h1]
  module

/-- `embeddedHeunRK3Tableau.explicitStep f h x` coincides with `embeddedHeunRK3Step f h x`. -/
theorem embeddedHeunRK3Tableau_explicitStep_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (h : ℝ) (x : E) :
    embeddedHeunRK3Tableau.explicitStep f h x = embeddedHeunRK3Step f h x := by
  have h0 : embeddedHeunRK3Tableau.explicitStages f h x 0 = x := by simp
  have h1 : embeddedHeunRK3Tableau.explicitStages f h x 1 = x + h • f x := by
    rw [embeddedHeunRK3Tableau_explicitStages_one_eq, heunTableau_explicitStages_one]
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_three, embeddedHeunRK3Step_apply]
  simp [h0, h1]

/-- Additive upgrade from `heunStep f h x` to `embeddedHeunRK3Step f h x` requiring only one
additional vector-field evaluation `k₃ = f (x + (h / 4) • (k₁ + k₂))`. -/
theorem embeddedHeunRK3Step_eq_heunStep_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (x : E) :
    embeddedHeunRK3Step f h x =
      heunStep f h x +
        (h / 3) • (2 • f (x + (h / 4) • (f x + f (x + h • f x))) - f x - f (x + h • f x)) := by
  rw [embeddedHeunRK3Step_apply, heunStep_apply]
  module

/-! #### Fourth-Order Local Truncation Error of `embeddedHeunRK3Step` -/

section LocalErrorOrderFour

private lemma exists_ball_bound_of_continuousAt {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {g : E → F} (x₀ : E) (hg : ContinuousAt g x₀) :
    ∃ r > 0, ∀ z ∈ Metric.ball x₀ r, ‖g z‖ ≤ ‖g x₀‖ + 1 := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg 1 zero_lt_one
  refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
  have h1 : ‖g z - g x₀‖ < 1 := by simpa [dist_eq_norm] using hr hz
  have htri := norm_add_le (g z - g x₀) (g x₀)
  rw [sub_add_cancel] at htri
  linarith

private lemma taylor_remainder_bound_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b C x : ℝ} {n : ℕ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ (n + 1) f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b)
    (hC : ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin (n + 1) f (Set.Icc a b) y‖ ≤ C) :
    ‖f x - taylorWithinEval f n (Set.Icc a b) a x‖ ≤ C * (x - a) ^ (n + 1) / (n !) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a ⟨le_rfl, hab⟩)
  rcases hx.1.eq_or_lt with rfl | hax
  · rw [taylorWithinEval_self, sub_self, norm_zero, sub_self,
      zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div]
  have hab_lt : a < b := hax.trans_le hx.2
  let s : Set ℝ := Set.Icc a b
  let F : ℕ → ℝ → E := fun k t ↦ iteratedDerivWithin k f s t
  let T : ℕ → ℝ → E := fun k u ↦ ((k ! : ℝ)⁻¹ * u ^ k) • F k (x - u)
  let S : ℕ → ℝ → E := fun k u ↦ ((k ! : ℝ)⁻¹ * u ^ k) • F (k + 1) (x - u)
  let G : ℝ → E := fun u ↦ f x - ∑ k ∈ Finset.range (n + 1), T k u
  have hmaps : ∀ u ∈ Set.Icc 0 (x - a), x - u ∈ s := fun u hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1, hx.2]⟩
  have hF_deriv : ∀ (k : ℕ) (hk : k ≤ n) (u : ℝ) (hu : u ∈ Set.Icc 0 (x - a)),
      HasDerivWithinAt (fun v ↦ F k (x - v)) ((-1 : ℝ) • F (k + 1) (x - u))
        (Set.Icc 0 (x - a)) u := by
    intro k hk u hu
    have hFk : HasDerivWithinAt (F k) (F (k + 1) (x - u)) s (x - u) := by
      dsimp only [F]
      rw [iteratedDerivWithin_succ]
      have hk_lt : (k : WithTop ℕ∞) < ((n + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.lt_succ_of_le hk
      exact (hf.differentiableOn_iteratedDerivWithin hk_lt (uniqueDiffOn_Icc hab_lt)
        (x - u) (hmaps u hu)).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun v : ℝ ↦ x - v) (-1 : ℝ) (Set.Icc 0 (x - a)) u := by
      simpa using (hasDerivWithinAt_id u (Set.Icc 0 (x - a))).const_sub x
    exact hFk.scomp u hlin hmaps
  have hT0 : ∀ u ∈ Set.Icc 0 (x - a),
      HasDerivWithinAt (T 0) (-S 0 u) (Set.Icc 0 (x - a)) u := by
    intro u hu
    have hT0_eq : T 0 = fun v ↦ F 0 (x - v) := by
      ext v; simp [T]
    rw [hT0_eq]
    refine (hF_deriv 0 (Nat.zero_le n) u hu).congr_deriv ?_
    simp [S]
  have hTsucc : ∀ (m : ℕ) (hm : m < n) (u : ℝ) (hu : u ∈ Set.Icc 0 (x - a)),
      HasDerivWithinAt (T (m + 1)) (S m u - S (m + 1) u) (Set.Icc 0 (x - a)) u := by
    intro m hm u hu
    have hc : HasDerivWithinAt (fun v : ℝ ↦ ((m + 1)! : ℝ)⁻¹ * v ^ (m + 1))
        ((m ! : ℝ)⁻¹ * u ^ m) (Set.Icc 0 (x - a)) u := by
      have hpow : HasDerivWithinAt (fun v : ℝ ↦ ((m + 1)! : ℝ)⁻¹ * v ^ (m + 1))
          (((m + 1)! : ℝ)⁻¹ * (↑(m + 1) * u ^ (m + 1 - 1))) (Set.Icc 0 (x - a)) u :=
        (hasDerivWithinAt_pow (m + 1) u).const_mul (((m + 1)! : ℝ)⁻¹)
      refine hpow.congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf]
    have hF' := hF_deriv (m + 1) hm u hu
    refine (hc.smul hF').congr_deriv ?_
    simp only [S, F]
    module
  have hsum_deriv : ∀ u ∈ Set.Icc 0 (x - a),
      HasDerivWithinAt (fun v ↦ ∑ k ∈ Finset.range (n + 1), T k v) (-S n u)
        (Set.Icc 0 (x - a)) u := by
    intro u hu
    have hsum := HasDerivWithinAt.sum (u := Finset.range (n + 1))
      (A := fun k v ↦ T k v)
      (A' := fun k ↦ if k = 0 then -S 0 u else S (k - 1) u - S k u)
      fun k hk ↦ by
        rcases k with _ | m
        · simpa using hT0 u hu
        · have hm : m < n := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk)
          simpa using hTsucc m hm u hu
    refine (hsum.congr_deriv ?_).congr
      (fun v _ ↦ (Finset.sum_apply v (Finset.range (n + 1)) T).symm)
      (Finset.sum_apply u (Finset.range (n + 1)) T).symm
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    have htele : ∑ m ∈ Finset.range n, (S m u - S (m + 1) u) = S 0 u - S n u :=
      Finset.sum_range_sub' (fun m ↦ S m u) n
    rw [htele]
    abel
  have hG : ∀ u ∈ Set.Icc 0 (x - a),
      HasDerivWithinAt G (S n u) (Set.Icc 0 (x - a)) u := by
    intro u hu
    exact ((hasDerivWithinAt_const u (Set.Icc 0 (x - a)) (f x)).sub
      (hsum_deriv u hu)).congr_deriv (by simp)
  have hG0 : G 0 = 0 := by
    simp only [G]
    rw [Finset.sum_range_succ']
    have hzero : ∑ m ∈ Finset.range n, T (m + 1) 0 = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [T, zero_pow (Nat.succ_ne_zero m)]
    rw [hzero, zero_add]
    simp [T, F, iteratedDerivWithin_zero]
  have hG_bound := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := G) (B := fun u ↦ C * u ^ (n + 1) / ((n + 1 : ℕ) * (n ! : ℝ)))
    (B' := fun u ↦ (C / (n ! : ℝ)) * u ^ n)
    (a := 0) (b := x - a)
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0])
    (fun u ↦ by
      have hpow := ((hasDerivAt_pow (n + 1) u).const_mul C).div_const
        (((n + 1 : ℕ) : ℝ) * (n ! : ℝ))
      rw [Nat.add_sub_cancel] at hpow
      refine hpow.congr_deriv ?_
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hnf : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf])
    (fun u hu ↦ by
      have hu_cc : u ∈ Set.Icc 0 (x - a) := Set.Ico_subset_Icc_self hu
      dsimp only [S]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (pow_nonneg hu.1 n))]
      have hFn := hC (x - u) (hmaps u hu_cc)
      calc
        ((n ! : ℝ)⁻¹ * u ^ n) * ‖F (n + 1) (x - u)‖
            ≤ ((n ! : ℝ)⁻¹ * u ^ n) * C :=
              mul_le_mul_of_nonneg_left hFn (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                (pow_nonneg hu.1 n))
        _ = (C / (n ! : ℝ)) * u ^ n := by ring)
    ⟨by linarith, le_rfl⟩
  have hG_end : G (x - a) = f x - taylorWithinEval f n s a x := by
    simp only [G, taylor_within_apply, T, F, sub_sub_cancel]
  rw [← hG_end]
  have hden : C * (x - a) ^ (n + 1) / ((n + 1 : ℕ) * (n ! : ℝ)) ≤
      C * (x - a) ^ (n + 1) / (n ! : ℝ) := by
    have hnum_nn : 0 ≤ C * (x - a) ^ (n + 1) :=
      mul_nonneg hC0 (pow_nonneg (by linarith) (n + 1))
    have hnf_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hn1_ge : (n ! : ℝ) ≤ (n + 1 : ℕ) * (n ! : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    exact div_le_div_of_nonneg_left hnum_nn hnf_pos hn1_ge
  exact hG_bound.trans hden

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_simpson_quartic_remainder_le {y : ℝ → E} {h M₄ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 4 y (Set.Icc 0 h))
    (hM₄ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 4 y (Set.Icc 0 h) t‖ ≤ M₄) :
    ‖y 0 + (h / 6) • iteratedDerivWithin 1 y (Set.Icc 0 h) 0 +
        (2 * h / 3) • iteratedDerivWithin 1 y (Set.Icc 0 h) (h / 2) +
        (h / 6) • iteratedDerivWithin 1 y (Set.Icc 0 h) h - y h‖ ≤
      7 / 24 * M₄ * h ^ 4 := by
  let s : Set ℝ := Set.Icc 0 h
  let Q : ℝ → E := derivWithin y s
  let P : ℝ → E := taylorWithinEval y 3 s 0
  let P' : ℝ → E := taylorWithinEval Q 2 s 0
  have hQ_cd : ContDiffOn ℝ 3 Q s := by
    have h4 : (4 : WithTop ℕ∞) = (3 : ℕ) + 1 := rfl
    exact (h4 ▸ hy).derivWithin (uniqueDiffOn_Icc hh) le_rfl
  have hQ_bound : ∀ t ∈ s, ‖iteratedDerivWithin 3 Q s t‖ ≤ M₄ := fun t ht ↦ by
    rw [← iteratedDerivWithin_succ']
    exact hM₄ t ht
  have hy_rem : ‖y h - P h‖ ≤ M₄ / 6 * h ^ 4 := by
    refine (taylor_remainder_bound_Icc hh.le hy ⟨hh.le, le_rfl⟩ hM₄).trans_eq ?_
    simp [show (3 : ℕ)! = 6 by decide]; ring
  have hQ_mid_rem : ‖Q (h / 2) - P' (h / 2)‖ ≤ M₄ / 16 * h ^ 3 := by
    refine (taylor_remainder_bound_Icc hh.le hQ_cd
      ⟨by linarith, by linarith⟩ hQ_bound).trans_eq ?_
    simp [Nat.factorial_two]; ring
  have hQ_h_rem : ‖Q h - P' h‖ ≤ M₄ / 2 * h ^ 3 := by
    refine (taylor_remainder_bound_Icc hh.le hQ_cd ⟨hh.le, le_rfl⟩ hQ_bound).trans_eq ?_
    simp [Nat.factorial_two]; ring
  have hy1_eq : ∀ t : ℝ, iteratedDerivWithin 1 y s t = Q t :=
    fun t ↦ congrFun iteratedDerivWithin_one t
  have hP_eval : ∀ t : ℝ,
      P t = y 0 + t • Q 0 + (t ^ 2 / 2) • iteratedDerivWithin 1 Q s 0 +
        (t ^ 3 / 6) • iteratedDerivWithin 2 Q s 0 := fun t ↦ by
    dsimp only [P]
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDerivWithin_zero,
      Nat.factorial_one, pow_one, one_mul, Nat.factorial_two, Nat.cast_ofNat,
      show (3 : ℕ)! = 6 by decide, hy1_eq 0]
    have hd2 : iteratedDerivWithin 2 y s 0 = iteratedDerivWithin 1 Q s 0 :=
      congrFun iteratedDerivWithin_succ' 0
    have hd3 : iteratedDerivWithin 3 y s 0 = iteratedDerivWithin 2 Q s 0 :=
      congrFun iteratedDerivWithin_succ' 0
    rw [hd2, hd3]; module
  have hP'_eval : ∀ t : ℝ,
      P' t = Q 0 + t • iteratedDerivWithin 1 Q s 0 +
        (t ^ 2 / 2) • iteratedDerivWithin 2 Q s 0 := fun t ↦ by
    dsimp only [P']
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDerivWithin_zero,
      Nat.factorial_one, pow_one, one_mul, Nat.factorial_two, Nat.cast_ofNat]
    module
  have hpoly_zero :
      y 0 + (h / 6) • Q 0 + (2 * h / 3) • P' (h / 2) + (h / 6) • P' h - P h = 0 := by
    rw [← taylorWithinEval_self y 3 s 0, ← taylorWithinEval_self Q 2 s 0]
    change P 0 + (h / 6) • P' 0 + (2 * h / 3) • P' (h / 2) + (h / 6) • P' h - P h = 0
    rw [hP_eval 0, hP_eval h, hP'_eval 0, hP'_eval (h / 2), hP'_eval h]; module
  have hsplit :
      y 0 + (h / 6) • iteratedDerivWithin 1 y s 0 +
          (2 * h / 3) • iteratedDerivWithin 1 y s (h / 2) +
          (h / 6) • iteratedDerivWithin 1 y s h - y h =
        (2 * h / 3) • (Q (h / 2) - P' (h / 2)) + (h / 6) • (Q h - P' h) - (y h - P h) := by
    rw [hy1_eq 0, hy1_eq (h / 2), hy1_eq h]
    calc
      y 0 + (h / 6) • Q 0 + (2 * h / 3) • Q (h / 2) + (h / 6) • Q h - y h
          = (y 0 + (h / 6) • Q 0 + (2 * h / 3) • Q (h / 2) + (h / 6) • Q h - y h) -
              (y 0 + (h / 6) • Q 0 + (2 * h / 3) • P' (h / 2) + (h / 6) • P' h - P h) := by
            rw [hpoly_zero, sub_zero]
      _ = (2 * h / 3) • (Q (h / 2) - P' (h / 2)) + (h / 6) • (Q h - P' h) - (y h - P h) := by
            module
  rw [hsplit]
  have htri1 := norm_sub_le
    ((2 * h / 3) • (Q (h / 2) - P' (h / 2)) + (h / 6) • (Q h - P' h)) (y h - P h)
  have htri2 := norm_add_le
    ((2 * h / 3) • (Q (h / 2) - P' (h / 2))) ((h / 6) • (Q h - P' h))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at htri2
  have hb1 : (2 * h / 3) * ‖Q (h / 2) - P' (h / 2)‖ ≤ 1 / 24 * M₄ * h ^ 4 :=
    (mul_le_mul_of_nonneg_left hQ_mid_rem (by positivity)).trans_eq (by ring)
  have hb2 : (h / 6) * ‖Q h - P' h‖ ≤ 1 / 12 * M₄ * h ^ 4 :=
    (mul_le_mul_of_nonneg_left hQ_h_rem (by positivity)).trans_eq (by ring)
  linarith

private lemma norm_sub_fderiv_le_of_convex {f : E → E} {S : Set E} {L₂ : ℝ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hf : ContDiffOn ℝ 2 f S)
    (hL₂ : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 f z‖ ≤ L₂) {u v : E} (hu : u ∈ S) (hv : v ∈ S) :
    ‖f u - f v - fderiv ℝ f v (u - v)‖ ≤ L₂ * ‖u - v‖ ^ 2 := by
  let g : ℝ → E := fun t ↦ f (v + t • (u - v))
  have hmaps : ∀ t ∈ Set.Icc (0 : ℝ) 1, v + t • (u - v) ∈ S :=
    fun t ht ↦ hS_conv.add_smul_sub_mem hv hu ht
  have hg_cd : ContDiffOn ℝ 2 g (Set.Icc 0 1) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn hmaps
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ v + s • (u - v)) (u - v) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (u - v)).const_add v
  have hg1_id : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 g (Set.Icc 0 1) t = fderiv ℝ f (v + t • (u - v)) (u - v) := by
    intro t ht
    have hfd : HasFDerivAt f (fderiv ℝ f (v + t • (u - v))) (v + t • (u - v)) :=
      ((hf.contDiffAt (hS_open.mem_nhds (hmaps t ht))).differentiableAt (by norm_num)).hasFDerivAt
    rw [iteratedDerivWithin_one]
    exact (hfd.comp_hasDerivAt t (hline t)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  have hg2_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 2 g (Set.Icc 0 1) t‖ ≤ L₂ * ‖u - v‖ ^ 2 := by
    intro t ht
    let z := v + t • (u - v)
    have hz : z ∈ S := hmaps t ht
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
      ((hf.contDiffAt (hS_open.mem_nhds hz)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)
    have hderiv_eval : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (v + s • (u - v)) (u - v))
        ((fderiv ℝ (fderiv ℝ f) z (u - v)) (u - v)) t :=
      ((hfd_diff.hasFDerivAt.comp_hasDerivAt t (hline t)).clm_apply
        (hasDerivAt_const t (u - v))).congr_deriv (by simp)
    have h2eq : iteratedDerivWithin 2 g (Set.Icc 0 1) t =
        (fderiv ℝ (fderiv ℝ f) z (u - v)) (u - v) := by
      rw [iteratedDerivWithin_succ]
      exact (hderiv_eval.hasDerivWithinAt.congr hg1_id (hg1_id t ht)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [h2eq]
    calc
      ‖(fderiv ℝ (fderiv ℝ f) z (u - v)) (u - v)‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) z (u - v)‖ * ‖u - v‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) z‖ * ‖u - v‖) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 2 f z‖ * ‖u - v‖ ^ 2 := by
            rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ f), norm_iteratedFDeriv_fderiv]; ring
      _ ≤ L₂ * ‖u - v‖ ^ 2 := mul_le_mul_of_nonneg_right (hL₂ z hz) (sq_nonneg _)
  have hrem := taylor_remainder_bound_Icc zero_le_one hg_cd ⟨zero_le_one, le_rfl⟩ hg2_bound
  have hP1 : taylorWithinEval g 1 (Set.Icc 0 1) 0 1 = f v + fderiv ℝ f v (u - v) := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDerivWithin_zero,
      Nat.factorial_one, sub_zero, pow_one, one_smul, hg1_id 0 ⟨le_rfl, zero_le_one⟩]
    simp [g]
  have hsub_eq : g 1 - taylorWithinEval g 1 (Set.Icc 0 1) 0 1 =
      f u - f v - fderiv ℝ f v (u - v) := by
    rw [hP1]; simp [g]; abel
  rw [← hsub_eq]
  exact hrem.trans_eq (by simp)

private lemma norm_fderiv_sub_le_of_convex {f : E → E} {S : Set E} {L₂ : ℝ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hf : ContDiffOn ℝ 2 f S)
    (hL₂ : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 f z‖ ≤ L₂) {u v : E} (hu : u ∈ S) (hv : v ∈ S)
    (w : E) :
    ‖fderiv ℝ f u w - fderiv ℝ f v w‖ ≤ L₂ * ‖u - v‖ * ‖w‖ := by
  have hdiff : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
    ((hf.contDiffAt (hS_open.mem_nhds hz)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hfd_bound : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L₂ := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ f), norm_iteratedFDeriv_fderiv]
    exact hL₂ z hz
  have hmv := hS_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hfd_bound hv hu
  calc
    ‖fderiv ℝ f u w - fderiv ℝ f v w‖ = ‖(fderiv ℝ f u - fderiv ℝ f v) w‖ := rfl
    _ ≤ ‖fderiv ℝ f u - fderiv ℝ f v‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (L₂ * ‖u - v‖) * ‖w‖ := mul_le_mul_of_nonneg_right hmv (norm_nonneg _)
    _ = L₂ * ‖u - v‖ * ‖w‖ := by ring

private lemma iteratedDerivWithin_two_zero_eq {f : E → E} {S : Set E} {y : ℝ → E} {h : ℝ}
    (hh : 0 < h) (hS_open : IsOpen S) (hf : ContDiffOn ℝ 2 f S) (hy0 : y 0 ∈ S)
    (hy_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t) :
    iteratedDerivWithin 2 y (Set.Icc 0 h) 0 = fderiv ℝ f (y 0) (f (y 0)) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hy1_eq : ∀ t ∈ Set.Icc 0 h, iteratedDerivWithin 1 y (Set.Icc 0 h) t = f (y t) := by
    intro t ht
    rw [iteratedDerivWithin_one]
    exact (hy_ode t ht).derivWithin (uniqueDiffOn_Icc hh t ht)
  have hf0 : HasFDerivAt f (fderiv ℝ f (y 0)) (y 0) :=
    ((hf.contDiffAt (hS_open.mem_nhds hy0)).differentiableAt (by norm_num)).hasFDerivAt
  have hcomp : HasDerivWithinAt (fun t ↦ f (y t)) (fderiv ℝ f (y 0) (f (y 0)))
      (Set.Icc 0 h) 0 :=
    hf0.comp_hasDerivWithinAt 0 (hy_ode 0 h0_mem)
  rw [iteratedDerivWithin_succ]
  exact (hcomp.congr hy1_eq (hy1_eq 0 h0_mem)).derivWithin (uniqueDiffOn_Icc hh 0 h0_mem)

/-- Fourth-order local truncation error bound `‖embeddedHeunRK3Step f h (y 0) - y h‖ ≤ C * h^4`
for `h ∈ (0, h₀]` along any `C^4` solution `y` of `y' = f ∘ y` on `[0, h]`, where `f` is `C^2` on
an open convex set `S` containing `y([0, h])` and the explicit Runge–Kutta stages `Y₁, Y₂`. -/
theorem norm_embeddedHeunRK3Step_localError_le {f : E → E} {S : Set E} {y : ℝ → E}
    {L₁ L₂ h₀ h M₁ M₂ M₃ M₄ : ℝ} (hh : h ∈ Set.Ioc 0 h₀)
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hf : ContDiffOn ℝ 2 f S)
    (hL₁ : ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ L₁)
    (hL₂ : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 f z‖ ≤ L₂)
    (hy : ContDiffOn ℝ 4 y (Set.Icc 0 h))
    (hy_S : ∀ t ∈ Set.Icc 0 h, y t ∈ S)
    (hY₁_S : y 0 + h • f (y 0) ∈ S)
    (hY₂_S : y 0 + (h / 4) • (f (y 0) + f (y 0 + h • f (y 0))) ∈ S)
    (hy_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hM₁ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 1 y (Set.Icc 0 h) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 y (Set.Icc 0 h) t‖ ≤ M₃)
    (hM₄ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 4 y (Set.Icc 0 h) t‖ ≤ M₄) :
    let C₄ : ℝ := 7 / 24 * M₄ + L₂ * M₁ * M₂ / 6 + L₂ * M₁ * (L₁ * M₁ + M₂) / 12 +
      L₁ * M₃ / 8 + L₁ * L₂ * M₁ ^ 2 / 6
    let C₅ : ℝ := L₂ * M₂ ^ 2 / 6 + L₂ * (L₁ * M₁ + M₂) ^ 2 / 24
    ‖embeddedHeunRK3Step f h (y 0) - y h‖ ≤ (C₄ + h₀ * C₅) * h ^ 4 := by
  intro C₄ C₅
  have hh_pos : 0 < h := hh.1
  let s : Set ℝ := Set.Icc 0 h
  have h0_mem : (0 : ℝ) ∈ s := ⟨le_rfl, hh_pos.le⟩
  have hmid_mem : h / 2 ∈ s := ⟨by linarith, by linarith⟩
  have hh_mem : h ∈ s := ⟨hh_pos.le, le_rfl⟩
  have hy0_S : y 0 ∈ S := hy_S 0 h0_mem
  have hymid_S : y (h / 2) ∈ S := hy_S (h / 2) hmid_mem
  have hyh_S : y h ∈ S := hy_S h hh_mem
  have hL₁_nn : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ (y 0) hy0_S)
  have hL₂_nn : 0 ≤ L₂ := (norm_nonneg _).trans (hL₂ (y 0) hy0_S)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0_mem)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0_mem)
  have hy1_eq : ∀ t ∈ s, iteratedDerivWithin 1 y s t = f (y t) := fun t ht ↦ by
    rw [iteratedDerivWithin_one]
    exact (hy_ode t ht).derivWithin (uniqueDiffOn_Icc hh_pos t ht)
  have hy2_0 : iteratedDerivWithin 2 y s 0 = fderiv ℝ f (y 0) (f (y 0)) :=
    iteratedDerivWithin_two_zero_eq hh_pos hS_open hf hy0_S hy_ode
  have hv0_norm : ‖f (y 0)‖ ≤ M₁ := by
    rw [← hy1_eq 0 h0_mem]; exact hM₁ 0 h0_mem
  have hf_lip : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ L₁ * ‖u - v‖ := fun u hu v hv ↦
    hS_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hf.contDiffAt (hS_open.mem_nhds hz)).differentiableAt (by norm_num)))
      hL₁ hv hu
  let Y₁ : E := y 0 + h • f (y 0)
  let Y₂ : E := y 0 + (h / 4) • (f (y 0) + f Y₁)
  have hyh_y0 : ‖y h - y 0‖ ≤ M₁ * h := by
    simpa using taylor_remainder_bound_Icc hh_pos.le (hy.of_le (by norm_num)) hh_mem hM₁
  have hymid_y0 : ‖y (h / 2) - y 0‖ ≤ M₁ * (h / 2) := by
    simpa using taylor_remainder_bound_Icc hh_pos.le (hy.of_le (by norm_num)) hmid_mem hM₁
  have hP1_eval : ∀ t : ℝ, taylorWithinEval y 1 s 0 t = y 0 + t • f (y 0) := fun t ↦ by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDerivWithin_zero,
      Nat.factorial_one, sub_zero, pow_one, hy1_eq 0 h0_mem]
    module
  have hY₁_err : ‖Y₁ - y h‖ ≤ M₂ * h ^ 2 := by
    have hrem1 := taylor_remainder_bound_Icc hh_pos.le (hy.of_le (by norm_num)) hh_mem hM₂
    rw [norm_sub_rev, hP1_eval h] at hrem1
    simpa using hrem1
  have hY₁_y0 : ‖Y₁ - y 0‖ ≤ M₁ * h := by
    have heq : Y₁ - y 0 = h • f (y 0) := by simp [Y₁]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
    exact (mul_le_mul_of_nonneg_left hv0_norm hh_pos.le).trans_eq (mul_comm _ _)
  have hY₂_err : ‖Y₂ - y (h / 2)‖ ≤ (L₁ * M₁ + M₂) / 4 * h ^ 2 := by
    have hmid_tay : ‖y 0 + (h / 2) • f (y 0) - y (h / 2)‖ ≤ M₂ / 4 * h ^ 2 := by
      have hrem1 := taylor_remainder_bound_Icc hh_pos.le (hy.of_le (by norm_num)) hmid_mem hM₂
      rw [norm_sub_rev, hP1_eval (h / 2)] at hrem1
      exact hrem1.trans_eq (by simp; ring)
    have hsplit2 : Y₂ - y (h / 2) =
        (h / 4) • (f Y₁ - f (y 0)) + (y 0 + (h / 2) • f (y 0) - y (h / 2)) := by
      dsimp only [Y₂]; module
    have htri := hsplit2 ▸ norm_add_le
      ((h / 4) • (f Y₁ - f (y 0))) (y 0 + (h / 2) • f (y 0) - y (h / 2))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at htri
    have hf1 : (h / 4) * ‖f Y₁ - f (y 0)‖ ≤ L₁ * M₁ / 4 * h ^ 2 :=
      (mul_le_mul_of_nonneg_left ((hf_lip Y₁ hY₁_S (y 0) hy0_S).trans
        (mul_le_mul_of_nonneg_left hY₁_y0 hL₁_nn)) (by positivity)).trans_eq (by ring)
    linarith
  let W : E := (1 / 6 : ℝ) • (Y₁ - y h) + (2 / 3 : ℝ) • (Y₂ - y (h / 2))
  have hW_bound : ‖W‖ ≤ (M₃ / 8 + L₂ * M₁ ^ 2 / 6) * h ^ 3 := by
    let P₂ : ℝ → E := taylorWithinEval y 2 s 0
    have hP₂_eval : ∀ t : ℝ,
        P₂ t = y 0 + t • f (y 0) + (t ^ 2 / 2) • fderiv ℝ f (y 0) (f (y 0)) := fun t ↦ by
      dsimp only [P₂]
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDerivWithin_zero,
        Nat.factorial_one, sub_zero, pow_one, hy1_eq 0 h0_mem, Nat.factorial_two, Nat.cast_ofNat,
        hy2_0]
      module
    have hy3 : ContDiffOn ℝ 3 y s := hy.of_le (by norm_num)
    have hrem2_h : ‖y h - P₂ h‖ ≤ M₃ / 2 * h ^ 3 :=
      (taylor_remainder_bound_Icc hh_pos.le hy3 hh_mem hM₃).trans_eq
        (by simp [Nat.factorial_two]; ring)
    have hrem2_mid : ‖y (h / 2) - P₂ (h / 2)‖ ≤ M₃ / 16 * h ^ 3 :=
      (taylor_remainder_bound_Icc hh_pos.le hy3 hmid_mem hM₃).trans_eq
        (by simp [Nat.factorial_two]; ring)
    let Rf : E := f Y₁ - f (y 0) - fderiv ℝ f (y 0) (Y₁ - y 0)
    have hRf_bound : ‖Rf‖ ≤ L₂ * M₁ ^ 2 * h ^ 2 :=
      (norm_sub_fderiv_le_of_convex hS_open hS_conv hf hL₂ hY₁_S hy0_S).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY₁_y0 2) hL₂_nn).trans_eq
          (by ring))
    have hW_eq :
        W = -(1 / 6 : ℝ) • (y h - P₂ h) + (h / 6 : ℝ) • Rf -
          (2 / 3 : ℝ) • (y (h / 2) - P₂ (h / 2)) := by
      have hRf_eq : Rf = f Y₁ - f (y 0) - h • fderiv ℝ f (y 0) (f (y 0)) := by
        dsimp only [Rf, Y₁]; rw [add_sub_cancel_left, map_smul]
      dsimp only [W, Y₁, Y₂]
      rw [hP₂_eval h, hP₂_eval (h / 2), hRf_eq]; module
    rw [hW_eq]
    have htri1 := norm_sub_le
      (-(1 / 6 : ℝ) • (y h - P₂ h) + (h / 6 : ℝ) • Rf)
      ((2 / 3 : ℝ) • (y (h / 2) - P₂ (h / 2)))
    have htri2 := norm_add_le (-(1 / 6 : ℝ) • (y h - P₂ h)) ((h / 6 : ℝ) • Rf)
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num),
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at htri2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at htri1
    have hw1 : (1 / 6 : ℝ) * ‖y h - P₂ h‖ ≤ M₃ / 12 * h ^ 3 :=
      (mul_le_mul_of_nonneg_left hrem2_h (by positivity)).trans_eq (by ring)
    have hw2 : (h / 6 : ℝ) * ‖Rf‖ ≤ L₂ * M₁ ^ 2 / 6 * h ^ 3 :=
      (mul_le_mul_of_nonneg_left hRf_bound (by positivity)).trans_eq (by ring)
    have hw3 : (2 / 3 : ℝ) * ‖y (h / 2) - P₂ (h / 2)‖ ≤ M₃ / 24 * h ^ 3 :=
      (mul_le_mul_of_nonneg_left hrem2_mid (by positivity)).trans_eq (by ring)
    linarith
  have hmain_eq : embeddedHeunRK3Step f h (y 0) - y h =
      (y 0 + (h / 6) • f (y 0) + (2 * h / 3) • f (y (h / 2)) + (h / 6) • f (y h) - y h) +
      (h / 6) • (f Y₁ - f (y h) - fderiv ℝ f (y h) (Y₁ - y h)) +
      (2 * h / 3) • (f Y₂ - f (y (h / 2)) - fderiv ℝ f (y (h / 2)) (Y₂ - y (h / 2))) +
      (h / 6) • (fderiv ℝ f (y h) (Y₁ - y h) - fderiv ℝ f (y 0) (Y₁ - y h)) +
      (2 * h / 3) •
        (fderiv ℝ f (y (h / 2)) (Y₂ - y (h / 2)) - fderiv ℝ f (y 0) (Y₂ - y (h / 2))) +
      h • fderiv ℝ f (y 0) W := by
    rw [embeddedHeunRK3Step_apply]
    change y 0 + h • ((1 / 6 : ℝ) • f (y 0) + (1 / 6 : ℝ) • f Y₁ + (2 / 3 : ℝ) • f Y₂) - y h = _
    dsimp only [W]; rw [map_add, map_smul, map_smul]; module
  rw [hmain_eq]
  have t1 : ‖y 0 + (h / 6) • f (y 0) + (2 * h / 3) • f (y (h / 2)) +
      (h / 6) • f (y h) - y h‖ ≤ 7 / 24 * M₄ * h ^ 4 := by
    rw [← hy1_eq 0 h0_mem, ← hy1_eq (h / 2) hmid_mem, ← hy1_eq h hh_mem]
    exact norm_simpson_quartic_remainder_le hh_pos hy hM₄
  have t2 : ‖(h / 6) • (f Y₁ - f (y h) - fderiv ℝ f (y h) (Y₁ - y h))‖ ≤
      L₂ * M₂ ^ 2 / 6 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      ((norm_sub_fderiv_le_of_convex hS_open hS_conv hf hL₂ hY₁_S hyh_S).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY₁_err 2) hL₂_nn))
      (by positivity)).trans_eq (by ring)
  have t3 : ‖(2 * h / 3) • (f Y₂ - f (y (h / 2)) - fderiv ℝ f (y (h / 2)) (Y₂ - y (h / 2)))‖ ≤
      L₂ * (L₁ * M₁ + M₂) ^ 2 / 24 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      ((norm_sub_fderiv_le_of_convex hS_open hS_conv hf hL₂ hY₂_S hymid_S).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY₂_err 2) hL₂_nn))
      (by positivity)).trans_eq (by ring)
  have t4 : ‖(h / 6) • (fderiv ℝ f (y h) (Y₁ - y h) - fderiv ℝ f (y 0) (Y₁ - y h))‖ ≤
      L₂ * M₁ * M₂ / 6 * h ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hyh_y0 hL₂_nn) hY₁_err (norm_nonneg _)
      (mul_nonneg hL₂_nn (mul_nonneg hM₁_nn hh_pos.le))
    exact (mul_le_mul_of_nonneg_left
      ((norm_fderiv_sub_le_of_convex hS_open hS_conv hf hL₂ hyh_S hy0_S _).trans hprod)
      (by positivity)).trans_eq (by ring)
  have t5 : ‖(2 * h / 3) •
      (fderiv ℝ f (y (h / 2)) (Y₂ - y (h / 2)) - fderiv ℝ f (y 0) (Y₂ - y (h / 2)))‖ ≤
      L₂ * M₁ * (L₁ * M₁ + M₂) / 12 * h ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hymid_y0 hL₂_nn) hY₂_err (norm_nonneg _)
      (mul_nonneg hL₂_nn (mul_nonneg hM₁_nn (by positivity)))
    exact (mul_le_mul_of_nonneg_left
      ((norm_fderiv_sub_le_of_convex hS_open hS_conv hf hL₂ hymid_S hy0_S _).trans hprod)
      (by positivity)).trans_eq (by ring)
  have t6 : ‖h • fderiv ℝ f (y 0) W‖ ≤ (L₁ * M₃ / 8 + L₁ * L₂ * M₁ ^ 2 / 6) * h ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
    have hfw := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hL₁ (y 0) hy0_S) hW_bound (norm_nonneg _) hL₁_nn)
    exact (mul_le_mul_of_nonneg_left hfw hh_pos.le).trans_eq (by ring)
  have hnorm_sum :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add t1 t2))
            t3))
          t4))
        t5))
      t6)
  have hC₅_nn : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  have h54 : h ^ 5 ≤ h₀ * h ^ 4 :=
    (pow_succ' h 4).symm ▸ mul_le_mul_of_nonneg_right hh.2 (pow_nonneg hh_pos.le 4)
  have hmul : C₅ * h ^ 5 ≤ h₀ * C₅ * h ^ 4 :=
    (mul_le_mul_of_nonneg_left h54 hC₅_nn).trans_eq (by ring)
  dsimp only [C₄, C₅] at hmul ⊢
  linarith

private lemma exists_bound_iteratedDeriv_Icc {γ : ℝ → E} (hγ : ContDiff ℝ 4 γ)
    {k : ℕ} (hk : k ≤ 4) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv k γ t‖ ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hγ.continuous_iteratedDeriv (m := k) (by exact_mod_cast hk)).continuousOn (s := Set.Icc 0 1))
  exact ⟨max B 0, le_max_right _ _, fun t ht ↦ (hB t ht).trans (le_max_left _ _)⟩

/-- The 3-stage embedded Heun Runge–Kutta step `embeddedHeunRK3Step` has order of accuracy `3`
along `TauCeti.flowOfLipschitz v hv` whenever `v : E → E` is globally Lipschitz and `C^3`. -/
theorem hasIntegratorOrder_embeddedHeunRK3Step [CompleteSpace E] {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ 3 v) :
    HasIntegratorOrder (TauCeti.flowOfLipschitz v hv) (embeddedHeunRK3Step v) 3 := by
  intro x₀
  let γ : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz v hv t x₀
  have hγ3 : ContDiff ℝ 3 γ :=
    (TauCeti.contDiff_flowOfLipschitz 2 v hv (by exact_mod_cast hv_cd)).comp
      (contDiff_id.prodMk contDiff_const)
  have hderiv_eq : deriv γ = v ∘ γ := by
    ext t; exact (TauCeti.hasDerivAt_flowOfLipschitz hv x₀ t).deriv
  have hγ4 : ContDiff ℝ 4 γ := by
    rw [show (4 : WithTop ℕ∞) = (3 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨hγ3.differentiable (by norm_num), ?_⟩
    rw [hderiv_eq]
    exact ⟨fun h ↦ by simp at h, hv_cd.comp hγ3⟩
  have hv2 : ContDiff ℝ 2 v := hv_cd.of_le (by norm_num)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    exists_ball_bound_of_continuousAt x₀ (hv2.continuous_fderiv (by norm_num)).continuousAt
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := exists_ball_bound_of_continuousAt x₀
    (hv2.continuous_iteratedFDeriv (m := 2) (by norm_num)).continuousAt
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  let L₁ : ℝ := ‖fderiv ℝ v x₀‖ + 1
  let L₂ : ℝ := ‖iteratedFDeriv ℝ 2 v x₀‖ + 1
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_bound_iteratedDeriv_Icc hγ4 (k := 1) (by norm_num)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_iteratedDeriv_Icc hγ4 (k := 2) (by norm_num)
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_bound_iteratedDeriv_Icc hγ4 (k := 3) (by norm_num)
  obtain ⟨M₄, hM₄_nn, hM₄⟩ := exists_bound_iteratedDeriv_Icc hγ4 (k := 4) (by norm_num)
  have hL₁_nn : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  have hL₂_nn : 0 ≤ L₂ := by dsimp only [L₂]; positivity
  let bound : ℝ := M₁ + (2 + (K : ℝ)) * ‖v x₀‖ + 1
  have hbound_pos : 0 < bound := by dsimp only [bound]; positivity
  let h₀ : ℝ := min 1 (r / (2 * bound))
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (div_pos hr_pos (by positivity))
  have hh₀_le1 : h₀ ≤ 1 := min_le_left _ _
  have hh₀_r : h₀ * bound < r := by
    have hmul : h₀ * (2 * bound) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  have hKv_nn : 0 ≤ (2 + (K : ℝ)) * ‖v x₀‖ :=
    mul_nonneg (add_nonneg zero_le_two K.coe_nonneg) (norm_nonneg _)
  have hM₁_le : M₁ ≤ bound := by dsimp only [bound]; linarith
  have hKv_le : (2 + (K : ℝ)) * ‖v x₀‖ ≤ bound := by dsimp only [bound]; linarith
  have hv_le : ‖v x₀‖ ≤ bound :=
    (le_mul_of_one_le_left (norm_nonneg _) (by linarith [K.coe_nonneg])).trans hKv_le
  let C₄ : ℝ := 7 / 24 * M₄ + L₂ * M₁ * M₂ / 6 + L₂ * M₁ * (L₁ * M₁ + M₂) / 12 +
    L₁ * M₃ / 8 + L₁ * L₂ * M₁ ^ 2 / 6
  let C₅ : ℝ := L₂ * M₂ ^ 2 / 6 + L₂ * (L₁ * M₁ + M₂) ^ 2 / 24
  refine ⟨C₄ + h₀ * C₅, by positivity, h₀, hh₀_pos, fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_le1 : h ≤ 1 := hh.2.trans hh₀_le1
  have hb_iter : ∀ (k : ℕ) (hk : k ≤ 4) (M : ℝ)
      (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv k γ t‖ ≤ M),
      ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin k γ (Set.Icc 0 h) t‖ ≤ M := fun k hk M hM t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh_pos)
      (hγ4.contDiffAt.of_le (by exact_mod_cast hk)) ht]
    exact hM t ⟨ht.1, ht.2.trans hh_le1⟩
  have hy_ball : ∀ t ∈ Set.Icc 0 h, γ t ∈ Metric.ball x₀ r := by
    intro t ht
    have hfd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ γ s‖ ≤ M₁ := fun s hs ↦ by
      have hder : HasDerivAt γ (iteratedDeriv 1 γ s) s := by
        rw [iteratedDeriv_one]; exact (hγ4.differentiable (by norm_num) s).hasDerivAt
      rw [hder.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton]
      exact hM₁ s hs
    have hmv := (convex_Icc 0 1).norm_image_sub_le_of_norm_fderiv_le
      (fun s _ ↦ hγ4.differentiable (by norm_num) s) hfd
      ⟨le_rfl, zero_le_one⟩ ⟨ht.1, ht.2.trans hh_le1⟩
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
    have hγ0 : γ 0 = x₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz v hv) x₀
    rw [Metric.mem_ball, dist_eq_norm, ← hγ0]
    have h1 : M₁ * t ≤ M₁ * h₀ := mul_le_mul_of_nonneg_left (ht.2.trans hh.2) hM₁_nn
    have h2 : M₁ * h₀ ≤ bound * h₀ := mul_le_mul_of_nonneg_right hM₁_le hh₀_pos.le
    exact lt_of_le_of_lt (hmv.trans (h1.trans (h2.trans_eq (mul_comm bound h₀)))) hh₀_r
  have hY₁_ball : γ 0 + h • v (γ 0) ∈ Metric.ball x₀ r := by
    have hγ0 : γ 0 = x₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz v hv) x₀
    rw [hγ0, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hh_pos]
    have h1 : h * ‖v x₀‖ ≤ h₀ * ‖v x₀‖ := mul_le_mul_of_nonneg_right hh.2 (norm_nonneg _)
    have h2 : h₀ * ‖v x₀‖ ≤ h₀ * bound := mul_le_mul_of_nonneg_left hv_le hh₀_pos.le
    exact lt_of_le_of_lt (h1.trans h2) hh₀_r
  have hY₂_ball : γ 0 + (h / 4) • (v (γ 0) + v (γ 0 + h • v (γ 0))) ∈ Metric.ball x₀ r := by
    have hγ0 : γ 0 = x₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz v hv) x₀
    have hdiv_pos : 0 < h / 4 := div_pos hh_pos (by norm_num)
    rw [hγ0, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hdiv_pos]
    have hvk : ‖v (x₀ + h • v x₀)‖ ≤ ‖v x₀‖ + (K : ℝ) * ‖v x₀‖ := by
      have hdist := hv.dist_le_mul (x₀ + h • v x₀) x₀
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hh_pos] at hdist
      have htri := norm_add_le (v (x₀ + h • v x₀) - v x₀) (v x₀)
      rw [sub_add_cancel] at htri
      have hk1 : (K : ℝ) * (h * ‖v x₀‖) ≤ (K : ℝ) * (1 * ‖v x₀‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh_le1 (norm_nonneg _)) K.coe_nonneg
      linarith
    have hsum_v : ‖v x₀ + v (x₀ + h • v x₀)‖ ≤ (2 + (K : ℝ)) * ‖v x₀‖ :=
      (norm_add_le _ _).trans (by linarith)
    have h1 : (h / 4) * ‖v x₀ + v (x₀ + h • v x₀)‖ ≤ (h / 4) * ((2 + (K : ℝ)) * ‖v x₀‖) :=
      mul_le_mul_of_nonneg_left hsum_v hdiv_pos.le
    have h2 : (h / 4) * ((2 + (K : ℝ)) * ‖v x₀‖) ≤ h₀ * ((2 + (K : ℝ)) * ‖v x₀‖) :=
      mul_le_mul_of_nonneg_right (by linarith [hh.1, hh.2]) hKv_nn
    have h3 : h₀ * ((2 + (K : ℝ)) * ‖v x₀‖) ≤ h₀ * bound :=
      mul_le_mul_of_nonneg_left hKv_le hh₀_pos.le
    exact lt_of_le_of_lt (h1.trans (h2.trans h3)) hh₀_r
  have hloc := norm_embeddedHeunRK3Step_localError_le (S := Metric.ball x₀ r)
    (L₁ := L₁) (L₂ := L₂) (M₁ := M₁) (M₂ := M₂) (M₃ := M₃) (M₄ := M₄)
    hh Metric.isOpen_ball (convex_ball x₀ r) hv2.contDiffOn
    (fun z hz ↦ hr₁ z (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz)
      (min_le_left _ _))))
    (fun z hz ↦ hr₂ z (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz)
      (min_le_right _ _))))
    (hγ4.contDiffOn (s := Set.Icc 0 h)) hy_ball hY₁_ball hY₂_ball
    (fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv x₀ t).hasDerivWithinAt)
    (hb_iter 1 (by norm_num) M₁ hM₁)
    (hb_iter 2 (by norm_num) M₂ hM₂)
    (hb_iter 3 (by norm_num) M₃ hM₃)
    (hb_iter 4 (by norm_num) M₄ hM₄)
  have hγ0 : γ 0 = x₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz v hv) x₀
  rw [hγ0, norm_sub_rev] at hloc
  simpa [γ, C₄, C₅] using hloc

end LocalErrorOrderFour

end EmbeddedHeunRK3

end

end Papers.arxiv_2504_05493
