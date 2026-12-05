module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignace Bossuyt, Giovanni Samaey, Stefan
   Vandewalle, 'Convergence of the micro-macro Parareal Method for a Linear Scale-Separated
   Ornstein-Uhlenbeck SDE: extended version', arXiv:2501.19210,
   https://arxiv.org/abs/2501.19210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19210.Parareal
public import Papers.arxiv_2501_19210.SingularPerturbation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Micro-Macro Parareal Convergence for Linear Scale-Separated Multiscale ODEs

This module formalizes under standard Lean axioms the scale-separation ($\epsilon \to 0$)
convergence theory of micro-macro Parareal for linear scale-separated ODEs, following Bossuyt,
Samaey, and Vandewalle (`arXiv:2501.19210v1`):

1. **Exact Fine and Coarse Linear Step Propagators and Grid Rollout**:
   `coarseLinearMap`, `fineLinearMap`, their operator powers, exact grid rollout identities
   (`exactMicro_fineLinearMap_zero`, `pararealMacro_coarseLinearMap_zero_zero`), and the jointly
   $\mathbb{R}$-linear classical matching map `matchingClassicalJointLM`.
2. **Reusable Affine Multiscale One-Step Error Recursion Bounds**:
   Consistency (`restrictClassical_pararealMicro_eq`,
   `pararealMacroError_eq_restrictClassical_microError`), concrete one-step macro and micro error
   bounds (`affine_parareal_macroError_step_bound`, `affine_parareal_microError_step_bound`), and
   multi-iteration supremum bounds (`affine_multiscale_parareal_initLift_sup`,
   `affine_multiscale_parareal_equilibrium_sup`) for arbitrary affine propagators.
3. **Multiscale ODE Convergence under Equilibrium and Initial-Condition Lifting**:
   $O(\epsilon^{1 + \lceil k/2 \rceil})$ / $O(\epsilon^{1 + \lfloor k/2 \rfloor})$ convergence
   under conditional-equilibrium lifting (`lemma_micro_macro_convergence`),
   $O(\epsilon^{\lceil (k+1)/2 \rceil})$ / $O(\epsilon^{\lfloor (k+1)/2 \rfloor})$ convergence
   under initial-condition lifting (`lemma_no_lifting`), and non-vacuity of the regime
   $t_\epsilon^{\mathrm{BL}} < \Delta t$.

## Main declarations

* `Papers.«arxiv-2501.19210».coarseLinearMap`, `Papers.«arxiv-2501.19210».fineLinearMap`,
  `Papers.«arxiv-2501.19210».matchingClassicalJointLM`,
  `Papers.«arxiv-2501.19210».exactMicro_fineLinearMap_zero`,
  `Papers.«arxiv-2501.19210».pararealMacro_coarseLinearMap_zero_zero`.
* `Papers.«arxiv-2501.19210».restrictClassical_pararealMicro_eq`,
  `Papers.«arxiv-2501.19210».pararealMacroError_eq_restrictClassical_microError`,
  `Papers.«arxiv-2501.19210».affine_parareal_macroError_step_bound`,
  `Papers.«arxiv-2501.19210».affine_parareal_microError_step_bound`,
  `Papers.«arxiv-2501.19210».affine_multiscale_parareal_initLift_sup`,
  `Papers.«arxiv-2501.19210».affine_multiscale_parareal_equilibrium_sup`.
* `Papers.«arxiv-2501.19210».lemma_micro_macro_convergence`,
  `Papers.«arxiv-2501.19210».lemma_no_lifting`,
  `Papers.«arxiv-2501.19210».exists_eps_mem_Ioo_boundaryLayerTime_lt_div`,
  `Papers.«arxiv-2501.19210».multiscale_parareal_nonvacuous_smul_one`.

## Source correspondence

* `the_rest.tex`, lines 103–121 (Lemma 2, `\label{lemma_micro_macro_convergence}`):
  `coarseLinearMap`, `fineLinearMap`, `exactMicro_fineLinearMap_zero`,
  `pararealMacro_coarseLinearMap_zero_zero`, `lemma_micro_macro_convergence`.
* `the_rest.tex`, lines 130–235 (Lemma 3, `\label{lemma_no_lifting}`, Equations (10)–(11),
  `\label{SISC_2013_4_25}`, `\label{SISC_2013_4_23}`):
  `affine_parareal_macroError_step_bound`, `affine_parareal_microError_step_bound`,
  `affine_multiscale_parareal_initLift_sup`, `affine_multiscale_parareal_equilibrium_sup`,
  `lemma_no_lifting`.
-/

public section

namespace Papers.arxiv_2501_19210

/-! ### Part 1: Exact Fine and Coarse Linear Step Propagators and Grid Rollout -/

section StepPropagators

/-- Exact scalar linear step operator `X ↦ exp (Λ * Δt) * X` advancing the reduced slow ODE
`X' = Λ * X` over a coarse time step `Δt`. -/
noncomputable def coarseLinearMap (Λ Δt : ℝ) : ℝ →ₗ[ℝ] ℝ :=
  Real.exp (Λ * Δt) • LinearMap.id

/-- Definitional unfolding of `coarseLinearMap`. -/
theorem coarseLinearMap_def (Λ Δt : ℝ) :
    coarseLinearMap Λ Δt = Real.exp (Λ * Δt) • LinearMap.id := by rfl

/-- Evaluation of `coarseLinearMap Λ Δt` on a scalar macro state `X`. -/
@[simp, grind =]
theorem coarseLinearMap_apply (Λ Δt X : ℝ) :
    coarseLinearMap Λ Δt X = Real.exp (Λ * Δt) * X := by
  rw [coarseLinearMap_def, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

/-- Absolute value of `coarseLinearMap Λ Δt X`. -/
theorem abs_coarseLinearMap_apply (Λ Δt X : ℝ) :
    |coarseLinearMap Λ Δt X| = Real.exp (Λ * Δt) * |X| := by
  rw [coarseLinearMap_apply, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Iterated operator power `(coarseLinearMap Λ Δt ^ m) X` in terms of `Real.exp (Λ * Δt) ^ m`. -/
theorem coarseLinearMap_pow_apply_exp_pow (Λ Δt : ℝ) (m : ℕ) (X : ℝ) :
    (coarseLinearMap Λ Δt ^ m) X = Real.exp (Λ * Δt) ^ m * X := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, coarseLinearMap_apply, ih, pow_succ', mul_assoc]

/-- Iterated operator power `(coarseLinearMap Λ Δt ^ m) X` at elapsed time `m * Δt`. -/
theorem coarseLinearMap_pow_apply (Λ Δt : ℝ) (m : ℕ) (X : ℝ) :
    (coarseLinearMap Λ Δt ^ m) X = Real.exp (Λ * ((m : ℝ) * Δt)) * X := by
  rw [coarseLinearMap_pow_apply_exp_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- Absolute value of the iterated operator power `(coarseLinearMap Λ Δt ^ m) X`. -/
theorem abs_coarseLinearMap_pow_apply (Λ Δt : ℝ) (m : ℕ) (X : ℝ) :
    |(coarseLinearMap Λ Δt ^ m) X| = Real.exp (Λ * Δt) ^ m * |X| := by
  rw [coarseLinearMap_pow_apply_exp_pow, abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) _)]

/-- Exact linear step operator `u ↦ exp (Δt • multiscaleCLM a p q A ε) u` advancing the homogeneous
linear multiscale ODE over a time step `Δt`. -/
noncomputable def fineLinearMap {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε Δt : ℝ) : MicroState d →ₗ[ℝ] MicroState d :=
  (NormedSpace.exp (Δt • multiscaleCLM a p q A ε)).toLinearMap

/-- Definitional unfolding of `fineLinearMap`. -/
theorem fineLinearMap_def {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε Δt : ℝ) :
    fineLinearMap a p q A ε Δt =
      (NormedSpace.exp (Δt • multiscaleCLM a p q A ε)).toLinearMap := by rfl

/-- Evaluation of `fineLinearMap a p q A ε Δt` agrees with `multiscaleSol` at time `Δt`. -/
@[simp, grind =]
theorem fineLinearMap_apply {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε Δt : ℝ) (u : MicroState d) :
    fineLinearMap a p q A ε Δt u = multiscaleSol a p q A ε u Δt := by
  rw [fineLinearMap_def, ContinuousLinearMap.coe_coe, multiscaleSol_def]

/-- Iterated operator power `(fineLinearMap a p q A ε Δt ^ m) u` equals `multiscaleSol` at elapsed
time `m * Δt`. -/
theorem fineLinearMap_pow_apply {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε Δt : ℝ) (m : ℕ) (u : MicroState d) :
    (fineLinearMap a p q A ε Δt ^ m) u = multiscaleSol a p q A ε u ((m : ℝ) * Δt) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, fineLinearMap_apply, ← multiscaleSol_add]
      congr 1; push_cast; ring

/-- Exact sequential fine trajectory generated by `affineProp (fineLinearMap a p q A ε Δt) 0`
coincides at step `n` with `multiscaleSol` at grid time `n * Δt`. -/
theorem exactMicro_fineLinearMap_zero {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε Δt : ℝ) (u₀ : MicroState d) (n : ℕ) :
    exactMicro (affineProp (fineLinearMap a p q A ε Δt) 0) u₀ n =
      multiscaleSol a p q A ε u₀ ((n : ℝ) * Δt) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [exactMicro_succ, affineProp_zero_forcing, fineLinearMap_apply, ih, ← multiscaleSol_add]
      congr 1; push_cast; ring

/-- Zeroth-iteration macro rollout generated by `affineProp (coarseLinearMap Λ Δt) 0` coincides at
step `n` with the exact reduced trajectory `reducedSol Λ x₀ (n * Δt)`. -/
theorem pararealMacro_coarseLinearMap_zero_zero {U : Type*} (Λ Δt : ℝ) (F : ℕ → U → U)
    (R : U → ℝ) (L : ℝ → U) (matchOp : ℝ → U → U) (x₀ : ℝ) (u₀ : U) (n : ℕ) :
    pararealMacro (affineProp (coarseLinearMap Λ Δt) 0) F R L matchOp x₀ u₀ 0 n =
      reducedSol Λ x₀ ((n : ℝ) * Δt) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [pararealMacro_zero_succ, affineProp_zero_forcing, coarseLinearMap_apply, ih,
        ← reducedSol_def, ← reducedSol_add]
      congr 1; push_cast; ring

/-- Zeroth-iteration micro rollout at step `n + 1` under `affineProp (coarseLinearMap Λ Δt) 0`
equals the lift of `reducedSol Λ x₀ ((n + 1) * Δt)`. -/
theorem pararealMicro_coarseLinearMap_zero_succ {U : Type*} (Λ Δt : ℝ) (F : ℕ → U → U)
    (R : U → ℝ) (L : ℝ → U) (matchOp : ℝ → U → U) (x₀ : ℝ) (u₀ : U) (n : ℕ) :
    pararealMicro (affineProp (coarseLinearMap Λ Δt) 0) F R L matchOp x₀ u₀ 0 (n + 1) =
      L (reducedSol Λ x₀ (((n + 1 : ℕ) : ℝ) * Δt)) := by
  rw [pararealMicro_zero_succ, pararealMacro_coarseLinearMap_zero_zero]

/-- Jointly `ℝ`-linear representation `(ℝ × MicroState d) →ₗ[ℝ] MicroState d` of
`matchingClassical`, bridging `matchingClassicalCLM` to the linear-map interface of
`pararealMicroError_affine_succ_succ`. -/
def matchingClassicalJointLM (d : ℕ) : (ℝ × MicroState d) →ₗ[ℝ] MicroState d :=
  (matchingClassicalCLM d).toLinearMap

/-- Definitional unfolding of `matchingClassicalJointLM`. -/
theorem matchingClassicalJointLM_def (d : ℕ) :
    matchingClassicalJointLM d = (matchingClassicalCLM d).toLinearMap := by rfl

/-- Evaluation of `matchingClassicalJointLM` on a macro-micro pair `p = (X, v)`. -/
@[simp, grind =]
theorem matchingClassicalJointLM_apply {d : ℕ} (p : ℝ × MicroState d) :
    matchingClassicalJointLM d p = matchingClassical p.1 p.2 := by
  rw [matchingClassicalJointLM_def, ContinuousLinearMap.coe_coe, matchingClassicalCLM_apply]

/-- Pointwise bridge `matchingClassical X v = matchingClassicalJointLM d (X, v)`. -/
theorem matchingClassical_eq_jointLM {d : ℕ} (X : ℝ) (v : MicroState d) :
    matchingClassical X v = matchingClassicalJointLM d (X, v) := by
  simp

end StepPropagators

/-! ### Part 2: Reusable Affine Multiscale One-Step Error Recursion Bounds -/

section AffineMultiscaleBounds

/-- Classical coupling consistency: whenever `x₀ = restrictClassical u₀` and `L` is a right inverse
of `restrictClassical`, restricting the Parareal micro iterate recovers the macro iterate at every
`(k, n)`. -/
theorem restrictClassical_pararealMicro_eq {d : ℕ} (C_prop : ℕ → ℝ → ℝ)
    (F_prop : ℕ → MicroState d → MicroState d) (L : ℝ → MicroState d) (x₀ : ℝ)
    (u₀ : MicroState d) (hX₀ : x₀ = restrictClassical u₀)
    (hRL : ∀ X, restrictClassical (L X) = X) (k n : ℕ) :
    restrictClassical
        (pararealMicro C_prop F_prop (restrictClassicalCLM d).toLinearMap L
          matchingClassical x₀ u₀ k n) =
      pararealMacro C_prop F_prop (restrictClassicalCLM d).toLinearMap L
        matchingClassical x₀ u₀ k n := by
  simpa using restrict_pararealMicro_eq_pararealMacro C_prop F_prop
    (restrictClassicalCLM d).toLinearMap L matchingClassical x₀ u₀
    (by simpa using hX₀) (fun X ↦ by simpa using hRL X) (fun X v ↦ by simp) k n

/-- Under consistent initial data `x₀ = restrictClassical u₀` and right-inverse lifting
`restrictClassical (L X) = X`, the macro error equals `restrictClassical` applied to the micro
error at every `(k, n)`. -/
theorem pararealMacroError_eq_restrictClassical_microError {d : ℕ} (C_prop : ℕ → ℝ → ℝ)
    (F_prop : ℕ → MicroState d → MicroState d) (L : ℝ → MicroState d) (x₀ : ℝ)
    (u₀ : MicroState d) (hX₀ : x₀ = restrictClassical u₀)
    (hRL : ∀ X, restrictClassical (L X) = X) (k n : ℕ) :
    pararealMacroError C_prop F_prop (restrictClassicalCLM d).toLinearMap L
        matchingClassical x₀ u₀ k n =
      restrictClassical
        (pararealMicroError C_prop F_prop (restrictClassicalCLM d).toLinearMap L
          matchingClassical x₀ u₀ k n) := by
  simpa using pararealMacroError_eq_restrict_pararealMicroError C_prop F_prop
    (restrictClassicalCLM d).toLinearMap L matchingClassical x₀ u₀
    (by simpa using hX₀) (fun X ↦ by simpa using hRL X) (fun X v ↦ by simp) k n

/-- Concrete one-step macro error bound for affine multiscale Parareal: if the homogeneous fine
step operator `A_F` approximates `exp (Λ * Δt) * restrictClassical w` within
`C₁ * ε * (|restrictClassical w| + ‖w‖)`, then for every iteration `k` and step `1 ≤ n`,
`|E_n^{k+1}|` is bounded by the `exp (Λ * Δt)`-weighted sum of `|E_p^k| + ‖e_p^k‖` over
`1 ≤ p < n`, completely independent of the inhomogeneous forcing terms `B_C` and `B_F`. -/
theorem affine_parareal_macroError_step_bound {d : ℕ} {C₁ ε : ℝ} (Λ Δt : ℝ)
    (B_C : ℕ → ℝ) (A_F : MicroState d →ₗ[ℝ] MicroState d) (B_F : ℕ → MicroState d)
    (L : ℝ → MicroState d) (x₀ : ℝ) (u₀ : MicroState d)
    (hX₀ : x₀ = restrictClassical u₀) (hRL : ∀ X, restrictClassical (L X) = X)
    (hModel : ∀ w : MicroState d,
      |restrictClassical (A_F w) - Real.exp (Λ * Δt) * restrictClassical w| ≤
        C₁ * ε * (|restrictClassical w| + ‖w‖))
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let C_prop := affineProp (coarseLinearMap Λ Δt) B_C
    let F_prop := affineProp A_F B_F
    let R_lm := (restrictClassicalCLM d).toLinearMap
    |pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ (k + 1) n| ≤
      C₁ * ε * ∑ p ∈ Finset.Ico 1 n,
        Real.exp (Λ * Δt) ^ (n - 1 - p) *
          (|pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k p| +
            ‖pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k p‖) := by
  dsimp only
  set C_prop := affineProp (coarseLinearMap Λ Δt) B_C
  set F_prop := affineProp A_F B_F
  set R_lm := (restrictClassicalCLM d).toLinearMap
  rw [pararealMacroError_affine_succ_eq_second (coarseLinearMap Λ Δt) B_C A_F B_F R_lm L
    matchingClassical x₀ u₀ k hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  set e_kp := pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k p
  set E_kp := pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k p
  have hE_eq : E_kp = restrictClassical e_kp :=
    pararealMacroError_eq_restrictClassical_microError C_prop F_prop L x₀ u₀ hX₀ hRL k p
  rw [abs_coarseLinearMap_pow_apply]
  have hinner : |R_lm (A_F e_kp) - coarseLinearMap Λ Δt E_kp| ≤
      C₁ * ε * (|E_kp| + ‖e_kp‖) := by
    rw [restrictClassicalCLM_toLinearMap_apply, coarseLinearMap_apply, hE_eq]
    exact hModel e_kp
  calc
    Real.exp (Λ * Δt) ^ (n - 1 - p) * |R_lm (A_F e_kp) - coarseLinearMap Λ Δt E_kp|
      ≤ Real.exp (Λ * Δt) ^ (n - 1 - p) * (C₁ * ε * (|E_kp| + ‖e_kp‖)) :=
        mul_le_mul_of_nonneg_left hinner (pow_nonneg (Real.exp_pos _).le _)
    _ = C₁ * ε * (Real.exp (Λ * Δt) ^ (n - 1 - p) * (|E_kp| + ‖e_kp‖)) := by ring

/-- Variant of `affine_parareal_macroError_step_bound` accepting a single-step homogeneous model
error hypothesis formulated with `‖fastProjClassical w‖` in place of `‖w‖`. -/
theorem affine_parareal_macroError_step_bound_of_fastProj {d : ℕ} {C₁ ε : ℝ} (Λ Δt : ℝ)
    (B_C : ℕ → ℝ) (A_F : MicroState d →ₗ[ℝ] MicroState d) (B_F : ℕ → MicroState d)
    (L : ℝ → MicroState d) (x₀ : ℝ) (u₀ : MicroState d)
    (hC₁ : 0 ≤ C₁) (hε : 0 ≤ ε)
    (hX₀ : x₀ = restrictClassical u₀) (hRL : ∀ X, restrictClassical (L X) = X)
    (hModel : ∀ w : MicroState d,
      |restrictClassical (A_F w) - Real.exp (Λ * Δt) * restrictClassical w| ≤
        C₁ * ε * (|restrictClassical w| + ‖fastProjClassical w‖))
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let C_prop := affineProp (coarseLinearMap Λ Δt) B_C
    let F_prop := affineProp A_F B_F
    let R_lm := (restrictClassicalCLM d).toLinearMap
    |pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ (k + 1) n| ≤
      C₁ * ε * ∑ p ∈ Finset.Ico 1 n,
        Real.exp (Λ * Δt) ^ (n - 1 - p) *
          (|pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k p| +
            ‖pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k p‖) :=
  affine_parareal_macroError_step_bound Λ Δt B_C A_F B_F L x₀ u₀ hX₀ hRL
    (fun w ↦ (hModel w).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (norm_fastProjClassical_le_norm w) _) (mul_nonneg hC₁ hε))) k hn

/-- Concrete one-step micro error bound for affine multiscale Parareal: if the homogeneous fine
step operator satisfies the post-boundary-layer fast contraction bound
`‖fastProjClassical (A_F w)‖ ≤ C₂ * (|restrictClassical w| + ε * ‖fastProjClassical w‖)` with
`0 ≤ ε`, then for `K₂ = max C₂ 1`, every iteration `k`, and every step `1 ≤ n`,
`‖e_n^{k+1}‖ ≤ K₂ * (|E_{n-1}^k| + ε * ‖e_{n-1}^k‖ + |E_n^{k+1}|)`. -/
theorem affine_parareal_microError_step_bound {d : ℕ} {C₂ ε : ℝ} (Λ Δt : ℝ)
    (B_C : ℕ → ℝ) (A_F : MicroState d →ₗ[ℝ] MicroState d) (B_F : ℕ → MicroState d)
    (L : ℝ → MicroState d) (x₀ : ℝ) (u₀ : MicroState d)
    (hε : 0 ≤ ε) (hX₀ : x₀ = restrictClassical u₀) (hRL : ∀ X, restrictClassical (L X) = X)
    (hFast : ∀ w : MicroState d,
      ‖fastProjClassical (A_F w)‖ ≤ C₂ * (|restrictClassical w| + ε * ‖fastProjClassical w‖))
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let C_prop := affineProp (coarseLinearMap Λ Δt) B_C
    let F_prop := affineProp A_F B_F
    let R_lm := (restrictClassicalCLM d).toLinearMap
    ‖pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ (k + 1) n‖ ≤
      max C₂ 1 *
        (|pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k (n - 1)| +
          ε * ‖pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k (n - 1)‖ +
          |pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ (k + 1) n|) := by
  dsimp only
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  set C_prop := affineProp (coarseLinearMap Λ Δt) B_C
  set F_prop := affineProp A_F B_F
  set R_lm := (restrictClassicalCLM d).toLinearMap
  set E_next := pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ (k + 1) (m + 1)
  set e_prev := pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k m
  set E_prev := pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k m
  have hstep := pararealMicroError_affine_succ_succ (coarseLinearMap Λ Δt) B_C A_F B_F R_lm L
    matchingClassical (matchingClassicalJointLM d) matchingClassical_eq_jointLM
    matchingClassical_restrictClassical_self x₀ u₀ k m
  dsimp only at hstep
  rw [hstep]
  have hmatch : ‖matchingClassical E_next (A_F e_prev)‖ ≤
      |E_next| + ‖fastProjClassical (A_F e_prev)‖ := by
    simpa [Real.norm_eq_abs] using norm_matchingClassical_le E_next (A_F e_prev)
  have hE_eq : restrictClassical e_prev = E_prev :=
    (pararealMacroError_eq_restrictClassical_microError C_prop F_prop L x₀ u₀ hX₀ hRL k m).symm
  have hK₂_one : 1 ≤ max C₂ 1 := le_max_right C₂ 1
  have hK₂_nn : 0 ≤ max C₂ 1 := zero_le_one.trans hK₂_one
  have hfast_bound : ‖fastProjClassical (A_F e_prev)‖ ≤
      max C₂ 1 * (|E_prev| + ε * ‖e_prev‖) := by
    calc
      ‖fastProjClassical (A_F e_prev)‖
        ≤ C₂ * (|restrictClassical e_prev| + ε * ‖fastProjClassical e_prev‖) := hFast e_prev
      _ ≤ max C₂ 1 * (|restrictClassical e_prev| + ε * ‖fastProjClassical e_prev‖) :=
          mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (by positivity)
      _ ≤ max C₂ 1 * (|E_prev| + ε * ‖e_prev‖) := by
          rw [hE_eq]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left
              (norm_fastProjClassical_le_norm e_prev) hε) _) hK₂_nn
  have hEnext_bound : |E_next| ≤ max C₂ 1 * |E_next| := by
    simpa using mul_le_mul_of_nonneg_right hK₂_one (abs_nonneg E_next)
  linarith

/-- Uniform supremum bound over `0 ≤ n ≤ N` for affine multiscale Parareal under
initial-condition-type zeroth-iteration bounds (`|E_n^0| ≤ C₀ * ε`, `‖e_n^0‖ ≤ C₀`), with explicit
`ε`-independent constant `pararealInitConst C₀ C₁ (max C₂ 1) N (Real.exp (Λ * Δt)) k`. -/
theorem affine_multiscale_parareal_initLift_sup {d : ℕ} {C₀ C₁ C₂ ε : ℝ}
    (Λ Δt : ℝ) (N : ℕ) (B_C : ℕ → ℝ) (A_F : MicroState d →ₗ[ℝ] MicroState d)
    (B_F : ℕ → MicroState d) (L : ℝ → MicroState d) (x₀ : ℝ) (u₀ : MicroState d)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hX₀ : x₀ = restrictClassical u₀) (hRL : ∀ X, restrictClassical (L X) = X)
    (hE0 : ∀ n ≤ N,
      |pararealMacroError (affineProp (coarseLinearMap Λ Δt) B_C) (affineProp A_F B_F)
        (restrictClassicalCLM d).toLinearMap L matchingClassical x₀ u₀ 0 n| ≤ C₀ * ε)
    (he0 : ∀ n ≤ N,
      ‖pararealMicroError (affineProp (coarseLinearMap Λ Δt) B_C) (affineProp A_F B_F)
        (restrictClassicalCLM d).toLinearMap L matchingClassical x₀ u₀ 0 n‖ ≤ C₀)
    (hModel : ∀ w : MicroState d,
      |restrictClassical (A_F w) - Real.exp (Λ * Δt) * restrictClassical w| ≤
        C₁ * ε * (|restrictClassical w| + ‖w‖))
    (hFast : ∀ w : MicroState d,
      ‖fastProjClassical (A_F w)‖ ≤ C₂ * (|restrictClassical w| + ε * ‖fastProjClassical w‖))
    (k : ℕ) :
    let C_prop := affineProp (coarseLinearMap Λ Δt) B_C
    let F_prop := affineProp A_F B_F
    let R_lm := (restrictClassicalCLM d).toLinearMap
    let C_k := pararealInitConst C₀ C₁ (max C₂ 1) N (Real.exp (Λ * Δt)) k
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (N + 1) ↦
          |pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k i.1|) ≤
      C_k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (N + 1) ↦
          ‖pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k i.1‖) ≤
      C_k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ := by
  dsimp only
  let C_prop := affineProp (coarseLinearMap Λ Δt) B_C
  let F_prop := affineProp A_F B_F
  let R_lm := (restrictClassicalCLM d).toLinearMap
  exact coupled_error_bound_initLift_sup
    (E := fun j m ↦ |pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ j m|)
    (e := fun j m ↦ ‖pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ j m‖)
    hC₀ hC₁ (lt_of_lt_of_le hC₂ (le_max_left C₂ 1)) (Real.exp_pos _).le hε.1 hε.2 hE0 he0
    (fun j ↦ ⟨by
        rw [pararealMacroError_zero_right _ _ _ _ _ _ _ (by simpa [R_lm] using hX₀), abs_zero],
      by rw [pararealMicroError_zero_right, norm_zero]⟩)
    (fun j m hm1 _ ↦ by
      have h := affine_parareal_macroError_step_bound Λ Δt B_C A_F B_F L x₀ u₀ hX₀ hRL hModel j hm1
      dsimp only at h; exact h)
    (fun j m hm1 _ ↦ by
      have h := affine_parareal_microError_step_bound Λ Δt B_C A_F B_F L x₀ u₀
        hε.1.le hX₀ hRL hFast j hm1
      dsimp only at h; exact h) k

/-- Uniform supremum bound over `0 ≤ n ≤ N` for affine multiscale Parareal under
conditional-equilibrium-type zeroth-iteration bounds (`|E_n^0| ≤ C₀ * ε`, `‖e_n^0‖ ≤ C₀ * ε`),
with explicit `ε`-independent constant
`pararealEqConst C₀ C₁ (max C₂ 1) N (Real.exp (Λ * Δt)) k`. -/
theorem affine_multiscale_parareal_equilibrium_sup {d : ℕ} {C₀ C₁ C₂ ε : ℝ}
    (Λ Δt : ℝ) (N : ℕ) (B_C : ℕ → ℝ) (A_F : MicroState d →ₗ[ℝ] MicroState d)
    (B_F : ℕ → MicroState d) (L : ℝ → MicroState d) (x₀ : ℝ) (u₀ : MicroState d)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hX₀ : x₀ = restrictClassical u₀) (hRL : ∀ X, restrictClassical (L X) = X)
    (hE0 : ∀ n ≤ N,
      |pararealMacroError (affineProp (coarseLinearMap Λ Δt) B_C) (affineProp A_F B_F)
        (restrictClassicalCLM d).toLinearMap L matchingClassical x₀ u₀ 0 n| ≤ C₀ * ε)
    (he0 : ∀ n ≤ N,
      ‖pararealMicroError (affineProp (coarseLinearMap Λ Δt) B_C) (affineProp A_F B_F)
        (restrictClassicalCLM d).toLinearMap L matchingClassical x₀ u₀ 0 n‖ ≤ C₀ * ε)
    (hModel : ∀ w : MicroState d,
      |restrictClassical (A_F w) - Real.exp (Λ * Δt) * restrictClassical w| ≤
        C₁ * ε * (|restrictClassical w| + ‖w‖))
    (hFast : ∀ w : MicroState d,
      ‖fastProjClassical (A_F w)‖ ≤ C₂ * (|restrictClassical w| + ε * ‖fastProjClassical w‖))
    (k : ℕ) :
    let C_prop := affineProp (coarseLinearMap Λ Δt) B_C
    let F_prop := affineProp A_F B_F
    let R_lm := (restrictClassicalCLM d).toLinearMap
    let C_k := pararealEqConst C₀ C₁ (max C₂ 1) N (Real.exp (Λ * Δt)) k
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (N + 1) ↦
          |pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k i.1|) ≤
      C_k * ε ^ (1 + ⌈(k : ℝ) / 2⌉₊) ∧
    Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (N + 1) ↦
          ‖pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ k i.1‖) ≤
      C_k * ε ^ (1 + ⌊(k : ℝ) / 2⌋₊) := by
  dsimp only
  let C_prop := affineProp (coarseLinearMap Λ Δt) B_C
  let F_prop := affineProp A_F B_F
  let R_lm := (restrictClassicalCLM d).toLinearMap
  exact coupled_error_bound_equilibrium_sup
    (E := fun j m ↦ |pararealMacroError C_prop F_prop R_lm L matchingClassical x₀ u₀ j m|)
    (e := fun j m ↦ ‖pararealMicroError C_prop F_prop R_lm L matchingClassical x₀ u₀ j m‖)
    hC₀ hC₁ (lt_of_lt_of_le hC₂ (le_max_left C₂ 1)) (Real.exp_pos _).le hε.1 hε.2 hE0 he0
    (fun j ↦ ⟨by
        rw [pararealMacroError_zero_right _ _ _ _ _ _ _ (by simpa [R_lm] using hX₀), abs_zero],
      by rw [pararealMicroError_zero_right, norm_zero]⟩)
    (fun j m hm1 _ ↦ by
      have h := affine_parareal_macroError_step_bound Λ Δt B_C A_F B_F L x₀ u₀ hX₀ hRL hModel j hm1
      dsimp only at h; exact h)
    (fun j m hm1 _ ↦ by
      have h := affine_parareal_microError_step_bound Λ Δt B_C A_F B_F L x₀ u₀
        hε.1.le hX₀ hRL hFast j hm1
      dsimp only at h; exact h) k

end AffineMultiscaleBounds

/-! ### Part 3: Convergence of Micro-Macro Parareal for Homogeneous Linear Multiscale ODEs -/

section MultiscaleODEConvergence

/-- Helper: coarse grid step `Δt = T / N` and positive grid times `n * Δt` (`1 ≤ n ≤ N`) lie in
both `[0, T]` and `[boundaryLayerTime μMin ε, T]` whenever `boundaryLayerTime μMin ε < Δt`. -/
private theorem gridTime_mem_intervals {μMin T ε : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hBL : boundaryLayerTime μMin ε < T / (N : ℝ)) :
    let Δt := T / (N : ℝ)
    Δt ∈ Set.Icc 0 T ∧ Δt ∈ Set.Icc (boundaryLayerTime μMin ε) T ∧
      ∀ {n : ℕ}, 1 ≤ n → n ≤ N →
        (n : ℝ) * Δt ∈ Set.Icc 0 T ∧ (n : ℝ) * Δt ∈ Set.Icc (boundaryLayerTime μMin ε) T := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hΔt_pos : 0 < T / (N : ℝ) := div_pos hT hN_pos
  have hΔt_le_T : T / (N : ℝ) ≤ T := div_le_self hT.le hN_one
  refine ⟨⟨hΔt_pos.le, hΔt_le_T⟩, ⟨hBL.le, hΔt_le_T⟩, fun {n} hn1 hnN ↦ ?_⟩
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hΔt_le_tn : T / (N : ℝ) ≤ (n : ℝ) * (T / (N : ℝ)) := by
    simpa using mul_le_mul_of_nonneg_right hn_one hΔt_pos.le
  have htn_le_T : (n : ℝ) * (T / (N : ℝ)) ≤ T :=
    (mul_le_mul_of_nonneg_right hn_le_N hΔt_pos.le).trans_eq (mul_div_cancel₀ T hN_pos.ne')
  exact ⟨⟨hΔt_pos.le.trans hΔt_le_tn, htn_le_T⟩, ⟨hBL.le.trans hΔt_le_tn, htn_le_T⟩⟩

/-- Helper: extracts pointwise singular perturbation and single-step operator bounds from
`lemma_properties_multiscale_system`. -/
private theorem exists_multiscale_step_and_traj_bounds {d : ℕ} (a : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) {μMin T : ℝ}
    (hA : HasSpectralMargin A μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀, ∀ w : MicroState d,
        let x_w := restrictClassical w
        let y_w := fastProjClassical w
        let u := multiscaleSol a p q A ε w
        let X := reducedSol (reducedLambda a p q A) x_w
        let qss := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q
        (∀ t ∈ Set.Icc 0 T,
          |restrictClassical (u t) - X t| ≤ C * ε * (|x_w| + ‖y_w - x_w • qss‖)) ∧
        (∀ t ∈ Set.Icc (boundaryLayerTime μMin ε) T,
          ‖fastProjClassical (u t)‖ ≤ C * (|x_w| + ε * ‖y_w‖)) ∧
        (∀ t ∈ Set.Icc (boundaryLayerTime μMin ε) T,
          ‖fastProjClassical (u t) - restrictClassical (u t) • qss‖ ≤
            C * ε * (|x_w| + ‖y_w‖)) := by
  obtain ⟨ε₀, hε₀_mem, C, hC_pos, hSys⟩ := lemma_properties_multiscale_system a p q A hA hT
  refine ⟨ε₀, hε₀_mem, C, hC_pos, fun ε hε w ↦ ?_⟩
  obtain ⟨_, _, hu⟩ := hSys ε hε
  obtain ⟨_, hDiff_bdd, _, _, _, hFast_bdd, _, hRes_bdd, hDiff_sup, _, hFast_sup, hRes_sup⟩ :=
    hu w
  exact ⟨fun t ht ↦ (le_csSup hDiff_bdd ⟨t, ht, rfl⟩).trans hDiff_sup,
    fun t ht ↦ (le_csSup hFast_bdd ⟨t, ht, rfl⟩).trans hFast_sup,
    fun t ht ↦ (le_csSup hRes_bdd ⟨t, ht, rfl⟩).trans hRes_sup⟩

/-- Helper: converts the quasi-steady residual slow-model bound at `Δt` into the full-norm
homogeneous single-step model error hypothesis of `affine_parareal_macroError_step_bound`. -/
private theorem fineLinearMap_model_error_le {d : ℕ} {a ε Δt C : ℝ}
    {p q : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin d) ℝ}
    (hC_pos : 0 < C) (hε_pos : 0 < ε) (w : MicroState d)
    (hDiff : |restrictClassical (multiscaleSol a p q A ε w Δt) -
        reducedSol (reducedLambda a p q A) (restrictClassical w) Δt| ≤
      C * ε * (|restrictClassical w| +
        ‖fastProjClassical w -
          restrictClassical w • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q‖)) :
    let qss := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q
    |restrictClassical (fineLinearMap a p q A ε Δt w) -
        Real.exp (reducedLambda a p q A * Δt) * restrictClassical w| ≤
      (C * (1 + ‖qss‖)) * ε * (|restrictClassical w| + ‖w‖) := by
  dsimp only
  set qss := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q
  rw [fineLinearMap_apply, ← reducedSol_def]
  have hres : |restrictClassical w| + ‖fastProjClassical w - restrictClassical w • qss‖ ≤
      (1 + ‖qss‖) * (|restrictClassical w| + ‖w‖) := by
    have htri : ‖fastProjClassical w - restrictClassical w • qss‖ ≤
        ‖w‖ + |restrictClassical w| * ‖qss‖ := by
      calc
        ‖fastProjClassical w - restrictClassical w • qss‖
          ≤ ‖fastProjClassical w‖ + ‖restrictClassical w • qss‖ := norm_sub_le _ _
        _ ≤ ‖w‖ + |restrictClassical w| * ‖qss‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add_left (norm_fastProjClassical_le_norm w) _
    have hq_w : 0 ≤ ‖qss‖ * ‖w‖ := by positivity
    linarith
  calc
    |restrictClassical (multiscaleSol a p q A ε w Δt) -
        reducedSol (reducedLambda a p q A) (restrictClassical w) Δt|
      ≤ C * ε * ((1 + ‖qss‖) * (|restrictClassical w| + ‖w‖)) :=
        hDiff.trans (mul_le_mul_of_nonneg_left hres (mul_nonneg hC_pos.le hε_pos.le))
    _ = (C * (1 + ‖qss‖)) * ε * (|restrictClassical w| + ‖w‖) := by ring

/-- Helper: zeroth-iteration macro error bound `|E_n^0| ≤ C₀ * ε` for any lifting operator `L`
when `C * (|x₀| + ‖y₀ - x₀ • qss‖) ≤ C₀`. -/
private theorem zeroth_macroError_le {d : ℕ} {a ε Δt C C₀ : ℝ} {N : ℕ}
    {p q : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin d) ℝ}
    (L : ℝ → MicroState d) (u₀ : MicroState d) (hC₀_pos : 0 < C₀) (hε_pos : 0 < ε)
    (hC_le : C * (|restrictClassical u₀| +
      ‖fastProjClassical u₀ -
        restrictClassical u₀ • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q‖) ≤ C₀)
    (hTraj : ∀ {n : ℕ}, 1 ≤ n → n ≤ N →
      |restrictClassical (multiscaleSol a p q A ε u₀ ((n : ℝ) * Δt)) -
        reducedSol (reducedLambda a p q A) (restrictClassical u₀) ((n : ℝ) * Δt)| ≤
      C * ε * (|restrictClassical u₀| +
        ‖fastProjClassical u₀ -
          restrictClassical u₀ • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q‖)) :
    ∀ n ≤ N,
      |pararealMacroError (affineProp (coarseLinearMap (reducedLambda a p q A) Δt) 0)
        (affineProp (fineLinearMap a p q A ε Δt) 0) (restrictClassicalCLM d).toLinearMap
        L matchingClassical (restrictClassical u₀) u₀ 0 n| ≤ C₀ * ε := fun n hnN ↦ by
  cases n with
  | zero =>
      rw [pararealMacroError_zero_right _ _ _ _ _ _ _ (by simp), abs_zero]; positivity
  | succ m =>
      rw [pararealMacroError_def, pararealMacro_coarseLinearMap_zero_zero,
        exactMicro_fineLinearMap_zero, restrictClassicalCLM_toLinearMap_apply, abs_sub_comm]
      refine (hTraj (Nat.le_add_left 1 m) hnN).trans ?_
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right hC_le hε_pos.le

/-- Helper: slow-fast decomposition of the zeroth-iteration micro error at step `m + 1` for any
right-inverse lifting operator `L`. -/
private theorem zeroth_microError_succ_eq {d : ℕ} (a ε Δt : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (L : ℝ → MicroState d) (hRL : ∀ X, restrictClassical (L X) = X)
    (u₀ : MicroState d) (m : ℕ) :
    let Λ := reducedLambda a p q A
    let tn := ((m + 1 : ℕ) : ℝ) * Δt
    let x₀ := restrictClassical u₀
    let u_tn := multiscaleSol a p q A ε u₀ tn
    pararealMicroError (affineProp (coarseLinearMap Λ Δt) 0)
        (affineProp (fineLinearMap a p q A ε Δt) 0) (restrictClassicalCLM d).toLinearMap
        L matchingClassical x₀ u₀ 0 (m + 1) =
      mkMicroState (reducedSol Λ x₀ tn - restrictClassical u_tn)
        (fastProjClassical (L (reducedSol Λ x₀ tn)) - fastProjClassical u_tn) ∧
    pararealMacroError (affineProp (coarseLinearMap Λ Δt) 0)
        (affineProp (fineLinearMap a p q A ε Δt) 0) (restrictClassicalCLM d).toLinearMap
        L matchingClassical x₀ u₀ 0 (m + 1) =
      reducedSol Λ x₀ tn - restrictClassical u_tn := by
  dsimp only
  refine ⟨microState_ext ?_ ?_, ?_⟩
  · rw [pararealMicroError_def, restrictClassical_sub, pararealMicro_coarseLinearMap_zero_succ,
      exactMicro_fineLinearMap_zero, hRL, restrictClassical_mkMicroState]
  · rw [pararealMicroError_def, fastProjClassical_sub, pararealMicro_coarseLinearMap_zero_succ,
      exactMicro_fineLinearMap_zero, fastProjClassical_mkMicroState]
  · rw [pararealMacroError_def, pararealMacro_coarseLinearMap_zero_zero,
      exactMicro_fineLinearMap_zero, restrictClassicalCLM_toLinearMap_apply]

/-- **Convergence of micro-macro Parareal under conditional-equilibrium lifting.**
For the homogeneous linear multiscale ODE system with spectral margin `HasSpectralMargin A μMin`
on `[0, T]` (`0 < T`), coupled with the exact reduced coarse propagator via `restrictClassical`,
`matchingClassical`, and `equilibriumLift A q`, there exists `ε₀ ∈ (0, 1)` depending only on
`a, p, q, A, μMin, T` such that for every coarse grid `N > 0` (`Δt = T / N`), initial micro state
`u₀` (`x₀ = restrictClassical u₀`), and iteration `k`, there exists `C_k > 0` independent of `ε`
such that whenever `ε ∈ (0, ε₀)` and `boundaryLayerTime μMin ε < Δt`,
`sup_{0 ≤ n ≤ N} |E_n^k| ≤ C_k * ε ^ (1 + ⌈k / 2⌉₊)` and
`sup_{0 ≤ n ≤ N} ‖e_n^k‖ ≤ C_k * ε ^ (1 + ⌊k / 2⌋₊)`. -/
theorem lemma_micro_macro_convergence {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) {μMin T : ℝ} (hA : HasSpectralMargin A μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (N : ℕ), 0 < N →
        let Δt := T / (N : ℝ)
        ∀ (u₀ : MicroState d),
          let x₀ := restrictClassical u₀
          ∀ (k : ℕ),
            ∃ C_k : ℝ, 0 < C_k ∧
              ∀ ε ∈ Set.Ioo 0 ε₀, boundaryLayerTime μMin ε < Δt →
                let C_prop := affineProp (coarseLinearMap (reducedLambda a p q A) Δt) 0
                let F_prop := affineProp (fineLinearMap a p q A ε Δt) 0
                let R_lm := (restrictClassicalCLM d).toLinearMap
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      |pararealMacroError C_prop F_prop R_lm (equilibriumLift A q)
                        matchingClassical x₀ u₀ k i.1|) ≤
                  C_k * ε ^ (1 + ⌈(k : ℝ) / 2⌉₊) ∧
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      ‖pararealMicroError C_prop F_prop R_lm (equilibriumLift A q)
                        matchingClassical x₀ u₀ k i.1‖) ≤
                  C_k * ε ^ (1 + ⌊(k : ℝ) / 2⌋₊) := by
  obtain ⟨ε₀, hε₀_mem, C, hC_pos, hSys⟩ := exists_multiscale_step_and_traj_bounds a p q A hA hT
  refine ⟨ε₀, hε₀_mem, fun N hN u₀ k ↦ ?_⟩
  set Δt := T / (N : ℝ); set x₀ := restrictClassical u₀; set y₀ := fastProjClassical u₀
  set qss := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q; set Λ := reducedLambda a p q A
  let C₀ : ℝ := C * ((1 + ‖qss‖) * (|x₀| + ‖y₀ - x₀ • qss‖) + (|x₀| + ‖y₀‖) + 1)
  let C₁ : ℝ := C * (1 + ‖qss‖)
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    have h1 : 0 ≤ (1 + ‖qss‖) * (|x₀| + ‖y₀ - x₀ • qss‖) := by positivity
    have h2 : 0 ≤ |x₀| + ‖y₀‖ := by positivity
    exact mul_pos hC_pos (by linarith)
  have hC₁_pos : 0 < C₁ := mul_pos hC_pos (by positivity)
  refine ⟨pararealEqConst C₀ C₁ (max C 1) N (Real.exp (Λ * Δt)) k,
    pararealEqConst_pos hC₀_pos hC₁_pos (lt_of_lt_of_le hC_pos (le_max_left C 1)) N _ k,
    fun ε hε hBL ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε.2.trans hε₀_mem.2⟩
  obtain ⟨hΔt_Icc, hΔt_BL, htn_mem⟩ := gridTime_mem_intervals hT hN hBL
  have hC_le : C * (|x₀| + ‖y₀ - x₀ • qss‖) ≤ C₀ := by
    dsimp [C₀]
    have hq : 0 ≤ ‖qss‖ * (|x₀| + ‖y₀ - x₀ • qss‖) := by positivity
    have hxy : 0 ≤ |x₀| + ‖y₀‖ := by positivity
    nlinarith [hC_pos.le]
  have hE0 := zeroth_macroError_le (Δt := Δt) (equilibriumLift A q) u₀ hC₀_pos hε_pos hC_le
    fun hn1 hnN ↦ (hSys ε hε u₀).1 _ (htn_mem hn1 hnN).1
  have he0 : ∀ n ≤ N,
      ‖pararealMicroError (affineProp (coarseLinearMap Λ Δt) 0)
        (affineProp (fineLinearMap a p q A ε Δt) 0) (restrictClassicalCLM d).toLinearMap
        (equilibriumLift A q) matchingClassical x₀ u₀ 0 n‖ ≤ C₀ * ε := fun n hnN ↦ by
    cases n with
    | zero => rw [pararealMicroError_zero_right, norm_zero]; positivity
    | succ m =>
        have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
        let tn := ((m + 1 : ℕ) : ℝ) * Δt
        let u_tn := multiscaleSol a p q A ε u₀ tn
        let E0_n := reducedSol Λ x₀ tn - restrictClassical u_tn
        have herr := (zeroth_microError_succ_eq a ε Δt p q A (equilibriumLift A q)
          (restrictClassical_equilibriumLift A q) u₀ m).1
        rw [herr, fastProjClassical_equilibriumLift]
        have hfast_rew : reducedSol Λ x₀ tn • qss - fastProjClassical u_tn =
            E0_n • qss - (fastProjClassical u_tn - restrictClassical u_tn • qss) := by
          change reducedSol Λ x₀ tn • qss - fastProjClassical u_tn =
            (reducedSol Λ x₀ tn - restrictClassical u_tn) • qss - _
          rw [sub_smul]; abel
        change ‖mkMicroState E0_n (reducedSol Λ x₀ tn • qss - fastProjClassical u_tn)‖ ≤ C₀ * ε
        rw [hfast_rew]
        have hmk := norm_mkMicroState_le E0_n
          (E0_n • qss - (fastProjClassical u_tn - restrictClassical u_tn • qss))
        have hsub : ‖E0_n • qss - (fastProjClassical u_tn - restrictClassical u_tn • qss)‖ ≤
            |E0_n| * ‖qss‖ + ‖fastProjClassical u_tn - restrictClassical u_tn • qss‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le (E0_n • qss)
            (fastProjClassical u_tn - restrictClassical u_tn • qss)
        have hE0_m : |E0_n| ≤ C * ε * (|x₀| + ‖y₀ - x₀ • qss‖) := by
          change |reducedSol Λ x₀ tn - restrictClassical u_tn| ≤ _
          rw [abs_sub_comm]; exact (hSys ε hε u₀).1 tn (htn_mem hm1 hnN).1
        have hRes_m : ‖fastProjClassical u_tn - restrictClassical u_tn • qss‖ ≤
            C * ε * (|x₀| + ‖y₀‖) := (hSys ε hε u₀).2.2 tn (htn_mem hm1 hnN).2
        have hmul := mul_le_mul_of_nonneg_left hE0_m (by positivity : 0 ≤ 1 + ‖qss‖)
        have hce : 0 ≤ C * ε := by positivity
        refine hmk.trans ?_; dsimp [C₀]; linarith
  exact affine_multiscale_parareal_equilibrium_sup Λ Δt N 0 (fineLinearMap a p q A ε Δt) 0
    (equilibriumLift A q) x₀ u₀ hC₀_pos hC₁_pos hC_pos hε_Ioo rfl
    (restrictClassical_equilibriumLift A q) hE0 he0
    (fun w ↦ fineLinearMap_model_error_le hC_pos hε_pos w ((hSys ε hε w).1 Δt hΔt_Icc))
    (fun w ↦ by rw [fineLinearMap_apply]; exact (hSys ε hε w).2.1 Δt hΔt_BL) k

/-- **Convergence of micro-macro Parareal under initial-condition lifting.**
For the homogeneous linear multiscale ODE system with spectral margin `HasSpectralMargin A μMin`
on `[0, T]` (`0 < T`), coupled with the exact reduced coarse propagator via `restrictClassical`,
`matchingClassical`, and `initLift (fastProjClassical u₀)`, there exists `ε₀ ∈ (0, 1)` depending
only on `a, p, q, A, μMin, T` such that for every coarse grid `N > 0` (`Δt = T / N`), initial
micro state `u₀` (`x₀ = restrictClassical u₀`, `y₀ = fastProjClassical u₀`), and iteration `k`,
there exists `C_k > 0` independent of `ε` such that whenever `ε ∈ (0, ε₀)` and
`boundaryLayerTime μMin ε < Δt`,
`sup_{0 ≤ n ≤ N} |E_n^k| ≤ C_k * ε ^ ⌈(k + 1) / 2⌉₊` and
`sup_{0 ≤ n ≤ N} ‖e_n^k‖ ≤ C_k * ε ^ ⌊(k + 1) / 2⌋₊`. -/
theorem lemma_no_lifting {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) {μMin T : ℝ} (hA : HasSpectralMargin A μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (N : ℕ), 0 < N →
        let Δt := T / (N : ℝ)
        ∀ (u₀ : MicroState d),
          let x₀ := restrictClassical u₀
          let y₀ := fastProjClassical u₀
          ∀ (k : ℕ),
            ∃ C_k : ℝ, 0 < C_k ∧
              ∀ ε ∈ Set.Ioo 0 ε₀, boundaryLayerTime μMin ε < Δt →
                let C_prop := affineProp (coarseLinearMap (reducedLambda a p q A) Δt) 0
                let F_prop := affineProp (fineLinearMap a p q A ε Δt) 0
                let R_lm := (restrictClassicalCLM d).toLinearMap
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      |pararealMacroError C_prop F_prop R_lm (initLift y₀)
                        matchingClassical x₀ u₀ k i.1|) ≤
                  C_k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      ‖pararealMicroError C_prop F_prop R_lm (initLift y₀)
                        matchingClassical x₀ u₀ k i.1‖) ≤
                  C_k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ := by
  obtain ⟨ε₀, hε₀_mem, C, hC_pos, hSys⟩ := exists_multiscale_step_and_traj_bounds a p q A hA hT
  refine ⟨ε₀, hε₀_mem, fun N hN u₀ k ↦ ?_⟩
  set Δt := T / (N : ℝ); set x₀ := restrictClassical u₀; set y₀ := fastProjClassical u₀
  set qss := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q; set Λ := reducedLambda a p q A
  let C₀ : ℝ := C * (|x₀| + ‖y₀ - x₀ • qss‖) + ‖y₀‖ + C * (|x₀| + ‖y₀‖) + 1
  let C₁ : ℝ := C * (1 + ‖qss‖)
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    have h1 : 0 ≤ C * (|x₀| + ‖y₀ - x₀ • qss‖) := by positivity
    have h2 : 0 ≤ ‖y₀‖ + C * (|x₀| + ‖y₀‖) := by positivity
    linarith
  have hC₁_pos : 0 < C₁ := mul_pos hC_pos (by positivity)
  refine ⟨pararealInitConst C₀ C₁ (max C 1) N (Real.exp (Λ * Δt)) k,
    pararealInitConst_pos hC₀_pos hC₁_pos (lt_of_lt_of_le hC_pos (le_max_left C 1)) N _ k,
    fun ε hε hBL ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_one : ε < 1 := hε.2.trans hε₀_mem.2
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_lt_one⟩
  obtain ⟨hΔt_Icc, hΔt_BL, htn_mem⟩ := gridTime_mem_intervals hT hN hBL
  have hC_le : C * (|x₀| + ‖y₀ - x₀ • qss‖) ≤ C₀ := by
    dsimp [C₀]; have hpos : 0 ≤ ‖y₀‖ + C * (|x₀| + ‖y₀‖) := by positivity
    linarith
  have hE0 := zeroth_macroError_le (Δt := Δt) (initLift y₀) u₀ hC₀_pos hε_pos hC_le
    fun hn1 hnN ↦ (hSys ε hε u₀).1 _ (htn_mem hn1 hnN).1
  have he0 : ∀ n ≤ N,
      ‖pararealMicroError (affineProp (coarseLinearMap Λ Δt) 0)
        (affineProp (fineLinearMap a p q A ε Δt) 0) (restrictClassicalCLM d).toLinearMap
        (initLift y₀) matchingClassical x₀ u₀ 0 n‖ ≤ C₀ := fun n hnN ↦ by
    cases n with
    | zero => rw [pararealMicroError_zero_right, norm_zero]; exact hC₀_pos.le
    | succ m =>
        have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
        let tn := ((m + 1 : ℕ) : ℝ) * Δt
        let u_tn := multiscaleSol a p q A ε u₀ tn
        let E0_n := reducedSol Λ x₀ tn - restrictClassical u_tn
        have herr := (zeroth_microError_succ_eq a ε Δt p q A (initLift y₀)
          (restrictClassical_initLift y₀) u₀ m).1
        rw [herr, fastProjClassical_initLift]
        change ‖mkMicroState E0_n (y₀ - fastProjClassical u_tn)‖ ≤ C₀
        have hmk := norm_mkMicroState_le E0_n (y₀ - fastProjClassical u_tn)
        have hsub := norm_sub_le y₀ (fastProjClassical u_tn)
        have hraw : |E0_n| ≤ C * ε * (|x₀| + ‖y₀ - x₀ • qss‖) := by
          change |reducedSol Λ x₀ tn - restrictClassical u_tn| ≤ _
          rw [abs_sub_comm]; exact (hSys ε hε u₀).1 tn (htn_mem hm1 hnN).1
        have hE0_m : |E0_n| ≤ C * (|x₀| + ‖y₀ - x₀ • qss‖) := by
          refine hraw.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hε_lt_one.le hC_pos.le) (by positivity)).trans_eq ?_)
          ring
        have hFast_m : ‖fastProjClassical u_tn‖ ≤ C * (|x₀| + ‖y₀‖) := by
          refine ((hSys ε hε u₀).2.1 tn (htn_mem hm1 hnN).2).trans ((mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_right hε_lt_one.le (norm_nonneg y₀)) _)
            hC_pos.le).trans_eq ?_)
          ring
        refine hmk.trans ?_; dsimp [C₀]; linarith
  exact affine_multiscale_parareal_initLift_sup Λ Δt N 0 (fineLinearMap a p q A ε Δt) 0
    (initLift y₀) x₀ u₀ hC₀_pos hC₁_pos hC_pos hε_Ioo rfl
    (restrictClassical_initLift y₀) hE0 he0
    (fun w ↦ fineLinearMap_model_error_le hC_pos hε_pos w ((hSys ε hε w).1 Δt hΔt_Icc))
    (fun w ↦ by rw [fineLinearMap_apply]; exact (hSys ε hε w).2.1 Δt hΔt_BL) k

/-! #### Non-Vacuity of the Post-Boundary-Layer Coarse Grid Regime -/

/-- For any positive spectral margin `0 < μMin`, time horizon `0 < T`, threshold `0 < ε₀`, and
coarse grid size `0 < N` (`Δt = T / N`), there exists a nonempty open sub-interval
`(0, ε_grid) ⊆ (0, ε₀)` on which `0 < boundaryLayerTime μMin ε < T / N`. -/
theorem exists_interval_boundaryLayerTime_lt_div {μMin T ε₀ : ℝ} {N : ℕ}
    (hμ : 0 < μMin) (hT : 0 < T) (hε₀ : 0 < ε₀) (hN : 0 < N) :
    ∃ ε_grid > 0, ε_grid ≤ ε₀ ∧
      ∀ ε ∈ Set.Ioo 0 ε_grid,
        0 < boundaryLayerTime μMin ε ∧ boundaryLayerTime μMin ε < T / (N : ℝ) := by
  have hΔt : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  obtain ⟨ε₁, hε₁_mem, hε₁_bl⟩ := exists_boundaryLayerTime_lt hμ hΔt
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁_mem.1, min_le_left ε₀ ε₁, fun ε hε ↦ ?_⟩
  exact hε₁_bl ε ⟨hε.1, hε.2.trans_le (min_le_right ε₀ ε₁)⟩

/-- For any `0 < μMin`, `0 < T`, `0 < ε₀`, and `0 < N` (`Δt = T / N`), there exists
`ε ∈ Set.Ioo 0 ε₀` satisfying `0 < boundaryLayerTime μMin ε` and
`boundaryLayerTime μMin ε < T / N`. -/
theorem exists_eps_mem_Ioo_boundaryLayerTime_lt_div {μMin T ε₀ : ℝ} {N : ℕ}
    (hμ : 0 < μMin) (hT : 0 < T) (hε₀ : 0 < ε₀) (hN : 0 < N) :
    ∃ ε ∈ Set.Ioo 0 ε₀,
      0 < boundaryLayerTime μMin ε ∧ boundaryLayerTime μMin ε < T / (N : ℝ) := by
  obtain ⟨ε_grid, hεg_pos, hεg_le, hεg⟩ :=
    exists_interval_boundaryLayerTime_lt_div hμ hT hε₀ hN
  have hmid : ε_grid / 2 ∈ Set.Ioo 0 ε_grid := ⟨half_pos hεg_pos, half_lt_self hεg_pos⟩
  exact ⟨ε_grid / 2, ⟨hmid.1, hmid.2.trans_le hεg_le⟩, hεg (ε_grid / 2) hmid⟩

/-- Intended-domain joint non-vacuity check: for any fast dimension `d`, positive fast decay rate
`0 < μ` (`A = μ • 1`), coupling parameters `(a, p, q)`, horizon `0 < T`, coarse grid `0 < N`,
initial state `u₀`, and iteration `k`, there exist `C_eq > 0`, `C_init > 0`, and `ε ∈ (0, 1)` such
that `boundaryLayerTime μ ε < T / N` and both equilibrium-lifting and initial-condition-lifting
terminal-step Parareal errors at `n = N` satisfy their respective scale-separation bounds. -/
theorem multiscale_parareal_nonvacuous_smul_one {d : ℕ} (a : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (u₀ : MicroState d) (k : ℕ) :
    let A : Matrix (Fin d) (Fin d) ℝ := μ • 1
    let Δt := T / (N : ℝ)
    ∃ C_eq > 0, ∃ C_init > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      boundaryLayerTime μ ε < Δt ∧
      |pararealMacroError (affineProp (coarseLinearMap (reducedLambda a p q A) Δt) 0)
          (affineProp (fineLinearMap a p q A ε Δt) 0) (restrictClassicalCLM d).toLinearMap
          (equilibriumLift A q) matchingClassical (restrictClassical u₀) u₀ k N| ≤
        C_eq * ε ^ (1 + ⌈(k : ℝ) / 2⌉₊) ∧
      ‖pararealMicroError (affineProp (coarseLinearMap (reducedLambda a p q A) Δt) 0)
          (affineProp (fineLinearMap a p q A ε Δt) 0) (restrictClassicalCLM d).toLinearMap
          (initLift (fastProjClassical u₀)) matchingClassical (restrictClassical u₀) u₀ k N‖ ≤
        C_init * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ := by
  dsimp only
  have hA : HasSpectralMargin (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) μ :=
    HasSpectralMargin.smul_one hμ
  obtain ⟨ε₁, hε₁_mem, hEq⟩ := lemma_micro_macro_convergence a p q _ hA hT
  obtain ⟨ε₂, hε₂_mem, hInit⟩ := lemma_no_lifting a p q _ hA hT
  obtain ⟨C_eq, hCeq_pos, hCeq_b⟩ := hEq N hN u₀ k
  obtain ⟨C_init, hCinit_pos, hCinit_b⟩ := hInit N hN u₀ k
  obtain ⟨ε, hε_min, _, hBL⟩ :=
    exists_eps_mem_Ioo_boundaryLayerTime_lt_div hμ hT (lt_min hε₁_mem.1 hε₂_mem.1) hN
  have hε_lt₁ : ε < ε₁ := hε_min.2.trans_le (min_le_left ε₁ ε₂)
  have hε_lt₂ : ε < ε₂ := hε_min.2.trans_le (min_le_right ε₁ ε₂)
  let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have hmem : iN ∈ Finset.univ := Finset.mem_univ iN
  have hb_eq := (Finset.le_sup'
    (f := fun i : Fin (N + 1) ↦
      |pararealMacroError (affineProp (coarseLinearMap (reducedLambda a p q (μ • 1))
        (T / (N : ℝ))) 0) (affineProp (fineLinearMap a p q (μ • 1) ε (T / (N : ℝ))) 0)
        (restrictClassicalCLM d).toLinearMap (equilibriumLift (μ • 1) q) matchingClassical
        (restrictClassical u₀) u₀ k i.1|) hmem).trans (hCeq_b ε ⟨hε_min.1, hε_lt₁⟩ hBL).1
  have hb_init := (Finset.le_sup'
    (f := fun i : Fin (N + 1) ↦
      ‖pararealMicroError (affineProp (coarseLinearMap (reducedLambda a p q (μ • 1))
        (T / (N : ℝ))) 0) (affineProp (fineLinearMap a p q (μ • 1) ε (T / (N : ℝ))) 0)
        (restrictClassicalCLM d).toLinearMap (initLift (fastProjClassical u₀)) matchingClassical
        (restrictClassical u₀) u₀ k i.1‖) hmem).trans (hCinit_b ε ⟨hε_min.1, hε_lt₂⟩ hBL).2
  exact ⟨C_eq, hCeq_pos, C_init, hCinit_pos, ε, ⟨hε_min.1, hε_lt₁.trans hε₁_mem.2⟩,
    hBL, hb_eq, hb_init⟩

end MultiscaleODEConvergence

end Papers.arxiv_2501_19210
