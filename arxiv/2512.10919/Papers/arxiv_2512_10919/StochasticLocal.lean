module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.StoppingRenewal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.Linearization
public import Papers.arxiv_2512_10919.StochasticPreliminaries
public import Papers.arxiv_2512_10919.VariableControlStability

import Mathlib.Tactic.FinCases

/-!
# Log-Norm Stochastic Local Asymptotic Stability

Section 5.2 (beyond uniform norm contraction) and Appendix Section 8.9 of Braverman and Rodkina,
*Global stabilization of the planar Ricker system with noisy PBC* (`arXiv:2512.10919v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_10919.RickerParams.rickerRemainder`,
  `RickerParams.pbcRemainder`, `RickerParams.stochTrajectory_sub_equilibrium_succ`,
  `RickerParams.exists_uniform_pbcRemainder_bound`: Taylor remainder decomposition around
  $K = (p, q)$ and uniform quadratic bound in any norm on $\mathbb{R}^2$.
* `RickerParams.pbcJacobian_ne_zero`, `RickerParams.norm_conjCLM_pbcJacobian_pos`,
  `RickerParams.continuous_conjCLM_pbcJacobian`, `RickerParams.integrable_log_norm_pbcJacobian`,
  `RickerParams.rem_stochdet`: non-degeneracy, continuity, and integrability of
  $\ln \|J_{\alpha + \ell \xi_n, \beta + \bar\ell \chi_n}\|$, and negative expected log-norm under
  uniform contraction.
* `Papers.arxiv_2512_10919.backward_log_sum_not_implied_by_forward_prefix_bounds`,
  `RickerParams.exists_exp_decay_of_log_sum_bounds`: explicit refutation of the literal
  sliding-product bound in Appendix Section 8.9 and repaired deterministic induction with a tight
  prefix log-sum band.
* `RickerParams.lem_locKolmtauk`, `RickerParams.thm_locKolm_of_event`, `RickerParams.thm_locKolm`:
  repaired shifted SLLN local stability and general stopping-time stochastic local asymptotic
  stability (parts (i)(a),(b) and (ii)).

## Source correspondence

Corresponds to Section 5.2 and Appendix Section 8.9 of
`Pl_Rick_Dec_9_2025_0213_R1_clean.tex`:
* `\label{def:Tineq}`, `\label{ineq:hatC}`: `RickerParams.rickerRemainder`,
  `RickerParams.pbcRemainder`, `RickerParams.stochTrajectory_sub_equilibrium_succ`,
  `RickerParams.exists_uniform_pbcRemainder_bound`.
* `\label{as:Kolmloc}`, `\label{rem:stochdet}`:
  `RickerParams.integrable_log_norm_pbcJacobian`, `RickerParams.rem_stochdet`.
* `\label{lem:locKolmtauk}`, `\label{subsec:locKolmtauk}`:
  `RickerParams.lem_locKolmtauk`, `RickerParams.thm_locKolm_of_event`, `RickerParams.thm_locKolm`.

## Formalization Notes

* Eq. `\label{ineq:hatC}` (line 1315) prints `‖\hat G_n‖ ≤ \hat C ‖Y‖` omitting the square on
  `‖Y‖`; `RickerParams.exists_uniform_pbcRemainder_bound` proves the quadratic bound
  `M_hat * ‖e Z‖ ^ 2`.
* Appendix Section 8.9 (line 2791) claims backward products `∏_{j=0}^i ‖J(n+1-j)‖ ≤ e^{-i ν / 2}`
  from the forward prefix band `(-3 ν r / 2, -ν r / 2)` in `\label{def:POgamk}`
  (`backward_log_sum_not_implied_by_forward_prefix_bounds` refutes this even for nonpositive
  log-norms). Using the tight SLLN band `(-ν ± ε) r` with `ε = μ_rate / 4` and
  `μ_rate = min 1 (ν / 4)` from `lem_Kolm` repairs `RickerParams.lem_locKolmtauk` and
  `RickerParams.thm_locKolm` without requiring `N > 2 ln 3 / ν - 1`.
-/

public section

namespace Papers.arxiv_2512_10919

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Matrix NNReal ProbabilityTheory Topology

section RemainderDecomposition

namespace RickerParams

variable (P : RickerParams)

/-- Uncontrolled Taylor remainder $G(Z) = T(K + Z) - K - J_{0,0} Z$ around $K = (p, q)$. -/
noncomputable def rickerRemainder (Z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  P.rickerMap (P.equilibrium + Z) - P.equilibrium - P.pbcJacobian 0 0 *ᵥ Z

/-- Definitional equation for `RickerParams.rickerRemainder`. -/
theorem rickerRemainder_def :
    P.rickerRemainder = fun Z : Fin 2 → ℝ ↦
      P.rickerMap (P.equilibrium + Z) - P.equilibrium - P.pbcJacobian 0 0 *ᵥ Z := by rfl

/-- Evaluation formula for `RickerParams.rickerRemainder`. -/
@[simp] theorem rickerRemainder_apply (Z : Fin 2 → ℝ) :
    P.rickerRemainder Z =
      P.rickerMap (P.equilibrium + Z) - P.equilibrium - P.pbcJacobian 0 0 *ᵥ Z := by rfl

/-- Controlled Taylor remainder $\hat G(\alpha, \beta, Z) = (I - \Upsilon_{\alpha,\beta}) G(Z)$
around $K = (p, q)$. -/
noncomputable def pbcRemainder (α β : ℝ) (Z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 - pbcControlMatrix α β) *ᵥ P.rickerRemainder Z

/-- Definitional equation for `RickerParams.pbcRemainder`. -/
theorem pbcRemainder_def (α β : ℝ) :
    P.pbcRemainder α β = fun Z : Fin 2 → ℝ ↦
      (1 - pbcControlMatrix α β) *ᵥ P.rickerRemainder Z := by rfl

/-- Evaluation formula for `RickerParams.pbcRemainder`. -/
@[simp] theorem pbcRemainder_apply (α β : ℝ) (Z : Fin 2 → ℝ) :
    P.pbcRemainder α β Z = (1 - pbcControlMatrix α β) *ᵥ P.rickerRemainder Z := by rfl

/-- Exact algebraic decomposition
$T_{\alpha,\beta}(K + Z) - K - J_{\alpha,\beta} Z = \hat G(\alpha, \beta, Z)$. -/
theorem pbcMap_add_equilibrium_sub_eq (α β : ℝ) (Z : Fin 2 → ℝ) :
    P.pbcMap α β (P.equilibrium + Z) - P.equilibrium - P.pbcJacobian α β *ᵥ Z =
      P.pbcRemainder α β Z := by
  rw [P.pbcMap_eq_convex_comb, P.pbcJacobian_eq_convex_comb, pbcRemainder_apply,
    rickerRemainder_apply]
  have hK : (1 - pbcControlMatrix α β) *ᵥ P.equilibrium + pbcControlMatrix α β *ᵥ P.equilibrium =
      P.equilibrium := by
    rw [← Matrix.add_mulVec, sub_add_cancel, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  calc
    (1 - pbcControlMatrix α β) *ᵥ P.rickerMap (P.equilibrium + Z) +
        (pbcControlMatrix α β *ᵥ P.equilibrium + pbcControlMatrix α β *ᵥ Z) - P.equilibrium -
        ((1 - pbcControlMatrix α β) *ᵥ (P.pbcJacobian 0 0 *ᵥ Z) +
          pbcControlMatrix α β *ᵥ Z)
      = (1 - pbcControlMatrix α β) *ᵥ P.rickerMap (P.equilibrium + Z) +
          (pbcControlMatrix α β *ᵥ P.equilibrium + pbcControlMatrix α β *ᵥ Z) -
          ((1 - pbcControlMatrix α β) *ᵥ P.equilibrium + pbcControlMatrix α β *ᵥ P.equilibrium) -
          ((1 - pbcControlMatrix α β) *ᵥ (P.pbcJacobian 0 0 *ᵥ Z) +
            pbcControlMatrix α β *ᵥ Z) := by rw [hK]
    _ = (1 - pbcControlMatrix α β) *ᵥ P.rickerMap (P.equilibrium + Z) -
          (1 - pbcControlMatrix α β) *ᵥ P.equilibrium -
          (1 - pbcControlMatrix α β) *ᵥ (P.pbcJacobian 0 0 *ᵥ Z) := by abel
    _ = (1 - pbcControlMatrix α β) *ᵥ
          (P.rickerMap (P.equilibrium + Z) - P.equilibrium - P.pbcJacobian 0 0 *ᵥ Z) := by
        rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub]

/-- One-step remainder identity for `RickerParams.varTrajectory` centered at $K$. -/
theorem varTrajectory_sub_equilibrium_succ (α β : ℕ → ℝ) (u₀ : Fin 2 → ℝ) (n : ℕ) :
    P.varTrajectory α β u₀ (n + 1) - P.equilibrium =
      P.pbcJacobian (α (n + 1)) (β (n + 1)) *ᵥ (P.varTrajectory α β u₀ n - P.equilibrium) +
        P.pbcRemainder (α (n + 1)) (β (n + 1)) (P.varTrajectory α β u₀ n - P.equilibrium) := by
  let Z := P.varTrajectory α β u₀ n - P.equilibrium
  have hsum : P.equilibrium + Z = P.varTrajectory α β u₀ n := by dsimp [Z]; abel
  have h := P.pbcMap_add_equilibrium_sub_eq (α (n + 1)) (β (n + 1)) Z
  rw [hsum] at h
  rw [varTrajectory_succ, ← h]
  dsimp [Z]; abel

/-- Exact one-step decomposition for `RickerParams.stochTrajectory` centered at $K$. -/
theorem stochTrajectory_sub_equilibrium_succ {Ω : Type*} (α β l lbar : ℝ) (ξ χ : ℕ → Ω → ℝ)
    (u₀ : Fin 2 → ℝ) (ω : Ω) (n : ℕ) :
    P.stochTrajectory α β l lbar ξ χ u₀ ω (n + 1) - P.equilibrium =
      P.pbcJacobian (α + l * ξ (n + 1) ω) (β + lbar * χ (n + 1) ω) *ᵥ
          (P.stochTrajectory α β l lbar ξ χ u₀ ω n - P.equilibrium) +
        P.pbcRemainder (α + l * ξ (n + 1) ω) (β + lbar * χ (n + 1) ω)
          (P.stochTrajectory α β l lbar ξ χ u₀ ω n - P.equilibrium) := by
  simp only [stochTrajectory_apply]
  exact P.varTrajectory_sub_equilibrium_succ (fun k ↦ α + l * ξ k ω) (fun k ↦ β + lbar * χ k ω) u₀ n

/-- Uniform quadratic Taylor remainder bound for `P.pbcRemainder α β Z` on any normed plane
`(E, e)` when `|1 - α| ≤ B` and `|1 - β| ≤ B`. -/
theorem exists_uniform_pbcRemainder_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M_hat > 0, ∃ δ₁ > 0, ∀ {α β : ℝ}, |1 - α| ≤ B → |1 - β| ≤ B →
      ∀ {Z : Fin 2 → ℝ}, ‖e Z‖ ≤ δ₁ → ‖e (P.pbcRemainder α β Z)‖ ≤ M_hat * ‖e Z‖ ^ 2 := by
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
  let c₁ : ℝ := ‖eL.toContinuousLinearMap‖ + 1
  let c₂ : ℝ := ‖eL.symm.toContinuousLinearMap‖ + 1
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have he_le (z : Fin 2 → ℝ) : ‖e z‖ ≤ c₁ * ‖z‖ := (eL.toContinuousLinearMap.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (by dsimp [c₁]; linarith) (norm_nonneg z))
  have hz_le (z : Fin 2 → ℝ) : ‖z‖ ≤ c₂ * ‖e z‖ := by
    have h := eL.symm.toContinuousLinearMap.le_opNorm (e z)
    change ‖e.symm (e z)‖ ≤ ‖eL.symm.toContinuousLinearMap‖ * ‖e z‖ at h
    rw [e.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [c₂]; linarith) (norm_nonneg _))
  obtain ⟨M, hM_pos, hrem⟩ := P.uniform_taylor_remainder_pbcMap 1 zero_le_one
  refine ⟨c₁ * (B + 1) * M * c₂ ^ 2, by positivity, 1 / c₂, div_pos one_pos hc₂,
    fun {α β} hα hβ {Z} hZ ↦ ?_⟩
  have hZ1 : ‖Z‖ ≤ 1 := (hz_le Z).trans ((mul_le_mul_of_nonneg_left hZ hc₂.le).trans_eq
    (mul_one_div_cancel hc₂.ne'))
  have hr : ‖P.rickerRemainder Z‖ ≤ M * ‖Z‖ ^ 2 := by
    have hKZ : ‖(P.equilibrium + Z) - P.equilibrium‖ ≤ 1 := by simpa [add_sub_cancel_left] using hZ1
    have h0 := hrem (α := 0) (β := 0) (by norm_num) (by norm_num) hKZ
    simpa only [rickerRemainder_apply, pbcMap_zero_zero, add_sub_cancel_left] using h0
  have hctrl_bd (v : Fin 2 → ℝ) : ‖(1 - pbcControlMatrix α β) *ᵥ v‖ ≤ (B + 1) * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg v))).mpr fun i ↦ ?_
    have hvi (j : Fin 2) : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
    fin_cases i
    · have h0 : ((1 - pbcControlMatrix α β) *ᵥ v) 0 = (1 - α) * v 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.one_apply_eq, pbcControlMatrix_zero_zero,
          Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), pbcControlMatrix_zero_one,
          sub_zero, zero_mul, add_zero]
      change |((1 - pbcControlMatrix α β) *ᵥ v) 0| ≤ (B + 1) * ‖v‖
      rw [h0, abs_mul]
      exact mul_le_mul (by linarith : |1 - α| ≤ B + 1) (hvi 0) (abs_nonneg _) (by linarith)
    · have h1 : ((1 - pbcControlMatrix α β) *ᵥ v) 1 = (1 - β) * v 1 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.one_apply_eq, pbcControlMatrix_one_one,
          Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), pbcControlMatrix_one_zero,
          sub_zero, zero_mul, zero_add]
      change |((1 - pbcControlMatrix α β) *ᵥ v) 1| ≤ (B + 1) * ‖v‖
      rw [h1, abs_mul]
      exact mul_le_mul (by linarith : |1 - β| ≤ B + 1) (hvi 1) (abs_nonneg _) (by linarith)
  calc ‖e (P.pbcRemainder α β Z)‖
      ≤ c₁ * ‖(1 - pbcControlMatrix α β) *ᵥ P.rickerRemainder Z‖ := he_le _
    _ ≤ c₁ * ((B + 1) * ‖P.rickerRemainder Z‖) := mul_le_mul_of_nonneg_left (hctrl_bd _) hc₁.le
    _ ≤ c₁ * ((B + 1) * (M * ‖Z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by linarith)) hc₁.le
    _ ≤ c₁ * ((B + 1) * (M * (c₂ * ‖e Z‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hz_le Z) 2) hM_pos.le) (by linarith)) hc₁.le
    _ = c₁ * (B + 1) * M * c₂ ^ 2 * ‖e Z‖ ^ 2 := by ring

end RickerParams

end RemainderDecomposition

section JacobianContinuityAndLogIntegrability

namespace RickerParams

variable (P : RickerParams)

/-- For all controls `(α, β)`, `P.pbcJacobian α β` is nonzero since `P.a > 0`. -/
theorem pbcJacobian_ne_zero (α β : ℝ) : P.pbcJacobian α β ≠ 0 := by
  intro hzero
  have h00 : 1 - P.pAlpha α = 0 := by
    simpa only [pbcJacobian_zero_zero, Matrix.zero_apply] using congrFun (congrFun hzero 0) 0
  have h01 : -P.a * P.pAlpha α = 0 := by
    simpa only [pbcJacobian_zero_one, Matrix.zero_apply] using congrFun (congrFun hzero 0) 1
  have hpα : P.pAlpha α = 1 := by linarith
  rw [hpα, mul_one, neg_eq_zero] at h01
  exact P.a_pos.ne' h01

/-- On any normed plane `(E, e)`, `conjCLM e (P.pbcJacobian α β)` has strictly positive norm. -/
theorem norm_conjCLM_pbcJacobian_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (α β : ℝ) : 0 < ‖conjCLM e (P.pbcJacobian α β)‖ := by
  refine norm_pos_iff.mpr fun hzero ↦ P.pbcJacobian_ne_zero α β ?_
  ext i j
  let ej : Fin 2 → ℝ := fun k ↦ if k = j then 1 else 0
  have happ := congrArg (fun L : E →L[ℝ] E ↦ L (e ej)) hzero
  rw [conjCLM_apply, zero_apply] at happ
  have hmv : P.pbcJacobian α β *ᵥ ej = 0 := e.injective (happ.trans (map_zero e).symm)
  have hi : (P.pbcJacobian α β *ᵥ ej) i = P.pbcJacobian α β i j := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ej]; fin_cases j <;> simp
  rw [← hi, hmv, Pi.zero_apply, Matrix.zero_apply]

private lemma conjCLM_pbcJacobian_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) :
    ∃ C₀ C₁ C₂ : E →L[ℝ] E, ∀ α β : ℝ,
      conjCLM e (P.pbcJacobian α β) = C₀ + α • C₁ + β • C₂ := by
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => P.p | 0, 1 => P.a * P.p | _, _ => 0
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 1, 0 => P.b * P.q | 1, 1 => P.q | _, _ => 0
  refine ⟨conjCLM e (P.pbcJacobian 0 0), conjCLM e B₁, conjCLM e B₂, fun α β ↦ ?_⟩
  have hmat : P.pbcJacobian α β = P.pbcJacobian 0 0 + α • B₁ + β • B₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, B₂, pAlpha_def, qBeta_def] <;> ring
  ext x; obtain ⟨v, rfl⟩ := e.surjective x
  simp only [add_apply, smul_apply, conjCLM_apply, hmat, Matrix.add_mulVec, Matrix.smul_mulVec,
    map_add, map_smul]

/-- Continuity of `(α, β) ↦ conjCLM e (P.pbcJacobian α β)` into operator-norm space. -/
theorem continuous_conjCLM_pbcJacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) :
    Continuous (fun q : ℝ × ℝ ↦ conjCLM e (P.pbcJacobian q.1 q.2)) := by
  obtain ⟨C₀, C₁, C₂, haff⟩ := P.conjCLM_pbcJacobian_affine e
  simp_rw [haff]; fun_prop

/-- Continuity of `(α, β) ↦ ‖conjCLM e (P.pbcJacobian α β)‖`. -/
theorem continuous_norm_conjCLM_pbcJacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) :
    Continuous (fun q : ℝ × ℝ ↦ ‖conjCLM e (P.pbcJacobian q.1 q.2)‖) :=
  (P.continuous_conjCLM_pbcJacobian e).norm

/-- Continuity of `(α, β) ↦ Real.log ‖conjCLM e (P.pbcJacobian α β)‖`. -/
theorem continuous_log_norm_conjCLM_pbcJacobian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) :
    Continuous (fun q : ℝ × ℝ ↦ Real.log ‖conjCLM e (P.pbcJacobian q.1 q.2)‖) :=
  (P.continuous_norm_conjCLM_pbcJacobian e).log fun q ↦
    (P.norm_conjCLM_pbcJacobian_pos e q.1 q.2).ne'

private lemma continuous_log_norm_pbcJacobian_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (α β l lbar : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦
      Real.log ‖conjCLM e (P.pbcJacobian (α + l * q.1) (β + lbar * q.2))‖) :=
  (P.continuous_log_norm_conjCLM_pbcJacobian e).comp
    (f := fun q : ℝ × ℝ ↦ (α + l * q.1, β + lbar * q.2)) (by fun_prop)

/-- Under `NoiseAssumptions1`, `Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ n) ...)‖` is
integrable with respect to `μ` for every `n : ℕ`. -/
theorem integrable_log_norm_pbcJacobian {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (α β l lbar : ℝ)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ) (n : ℕ) :
    Integrable (fun ω ↦ Real.log ‖conjCLM e
      (P.pbcJacobian (α + l * ξ n ω) (β + lbar * χ n ω))‖) μ := by
  let _ : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure_left
  let F : ℝ × ℝ → ℝ := fun q ↦
    Real.log ‖conjCLM e (P.pbcJacobian (α + l * q.1) (β + lbar * q.2))‖
  have hF_cont : Continuous F := P.continuous_log_norm_pbcJacobian_affine e α β l lbar
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hF_cont.continuousOn
  have hmeas : Measurable (fun ω ↦ F (ξ n ω, χ n ω)) :=
    hF_cont.measurable.comp (hnoise.measurable_pair n)
  exact Integrable.of_bound hmeas.aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ hC (ξ n ω, χ n ω) ⟨hnoise.ξ_mem_Icc n ω, hnoise.χ_mem_Icc n ω⟩)

/-- Pushforward integrability of `q ↦ Real.log ‖conjCLM e (P.pbcJacobian (α + l * q.1) ...)‖`
with respect to the joint noise law `ν`. -/
theorem integrable_log_norm_pbcJacobian_law {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (α β l lbar : ℝ)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ) :
    Integrable (fun q : ℝ × ℝ ↦ Real.log ‖conjCLM e
      (P.pbcJacobian (α + l * q.1) (β + lbar * q.2))‖) ν := by
  have hF_cont := P.continuous_log_norm_pbcJacobian_affine e α β l lbar
  rw [← hnoise.isIIDSample.map_eq 0]
  exact (integrable_map_measure hF_cont.aestronglyMeasurable
    (hnoise.measurable_pair 0).aemeasurable).mpr
    (P.integrable_log_norm_pbcJacobian e α β l lbar hnoise 0)

/-- Equality of expectation under `ν` and under `μ` at index `0` for log-norm Jacobians. -/
theorem integral_log_norm_pbcJacobian_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (α β l lbar : ℝ)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ) :
    ∫ q : ℝ × ℝ, Real.log ‖conjCLM e (P.pbcJacobian (α + l * q.1) (β + lbar * q.2))‖ ∂ν =
      ∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ := by
  have hF_cont := P.continuous_log_norm_pbcJacobian_affine e α β l lbar
  rw [← hnoise.isIIDSample.map_eq 0, integral_map (hnoise.measurable_pair 0).aemeasurable
    hF_cont.aestronglyMeasurable]

/-- Almost-sure uniform contraction `‖J‖ ≤ lam < 1` implies the negative expected log-norm
condition `∫ ω, Real.log ‖J‖ ∂μ ≤ Real.log lam < 0`. -/
theorem rem_stochdet {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) {α β l lbar lam : ℝ} {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)}
    {μ : Measure Ω} (hnoise : NoiseAssumptions1 ξ χ ν μ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hJ : ∀ᵐ ω ∂μ,
      ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ≤ lam) :
    ∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ ≤
        Real.log lam ∧ Real.log lam < 0 := by
  have := hnoise.isProbabilityMeasure_left
  refine ⟨?_, Real.log_neg hlam.1 hlam.2⟩
  have hmono : (fun ω ↦ Real.log ‖conjCLM e
      (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖) ≤ᵐ[μ] fun _ ↦ Real.log lam :=
    hJ.mono fun ω hω ↦ Real.log_le_log (P.norm_conjCLM_pbcJacobian_pos e _ _) hω
  simpa using integral_mono_ae (P.integrable_log_norm_pbcJacobian e α β l lbar hnoise 0)
    (integrable_const (Real.log lam)) hmono

end RickerParams

end JacobianContinuityAndLogIntegrability

section SlidingProductCounterexampleAndDecay

/-- Explicit counterexample showing that the two-sided forward prefix sum condition
`∀ r ≥ N, -3 ν r / 2 < ∑_{m < r} s m < -ν r / 2` does not imply the backward suffix bound
`∑_{j=0}^i s (n + 1 - j) ≤ -i ν / 2`, even when every term satisfies `s m ≤ 0`. -/
theorem backward_log_sum_not_implied_by_forward_prefix_bounds :
    ∃ (ν : ℝ) (N : ℕ) (s : ℕ → ℝ),
      0 < ν ∧ 1 ≤ N ∧ (∀ m : ℕ, s m ≤ 0) ∧
      (∀ r ≥ N, -3 * ν * r / 2 < ∑ m ∈ Finset.range r, s m ∧
        ∑ m ∈ Finset.range r, s m < -ν * r / 2) ∧
      (∃ n ≥ N, ∃ i : ℕ, N ≤ i ∧ i ≤ n - 1 ∧
        ¬ (∑ j ∈ Finset.range (i + 1), s (n + 1 - j) ≤ -(i : ℝ) * ν / 2)) := by
  let s : ℕ → ℝ := fun m ↦ match m with
    | 0 => -1 | 1 => -1 / 2 | 2 => -1 / 2 | 3 => -2 | 4 => -2
    | 5 => 0 | 6 => 0 | 7 => 0 | _ + 8 => -1
  have hs_le : ∀ m : ℕ, s m ≤ 0 := fun m ↦ by
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m <;> norm_num [s]
  have htail : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 8), s m = -(6 : ℝ) - k := fun k ↦ by
    induction k with
    | zero => simp only [Nat.zero_add, Nat.cast_zero, sub_zero]; norm_num [Finset.sum_range_succ, s]
    | succ k ih =>
      rw [show k + 1 + 8 = k + 8 + 1 by omega, Finset.sum_range_succ, ih]
      simp only [s, Nat.cast_add, Nat.cast_one]; ring
  refine ⟨1, 2, s, one_pos, by decide, hs_le, fun r hr ↦ ?_, 6, by omega, 2, le_rfl, by omega, ?_⟩
  · have h8 : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ 8 ≤ r := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | hr8
    · norm_num [Finset.sum_range_succ, s]
    · norm_num [Finset.sum_range_succ, s]
    · norm_num [Finset.sum_range_succ, s]
    · norm_num [Finset.sum_range_succ, s]
    · norm_num [Finset.sum_range_succ, s]
    · norm_num [Finset.sum_range_succ, s]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr8
      rw [htail k]; push_cast; constructor <;> linarith
  · norm_num [Finset.sum_range_succ, s]

private noncomputable def linProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → (E →L[ℝ] E)) (a : ℕ) : ℕ → (E →L[ℝ] E)
  | 0 => ContinuousLinearMap.id ℝ E
  | b + 1 => if a ≤ b then (T b).comp (linProd T a b) else ContinuousLinearMap.id ℝ E

private lemma linProd_eq_id_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → (E →L[ℝ] E)) {a b : ℕ} (h : b ≤ a) :
    linProd T a b = ContinuousLinearMap.id ℝ E := by
  cases b with
  | zero => rfl
  | succ b => simp [linProd, show ¬ (a ≤ b) by omega]

private lemma linProd_succ_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → (E →L[ℝ] E)) {a b : ℕ} (h : a ≤ b) :
    linProd T a (b + 1) = (T b).comp (linProd T a b) := by
  change (if a ≤ b then (T b).comp (linProd T a b) else ContinuousLinearMap.id ℝ E) = _
  split_ifs; rfl

private lemma linProd_succ_of_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → (E →L[ℝ] E)) {a b : ℕ} (h : b < a) :
    linProd T a (b + 1) = ContinuousLinearMap.id ℝ E := by
  change (if a ≤ b then (T b).comp (linProd T a b) else ContinuousLinearMap.id ℝ E) = _
  split_ifs with h'
  · exact absurd h (not_lt_of_ge h')
  · rfl

private lemma linProd_comp_linProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → (E →L[ℝ] E)) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    (linProd T c b).comp (linProd T a c) = linProd T a b := by
  induction b with
  | zero =>
    obtain rfl : c = 0 := Nat.eq_zero_of_le_zero hcb
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hac
    rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hcb with rfl | hlt
    · rw [linProd_eq_id_of_le T le_rfl, ContinuousLinearMap.id_comp]
    · have hcb' : c ≤ b := Nat.lt_succ_iff.mp hlt
      have hab' : a ≤ b := hac.trans hcb'
      rw [linProd_succ_of_le T hcb', linProd_succ_of_le T hab',
        ContinuousLinearMap.comp_assoc, ih hcb']

private lemma norm_linProd_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → (E →L[ℝ] E)) (a b : ℕ) :
    ‖linProd T a b‖ ≤ ∏ m ∈ Finset.Ico a b, ‖T m‖ := by
  induction b with
  | zero => simpa [linProd] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hico : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [linProd_succ_of_le T hab, hico, Finset.prod_insert Finset.right_notMem_Ico]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
    · rw [linProd_succ_of_gt T (not_le.mp hab),
        Finset.Ico_eq_empty_of_le (by omega : b + 1 ≤ a), Finset.prod_empty]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)

private lemma duhamel_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → (E →L[ℝ] E)) (Z R : ℕ → E)
    (hstep : ∀ n : ℕ, Z (n + 1) = T n (Z n) + R n) (n : ℕ) :
    Z n = linProd T 0 n (Z 0) + ∑ m ∈ Finset.range n, linProd T (m + 1) n (R m) := by
  induction n with
  | zero => simp [linProd]
  | succ n ih =>
    rw [hstep n, ih, map_add, map_sum]
    have h0 : T n (linProd T 0 n (Z 0)) = linProd T 0 (n + 1) (Z 0) := by
      rw [linProd_succ_of_le T (Nat.zero_le n)]; rfl
    have hsum : ∑ m ∈ Finset.range n, T n (linProd T (m + 1) n (R m)) =
        ∑ m ∈ Finset.range n, linProd T (m + 1) (n + 1) (R m) :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hle : m + 1 ≤ n := Finset.mem_range.mp hm
        rw [linProd_succ_of_le T hle]; rfl
    have hlast : linProd T (n + 1) (n + 1) (R n) = R n := by
      rw [linProd_eq_id_of_le T le_rfl]; rfl
    rw [h0, hsum, Finset.sum_range_succ, hlast]; abel

namespace RickerParams

variable (P : RickerParams)

/-- Deterministic exponential decay core under the tight prefix log-sum band
`(-ν_val ± ε) r` with `μ_rate = min 1 (ν_val / 4)` and `ε = μ_rate / 4`. -/
theorem exists_exp_decay_of_log_sum_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) {ν_val : ℝ} (hν : 0 < ν_val) {N : ℕ} (hN : 1 ≤ N)
    {Jmax : ℝ} (hJmax : 1 ≤ Jmax) :
    let μ_rate := min 1 (ν_val / 4)
    let ε := μ_rate / 4
    ∃ δ > 0, ∃ η > 0, ∀ (α_s β_s : ℕ → ℝ),
      (∀ m, |1 - α_s (m + 1)| ≤ 1) → (∀ m, |1 - β_s (m + 1)| ≤ 1) →
      (∀ m, ‖conjCLM e (P.pbcJacobian (α_s (m + 1)) (β_s (m + 1)))‖ ≤ Jmax) →
      (∀ r ≥ N,
        (-ν_val - ε) * r <
          ∑ m ∈ Finset.range r, Real.log ‖conjCLM e (P.pbcJacobian (α_s (m + 1)) (β_s (m + 1)))‖ ∧
        ∑ m ∈ Finset.range r, Real.log ‖conjCLM e (P.pbcJacobian (α_s (m + 1)) (β_s (m + 1)))‖ <
          (-ν_val + ε) * r) →
      ∀ u₀ : Fin 2 → ℝ, ‖e (u₀ - P.equilibrium)‖ < δ → ∀ n : ℕ,
        ‖e (P.varTrajectory α_s β_s u₀ n - P.equilibrium)‖ ≤ η * Real.exp (-μ_rate * n) := by
  intro μ_rate ε
  have hμ_pos : 0 < μ_rate := lt_min one_pos (by linarith)
  have h4μ : 4 * μ_rate ≤ ν_val := by linarith [min_le_right (1 : ℝ) (ν_val / 4)]
  have hε_eq : ε = μ_rate / 4 := rfl
  obtain ⟨M_hat, hM_hat, δ₁, hδ₁, hrem⟩ := P.exists_uniform_pbcRemainder_bound e zero_le_one
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hJpow_ge : (1 : ℝ) ≤ Jmax ^ N := one_le_pow₀ hJmax
  have h1m_pos : 0 < 1 - Real.exp (-μ_rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let B₁ : ℝ := (1 / 3 : ℝ) * Real.exp (-μ_rate * N) / (N * Jmax ^ N * M_hat)
  let B₂ : ℝ := (1 / 3 : ℝ) / (N * Jmax ^ N * Real.exp ((ν_val + ε) * N) * M_hat)
  let B₃ : ℝ := (1 / 3 : ℝ) / (M_hat * Real.exp (2 * μ_rate) * (1 - Real.exp (-μ_rate))⁻¹)
  let η : ℝ := min (min δ₁ B₁) (min B₂ B₃)
  have hη_pos : 0 < η :=
    lt_min (lt_min hδ₁ (by positivity)) (lt_min (by positivity) (by positivity))
  let δ : ℝ := (1 / 3 : ℝ) * η * Real.exp (-μ_rate * N) / Jmax ^ N
  have hδ_pos : 0 < δ := by positivity
  have hη_δ₁ : η ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη_B₁ : η ≤ B₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hη_B₂ : η ≤ B₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_B₃ : η ≤ B₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_η3 : δ ≤ η / 3 := by
    dsimp [δ]
    have hexp_le : Real.exp (-μ_rate * N) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc (1 / 3 : ℝ) * η * Real.exp (-μ_rate * N) / Jmax ^ N
        ≤ (1 / 3 : ℝ) * η * 1 / Jmax ^ N :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
      _ ≤ (1 / 3 : ℝ) * η * 1 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hJpow_ge
      _ = η / 3 := by ring
  refine ⟨δ, hδ_pos, η, hη_pos, fun α_s β_s hα hβ hJ hsum u₀ hu₀ ↦ ?_⟩
  let T : ℕ → (E →L[ℝ] E) := fun m ↦ conjCLM e (P.pbcJacobian (α_s (m + 1)) (β_s (m + 1)))
  let Z : ℕ → E := fun m ↦ e (P.varTrajectory α_s β_s u₀ m - P.equilibrium)
  let R : ℕ → E := fun m ↦ e (P.pbcRemainder (α_s (m + 1)) (β_s (m + 1))
    (P.varTrajectory α_s β_s u₀ m - P.equilibrium))
  have hT_pos (m : ℕ) : 0 < ‖T m‖ := P.norm_conjCLM_pbcJacobian_pos e _ _
  have hstep (m : ℕ) : Z (m + 1) = T m (Z m) + R m := by
    dsimp only [Z, T, R]
    rw [P.varTrajectory_sub_equilibrium_succ, map_add, conjCLM_apply]
  have hlin_bd (a b : ℕ) (hNa : N ≤ a) (hab : a ≤ b) :
      ‖linProd T a b‖ ≤ Real.exp ((-ν_val + ε) * b + (ν_val + ε) * a) := by
    have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    have hsplit : ∑ m ∈ Finset.Ico a b, Real.log ‖T m‖ =
        ∑ m ∈ Finset.range b, Real.log ‖T m‖ - ∑ m ∈ Finset.range a, Real.log ‖T m‖ := by
      rw [← hunion, Finset.sum_union hdisj]; ring
    calc ‖linProd T a b‖
        ≤ ∏ m ∈ Finset.Ico a b, ‖T m‖ := norm_linProd_le T a b
      _ = Real.exp (∑ m ∈ Finset.Ico a b, Real.log ‖T m‖) := by
          rw [Real.exp_sum]; exact Finset.prod_congr rfl fun m _ ↦ (Real.exp_log (hT_pos m)).symm
      _ ≤ Real.exp ((-ν_val + ε) * b + (ν_val + ε) * a) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hsplit]
          linarith [(hsum b (hNa.trans hab)).2, (hsum a hNa).1]
  have hlin_Jmax (a b : ℕ) (hba : b - a ≤ N) : ‖linProd T a b‖ ≤ Jmax ^ N := by
    calc ‖linProd T a b‖
        ≤ ∏ m ∈ Finset.Ico a b, ‖T m‖ := norm_linProd_le T a b
      _ ≤ ∏ _m ∈ Finset.Ico a b, Jmax :=
          Finset.prod_le_prod₀ (fun m _ ↦ norm_nonneg _) fun m _ ↦ hJ m
      _ = Jmax ^ (b - a) := by rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ Jmax ^ N := pow_le_pow_right₀ hJmax hba
  have hstrong : ∀ n : ℕ, ∀ m ≤ n, ‖Z m‖ ≤ η * Real.exp (-μ_rate * m) := by
    intro n; induction n with
    | zero =>
      intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      simp only [Z, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact hu₀.le.trans (hδ_η3.trans (by linarith))
    | succ n ih =>
      intro m hm
      rcases Nat.le_succ_iff.mp hm with hmn | rfl
      · exact ih m hmn
      · rw [Nat.succ_eq_add_one]
        have hR (k : ℕ) (hk : k ≤ n) :
            ‖R k‖ ≤ M_hat * η ^ 2 * Real.exp (-2 * μ_rate * k) := by
          have hZk := ih k hk
          have hZk_δ₁ : ‖Z k‖ ≤ δ₁ := hZk.trans
            ((mul_le_of_le_one_right hη_pos.le
              (Real.exp_le_one_iff.mpr (by nlinarith))).trans hη_δ₁)
          calc ‖R k‖ ≤ M_hat * ‖Z k‖ ^ 2 := hrem (hα k) (hβ k) hZk_δ₁
            _ ≤ M_hat * (η * Real.exp (-μ_rate * k)) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZk 2) hM_hat.le
            _ = M_hat * η ^ 2 * Real.exp (-2 * μ_rate * k) := by
                rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc]; congr 2
                push_cast; ring
        have hduh : ‖Z (n + 1)‖ ≤ ‖linProd T 0 (n + 1)‖ * ‖Z 0‖ +
            ∑ k ∈ Finset.range (n + 1), ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖ := by
          rw [duhamel_formula T Z R hstep (n + 1)]
          exact (norm_add_le _ _).trans (add_le_add ((linProd T 0 (n + 1)).le_opNorm _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
              (linProd T (k + 1) (n + 1)).le_opNorm _)))
        have hJpow_ne : Jmax ^ N ≠ 0 := (zero_lt_one.trans_le hJpow_ge).ne'
        have hle_rate : -ν_val + ε ≤ -μ_rate := by linarith
        by_cases hNn : n + 1 < N
        · have hexp : Real.exp (-μ_rate * (n + 1 : ℕ)) ≥ Real.exp (-μ_rate * N) := by
            refine Real.exp_le_exp.mpr ?_
            have hle : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNn.le
            nlinarith
          have hterm1 : ‖linProd T 0 (n + 1)‖ * ‖Z 0‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            calc ‖linProd T 0 (n + 1)‖ * ‖Z 0‖
                ≤ Jmax ^ N * δ :=
                  mul_le_mul (hlin_Jmax 0 (n + 1) (by omega)) hu₀.le (norm_nonneg _) (by positivity)
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * N) := by
                  dsimp [δ]; field_simp [hJpow_ne]
              _ ≤ (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
          have hterm2 : ∑ k ∈ Finset.range (n + 1), ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            have hmem (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
                ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖ ≤ Jmax ^ N * (M_hat * η ^ 2) :=
              (mul_le_mul (hlin_Jmax (k + 1) (n + 1) (by omega))
                ((hR k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
                  (mul_le_of_le_one_right (by positivity)
                    (Real.exp_le_one_iff.mpr (by nlinarith))))
                (norm_nonneg _) (by positivity)).trans_eq (by ring)
            have hcard : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNn.le
            calc ∑ k ∈ Finset.range (n + 1), ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖
                ≤ ∑ _k ∈ Finset.range (n + 1), Jmax ^ N * (M_hat * η ^ 2) := Finset.sum_le_sum hmem
              _ = ((n + 1 : ℕ) : ℝ) * Jmax ^ N * M_hat * η * η := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
              _ ≤ N * Jmax ^ N * M_hat * η * B₁ :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hcard (by positivity)) hM_hat.le) hη_pos.le)
                    hη_B₁ hη_pos.le (by positivity)
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * N) := by
                  dsimp [B₁]; field_simp [hN_pos.ne', hJpow_ne, hM_hat.ne']
              _ ≤ (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
          have hexp_pos : 0 < η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by positivity
          exact hduh.trans (by linarith [hterm1, hterm2, hexp_pos])
        · have hN_le : N ≤ n + 1 := not_lt.mp hNn
          have hterm1 : ‖linProd T 0 (n + 1)‖ * ‖Z 0‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            have h0 : ‖linProd T 0 (n + 1)‖ ≤ Real.exp (-μ_rate * (n + 1 : ℕ)) := by
              calc ‖linProd T 0 (n + 1)‖
                  ≤ ∏ m ∈ Finset.range (n + 1), ‖T m‖ := by
                    simpa [Nat.Ico_zero_eq_range] using norm_linProd_le T 0 (n + 1)
                _ = Real.exp (∑ m ∈ Finset.range (n + 1), Real.log ‖T m‖) := by
                    rw [Real.exp_sum]
                    exact Finset.prod_congr rfl fun m _ ↦ (Real.exp_log (hT_pos m)).symm
                _ ≤ Real.exp ((-ν_val + ε) * (n + 1 : ℕ)) := by
                    refine Real.exp_le_exp.mpr ?_
                    simpa [T] using (hsum (n + 1) hN_le).2.le
                _ ≤ Real.exp (-μ_rate * (n + 1 : ℕ)) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle_rate (by positivity))
            calc ‖linProd T 0 (n + 1)‖ * ‖Z 0‖
                ≤ Real.exp (-μ_rate * (n + 1 : ℕ)) * (η / 3) :=
                  mul_le_mul h0 (hu₀.le.trans hδ_η3) (norm_nonneg _) (Real.exp_pos _).le
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by ring
          have hsplit_sum : Finset.range (n + 1) = Finset.range N ∪ Finset.Ico N (n + 1) := by
            ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range N) (Finset.Ico N (n + 1)) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
          have hA1 : ∑ k ∈ Finset.range N, ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            have hmem (k : ℕ) (hk : k ∈ Finset.range N) :
                ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖ ≤ Jmax ^ N * Real.exp ((ν_val + ε) * N) *
                  M_hat * η ^ 2 * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
              have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
              have htail_le : (-ν_val + ε) * (n + 1 : ℕ) + (ν_val + ε) * N ≤
                  (ν_val + ε) * N + -μ_rate * (n + 1 : ℕ) := by
                have hmul := mul_le_mul_of_nonneg_right hle_rate (Nat.cast_nonneg (n + 1))
                linarith
              have htail_N := (hlin_bd N (n + 1) le_rfl hN_le).trans (Real.exp_le_exp.mpr htail_le)
              rw [Real.exp_add] at htail_N
              have hL : ‖linProd T (k + 1) (n + 1)‖ ≤
                  Real.exp ((ν_val + ε) * N) * Real.exp (-μ_rate * (n + 1 : ℕ)) * Jmax ^ N := by
                rw [← linProd_comp_linProd T hkN hN_le]
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul htail_N
                  (hlin_Jmax (k + 1) N (by omega)) (norm_nonneg _) (by positivity))
              have hRk := (hR k (by omega)).trans
                (mul_le_of_le_one_right (by positivity)
                  (Real.exp_le_one_iff.mpr (by nlinarith)))
              exact (mul_le_mul hL hRk (norm_nonneg _) (by positivity)).trans_eq (by ring)
            calc ∑ k ∈ Finset.range N, ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖
                ≤ ∑ _k ∈ Finset.range N, Jmax ^ N * Real.exp ((ν_val + ε) * N) * M_hat * η ^ 2 *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) := Finset.sum_le_sum hmem
              _ = N * Jmax ^ N * Real.exp ((ν_val + ε) * N) * M_hat * η *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) * η := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
              _ ≤ N * Jmax ^ N * Real.exp ((ν_val + ε) * N) * M_hat * η *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) * B₂ :=
                  mul_le_mul_of_nonneg_left hη_B₂ (by positivity)
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
                  dsimp [B₂]
                  field_simp [hN_pos.ne', hJpow_ne, (Real.exp_pos _).ne', hM_hat.ne']
          have hA2 : ∑ k ∈ Finset.Ico N (n + 1), ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            have hmem (k : ℕ) (hk : k ∈ Finset.Ico N (n + 1)) :
                ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖ ≤ M_hat * η ^ 2 * Real.exp (2 * μ_rate) *
                  Real.exp (-μ_rate * (n + 1 : ℕ)) * (Real.exp (-μ_rate)) ^ (n - k) := by
              have hNk : N ≤ k := (Finset.mem_Ico.mp hk).1
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
              have hexp_alg : (-ν_val + ε) * (n + 1 : ℕ) + (ν_val + ε) * (k + 1 : ℕ) +
                  (-2 * μ_rate * k) ≤ 2 * μ_rate + (-μ_rate * (n + 1 : ℕ)) +
                    (n - k : ℕ) * (-μ_rate) := by
                rw [Nat.cast_sub hkn]
                have hc1 : (2 * ε - μ_rate) * (k + 1 : ℝ) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
                have hc2 : (-ν_val + ε + 2 * μ_rate) * ((n : ℝ) - k) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith)
                    (sub_nonneg.mpr (by exact_mod_cast hkn))
                push_cast; linarith
              calc ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖
                  ≤ Real.exp ((-ν_val + ε) * (n + 1 : ℕ) + (ν_val + ε) * (k + 1 : ℕ)) *
                      (M_hat * η ^ 2 * Real.exp (-2 * μ_rate * k)) :=
                    mul_le_mul (hlin_bd (k + 1) (n + 1) (by omega) (by omega)) (hR k hkn)
                      (norm_nonneg _) (Real.exp_pos _).le
                _ = M_hat * η ^ 2 *
                      (Real.exp ((-ν_val + ε) * (n + 1 : ℕ) + (ν_val + ε) * (k + 1 : ℕ)) *
                        Real.exp (-2 * μ_rate * k)) := by ring
                _ = M_hat * η ^ 2 * Real.exp ((-ν_val + ε) * (n + 1 : ℕ) +
                      (ν_val + ε) * (k + 1 : ℕ) + (-2 * μ_rate * k)) := by
                    rw [← Real.exp_add]
                _ ≤ M_hat * η ^ 2 * Real.exp (2 * μ_rate + (-μ_rate * (n + 1 : ℕ)) +
                      (n - k : ℕ) * (-μ_rate)) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_alg) (by positivity)
                _ = M_hat * η ^ 2 * Real.exp (2 * μ_rate) * Real.exp (-μ_rate * (n + 1 : ℕ)) *
                      (Real.exp (-μ_rate)) ^ (n - k) := by
                    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]; ring
            have hgeom_sum : ∑ k ∈ Finset.Ico N (n + 1), (Real.exp (-μ_rate)) ^ (n - k) ≤
                (1 - Real.exp (-μ_rate))⁻¹ := by
              let r : ℝ := Real.exp (-μ_rate)
              have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
              have hinj : Set.InjOn (fun k : ℕ ↦ n - k) (Finset.Ico N (n + 1) : Set ℕ) := by
                intro k₁ hk₁ k₂ hk₂ heq
                have h1 : k₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp (Finset.mem_coe.mp hk₁)).2
                have h2 : k₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp (Finset.mem_coe.mp hk₂)).2
                change n - k₁ = n - k₂ at heq
                omega
              have hsub : (Finset.Ico N (n + 1)).image (fun k ↦ n - k) ⊆ Finset.range (n + 1) := by
                intro d hd; rcases Finset.mem_image.mp hd with ⟨k, _, rfl⟩
                exact Finset.mem_range.mpr (by omega)
              calc ∑ k ∈ Finset.Ico N (n + 1), r ^ (n - k)
                  = ∑ d ∈ (Finset.Ico N (n + 1)).image (fun k ↦ n - k), r ^ d :=
                      (Finset.sum_image hinj).symm
                _ ≤ ∑ d ∈ Finset.range (n + 1), r ^ d := Finset.sum_le_sum_of_subset_of_nonneg
                    hsub fun _ _ _ ↦ pow_nonneg (Real.exp_pos _).le _
                _ = (r ^ (n + 1) - 1) / (r - 1) := geom_sum_eq hr_lt.ne (n + 1)
                _ = (1 - r ^ (n + 1)) / (1 - r) := by
                    field_simp [h1m_pos.ne', sub_ne_zero.mpr hr_lt.ne]; ring
                _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right
                    (by linarith [pow_nonneg (Real.exp_pos (-μ_rate)).le (n + 1)]) h1m_pos.le
                _ = (1 - r)⁻¹ := one_div _
            calc ∑ k ∈ Finset.Ico N (n + 1), ‖linProd T (k + 1) (n + 1)‖ * ‖R k‖
                ≤ ∑ k ∈ Finset.Ico N (n + 1),
                    (M_hat * η ^ 2 * Real.exp (2 * μ_rate) * Real.exp (-μ_rate * (n + 1 : ℕ))) *
                      (Real.exp (-μ_rate)) ^ (n - k) := Finset.sum_le_sum hmem
              _ = M_hat * η ^ 2 * Real.exp (2 * μ_rate) * Real.exp (-μ_rate * (n + 1 : ℕ)) *
                    ∑ k ∈ Finset.Ico N (n + 1), (Real.exp (-μ_rate)) ^ (n - k) := by
                  rw [← Finset.mul_sum]
              _ ≤ M_hat * η ^ 2 * Real.exp (2 * μ_rate) * Real.exp (-μ_rate * (n + 1 : ℕ)) *
                    (1 - Real.exp (-μ_rate))⁻¹ :=
                  mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
              _ = M_hat * Real.exp (2 * μ_rate) * (1 - Real.exp (-μ_rate))⁻¹ * η *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) * η := by ring
              _ ≤ M_hat * Real.exp (2 * μ_rate) * (1 - Real.exp (-μ_rate))⁻¹ * η *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) * B₃ :=
                  mul_le_mul_of_nonneg_left hη_B₃ (by positivity)
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
                  dsimp [B₃]; field_simp [hM_hat.ne', (Real.exp_pos _).ne', h1m_pos.ne']
          rw [hsplit_sum, Finset.sum_union hdisj] at hduh
          exact hduh.trans (by linarith [hterm1, hA1, hA2])
  exact fun n ↦ hstrong n n le_rfl

end RickerParams

end SlidingProductCounterexampleAndDecay

section LocalKolmogorovStability

private lemma cor_Kolm1_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    {υ : ℕ → Ω → ℝ} (hυ : IsIIDSample υ ν μ) (hint : Integrable (υ 0) μ)
    {γ ε : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ (N : ℕ) (Ωγ : Set Ω), 1 ≤ N ∧ MeasurableSet Ωγ ∧ ENNReal.ofReal (1 - γ) < μ Ωγ ∧
      ∀ ω ∈ Ωγ, ∀ r ≥ N,
        (∫ x, υ 0 x ∂μ - ε) * r < ∑ k ∈ Finset.range r, υ k ω ∧
          ∑ k ∈ Finset.range r, υ k ω < (∫ x, υ 0 x ∂μ + ε) * r := by
  have := hυ.isProbabilityMeasure_left
  let m : ℝ := ∫ x, υ 0 x ∂μ
  let avg : ℕ → Ω → ℝ := fun n ω ↦ (∑ k ∈ Finset.range n, υ k ω) / n
  let E : ℕ → Set Ω := fun M ↦ ⋂ n ≥ M, {ω | |avg n ω - m| ≤ ε / 2}
  have hE : ∀ M, MeasurableSet (E M) := fun M ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
      (continuous_abs.measurable.comp (((Finset.measurable_sum _ fun k _ ↦
        hυ.measurable k).div_const _).sub measurable_const)) measurable_const
  have htend : Tendsto (fun M : ℕ ↦ μ (E M)) atTop (𝓝 1) := by
    have hae := lem_Kolm hint (fun _ _ hij ↦ hυ.iIndepFun.indepFun hij)
      (fun i ↦ hυ.identDistrib i 0)
    have hsub : {ω | Tendsto (fun n ↦ avg n ω) atTop (𝓝 m)} ⊆ ⋃ M : ℕ, E M := fun ω hω ↦ by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hω (ε / 2) (half_pos hε)
      exact mem_iUnion.mpr ⟨M, mem_iInter₂.mpr fun n hn ↦ (hM n hn).le⟩
    rw [← (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE)).mp
      (measure_mono_null (Set.compl_subset_compl.mpr hsub) (ae_iff.mp hae))]
    exact tendsto_measure_iUnion_atTop fun _ _ hM _ hω ↦
      mem_iInter₂.mpr fun n hn ↦ mem_iInter₂.mp hω n (hM.trans hn)
  obtain ⟨N, hN_ge, hN_lt⟩ := ((eventually_ge_atTop 1).and ((tendsto_order.1 htend).1
    (ENNReal.ofReal (1 - γ)) (ENNReal.ofReal_lt_one.mpr (by linarith [hγ.1])))).exists
  refine ⟨N, E N, hN_ge, hE N, hN_lt, fun ω hω r hr ↦ ?_⟩
  have hbd := abs_le.mp (by simpa only [Set.mem_ofPred_eq, avg] using mem_iInter₂.mp hω r hr)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hN_ge.trans hr)
  have h1 : (m - ε / 2) * r ≤ ∑ k ∈ Finset.range r, υ k ω :=
    (le_div_iff₀ hr_pos).mp (by linarith [hbd.1])
  have h2 : ∑ k ∈ Finset.range r, υ k ω ≤ (m + ε / 2) * r :=
    (div_le_iff₀ hr_pos).mp (by linarith [hbd.2])
  exact ⟨by nlinarith, by nlinarith⟩

private lemma measurable_postStoppedTraj {Ω W : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace W]
    {w : ℕ → Ω → W} (hw : ∀ n : ℕ, Measurable (w n))
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun ω (m : ℕ) ↦ w ((τ ω).untopD 0 + m) ω) := by
  refine Measurable.of_eval fun m s hs ↦ ?_
  have htop : MeasurableSet {ω | τ ω = ⊤} := by
    have hne : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} := by
      convert MeasurableSet.iUnion hτ.measurableSet_eq_of_countable' using 1
      ext ω; simp only [mem_iUnion, mem_ofPred_eq, ne_eq]; cases τ ω <;> simp
    exact hτ.measurableSpace_le _ (by convert hne.compl using 1; ext ω; simp)
  convert (htop.inter (hw m hs)).union (MeasurableSet.iUnion fun k ↦
    (ℱ.le k _ (hτ.measurableSet_eq_of_countable k)).inter (hw (k + m) hs)) using 1
  ext ω; simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
  cases τ ω with
  | top => simp
  | coe k =>
    simp only [WithTop.untopD_coe, WithTop.coe_ne_top, false_and, false_or]
    exact ⟨fun h ↦ ⟨k, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩

namespace RickerParams

variable (P : RickerParams)

private noncomputable def goodLogPrefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (α β l lbar ν_val ε : ℝ) (N : ℕ) : Set (ℕ → ℝ × ℝ) :=
  {w : ℕ → ℝ × ℝ | ∀ r ≥ N,
    (-ν_val - ε) * r <
      ∑ m ∈ Finset.range r, Real.log ‖conjCLM e
        (P.pbcJacobian (α + l * (w m).1) (β + lbar * (w m).2))‖ ∧
    ∑ m ∈ Finset.range r, Real.log ‖conjCLM e
        (P.pbcJacobian (α + l * (w m).1) (β + lbar * (w m).2))‖ < (-ν_val + ε) * r}

private lemma measurableSet_goodLogPrefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (α β l lbar ν_val ε : ℝ) (N : ℕ) :
    MeasurableSet (P.goodLogPrefix e α β l lbar ν_val ε N) := by
  have hF_cont := P.continuous_log_norm_pbcJacobian_affine e α β l lbar
  have hsum_m (r : ℕ) : Measurable (fun w : ℕ → ℝ × ℝ ↦
      ∑ m ∈ Finset.range r, Real.log ‖conjCLM e (P.pbcJacobian (α + l * (w m).1)
        (β + lbar * (w m).2))‖) :=
    Finset.measurable_sum _ fun m _ ↦ hF_cont.measurable.comp (measurable_pi_apply m)
  rw [show P.goodLogPrefix e α β l lbar ν_val ε N =
      ⋂ r ≥ N, ({w : ℕ → ℝ × ℝ | (-ν_val - ε) * r < ∑ m ∈ Finset.range r,
          Real.log ‖conjCLM e (P.pbcJacobian (α + l * (w m).1) (β + lbar * (w m).2))‖} ∩
        {w : ℕ → ℝ × ℝ | ∑ m ∈ Finset.range r,
          Real.log ‖conjCLM e (P.pbcJacobian (α + l * (w m).1) (β + lbar * (w m).2))‖ <
            (-ν_val + ε) * r}) by ext; simp [goodLogPrefix]]
  exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_lt measurable_const (hsum_m r)).inter
      (measurableSet_lt (hsum_m r) measurable_const)

private lemma exists_goodLogPrefix_decay_params {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    {α β l lbar : ℝ} (hctrl : StochControlAdmissible α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ)
    (hcond : ∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ < 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0, ∃ (N : ℕ) (ν_val ε : ℝ),
      0 < ν_val ∧ 0 < ε ∧
      MeasurableSet (P.goodLogPrefix e α β l lbar ν_val ε N) ∧
      ENNReal.ofReal (1 - γ / 2) <
        Measure.infinitePi (fun _ : ℕ ↦ ν) (P.goodLogPrefix e α β l lbar ν_val ε N) ∧
      ∀ (k : ℕ) (ω : Ω) (u_k : Fin 2 → ℝ),
        (fun m ↦ (ξ (k + m + 1) ω, χ (k + m + 1) ω)) ∈ P.goodLogPrefix e α β l lbar ν_val ε N →
        ‖e (u_k - P.equilibrium)‖ < δ → ∀ n : ℕ,
          ‖e (P.varTrajectory (fun j ↦ α + l * ξ (k + j) ω)
            (fun j ↦ β + lbar * χ (k + j) ω) u_k n - P.equilibrium)‖ ≤
              η * Real.exp (-μ_rate * n) := by
  have := hnoise.isProbabilityMeasure_right
  let ν_val : ℝ :=
    -(∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ)
  have hν_val : 0 < ν_val := neg_pos.mpr hcond
  let μ_rate : ℝ := min 1 (ν_val / 4)
  let ε : ℝ := μ_rate / 4
  have hμ_pos : 0 < μ_rate := lt_min one_pos (by linarith)
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let F : ℝ × ℝ → ℝ := fun q ↦ Real.log ‖conjCLM e (P.pbcJacobian (α + l * q.1) (β + lbar * q.2))‖
  have hF_cont : Continuous F := P.continuous_log_norm_pbcJacobian_affine e α β l lbar
  let ν_inf : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (Function.const ℕ ν)
  have hiid_inf := isIIDSample_eval_infinitePi (ι := ℕ) ν
  let υ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun m w ↦ F (w m)
  have hυ_iid : IsIIDSample υ (ν.map F) ν_inf := hiid_inf.comp_measurable hF_cont.measurable
  have hυ_int : Integrable (υ 0) ν_inf := by
    change Integrable (F ∘ fun w : ℕ → ℝ × ℝ ↦ w 0) ν_inf
    rw [← integrable_map_measure hF_cont.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable,
      hiid_inf.map_eq 0]
    exact P.integrable_log_norm_pbcJacobian_law e α β l lbar hnoise
  have hmean : ∫ w : ℕ → ℝ × ℝ, υ 0 w ∂ν_inf = -ν_val := by
    change ∫ w : ℕ → ℝ × ℝ, F (w 0) ∂ν_inf = -ν_val
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hF_cont.aestronglyMeasurable,
      hiid_inf.map_eq 0, P.integral_log_norm_pbcJacobian_eq e α β l lbar hnoise]
    dsimp [ν_val]; ring
  obtain ⟨N, G_kolm, hN_ge, _, hG_meas_lt, hG_bd⟩ := cor_Kolm1_range hυ_iid hυ_int
    (⟨by linarith [hγ.1], by linarith [hγ.2]⟩ : γ / 2 ∈ Set.Ioo (0 : ℝ) 1) hε_pos
  rw [hmean] at hG_bd
  have hG_sub : G_kolm ⊆ P.goodLogPrefix e α β l lbar ν_val ε N := fun w hw r hr ↦ by
    have h1 := hG_bd w hw r hr
    exact ⟨by dsimp only [υ, F] at h1; linarith [h1.1], by dsimp only [υ, F] at h1; linarith [h1.2]⟩
  have hN_cont : Continuous (fun q : ℝ × ℝ ↦
      ‖conjCLM e (P.pbcJacobian (α + l * q.1) (β + lbar * q.2))‖) :=
    (P.continuous_norm_conjCLM_pbcJacobian e).comp
      (f := fun q : ℝ × ℝ ↦ (α + l * q.1, β + lbar * q.2)) (by fun_prop)
  obtain ⟨C_J, hC_J⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hN_cont.continuousOn
  obtain ⟨δ, hδ, η, hη, hdecay⟩ :=
    P.exists_exp_decay_of_log_sum_bounds e hν_val hN_ge (le_max_left 1 C_J)
  refine ⟨μ_rate, hμ_pos, η, hη, δ, hδ, N, ν_val, ε, hν_val, hε_pos,
    P.measurableSet_goodLogPrefix e α β l lbar ν_val ε N, hG_meas_lt.trans_le (measure_mono hG_sub),
    fun k ω u_k hw_good hu_k n ↦ ?_⟩
  refine hdecay (fun j ↦ α + l * ξ (k + j) ω) (fun j ↦ β + lbar * χ (k + j) ω)
    (fun m ↦ (hctrl.abs_one_sub_le_one
      (hnoise.ξ_abs_le_one (k + (m + 1)) ω) (hnoise.χ_abs_le_one (k + (m + 1)) ω)).1)
    (fun m ↦ (hctrl.abs_one_sub_le_one
      (hnoise.ξ_abs_le_one (k + (m + 1)) ω) (hnoise.χ_abs_le_one (k + (m + 1)) ω)).2)
    (fun m ↦ ?_) (fun r hr ↦ ?_) u_k hu_k n
  · have hb := hC_J (ξ (k + (m + 1)) ω, χ (k + (m + 1)) ω)
      ⟨hnoise.ξ_mem_Icc _ ω, hnoise.χ_mem_Icc _ ω⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_right _ _)
  · simpa only [Nat.add_assoc] using hw_good r hr

/-- For each fixed time `k : ℕ`, there exists a shifted SLLN event `Λk` of probability strictly
exceeding `1 - γ` on which any trajectory starting inside the `e`-ball of radius `δ` around $K$
decays exponentially at rate `μ_rate`. -/
theorem lem_locKolmtauk {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    {α β l lbar : ℝ} (hctrl : StochControlAdmissible α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ)
    (hcond : ∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ < 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0,
      ∀ k : ℕ, ∃ Λk : Set Ω, MeasurableSet Λk ∧ ENNReal.ofReal (1 - γ) < μ Λk ∧
        ∀ (Ωk : Set Ω) (θ : Ω → Fin 2 → ℝ),
          (∀ ω ∈ Ωk, ‖e (θ ω - P.equilibrium)‖ < δ) →
          ∀ ω ∈ Ωk ∩ Λk, ∀ n : ℕ,
            ‖e (P.varTrajectory (fun j ↦ α + l * ξ (k + j) ω)
              (fun j ↦ β + lbar * χ (k + j) ω) (θ ω) n - P.equilibrium)‖ ≤
                η * Real.exp (-μ_rate * n) := by
  obtain ⟨μ_rate, hμ, η, hη, δ, hδ, N, ν_val, ε, _, _, hB_meas, hB_lt, hdecay⟩ :=
    P.exists_goodLogPrefix_decay_params e hctrl hnoise hcond hγ
  refine ⟨μ_rate, hμ, η, hη, δ, hδ, fun k ↦ ?_⟩
  let w : ℕ → Ω → ℝ × ℝ := fun m ω ↦ (ξ (m + 1) ω, χ (m + 1) ω)
  have hw : IsIIDSample w ν μ := hnoise.isIIDSample.comp_injective Nat.succ_injective
  let Λk : Set Ω := (fun ω (m : ℕ) ↦ w (k + m) ω) ⁻¹' P.goodLogPrefix e α β l lbar ν_val ε N
  have hm_shift : Measurable (fun ω (m : ℕ) ↦ w (k + m) ω) :=
    Measurable.of_eval fun m ↦ hw.measurable (k + m)
  refine ⟨Λk, hm_shift hB_meas, ?_, fun Ωk θ hθ ω ⟨hωΩ, hωΛ⟩ n ↦ ?_⟩
  · have hμΛ : μ Λk = Measure.infinitePi (fun _ : ℕ ↦ ν)
        (P.goodLogPrefix e α β l lbar ν_val ε N) := by
      rw [← hw.map_shift_eq_infinitePi k, Measure.map_apply hm_shift hB_meas]
    rw [hμΛ]; exact (ENNReal.ofReal_le_ofReal (by linarith [hγ.1])).trans_lt hB_lt
  · exact hdecay k ω (θ ω) (by simpa only [Λk, mem_preimage, w, Nat.add_assoc] using hωΛ)
      (hθ ω hωΩ) n

/-- Stopping-event decay bound: on any `hτ.measurableSpace`-measurable event `A ⊆ {ω | τ ω ≠ ⊤}`
where `U_τ ∈ B_e(K, δ)`, the post-`τ` trajectory decays exponentially and converges to $K$ on a
measurable subset `Ωγ ⊆ A` with `μ Ωγ ≥ (1 - γ / 2) * μ A` (and strictly `> (1 - γ / 2) * μ A`
when `μ A ≠ 0`). -/
theorem thm_locKolm_of_event {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    {α β l lbar : ℝ} (hctrl : StochControlAdmissible α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ)
    (hcond : ∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ < 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0,
      ∀ (u₀ : Fin 2 → ℝ) (τ : Ω → WithTop ℕ)
        (hτ : IsStoppingTime (stochFiltration ξ χ hnoise.measurable_ξ hnoise.measurable_χ) τ)
        (A : Set Ω), MeasurableSet[hτ.measurableSpace] A → A ⊆ {ω | τ ω ≠ ⊤} →
        (∀ ω ∈ A, ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω ((τ ω).untopD 0) -
          P.equilibrium)‖ < δ) →
        ∃ Ωγ : Set Ω, MeasurableSet Ωγ ∧ Ωγ ⊆ A ∧
          ENNReal.ofReal (1 - γ / 2) * μ A ≤ μ Ωγ ∧
          (μ A ≠ 0 → ENNReal.ofReal (1 - γ / 2) * μ A < μ Ωγ) ∧
          ∀ ω ∈ Ωγ,
            (∀ m ≥ (τ ω).untopD 0,
              ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω m - P.equilibrium)‖ ≤
                η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))) ∧
            Tendsto (fun m : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω m)
              atTop (𝓝 P.equilibrium) := by
  have := hnoise.isProbabilityMeasure_left
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
  obtain ⟨μ_rate, hμ, η, hη, δ, hδ, N, ν_val, ε, _, _, hB_meas, hB_lt, hdecay⟩ :=
    P.exists_goodLogPrefix_decay_params e hctrl hnoise hcond hγ
  refine ⟨μ_rate, hμ, η, hη, δ, hδ, fun u₀ τ hτ A hA hA_fin hA_ball ↦ ?_⟩
  let w : ℕ → Ω → ℝ × ℝ := fun m ω ↦ (ξ (m + 1) ω, χ (m + 1) ω)
  have hw : IsIIDSample w ν μ := hnoise.isIIDSample.comp_injective Nat.succ_injective
  let B := P.goodLogPrefix e α β l lbar ν_val ε N
  let Ωγ : Set Ω := A ∩ (fun ω (m : ℕ) ↦ w ((τ ω).untopD 0 + m) ω) ⁻¹' B
  have hΩγ_meas : MeasurableSet Ωγ := (hτ.measurableSpace_le _ hA).inter
    ((measurable_postStoppedTraj hw.measurable hτ) hB_meas)
  have hμ_eq : μ Ωγ = μ A * Measure.infinitePi (fun _ : ℕ ↦ ν) B :=
    hw.measure_inter_postStoppedTraj_eq_mul_of_subset_ne_top
      (le_of_eq (stochFiltration_def ξ χ hnoise.measurable_ξ hnoise.measurable_χ))
      hτ hA hA_fin hB_meas
  refine ⟨Ωγ, hΩγ_meas, inter_subset_left, ?_, fun hAne ↦ ?_, fun ω ⟨hωA, hωB⟩ ↦ ?_⟩
  · rw [hμ_eq, mul_comm]; gcongr
  · rw [hμ_eq, mul_comm]; exact ENNReal.mul_lt_mul_right hAne (measure_ne_top μ A) hB_lt
  · have hbound : ∀ m ≥ (τ ω).untopD 0,
        ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω m - P.equilibrium)‖ ≤
          η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ))) := by
      intro m hm; let k := (τ ω).untopD 0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [P.stochTrajectory_add, P.stochTrajectory_apply, Nat.cast_add, add_sub_cancel_left]
      exact hdecay k ω (P.stochTrajectory α β l lbar ξ χ u₀ ω k)
        (by simpa only [mem_preimage, w, k] using hωB) (hA_ball ω hωA) n
    refine ⟨hbound, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le (m : ℕ) : ‖P.stochTrajectory α β l lbar ξ χ u₀ ω m - P.equilibrium‖ ≤
        ‖eL.symm.toContinuousLinearMap‖ *
          ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω m - P.equilibrium)‖ := by
      have h := eL.symm.toContinuousLinearMap.le_opNorm
        (e (P.stochTrajectory α β l lbar ξ χ u₀ ω m - P.equilibrium))
      change ‖e.symm (e _)‖ ≤ _ at h; rwa [e.symm_apply_apply] at h
    have hdom : Tendsto (fun m : ℕ ↦ ‖eL.symm.toContinuousLinearMap‖ *
        (η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ))))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun m : ℕ ↦ -μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))
          atTop atBot := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (Real.tendsto_exp_atBot.comp hexp |>.const_mul η).const_mul
        ‖eL.symm.toContinuousLinearMap‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop ((τ ω).untopD 0)] with m hm
    exact (hnorm_le m).trans (mul_le_mul_of_nonneg_left (hbound m hm) (norm_nonneg _))

/-- For any almost surely finite stopping time `τ` adapted to `stochFiltration ξ χ`, if
`U_τ ∈ B_e(K, δ)` almost surely on `{τ = k}`, then for any `γ ∈ (0, 1)`:
* (i) there exists a measurable event `Ωγ` of probability `> 1 - γ` on which `U_m` decays
  exponentially after `τ` and converges to `K`;
* (ii) there exist a measurable event `Ωγ1` of probability `> 1 - γ` and a nonrandom time `n₀ : ℕ`
  such that `‖e (U_m ω - K)‖ ≤ η * exp (-μ_rate * (m - n₀))` for all `m ≥ n₀` on `Ωγ1`. -/
theorem thm_locKolm {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    {α β l lbar : ℝ} (hctrl : StochControlAdmissible α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ)
    (hcond : ∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ < 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0,
      ∀ (u₀ : Fin 2 → ℝ) (τ : Ω → WithTop ℕ),
        IsStoppingTime (stochFiltration ξ χ hnoise.measurable_ξ hnoise.measurable_χ) τ →
        (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
        (∀ᵐ ω ∂μ, ∀ k : ℕ, τ ω = k →
          ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium)‖ < δ) →
        (∃ Ωγ : Set Ω, MeasurableSet Ωγ ∧ ENNReal.ofReal (1 - γ) < μ Ωγ ∧
          ∀ ω ∈ Ωγ,
            (∀ m ≥ (τ ω).untopD 0,
              ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω m - P.equilibrium)‖ ≤
                η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))) ∧
            Tendsto (fun m : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω m) atTop (𝓝 P.equilibrium)) ∧
        (∃ (Ωγ1 : Set Ω) (n₀ : ℕ), MeasurableSet Ωγ1 ∧ ENNReal.ofReal (1 - γ) < μ Ωγ1 ∧
          ∀ ω ∈ Ωγ1, ∀ m ≥ n₀,
            ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω m - P.equilibrium)‖ ≤
              η * Real.exp (-μ_rate * ((m : ℝ) - (n₀ : ℝ)))) := by
  have := hnoise.isProbabilityMeasure_left
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
  obtain ⟨μ_rate, hμ, η, hη, δ, hδ, hmain⟩ := P.thm_locKolm_of_event e hctrl hnoise hcond hγ
  refine ⟨μ_rate, hμ, η, hη, δ, hδ, fun u₀ τ hτ hfin hball ↦ ?_⟩
  let ℱ := stochFiltration ξ χ hnoise.measurable_ξ hnoise.measurable_χ
  let A : Set Ω := {ω | τ ω ≠ ⊤ ∧
    ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω ((τ ω).untopD 0) - P.equilibrium)‖ < δ}
  have hA_meas : MeasurableSet[hτ.measurableSpace] A := by
    rw [show A = ⋃ k : ℕ, ({ω | ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium)‖ < δ} ∩
        {ω | τ ω = (k : WithTop ℕ)}) by
      ext ω; simp only [A, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hne, hbd⟩ ↦ ?_, fun ⟨k, hbd, hval⟩ ↦ ?_⟩
      · cases hval : τ ω with
        | top => exact (hne hval).elim
        | coe k =>
          simp only [hval, WithTop.untopD_coe] at hbd
          exact ⟨k, hbd, rfl⟩
      · simp only [hval]; exact ⟨WithTop.coe_ne_top, hbd⟩]
    refine MeasurableSet.iUnion fun k ↦ (hτ.measurableSet_inter_eq_iff _ k).mpr ?_
    have h2m : Measurable[ℱ k] (fun ω ↦
        ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium)‖) :=
      (continuous_norm.comp
        (eL.continuous.comp (continuous_id.sub continuous_const))).measurable.comp
        (P.stronglyAdapted_stochTrajectory α β l lbar ξ χ hnoise.measurable_ξ
          hnoise.measurable_χ u₀ k).measurable
    exact (h2m measurableSet_Iio).inter (hτ.measurableSet_eq_of_countable k)
  have hμA : μ A = 1 := by
    have hae : ∀ᵐ ω ∂μ, ω ∈ A := by
      filter_upwards [hfin, hball] with ω h1 h2
      cases hval : τ ω with
      | top => exact (h1 hval).elim
      | coe k =>
        dsimp only [A, mem_ofPred_eq]
        rw [hval, WithTop.untopD_coe]
        exact ⟨WithTop.coe_ne_top, h2 k hval⟩
    exact (prob_compl_eq_zero_iff (hτ.measurableSpace_le _ hA_meas)).mp (ae_iff.mp hae)
  obtain ⟨Ωγ, hΩγ_meas, hΩγ_sub, _, hμΩγ_lt, hΩγ_prop⟩ :=
    hmain u₀ τ hτ A hA_meas (fun _ h ↦ h.1) (fun _ h ↦ h.2)
  rw [hμA, mul_one] at hμΩγ_lt
  have hμΩγ_gt : ENNReal.ofReal (1 - γ / 2) < μ Ωγ := hμΩγ_lt one_ne_zero
  have hpart1 : ENNReal.ofReal (1 - γ) < μ Ωγ :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hγ.2])).mpr (by linarith [hγ.1])).trans hμΩγ_gt
  refine ⟨⟨Ωγ, hΩγ_meas, hpart1, hΩγ_prop⟩, ?_⟩
  let E : ℕ → Set Ω := fun n ↦ {ω | τ ω ≤ (n : WithTop ℕ)}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ ℱ.le n _ (hτ n)
  have htend : Tendsto (fun n : ℕ ↦ μ (E n)) atTop (𝓝 1) := by
    have hsub : {ω | τ ω ≠ ⊤} ⊆ ⋃ n : ℕ, E n := fun ω hω ↦ by
      cases hval : τ ω with
      | top => exact (hω hval).elim
      | coe n => exact mem_iUnion.mpr ⟨n, by simp [E, hval]⟩
    rw [← (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)).mp
      (measure_mono_null (Set.compl_subset_compl.mpr hsub) (ae_iff.mp hfin))]
    exact tendsto_measure_iUnion_atTop fun _ _ h _ hω ↦ hω.trans (WithTop.coe_le_coe.mpr h)
  obtain ⟨n₀, hn₀_lt⟩ := ((tendsto_order.1 htend).1 (ENNReal.ofReal (1 - γ / 2))
    (ENNReal.ofReal_lt_one.mpr (by linarith [hγ.1]))).exists
  let Ωγ1 : Set Ω := Ωγ ∩ E n₀
  have hΩγ1_meas : MeasurableSet Ωγ1 := hΩγ_meas.inter (hE_meas n₀)
  have hcompl_lt (S : Set Ω) (hS : MeasurableSet S) (hgt : ENNReal.ofReal (1 - γ / 2) < μ S) :
      μ Sᶜ < ENNReal.ofReal (γ / 2) := by
    by_contra! hle
    have hsum := measure_add_measure_compl hS (μ := μ); rw [measure_univ] at hsum
    have h1 : (1 : ℝ≥0∞) < μ S + μ Sᶜ := calc
      (1 : ℝ≥0∞) = ENNReal.ofReal (1 - γ / 2) + ENNReal.ofReal (γ / 2) := by
        rw [← ENNReal.ofReal_add (by linarith [hγ.2]) (by linarith [hγ.1]), sub_add_cancel,
          ENNReal.ofReal_one]
      _ < μ S + ENNReal.ofReal (γ / 2) := ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hgt
      _ ≤ μ S + μ Sᶜ := add_le_add_right hle _
    exact h1.ne hsum.symm
  have hΩγ1_gt : ENNReal.ofReal (1 - γ) < μ Ωγ1 := by
    have hcompl_union : μ Ωγ1ᶜ < ENNReal.ofReal γ := calc
      μ Ωγ1ᶜ = μ (Ωγᶜ ∪ (E n₀)ᶜ) := by rw [Set.compl_inter]
      _ ≤ μ Ωγᶜ + μ (E n₀)ᶜ := measure_union_le _ _
      _ < ENNReal.ofReal (γ / 2) + ENNReal.ofReal (γ / 2) :=
          ENNReal.add_lt_add (hcompl_lt Ωγ hΩγ_meas hμΩγ_gt) (hcompl_lt (E n₀) (hE_meas n₀) hn₀_lt)
      _ = ENNReal.ofReal γ := by
          rw [← ENNReal.ofReal_add (by linarith [hγ.1]) (by linarith [hγ.1]), add_halves]
    by_contra! hle
    have hsum := measure_add_measure_compl hΩγ1_meas (μ := μ); rw [measure_univ] at hsum
    have hlt : μ Ωγ1 + μ Ωγ1ᶜ < 1 := calc
      μ Ωγ1 + μ Ωγ1ᶜ ≤ ENNReal.ofReal (1 - γ) + μ Ωγ1ᶜ := add_le_add_left hle _
      _ < ENNReal.ofReal (1 - γ) + ENNReal.ofReal γ :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hcompl_union
      _ = 1 := by
          rw [← ENNReal.ofReal_add (by linarith [hγ.2]) (by linarith [hγ.1]), sub_add_cancel,
            ENNReal.ofReal_one]
    exact hlt.ne hsum
  refine ⟨Ωγ1, n₀, hΩγ1_meas, hΩγ1_gt, fun ω ⟨hω1, hω2⟩ m hm ↦ ?_⟩
  have hk_le : (τ ω).untopD 0 ≤ n₀ := by
    have hne : τ ω ≠ ⊤ := (hΩγ_sub hω1).1
    cases hval : τ ω with
    | top => exact (hne hval).elim
    | coe k =>
      simp only [E, mem_ofPred_eq, hval] at hω2
      rw [WithTop.untopD_coe]
      exact WithTop.coe_le_coe.mp hω2
  refine (hΩγ_prop ω hω1).1 m (hk_le.trans hm) |>.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hη.le)
  have hk_cast : (((τ ω).untopD 0 : ℕ) : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hk_le
  nlinarith

end RickerParams

end LocalKolmogorovStability

end Papers.arxiv_2512_10919
