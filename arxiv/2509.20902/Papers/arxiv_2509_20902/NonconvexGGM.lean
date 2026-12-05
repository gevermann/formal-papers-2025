module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20902.EuclideanGradMapping
public import Papers.arxiv_2509_20902.ComplexityGauge
public import PaperLib.Optimization.FirstOrder.GlobalCurvature
public import PaperLib.Optimization.FirstOrder.CurvatureIntegral
public import PaperLib.Optimization.FirstOrder.HolderSmoothness

import Papers.arxiv_2509_20902.UniversalOracle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonconvex Universal General Gradient Method (GGM)

Formalizes Section 4 (`\label{sc-NonConv}`, lines 839–986) of Nesterov's paper:
1. `th-Crit` (`SelfGMArXiv.tex:840–869`): first-order optimality tightness at
   $T = \mathcal{T}_M(\bar x)$ (`gradMapping_crit_lower_bound_of_isMinOn`,
   `gradMapping_crit_lower_bound`).
2. `met-GGM` (`SelfGMArXiv.tex:872–899`): recursive Universal General Gradient Method
   (`ggmStepCond`, `ggmStepIndex`, `ggmSeq`, `ggmPoint`, `ggmLip`, `ggmCandLip`, `ggmCandPoint`,
   `ggmCandDual`, `ggmStoppedAt`).
3. Repaired `th-GGM` (`SelfGMArXiv.tex:901–963`): finite termination (`kBar ≤ N`) with
   $M_k \le \hat\gamma_f(\epsilon_N)$ for `2 ≤ N` on general `D` (`ggm_terminates`) and on
   `D = Set.univ` (`ggm_terminates_univ`).
4. `ex-Holder` (`SelfGMArXiv.tex:965–986`): Hölder-gradient specialization (`HasHolderGradOn` and
   `StrongDual` forms), sufficient `N` inequality (`holder_ggm_suff_ineq`,
   `holder_ggm_stop_cond`, `hasHolderGradOn_ggm_stop_cond`, `ggm_terminates_univ_of_holderGrad`),
   and witness `exists_ggm_half_norm_sq_witness`.

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 4 (`\label{sc-NonConv}`, lines 839–986): `\label{th-Crit}`, `\label{eq-Crit}`,
  `\label{met-GGM}`, `\label{th-GGM}`, `\label{eq-GGMStop}`, `\label{eq-UpMG}`, `\label{eq-ED}`,
  `\label{eq-UpM}`, `\label{ex-Holder}`, `\label{def-Hold}`.

## Formalization notes

- Iteration-count boundary in `\label{th-GGM}` (`SelfGMArXiv.tex:903`, `arXiv:2509.20902v1`):
  the printed statement assumes `N ≥ 1`, which fails at `N = 1` because `ε_1 = 2 Δ_0 > Δ_0`
  reverses the antitonicity inequality `M_0 ≤ \hat\gamma_f(\Delta_0) \le \hat\gamma_f(\epsilon_N)`.
  Formalized here with `2 ≤ N`.
- Minor notation typo in `\label{met-GGM}` (`SelfGMArXiv.tex:889`, `arXiv:2509.20902v1`):
  prints `x^+_k` for `x_k^i`.
-/

public section

noncomputable section

open Filter MeasureTheory Optimization Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2509_20902

/-! ### Optimality tightness of the Euclidean gradient mapping (`th-Crit`) -/

section CritBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dimension-free optimality tightness at any minimizer `T ∈ Q` of `gradMapObj f g M xBar`
(`th-Crit`, `eq-Crit`). -/
theorem gradMapping_crit_lower_bound_of_isMinOn [CompleteSpace E] {Q D : Set E}
    {f : E → ℝ} {g : E → StrongDual ℝ E} (hdom : HasGlobalCurvatureDom f D)
    (hf' : ∀ z ∈ D, HasFDerivWithinAt f (g z) D z) (hQ_conv : Convex ℝ Q) (hQD : Q ⊆ D)
    {ε M : ℝ} (hε : 0 < ε) (him : ε / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D)
    (hM : integralCurvatureScaleBound f D ε ≤ M) {xBar T : E} (hxBar : xBar ∈ Q) (hT : T ∈ Q)
    (hT_min : IsMinOn (gradMapObj f g M xBar) Q T) {x : E} (hx : x ∈ Q) :
    -(3 / 2 : ℝ) * ε - (2 / M) * ‖gradMapDual Q f g M xBar‖ ^ 2 - 2 * M * ‖x - T‖ ^ 2 ≤
      g T (x - T) := by
  have hM_pos : 0 < M := (integralCurvatureScaleBound_pos hdom hε him).trans_le hM
  have hT_eq : gradMapping Q f g M xBar = T := gradMapping_eq_of_isMinOn hQ_conv hM_pos hT hT_min
  have hTx := (abs_le.1
    (abs_sub_sub_le_integralCurvatureScaleBound hdom hf' hε him hM (hQD hT) (hQD hx))).2
  have hBx := (abs_le.1
    (abs_sub_sub_le_integralCurvatureScaleBound hdom hf' hε him hM (hQD hxBar) (hQD hx))).1
  have hBT := (abs_le.1
    (abs_sub_sub_le_integralCurvatureScaleBound hdom hf' hε him hM (hQD hxBar) (hQD hT))).2
  have hopt := gradMapping_optimality_of_isMinOn hQ_conv hT hT_min x hx
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply] at hopt
  have hgx_split : g xBar (x - xBar) = g xBar (x - T) + g xBar (T - xBar) := by
    rw [← map_add]; congr 1; abel
  have hdual_opt : gradMapDual Q f g M xBar (x - T) ≤ g xBar (x - T) := by
    rw [gradMapDual_apply, hT_eq, show T - xBar = -(xBar - T) by abel, inner_neg_left] at *
    linarith
  have htri : ‖x - xBar‖ ^ 2 ≤ 2 * ‖T - xBar‖ ^ 2 + 2 * ‖x - T‖ ^ 2 := by
    have hnorm := norm_add_le (x - T) (T - xBar)
    rw [show (x - T) + (T - xBar) = x - xBar by abel] at hnorm
    nlinarith [sq_nonneg (‖x - T‖ - ‖T - xBar‖), norm_nonneg (x - xBar)]
  have hdual_cs : gradMapDual Q f g M xBar (T - x) ≤
      (M / 2 : ℝ) * (‖T - xBar‖ ^ 2 + ‖x - T‖ ^ 2) := by
    have hnorm_d : ‖gradMapDual Q f g M xBar‖ = M * ‖T - xBar‖ := by
      rw [norm_gradMapDual_of_nonneg hM_pos.le xBar, hT_eq, norm_sub_rev]
    have hle_op : gradMapDual Q f g M xBar (T - x) ≤ ‖gradMapDual Q f g M xBar‖ * ‖T - x‖ :=
      (le_abs_self _).trans <| by
        simpa [Real.norm_eq_abs] using (gradMapDual Q f g M xBar).le_opNorm (T - x)
    rw [hnorm_d, norm_sub_rev T x] at hle_op
    nlinarith [sq_nonneg (‖T - xBar‖ - ‖x - T‖)]
  have hdual_neg : gradMapDual Q f g M xBar (x - T) = -gradMapDual Q f g M xBar (T - x) := by
    rw [show x - T = -(T - x) by abel, map_neg]
  have hsq_eq : (2 / M) * ‖gradMapDual Q f g M xBar‖ ^ 2 = 2 * M * ‖T - xBar‖ ^ 2 := by
    rw [norm_gradMapDual_of_nonneg hM_pos.le xBar, hT_eq, norm_sub_rev]; field_simp [hM_pos.ne']
  have hm_tri : M * ‖x - xBar‖ ^ 2 ≤ 2 * M * ‖T - xBar‖ ^ 2 + 2 * M * ‖x - T‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left htri hM_pos.le]
  linarith

/-- Finite-dimensional optimality tightness at `T = gradMapping Q f g M xBar` on a closed convex
set `Q ⊆ D` (`th-Crit`, `eq-Crit`). -/
theorem gradMapping_crit_lower_bound [FiniteDimensional ℝ E] {Q D : Set E}
    {f : E → ℝ} {g : E → StrongDual ℝ E} (hdom : HasGlobalCurvatureDom f D)
    (hf' : ∀ z ∈ D, HasFDerivWithinAt f (g z) D z) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (hQD : Q ⊆ D) {ε M : ℝ} (hε : 0 < ε)
    (him : ε / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D)
    (hM : integralCurvatureScaleBound f D ε ≤ M) {xBar : E} (hxBar : xBar ∈ Q)
    {x : E} (hx : x ∈ Q) :
    let T := gradMapping Q f g M xBar;
    -(3 / 2 : ℝ) * ε - (2 / M) * ‖gradMapDual Q f g M xBar‖ ^ 2 - 2 * M * ‖x - T‖ ^ 2 ≤
      g T (x - T) := by
  have hM_pos : 0 < M := (integralCurvatureScaleBound_pos hdom hε him).trans_le hM
  exact gradMapping_crit_lower_bound_of_isMinOn hdom hf' hQ_conv hQD hε him hM hxBar
    (gradMapping_mem hQ_closed hQ_conv ⟨xBar, hxBar⟩ hM_pos xBar)
    (isMinOn_gradMapping hQ_closed hQ_conv ⟨xBar, hxBar⟩ hM_pos xBar) hx

end CritBound

/-! ### Universal General Gradient Method (`met-GGM`) -/

section GGMMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inner line-search acceptance predicate for `met-GGM` at step index `i : ℕ`. -/
def ggmStepCond (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (δ M : ℝ) (x : E) (i : ℕ) : Prop :=
  ‖gradMapDual Q f g ((2 : ℝ) ^ i * M) x‖ ≤ δ ∨
    (1 / 4 : ℝ) * ((2 : ℝ) ^ i * M) * ‖gradMapping Q f g ((2 : ℝ) ^ i * M) x - x‖ ^ 2 ≤
      f x - f (gradMapping Q f g ((2 : ℝ) ^ i * M) x)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ggmStepCond`. -/
theorem ggmStepCond_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (δ M : ℝ) (x : E) (i : ℕ) : ggmStepCond Q f g δ M x i =
      (‖gradMapDual Q f g ((2 : ℝ) ^ i * M) x‖ ≤ δ ∨
        (1 / 4 : ℝ) * ((2 : ℝ) ^ i * M) * ‖gradMapping Q f g ((2 : ℝ) ^ i * M) x - x‖ ^ 2 ≤
          f x - f (gradMapping Q f g ((2 : ℝ) ^ i * M) x)) := by rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2509.20902».ggmStepCond`. -/
@[simp, grind =]
theorem ggmStepCond_iff (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (δ M : ℝ) (x : E) (i : ℕ) : ggmStepCond Q f g δ M x i ↔
      ‖gradMapDual Q f g ((2 : ℝ) ^ i * M) x‖ ≤ δ ∨
        (1 / 4 : ℝ) * ((2 : ℝ) ^ i * M) * ‖gradMapping Q f g ((2 : ℝ) ^ i * M) x - x‖ ^ 2 ≤
          f x - f (gradMapping Q f g ((2 : ℝ) ^ i * M) x) := by rfl

/-- Minimal inner backtracking index `i_k : ℕ` for `met-GGM` at `(x, M)`. -/
def ggmStepIndex (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ M : ℝ) (x : E) : ℕ :=
  @dite ℕ (∃ i : ℕ, ggmStepCond Q f g δ M x i) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ggmStepIndex`. -/
theorem ggmStepIndex_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ M : ℝ) (x : E) :
    ggmStepIndex Q f g δ M x =
      @dite ℕ (∃ i : ℕ, ggmStepCond Q f g δ M x i) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by rfl

/-- Whenever an admissible inner index exists, `ggmStepIndex` satisfies `ggmStepCond`. -/
theorem ggmStepIndex_spec {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E} {δ M : ℝ} {x : E}
    (h : ∃ i : ℕ, ggmStepCond Q f g δ M x i) :
    ggmStepCond Q f g δ M x (ggmStepIndex Q f g δ M x) := by
  rw [ggmStepIndex_def, dite_eq_left h]; exact @Nat.find_spec _ (Classical.decPred _) h

/-- Minimality of `ggmStepIndex`. -/
theorem ggmStepIndex_le {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E} {δ M : ℝ} {x : E}
    {i : ℕ} (hi : ggmStepCond Q f g δ M x i) : ggmStepIndex Q f g δ M x ≤ i := by
  have hex : ∃ j : ℕ, ggmStepCond Q f g δ M x j := ⟨i, hi⟩
  rw [ggmStepIndex_def, dite_eq_left hex]; exact @Nat.find_min' _ (Classical.decPred _) hex i hi

/-- Any index strictly smaller than `ggmStepIndex` violates `ggmStepCond`. -/
theorem not_ggmStepCond_of_lt {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E} {δ M : ℝ} {x : E}
    {i : ℕ} (hi : i < ggmStepIndex Q f g δ M x) : ¬ ggmStepCond Q f g δ M x i := by
  by_cases hex : ∃ j : ℕ, ggmStepCond Q f g δ M x j
  · rw [ggmStepIndex_def, dite_eq_left hex] at hi
    exact @Nat.find_min _ (Classical.decPred _) hex i hi
  · rw [ggmStepIndex_def, dite_eq_right hex] at hi; exact (Nat.not_lt_zero i hi).elim

/-- Recursive `(x_k, M_k)` trajectory of the Universal General Gradient Method (`met-GGM`). -/
def ggmSeq (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : E × ℝ :=
  Nat.rec (x₀, M₀) (fun _ p ↦ let i := ggmStepIndex Q f g δ p.2 p.1;
    (gradMapping Q f g ((2 : ℝ) ^ i * p.2) p.1, (1 / 2 : ℝ) * ((2 : ℝ) ^ i * p.2))) k

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ggmSeq`. -/
theorem ggmSeq_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : ggmSeq Q f g δ x₀ M₀ k = Nat.rec (x₀, M₀) (fun _ p ↦
      let i := ggmStepIndex Q f g δ p.2 p.1;
      (gradMapping Q f g ((2 : ℝ) ^ i * p.2) p.1, (1 / 2 : ℝ) * ((2 : ℝ) ^ i * p.2))) k := by rfl

/-- Base step `k = 0` of `ggmSeq`. -/
@[simp, grind =] theorem ggmSeq_zero (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (δ : ℝ) (x₀ : E) (M₀ : ℝ) : ggmSeq Q f g δ x₀ M₀ 0 = (x₀, M₀) := by rfl

/-- Recursion step `k + 1` of `ggmSeq`. -/
theorem ggmSeq_succ (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : ggmSeq Q f g δ x₀ M₀ (k + 1) =
      let p := ggmSeq Q f g δ x₀ M₀ k; let i := ggmStepIndex Q f g δ p.2 p.1
      (gradMapping Q f g ((2 : ℝ) ^ i * p.2) p.1, (1 / 2 : ℝ) * ((2 : ℝ) ^ i * p.2)) := by rfl

/-- Iterate `x_k` generated by `met-GGM` at outer iteration `k`. -/
def ggmPoint (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : E := (ggmSeq Q f g δ x₀ M₀ k).1

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ggmPoint`. -/
theorem ggmPoint_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : ggmPoint Q f g δ x₀ M₀ k = (ggmSeq Q f g δ x₀ M₀ k).1 := by rfl

/-- Initial iterate `ggmPoint ... 0 = x₀`. -/
@[simp, grind =] theorem ggmPoint_zero (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (δ : ℝ) (x₀ : E) (M₀ : ℝ) : ggmPoint Q f g δ x₀ M₀ 0 = x₀ := by rfl

/-- Current Lipschitz estimate `M_k` generated by `met-GGM` at outer iteration `k`. -/
def ggmLip (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : ℝ := (ggmSeq Q f g δ x₀ M₀ k).2

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ggmLip`. -/
theorem ggmLip_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : ggmLip Q f g δ x₀ M₀ k = (ggmSeq Q f g δ x₀ M₀ k).2 := by rfl

/-- Initial Lipschitz estimate `ggmLip ... 0 = M₀`. -/
@[simp, grind =] theorem ggmLip_zero (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (δ : ℝ) (x₀ : E) (M₀ : ℝ) : ggmLip Q f g δ x₀ M₀ 0 = M₀ := by rfl

/-- Candidate accepted Lipschitz parameter `2 ^ i_k * M_k` at outer iteration `k`. -/
def ggmCandLip (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : ℝ :=
  (2 : ℝ) ^ ggmStepIndex Q f g δ (ggmLip Q f g δ x₀ M₀ k) (ggmPoint Q f g δ x₀ M₀ k) *
    ggmLip Q f g δ x₀ M₀ k

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ggmCandLip`. -/
theorem ggmCandLip_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : ggmCandLip Q f g δ x₀ M₀ k =
      (2 : ℝ) ^ ggmStepIndex Q f g δ (ggmLip Q f g δ x₀ M₀ k) (ggmPoint Q f g δ x₀ M₀ k) *
        ggmLip Q f g δ x₀ M₀ k := by rfl

/-- Candidate output point `x_k^{i_k}` at outer iteration `k`. -/
def ggmCandPoint (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : E := gradMapping Q f g (ggmCandLip Q f g δ x₀ M₀ k) (ggmPoint Q f g δ x₀ M₀ k)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ggmCandPoint`. -/
theorem ggmCandPoint_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E)
    (M₀ : ℝ) (k : ℕ) : ggmCandPoint Q f g δ x₀ M₀ k =
      gradMapping Q f g (ggmCandLip Q f g δ x₀ M₀ k) (ggmPoint Q f g δ x₀ M₀ k) := by rfl

/-- Candidate dual gradient mapping functional `B g_k^{i_k}` at outer iteration `k`. -/
def ggmCandDual (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : StrongDual ℝ E :=
  gradMapDual Q f g (ggmCandLip Q f g δ x₀ M₀ k) (ggmPoint Q f g δ x₀ M₀ k)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ggmCandDual`. -/
theorem ggmCandDual_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E)
    (M₀ : ℝ) (k : ℕ) : ggmCandDual Q f g δ x₀ M₀ k =
      gradMapDual Q f g (ggmCandLip Q f g δ x₀ M₀ k) (ggmPoint Q f g δ x₀ M₀ k) := by rfl

/-- Evaluation formula for `ggmCandDual` on vectors `y : E`. -/
@[simp, grind =] theorem ggmCandDual_apply (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (δ : ℝ) (x₀ : E) (M₀ : ℝ) (k : ℕ) (y : E) :
    ggmCandDual Q f g δ x₀ M₀ k y = ggmCandLip Q f g δ x₀ M₀ k *
      ⟪ggmPoint Q f g δ x₀ M₀ k - ggmCandPoint Q f g δ x₀ M₀ k, y⟫_ℝ := by
  rw [ggmCandDual_def, gradMapDual_apply, ggmCandPoint_def]

/-- Recursion identity `ggmPoint ... (k + 1) = ggmCandPoint ... k`. -/
theorem ggmPoint_succ (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : ggmPoint Q f g δ x₀ M₀ (k + 1) = ggmCandPoint Q f g δ x₀ M₀ k := by rfl

/-- Recursion identity `ggmLip ... (k + 1) = (1 / 2) * ggmCandLip ... k`. -/
theorem ggmLip_succ (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : ggmLip Q f g δ x₀ M₀ (k + 1) = (1 / 2 : ℝ) * ggmCandLip Q f g δ x₀ M₀ k := by rfl

/-- Termination predicate at outer iteration `k`: `‖ggmCandDual ... k‖ ≤ δ`. -/
def ggmStoppedAt (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E) (M₀ : ℝ)
    (k : ℕ) : Prop := ‖ggmCandDual Q f g δ x₀ M₀ k‖ ≤ δ

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ggmStoppedAt`. -/
theorem ggmStoppedAt_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (δ : ℝ) (x₀ : E)
    (M₀ : ℝ) (k : ℕ) :
    ggmStoppedAt Q f g δ x₀ M₀ k = (‖ggmCandDual Q f g δ x₀ M₀ k‖ ≤ δ) := by rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2509.20902».ggmStoppedAt`. -/
@[simp, grind =] theorem ggmStoppedAt_iff (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (δ : ℝ) (x₀ : E) (M₀ : ℝ) (k : ℕ) :
    ggmStoppedAt Q f g δ x₀ M₀ k ↔ ‖ggmCandDual Q f g δ x₀ M₀ k‖ ≤ δ := by rfl

end GGMMethod

/-! ### Finite-time termination and Lipschitz bound (`th-GGM`, repaired for `2 ≤ N`) -/

section GGMConvergence

private lemma delta_pos_of_stop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q D : Set E} {f : E → ℝ} {x₀ : E} (hx₀ : x₀ ∈ Q) {fStar δ : ℝ}
    (hfStar : ∀ x ∈ Q, fStar ≤ f x) (hδ : 0 < δ) {N : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ))
    (hstop : (N : ℝ) * globalCurvatureIntegral f D
      ((2 : ℝ) ^ (5 / 2 : ℝ) * ((f x₀ - fStar) / ((N : ℝ) * δ))) < f x₀ - fStar) :
    0 < f x₀ - fStar := by
  have hnn : 0 ≤ f x₀ - fStar := sub_nonneg.2 (hfStar x₀ hx₀)
  exact lt_of_le_of_lt (mul_nonneg hN_pos.le (globalCurvatureIntegral_nonneg f D (by positivity)))
    hstop

private lemma half_sub_mem_image_of_pos_scaleBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {D : Set E} (hdom : HasGlobalCurvatureDom f D)
    {Δ : ℝ} (hΔ : 0 < Δ) (hγ : 0 < integralCurvatureScaleBound f D Δ) :
    Δ / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D := by
  rw [integralCurvatureScaleBound_def] at hγ
  have hs_ne : integralComplexityGauge f D (Δ / 2) ≠ 0 := fun hs0 ↦ by
    rw [hs0, zero_pow two_ne_zero, div_zero] at hγ; exact lt_irrefl 0 hγ
  rw [integralComplexityGauge_def] at hs_ne
  have hne : {r : ℝ | r ∈ curvatureDomain D ∧
      Δ / 2 ≤ globalCurvatureIntegral f D r}.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.1 hemp, Real.sInf_empty] at hs_ne; exact hs_ne rfl
  obtain ⟨R, hR_mem, hR_le⟩ := hne
  exact globalCurvatureIntegral_mem_Icc_image hdom hR_mem (half_pos hΔ).le hR_le

private lemma ggm_scale_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : Set E} (hdom : HasGlobalCurvatureDom f D) {Δ₀ δ : ℝ} {N : ℕ}
    (hΔ₀ : 0 < Δ₀) (hδ : 0 < δ) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hεN_im : (2 * Δ₀ / (N : ℝ)) / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D)
    (hR_mem : (2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ)) ∈ curvatureDomain D)
    (hstop : (N : ℝ) * globalCurvatureIntegral f D
      ((2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ))) < Δ₀) :
    4 * integralCurvatureScaleBound f D (2 * Δ₀ / (N : ℝ)) * (2 * Δ₀ / (N : ℝ)) < δ ^ 2 := by
  set εN : ℝ := 2 * Δ₀ / (N : ℝ); have hεN_pos : 0 < εN := by positivity
  set sN : ℝ := integralComplexityGauge f D (εN / 2)
  have hsN_pos : 0 < sN := integralComplexityGauge_pos hdom (half_pos hεN_pos) hεN_im
  have hsN_mem : sN ∈ curvatureDomain D := integralComplexityGauge_mem_curvatureDomain hεN_im
  have hσ_sN : globalCurvatureIntegral f D sN = εN / 2 :=
    globalCurvatureIntegral_integralComplexityGauge hdom hεN_im
  set R : ℝ := (2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ))
  have hσ_lt : globalCurvatureIntegral f D R < globalCurvatureIntegral f D sN := by
    rw [hσ_sN, show εN / 2 = Δ₀ / (N : ℝ) by dsimp only [εN]; ring]
    exact (lt_div_iff₀' hN_pos).2 hstop
  have hR_lt : R < sN := by
    by_contra hle
    exact absurd ((globalCurvatureIntegral_monotoneOn hdom hsN_mem hR_mem (not_lt.1 hle)).trans_lt
      hσ_lt) (lt_irrefl _)
  have hR_eq : R = (2 : ℝ) ^ (3 / 2 : ℝ) * εN / δ := by
    dsimp only [R, εN]
    have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) = 2 * (2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]
    rw [h2]; field_simp [hN_pos.ne', hδ.ne']
  rw [hR_eq, div_lt_iff₀ hδ] at hR_lt
  have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ) * εN) ^ 2 < (sN * δ) ^ 2 :=
    pow_lt_pow_left₀ hR_lt (by positivity) two_ne_zero
  have h2cube : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]; norm_num
  rw [mul_pow, h2cube, mul_pow, mul_comm (sN ^ 2)] at hsq
  have hlhs : 4 * integralCurvatureScaleBound f D εN * εN * sN ^ 2 = 8 * εN ^ 2 := by
    rw [integralCurvatureScaleBound_def, show integralComplexityGauge f D (εN / 2) = sN from rfl]
    field_simp [hsN_pos.ne']; ring
  exact lt_of_mul_lt_mul_right (by linarith) (sq_nonneg sN)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ggm_quart_gt_half_eps [CompleteSpace E] {Q : Set E} {f : E → ℝ}
    {g : E → StrongDual ℝ E} {M' δ εN γ : ℝ} {x : E} (hM'_pos : 0 < M') (hM'_ub : M' ≤ 2 * γ)
    (hεN_pos : 0 < εN) (hδ : 0 < δ) (hscale : 4 * γ * εN < δ ^ 2)
    (hgt : δ < ‖gradMapDual Q f g M' x‖) :
    εN / 2 < (1 / 4 : ℝ) * M' * ‖gradMapping Q f g M' x - x‖ ^ 2 := by
  have hdn := norm_gradMapDual_of_nonneg (Q := Q) (f := f) (g := g) hM'_pos.le x
  have hquart : (1 / 4 : ℝ) * M' * ‖gradMapping Q f g M' x - x‖ ^ 2 =
      ‖gradMapDual Q f g M' x‖ ^ 2 / (4 * M') := by
    rw [hdn, norm_sub_rev x _]; field_simp [hM'_pos.ne']
  have hsq_gt : δ ^ 2 < ‖gradMapDual Q f g M' x‖ ^ 2 := sq_lt_sq' (by linarith) hgt
  rw [hquart, lt_div_iff₀ (mul_pos (by norm_num) hM'_pos)]
  have h8γ : (εN / 2) * (4 * M') ≤ 4 * γ * εN := by
    rw [show (εN / 2) * (4 * M') = 2 * εN * M' by ring]
    nlinarith [mul_le_mul_of_nonneg_left hM'_ub (mul_pos two_pos hεN_pos).le]
  linarith

private lemma ggm_step_progress [FiniteDimensional ℝ E] {Q D : Set E} {f : E → ℝ}
    {g : E → StrongDual ℝ E} (hdom : HasGlobalCurvatureDom f D)
    (hf' : ∀ z ∈ D, HasFDerivWithinAt f (g z) D z) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (hQD : Q ⊆ D) {Δ₀ δ M : ℝ} {N : ℕ} {x : E} (hx : x ∈ Q)
    (hM_pos : 0 < M) (hM_le : M ≤ integralCurvatureScaleBound f D (2 * Δ₀ / (N : ℝ)))
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hΔ₀ : 0 < Δ₀) (hδ : 0 < δ)
    (hεN_im : (2 * Δ₀ / (N : ℝ)) / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D)
    (hscale : 4 * integralCurvatureScaleBound f D (2 * Δ₀ / (N : ℝ)) * (2 * Δ₀ / (N : ℝ)) <
      δ ^ 2) :
    gradMapping Q f g ((2 : ℝ) ^ ggmStepIndex Q f g δ M x * M) x ∈ Q ∧
      0 < (1 / 2 : ℝ) * ((2 : ℝ) ^ ggmStepIndex Q f g δ M x * M) ∧
      (1 / 2 : ℝ) * ((2 : ℝ) ^ ggmStepIndex Q f g δ M x * M) ≤
        integralCurvatureScaleBound f D (2 * Δ₀ / (N : ℝ)) ∧
      (¬ ‖gradMapDual Q f g ((2 : ℝ) ^ ggmStepIndex Q f g δ M x * M) x‖ ≤ δ →
        Δ₀ / (N : ℝ) <
          f x - f (gradMapping Q f g ((2 : ℝ) ^ ggmStepIndex Q f g δ M x * M) x)) := by
  set εN : ℝ := 2 * Δ₀ / (N : ℝ); have hεN_pos : 0 < εN := by positivity
  set γ : ℝ := integralCurvatureScaleBound f D εN
  have hγ_pos : 0 < γ := integralCurvatureScaleBound_pos hdom hεN_pos hεN_im
  classical
  have hpow_ex : ∃ n : ℕ, γ ≤ (2 : ℝ) ^ n * M := by
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.1
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) (γ / M)).exists
    exact ⟨n, (div_le_iff₀ hM_pos).1 hn⟩
  set iStar : ℕ := Nat.find hpow_ex
  have hiStar_ge : γ ≤ (2 : ℝ) ^ iStar * M := Nat.find_spec hpow_ex
  have hiStar_le : (2 : ℝ) ^ iStar * M ≤ 2 * γ := by
    rcases Nat.eq_zero_or_pos iStar with h0 | hpos
    · rw [h0, pow_zero, one_mul]; linarith
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hj_lt : j < iStar := hj ▸ Nat.lt_succ_self j
      have hlt : (2 : ℝ) ^ j * M < γ := not_le.1 (Nat.find_min hpow_ex hj_lt)
      rw [hj, pow_succ']; linarith
  set MStar : ℝ := (2 : ℝ) ^ iStar * M
  have hMStar_pos : 0 < MStar := hγ_pos.trans_le hiStar_ge
  have hcond_iStar : ggmStepCond Q f g δ M x iStar := by
    rw [ggmStepCond_iff]
    by_cases hstop_i : ‖gradMapDual Q f g MStar x‖ ≤ δ
    · exact Or.inl hstop_i
    · right
      set xStar : E := gradMapping Q f g MStar x
      have hxStar : xStar ∈ Q := gradMapping_mem hQ_closed hQ_conv ⟨x, hx⟩ hMStar_pos x
      have hor := (abs_le.1 (abs_sub_sub_le_integralCurvatureScaleBound hdom hf' hεN_pos hεN_im
        hiStar_ge (hQD hx) (hQD hxStar))).2
      have hgm := inv_mul_norm_gradMapDual_sq_le (f := f) (g := g) hQ_closed hQ_conv hx hMStar_pos
      have hdn := norm_gradMapDual_of_nonneg (Q := Q) (f := f) (g := g) hMStar_pos.le x
      have heq_sq : (1 / MStar) * ‖gradMapDual Q f g MStar x‖ ^ 2 = MStar * ‖xStar - x‖ ^ 2 := by
        rw [hdn, norm_sub_rev x xStar]; field_simp [hMStar_pos.ne']
      have hneg : g x (x - xStar) = -g x (xStar - x) := by
        rw [show x - xStar = -(xStar - x) by abel, map_neg]
      have hq := ggm_quart_gt_half_eps hMStar_pos hiStar_le hεN_pos hδ hscale (not_le.1 hstop_i)
      linarith
  have hex : ∃ i : ℕ, ggmStepCond Q f g δ M x i := ⟨iStar, hcond_iStar⟩
  set i_k : ℕ := ggmStepIndex Q f g δ M x
  have hM_k_pos : 0 < (2 : ℝ) ^ i_k * M := mul_pos (pow_pos zero_lt_two i_k) hM_pos
  have hM_k_ub : (2 : ℝ) ^ i_k * M ≤ 2 * γ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (ggmStepIndex_le hcond_iStar))
      hM_pos.le).trans hiStar_le
  refine ⟨gradMapping_mem hQ_closed hQ_conv ⟨x, hx⟩ hM_k_pos x, by positivity, by linarith, ?_⟩
  intro hnot
  have hdesc := ((ggmStepCond_iff Q f g δ M x i_k).mp (ggmStepIndex_spec hex)).resolve_left hnot
  have hq := ggm_quart_gt_half_eps hM_k_pos hM_k_ub hεN_pos hδ hscale (not_le.1 hnot)
  have hε_eq : εN / 2 = Δ₀ / (N : ℝ) := by dsimp only [εN]; ring
  linarith

/-- **Convergence and complexity bound of the Universal General Gradient Method** (`th-GGM`,
repaired for `2 ≤ N`). -/
theorem ggm_terminates [FiniteDimensional ℝ E] {Q D : Set E} {f : E → ℝ}
    {g : E → StrongDual ℝ E} (hdom : HasGlobalCurvatureDom f D)
    (hf' : ∀ z ∈ D, HasFDerivWithinAt f (g z) D z) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (hQD : Q ⊆ D) {x₀ : E} (hx₀ : x₀ ∈ Q) {fStar : ℝ}
    (hfStar : ∀ x ∈ Q, fStar ≤ f x) {M₀ δ : ℝ} (hM₀_pos : 0 < M₀) (hδ : 0 < δ)
    {N : ℕ} (hN : 2 ≤ N)
    (hM₀_le : M₀ ≤ integralCurvatureScaleBound f D (f x₀ - fStar))
    (hR_mem : (2 : ℝ) ^ (5 / 2 : ℝ) * ((f x₀ - fStar) / ((N : ℝ) * δ)) ∈ curvatureDomain D)
    (hstop : (N : ℝ) * globalCurvatureIntegral f D
      ((2 : ℝ) ^ (5 / 2 : ℝ) * ((f x₀ - fStar) / ((N : ℝ) * δ))) < f x₀ - fStar) :
    ∃ kBar ≤ N, ggmStoppedAt Q f g δ x₀ M₀ kBar ∧
      (∀ k ≤ kBar, ggmLip Q f g δ x₀ M₀ k ≤
        integralCurvatureScaleBound f D (2 * (f x₀ - fStar) / (N : ℝ))) ∧
      ‖ggmCandDual Q f g δ x₀ M₀ kBar‖ ≤ δ ∧ ggmCandPoint Q f g δ x₀ M₀ kBar ∈ Q := by
  set Δ₀ : ℝ := f x₀ - fStar; have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hΔ₀ : 0 < Δ₀ := delta_pos_of_stop hx₀ hfStar hδ hN_pos hstop
  have hΔ_im := half_sub_mem_image_of_pos_scaleBound hdom hΔ₀ (hM₀_pos.trans_le hM₀_le)
  set εN : ℝ := 2 * Δ₀ / (N : ℝ); have hεN_pos : 0 < εN := by positivity
  have hεN_le_Δ : εN ≤ Δ₀ := (div_le_iff₀ hN_pos).2 (by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith)
  have hεN_im : εN / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D := by
    obtain ⟨r₀, hr₀, hr₀_eq⟩ := hΔ_im
    exact globalCurvatureIntegral_mem_Icc_image hdom hr₀ (half_pos hεN_pos).le
      (hr₀_eq.symm ▸ div_le_div_of_nonneg_right hεN_le_Δ zero_le_two)
  have hM₀_le_εN : M₀ ≤ integralCurvatureScaleBound f D εN :=
    hM₀_le.trans (integralCurvatureScaleBound_antitoneOn hdom hεN_pos hεN_le_Δ hΔ_im)
  have hscale := ggm_scale_ineq hdom hΔ₀ hδ hN_pos hεN_im hR_mem hstop
  have hinv : ∀ k : ℕ, ggmPoint Q f g δ x₀ M₀ k ∈ Q ∧ 0 < ggmLip Q f g δ x₀ M₀ k ∧
      ggmLip Q f g δ x₀ M₀ k ≤ integralCurvatureScaleBound f D εN := by
    intro k; induction k with
    | zero => exact ⟨hx₀, hM₀_pos, hM₀_le_εN⟩
    | succ k ih =>
      have hstep := ggm_step_progress hdom hf' hQ_closed hQ_conv hQD ih.1 ih.2.1 ih.2.2 hN_pos
        hΔ₀ hδ hεN_im hscale
      rw [ggmPoint_succ, ggmCandPoint_def, ggmLip_succ, ggmCandLip_def]
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1⟩
  have hex_stop : ∃ kBar < N, ggmStoppedAt Q f g δ x₀ M₀ kBar := by
    by_contra hno; push Not at hno
    have hdec : ∀ k ∈ Finset.range N, Δ₀ / (N : ℝ) <
        f (ggmPoint Q f g δ x₀ M₀ k) - f (ggmPoint Q f g δ x₀ M₀ (k + 1)) := by
      intro k hk; rw [Finset.mem_range] at hk; have ih := hinv k
      have hstep := ggm_step_progress hdom hf' hQ_closed hQ_conv hQD ih.1 ih.2.1 ih.2.2 hN_pos
        hΔ₀ hδ hεN_im hscale
      have hnot_stop : ¬ ‖ggmCandDual Q f g δ x₀ M₀ k‖ ≤ δ := by
        simpa [ggmStoppedAt_iff] using hno k hk
      rw [ggmCandDual_def] at hnot_stop; rw [ggmPoint_succ, ggmCandPoint_def]
      exact hstep.2.2.2 hnot_stop
    have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩ hdec
    have hlhs_sum : ∑ _k ∈ Finset.range N, (Δ₀ / (N : ℝ)) = Δ₀ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']
    have hrhs_sum : ∑ k ∈ Finset.range N,
        (f (ggmPoint Q f g δ x₀ M₀ k) - f (ggmPoint Q f g δ x₀ M₀ (k + 1))) =
          f x₀ - f (ggmPoint Q f g δ x₀ M₀ N) := by
      simpa using Finset.sum_range_sub' (fun k ↦ f (ggmPoint Q f g δ x₀ M₀ k)) N
    have hfN := hfStar _ (hinv N).1; linarith
  obtain ⟨kBar, hkBar_lt, hkBar_stop⟩ := hex_stop; have ih := hinv kBar
  have hstep := ggm_step_progress hdom hf' hQ_closed hQ_conv hQD ih.1 ih.2.1 ih.2.2 hN_pos
    hΔ₀ hδ hεN_im hscale
  refine ⟨kBar, hkBar_lt.le, hkBar_stop, fun k _ ↦ (hinv k).2.2,
    by simpa [ggmStoppedAt_iff] using hkBar_stop, ?_⟩
  rw [ggmCandPoint_def, ggmCandLip_def]; exact hstep.1

/-- Unconstrained-domain (`D = Set.univ`) specialization of `ggm_terminates`, deriving domain
membership automatically from `0 < M₀ ≤ integralCurvatureScaleBound f univ (f x₀ - fStar)`. -/
theorem ggm_terminates_univ [FiniteDimensional ℝ E] {Q : Set E} {f : E → ℝ}
    {g : E → StrongDual ℝ E} (hdom : HasGlobalCurvatureDom f univ)
    (hf' : ∀ z : E, HasFDerivAt f (g z) z) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {x₀ : E} (hx₀ : x₀ ∈ Q) {fStar : ℝ}
    (hfStar : ∀ x ∈ Q, fStar ≤ f x) {M₀ δ : ℝ} (hM₀_pos : 0 < M₀) (hδ : 0 < δ)
    {N : ℕ} (hN : 2 ≤ N)
    (hM₀_le : M₀ ≤ integralCurvatureScaleBound f univ (f x₀ - fStar))
    (hstop : (N : ℝ) * globalCurvatureIntegral f univ
      ((2 : ℝ) ^ (5 / 2 : ℝ) * ((f x₀ - fStar) / ((N : ℝ) * δ))) < f x₀ - fStar) :
    ∃ kBar ≤ N, ggmStoppedAt Q f g δ x₀ M₀ kBar ∧
      (∀ k ≤ kBar, ggmLip Q f g δ x₀ M₀ k ≤
        integralCurvatureScaleBound f univ (2 * (f x₀ - fStar) / (N : ℝ))) ∧
      ‖ggmCandDual Q f g δ x₀ M₀ kBar‖ ≤ δ ∧ ggmCandPoint Q f g δ x₀ M₀ kBar ∈ Q := by
  have hΔ₀ : 0 < f x₀ - fStar := delta_pos_of_stop hx₀ hfStar hδ (by positivity) hstop
  have hΔ_im := half_sub_mem_image_of_pos_scaleBound hdom hΔ₀ (hM₀_pos.trans_le hM₀_le)
  obtain ⟨t₀, _, hμ₀⟩ := exists_pos_globalCurvatureBound_of_pos_mem_image (half_pos hΔ₀) hΔ_im
  exact ggm_terminates hdom (fun z _ ↦ (hf' z).hasFDerivWithinAt) hQ_closed hQ_conv
    (subset_univ Q) hx₀ hfStar hM₀_pos hδ hN hM₀_le
    (mem_curvatureDomain_univ_of_pos hμ₀ (by positivity)) hstop

end GGMConvergence

/-! ### Specialization to Hölder-continuous gradients (`ex-Holder`) -/

section HolderSpecialization

private lemma globalCurvatureBound_const_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {D : Set E} (hD : Bornology.IsBounded D)
    {τ : ℝ} (hτ : Metric.diam D ≤ τ) :
    globalCurvatureBound f D τ = globalCurvatureBound f D (Metric.diam D) := by
  have heq : globalCurvatureSet f D τ = globalCurvatureSet f D (Metric.diam D) := by
    ext d; constructor <;> rintro ⟨x, hx, y, hy, α, hα, hxy, rfl⟩
    · exact ⟨x, hx, y, hy, α, hα, dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hD hx hy, rfl⟩
    · exact ⟨x, hx, y, hy, α, hα, hxy.trans hτ, rfl⟩
  rw [globalCurvatureBound_def, globalCurvatureBound_def, heq]

private lemma intervalIntegrable_globalCurvatureBound_div_of_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {D : Set E}
    (hdom : HasGlobalCurvatureDom f D) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) volume 0 t := by
  by_cases hmem : t ∈ curvatureDomain D
  · exact intervalIntegrable_globalCurvatureBound_div hdom hmem
  · have hD : Bornology.IsBounded D := by
      by_contra hnb; exact hmem ⟨ht, fun hc ↦ absurd hc hnb⟩
    have hdiam_lt : Metric.diam D < t := by
      by_contra hle; exact hmem ⟨ht, fun _ ↦ not_lt.1 hle⟩
    have hdiam_nn : 0 ≤ Metric.diam D := Metric.diam_nonneg
    rcases hdiam_nn.eq_or_lt with hdiam0 | hdiam_pos
    · have hzero : (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) = 0 := by
        ext τ; rcases lt_or_ge τ 0 with hτ | hτ
        · simp [le_antisymm ((hdom.mono hτ.le).trans_eq (globalCurvatureBound_zero f D))
            (globalCurvatureBound_nonneg f D τ)]
        · have hb0 : globalCurvatureBound f D τ = 0 := by
            rw [globalCurvatureBound_const_of_isBounded hD (hdiam0 ▸ hτ), ← hdiam0,
              globalCurvatureBound_zero]
          simp [hb0]
      rw [hzero]; exact intervalIntegrable_const
    · have h1 := intervalIntegrable_globalCurvatureBound_div hdom
        (⟨Metric.diam_nonneg, fun _ ↦ le_rfl⟩ : Metric.diam D ∈ curvatureDomain D)
      have hcongr : ContinuousOn (fun τ : ℝ ↦ globalCurvatureBound f D (Metric.diam D) / τ)
          (Icc (Metric.diam D) t) :=
        continuousOn_const.div continuousOn_id fun τ hτ ↦ (hdiam_pos.trans_le hτ.1).ne'
      have hcont : ContinuousOn (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ)
          (uIcc (Metric.diam D) t) := by
        rw [uIcc_of_le hdiam_lt.le]
        exact hcongr.congr fun τ hτ ↦ by rw [globalCurvatureBound_const_of_isBounded hD hτ.1]
      exact h1.trans hcont.intervalIntegrable

private lemma hasHolderGradOn_strongDual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν Lν : ℝ} {f : E → ℝ} {g : E → E} {D : Set E}
    (hhold : HasHolderGradOn ν Lν f g D) :
    (∀ x ∈ D, HasFDerivWithinAt f (innerSL ℝ (g x)) D x) ∧
      ∀ x ∈ D, ∀ y ∈ D, ‖innerSL ℝ (g x) - innerSL ℝ (g y)‖ ≤ Lν * ‖x - y‖ ^ ν := by
  refine ⟨fun x hx ↦ (hhold.hasFDerivAt hx).hasFDerivWithinAt, fun x hx y hy ↦ ?_⟩
  rw [← map_sub, innerSL_apply_norm]; simpa [norm_sub_rev] using hhold.norm_sub_le hy hx

/-- Integrated curvature bound for Hölder-continuous `StrongDual` gradients (`ex-Holder`):
`globalCurvatureIntegral f D t ≤ (Lν / (1 + ν) ^ 2) * t ^ (1 + ν)` for `t ≥ 0`. -/
theorem globalCurvatureIntegral_le_of_holderGrad {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {g : E → StrongDual ℝ E} {D : Set E}
    (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty)
    (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x) {ν Lν : ℝ} (hν : 0 < ν) (hL : 0 ≤ Lν)
    (hhold : ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) {t : ℝ} (ht : 0 ≤ t) :
    globalCurvatureIntegral f D t ≤ (Lν / (1 + ν) ^ 2) * t ^ (1 + ν) := by
  have hdom := hasGlobalCurvatureDom_of_holderGrad hD_conv hD_ne hf' hν.le hL hhold (Or.inl hν)
  have hint_l := intervalIntegrable_globalCurvatureBound_div_of_nonneg hdom ht
  have hint_r : IntervalIntegrable (fun τ : ℝ ↦ (Lν / (1 + ν)) * τ ^ ν) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ν)).const_mul _
  have hmono : ∫ τ in (0 : ℝ)..t, globalCurvatureBound f D τ / τ ≤
      ∫ τ in (0 : ℝ)..t, (Lν / (1 + ν)) * τ ^ ν := by
    refine intervalIntegral.integral_mono_on ht hint_l hint_r fun τ hτ ↦ ?_
    rcases hτ.1.eq_or_lt with rfl | hτ_pos
    · rw [globalCurvatureBound_zero, zero_div]
      exact mul_nonneg (div_nonneg hL (by positivity)) (Real.rpow_nonneg le_rfl _)
    · have hbd := globalCurvatureBound_le_of_holderGrad hD_conv hf' hν.le hL hhold hτ.1
      have hrpow : τ ^ (1 + ν) = τ * τ ^ ν := by rw [Real.rpow_add hτ_pos, Real.rpow_one]
      rw [div_le_iff₀ hτ_pos]
      calc globalCurvatureBound f D τ ≤ (Lν / (1 + ν)) * τ ^ (1 + ν) := hbd
        _ = (Lν / (1 + ν)) * τ ^ ν * τ := by rw [hrpow]; ring
  have heval : ∫ τ in (0 : ℝ)..t, (Lν / (1 + ν)) * τ ^ ν = (Lν / (1 + ν) ^ 2) * t ^ (1 + ν) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < ν)),
      show ν + 1 = 1 + ν by ring, Real.zero_rpow (by linarith), sub_zero]
    field_simp [(by linarith : 1 + ν ≠ 0)]
  rw [globalCurvatureIntegral_def]; exact hmono.trans_eq heval

/-- Global curvature bound specialization for `HasHolderGradOn ν Lν f g D` (`ex-Holder`). -/
theorem globalCurvatureBound_le_of_hasHolderGradOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν Lν : ℝ} {f : E → ℝ} {g : E → E} {D : Set E}
    (hD_conv : Convex ℝ D) (hhold : HasHolderGradOn ν Lν f g D) {t : ℝ} (ht : 0 ≤ t) :
    globalCurvatureBound f D t ≤ (Lν / (1 + ν)) * t ^ (1 + ν) :=
  globalCurvatureBound_le_of_holderGrad hD_conv (hasHolderGradOn_strongDual hhold).1
    hhold.nu_nonneg hhold.nonneg (hasHolderGradOn_strongDual hhold).2 ht

/-- Integrated curvature bound specialization for `HasHolderGradOn ν Lν f g D` (`ex-Holder`). -/
theorem globalCurvatureIntegral_le_of_hasHolderGradOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν Lν : ℝ} {f : E → ℝ} {g : E → E} {D : Set E}
    (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty) (hhold : HasHolderGradOn ν Lν f g D)
    (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) :
    globalCurvatureIntegral f D t ≤ (Lν / (1 + ν) ^ 2) * t ^ (1 + ν) :=
  globalCurvatureIntegral_le_of_holderGrad hD_conv hD_ne (hasHolderGradOn_strongDual hhold).1
    hν hhold.nonneg (hasHolderGradOn_strongDual hhold).2 ht

/-- Algebraic sufficient condition on `N` for `eq-GGMStop` in the Hölder-gradient case
(`ex-Holder`). -/
theorem holder_ggm_suff_ineq {ν Lν δ Δ₀ : ℝ} {N : ℕ} (hν : 0 < ν) (hL : 0 ≤ Lν)
    (hδ : 0 < δ) (hΔ₀ : 0 < Δ₀) (hN : 0 < N)
    (hsuff : ((Lν / (1 + ν) ^ 2) * ((2 : ℝ) ^ (5 / 2 : ℝ) / δ) ^ (1 + ν)) ^ (1 / ν) * Δ₀ <
      (N : ℝ)) :
    (N : ℝ) *
        ((Lν / (1 + ν) ^ 2) * ((2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ))) ^ (1 + ν)) <
      Δ₀ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set C : ℝ := (Lν / (1 + ν) ^ 2) * ((2 : ℝ) ^ (5 / 2 : ℝ) / δ) ^ (1 + ν)
  have hC_nn : 0 ≤ C := by positivity
  have hpow_lt : C * Δ₀ ^ ν < (N : ℝ) ^ ν := by
    have hlt := Real.rpow_lt_rpow (mul_nonneg (Real.rpow_nonneg hC_nn _) hΔ₀.le) hsuff hν
    rwa [Real.mul_rpow (Real.rpow_nonneg hC_nn _) hΔ₀.le, ← Real.rpow_mul hC_nn,
      one_div_mul_cancel hν.ne', Real.rpow_one] at hlt
  have harg : (2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ)) =
      ((2 : ℝ) ^ (5 / 2 : ℝ) / δ) * (Δ₀ / (N : ℝ)) := by field_simp [hN_pos.ne', hδ.ne']
  have hrhs_pow : ((2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ))) ^ (1 + ν) =
      ((2 : ℝ) ^ (5 / 2 : ℝ) / δ) ^ (1 + ν) * ((Δ₀ / (N : ℝ)) * (Δ₀ ^ ν / (N : ℝ) ^ ν)) := by
    rw [harg, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_add (div_pos hΔ₀ hN_pos), Real.rpow_one, Real.div_rpow hΔ₀.le hN_pos.le]
  rw [hrhs_pow]
  have halg : (N : ℝ) * ((Lν / (1 + ν) ^ 2) * (((2 : ℝ) ^ (5 / 2 : ℝ) / δ) ^ (1 + ν) *
      ((Δ₀ / (N : ℝ)) * (Δ₀ ^ ν / (N : ℝ) ^ ν)))) = Δ₀ * (C * Δ₀ ^ ν / (N : ℝ) ^ ν) := by
    dsimp only [C]; field_simp [hN_pos.ne']
  rw [halg]
  simpa only [mul_one] using mul_lt_mul_of_pos_left
    ((div_lt_one (Real.rpow_pos_of_pos hN_pos ν)).2 hpow_lt) hΔ₀

/-- Sufficient iteration count for the stopping inequality `eq-GGMStop` with Hölder-continuous
`StrongDual` gradients (`ex-Holder`). -/
theorem holder_ggm_stop_cond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : E → StrongDual ℝ E} {D : Set E} (hD_conv : Convex ℝ D)
    (hD_ne : D.Nonempty) (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x)
    {ν Lν δ Δ₀ : ℝ} {N : ℕ} (hν : 0 < ν) (hL : 0 ≤ Lν) (hδ : 0 < δ) (hΔ₀ : 0 < Δ₀)
    (hN : 0 < N) (hhold : ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν)
    (hsuff : ((Lν / (1 + ν) ^ 2) * ((2 : ℝ) ^ (5 / 2 : ℝ) / δ) ^ (1 + ν)) ^ (1 / ν) * Δ₀ <
      (N : ℝ)) :
    (N : ℝ) * globalCurvatureIntegral f D
      ((2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ))) < Δ₀ := by
  have hσ := globalCurvatureIntegral_le_of_holderGrad hD_conv hD_ne hf' hν hL hhold
    (t := (2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ))) (by positivity)
  exact (mul_le_mul_of_nonneg_left hσ (by positivity)).trans_lt
    (holder_ggm_suff_ineq hν hL hδ hΔ₀ hN hsuff)

/-- Sufficient iteration count for `eq-GGMStop` under `HasHolderGradOn ν Lν f g D`
(`ex-Holder`). -/
theorem hasHolderGradOn_ggm_stop_cond {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν Lν : ℝ} {f : E → ℝ} {g : E → E} {D : Set E} (hD_conv : Convex ℝ D)
    (hD_ne : D.Nonempty) (hhold : HasHolderGradOn ν Lν f g D) (hν : 0 < ν)
    {δ Δ₀ : ℝ} {N : ℕ} (hδ : 0 < δ) (hΔ₀ : 0 < Δ₀) (hN : 0 < N)
    (hsuff : ((Lν / (1 + ν) ^ 2) * ((2 : ℝ) ^ (5 / 2 : ℝ) / δ) ^ (1 + ν)) ^ (1 / ν) * Δ₀ <
      (N : ℝ)) :
    (N : ℝ) * globalCurvatureIntegral f D
      ((2 : ℝ) ^ (5 / 2 : ℝ) * (Δ₀ / ((N : ℝ) * δ))) < Δ₀ :=
  holder_ggm_stop_cond hD_conv hD_ne (hasHolderGradOn_strongDual hhold).1 hν hhold.nonneg hδ
    hΔ₀ hN (hasHolderGradOn_strongDual hhold).2 hsuff

/-- End-to-end convergence of `met-GGM` on `D = Set.univ` for objectives with Hölder-continuous
gradients (`HasHolderGradOn ν Lν f g Set.univ`, `0 < ν ≤ 1`). -/
theorem ggm_terminates_univ_of_holderGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} {f : E → ℝ} {g : E → E}
    {ν Lν : ℝ} (hhold : HasHolderGradOn ν Lν f g univ) (hν : 0 < ν)
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) {x₀ : E} (hx₀ : x₀ ∈ Q) {fStar : ℝ}
    (hfStar : ∀ x ∈ Q, fStar ≤ f x) (hΔ₀ : 0 < f x₀ - fStar)
    {M₀ δ : ℝ} (hM₀_pos : 0 < M₀) (hδ : 0 < δ) {N : ℕ} (hN : 2 ≤ N)
    (hM₀_le : M₀ ≤ integralCurvatureScaleBound f univ (f x₀ - fStar))
    (hsuff : ((Lν / (1 + ν) ^ 2) * ((2 : ℝ) ^ (5 / 2 : ℝ) / δ) ^ (1 + ν)) ^ (1 / ν) *
      (f x₀ - fStar) < (N : ℝ)) :
    ∃ kBar ≤ N, ggmStoppedAt Q f (fun z ↦ innerSL ℝ (g z)) δ x₀ M₀ kBar ∧
      (∀ k ≤ kBar, ggmLip Q f (fun z ↦ innerSL ℝ (g z)) δ x₀ M₀ k ≤
        integralCurvatureScaleBound f univ (2 * (f x₀ - fStar) / (N : ℝ))) ∧
      ‖ggmCandDual Q f (fun z ↦ innerSL ℝ (g z)) δ x₀ M₀ kBar‖ ≤ δ ∧
      ggmCandPoint Q f (fun z ↦ innerSL ℝ (g z)) δ x₀ M₀ kBar ∈ Q := by
  have hdom := hasGlobalCurvatureDom_of_holderGrad convex_univ univ_nonempty
    (hasHolderGradOn_strongDual hhold).1 hhold.nu_nonneg hhold.nonneg
    (hasHolderGradOn_strongDual hhold).2 (Or.inl hν)
  exact ggm_terminates_univ hdom (fun z ↦ hhold.hasFDerivAt (mem_univ z)) hQ_closed hQ_conv hx₀
    hfStar hM₀_pos hδ hN hM₀_le
    (hasHolderGradOn_ggm_stop_cond convex_univ univ_nonempty hhold hν hδ hΔ₀ (by omega) hsuff)

end HolderSpecialization

/-! ### Concrete joint-satisfiability witness -/

section Witness

/-- Concrete witness demonstrating joint satisfiability of `ggm_terminates_univ` on
`f (x : ℝ) = (1 / 2) * ‖x‖ ^ 2` with `Q = Set.univ`, `x₀ = 1`, `fStar = 0`, `M₀ = 1`,
`δ = 1 / 2`, `N = 17`. -/
theorem exists_ggm_half_norm_sq_witness :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2;
    let g : ℝ → StrongDual ℝ ℝ := fun x ↦ innerSL ℝ x;
    HasGlobalCurvatureDom f univ ∧ (∀ x : ℝ, HasFDerivAt f (g x) x) ∧
      integralCurvatureScaleBound f univ (1 / 2 : ℝ) = 1 ∧
      ∃ kBar ≤ (17 : ℕ), ggmStoppedAt univ f g (1 / 2 : ℝ) 1 1 kBar ∧
        (∀ k ≤ kBar, ggmLip univ f g (1 / 2 : ℝ) 1 1 k ≤
          integralCurvatureScaleBound f univ (2 * (f 1 - 0) / (17 : ℕ))) ∧
        ‖ggmCandDual univ f g (1 / 2 : ℝ) 1 1 kBar‖ ≤ (1 / 2 : ℝ) ∧
        ggmCandPoint univ f g (1 / 2 : ℝ) 1 1 kBar ∈ (univ : Set ℝ) := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : ℝ → StrongDual ℝ ℝ := fun x ↦ innerSL ℝ x
  have hpos1 : 0 < globalCurvatureBound f univ 1 := by
    dsimp only [f]; rw [globalCurvatureBound_half_norm_sq zero_le_one]; norm_num
  have hgauge : integralComplexityGauge f univ (1 / 4 : ℝ) = 1 := by
    refine integralComplexityGauge_eq hasGlobalCurvatureDom_half_norm_sq
      ⟨1, mem_curvatureDomain_univ_of_pos hpos1 zero_le_one, hpos1⟩
      (mem_curvatureDomain_univ_of_pos hpos1 zero_le_one) ?_
    rw [globalCurvatureIntegral_half_norm_sq zero_le_one]; norm_num
  have hscale : integralCurvatureScaleBound f univ (1 / 2 : ℝ) = 1 := by
    rw [integralCurvatureScaleBound_def, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, hgauge]
    norm_num
  have hf1 : f 1 - 0 = 1 / 2 := by simp [f]
  have hstop : ((17 : ℕ) : ℝ) * globalCurvatureIntegral f univ
      ((2 : ℝ) ^ (5 / 2 : ℝ) * ((f 1 - 0) / (((17 : ℕ) : ℝ) * (1 / 2 : ℝ)))) < f 1 - 0 := by
    rw [hf1]; dsimp only [f]
    rw [globalCurvatureIntegral_half_norm_sq (by positivity), mul_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two,
      show (5 / 2 : ℝ) * (2 : ℕ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; norm_num
  obtain ⟨kBar, hkBar, hst, hlip, hdual, hmem⟩ := ggm_terminates_univ
    hasGlobalCurvatureDom_half_norm_sq hasFDerivAt_half_norm_sq isClosed_univ convex_univ
    (mem_univ (1 : ℝ)) (fStar := 0) (fun _ _ ↦ by positivity)
    zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by omega) (by rw [hf1, hscale]) hstop
  exact ⟨hasGlobalCurvatureDom_half_norm_sq, hasFDerivAt_half_norm_sq,
    hscale, kBar, hkBar, hst, hlip, hdual, hmem⟩

end Witness

end Papers.arxiv_2509_20902

end
