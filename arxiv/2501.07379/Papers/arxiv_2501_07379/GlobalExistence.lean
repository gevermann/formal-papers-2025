module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.ReproductionMoments
public import Papers.arxiv_2501_07379.GaussianInitialData
public import Papers.arxiv_2501_07379.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Global Classical Well-Posedness of the Trait-Structured Evolution Equations

This module proves global-in-time classical existence and uniqueness of nonnegative,
positive-mass, exponentially-decaying solutions on `ℝ × [0, ∞)` for both the single-species
trait-structured integro-differential equation (`IsSingleSpeciesSolution`) and the reduced
predator-prey evolution equation (`IsPredatorPreySolution`), in `arXiv:2501.07379`
(*Eco-evolutionary dynamics of trait-structured, sexually reproducing interacting populations with
time-dependent birth and mortality rates*, by Manh Hong Duong, Fabian Spill, and Blaine van
Rensburg). All proofs hold under standard Lean axioms.

## Main results

* `exists_unique_global_duhamel`: global existence and uniqueness on `ℝ × [0, ∞)` for any
  nonlocal damping rate satisfying `IsDampingRate`.
* `exists_isSingleSpeciesSolution_of_bounded_mortality`: global classical existence for
  `IsSingleSpeciesSolution` under nonnegative continuous birth rate `r`, locally-in-time bounded
  nonnegative continuous mortality `mTilde`, and positive-mass exponentially-decaying continuous
  initial data `n₀`.
* `isSingleSpeciesSolution_unique_of_bounded_mortality`: global uniqueness for
  `IsSingleSpeciesSolution` under locally-in-time bounded nonnegative continuous mortality.
* `exists_isPredatorPreySolution_of_bounded_rates`: global classical existence for
  `IsPredatorPreySolution` under bounded nonnegative continuous trait rates `f` and `κ₁ - δ` and
  positive-mass exponentially-decaying continuous initial data `n₀`.
* `isPredatorPreySolution_unique_of_bounded_rates`: global uniqueness for `IsPredatorPreySolution`
  under bounded nonnegative continuous trait rates `f` and `κ₁ - δ`.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ### 1. Compact-Interval Existence via Continuity Bootstrap -/

private lemma exists_unique_duhamel_on_Icc {T ε β₀ C₀ : ℝ}
    {r : ℝ → ℝ} {μ : (ℝ → ℝ) → ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hβ₀ : 0 < β₀) (hC₀ : 0 ≤ C₀)
    (hr_cont : ContinuousOn r (Set.Icc 0 T)) (hr_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ r t)
    (hμ : IsDampingRate μ)
    (hn₀_cont : Continuous n₀) (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_pos : 0 < ∫ x, n₀ x)
    (hn₀_decay : ∀ x, n₀ x ≤ C₀ * Real.exp (-β₀ * |x|)) :
    ∃ u : ℝ → ℝ → ℝ,
      (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ u x t) ∧
      (∃ M_u ≥ 0, ∀ x, ∀ t ∈ Set.Icc 0 T, coshWeight β₀ x * u x t ≤ M_u) ∧
      (∃ ρ_min > 0, ∀ t ∈ Set.Icc 0 T, ρ_min ≤ ∫ y, u y t) ∧
      (∀ t ∈ Set.Icc 0 T, Continuous (fun x ↦ u x t)) ∧
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T) ∧
      (∀ x, u x 0 = n₀ x) ∧
      (∀ x, ∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun s ↦ u x s)
          ((r t * infinitesimalOp ε (fun y ↦ u y t) x - μ (fun y ↦ u y t) x t * u x t) / ε ^ 2)
          (Set.Ici 0) t) ∧
      (∀ u' : ℝ → ℝ → ℝ,
        (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ u' x t) →
        (∃ M' ≥ 0, ∀ x, ∀ t ∈ Set.Icc 0 T, coshWeight β₀ x * u' x t ≤ M') →
        (∃ ρ' > 0, ∀ t ∈ Set.Icc 0 T, ρ' ≤ ∫ y, u' y t) →
        (∀ t ∈ Set.Icc 0 T, Continuous (fun x ↦ u' x t)) →
        ContinuousOn (Function.uncurry u') (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ x, u' x 0 = n₀ x) →
        (∀ x, ∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt (fun s ↦ u' x s)
            ((r t * infinitesimalOp ε (fun y ↦ u' y t) x -
              μ (fun y ↦ u' y t) x t * u' x t) / ε ^ 2) (Set.Ici 0) t) →
        ∀ x, ∀ t ∈ Set.Icc 0 T, u' x t = u x t) := by
  let α : ℝ := β₀ / 2
  have hα : 0 < α := half_pos hβ₀
  have h2α : 2 * α = β₀ := by dsimp [α]; ring
  have hw₀_bd : ∀ x, ‖coshWeight β₀ x * n₀ x‖ ≤ C₀ := fun x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_pos β₀ x).le (hn₀_nn x))]
    calc coshWeight β₀ x * n₀ x ≤ Real.exp (β₀ * |x|) * (C₀ * Real.exp (-β₀ * |x|)) :=
          mul_le_mul (coshWeight_le_exp_abs hβ₀.le x) (hn₀_decay x) (hn₀_nn x) (Real.exp_nonneg _)
      _ = C₀ * (Real.exp (β₀ * |x|) * Real.exp (-β₀ * |x|)) := by ring
      _ = C₀ := by
          rw [← Real.exp_add, show β₀ * |x| + -β₀ * |x| = 0 by ring, Real.exp_zero, mul_one]
  let w₀ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ coshWeight β₀ x * n₀ x) ((continuous_coshWeight β₀).mul hn₀_cont) C₀ hw₀_bd
  have hw₀_nn : ∀ x, 0 ≤ w₀ x := fun x ↦ mul_nonneg (coshWeight_pos β₀ x).le (hn₀_nn x)
  obtain ⟨M_r, hMr⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
  let R_T : ℝ := max M_r 0
  have hRT_nn : 0 ≤ R_T := le_max_right _ _
  have hr_bounds : ∀ s ∈ Set.Icc 0 T, 0 ≤ r s ∧ r s ≤ R_T := fun s hs ↦
    ⟨hr_nn s hs, (le_abs_self (r s)).trans ((hMr s hs).trans (le_max_left _ _))⟩
  let K₁ : ℝ := ∫ z, Real.exp (α * |z|) * offspringKernel ε z
  have hK₁_nn : 0 ≤ K₁ :=
    integral_nonneg fun z ↦ mul_nonneg (Real.exp_nonneg _) (offspringKernel_nonneg hε z)
  have hn₀_int : Integrable n₀ := by
    simpa using integrable_abs_pow_mul_of_exp_decay hn₀_cont.aestronglyMeasurable hn₀_nn
      hβ₀ hn₀_decay 0
  have hn₀_cosh : Integrable (fun y ↦ coshWeight α y * n₀ y) := by
    refine ((TauCeti.integrable_exp_neg_mul_abs hα).const_mul C₀).mono'
      ((continuous_coshWeight α).mul hn₀_cont).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_pos α y).le (hn₀_nn y))]
    calc coshWeight α y * n₀ y ≤ Real.exp (α * |y|) * (C₀ * Real.exp (-β₀ * |y|)) :=
          mul_le_mul (coshWeight_le_exp_abs hα.le y) (hn₀_decay y) (hn₀_nn y) (Real.exp_nonneg _)
      _ = C₀ * (Real.exp (α * |y|) * Real.exp (-β₀ * |y|)) := by ring
      _ = C₀ * Real.exp (-(α * |y|)) := by
          rw [← Real.exp_add]; congr 2; dsimp [α]; ring
  let M_α0 : ℝ := ∫ y, coshWeight α y * n₀ y
  have hMα0_nn : 0 ≤ M_α0 :=
    integral_nonneg fun y ↦ mul_nonneg (coshWeight_pos α y).le (hn₀_nn y)
  let B_α : ℝ := M_α0 * Real.exp ((R_T * K₁ / ε ^ 2) * T) + 1
  have hBα_pos : 0 < B_α := by positivity
  obtain ⟨M_μ, hMμ_nn, hMμ_bdd⟩ := hμ.bdd T hT.le B_α hBα_pos.le
  let ρ_min : ℝ := (1 / 2) * (∫ x, n₀ x) * Real.exp (-(M_μ / ε ^ 2) * T)
  have hρ_min : 0 < ρ_min := by positivity
  let A_bd : ℝ := (R_T / ε ^ 2) * (4 * kernelExpConst ε β₀ * B_α ^ 2 / ρ_min)
  have hKpos := kernelExpConst_pos hε β₀
  have hAbd_nn : 0 ≤ A_bd := by positivity
  let R_w : ℝ := 2 * (C₀ + A_bd * T) + 1
  have hRw_pos : 0 < R_w := by positivity
  let B_cap : ℝ := ∫ y, R_w * (coshWeight β₀ y)⁻¹
  have hBcap_nn : 0 ≤ B_cap :=
    integral_nonneg fun y ↦ mul_nonneg hRw_pos.le (inv_nonneg.mpr (coshWeight_pos β₀ y).le)
  obtain ⟨M_cap, hMcap_nn, hMcap_bdd⟩ := hμ.bdd T hT.le B_cap hBcap_nn
  let Λ : ℝ := M_cap / ε ^ 2 + 1
  have hΛ_pos : 0 < Λ := by positivity
  have hμ_cap : ∀ s ∈ Set.Icc 0 T, ∀ x, ∀ v : ℝ →ᵇ ℝ,
      μ (uClamped β₀ R_w v) x s ≤ ε ^ 2 * Λ := by
    intro s hs x v
    have hint_le : ∫ y, uClamped β₀ R_w v y ≤ B_cap := by
      refine integral_mono (integrable_uClamped hβ₀ hRw_pos.le v)
        ((integrable_inv_coshWeight hβ₀).const_mul R_w) fun y ↦ ?_
      rw [uClamped_apply, mul_comm]
      exact mul_le_mul_of_nonneg_right (clampR_le hRw_pos.le _)
        (inv_nonneg.mpr (coshWeight_pos β₀ y).le)
    have hle := hMcap_bdd s hs x (integrable_uClamped hβ₀ hRw_pos.le v)
      (uClamped_nonneg β₀ R_w v) hint_le
    have hε_eq : ε ^ 2 * Λ = M_cap + ε ^ 2 := by dsimp [Λ]; field_simp [hε.ne']
    linarith [sq_pos_of_pos hε]
  let clampIcc : ℝ → Set.Icc (0 : ℝ) T :=
    fun s ↦ ⟨max 0 (min T s), ⟨le_max_left 0 _, max_le hT.le (min_le_left T s)⟩⟩
  have hclampIcc_cont : Continuous clampIcc :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclampIcc_eq : ∀ s (hs : s ∈ Set.Icc 0 T), clampIcc s = ⟨s, hs⟩ := fun s hs ↦ by
    ext; exact (max_eq_right (by simpa [min_eq_right hs.2] using hs.1)).trans (min_eq_right hs.2)
  obtain ⟨w, hw_eq, hw_nn, hw_deriv, _⟩ := exists_unique_truncated_duhamel hT hε hβ₀
    hRw_pos hρ_min hΛ_pos hr_cont hr_bounds hμ hμ_cap hw₀_nn
  let u : ℝ → ℝ → ℝ := fun x t ↦ w (clampIcc t) x / coshWeight β₀ x
  have hu_nn : ∀ x t, 0 ≤ u x t := fun x t ↦
    div_nonneg (hw_nn (clampIcc t) x) (coshWeight_pos β₀ x).le
  have hw_eval_cont : Continuous (fun p : ℝ × Set.Icc 0 T ↦ w p.2 p.1) :=
    continuous_eval_bcf w.continuous
  have hu_uncurry_cont : Continuous (Function.uncurry u) := by
    change Continuous (fun p : ℝ × ℝ ↦ w (clampIcc p.2) p.1 / coshWeight β₀ p.1)
    exact (hw_eval_cont.comp (continuous_fst.prodMk (hclampIcc_cont.comp continuous_snd))).div
      ((continuous_coshWeight β₀).comp continuous_fst)
      (fun p ↦ (coshWeight_pos β₀ p.1).ne')
  have hu_cont_x : ∀ t, Continuous (fun x ↦ u x t) := fun t ↦
    hu_uncurry_cont.comp (continuous_id.prodMk continuous_const)
  have hu_cont_t : ∀ x, Continuous (fun t ↦ u x t) := fun x ↦
    hu_uncurry_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M_w, hMw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_norm.comp (w.continuous.comp hclampIcc_cont)).continuousOn
  have hu_dom_global : ∀ t x, |u x t| ≤ 2 * max M_w 0 * Real.exp (-β₀ * |x|) := by
    intro t x
    rw [abs_of_nonneg (hu_nn x t)]
    have hw_le : w (clampIcc t) x ≤ max M_w 0 := by
      have h1 : w (clampIcc t) x ≤ ‖w (clampIcc t)‖ :=
        (le_abs_self _).trans (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc t)) x)
      have hcl_idem : clampIcc (clampIcc t).1 = clampIcc t := hclampIcc_eq _ (clampIcc t).2
      have h2 : ‖w (clampIcc t)‖ ≤ M_w := by
        have hm := hMw (clampIcc t).1 (clampIcc t).2
        rw [Function.comp_apply, Function.comp_apply, hcl_idem, Real.norm_of_nonneg (norm_nonneg _)]
          at hm
        exact hm
      exact h1.trans (h2.trans (le_max_left _ _))
    calc w (clampIcc t) x / coshWeight β₀ x
          ≤ max M_w 0 * (coshWeight β₀ x)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hw_le (inv_nonneg.mpr (coshWeight_pos β₀ x).le)
      _ ≤ max M_w 0 * (2 * Real.exp (-β₀ * |x|)) :=
          mul_le_mul_of_nonneg_left (inv_coshWeight_le β₀ x) (le_max_right _ _)
      _ = 2 * max M_w 0 * Real.exp (-β₀ * |x|) := by ring
  have hu_int : ∀ t, Integrable (fun x ↦ u x t) := fun t ↦ by
    simpa using integrable_abs_pow_mul_of_exp_decay (hu_cont_x t).aestronglyMeasurable
      (fun x ↦ hu_nn x t) hβ₀ (fun x ↦ by
        rw [← abs_of_nonneg (hu_nn x t)]; exact hu_dom_global t x) 0
  have hu0 : ∀ x, u x 0 = n₀ x := by
    intro x
    have h0 : clampIcc 0 = ⟨0, ⟨le_rfl, hT.le⟩⟩ := hclampIcc_eq 0 ⟨le_rfl, hT.le⟩
    have hw0 := hw_eq ⟨0, ⟨le_rfl, hT.le⟩⟩ x
    simp only [intervalIntegral.integral_same, add_zero, mul_zero, Real.exp_zero, one_mul] at hw0
    change w (clampIcc 0) x / coshWeight β₀ x = n₀ x
    rw [h0, hw0]
    change (coshWeight β₀ x * n₀ x) / coshWeight β₀ x = n₀ x
    exact mul_div_cancel_left₀ (n₀ x) (coshWeight_pos β₀ x).ne'
  let N : ℝ → ℝ := fun t ↦ ‖w (clampIcc t)‖
  let P : ℝ → ℝ := fun t ↦ ∫ y, u y t
  have hN_cont : ContinuousOn N (Set.Icc 0 T) :=
    (continuous_norm.comp (w.continuous.comp hclampIcc_cont)).continuousOn
  have hP_cont : ContinuousOn P (Set.Icc 0 T) := by
    refine (MeasureTheory.continuous_of_dominated
      (fun t ↦ (hu_cont_x t).aestronglyMeasurable)
      (fun t ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; simpa [neg_mul] using hu_dom_global t x)
      ((TauCeti.integrable_exp_neg_mul_abs hβ₀).const_mul (2 * max M_w 0))
      (Eventually.of_forall fun x ↦ hu_cont_t x)).continuousOn
  have hnorm0 : ‖w₀‖ ≤ C₀ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC₀ _
  have hN0 : N 0 ≤ R_w / 2 := by
    have h0 : clampIcc 0 = ⟨0, ⟨le_rfl, hT.le⟩⟩ := hclampIcc_eq 0 ⟨le_rfl, hT.le⟩
    have hw0_eq : w (clampIcc 0) = w₀ := by
      ext x
      have hx := hw_eq ⟨0, ⟨le_rfl, hT.le⟩⟩ x
      simp only [intervalIntegral.integral_same, add_zero, mul_zero, Real.exp_zero, one_mul] at hx
      rw [h0]; exact hx
    dsimp [N]; rw [hw0_eq]; dsimp [R_w]
    linarith [mul_nonneg hAbd_nn hT.le]
  have hP0 : 2 * ρ_min ≤ P 0 := by
    have hpeq : P 0 = ∫ x, n₀ x := integral_congr_ae (Eventually.of_forall hu0)
    rw [hpeq]; dsimp [ρ_min]
    have hexp_le : Real.exp (-(M_μ / ε ^ 2) * T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [div_nonneg hMμ_nn (sq_nonneg ε)])
    nlinarith [hn₀_pos]
  have hstep : ∀ τ ∈ Set.Icc 0 T,
      (∀ s ∈ Set.Icc 0 τ, N s ≤ R_w ∧ ρ_min ≤ P s) →
      (∀ s ∈ Set.Icc 0 τ, N s ≤ R_w / 2 ∧ 2 * ρ_min ≤ P s) := by
    intro τ hτ hgood
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · intro s hs; rw [le_antisymm hs.2 hs.1]; exact ⟨hN0, hP0⟩
    · have hunclamp : ∀ s ∈ Set.Icc 0 τ, uClamped β₀ R_w (w (clampIcc s)) = fun x ↦ u x s := by
        intro s hs; ext x
        have hle : w (clampIcc s) x ≤ R_w := by
          have h1 := (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc s)) x).trans
            (hgood s hs).1
          rwa [Real.norm_of_nonneg (hw_nn (clampIcc s) x)] at h1
        rw [uClamped_apply, clampR_eq_self (hw_nn (clampIcc s) x) hle]
        dsimp [u]; rw [div_eq_mul_inv, mul_comm]
      have htrunc : ∀ s ∈ Set.Icc 0 τ, ∀ x,
          truncatedRepOp ε β₀ R_w ρ_min (w (clampIcc s)) x =
            infinitesimalOp ε (fun y ↦ u y s) x := by
        intro s hs x
        rw [truncatedRepOp_apply, hunclamp s hs, max_eq_right (hgood s hs).2,
          infinitesimalOp_apply]
      have hu_deriv : ∀ x, ∀ s ∈ Set.Ico 0 τ,
          HasDerivWithinAt (fun t ↦ u x t)
            ((r s * infinitesimalOp ε (fun y ↦ u y s) x -
              μ (fun y ↦ u y s) x s * u x s) / ε ^ 2) (Set.Ici 0) s := by
        intro x s hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans hτ.2⟩
        have hw_d := hw_deriv x s hsT
        have hd_Ici : HasDerivWithinAt (fun t ↦ w (clampIcc t) x)
            (-Λ * w (clampIcc s) x +
              duhamelIntegrand ε β₀ R_w ρ_min Λ r μ (w (clampIcc s)) s x) (Set.Ici 0) s :=
          hasDerivWithinAt_Ici_of_Icc ⟨hs.1, hs.2.trans_le hτ.2⟩ hw_d
        have hdiv_d := hd_Ici.div_const (coshWeight β₀ x)
        refine hdiv_d.congr_deriv ?_
        have hsIcc : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.le⟩
        have hle : w (clampIcc s) x ≤ R_w := by
          have h1 := (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc s)) x).trans
            (hgood s hsIcc).1
          rwa [Real.norm_of_nonneg (hw_nn (clampIcc s) x)] at h1
        have hcl : clampR R_w (w (clampIcc s) x) = w (clampIcc s) x :=
          clampR_eq_self (hw_nn (clampIcc s) x) hle
        rw [duhamelIntegrand_apply, htrunc s hsIcc x, hunclamp s hsIcc, hcl]
        change (-Λ * w (clampIcc s) x + ((r s / ε ^ 2) *
          (coshWeight β₀ x * infinitesimalOp ε (fun y ↦ u y s) x) +
          (Λ - μ (fun y ↦ u y s) x s / ε ^ 2) * w (clampIcc s) x)) / coshWeight β₀ x = _
        have hcw_ne : coshWeight β₀ x ≠ 0 := (coshWeight_pos β₀ x).ne'
        dsimp only [u]
        field_simp [hcw_ne, hε.ne']
        ring
      let F_rhs : ℝ → ℝ → ℝ := fun s x ↦
        (r s * infinitesimalOp ε (fun y ↦ u y s) x - μ (fun y ↦ u y s) x s * u x s) / ε ^ 2
      have hF_cont : Continuous (fun p : ℝ × Set.Icc 0 τ ↦ F_rhs p.2.1 p.1) := by
        let w_τ : C(Set.Icc 0 τ, ℝ →ᵇ ℝ) :=
          ⟨fun t ↦ w (clampIcc t.1), w.continuous.comp (hclampIcc_cont.comp continuous_subtype_val)⟩
        have hμ_c := hμ.cont hτ_pos.le hβ₀ hRw_pos.le w_τ
        have hμ_eq : (fun p : ℝ × Set.Icc 0 τ ↦ μ (fun y ↦ u y p.2.1) p.1 p.2.1) =
            fun p : ℝ × Set.Icc 0 τ ↦ μ (uClamped β₀ R_w (w_τ p.2)) p.1 p.2.1 := by
          ext ⟨x, s⟩; dsimp [w_τ]; rw [hunclamp s s.2]
        have hr_c : Continuous (fun p : ℝ × Set.Icc 0 τ ↦ r p.2.1) :=
          hr_cont.comp_continuous (continuous_subtype_val.comp continuous_snd)
            fun p ↦ ⟨p.2.2.1, p.2.2.2.trans hτ.2⟩
        have hμ0 : IsDampingRate (fun _ _ _ ↦ (0 : ℝ)) :=
          { nonneg := fun _ _ _ _ _ ↦ le_rfl
            bdd := fun _ _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ ↦ le_rfl⟩
            lip := fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
            cont := fun _ _ _ _ ↦ continuous_const }
        have hdu0 := continuous_duhamelIntegrand (Λ := 0) hT.le hε hβ₀ hRw_pos.le hρ_min
          (continuousOn_const (c := ε ^ 2)) hμ0 w
        let inc : ℝ × Set.Icc 0 τ → ℝ × Set.Icc 0 T :=
          fun p ↦ (p.1, ⟨p.2.1, Set.Icc_subset_Icc_right hτ.2 p.2.2⟩)
        have hinc_cont : Continuous inc := continuous_fst.prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
        have hinf_c : Continuous (fun p : ℝ × Set.Icc 0 τ ↦
            infinitesimalOp ε (fun y ↦ u y p.2.1) p.1) := by
          refine ((hdu0.comp hinc_cont).div ((continuous_coshWeight β₀).comp continuous_fst)
            (fun p ↦ (coshWeight_pos β₀ p.1).ne')).congr fun p ↦ ?_
          have hsub_p : (⟨p.2.1, Set.Icc_subset_Icc_right hτ.2 p.2.2⟩ : Set.Icc 0 T) =
              clampIcc p.2.1 :=
            (hclampIcc_eq p.2.1 (Set.Icc_subset_Icc_right hτ.2 p.2.2)).symm
          change duhamelIntegrand ε β₀ R_w ρ_min 0 (fun _ ↦ ε ^ 2) (fun _ _ _ ↦ 0)
            (w ⟨p.2.1, Set.Icc_subset_Icc_right hτ.2 p.2.2⟩) p.2.1 p.1 / coshWeight β₀ p.1 =
            infinitesimalOp ε (fun y ↦ u y p.2.1) p.1
          rw [hsub_p, duhamelIntegrand_apply, div_self (sq_pos_of_pos hε).ne', one_mul, zero_div,
            sub_zero, zero_mul, add_zero, htrunc p.2.1 p.2.2 p.1,
            mul_div_cancel_left₀ _ (coshWeight_pos β₀ p.1).ne']
        have hu_p_c : Continuous (fun p : ℝ × Set.Icc 0 τ ↦ u p.1 p.2.1) :=
          hu_uncurry_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        have hμ_cont' : Continuous (fun p : ℝ × Set.Icc 0 τ ↦ μ (fun y ↦ u y p.2.1) p.1 p.2.1) := by
          rw [hμ_eq]; exact hμ_c
        exact ((hr_c.mul hinf_c).sub (hμ_cont'.mul hu_p_c)).div_const (ε ^ 2)
      let I_cap : ℝ := ∫ y, 2 * R_w * Real.exp (-α * |y|)
      have hIcap_nn : 0 ≤ I_cap :=
        integral_nonneg fun y ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)
      have hF_dom_α : ∀ (s : Set.Icc 0 τ) (x : ℝ),
          |coshWeight α x * F_rhs s.1 x| ≤
            ((R_T / ε ^ 2) * (8 * kernelExpConst ε β₀ * I_cap ^ 2 / ρ_min) +
              (M_cap / ε ^ 2) * (2 * R_w)) * Real.exp (-α * |x|) := by
        intro s x
        have hsT : s.1 ∈ Set.Icc 0 T := ⟨s.2.1, s.2.2.trans hτ.2⟩
        have hrb := hr_bounds s.1 hsT
        have hP_s : ρ_min ≤ ∫ y, u y s.1 := (hgood s.1 s.2).2
        have hP_pos : 0 < ∫ y, u y s.1 := lt_of_lt_of_le hρ_min hP_s
        have hu_s_le : ∀ y, u y s.1 ≤ R_w * (coshWeight β₀ y)⁻¹ := fun y ↦ by
          dsimp [u]; rw [div_eq_mul_inv]
          have h1 := (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc s.1)) y).trans
            (hgood s.1 s.2).1
          rw [Real.norm_of_nonneg (hw_nn (clampIcc s.1) y)] at h1
          exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (coshWeight_pos β₀ y).le)
        have hcw_prod : ∀ y, coshWeight α y * u y s.1 ≤ 2 * R_w * Real.exp (-α * |y|) := fun y ↦ by
          calc coshWeight α y * u y s.1 ≤
                Real.exp (α * |y|) * (R_w * (2 * Real.exp (-β₀ * |y|))) :=
              mul_le_mul (coshWeight_le_exp_abs hα.le y)
                ((hu_s_le y).trans (mul_le_mul_of_nonneg_left (inv_coshWeight_le β₀ y) hRw_pos.le))
                (hu_nn y s.1) (Real.exp_nonneg _)
            _ = 2 * R_w * (Real.exp (α * |y|) * Real.exp (-β₀ * |y|)) := by ring
            _ = 2 * R_w * Real.exp (-α * |y|) := by
                rw [← Real.exp_add]; congr 2; dsimp [α]; ring
        have hu_s_cosh : Integrable (fun y ↦ coshWeight α y * u y s.1) := by
          refine ((TauCeti.integrable_exp_neg_mul_abs hα).const_mul (2 * R_w)).mono'
            ((continuous_coshWeight α).mul (hu_cont_x s.1)).aestronglyMeasurable
            (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_pos α y).le (hu_nn y s.1))]
          simpa [neg_mul] using hcw_prod y
        have hcosh_int_le : ∫ y, coshWeight α y * u y s.1 ≤ I_cap := by
          refine integral_mono hu_s_cosh
            (by simpa [neg_mul] using (TauCeti.integrable_exp_neg_mul_abs hα).const_mul (2 * R_w))
            hcw_prod
        have hMα_s_nn : 0 ≤ ∫ y, coshWeight α y * u y s.1 :=
          integral_nonneg fun y ↦ mul_nonneg (coshWeight_pos α y).le (hu_nn y s.1)
        have hrep_α : coshWeight α x * infinitesimalOp ε (fun y ↦ u y s.1) x ≤
            (8 * kernelExpConst ε β₀ * I_cap ^ 2 / ρ_min) * Real.exp (-α * |x|) := by
          have hrep2 := coshWeight_two_mul_reproductionOp_le hε hα (fun y ↦ hu_nn y s.1)
            (hu_int s.1) hu_s_cosh x
          rw [h2α] at hrep2
          have hrep_nn : 0 ≤ reproductionOp ε (fun y ↦ u y s.1) x :=
            reproductionOp_nonneg hε (fun y ↦ hu_nn y s.1) x
          have hcw_ratio : coshWeight α x * (coshWeight β₀ x)⁻¹ ≤ 2 * Real.exp (-α * |x|) := by
            calc coshWeight α x * (coshWeight β₀ x)⁻¹
                  ≤ Real.exp (α * |x|) * (2 * Real.exp (-β₀ * |x|)) :=
                  mul_le_mul (coshWeight_le_exp_abs hα.le x) (inv_coshWeight_le β₀ x)
                    (inv_nonneg.mpr (coshWeight_pos β₀ x).le) (Real.exp_nonneg _)
              _ = 2 * (Real.exp (α * |x|) * Real.exp (-β₀ * |x|)) := by ring
              _ = 2 * Real.exp (-α * |x|) := by
                  rw [← Real.exp_add]; congr 2; dsimp [α]; ring
          have hsq_le : (∫ y, coshWeight α y * u y s.1) ^ 2 ≤ I_cap ^ 2 :=
            pow_le_pow_left₀ hMα_s_nn hcosh_int_le 2
          rw [infinitesimalOp_apply]
          have hcw_ne : coshWeight β₀ x ≠ 0 := (coshWeight_pos β₀ x).ne'
          calc coshWeight α x * ((∫ z, u z s.1)⁻¹ * reproductionOp ε (fun y ↦ u y s.1) x)
                = (∫ z, u z s.1)⁻¹ * ((coshWeight α x * (coshWeight β₀ x)⁻¹) *
                    (coshWeight β₀ x * reproductionOp ε (fun y ↦ u y s.1) x)) := by
                  field_simp [hcw_ne]
              _ ≤ ρ_min⁻¹ * ((2 * Real.exp (-α * |x|)) *
                    (4 * kernelExpConst ε β₀ * I_cap ^ 2)) := by
                  refine mul_le_mul (inv_anti₀ hρ_min hP_s)
                    (mul_le_mul hcw_ratio (hrep2.trans (mul_le_mul_of_nonneg_left hsq_le
                      (by positivity))) (mul_nonneg (coshWeight_pos β₀ x).le hrep_nn)
                      (by positivity))
                    (mul_nonneg (mul_nonneg (coshWeight_pos α x).le
                      (inv_nonneg.mpr (coshWeight_pos β₀ x).le))
                      (mul_nonneg (coshWeight_pos β₀ x).le hrep_nn))
                    (inv_nonneg.mpr hρ_min.le)
              _ = (8 * kernelExpConst ε β₀ * I_cap ^ 2 / ρ_min) * Real.exp (-α * |x|) := by
                  field_simp [hρ_min.ne']; ring
        have hμ_int_le : ∫ y, u y s.1 ≤ B_cap := by
          refine integral_mono (hu_int s.1) ((integrable_inv_coshWeight hβ₀).const_mul R_w)
            fun y ↦ ?_
          rw [mul_comm]; exact (hu_s_le y).trans_eq (mul_comm _ _)
        have hμ_s_nn : 0 ≤ μ (fun y ↦ u y s.1) x s.1 :=
          hμ.nonneg (hu_int s.1) (fun y ↦ hu_nn y s.1) x s.1 s.2.1
        have hμ_s_le : μ (fun y ↦ u y s.1) x s.1 ≤ M_cap :=
          hMcap_bdd s.1 hsT x (hu_int s.1) (fun y ↦ hu_nn y s.1) hμ_int_le
        have hterm2 : coshWeight α x * (μ (fun y ↦ u y s.1) x s.1 * u x s.1) ≤
            M_cap * (2 * R_w) * Real.exp (-α * |x|) := by
          calc coshWeight α x * (μ (fun y ↦ u y s.1) x s.1 * u x s.1)
                = μ (fun y ↦ u y s.1) x s.1 * (coshWeight α x * u x s.1) := by ring
            _ ≤ M_cap * (2 * R_w * Real.exp (-α * |x|)) :=
                mul_le_mul hμ_s_le (hcw_prod x)
                  (mul_nonneg (coshWeight_pos α x).le (hu_nn x s.1)) hMcap_nn
            _ = M_cap * (2 * R_w) * Real.exp (-α * |x|) := by ring
        dsimp only [F_rhs]
        rw [mul_div_assoc', abs_div, abs_of_pos (sq_pos_of_pos hε), mul_sub,
          show coshWeight α x * (r s.1 * infinitesimalOp ε (fun y ↦ u y s.1) x) =
            r s.1 * (coshWeight α x * infinitesimalOp ε (fun y ↦ u y s.1) x) by ring]
        have hinf_nn : 0 ≤ infinitesimalOp ε (fun y ↦ u y s.1) x := by
          rw [infinitesimalOp_apply]
          exact mul_nonneg (inv_nonneg.mpr hP_pos.le)
            (reproductionOp_nonneg hε (fun y ↦ hu_nn y s.1) x)
        have htri : |r s.1 * (coshWeight α x * infinitesimalOp ε (fun y ↦ u y s.1) x) -
            coshWeight α x * (μ (fun y ↦ u y s.1) x s.1 * u x s.1)| ≤
            R_T * ((8 * kernelExpConst ε β₀ * I_cap ^ 2 / ρ_min) * Real.exp (-α * |x|)) +
              M_cap * (2 * R_w) * Real.exp (-α * |x|) := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_of_nonneg (mul_nonneg hrb.1 (mul_nonneg (coshWeight_pos α x).le hinf_nn))]
            exact mul_le_mul hrb.2 hrep_α
              (mul_nonneg (coshWeight_pos α x).le hinf_nn) hRT_nn
          · rw [abs_of_nonneg (mul_nonneg (coshWeight_pos α x).le
              (mul_nonneg hμ_s_nn (hu_nn x s.1)))]
            exact hterm2
        calc |r s.1 * (coshWeight α x * infinitesimalOp ε (fun y ↦ u y s.1) x) -
              coshWeight α x * (μ (fun y ↦ u y s.1) x s.1 * u x s.1)| / ε ^ 2
              ≤ (R_T * ((8 * kernelExpConst ε β₀ * I_cap ^ 2 / ρ_min) * Real.exp (-α * |x|)) +
                  M_cap * (2 * R_w) * Real.exp (-α * |x|)) / ε ^ 2 :=
                div_le_div_of_nonneg_right htri (sq_nonneg ε)
            _ = ((R_T / ε ^ 2) * (8 * kernelExpConst ε β₀ * I_cap ^ 2 / ρ_min) +
                  (M_cap / ε ^ 2) * (2 * R_w)) * Real.exp (-α * |x|) := by ring
      have hdom_α_int : Integrable (fun x : ℝ ↦
          ((R_T / ε ^ 2) * (8 * kernelExpConst ε β₀ * I_cap ^ 2 / ρ_min) +
            (M_cap / ε ^ 2) * (2 * R_w)) * Real.exp (-α * |x|)) := by
        simpa [neg_mul] using (TauCeti.integrable_exp_neg_mul_abs hα).const_mul
          ((R_T / ε ^ 2) * (8 * kernelExpConst ε β₀ * I_cap ^ 2 / ρ_min) +
            (M_cap / ε ^ 2) * (2 * R_w))
      have hα_int_res := hasDerivWithinAt_weighted_integral hτ_pos (u := fun s x ↦ u x s)
        (F := F_rhs) (continuous_coshWeight α) hdom_α_int (fun x ↦ (hu_cont_t x).continuousOn)
        hu_deriv hF_cont hF_dom_α (hn₀_cosh.congr (Eventually.of_forall fun x ↦ by simp [hu0 x]))
      let M_α : ℝ → ℝ := fun s ↦ ∫ x, coshWeight α x * u x s
      have hMα_le : ∀ s ∈ Set.Icc 0 τ, M_α s ≤ B_α := by
        intro s hs
        have hMα_ineq : ∀ t ∈ Set.Ico 0 τ,
            (∫ x, coshWeight α x * F_rhs t x) + (-(R_T * K₁ / ε ^ 2)) * M_α t ≤ 0 := by
          intro t ht
          have htIcc : t ∈ Set.Icc 0 τ := ⟨ht.1, ht.2.le⟩
          have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le.trans hτ.2⟩
          have hP_pos : 0 < ∫ y, u y t := lt_of_lt_of_le hρ_min (hgood t htIcc).2
          have hP_ne : ∫ z, u z t ≠ 0 := hP_pos.ne'
          have hrep_cosh := integral_coshWeight_mul_reproductionOp_le hε hα (hu_cont_x t)
            (fun y ↦ hu_nn y t)
            (fun y ↦ by rw [← abs_of_nonneg (hu_nn y t), h2α]; exact hu_dom_global t y)
          have hinf_cosh : ∫ x, coshWeight α x * infinitesimalOp ε (fun y ↦ u y t) x ≤
              K₁ * M_α t := by
            have heq : (fun x ↦ coshWeight α x * infinitesimalOp ε (fun y ↦ u y t) x) =
                fun x ↦ (∫ z, u z t)⁻¹ * (coshWeight α x * reproductionOp ε (fun y ↦ u y t) x) := by
              ext x; rw [infinitesimalOp_apply]; ring
            rw [heq, integral_const_mul]
            calc (∫ z, u z t)⁻¹ * ∫ x, coshWeight α x * reproductionOp ε (fun y ↦ u y t) x
                  ≤ (∫ z, u z t)⁻¹ * (K₁ * (∫ y, u y t) * M_α t) :=
                  mul_le_mul_of_nonneg_left hrep_cosh (inv_nonneg.mpr hP_pos.le)
              _ = K₁ * M_α t := by field_simp [hP_ne]
          have hF_le_pt : ∀ x, coshWeight α x * F_rhs t x ≤
              (r t / ε ^ 2) * (coshWeight α x * infinitesimalOp ε (fun y ↦ u y t) x) := by
            intro x
            dsimp only [F_rhs]
            have hμ_nn : 0 ≤ μ (fun y ↦ u y t) x t :=
              hμ.nonneg (hu_int t) (fun y ↦ hu_nn y t) x t ht.1
            have hsub_le : r t * infinitesimalOp ε (fun y ↦ u y t) x -
                μ (fun y ↦ u y t) x t * u x t ≤ r t * infinitesimalOp ε (fun y ↦ u y t) x :=
              sub_le_self _ (mul_nonneg hμ_nn (hu_nn x t))
            calc coshWeight α x * ((r t * infinitesimalOp ε (fun y ↦ u y t) x -
                    μ (fun y ↦ u y t) x t * u x t) / ε ^ 2)
                  ≤ coshWeight α x * ((r t * infinitesimalOp ε (fun y ↦ u y t) x) / ε ^ 2) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub_le (sq_nonneg ε))
                    (coshWeight_pos α x).le
              _ = (r t / ε ^ 2) * (coshWeight α x * infinitesimalOp ε (fun y ↦ u y t) x) := by ring
          have hint_inf : Integrable (fun x ↦
              (r t / ε ^ 2) * (coshWeight α x * infinitesimalOp ε (fun y ↦ u y t) x)) := by
            have heq_inf : (fun x ↦
                (r t / ε ^ 2) * (coshWeight α x * infinitesimalOp ε (fun y ↦ u y t) x)) =
                fun x ↦ (r t / ε ^ 2) * (coshWeight α x *
                  ((∫ z, u z t)⁻¹ * reproductionOp ε (fun y ↦ u y t) x)) := by
              ext x; rw [infinitesimalOp_apply]
            rw [heq_inf]
            refine ((TauCeti.integrable_exp_neg_mul_abs hα).const_mul
              ((r t / ε ^ 2) * (∫ z, u z t)⁻¹ *
                (8 * kernelExpConst ε β₀ * M_α t ^ 2))).mono'
              (((continuous_coshWeight α).mul ((continuous_reproductionOp hε (hu_int t)).const_mul
                (∫ z, u z t)⁻¹)).const_mul (r t / ε ^ 2)).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ ?_)
            rw [← infinitesimalOp_apply]
            have hinf_nn : 0 ≤ infinitesimalOp ε (fun y ↦ u y t) x := by
              rw [infinitesimalOp_apply]
              exact mul_nonneg (inv_nonneg.mpr hP_pos.le)
                (reproductionOp_nonneg hε (fun y ↦ hu_nn y t) x)
            rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hr_bounds t htT).1 (sq_nonneg ε))
              (mul_nonneg (coshWeight_pos α x).le hinf_nn))]
            have hrep2 := coshWeight_two_mul_reproductionOp_le hε hα (fun y ↦ hu_nn y t)
              (hu_int t) (hα_int_res.1 t htIcc) x
            rw [h2α] at hrep2
            have hcw_ratio : coshWeight α x * (coshWeight β₀ x)⁻¹ ≤ 2 * Real.exp (-α * |x|) := by
              calc coshWeight α x * (coshWeight β₀ x)⁻¹
                    ≤ Real.exp (α * |x|) * (2 * Real.exp (-β₀ * |x|)) :=
                    mul_le_mul (coshWeight_le_exp_abs hα.le x) (inv_coshWeight_le β₀ x)
                      (inv_nonneg.mpr (coshWeight_pos β₀ x).le) (Real.exp_nonneg _)
                _ = 2 * (Real.exp (α * |x|) * Real.exp (-β₀ * |x|)) := by ring
                _ = 2 * Real.exp (-α * |x|) := by
                    rw [← Real.exp_add]; congr 2; dsimp [α]; ring
            have hcw_ne : coshWeight β₀ x ≠ 0 := (coshWeight_pos β₀ x).ne'
            have hle_exp : (r t / ε ^ 2) * (coshWeight α x * infinitesimalOp ε (fun y ↦ u y t) x) ≤
                ((r t / ε ^ 2) * (∫ z, u z t)⁻¹ *
                  (8 * kernelExpConst ε β₀ * M_α t ^ 2)) * Real.exp (-α * |x|) := by
              calc (r t / ε ^ 2) * (coshWeight α x * infinitesimalOp ε (fun y ↦ u y t) x)
                    = (r t / ε ^ 2) * (∫ z, u z t)⁻¹ * ((coshWeight α x * (coshWeight β₀ x)⁻¹) *
                        (coshWeight β₀ x * reproductionOp ε (fun y ↦ u y t) x)) := by
                      rw [infinitesimalOp_apply]; field_simp [hcw_ne]
                  _ ≤ (r t / ε ^ 2) * (∫ z, u z t)⁻¹ * ((2 * Real.exp (-α * |x|)) *
                        (4 * kernelExpConst ε β₀ * M_α t ^ 2)) := by
                      refine mul_le_mul_of_nonneg_left (mul_le_mul hcw_ratio hrep2
                        (mul_nonneg (coshWeight_pos β₀ x).le
                          (reproductionOp_nonneg hε (fun y ↦ hu_nn y t) x)) (by positivity))
                        (mul_nonneg (div_nonneg (hr_bounds t htT).1 (sq_nonneg ε))
                          (inv_nonneg.mpr hP_pos.le))
                  _ = ((r t / ε ^ 2) * (∫ z, u z t)⁻¹ *
                        (8 * kernelExpConst ε β₀ * M_α t ^ 2)) * Real.exp (-α * |x|) := by ring
            simpa [neg_mul] using hle_exp
          have hint_F : Integrable (fun x ↦ coshWeight α x * F_rhs t x) := by
            refine hdom_α_int.mono' (((continuous_coshWeight α).mul
              (hF_cont.comp (continuous_id.prodMk
                (continuous_const (y := (⟨t, htIcc⟩ : Set.Icc 0 τ)))))).aestronglyMeasurable)
              (Eventually.of_forall fun x ↦ ?_)
            rw [Real.norm_eq_abs]; exact hF_dom_α ⟨t, htIcc⟩ x
          have hmono := integral_mono hint_F hint_inf hF_le_pt
          rw [integral_const_mul] at hmono
          have hMα_nn : 0 ≤ M_α t :=
            integral_nonneg fun y ↦ mul_nonneg (coshWeight_pos α y).le (hu_nn y t)
          have hprod : (r t / ε ^ 2) * (K₁ * M_α t) ≤ (R_T * K₁ / ε ^ 2) * M_α t := by
            calc (r t / ε ^ 2) * (K₁ * M_α t)
                  ≤ (R_T / ε ^ 2) * (K₁ * M_α t) :=
                  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hr_bounds t htT).2
                    (sq_nonneg ε)) (mul_nonneg hK₁_nn hMα_nn)
              _ = (R_T * K₁ / ε ^ 2) * M_α t := by ring
          have h1 : (∫ x, coshWeight α x * F_rhs t x) ≤ (R_T * K₁ / ε ^ 2) * M_α t :=
            hmono.trans ((mul_le_mul_of_nonneg_left hinf_cosh
              (div_nonneg (hr_bounds t htT).1 (sq_nonneg ε))).trans hprod)
          linarith
        have hduh := le_duhamel_const_of_hasDerivWithinAt_Ici hτ_pos.le hα_int_res.2.1
          continuousOn_const hα_int_res.2.2 hMα_ineq hs
        simp only [zero_mul, intervalIntegral.integral_zero, add_zero, neg_neg] at hduh
        have hMα0_eq : (∫ x, coshWeight α x * u x 0) = M_α0 :=
          integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hu0 y])
        rw [hMα0_eq] at hduh
        have hexp_s : Real.exp ((R_T * K₁ / ε ^ 2) * s) ≤ Real.exp ((R_T * K₁ / ε ^ 2) * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hτ.2) (by positivity))
        calc M_α s ≤ M_α0 * Real.exp ((R_T * K₁ / ε ^ 2) * s) := hduh
          _ ≤ M_α0 * Real.exp ((R_T * K₁ / ε ^ 2) * T) :=
              mul_le_mul_of_nonneg_left hexp_s hMα0_nn
          _ ≤ B_α := by dsimp [B_α]; linarith
      have hF_dom_1 : ∀ (s : Set.Icc 0 τ) (x : ℝ),
          |(1 : ℝ) * F_rhs s.1 x| ≤
            ((R_T / ε ^ 2) * (8 * kernelExpConst ε β₀ * I_cap ^ 2 / ρ_min) +
              (M_cap / ε ^ 2) * (2 * R_w)) * Real.exp (-α * |x|) := by
        intro s x
        have h1 : |(1 : ℝ) * F_rhs s.1 x| ≤ |coshWeight α x * F_rhs s.1 x| := by
          rw [one_mul, abs_mul, abs_of_pos (coshWeight_pos α x)]
          exact le_mul_of_one_le_left (abs_nonneg _) (one_le_coshWeight α x)
        exact h1.trans (hF_dom_α s x)
      have h1_int_res := hasDerivWithinAt_weighted_integral hτ_pos (u := fun s x ↦ u x s)
        (F := F_rhs) continuous_const hdom_α_int (fun x ↦ (hu_cont_t x).continuousOn)
        hu_deriv hF_cont hF_dom_1 (hn₀_int.congr (Eventually.of_forall fun x ↦ by simp [hu0 x]))
      have hP_ge : ∀ s ∈ Set.Icc 0 τ, 2 * ρ_min ≤ P s := by
        have hP_ineq : ∀ t ∈ Set.Ico 0 τ,
            -(∫ x, (1 : ℝ) * F_rhs t x) + (M_μ / ε ^ 2) * (-P t) ≤ 0 := by
          intro t ht
          have htIcc : t ∈ Set.Icc 0 τ := ⟨ht.1, ht.2.le⟩
          have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le.trans hτ.2⟩
          have hP_pos : 0 < ∫ y, u y t := lt_of_lt_of_le hρ_min (hgood t htIcc).2
          have hP_le_Mα : P t ≤ B_α := by
            have hle1 : P t ≤ M_α t := integral_mono (hu_int t) (hα_int_res.1 t htIcc) fun y ↦
              le_mul_of_one_le_left (hu_nn y t) (one_le_coshWeight α y)
            exact hle1.trans (hMα_le t htIcc)
          have hint_F1 : Integrable (fun x ↦ F_rhs t x) := by
            refine hdom_α_int.mono' ((hF_cont.comp (continuous_id.prodMk
              (continuous_const (y := (⟨t, htIcc⟩ : Set.Icc 0 τ))))).aestronglyMeasurable)
              (Eventually.of_forall fun x ↦ ?_)
            rw [Real.norm_eq_abs]; simpa using hF_dom_1 ⟨t, htIcc⟩ x
          have hint_mu : Integrable (fun x ↦ -(M_μ / ε ^ 2) * u x t) :=
            (hu_int t).const_mul (-(M_μ / ε ^ 2))
          have hF_ge_pt : ∀ x, -(M_μ / ε ^ 2) * u x t ≤ F_rhs t x := by
            intro x
            dsimp only [F_rhs]
            have hμ_le := hMμ_bdd t htT x (hu_int t) (fun y ↦ hu_nn y t) hP_le_Mα
            have hinf_nn : 0 ≤ infinitesimalOp ε (fun y ↦ u y t) x := by
              rw [infinitesimalOp_apply]
              exact mul_nonneg (inv_nonneg.mpr hP_pos.le)
                (reproductionOp_nonneg hε (fun y ↦ hu_nn y t) x)
            have hr_nn' : 0 ≤ r t * infinitesimalOp ε (fun y ↦ u y t) x :=
              mul_nonneg (hr_bounds t htT).1 hinf_nn
            have hnum : -(M_μ * u x t) ≤
                r t * infinitesimalOp ε (fun y ↦ u y t) x - μ (fun y ↦ u y t) x t * u x t := by
              nlinarith [mul_le_mul_of_nonneg_right hμ_le (hu_nn x t)]
            calc -(M_μ / ε ^ 2) * u x t = (-(M_μ * u x t)) / ε ^ 2 := by ring
              _ ≤ (r t * infinitesimalOp ε (fun y ↦ u y t) x -
                    μ (fun y ↦ u y t) x t * u x t) / ε ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg ε)
          have hmono := integral_mono hint_mu hint_F1 hF_ge_pt
          rw [integral_const_mul] at hmono
          simp_rw [one_mul]
          change -(∫ x, F_rhs t x) + (M_μ / ε ^ 2) * (-P t) ≤ 0
          dsimp [P]; linarith
        have hP_neg_eq : (fun s ↦ -P s) = (-fun s ↦ ∫ x, (1 : ℝ) * u x s) := by
          ext s; simp [P]
        have hP_cont' : ContinuousOn (fun s ↦ -P s) (Set.Icc 0 τ) := by
          rw [hP_neg_eq]; exact h1_int_res.2.1.neg
        have hP_deriv' : ∀ t ∈ Set.Ico 0 τ,
            HasDerivWithinAt (fun s ↦ -P s) (-(∫ x, (1 : ℝ) * F_rhs t x)) (Set.Ici 0) t := by
          intro t ht
          rw [hP_neg_eq]; exact (h1_int_res.2.2 t ht).neg
        intro s hs
        have hduh := le_duhamel_const_of_hasDerivWithinAt_Ici hτ_pos.le hP_cont'
          continuousOn_const hP_deriv' hP_ineq hs
        simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at hduh
        have hpeq : P 0 = ∫ x, n₀ x := integral_congr_ae (Eventually.of_forall hu0)
        rw [hpeq] at hduh
        have hexp_ge : Real.exp (-(M_μ / ε ^ 2) * T) ≤ Real.exp (-(M_μ / ε ^ 2) * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hs.2.trans hτ.2)
            (neg_nonpos.mpr (div_nonneg hMμ_nn (sq_nonneg ε))))
        have hPs : (∫ x, n₀ x) * Real.exp (-(M_μ / ε ^ 2) * s) ≤ P s := by linarith
        dsimp [ρ_min]
        nlinarith [mul_le_mul_of_nonneg_left hexp_ge hn₀_pos.le]
      let Z : ℝ → ℝ := fun s ↦ C₀ + ∫ σ in (0 : ℝ)..s, Real.exp (Λ * σ) * (A_bd + Λ * N σ)
      have hZ_cont_fn : Continuous (fun σ : ℝ ↦ Real.exp (Λ * σ) * (A_bd + Λ * N σ)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.add (continuous_const.mul (continuous_norm.comp
            (w.continuous.comp hclampIcc_cont))))
      have hZ_deriv_all : ∀ s : ℝ,
          HasDerivAt Z (Real.exp (Λ * s) * (A_bd + Λ * N s)) s := fun s ↦
        (hZ_cont_fn.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add C₀
      have hZ_cont : ContinuousOn Z (Set.Icc 0 τ) :=
        (continuous_iff_continuousAt.mpr fun s ↦ (hZ_deriv_all s).continuousAt).continuousOn
      have hN_le_Z : ∀ s ∈ Set.Icc 0 τ, Real.exp (Λ * s) * N s ≤ Z s := by
        intro s hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
        have hNs_le : N s ≤ Real.exp (-Λ * s) * C₀ +
            ∫ σ in (0 : ℝ)..s, Real.exp (-Λ * (s - σ)) * (A_bd + Λ * N σ) := by
          dsimp [N]
          rw [BoundedContinuousFunction.norm_le (by
            have hint_nn : 0 ≤ ∫ σ in (0 : ℝ)..s, Real.exp (-Λ * (s - σ)) * (A_bd + Λ * N σ) :=
              intervalIntegral.integral_nonneg hs.1 fun σ _ ↦ by
                have : 0 ≤ N σ := norm_nonneg _; positivity
            positivity)]
          intro x
          rw [Real.norm_of_nonneg (hw_nn (clampIcc s) x), hclampIcc_eq s hsT, hw_eq ⟨s, hsT⟩ x]
          have hw0_le : w₀ x ≤ C₀ :=
            (le_abs_self _).trans ((BoundedContinuousFunction.norm_coe_le_norm w₀ x).trans hnorm0)
          have hint1 : IntervalIntegrable
              (fun σ ↦ Real.exp (-Λ * (s - σ)) *
                duhamelIntegrand ε β₀ R_w ρ_min Λ r μ (w (clampIcc σ)) σ x) volume 0 s := by
            have hdu := continuous_duhamelIntegrand (Λ := Λ) hT.le hε hβ₀ hRw_pos.le hρ_min
              hr_cont hμ w
            have hc : Continuous (fun σ ↦ Real.exp (-Λ * (s - σ)) *
                duhamelIntegrand ε β₀ R_w ρ_min Λ r μ
                  (w (clampIcc σ)) (clampIcc σ).1 x) :=
              (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
                continuous_id))).mul (hdu.comp ((continuous_const (y := x)).prodMk
                (hclampIcc_cont.comp continuous_id)))
            refine (hc.continuousOn.congr fun σ hσ ↦ ?_).intervalIntegrable
            rw [Set.uIcc_of_le hs.1] at hσ
            have hσT : σ ∈ Set.Icc 0 T := ⟨hσ.1, hσ.2.trans hsT.2⟩
            rw [hclampIcc_eq σ hσT]
          have hint2 : IntervalIntegrable
              (fun σ ↦ Real.exp (-Λ * (s - σ)) * (A_bd + Λ * N σ)) volume 0 s :=
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
              continuous_id))).mul (continuous_const.add (continuous_const.mul
              (continuous_norm.comp (w.continuous.comp hclampIcc_cont))))).intervalIntegrable 0 s
          have hint_le := intervalIntegral.integral_mono_on hs.1 hint1 hint2 fun σ hσ ↦ by
            have hσ_τ : σ ∈ Set.Icc 0 τ := ⟨hσ.1, hσ.2.trans hs.2⟩
            have hσT : σ ∈ Set.Icc 0 T := ⟨hσ.1, hσ.2.trans hsT.2⟩
            have hrb := hr_bounds σ hσT
            have hP_σ : ρ_min ≤ ∫ y, u y σ := (hgood σ hσ_τ).2
            have hP_pos : 0 < ∫ y, u y σ := lt_of_lt_of_le hρ_min hP_σ
            have hMα_σ : ∫ y, coshWeight α y * u y σ ≤ B_α := hMα_le σ hσ_τ
            have hrep2 := coshWeight_two_mul_reproductionOp_le hε hα (fun y ↦ hu_nn y σ)
              (hu_int σ) (hα_int_res.1 σ hσ_τ) x
            rw [h2α] at hrep2
            have hcw_inf : coshWeight β₀ x * infinitesimalOp ε (fun y ↦ u y σ) x ≤
                4 * kernelExpConst ε β₀ * B_α ^ 2 / ρ_min := by
              rw [infinitesimalOp_apply]
              have hMα_nn : 0 ≤ ∫ y, coshWeight α y * u y σ :=
                integral_nonneg fun y ↦ mul_nonneg (coshWeight_pos α y).le (hu_nn y σ)
              calc coshWeight β₀ x * ((∫ z, u z σ)⁻¹ * reproductionOp ε (fun y ↦ u y σ) x)
                    = (∫ z, u z σ)⁻¹ * (coshWeight β₀ x * reproductionOp ε (fun y ↦ u y σ) x) := by
                      ring
                  _ ≤ ρ_min⁻¹ * (4 * kernelExpConst ε β₀ * B_α ^ 2) :=
                      mul_le_mul (inv_anti₀ hρ_min hP_σ)
                        (hrep2.trans (mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ hMα_nn hMα_σ 2) (by positivity)))
                        (mul_nonneg (coshWeight_pos β₀ x).le
                          (reproductionOp_nonneg hε (fun y ↦ hu_nn y σ) x))
                        (inv_nonneg.mpr hρ_min.le)
                  _ = 4 * kernelExpConst ε β₀ * B_α ^ 2 / ρ_min := by ring
            have hdu_le : duhamelIntegrand ε β₀ R_w ρ_min Λ r μ (w (clampIcc σ)) σ x ≤
                A_bd + Λ * N σ := by
              rw [duhamelIntegrand_apply, htrunc σ hσ_τ x, hunclamp σ hσ_τ]
              have hinf_nn : 0 ≤ infinitesimalOp ε (fun y ↦ u y σ) x := by
                rw [infinitesimalOp_apply]
                exact mul_nonneg (inv_nonneg.mpr hP_pos.le)
                  (reproductionOp_nonneg hε (fun y ↦ hu_nn y σ) x)
              have ht1 : (r σ / ε ^ 2) *
                  (coshWeight β₀ x * infinitesimalOp ε (fun y ↦ u y σ) x) ≤ A_bd := by
                dsimp [A_bd]
                exact mul_le_mul (div_le_div_of_nonneg_right hrb.2 (sq_nonneg ε)) hcw_inf
                  (mul_nonneg (coshWeight_pos β₀ x).le hinf_nn)
                  (div_nonneg hRT_nn (sq_nonneg ε))
              have hμ_nn : 0 ≤ μ (fun y ↦ u y σ) x σ :=
                hμ.nonneg (hu_int σ) (fun y ↦ hu_nn y σ) x σ hσ.1
              have hcoeff : Λ - μ (fun y ↦ u y σ) x σ / ε ^ 2 ≤ Λ :=
                sub_le_self Λ (div_nonneg hμ_nn (sq_nonneg ε))
              have hle_R : w (clampIcc σ) x ≤ R_w := by
                have h := (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc σ)) x).trans
                  (hgood σ hσ_τ).1
                rwa [Real.norm_of_nonneg (hw_nn (clampIcc σ) x)] at h
              have hle_N : w (clampIcc σ) x ≤ N σ := by
                have h := BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc σ)) x
                rwa [Real.norm_of_nonneg (hw_nn (clampIcc σ) x)] at h
              have hcl_le : clampR R_w (w (clampIcc σ) x) ≤ N σ :=
                (clampR_eq_self (hw_nn (clampIcc σ) x) hle_R).le.trans hle_N
              exact add_le_add ht1 (mul_le_mul hcoeff hcl_le (clampR_nonneg R_w _) hΛ_pos.le)
            exact mul_le_mul_of_nonneg_left hdu_le (Real.exp_pos _).le
          exact add_le_add (mul_le_mul_of_nonneg_left hw0_le (Real.exp_pos _).le) hint_le
        have hmul := mul_le_mul_of_nonneg_left hNs_le (Real.exp_pos (Λ * s)).le
        rw [mul_add, ← mul_assoc, ← Real.exp_add, show Λ * s + -Λ * s = 0 by ring,
          Real.exp_zero, one_mul, ← intervalIntegral.integral_const_mul] at hmul
        refine hmul.trans ?_
        dsimp [Z]
        have hint_eq :
            (∫ σ in (0 : ℝ)..s,
              Real.exp (Λ * s) * (Real.exp (-Λ * (s - σ)) * (A_bd + Λ * N σ))) =
            ∫ σ in (0 : ℝ)..s, Real.exp (Λ * σ) * (A_bd + Λ * N σ) :=
          intervalIntegral.integral_congr fun σ _ ↦ by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith [hmul, hint_eq]
      have hZ_ineq : ∀ s ∈ Set.Ico 0 τ,
          Real.exp (Λ * s) * (A_bd + Λ * N s) + (-Λ) * Z s ≤ Real.exp (Λ * s) * A_bd := by
        intro s hs
        have hle := hN_le_Z s ⟨hs.1, hs.2.le⟩
        have hmul := mul_le_mul_of_nonneg_left hle hΛ_pos.le
        linarith [show Real.exp (Λ * s) * (A_bd + Λ * N s) =
          Real.exp (Λ * s) * A_bd + Λ * (Real.exp (Λ * s) * N s) by ring]
      have hN_le : ∀ s ∈ Set.Icc 0 τ, N s ≤ R_w / 2 := by
        intro s hs
        have hZ_duh := le_duhamel_const_of_hasDerivWithinAt_Ici hτ_pos.le hZ_cont
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            continuous_const).continuousOn
          (fun σ _ ↦ (hZ_deriv_all σ).hasDerivWithinAt) hZ_ineq hs
        have hZ0 : Z 0 = C₀ := by simp [Z]
        rw [hZ0, neg_neg] at hZ_duh
        simp only [Function.comp_apply, Pi.mul_apply, id_eq] at hZ_duh
        have hint_exp : (∫ σ in (0 : ℝ)..s, (Real.exp (Λ * σ) * A_bd) * Real.exp (Λ * (s - σ))) =
            Real.exp (Λ * s) * (A_bd * s) := by
          have hcongr : (∫ σ in (0 : ℝ)..s, (Real.exp (Λ * σ) * A_bd) * Real.exp (Λ * (s - σ))) =
              ∫ _ in (0 : ℝ)..s, Real.exp (Λ * s) * A_bd := by
            refine intervalIntegral.integral_congr fun σ _ ↦ ?_
            calc (Real.exp (Λ * σ) * A_bd) * Real.exp (Λ * (s - σ))
                  = (Real.exp (Λ * σ) * Real.exp (Λ * (s - σ))) * A_bd := by ring
              _ = Real.exp (Λ * σ + Λ * (s - σ)) * A_bd := by rw [← Real.exp_add]
              _ = Real.exp (Λ * s) * A_bd := by congr 2; ring
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          ring
        rw [hint_exp] at hZ_duh
        have h1 : Real.exp (Λ * s) * N s ≤ Real.exp (Λ * s) * (C₀ + A_bd * s) := by
          linarith [hN_le_Z s hs]
        have h2 : N s ≤ C₀ + A_bd * s :=
          (mul_le_mul_iff_of_pos_left (Real.exp_pos (Λ * s))).mp h1
        have h3 : C₀ + A_bd * s ≤ C₀ + A_bd * T :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs.2.trans hτ.2) hAbd_nn)
        dsimp [R_w]; linarith
      exact fun s hs ↦ ⟨hN_le s hs, hP_ge s hs⟩
  have hboot := bootstrap_on_Icc hT.le hRw_pos hρ_min hN_cont hP_cont hN0 hP0 hstep
  have hunclampT : ∀ s ∈ Set.Icc 0 T, uClamped β₀ R_w (w (clampIcc s)) = fun x ↦ u x s := by
    intro s hs; ext x
    have hle : w (clampIcc s) x ≤ R_w := by
      have h1 := (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc s)) x).trans
        (hboot s hs).1
      rw [Real.norm_of_nonneg (hw_nn (clampIcc s) x)] at h1
      linarith
    rw [uClamped_apply, clampR_eq_self (hw_nn (clampIcc s) x) hle]
    dsimp [u]; rw [div_eq_mul_inv, mul_comm]
  have htruncT : ∀ s ∈ Set.Icc 0 T, ∀ x,
      truncatedRepOp ε β₀ R_w ρ_min (w (clampIcc s)) x =
        infinitesimalOp ε (fun y ↦ u y s) x := by
    intro s hs x
    rw [truncatedRepOp_apply, hunclampT s hs,
      max_eq_right (by linarith [(hboot s hs).2] : ρ_min ≤ P s), infinitesimalOp_apply]
  refine ⟨u, fun x t ht ↦ hu_nn x t, ⟨R_w / 2, by positivity, fun x t ht ↦ ?_⟩,
    ⟨2 * ρ_min, by positivity, fun t ht ↦ (hboot t ht).2⟩, fun t _ ↦ hu_cont_x t,
    hu_uncurry_cont.continuousOn, hu0, fun x t ht ↦ ?_,
    fun u' hu'_nn hu'_bd hu'_pos hu'_cx hu'_cu hu'_0 hu'_d ↦
      duhamel_solution_unique_on_Icc hT hε hβ₀ hr_cont hr_nn hμ
        hu'_nn hu'_bd hu'_pos hu'_cx hu'_cu hu'_d
        (fun x t ht ↦ hu_nn x t) ⟨R_w / 2, by positivity, fun x t ht ↦ ?_⟩
        ⟨2 * ρ_min, by positivity, fun t ht ↦ (hboot t ht).2⟩
        (fun t _ ↦ hu_cont_x t) hu_uncurry_cont.continuousOn
        (fun x t ht ↦ ?_) (fun x ↦ (hu'_0 x).trans (hu0 x).symm)⟩
  · have hcw_u : coshWeight β₀ x * u x t = w (clampIcc t) x := by
      dsimp [u]; exact mul_div_cancel₀ _ (coshWeight_pos β₀ x).ne'
    rw [hcw_u]
    have h1 := (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc t)) x).trans
      (hboot t ht).1
    rwa [Real.norm_of_nonneg (hw_nn (clampIcc t) x)] at h1
  · have hsT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hd_Ici : HasDerivWithinAt (fun s ↦ w (clampIcc s) x)
        (-Λ * w (clampIcc t) x +
          duhamelIntegrand ε β₀ R_w ρ_min Λ r μ (w (clampIcc t)) t x) (Set.Ici 0) t :=
      hasDerivWithinAt_Ici_of_Icc ht (hw_deriv x t hsT)
    refine (hd_Ici.div_const (coshWeight β₀ x)).congr_deriv ?_
    have hle : w (clampIcc t) x ≤ R_w := by
      have h1 := (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc t)) x).trans
        (hboot t hsT).1
      rw [Real.norm_of_nonneg (hw_nn (clampIcc t) x)] at h1
      linarith
    have hcl : clampR R_w (w (clampIcc t) x) = w (clampIcc t) x :=
      clampR_eq_self (hw_nn (clampIcc t) x) hle
    rw [duhamelIntegrand_apply, htruncT t hsT x, hunclampT t hsT, hcl]
    change (-Λ * w (clampIcc t) x + ((r t / ε ^ 2) *
      (coshWeight β₀ x * infinitesimalOp ε (fun y ↦ u y t) x) +
      (Λ - μ (fun y ↦ u y t) x t / ε ^ 2) * w (clampIcc t) x)) / coshWeight β₀ x = _
    have hcw_ne : coshWeight β₀ x ≠ 0 := (coshWeight_pos β₀ x).ne'
    dsimp only [u]
    field_simp [hcw_ne, hε.ne']
    ring
  · have hcw_u : coshWeight β₀ x * u x t = w (clampIcc t) x := by
      dsimp [u]; exact mul_div_cancel₀ _ (coshWeight_pos β₀ x).ne'
    rw [hcw_u]
    have h1 := (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc t)) x).trans
      (hboot t ht).1
    rwa [Real.norm_of_nonneg (hw_nn (clampIcc t) x)] at h1
  · have hsT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hd_Ici : HasDerivWithinAt (fun s ↦ w (clampIcc s) x)
        (-Λ * w (clampIcc t) x +
          duhamelIntegrand ε β₀ R_w ρ_min Λ r μ (w (clampIcc t)) t x) (Set.Ici 0) t :=
      hasDerivWithinAt_Ici_of_Icc ht (hw_deriv x t hsT)
    refine (hd_Ici.div_const (coshWeight β₀ x)).congr_deriv ?_
    have hle : w (clampIcc t) x ≤ R_w := by
      have h1 := (BoundedContinuousFunction.norm_coe_le_norm (w (clampIcc t)) x).trans
        (hboot t hsT).1
      rw [Real.norm_of_nonneg (hw_nn (clampIcc t) x)] at h1
      linarith
    have hcl : clampR R_w (w (clampIcc t) x) = w (clampIcc t) x :=
      clampR_eq_self (hw_nn (clampIcc t) x) hle
    rw [duhamelIntegrand_apply, htruncT t hsT x, hunclampT t hsT, hcl]
    change (-Λ * w (clampIcc t) x + ((r t / ε ^ 2) *
      (coshWeight β₀ x * infinitesimalOp ε (fun y ↦ u y t) x) +
      (Λ - μ (fun y ↦ u y t) x t / ε ^ 2) * w (clampIcc t) x)) / coshWeight β₀ x = _
    have hcw_ne : coshWeight β₀ x ≠ 0 := (coshWeight_pos β₀ x).ne'
    dsimp only [u]
    field_simp [hcw_ne, hε.ne']
    ring

/-! ### 2. Global-in-Time Gluing and Uniqueness on `[0, ∞)` -/

/-- Global classical existence and uniqueness of nonnegative, positive-mass,
exponentially-decaying solutions to the trait-structured integro-differential equation
with nonlocal damping rate `μ`. -/
lemma exists_unique_global_duhamel {ε β₀ C₀ : ℝ}
    {r : ℝ → ℝ} {μ : (ℝ → ℝ) → ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ}
    (hε : 0 < ε) (hβ₀ : 0 < β₀) (hC₀ : 0 ≤ C₀)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nn : ∀ t ≥ 0, 0 ≤ r t)
    (hμ : IsDampingRate μ)
    (hn₀_cont : Continuous n₀) (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_pos : 0 < ∫ x, n₀ x)
    (hn₀_decay : ∀ x, n₀ x ≤ C₀ * Real.exp (-β₀ * |x|)) :
    ∃ u : ℝ → ℝ → ℝ,
      (∀ x, ∀ t ≥ 0, 0 ≤ u x t) ∧
      (∀ t ≥ 0, 0 < ∫ y, u y t) ∧
      (∀ t ≥ 0, Continuous (fun x ↦ u x t)) ∧
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici 0) ∧
      (∀ x, u x 0 = n₀ x) ∧
      (∀ T ≥ 0, ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, u x t ≤ C * Real.exp (-β₀ * |x|)) ∧
      (∀ x, ∀ t ≥ 0,
        HasDerivWithinAt (fun s ↦ u x s)
          ((r t * infinitesimalOp ε (fun y ↦ u y t) x -
            μ (fun y ↦ u y t) x t * u x t) / ε ^ 2) (Set.Ici 0) t) ∧
      (∀ u' : ℝ → ℝ → ℝ,
        (∀ x, ∀ t ≥ 0, 0 ≤ u' x t) →
        (∀ t ≥ 0, 0 < ∫ y, u' y t) →
        (∀ t ≥ 0, Continuous (fun x ↦ u' x t)) →
        ContinuousOn (Function.uncurry u') (Set.univ ×ˢ Set.Ici 0) →
        (∀ x, u' x 0 = n₀ x) →
        (∃ β' > 0, ∀ T ≥ 0, ∃ C' ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x,
          u' x t ≤ C' * Real.exp (-β' * |x|)) →
        (∀ x, ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ u' x s)
            ((r t * infinitesimalOp ε (fun y ↦ u' y t) x -
              μ (fun y ↦ u' y t) x t * u' x t) / ε ^ 2) (Set.Ici 0) t) →
        ∀ x, ∀ t ≥ 0, u' x t = u x t) := by
  have hex_k : ∀ k : ℕ, ∃ u : ℝ → ℝ → ℝ,
      (∀ x, ∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), 0 ≤ u x t) ∧
      (∃ M_u ≥ 0, ∀ x, ∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), coshWeight β₀ x * u x t ≤ M_u) ∧
      (∃ ρ_min > 0, ∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), ρ_min ≤ ∫ y, u y t) ∧
      (∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), Continuous (fun x ↦ u x t)) ∧
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 ((k : ℝ) + 1)) ∧
      (∀ x, u x 0 = n₀ x) ∧
      (∀ x, ∀ t ∈ Set.Ico 0 ((k : ℝ) + 1),
        HasDerivWithinAt (fun s ↦ u x s)
          ((r t * infinitesimalOp ε (fun y ↦ u y t) x -
            μ (fun y ↦ u y t) x t * u x t) / ε ^ 2) (Set.Ici 0) t) ∧
      (∀ u' : ℝ → ℝ → ℝ,
        (∀ x, ∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), 0 ≤ u' x t) →
        (∃ M' ≥ 0, ∀ x, ∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), coshWeight β₀ x * u' x t ≤ M') →
        (∃ ρ' > 0, ∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), ρ' ≤ ∫ y, u' y t) →
        (∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), Continuous (fun x ↦ u' x t)) →
        ContinuousOn (Function.uncurry u') (Set.univ ×ˢ Set.Icc 0 ((k : ℝ) + 1)) →
        (∀ x, u' x 0 = n₀ x) →
        (∀ x, ∀ t ∈ Set.Ico 0 ((k : ℝ) + 1),
          HasDerivWithinAt (fun s ↦ u' x s)
            ((r t * infinitesimalOp ε (fun y ↦ u' y t) x -
              μ (fun y ↦ u' y t) x t * u' x t) / ε ^ 2) (Set.Ici 0) t) →
        ∀ x, ∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), u' x t = u x t) := fun k ↦
    exists_unique_duhamel_on_Icc (by positivity) hε hβ₀ hC₀
      (hr_cont.mono fun _ h ↦ h.1) (fun t ht ↦ hr_nn t ht.1) hμ
      hn₀_cont hn₀_nn hn₀_pos hn₀_decay
  let uSeq : ℕ → ℝ → ℝ → ℝ := fun k ↦ Classical.choose (hex_k k)
  have huSeq : ∀ k : ℕ, _ := fun k ↦ Classical.choose_spec (hex_k k)
  have hcompat : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ x, ∀ t ∈ Set.Icc 0 ((k₁ : ℝ) + 1),
      uSeq k₂ x t = uSeq k₁ x t := by
    intro k₁ k₂ hk
    have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hk 1
    have hsub : Set.Icc (0 : ℝ) ((k₁ : ℝ) + 1) ⊆ Set.Icc 0 ((k₂ : ℝ) + 1) :=
      Set.Icc_subset_Icc_right hk_le
    have hsub_ico : Set.Ico (0 : ℝ) ((k₁ : ℝ) + 1) ⊆ Set.Ico 0 ((k₂ : ℝ) + 1) :=
      Set.Ico_subset_Ico_right hk_le
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := (huSeq k₂).2.1
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := (huSeq k₂).2.2.1
    exact (huSeq k₁).2.2.2.2.2.2.2 (uSeq k₂)
      (fun x t ht ↦ (huSeq k₂).1 x t (hsub ht))
      ⟨M₂, hM₂_nn, fun x t ht ↦ hM₂ x t (hsub ht)⟩
      ⟨ρ₂, hρ₂_pos, fun t ht ↦ hρ₂ t (hsub ht)⟩
      (fun t ht ↦ (huSeq k₂).2.2.2.1 t (hsub ht))
      ((huSeq k₂).2.2.2.2.1.mono (Set.prod_mono_right hsub))
      (huSeq k₂).2.2.2.2.2.1
      (fun x t ht ↦ (huSeq k₂).2.2.2.2.2.2.1 x t (hsub_ico ht))
  let u : ℝ → ℝ → ℝ := fun x t ↦ uSeq ⌊t⌋₊ x t
  have hu_eq_k : ∀ (k : ℕ) (x : ℝ), ∀ t ∈ Set.Icc 0 ((k : ℝ) + 1), u x t = uSeq k x t := by
    intro k x t ht
    have hfl_le : ⌊t⌋₊ ≤ k + 1 := by
      have hcast : ((⌊t⌋₊ : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        push_cast; exact (Nat.floor_le ht.1).trans ht.2
      exact Nat.cast_le.mp hcast
    have ht_fl : t ∈ Set.Icc 0 ((⌊t⌋₊ : ℝ) + 1) := ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
    calc u x t = uSeq ⌊t⌋₊ x t := rfl
      _ = uSeq (k + 1) x t := (hcompat hfl_le x t ht_fl).symm
      _ = uSeq k x t := hcompat (Nat.le_succ k) x t ht
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t ht
    have hmem : t ∈ Set.Icc 0 ((⌊t⌋₊ : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    rw [hu_eq_k ⌊t⌋₊ x t hmem]
    exact (huSeq ⌊t⌋₊).1 x t hmem
  · intro t ht
    have hmem : t ∈ Set.Icc 0 ((⌊t⌋₊ : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    have heq : (fun y ↦ u y t) = (fun y ↦ uSeq ⌊t⌋₊ y t) := funext fun y ↦ hu_eq_k ⌊t⌋₊ y t hmem
    rw [heq]
    obtain ⟨ρ_k, hρ_k, hP_k⟩ := (huSeq ⌊t⌋₊).2.2.1
    exact lt_of_lt_of_le hρ_k (hP_k t hmem)
  · intro t ht
    have hmem : t ∈ Set.Icc 0 ((⌊t⌋₊ : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    have heq : (fun x ↦ u x t) = (fun x ↦ uSeq ⌊t⌋₊ x t) := funext fun x ↦ hu_eq_k ⌊t⌋₊ x t hmem
    rw [heq]
    exact (huSeq ⌊t⌋₊).2.2.2.1 t hmem
  · rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
    set k := ⌊t₀⌋₊
    have ht₀_lt : t₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one t₀
    let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iio ((k : ℝ) + 1)
    have hU_open : IsOpen U := isOpen_univ.prod isOpen_Iio
    have hU_sub : (Set.univ ×ˢ Set.Ici 0) ∩ U ⊆ Set.univ ×ˢ Set.Icc 0 ((k : ℝ) + 1) :=
      fun p hp ↦ ⟨Set.mem_univ p.1, ⟨hp.1.2, hp.2.2.le⟩⟩
    have hc_within : ContinuousWithinAt (Function.uncurry (uSeq k))
        ((Set.univ ×ˢ Set.Ici 0) ∩ U) (x₀, t₀) :=
      ((huSeq k).2.2.2.2.1 (x₀, t₀) ⟨Set.mem_univ x₀, ⟨ht₀, ht₀_lt.le⟩⟩).mono hU_sub
    have hcongr : ContinuousWithinAt (Function.uncurry u)
        ((Set.univ ×ˢ Set.Ici 0) ∩ U) (x₀, t₀) :=
      hc_within.congr (fun p hp ↦ hu_eq_k k p.1 p.2 ⟨hp.1.2, hp.2.2.le⟩)
        (hu_eq_k k x₀ t₀ ⟨ht₀, ht₀_lt.le⟩)
    exact hcongr.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (hU_open.mem_nhds ⟨Set.mem_univ x₀, ht₀_lt⟩)))
  · intro x
    rw [hu_eq_k 0 x 0 ⟨le_rfl, by norm_num⟩]
    exact (huSeq 0).2.2.2.2.2.1 x
  · intro T hT
    set k := ⌊T⌋₊
    have hsub : Set.Icc 0 T ⊆ Set.Icc 0 ((k : ℝ) + 1) :=
      Set.Icc_subset_Icc_right (Nat.lt_floor_add_one T).le
    obtain ⟨M_k, hMk_nn, hMk⟩ := (huSeq k).2.1
    refine ⟨2 * M_k, by positivity, fun t ht x ↦ ?_⟩
    rw [hu_eq_k k x t (hsub ht)]
    calc uSeq k x t = (coshWeight β₀ x * uSeq k x t) * (coshWeight β₀ x)⁻¹ := by
          rw [mul_comm (coshWeight β₀ x),
            mul_inv_cancel_right₀ (coshWeight_pos β₀ x).ne' (uSeq k x t)]
      _ ≤ M_k * (2 * Real.exp (-β₀ * |x|)) :=
          mul_le_mul (hMk x t (hsub ht)) (inv_coshWeight_le β₀ x)
            (inv_nonneg.mpr (coshWeight_pos β₀ x).le) hMk_nn
      _ = 2 * M_k * Real.exp (-β₀ * |x|) := by ring
  · intro x t ht
    set k := ⌊t⌋₊
    have ht_ico : t ∈ Set.Ico 0 ((k : ℝ) + 1) := ⟨ht, Nat.lt_floor_add_one t⟩
    have ht_icc : t ∈ Set.Icc 0 ((k : ℝ) + 1) := ⟨ht, ht_ico.2.le⟩
    have hd_k := (huSeq k).2.2.2.2.2.2.1 x t ht_ico
    have hfun_eq : (fun y ↦ u y t) = (fun y ↦ uSeq k y t) := funext fun y ↦ hu_eq_k k y t ht_icc
    rw [hfun_eq]
    refine hd_k.congr_of_eventuallyEq ?_ (hu_eq_k k x t ht_icc)
    refine Filter.eventuallyEq_of_mem
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_ico.2)))
      fun s hs ↦ hu_eq_k k x s ⟨hs.1, hs.2.le⟩
  · intro u' hu'_nn hu'_pos hu'_cx hu'_cu hu'_0 ⟨β', hβ', hu'_tail⟩ hu'_d x t ht
    let β_m : ℝ := min β₀ β'
    have hβm : 0 < β_m := lt_min hβ₀ hβ'
    let T : ℝ := t + 1
    have hT : 0 < T := by linarith
    set k := ⌊T⌋₊
    have hsub : Set.Icc 0 T ⊆ Set.Icc 0 ((k : ℝ) + 1) :=
      Set.Icc_subset_Icc_right (Nat.lt_floor_add_one T).le
    obtain ⟨M_k, hMk_nn, hMk⟩ := (huSeq k).2.1
    obtain ⟨ρ_k, hρ_k, hP_k⟩ := (huSeq k).2.2.1
    obtain ⟨C', hC'_nn, htail'⟩ := hu'_tail T hT.le
    have hP'_cont : ContinuousOn (fun s ↦ ∫ y, u' y s) (Set.Icc 0 T) := by
      refine MeasureTheory.continuousOn_of_dominated
        (fun s hs ↦ (hu'_cx s hs.1).aestronglyMeasurable)
        (fun s hs ↦ Eventually.of_forall fun y ↦ ?_)
        (((TauCeti.integrable_exp_neg_mul_abs hβ').const_mul C').congr
          (g := fun y ↦ C' * Real.exp (-β' * |y|))
          (Eventually.of_forall fun y ↦ by simp))
        (Eventually.of_forall fun y ↦ ?_)
      · rw [Real.norm_of_nonneg (hu'_nn y s hs.1)]
        exact htail' s hs y
      · exact hu'_cu.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun s hs ↦ ⟨Set.mem_univ y, hs.1⟩)
    obtain ⟨ρ', hρ', hP'_min⟩ :=
      (isCompact_Icc (a := 0) (b := T)).exists_forall_le' hP'_cont (a := 0)
        fun s hs ↦ hu'_pos s hs.1
    have hu'_bd : ∃ M' ≥ 0, ∀ y, ∀ s ∈ Set.Icc 0 T, coshWeight β_m y * u' y s ≤ M' := by
      refine ⟨C', hC'_nn, fun y s hs ↦ ?_⟩
      calc coshWeight β_m y * u' y s
            ≤ Real.exp (β_m * |y|) * (C' * Real.exp (-β' * |y|)) :=
            mul_le_mul (coshWeight_le_exp_abs hβm.le y) (htail' s hs y)
              (hu'_nn y s hs.1) (Real.exp_nonneg _)
        _ = C' * (Real.exp (β_m * |y|) * Real.exp (-β' * |y|)) := by ring
        _ = C' * Real.exp ((β_m - β') * |y|) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ C' * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr (min_le_right _ _)) (abs_nonneg y))) hC'_nn
        _ = C' := mul_one _
    have hu_bd : ∃ M_u ≥ 0, ∀ y, ∀ s ∈ Set.Icc 0 T, coshWeight β_m y * u y s ≤ M_u := by
      refine ⟨M_k, hMk_nn, fun y s hs ↦ ?_⟩
      have hcw_le : coshWeight β_m y ≤ coshWeight β₀ y := by
        simp only [coshWeight_apply]
        have hident : (Real.exp (β₀ * y) + Real.exp (-(β₀ * y))) -
            (Real.exp (β_m * y) + Real.exp (-(β_m * y))) =
            (Real.exp (β₀ * y) - Real.exp (β_m * y)) *
              (1 - Real.exp (-((β₀ + β_m) * y))) := by
          have he1 : Real.exp (β₀ * y) * Real.exp (-((β₀ + β_m) * y)) =
              Real.exp (-(β_m * y)) := by
            rw [← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (β_m * y) * Real.exp (-((β₀ + β_m) * y)) =
              Real.exp (-(β₀ * y)) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination he1 - he2
        have hdiff_nn : 0 ≤ (Real.exp (β₀ * y) + Real.exp (-(β₀ * y))) -
            (Real.exp (β_m * y) + Real.exp (-(β_m * y))) := by
          rw [hident]
          rcases le_total 0 y with hy | hy
          · have h1 : 0 ≤ Real.exp (β₀ * y) - Real.exp (β_m * y) :=
              sub_nonneg.mpr (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_right (min_le_left _ _) hy))
            have h2 : 0 ≤ 1 - Real.exp (-((β₀ + β_m) * y)) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
            exact mul_nonneg h1 h2
          · have h1 : Real.exp (β₀ * y) - Real.exp (β_m * y) ≤ 0 :=
              sub_nonpos.mpr (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonpos_right (min_le_left _ _) hy))
            have h2 : 1 - Real.exp (-((β₀ + β_m) * y)) ≤ 0 :=
              sub_nonpos.mpr (Real.one_le_exp (by nlinarith))
            exact mul_nonneg_of_nonpos_of_nonpos h1 h2
        linarith
      rw [hu_eq_k k y s (hsub hs)]
      exact (mul_le_mul_of_nonneg_right hcw_le ((huSeq k).1 y s (hsub hs))).trans
        (hMk y s (hsub hs))
    have hu_pos : ∃ ρ_u > 0, ∀ s ∈ Set.Icc 0 T, ρ_u ≤ ∫ y, u y s := by
      refine ⟨ρ_k, hρ_k, fun s hs ↦ ?_⟩
      have heq : (fun y ↦ u y s) = (fun y ↦ uSeq k y s) :=
        funext fun y ↦ hu_eq_k k y s (hsub hs)
      rw [heq]; exact hP_k s (hsub hs)
    have huniq := duhamel_solution_unique_on_Icc hT hε hβm
      (hr_cont.mono fun _ h ↦ h.1) (fun s hs ↦ hr_nn s hs.1) hμ
      (fun y s hs ↦ hu'_nn y s hs.1) hu'_bd
      ⟨ρ', hρ', hP'_min⟩
      (fun s hs ↦ hu'_cx s hs.1)
      (hu'_cu.mono (Set.prod_mono_right fun _ h ↦ h.1))
      (fun y s hs ↦ hu'_d y s hs.1)
      (fun y s hs ↦ by rw [hu_eq_k k y s (hsub hs)]; exact (huSeq k).1 y s (hsub hs)) hu_bd
      hu_pos
      (fun s hs ↦ by
        have heq : (fun y ↦ u y s) = (fun y ↦ uSeq k y s) :=
          funext fun y ↦ hu_eq_k k y s (hsub hs)
        rw [heq]; exact (huSeq k).2.2.2.1 s (hsub hs))
      (((huSeq k).2.2.2.2.1.mono (Set.prod_mono_right hsub)).congr
        fun p hp ↦ by
          change u p.1 p.2 = uSeq k p.1 p.2
          exact hu_eq_k k p.1 p.2 (hsub hp.2))
      (fun y s hs ↦ by
        have hs_ico : s ∈ Set.Ico 0 ((k : ℝ) + 1) :=
          ⟨hs.1, hs.2.trans (Nat.lt_floor_add_one T)⟩
        have hs_icc : s ∈ Set.Icc 0 ((k : ℝ) + 1) := ⟨hs.1, hs_ico.2.le⟩
        have hd_k := (huSeq k).2.2.2.2.2.2.1 y s hs_ico
        have hfun_eq : (fun z ↦ u z s) = (fun z ↦ uSeq k z s) :=
          funext fun z ↦ hu_eq_k k z s hs_icc
        rw [hfun_eq]
        have hd_u : HasDerivWithinAt (fun τ ↦ u y τ)
            ((r s * infinitesimalOp ε (fun z ↦ uSeq k z s) y -
              μ (fun z ↦ uSeq k z s) y s * uSeq k y s) / ε ^ 2) (Set.Ici 0) s :=
          hd_k.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem
              (Filter.inter_mem self_mem_nhdsWithin
                (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hs_ico.2)))
              fun τ hτ ↦ hu_eq_k k y τ ⟨hτ.1, hτ.2.le⟩)
            (hu_eq_k k y s hs_icc)
        simpa only [hu_eq_k k y s hs_icc] using hd_u)
      (fun y ↦ by
        rw [hu'_0 y, hu_eq_k 0 y 0 ⟨le_rfl, by norm_num⟩]
        exact ((huSeq 0).2.2.2.2.2.1 y).symm)
    exact huniq x t ⟨ht, by linarith⟩

/-! ### 3. Global Well-Posedness for Single-Species and Predator-Prey Models -/

private lemma isDampingRate_singleSpecies {κ : ℝ} {mTilde : ℝ → ℝ → ℝ}
    (hκ : 0 ≤ κ)
    (hm_cont : ContinuousOn (Function.uncurry mTilde) (Set.univ ×ˢ Set.Ici 0))
    (hm_nn : ∀ x, ∀ t ≥ 0, 0 ≤ mTilde x t)
    (hm_bdd : ∀ T ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, mTilde x t ≤ M) :
    IsDampingRate (fun u x t ↦ mTilde x t + κ * ∫ y, u y) where
  nonneg {u} hu hu_nn x t ht :=
    add_nonneg (hm_nn x t ht) (mul_nonneg hκ (integral_nonneg hu_nn))
  bdd T hT B hB := by
    obtain ⟨M_m, hMm_nn, hMm⟩ := hm_bdd T hT
    refine ⟨M_m + κ * B, by positivity, fun t ht x u _ _ hu_B ↦ ?_⟩
    exact add_le_add (hMm t ht x) (mul_le_mul_of_nonneg_left hu_B hκ)
  lip T _ := by
    refine ⟨κ, hκ, fun t _ x u₁ u₂ hu₁ hu₂ _ _ ↦ ?_⟩
    have hdiff : (mTilde x t + κ * ∫ y, u₁ y) - (mTilde x t + κ * ∫ y, u₂ y) =
        κ * ∫ y, (u₁ y - u₂ y) := by
      rw [show (mTilde x t + κ * ∫ y, u₁ y) - (mTilde x t + κ * ∫ y, u₂ y) =
        κ * ((∫ y, u₁ y) - (∫ y, u₂ y)) by ring, ← integral_sub hu₁ hu₂]
    rw [hdiff, abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hκ
  cont {T γ R_w} hT hγ hR w := by
    have hm_c : Continuous (fun p : ℝ × Set.Icc 0 T ↦ mTilde p.1 p.2.1) :=
      hm_cont.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun p ↦ ⟨Set.mem_univ p.1, p.2.2.1⟩
    have hint_c : Continuous (fun s : Set.Icc 0 T ↦ ∫ y, uClamped γ R_w (w s) y) := by
      refine MeasureTheory.continuous_of_dominated
        (fun s ↦ (continuous_uClamped γ R_w (w s)).aestronglyMeasurable)
        (fun s ↦ Eventually.of_forall fun y ↦ ?_)
        ((integrable_inv_coshWeight hγ).const_mul R_w)
        (Eventually.of_forall fun y ↦ ?_)
      · rw [Real.norm_of_nonneg (uClamped_nonneg γ R_w (w s) y), uClamped_apply, mul_comm]
        exact mul_le_mul_of_nonneg_right (clampR_le hR _)
          (inv_nonneg.mpr (coshWeight_pos γ y).le)
      · have hev : Continuous (fun s : Set.Icc 0 T ↦ w s y) :=
          (continuous_eval_bcf w.continuous).comp (continuous_const.prodMk continuous_id)
        simp_rw [uClamped_apply]
        exact continuous_const.mul ((continuous_clampR R_w).comp hev)
    exact hm_c.add (continuous_const.mul (hint_c.comp continuous_snd))

/-- Global classical existence of a nonnegative, positive-mass, exponentially-decaying
solution `n` to the single-species trait-structured integro-differential equation. -/
theorem exists_isSingleSpeciesSolution_of_bounded_mortality
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ}
    (hε : 0 < ε) (hκ : 0 ≤ κ)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nn : ∀ t ≥ 0, 0 ≤ r t)
    (hm_cont : ContinuousOn (Function.uncurry mTilde) (Set.univ ×ˢ Set.Ici 0))
    (hm_nn : ∀ x, ∀ t ≥ 0, 0 ≤ mTilde x t)
    (hm_bdd : ∀ T ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, mTilde x t ≤ M)
    (hn₀_cont : Continuous n₀) (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_pos : 0 < ∫ x, n₀ x)
    (hn₀_decay : ∃ β₀ > 0, ∃ C₀ ≥ 0, ∀ x, n₀ x ≤ C₀ * Real.exp (-β₀ * |x|)) :
    ∃ n : ℝ → ℝ → ℝ, IsSingleSpeciesSolution ε κ r mTilde n₀ n := by
  obtain ⟨β₀, hβ₀, C₀, hC₀, hdecay⟩ := hn₀_decay
  obtain ⟨n, hnn, hpos, hcx, hcu, h0, htail, hderiv, _⟩ :=
    exists_unique_global_duhamel hε hβ₀ hC₀ hr_cont hr_nn
      (isDampingRate_singleSpecies hκ hm_cont hm_nn hm_bdd)
      hn₀_cont hn₀_nn hn₀_pos hdecay
  refine ⟨n, ?_⟩
  rw [isSingleSpeciesSolution_iff]
  simp_rw [← popSize_apply] at hpos hderiv
  exact ⟨hε, hnn, hpos, hcx, hcu, h0, ⟨β₀, hβ₀, htail⟩, hderiv⟩

/-- Global uniqueness of classical solutions to the single-species trait-structured
integro-differential equation under locally-in-time bounded nonnegative continuous mortality. -/
theorem isSingleSpeciesSolution_unique_of_bounded_mortality
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n₁ n₂ : ℝ → ℝ → ℝ}
    (hκ : 0 ≤ κ)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nn : ∀ t ≥ 0, 0 ≤ r t)
    (hm_cont : ContinuousOn (Function.uncurry mTilde) (Set.univ ×ˢ Set.Ici 0))
    (hm_nn : ∀ x, ∀ t ≥ 0, 0 ≤ mTilde x t)
    (hm_bdd : ∀ T ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, mTilde x t ≤ M)
    (hn₀_cont : Continuous n₀) (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_pos : 0 < ∫ x, n₀ x)
    (hn₀_decay : ∃ β₀ > 0, ∃ C₀ ≥ 0, ∀ x, n₀ x ≤ C₀ * Real.exp (-β₀ * |x|))
    (hsol₁ : IsSingleSpeciesSolution ε κ r mTilde n₀ n₁)
    (hsol₂ : IsSingleSpeciesSolution ε κ r mTilde n₀ n₂) :
    ∀ x, ∀ t ≥ 0, n₁ x t = n₂ x t := by
  rcases isSingleSpeciesSolution_iff.mp hsol₁ with
    ⟨hε, hnn₁, hpos₁, hcx₁, hcu₁, h0₁, htail₁, hd₁⟩
  rcases isSingleSpeciesSolution_iff.mp hsol₂ with
    ⟨_, hnn₂, hpos₂, hcx₂, hcu₂, h0₂, htail₂, hd₂⟩
  simp_rw [popSize_apply] at hpos₁ hpos₂ hd₁ hd₂
  obtain ⟨β₀, hβ₀, C₀, hC₀, hdecay⟩ := hn₀_decay
  obtain ⟨n, _, _, _, _, _, _, _, huniq⟩ :=
    exists_unique_global_duhamel hε hβ₀ hC₀ hr_cont hr_nn
      (isDampingRate_singleSpecies hκ hm_cont hm_nn hm_bdd)
      hn₀_cont hn₀_nn hn₀_pos hdecay
  intro x t ht
  exact (huniq n₁ hnn₁ hpos₁ hcx₁ hcu₁ h0₁ htail₁ hd₁ x t ht).trans
    (huniq n₂ hnn₂ hpos₂ hcx₂ hcu₂ h0₂ htail₂ hd₂ x t ht).symm

private noncomputable def predatorPreyDampingOp (f δ : ℝ → ℝ) (κ₁ h : ℝ)
    (u : ℝ → ℝ) (x _ : ℝ) : ℝ :=
  f x * (∫ y, u y * f y) / (1 + h * (∫ y, u y * f y)) ^ 2 + (κ₁ - δ x) * ∫ y, u y

private lemma isDampingRate_predatorPrey {κ₁ h : ℝ} {f δ : ℝ → ℝ}
    (hh : 0 ≤ h)
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_bdd : ∃ M_f ≥ 0, ∀ x, f x ≤ M_f)
    (hδ_cont : Continuous δ)
    (hκδ_nn : ∀ x, δ x ≤ κ₁) (hκδ_bdd : ∃ M_d ≥ 0, ∀ x, κ₁ - δ x ≤ M_d) :
    IsDampingRate (predatorPreyDampingOp f δ κ₁ h) := by
  obtain ⟨M_f, hMf_nn, hMf⟩ := hf_bdd
  obtain ⟨M_d, hMd_nn, hMd⟩ := hκδ_bdd
  have hint_uf : ∀ {u : ℝ → ℝ}, Integrable u → Integrable (fun y ↦ u y * f y) := by
    intro u hu
    refine (hu.norm.const_mul M_f).mono'
      (hu.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hf_nn y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hMf y) (norm_nonneg (u y))
  refine
    { nonneg := fun {u} hu hu_nn x t _ ↦ ?_
      bdd := fun T _ B hB ↦ ?_
      lip := fun T _ ↦ ?_
      cont := fun {T γ R_w} hT hγ hR w ↦ ?_ }
  · have hA_nn : 0 ≤ ∫ y, u y * f y :=
      integral_nonneg fun y ↦ mul_nonneg (hu_nn y) (hf_nn y)
    exact add_nonneg (div_nonneg (mul_nonneg (hf_nn x) hA_nn) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr (hκδ_nn x)) (integral_nonneg hu_nn))
  · refine ⟨(M_f ^ 2 + M_d) * B, by positivity, fun t _ x u hu hu_nn hu_B ↦ ?_⟩
    have hA_nn : 0 ≤ ∫ y, u y * f y :=
      integral_nonneg fun y ↦ mul_nonneg (hu_nn y) (hf_nn y)
    have hA_le : ∫ y, u y * f y ≤ M_f * B := by
      calc ∫ y, u y * f y ≤ ∫ y, M_f * u y :=
            integral_mono (hint_uf hu) (hu.const_mul M_f) fun y ↦ by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMf y) (hu_nn y)
        _ = M_f * ∫ y, u y := integral_const_mul M_f u
        _ ≤ M_f * B := mul_le_mul_of_nonneg_left hu_B hMf_nn
    have hden_ge : 1 ≤ (1 + h * (∫ y, u y * f y)) ^ 2 := by nlinarith [mul_nonneg hh hA_nn]
    have ht1 : f x * (∫ y, u y * f y) / (1 + h * (∫ y, u y * f y)) ^ 2 ≤ M_f ^ 2 * B := by
      calc f x * (∫ y, u y * f y) / (1 + h * (∫ y, u y * f y)) ^ 2
            ≤ (M_f * (M_f * B)) / 1 :=
            div_le_div₀ (by positivity) (mul_le_mul (hMf x) hA_le hA_nn hMf_nn)
              zero_lt_one hden_ge
        _ = M_f ^ 2 * B := by ring
    have ht2 : (κ₁ - δ x) * ∫ y, u y ≤ M_d * B :=
      mul_le_mul (hMd x) hu_B (integral_nonneg hu_nn) hMd_nn
    dsimp only [predatorPreyDampingOp]
    linarith
  · refine ⟨M_f ^ 2 + M_d, by positivity, fun t _ x u₁ u₂ hu₁ hu₂ hu₁_nn hu₂_nn ↦ ?_⟩
    set A₁ : ℝ := ∫ y, u₁ y * f y
    set A₂ : ℝ := ∫ y, u₂ y * f y
    have hA₁_nn : 0 ≤ A₁ := integral_nonneg fun y ↦ mul_nonneg (hu₁_nn y) (hf_nn y)
    have hA₂_nn : 0 ≤ A₂ := integral_nonneg fun y ↦ mul_nonneg (hu₂_nn y) (hf_nn y)
    set d₁ : ℝ := 1 + h * A₁
    set d₂ : ℝ := 1 + h * A₂
    have hd₁_pos : 0 < d₁ := by dsimp [d₁]; linarith [mul_nonneg hh hA₁_nn]
    have hd₂_pos : 0 < d₂ := by dsimp [d₂]; linarith [mul_nonneg hh hA₂_nn]
    have hrat : |A₁ / d₁ ^ 2 - A₂ / d₂ ^ 2| ≤ |A₁ - A₂| := by
      have heq : A₁ / d₁ ^ 2 - A₂ / d₂ ^ 2 =
          (A₁ - A₂) * (1 - h ^ 2 * A₁ * A₂) / (d₁ ^ 2 * d₂ ^ 2) := by
        dsimp [d₁, d₂]; field_simp [hd₁_pos.ne', hd₂_pos.ne']; ring
      rw [heq, abs_div, abs_mul,
        abs_of_pos (mul_pos (sq_pos_of_pos hd₁_pos) (sq_pos_of_pos hd₂_pos))]
      have hmid : |1 - h ^ 2 * A₁ * A₂| ≤ d₁ ^ 2 * d₂ ^ 2 := by
        rw [abs_le]
        have h1 : 1 + h * A₁ ≤ d₁ ^ 2 := by dsimp [d₁]; nlinarith [mul_nonneg hh hA₁_nn]
        have h2 : 1 + h * A₂ ≤ d₂ ^ 2 := by dsimp [d₂]; nlinarith [mul_nonneg hh hA₂_nn]
        have h3 : (1 + h * A₁) * (1 + h * A₂) ≤ d₁ ^ 2 * d₂ ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 : 1 + h ^ 2 * A₁ * A₂ ≤ (1 + h * A₁) * (1 + h * A₂) := by
          nlinarith [mul_nonneg hh hA₁_nn, mul_nonneg hh hA₂_nn]
        have hprod_ge : 1 + h ^ 2 * A₁ * A₂ ≤ d₁ ^ 2 * d₂ ^ 2 := h4.trans h3
        constructor <;> nlinarith [mul_nonneg (sq_nonneg h) (mul_nonneg hA₁_nn hA₂_nn)]
      calc |A₁ - A₂| * |1 - h ^ 2 * A₁ * A₂| / (d₁ ^ 2 * d₂ ^ 2)
            ≤ |A₁ - A₂| * (d₁ ^ 2 * d₂ ^ 2) / (d₁ ^ 2 * d₂ ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (abs_nonneg _))
              (by positivity)
        _ = |A₁ - A₂| :=
            mul_div_cancel_right₀ _ (mul_pos (sq_pos_of_pos hd₁_pos) (sq_pos_of_pos hd₂_pos)).ne'
    have hA_diff : |A₁ - A₂| ≤ M_f * ∫ y, |u₁ y - u₂ y| := by
      dsimp [A₁, A₂]
      rw [← integral_sub (hint_uf hu₁) (hint_uf hu₂)]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ y, |u₁ y * f y - u₂ y * f y|
            ≤ ∫ y, M_f * |u₁ y - u₂ y| := by
              refine integral_mono ((hint_uf hu₁).sub (hint_uf hu₂)).abs
                ((hu₁.sub hu₂).abs.const_mul M_f) fun y ↦ ?_
              rw [← sub_mul, abs_mul, abs_of_nonneg (hf_nn y), mul_comm]
              exact mul_le_mul_of_nonneg_right (hMf y) (abs_nonneg _)
        _ = M_f * ∫ y, |u₁ y - u₂ y| := integral_const_mul M_f _
    have ht1 : |f x * (A₁ / d₁ ^ 2) - f x * (A₂ / d₂ ^ 2)| ≤ M_f ^ 2 * ∫ y, |u₁ y - u₂ y| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hf_nn x)]
      calc f x * |A₁ / d₁ ^ 2 - A₂ / d₂ ^ 2| ≤ M_f * (M_f * ∫ y, |u₁ y - u₂ y|) :=
            mul_le_mul (hMf x) (hrat.trans hA_diff) (abs_nonneg _) hMf_nn
        _ = M_f ^ 2 * ∫ y, |u₁ y - u₂ y| := by ring
    have ht2 : |(κ₁ - δ x) * (∫ y, u₁ y) - (κ₁ - δ x) * (∫ y, u₂ y)| ≤
        M_d * ∫ y, |u₁ y - u₂ y| := by
      rw [← mul_sub (κ₁ - δ x), abs_mul, abs_of_nonneg (sub_nonneg.mpr (hκδ_nn x)),
        ← integral_sub hu₁ hu₂]
      exact mul_le_mul (hMd x) abs_integral_le_integral_abs (abs_nonneg _) hMd_nn
    dsimp only [predatorPreyDampingOp]
    have hrew : (f x * A₁ / d₁ ^ 2 + (κ₁ - δ x) * (∫ y, u₁ y)) -
        (f x * A₂ / d₂ ^ 2 + (κ₁ - δ x) * (∫ y, u₂ y)) =
        (f x * (A₁ / d₁ ^ 2) - f x * (A₂ / d₂ ^ 2)) +
          ((κ₁ - δ x) * (∫ y, u₁ y) - (κ₁ - δ x) * (∫ y, u₂ y)) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (by linarith)
  · have hA_c : Continuous (fun s : Set.Icc 0 T ↦ ∫ y, uClamped γ R_w (w s) y * f y) := by
      refine MeasureTheory.continuous_of_dominated
        (fun s ↦ ((continuous_uClamped γ R_w (w s)).mul hf_cont).aestronglyMeasurable)
        (fun s ↦ Eventually.of_forall fun y ↦ ?_)
        ((integrable_inv_coshWeight hγ).const_mul (R_w * M_f))
        (Eventually.of_forall fun y ↦ ?_)
      · rw [Real.norm_of_nonneg (mul_nonneg (uClamped_nonneg γ R_w (w s) y) (hf_nn y)),
          uClamped_apply]
        calc (coshWeight γ y)⁻¹ * clampR R_w (w s y) * f y
              ≤ (coshWeight γ y)⁻¹ * R_w * M_f :=
              mul_le_mul (mul_le_mul_of_nonneg_left (clampR_le hR _)
                (inv_nonneg.mpr (coshWeight_pos γ y).le)) (hMf y) (hf_nn y)
                (mul_nonneg (inv_nonneg.mpr (coshWeight_pos γ y).le) hR)
          _ = R_w * M_f * (coshWeight γ y)⁻¹ := by ring
      · have hev : Continuous (fun s : Set.Icc 0 T ↦ w s y) :=
          (continuous_eval_bcf w.continuous).comp (continuous_const.prodMk continuous_id)
        simp_rw [uClamped_apply]
        exact (continuous_const.mul ((continuous_clampR R_w).comp hev)).mul continuous_const
    have hint_c : Continuous (fun s : Set.Icc 0 T ↦ ∫ y, uClamped γ R_w (w s) y) := by
      refine MeasureTheory.continuous_of_dominated
        (fun s ↦ (continuous_uClamped γ R_w (w s)).aestronglyMeasurable)
        (fun s ↦ Eventually.of_forall fun y ↦ ?_)
        ((integrable_inv_coshWeight hγ).const_mul R_w)
        (Eventually.of_forall fun y ↦ ?_)
      · rw [Real.norm_of_nonneg (uClamped_nonneg γ R_w (w s) y), uClamped_apply, mul_comm]
        exact mul_le_mul_of_nonneg_right (clampR_le hR _)
          (inv_nonneg.mpr (coshWeight_pos γ y).le)
      · have hev : Continuous (fun s : Set.Icc 0 T ↦ w s y) :=
          (continuous_eval_bcf w.continuous).comp (continuous_const.prodMk continuous_id)
        simp_rw [uClamped_apply]
        exact continuous_const.mul ((continuous_clampR R_w).comp hev)
    have hf_c : Continuous (fun p : ℝ × Set.Icc 0 T ↦ f p.1) := hf_cont.comp continuous_fst
    have hκδ_c : Continuous (fun p : ℝ × Set.Icc 0 T ↦ κ₁ - δ p.1) :=
      continuous_const.sub (hδ_cont.comp continuous_fst)
    have hden_ne : ∀ p : ℝ × Set.Icc 0 T,
        (1 + h * ∫ y, uClamped γ R_w (w p.2) y * f y) ^ 2 ≠ 0 := by
      intro p
      have hA_nn : 0 ≤ ∫ y, uClamped γ R_w (w p.2) y * f y :=
        integral_nonneg fun y ↦ mul_nonneg (uClamped_nonneg γ R_w (w p.2) y) (hf_nn y)
      positivity
    exact ((hf_c.mul (hA_c.comp continuous_snd)).div
      ((continuous_const.add (continuous_const.mul (hA_c.comp continuous_snd))).pow 2)
      hden_ne).add (hκδ_c.mul (hint_c.comp continuous_snd))

private lemma predatorPreyDampingOp_eq {f δ : ℝ → ℝ} {κ₁ h : ℝ} {n : ℝ → ℝ → ℝ} {x t : ℝ}
    (hpos : 0 < popSize n t) :
    predatorPreyDampingOp f δ κ₁ h (fun y ↦ n y t) x t =
      predatorPreyMortality f δ h n x t + κ₁ * popSize n t := by
  have hρ_ne : popSize n t ≠ 0 := hpos.ne'
  have havg : traitAverage f (traitDist n) t = (∫ y, n y t * f y) / popSize n t := by
    rw [traitAverage_apply]
    simp_rw [traitDist_apply, div_eq_mul_inv, mul_right_comm _ (popSize n t)⁻¹,
      integral_mul_const]
  rw [predatorPreyDampingOp, predatorPreyMortality_apply, predationFactor_apply, havg,
    ← popSize_apply]
  set P : ℝ := popSize n t
  set A : ℝ := ∫ y, n y t * f y
  have hcancel : h * (A / P) * P = h * A := by field_simp [hρ_ne]
  rw [hcancel]
  field_simp [hρ_ne]
  ring

/-- Global classical existence of a nonnegative, positive-mass, exponentially-decaying
solution `n` to the reduced trait-structured predator-prey evolution equation. -/
theorem exists_isPredatorPreySolution_of_bounded_rates
    {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ}
    (hε : 0 < ε) (hr₁ : 0 ≤ r₁) (hh : 0 ≤ h)
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_bdd : ∃ M_f ≥ 0, ∀ x, f x ≤ M_f)
    (hδ_cont : Continuous δ)
    (hκδ_nn : ∀ x, δ x ≤ κ₁) (hκδ_bdd : ∃ M_d ≥ 0, ∀ x, κ₁ - δ x ≤ M_d)
    (hn₀_cont : Continuous n₀) (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_pos : 0 < ∫ x, n₀ x)
    (hn₀_decay : ∃ β₀ > 0, ∃ C₀ ≥ 0, ∀ x, n₀ x ≤ C₀ * Real.exp (-β₀ * |x|)) :
    ∃ n : ℝ → ℝ → ℝ, IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n := by
  obtain ⟨β₀, hβ₀, C₀, hC₀, hdecay⟩ := hn₀_decay
  obtain ⟨n, hnn, hpos, hcx, hcu, h0, htail, hderiv, _⟩ :=
    exists_unique_global_duhamel hε hβ₀ hC₀ continuousOn_const (fun _ _ ↦ hr₁)
      (isDampingRate_predatorPrey hh hf_cont hf_nn hf_bdd hδ_cont hκδ_nn hκδ_bdd)
      hn₀_cont hn₀_nn hn₀_pos hdecay
  refine ⟨n, ?_⟩
  rw [isPredatorPreySolution_iff]
  have hpos' : ∀ t ≥ 0, 0 < popSize n t := by
    intro t ht; rw [popSize_apply]; exact hpos t ht
  refine ⟨hε, hnn, hpos', hcx, hcu, h0, ⟨β₀, hβ₀, htail⟩, fun x t ht ↦ ?_⟩
  refine (hderiv x t ht).congr_deriv ?_
  rw [predatorPreyDampingOp_eq (hpos' t ht)]

/-- Global uniqueness of classical solutions to the reduced trait-structured predator-prey
evolution equation under bounded nonnegative continuous trait rates `f` and `κ₁ - δ`. -/
theorem isPredatorPreySolution_unique_of_bounded_rates
    {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n₁ n₂ : ℝ → ℝ → ℝ}
    (hr₁ : 0 ≤ r₁) (hh : 0 ≤ h)
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_bdd : ∃ M_f ≥ 0, ∀ x, f x ≤ M_f)
    (hδ_cont : Continuous δ)
    (hκδ_nn : ∀ x, δ x ≤ κ₁) (hκδ_bdd : ∃ M_d ≥ 0, ∀ x, κ₁ - δ x ≤ M_d)
    (hn₀_cont : Continuous n₀) (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_pos : 0 < ∫ x, n₀ x)
    (hn₀_decay : ∃ β₀ > 0, ∃ C₀ ≥ 0, ∀ x, n₀ x ≤ C₀ * Real.exp (-β₀ * |x|))
    (hsol₁ : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n₁)
    (hsol₂ : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n₂) :
    ∀ x, ∀ t ≥ 0, n₁ x t = n₂ x t := by
  rcases isPredatorPreySolution_iff.mp hsol₁ with
    ⟨hε, hnn₁, hpos₁, hcx₁, hcu₁, h0₁, htail₁, hd₁⟩
  rcases isPredatorPreySolution_iff.mp hsol₂ with
    ⟨_, hnn₂, hpos₂, hcx₂, hcu₂, h0₂, htail₂, hd₂⟩
  obtain ⟨β₀, hβ₀, C₀, hC₀, hdecay⟩ := hn₀_decay
  obtain ⟨n, _, _, _, _, _, _, _, huniq⟩ :=
    exists_unique_global_duhamel hε hβ₀ hC₀ continuousOn_const (fun _ _ ↦ hr₁)
      (isDampingRate_predatorPrey hh hf_cont hf_nn hf_bdd hδ_cont hκδ_nn hκδ_bdd)
      hn₀_cont hn₀_nn hn₀_pos hdecay
  have hd₁' : ∀ x, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ n₁ x s)
      ((r₁ * infinitesimalOp ε (fun y ↦ n₁ y t) x -
        predatorPreyDampingOp f δ κ₁ h (fun y ↦ n₁ y t) x t * n₁ x t) / ε ^ 2)
      (Set.Ici 0) t := fun x t ht ↦ by
    refine (hd₁ x t ht).congr_deriv ?_
    rw [predatorPreyDampingOp_eq (hpos₁ t ht)]
  have hd₂' : ∀ x, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ n₂ x s)
      ((r₁ * infinitesimalOp ε (fun y ↦ n₂ y t) x -
        predatorPreyDampingOp f δ κ₁ h (fun y ↦ n₂ y t) x t * n₂ x t) / ε ^ 2)
      (Set.Ici 0) t := fun x t ht ↦ by
    refine (hd₂ x t ht).congr_deriv ?_
    rw [predatorPreyDampingOp_eq (hpos₂ t ht)]
  simp_rw [popSize_apply] at hpos₁ hpos₂
  intro x t ht
  exact (huniq n₁ hnn₁ hpos₁ hcx₁ hcu₁ h0₁ htail₁ hd₁' x t ht).trans
    (huniq n₂ hnn₂ hpos₂ hcx₂ hcu₂ h0₂ htail₂ hd₂' x t ht).symm

end Papers.arxiv_2501_07379
