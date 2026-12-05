module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561v2, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.DeterministicLyapunov
public import Papers.arxiv_2509_19561.DeterministicVelocity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Papers.arxiv_2509_19561.AuxLemmas
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pathwise Convergence Analysis for IGAHD with Separated Previous-Iterate Errors

Pathwise deterministic convergence analysis for the Inertial Gradient Algorithm with Hessian
Driven Damping (IGAHD) when the previous-iterate gradient perturbation `MxPrev k` is decoupled
from `Mx (k - 1)` (as arises pathwise along stochastic trajectories of `alg:hdds` in
`thm:conv_it`) and Hessian-driven damping satisfies `0 ≤ β k < 2 * √(s k)` (allowing
`β k = η * √(s k) / 2` for all `η ∈ (0, 1]`, including `η = 1`). Formalized over canonical
`Mathlib` and `TauCeti` carriers under standard Lean axioms.

## Main declarations

* `IsPathwiseIGAHD`, `IsPathwiseIGAHD.toIsInexactIGAHD`, `IsInexactIGAHD.toIsPathwiseIGAHD`,
  `beta_bounds_of_eta`: pathwise IGAHD recurrence and bidirectional bridges with `IsInexactIGAHD`.
* `DetSepErrorSummable`, `DetErrorSummable.toDetSepErrorSummable`: separated error summability.
* `pathwise_lyapVec_norm_bdd`, `pathwise_obj_rate_O`, `pathwise_obj_rate_O_of_eta`,
  `pathwise_grad_x_sq_summable`, `pathwise_grad_y_sq_summable_repaired`,
  `pathwise_grad_sq_summable_of_step_bddBelow`, `pathwise_obj_weighted_summable`,
  `pathwise_obj_weighted_summable_of_eta`: Lyapunov bounds, `O(1 / (s k * k ^ 2))` rates,
  gradient square-summability, and supercritical weighted suboptimality summability.
* `pathwise_vel_norm_bdd_of_eta`, `pathwise_vel_sq_summable_of_eta`,
  `pathwise_iterates_norm_bdd_of_eta`, `pathwise_anchor_norm_tendsto`,
  `pathwise_iterates_tendsto_weak`, `pathwise_inexact_igahd_convergence`: velocity bounds,
  anchored distance convergence, Opial weak convergence, and bundled convergence theorem.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Set Topology
open scoped InnerProductSpace

/-! ### Pathwise IGAHD Recurrence and Separated Error Summability -/

section PathwiseDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Pathwise Inexact Inertial Gradient Algorithm with Hessian Driven Damping recurrence with
independent previous-iterate gradient perturbation `MxPrev k` and damping range
`0 ≤ β k < 2 * √(s k)`. -/
def IsPathwiseIGAHD (gradf : H → H) (x y Mx MxPrev My : ℕ → H) (s β : ℕ → ℝ) (α L : ℝ) : Prop :=
  3 ≤ α ∧ x 1 = x 0 ∧ (∀ k, 0 < s k ∧ s k * L ≤ 1) ∧ (∀ k, s (k + 1) ≤ s k) ∧
    (∀ k, 0 ≤ β k ∧ β k < 2 * √(s k)) ∧
    (∀ k ≥ 1, y k = x k + alphaCoeff α k • (x k - x (k - 1)) -
      (β k * √(s k)) • (gradf (x k) + Mx k) +
      (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) • (gradf (x (k - 1)) + MxPrev k)) ∧
    (∀ k ≥ 1, x (k + 1) = y k - s k • (gradf (y k) + My k))

/-- Defining condition for `IsPathwiseIGAHD`. -/
theorem isPathwiseIGAHD_def (gradf : H → H) (x y Mx MxPrev My : ℕ → H) (s β : ℕ → ℝ) (α L : ℝ) :
    IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L = (3 ≤ α ∧ x 1 = x 0 ∧
      (∀ k, 0 < s k ∧ s k * L ≤ 1) ∧ (∀ k, s (k + 1) ≤ s k) ∧
      (∀ k, 0 ≤ β k ∧ β k < 2 * √(s k)) ∧
      (∀ k ≥ 1, y k = x k + alphaCoeff α k • (x k - x (k - 1)) -
        (β k * √(s k)) • (gradf (x k) + Mx k) +
        (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) • (gradf (x (k - 1)) + MxPrev k)) ∧
      (∀ k ≥ 1, x (k + 1) = y k - s k • (gradf (y k) + My k))) := by rfl

/-- Characterization of `IsPathwiseIGAHD`. -/
@[simp, grind =]
theorem isPathwiseIGAHD_iff {gradf : H → H} {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α L : ℝ} :
    IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L ↔ 3 ≤ α ∧ x 1 = x 0 ∧
      (∀ k, 0 < s k ∧ s k * L ≤ 1) ∧ (∀ k, s (k + 1) ≤ s k) ∧
      (∀ k, 0 ≤ β k ∧ β k < 2 * √(s k)) ∧
      (∀ k ≥ 1, y k = x k + alphaCoeff α k • (x k - x (k - 1)) -
        (β k * √(s k)) • (gradf (x k) + Mx k) +
        (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) • (gradf (x (k - 1)) + MxPrev k)) ∧
      (∀ k ≥ 1, x (k + 1) = y k - s k • (gradf (y k) + My k)) := by exact Iff.rfl

namespace IsPathwiseIGAHD
variable {gradf : H → H} {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α L : ℝ}

/-- Viscous damping parameter satisfies `3 ≤ α`. -/
theorem alpha_ge_three (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) : 3 ≤ α := h.1
/-- Viscous damping parameter satisfies `1 < α`. -/
theorem alpha_gt_one (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) : 1 < α := by
  linarith [h.alpha_ge_three]
/-- Initialization condition `x 1 = x 0`. -/
theorem x_one_eq_x_zero (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) : x 1 = x 0 := h.2.1
/-- Step-sizes are strictly positive at every iteration. -/
theorem step_pos (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) (k : ℕ) :
    0 < s k := (h.2.2.1 k).1
/-- Step-sizes are nonnegative at every iteration. -/
theorem step_nonneg (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) (k : ℕ) :
    0 ≤ s k := (h.step_pos k).le
/-- Step-sizes satisfy `s k * L ≤ 1` at every iteration. -/
theorem step_mul_L_le_one (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) (k : ℕ) :
    s k * L ≤ 1 := (h.2.2.1 k).2
/-- Step-sizes satisfy `s (k + 1) ≤ s k` at every iteration. -/
theorem step_succ_le (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) (k : ℕ) :
    s (k + 1) ≤ s k := h.2.2.2.1 k
/-- Step-size sequence `s` is antitone on `ℕ`. -/
theorem step_antitone (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) :
    Antitone s := antitone_nat_of_succ_le h.2.2.2.1
/-- Hessian damping parameters `β k` are nonnegative. -/
theorem beta_nonneg (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) (k : ℕ) :
    0 ≤ β k := (h.2.2.2.2.1 k).1
/-- Hessian damping parameters satisfy `β k < 2 * √(s k)`. -/
theorem beta_lt (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) (k : ℕ) :
    β k < 2 * √(s k) := (h.2.2.2.2.1 k).2
/-- Extrapolated `y`-update formula for all `k ≥ 1`. -/
theorem y_step (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) {k : ℕ} (hk : 1 ≤ k) :
    y k = x k + alphaCoeff α k • (x k - x (k - 1)) -
      (β k * √(s k)) • (gradf (x k) + Mx k) +
      (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) •
        (gradf (x (k - 1)) + MxPrev k) := h.2.2.2.2.2.1 k hk
/-- Gradient-descent `x`-update formula for all `k ≥ 1`. -/
theorem x_step (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) = y k - s k • (gradf (y k) + My k) := h.2.2.2.2.2.2 k hk

/-- A pathwise IGAHD trajectory with coupled previous errors `MxPrev k = Mx (k - 1)` satisfies
`IsInexactIGAHD`. -/
theorem toIsInexactIGAHD (h : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (hprev : ∀ k, MxPrev k = Mx (k - 1)) : IsInexactIGAHD gradf x y Mx My s β α L :=
  isInexactIGAHD_iff.2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun k hk ↦ by simpa [hprev k] using h.y_step hk, h.2.2.2.2.2.2⟩

end IsPathwiseIGAHD

/-- Every `IsInexactIGAHD` trajectory is an `IsPathwiseIGAHD` trajectory with
`MxPrev k = Mx (k - 1)`. -/
theorem IsInexactIGAHD.toIsPathwiseIGAHD {gradf : H → H} {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α L : ℝ} (h : IsInexactIGAHD gradf x y Mx My s β α L) :
    IsPathwiseIGAHD gradf x y Mx (fun k ↦ Mx (k - 1)) My s β α L := by
  rcases isInexactIGAHD_iff.1 h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Proportional Hessian-driven damping `β k = η * √(s k) / 2` with `0 < η ≤ 1` satisfies the
pathwise damping bounds `0 ≤ β k < 2 * √(s k)` for every positive step-size `s k > 0`. -/
theorem beta_bounds_of_eta {s β : ℕ → ℝ} {η : ℝ} (hs : ∀ k, 0 < s k)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2) (k : ℕ) :
    0 ≤ β k ∧ β k < 2 * √(s k) := by
  have hsqrt : 0 < √(s k) := Real.sqrt_pos.2 (hs k)
  rw [hβ k]
  exact ⟨by have := hη.1; positivity, by nlinarith [hη.2]⟩

end PathwiseDefs

section SepErrorSummability

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Deterministic weighted error summability condition for separated gradient perturbations
`Mx`, `MxPrev`, and `My`. -/
def DetSepErrorSummable (s : ℕ → ℝ) (Mx MxPrev My : ℕ → H) : Prop :=
  Summable (fun k ↦ s k * (k : ℝ) * ‖Mx k‖) ∧
    Summable (fun k ↦ s (k - 1) * (k : ℝ) * ‖MxPrev k‖) ∧
    Summable (fun k ↦ s k * (k : ℝ) * ‖My k‖)

/-- Defining condition for `DetSepErrorSummable`. -/
theorem detSepErrorSummable_def (s : ℕ → ℝ) (Mx MxPrev My : ℕ → H) :
    DetSepErrorSummable s Mx MxPrev My =
      (Summable (fun k ↦ s k * (k : ℝ) * ‖Mx k‖) ∧
        Summable (fun k ↦ s (k - 1) * (k : ℝ) * ‖MxPrev k‖) ∧
        Summable (fun k ↦ s k * (k : ℝ) * ‖My k‖)) := by rfl
/-- Characterization of `DetSepErrorSummable`. -/
@[simp, grind =]
theorem detSepErrorSummable_iff {s : ℕ → ℝ} {Mx MxPrev My : ℕ → H} :
    DetSepErrorSummable s Mx MxPrev My ↔
      Summable (fun k ↦ s k * (k : ℝ) * ‖Mx k‖) ∧
        Summable (fun k ↦ s (k - 1) * (k : ℝ) * ‖MxPrev k‖) ∧
        Summable (fun k ↦ s k * (k : ℝ) * ‖My k‖) := by exact Iff.rfl
/-- Weighted summability of `Mx` extracted from `DetSepErrorSummable`. -/
theorem DetSepErrorSummable.summable_Mx {s : ℕ → ℝ} {Mx MxPrev My : ℕ → H}
    (h : DetSepErrorSummable s Mx MxPrev My) : Summable (fun k ↦ s k * (k : ℝ) * ‖Mx k‖) := h.1
/-- Weighted summability of `MxPrev` extracted from `DetSepErrorSummable`. -/
theorem DetSepErrorSummable.summable_MxPrev {s : ℕ → ℝ} {Mx MxPrev My : ℕ → H}
    (h : DetSepErrorSummable s Mx MxPrev My) :
    Summable (fun k ↦ s (k - 1) * (k : ℝ) * ‖MxPrev k‖) := h.2.1
/-- Weighted summability of `My` extracted from `DetSepErrorSummable`. -/
theorem DetSepErrorSummable.summable_My {s : ℕ → ℝ} {Mx MxPrev My : ℕ → H}
    (h : DetSepErrorSummable s Mx MxPrev My) : Summable (fun k ↦ s k * (k : ℝ) * ‖My k‖) := h.2.2

/-- Coupled error summability `DetErrorSummable s Mx My` implies `DetSepErrorSummable` with
`MxPrev k = Mx (k - 1)` whenever step-sizes are nonnegative. -/
theorem DetErrorSummable.toDetSepErrorSummable {s : ℕ → ℝ} {Mx My : ℕ → H}
    (hs : ∀ k, 0 ≤ s k) (h : DetErrorSummable s Mx My) :
    DetSepErrorSummable s Mx (fun k ↦ Mx (k - 1)) My := by
  refine ⟨h.summable_Mx, ?_, h.summable_My⟩
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (mul_nonneg (hs (j + 1)) (Nat.cast_nonneg _)) (norm_nonneg _))
    (fun j ↦ ?_) (((summable_nat_add_iff 1).2 h.summable_Mx).mul_left 2)
  have hle : ((j + 2 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : j + 2 ≤ 2 * (j + 1))
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (hs (j + 1))) (norm_nonneg (Mx (j + 1)))
  change s (j + 1) * ((j + 2 : ℕ) : ℝ) * ‖Mx (j + 1)‖ ≤
    2 * (s (j + 1) * ((j + 1 : ℕ) : ℝ) * ‖Mx (j + 1)‖)
  linarith

end SepErrorSummability

/-! ### Pathwise Lyapunov Boundedness, Objective Rates, and Gradient Summability -/

section PathwiseRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma pathwise_beta_mul_sqrt_le {gradf : H → H} {x y Mx MxPrev My : ℕ → H}
    {s β : ℕ → ℝ} {α L : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) (j : ℕ) :
    β j * √(s j) ≤ 2 * s j := by
  have hsj := halg.step_pos j
  have hsq : 2 * √(s j) * √(s j) = 2 * s j := by rw [mul_assoc, ← sq, Real.sq_sqrt hsj.le]
  linarith [mul_le_mul_of_nonneg_right (halg.beta_lt j).le (Real.sqrt_nonneg (s j))]

private lemma timeScale_le_div {α : ℝ} (hα : 1 < α) (k : ℕ) :
    timeScale α k ≤ (k : ℝ) / (α - 1) := by
  have hd : 0 < α - 1 := sub_pos.2 hα
  cases k with
  | zero => simp
  | succ m =>
    rw [timeScale_succ]
    exact div_le_div_of_nonneg_right (by push_cast; linarith) hd.le

private lemma gronwall_of_half_sq_le_sum {k₀ : ℕ} {a b c : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (ha : ∀ k ≥ k₀, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k)
    (hb_sum : Summable b) (hc_sum : Summable c)
    (hstep : ∀ k ≥ k₀, (1 / 2 : ℝ) * a k ^ 2 ≤
      c₀ + ∑ j ∈ Finset.Ico k₀ k, (b j * a (j + 1) + c j * a j)) :
    ∃ U ≥ 0, ∀ k ≥ k₀, a k ≤ U := by
  let γ : ℕ → ℝ := fun i ↦ (if i = k₀ then 0 else 2 * b (i - 1)) + 2 * c i
  have hγ_nn : ∀ i ≥ k₀, 0 ≤ γ i := fun i _ ↦ by
    dsimp only [γ]; split_ifs <;> linarith [hb (i - 1), hc i]
  have hγ_sum : Summable (fun i ↦ γ (i + k₀)) := by
    have hshift : Summable (fun i : ℕ ↦ if i + k₀ = k₀ then 0 else 2 * b (i + k₀ - 1)) := by
      rw [← summable_nat_add_iff 1]
      refine (((summable_nat_add_iff k₀).2 hb_sum).mul_left 2).congr fun i ↦ ?_
      rw [ite_eq_right_iff.2 fun h ↦ by omega, Nat.add_right_comm i 1 k₀, Nat.add_sub_cancel]
    exact hshift.add (((summable_nat_add_iff k₀).2 hc_sum).mul_left 2)
  have htail := discrete_gronwall_quadratic_from (a := a) (Real.sqrt_nonneg (2 * c₀))
    ha hγ_nn hγ_sum fun k hk ↦ by
      have hb_shift : 2 * ∑ j ∈ Finset.Ico k₀ k, b j * a (j + 1) =
          ∑ i ∈ Finset.Icc k₀ k, (if i = k₀ then 0 else 2 * b (i - 1)) * a i := by
        rcases hk.eq_or_lt with rfl | hlt
        · simp
        · rw [show Finset.Icc k₀ k = insert k₀ (Finset.Ioc k₀ k) by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
            Finset.sum_insert (by simp : k₀ ∉ Finset.Ioc k₀ k),
            ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), zero_mul, zero_add, Finset.mul_sum]
          refine Finset.sum_bij (fun j _ ↦ j + 1)
            (fun j hj ↦ Finset.mem_Ioc.2 ⟨by have := (Finset.mem_Ico.1 hj).1; omega,
              (Finset.mem_Ico.1 hj).2⟩) (fun _ _ _ _ h ↦ by omega)
            (fun i hi ↦ ⟨i - 1, Finset.mem_Ico.2 ⟨Nat.le_pred_of_lt (Finset.mem_Ioc.1 hi).1,
              by have := (Finset.mem_Ioc.1 hi).2; omega⟩,
              by have := (Finset.mem_Ioc.1 hi).1; omega⟩)
            (fun j hj ↦ by
              rw [ite_eq_right_iff.2 fun h ↦ by have := (Finset.mem_Ico.1 hj).1; omega,
                Nat.add_sub_cancel]; ring)
      have hc_sub : 2 * ∑ j ∈ Finset.Ico k₀ k, c j * a j ≤
          ∑ i ∈ Finset.Icc k₀ k, 2 * c i * a i := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ 2 * c i * a i)
          (fun j hj ↦ Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2.le⟩)
          (fun j hj _ ↦ mul_nonneg (mul_nonneg zero_le_two (hc j))
            (ha j (Finset.mem_Icc.1 hj).1))).trans'
          (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring))
      have hsum_gron : 2 * ∑ j ∈ Finset.Ico k₀ k, (b j * a (j + 1) + c j * a j) ≤
          ∑ i ∈ Finset.Icc k₀ k, γ i * a i := by
        rw [Finset.sum_add_distrib, mul_add]
        have hrhs : ∑ i ∈ Finset.Icc k₀ k, γ i * a i =
            ∑ i ∈ Finset.Icc k₀ k, (if i = k₀ then 0 else 2 * b (i - 1)) * a i +
              ∑ i ∈ Finset.Icc k₀ k, 2 * c i * a i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [γ]; ring
        linarith
      linarith [hstep k hk, Real.sq_sqrt (by positivity : 0 ≤ 2 * c₀)]
  exact ⟨√(2 * c₀) + ∑' i, γ (i + k₀),
    add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun i ↦ hγ_nn _ (Nat.le_add_left k₀ i)), htail⟩

private lemma pathwise_uncond_lyap_dissip {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) {xStar : H}
    (hxStar : xStar ∈ argminSet f) (herr : DetSepErrorSummable s Mx MxPrev My) :
    (∃ B ≥ 0, ∀ k, ‖detLyapVec gradf x s β α xStar k‖ ≤ B) ∧
      (∃ C ≥ 0, ∀ k, detPartialEnergy f gradf x s β α xStar k ≤ C) ∧
      Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) ∧
      (3 < α → Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k) - f xStar))) := by
  have hα : 1 < α := halg.alpha_gt_one
  have hd : 0 < α - 1 := sub_pos.2 hα
  let k₀ : ℕ := max (lyapStartIndex α) (Nat.ceil (20 * (α - 1)) + 1)
  have hk₀_pos : 1 ≤ k₀ := (one_le_lyapStartIndex α).trans (le_max_left _ _)
  have ht20_of_ge : ∀ k ≥ k₀, 20 ≤ timeScale α (k + 1) := fun k hk ↦ by
    have hceil : Nat.ceil (20 * (α - 1)) ≤ k :=
      le_trans (Nat.le_succ _) ((le_max_right _ _).trans hk)
    rw [timeScale_succ, le_div_iff₀ hd]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  let u : ℕ → H := fun k ↦
    (β k * √(s k) * timeScale α (k + 1)) • Mx k -
      (β (k - 1) * √(s (k - 1)) * timeScale α k) • MxPrev k
  let my : ℕ → H := fun k ↦ (s k * timeScale α (k + 1)) • My k
  have hMx_le : ∀ k : ℕ, ‖(β k * √(s k) * timeScale α (k + 1)) • Mx k‖ ≤
      (2 / (α - 1)) * (s k * (k : ℝ) * ‖Mx k‖) := fun k ↦ by
    have hβ0 := halg.beta_nonneg k
    have ht_nn := timeScale_nonneg hα (k + 1)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), timeScale_succ]
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pathwise_beta_mul_sqrt_le halg k)
        (div_nonneg (Nat.cast_nonneg k) hd.le)) (norm_nonneg (Mx k))
    rwa [show 2 * s k * ((k : ℝ) / (α - 1)) * ‖Mx k‖ =
      2 / (α - 1) * (s k * (k : ℝ) * ‖Mx k‖) by field_simp [hd.ne']] at hle
  have hMxPrev_le : ∀ k : ℕ, ‖(β (k - 1) * √(s (k - 1)) * timeScale α k) • MxPrev k‖ ≤
      (2 / (α - 1)) * (s (k - 1) * (k : ℝ) * ‖MxPrev k‖) := fun k ↦ by
    have hβ0 := halg.beta_nonneg (k - 1)
    have ht_nn := timeScale_nonneg hα k
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul (pathwise_beta_mul_sqrt_le halg (k - 1)) (timeScale_le_div hα k) ht_nn
      (mul_nonneg zero_le_two (halg.step_nonneg (k - 1)))
    have hle := mul_le_mul_of_nonneg_right h1 (norm_nonneg (MxPrev k))
    rwa [show 2 * s (k - 1) * ((k : ℝ) / (α - 1)) * ‖MxPrev k‖ =
      2 / (α - 1) * (s (k - 1) * (k : ℝ) * ‖MxPrev k‖) by field_simp [hd.ne']] at hle
  have hu_sum : Summable (fun k ↦ ‖u k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_le _ _).trans (add_le_add (hMx_le k) (hMxPrev_le k)))
      ((herr.summable_Mx.mul_left (2 / (α - 1))).add (herr.summable_MxPrev.mul_left (2 / (α - 1))))
  have hmy_sum : Summable (fun k ↦ ‖my k‖) :=
    (herr.summable_My.mul_left (1 / (α - 1))).congr fun k ↦ by
      dsimp only [my]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (halg.step_nonneg k)
        (timeScale_nonneg hα (k + 1))), timeScale_succ]
      ring
  let Etilde : ℕ → ℝ := fun k ↦ detPartialEnergy f gradf x s β α xStar k +
    2 * s k ^ 2 * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2
  let v : ℕ → H := detLyapVec gradf x s β α xStar
  let qm : ℕ → ℝ := fun k ↦ s k * timeScale α (k + 1) *
    (detQuadForm (s k) (β k) (timeScale α (k + 1)) (gradf (x k)) (gradf (y k)) +
      2 * s k * ‖gradf (x k)‖ ^ 2)
  have hqm_nn : ∀ k ≥ k₀, 0 ≤ qm k := fun k hk ↦
    uncondQuadMargin_nonneg (halg.step_nonneg k) (halg.beta_nonneg k) (halg.beta_lt k).le
      (by linarith [ht20_of_ge k hk]) (gradf (x k)) (gradf (y k))
  have hEtilde_nn : ∀ k, 0 ≤ Etilde k := fun k ↦
    add_nonneg (detPartialEnergy_nonneg hxStar (halg.step_nonneg k))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg (s k)))
        (timeScale_nonneg hα (k + 1))) (sq_nonneg ‖gradf (x k)‖))
  have hstep_uncond : ∀ k ≥ k₀,
      Etilde (k + 1) - Etilde k + ⟪my k, v (k + 1)⟫_ℝ + ⟪u k, v k⟫_ℝ ≤
        s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
            (f (x k) - f xStar) -
          qm k - (s k ^ 2 / 20) * timeScale α (k + 1) ^ 2 * ‖gradf (x (k + 1))‖ ^ 2 +
          (1 / 2 : ℝ) * ‖u k‖ ^ 2 + (1 / 2 : ℝ) * ‖my k‖ ^ 2 := fun k hk ↦ by
    have hk1 : 1 ≤ k := hk₀_pos.trans hk
    have hraw := oneStep_lyap_ineq_uncond hprob.convexOn hprob.hasLipschitzGrad hxStar hα hk1
      (halg.step_nonneg k) (halg.step_mul_L_le_one k) (halg.step_nonneg (k + 1))
      (halg.step_succ_le k) (halg.beta_nonneg k) (halg.beta_lt k).le (ht20_of_ge k hk)
      (halg.y_step hk1) (halg.x_step hk1)
    dsimp only [Etilde, v, u, my, qm] at hraw ⊢
    simpa only [detPartialEnergy_apply, stepLyapEnergy_apply, detLyapVec_apply,
      stepLyapVec_apply, Nat.add_sub_cancel] using hraw
  have hu_sq := summable_sq_of_nonneg_of_summable (fun _ ↦ norm_nonneg _) hu_sum
  have hmy_sq := summable_sq_of_nonneg_of_summable (fun _ ↦ norm_nonneg _) hmy_sum
  let r₀ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖u k‖ ^ 2 + (1 / 2 : ℝ) * ‖my k‖ ^ 2
  have hr₀_nn : ∀ k, 0 ≤ r₀ k := fun k ↦ by dsimp only [r₀]; positivity
  have hr₀_sum : Summable r₀ := (hu_sq.mul_left (1 / 2)).add (hmy_sq.mul_left (1 / 2))
  have htel : ∀ k ≥ k₀, Etilde k ≤ Etilde k₀ + ∑' j, r₀ j +
      ∑ j ∈ Finset.Ico k₀ k, (‖my j‖ * ‖v (j + 1)‖ + ‖u j‖ * ‖v j‖) := fun k hk ↦ by
    have hsum := Finset.sum_le_sum (s := Finset.Ico k₀ k)
      (f := fun j ↦ Etilde (j + 1) - Etilde j)
      (g := fun j ↦ (‖my j‖ * ‖v (j + 1)‖ + ‖u j‖ * ‖v j‖) + r₀ j)
      fun j hj ↦ by
        have hj_ge : k₀ ≤ j := (Finset.mem_Ico.1 hj).1
        have hobj := lyap_obj_coeff_nonpos halg.alpha_ge_three hxStar
          (hk₀_pos.trans hj_ge) (halg.step_nonneg j) (x j)
        have hcs1 : -⟪my j, v (j + 1)⟫_ℝ ≤ ‖my j‖ * ‖v (j + 1)‖ :=
          neg_le.2 (neg_le_of_abs_le (abs_real_inner_le_norm (my j) (v (j + 1))))
        have hcs2 : -⟪u j, v j⟫_ℝ ≤ ‖u j‖ * ‖v j‖ :=
          neg_le.2 (neg_le_of_abs_le (abs_real_inner_le_norm (u j) (v j)))
        have hgrad_nn : 0 ≤ (s j ^ 2 / 20) * timeScale α (j + 1) ^ 2 * ‖gradf (x (j + 1))‖ ^ 2 := by
          positivity
        dsimp only [r₀]; linarith [hstep_uncond j hj_ge, hqm_nn j hj_ge]
    rw [show ∑ j ∈ Finset.Ico k₀ k, (Etilde (j + 1) - Etilde j) = Etilde k - Etilde k₀ by
      rw [Finset.sum_Ico_eq_sub _ hk, Finset.sum_range_sub Etilde k,
        Finset.sum_range_sub Etilde k₀]; ring, Finset.sum_add_distrib] at hsum
    linarith [hr₀_sum.sum_le_tsum (Finset.Ico k₀ k) fun j _ ↦ hr₀_nn j]
  obtain ⟨B₀, hB₀_nn, hv_tail⟩ := gronwall_of_half_sq_le_sum
    (c₀ := Etilde k₀ + ∑' j, r₀ j) (a := fun k ↦ ‖v k‖) (b := fun k ↦ ‖my k‖) (c := fun k ↦ ‖u k‖)
    (add_nonneg (hEtilde_nn k₀) (tsum_nonneg hr₀_nn)) (fun _ _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hmy_sum hu_sum fun k hk ↦ by
      have hv_le : (1 / 2 : ℝ) * ‖v k‖ ^ 2 ≤ Etilde k := by
        dsimp only [Etilde, v]; rw [detPartialEnergy_apply]
        have h1 := mul_nonneg (mul_nonneg (halg.step_nonneg k) (sq_nonneg (timeScale α k)))
          (sub_nonneg_of_mem_argminSet hxStar (x k))
        have h2 := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg (s k)))
          (timeScale_nonneg hα (k + 1))) (sq_nonneg ‖gradf (x k)‖)
        linarith
      linarith [htel k hk]
  let B : ℝ := max B₀ (∑ j ∈ Finset.range k₀, ‖v j‖)
  have hB_nn : 0 ≤ B := hB₀_nn.trans (le_max_left _ _)
  have hv_bdd : ∀ k, ‖v k‖ ≤ B := fun k ↦ by
    by_cases hk : k₀ ≤ k
    · exact (hv_tail k hk).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j))
        (Finset.mem_range.2 (not_le.1 hk))).trans (le_max_right _ _)
  have hEtilde_bddBelow : BddBelow (Set.range fun j ↦ Etilde (j + k₀)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact hEtilde_nn (j + k₀)⟩
  let d_obj : ℕ → ℝ := fun k ↦
    -(s k * (timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2) *
      (f (x k) - f xStar))
  have hd_nn : ∀ k ≥ k₀, 0 ≤ d_obj k := fun k hk ↦ by
    have hobj := lyap_obj_coeff_nonpos halg.alpha_ge_three hxStar (hk₀_pos.trans hk)
      (halg.step_nonneg k) (x k)
    dsimp only [d_obj]; linarith
  let g_grad : ℕ → ℝ := fun k ↦ (s k ^ 2 / 20) * timeScale α (k + 1) ^ 2 * ‖gradf (x (k + 1))‖ ^ 2
  have hg_nn : ∀ k, 0 ≤ g_grad k := fun k ↦ by dsimp only [g_grad]; positivity
  let r : ℕ → ℝ := fun k ↦ r₀ k + ‖my k‖ * B + ‖u k‖ * B
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ add_nonneg (add_nonneg (hr₀_nn k)
    (mul_nonneg (norm_nonneg _) hB_nn)) (mul_nonneg (norm_nonneg _) hB_nn)
  have hr_sum : Summable r := (hr₀_sum.add (hmy_sum.mul_right B)).add (hu_sum.mul_right B)
  obtain ⟨hb_shift, hEtilde_lim⟩ := summable_and_tendsto_of_sub_add_le_from
    (a := Etilde) (b := fun k ↦ d_obj k + (qm k + g_grad k)) (β := r)
    hEtilde_bddBelow (fun k hk ↦ add_nonneg (hd_nn k hk) (add_nonneg (hqm_nn k hk) (hg_nn k)))
    (fun k _ ↦ hr_nn k) ((summable_nat_add_iff k₀).2 hr_sum) fun k hk ↦ by
      have h1 : -⟪my k, v (k + 1)⟫_ℝ ≤ ‖my k‖ * B :=
        (neg_le.2 (neg_le_of_abs_le (abs_real_inner_le_norm (my k) (v (k + 1))))).trans
          (mul_le_mul_of_nonneg_left (hv_bdd (k + 1)) (norm_nonneg _))
      have h2 : -⟪u k, v k⟫_ℝ ≤ ‖u k‖ * B :=
        (neg_le.2 (neg_le_of_abs_le (abs_real_inner_le_norm (u k) (v k)))).trans
          (mul_le_mul_of_nonneg_left (hv_bdd k) (norm_nonneg _))
      dsimp only [d_obj, g_grad, r, r₀]; linarith [hstep_uncond k hk]
  have hd_sum : Summable (fun n ↦ d_obj (n + k₀)) := Summable.of_nonneg_of_le
    (fun n ↦ hd_nn _ (Nat.le_add_left k₀ n))
    (fun n ↦ le_add_of_nonneg_right (add_nonneg (hqm_nn _ (Nat.le_add_left k₀ n)) (hg_nn _)))
    hb_shift
  have hqm_sum : Summable (fun n ↦ qm (n + k₀)) := Summable.of_nonneg_of_le
    (fun n ↦ hqm_nn _ (Nat.le_add_left k₀ n)) (fun n ↦ le_trans (le_add_of_nonneg_right (hg_nn _))
      (le_add_of_nonneg_left (hd_nn _ (Nat.le_add_left k₀ n)))) hb_shift
  have hg_sum : Summable (fun n ↦ g_grad (n + k₀)) := Summable.of_nonneg_of_le
    (fun n ↦ hg_nn _) (fun n ↦ le_trans (le_add_of_nonneg_left (hqm_nn _ (Nat.le_add_left k₀ n)))
      (le_add_of_nonneg_left (hd_nn _ (Nat.le_add_left k₀ n)))) hb_shift
  have hx_grad_sum : Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) := by
    have hg_all : Summable g_grad := (summable_nat_add_iff k₀).1 hg_sum
    have hsucc : Summable (fun k : ℕ ↦ s (k + 1) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 *
        ‖gradf (x (k + 1))‖ ^ 2) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
        (((summable_nat_add_iff 1).2 hg_all).mul_left (80 * (α - 1) ^ 2))
      let k : ℕ := j + 1
      have hs_sq : s (k + 1) ^ 2 ≤ s k ^ 2 :=
        pow_le_pow_left₀ (halg.step_nonneg (k + 1)) (halg.step_succ_le k) 2
      have hk_sq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
        nlinarith [mul_self_le_mul_self (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : k + 1 ≤ 2 * k) : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ))]
      have hprod : s (k + 1) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (s k ^ 2 * (k : ℝ) ^ 2) := by
        linarith [mul_le_mul hs_sq hk_sq (sq_nonneg _) (sq_nonneg _)]
      have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖gradf (x (k + 1))‖)
      dsimp only [g_grad]; rw [timeScale_succ]
      have heq : 80 * (α - 1) ^ 2 * ((s k ^ 2 / 20) * ((k : ℝ) / (α - 1)) ^ 2 *
          ‖gradf (x (k + 1))‖ ^ 2) = 4 * (s k ^ 2 * (k : ℝ) ^ 2) * ‖gradf (x (k + 1))‖ ^ 2 := by
        field_simp [hd.ne']; ring
      linarith
    exact (summable_nat_add_iff 1).1 hsucc
  have hy_grad_sum : Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) := by
    rw [← summable_nat_add_iff k₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hqm_sum.mul_left (4 * (α - 1) ^ 2)).add
        (((summable_nat_add_iff k₀).2 hx_grad_sum).mul_left 8))
    let k : ℕ := n + k₀
    have hk_ge : k₀ ≤ k := Nat.le_add_left k₀ n
    have hqf := detQuadForm_ge_quarter_sub_two_mul_sq (halg.step_nonneg k) (halg.beta_nonneg k)
      (halg.beta_lt k).le (by linarith [ht20_of_ge k hk_ge] : (2 : ℝ) ≤ timeScale α (k + 1))
      (gradf (x k)) (gradf (y k))
    have hlhs : s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2 =
        4 * (α - 1) ^ 2 * (s k * timeScale α (k + 1) *
          (1 / 4 * s k * timeScale α (k + 1) * ‖gradf (y k)‖ ^ 2)) := by
      rw [timeScale_succ]; field_simp [hd.ne']
    have hmul_raw := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hqf
        (mul_nonneg (halg.step_nonneg k) (timeScale_nonneg hα (k + 1))))
      (by positivity : 0 ≤ 4 * (α - 1) ^ 2)
    have hid : 4 * (α - 1) ^ 2 * (s k * timeScale α (k + 1) *
        (detQuadForm (s k) (β k) (timeScale α (k + 1)) (gradf (x k)) (gradf (y k)) +
          2 * s k * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2)) =
        4 * (α - 1) ^ 2 * qm k +
          8 * ((k : ℝ) - (α - 1)) * (s k ^ 2 * (k : ℝ) * ‖gradf (x k)‖ ^ 2) := by
      dsimp only [qm]; rw [timeScale_succ]; field_simp [hd.ne']; ring
    have h_extra : 8 * ((k : ℝ) - (α - 1)) * (s k ^ 2 * (k : ℝ) * ‖gradf (x k)‖ ^ 2) ≤
        8 * (s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hd] : (k : ℝ) - (α - 1) ≤ (k : ℝ)) (by norm_num : (0 : ℝ) ≤ 8))
        (by positivity : 0 ≤ s k ^ 2 * (k : ℝ) * ‖gradf (x k)‖ ^ 2)
      linarith only [hm, show 8 * (k : ℝ) * (s k ^ 2 * (k : ℝ) * ‖gradf (x k)‖ ^ 2) =
        8 * (s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) by ring]
    change s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2 ≤
      4 * (α - 1) ^ 2 * qm k + 8 * (s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2)
    linarith only [hlhs, hmul_raw, hid, h_extra]
  obtain ⟨_, hEtilde_tendsto⟩ := hEtilde_lim
  obtain ⟨Ctilde, hCtilde⟩ := hEtilde_tendsto.bddAbove_range
  have hpart_bdd : ∃ C ≥ 0, ∀ k, detPartialEnergy f gradf x s β α xStar k ≤ C :=
    ⟨Ctilde, (hEtilde_nn 0).trans (hCtilde ⟨0, rfl⟩), fun k ↦ by
      have := timeScale_nonneg hα (k + 1)
      have hnn : 0 ≤ 2 * s k ^ 2 * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2 := by positivity
      linarith [hCtilde ⟨k, rfl⟩, show Etilde k = detPartialEnergy f gradf x s β α xStar k +
        2 * s k ^ 2 * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2 from rfl]⟩
  refine ⟨⟨B, hB_nn, hv_bdd⟩, hpart_bdd, hx_grad_sum, hy_grad_sum, fun hα3 ↦ ?_⟩
  let cα : ℝ := (α - 3) / (α - 1) ^ 2
  have hcα_pos : 0 < cα := div_pos (sub_pos.2 hα3) (sq_pos_of_pos hd)
  rw [← summable_nat_add_iff k₀]
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (halg.step_nonneg _) (Nat.cast_nonneg _))
      (sub_nonneg_of_mem_argminSet hxStar _))
    (fun n ↦ ?_) (hd_sum.mul_left (1 / cα))
  have hlin := timeScale_sq_sub_ge_linear hα3 (hk₀_pos.trans (Nat.le_add_left k₀ n))
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by dsimp only [cα]; linarith only [hlin] :
      timeScale α (n + k₀ + 1) ^ 2 - timeScale α (n + k₀ + 1) -
        timeScale α (n + k₀) ^ 2 ≤ -(cα * ((n + k₀ : ℕ) : ℝ)))
      (halg.step_nonneg (n + k₀))) (sub_nonneg_of_mem_argminSet hxStar (x (n + k₀)))
  have hle_d : cα * (s (n + k₀) * ((n + k₀ : ℕ) : ℝ) * (f (x (n + k₀)) - f xStar)) ≤
      d_obj (n + k₀) := by
    dsimp only [d_obj]; linarith only [hmul, show s (n + k₀) * -(cα * ((n + k₀ : ℕ) : ℝ)) *
      (f (x (n + k₀)) - f xStar) =
      -(cα * (s (n + k₀) * ((n + k₀ : ℕ) : ℝ) * (f (x (n + k₀)) - f xStar))) by ring]
  exact (mul_le_mul_of_nonneg_left hle_d (div_nonneg zero_le_one hcα_pos.le)).trans_eq'
    (by field_simp [hcα_pos.ne'])

/-- Under `IsPathwiseIGAHD` and `DetSepErrorSummable`, both the Lyapunov momentum vector
`detLyapVec` and the partial Lyapunov energy `detPartialEnergy` are uniformly bounded. -/
theorem pathwise_lyapVec_norm_bdd {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L) {xStar : H}
    (hxStar : xStar ∈ argminSet f) (herr : DetSepErrorSummable s Mx MxPrev My) :
    (∃ B ≥ 0, ∀ k, ‖detLyapVec gradf x s β α xStar k‖ ≤ B) ∧
      (∃ C ≥ 0, ∀ k, detPartialEnergy f gradf x s β α xStar k ≤ C) := by
  obtain ⟨h1, h2, _, _, _⟩ := pathwise_uncond_lyap_dissip hprob halg hxStar herr
  exact ⟨h1, h2⟩

/-- Pathwise objective suboptimality decay `f (x k) - f xStar = O(1 / (s k * k ^ 2))` under
arbitrary Hessian-driven damping `0 ≤ β k < 2 * √(s k)`. -/
theorem pathwise_obj_rate_O {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    (∃ C ≥ 0, ∀ k ≥ 1, f (x k) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
      (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2)) := by
  obtain ⟨_, ⟨C₀, hC₀_nn, hE_bdd⟩⟩ := pathwise_lyapVec_norm_bdd hprob halg hxStar herr
  have hd_pos : 0 < α - 1 := sub_pos.2 halg.alpha_gt_one
  let C : ℝ := max (s 1 * (f (x 1) - f xStar)) (4 * (α - 1) ^ 2 * C₀)
  have hbound : ∀ k ≥ 1, f (x k) - f xStar ≤ C / (s k * (k : ℝ) ^ 2) := fun k hk ↦ by
    have hsk : 0 < s k := halg.step_pos k
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    rw [le_div_iff₀ (by positivity)]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.cast_one, one_pow, mul_one, mul_comm]; exact le_max_left _ _
    · have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hk2 : 2 ≤ k)
      have ht_ge : (k : ℝ) / (2 * (α - 1)) ≤ timeScale α k := by
        rw [timeScale_of_pos α hk, show (k : ℝ) / (2 * (α - 1)) = ((k : ℝ) / 2) / (α - 1) by
          field_simp [hd_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
      have ht_sq : (k : ℝ) ^ 2 / (4 * (α - 1) ^ 2) ≤ timeScale α k ^ 2 := by
        have hsq := mul_self_le_mul_self (by positivity) ht_ge
        rwa [show ((k : ℝ) / (2 * (α - 1))) * ((k : ℝ) / (2 * (α - 1))) =
          (k : ℝ) ^ 2 / (4 * (α - 1) ^ 2) by field_simp [hd_pos.ne']; ring, ← sq] at hsq
      have hEk := hE_bdd k; rw [detPartialEnergy_apply] at hEk
      have hsub_nn := sub_nonneg_of_mem_argminSet hxStar (x k)
      have hprod_le : s k * ((k : ℝ) ^ 2 / (4 * (α - 1) ^ 2)) * (f (x k) - f xStar) ≤ C₀ := by
        linarith [show 0 ≤ (1 / 2 : ℝ) * ‖detLyapVec gradf x s β α xStar k‖ ^ 2 by positivity,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_sq hsk.le) hsub_nn]
      have h3 := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ 4 * (α - 1) ^ 2)
      rw [show 4 * (α - 1) ^ 2 * (s k * ((k : ℝ) ^ 2 / (4 * (α - 1) ^ 2)) * (f (x k) - f xStar)) =
        (f (x k) - f xStar) * (s k * (k : ℝ) ^ 2) by field_simp [hd_pos.ne']] at h3
      exact h3.trans (le_max_right _ _)
  refine ⟨⟨C, (by positivity : 0 ≤ 4 * (α - 1) ^ 2 * C₀).trans (le_max_right _ _), hbound⟩,
    IsBigO.of_bound C (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)⟩
  have hsk := halg.step_nonneg k
  rw [Real.norm_of_nonneg (sub_nonneg_of_mem_argminSet hxStar (x k)),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (s k * (k : ℝ) ^ 2)), ← div_eq_mul_one_div]
  exact hbound k hk

/-- Specialization of `pathwise_obj_rate_O` to proportional Hessian-driven damping
`β k = η * √(s k) / 2` with `0 < η ≤ 1`. -/
theorem pathwise_obj_rate_O_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α η : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (_hη : 0 < η ∧ η ≤ 1) (_hβ : ∀ k, β k = η * √(s k) / 2) :
    (∃ C ≥ 0, ∀ k ≥ 1, f (x k) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
      (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2)) :=
  pathwise_obj_rate_O hprob halg herr hxStar

/-- Unconditional pathwise weighted square-summability `∑ k, s k ^ 2 * k ^ 2 * ‖gradf (x k)‖ ^ 2`
for arbitrary Hessian-driven damping `0 ≤ β k < 2 * √(s k)`. -/
theorem pathwise_grad_x_sq_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) :=
  (pathwise_uncond_lyap_dissip hprob halg hxStar herr).2.2.1

/-- Unconditional pathwise weighted square-summability `∑ k, s k ^ 2 * k ^ 2 * ‖gradf (y k)‖ ^ 2`
for arbitrary Hessian-driven damping `0 ≤ β k < 2 * √(s k)`. -/
theorem pathwise_grad_y_sq_summable_repaired {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) :=
  (pathwise_uncond_lyap_dissip hprob halg hxStar herr).2.2.2.1

/-- When step-sizes are bounded away from zero (`0 < ⨅ k, s k`), weighted gradient norms satisfy
`∑ k, s k * k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞`, `∑ k, k ^ 2 * ‖gradf (x k)‖ ^ 2 < ∞`, and
`∑ k, k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞`. -/
theorem pathwise_grad_sq_summable_of_step_bddBelow {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (h_inf : 0 < ⨅ k : ℕ, s k) :
    Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) := by
  let sMin : ℝ := ⨅ k : ℕ, s k
  have hs_ge : ∀ k, sMin ≤ s k := ciInf_le ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ halg.step_nonneg k⟩
  have hdiv (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsw : Summable (fun k ↦ s k * w k)) : Summable w :=
    Summable.of_nonneg_of_le hw (fun k ↦
      (le_mul_of_one_le_left (hw k) ((one_le_div h_inf).2 (hs_ge k))).trans_eq (by ring))
      (hsw.mul_left (1 / sMin))
  have hy1 : Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) := hdiv _
    (fun k ↦ mul_nonneg (mul_nonneg (halg.step_nonneg k) (sq_nonneg _)) (sq_nonneg _))
    ((pathwise_grad_y_sq_summable_repaired hprob halg herr hxStar).congr fun k ↦ by ring)
  have hx1 : Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) := hdiv _
    (fun k ↦ mul_nonneg (mul_nonneg (halg.step_nonneg k) (sq_nonneg _)) (sq_nonneg _))
    ((pathwise_grad_x_sq_summable hprob halg herr hxStar).congr fun k ↦ by ring)
  exact ⟨hy1,
    hdiv _ (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hx1.congr fun k ↦ by ring),
    hdiv _ (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hy1.congr fun k ↦ by ring)⟩

/-- For `3 < α`, the weighted suboptimality sequence `s k * k * (f (x k) - f xStar)` is summable
under `IsPathwiseIGAHD` and `DetSepErrorSummable`. -/
theorem pathwise_obj_weighted_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) :
    Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k) - f xStar)) :=
  (pathwise_uncond_lyap_dissip hprob halg hxStar herr).2.2.2.2 hα3

/-- Specialization of `pathwise_obj_weighted_summable` to proportional Hessian-driven damping
`β k = η * √(s k) / 2` with `0 < η ≤ 1`. -/
theorem pathwise_obj_weighted_summable_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α η : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (_hη : 0 < η ∧ η ≤ 1) (_hβ : ∀ k, β k = η * √(s k) / 2) :
    Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k) - f xStar)) :=
  pathwise_obj_weighted_summable hprob halg herr hxStar hα3

end PathwiseRates

/-! ### Constant-Step Velocity Bounds and Weighted Velocity Square-Summability -/

section PathwiseVelocity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma pathwise_const_step_grad_sq {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hs_const : ∀ k, s k = s₀) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  exact ⟨((pathwise_grad_x_sq_summable hprob halg herr hxStar).mul_left (1 / s₀ ^ 2)).congr
      fun k ↦ by rw [hs_const k]; field_simp [hs₀.ne'],
    ((pathwise_grad_y_sq_summable_repaired hprob halg herr hxStar).mul_left (1 / s₀ ^ 2)).congr
      fun k ↦ by rw [hs_const k]; field_simp [hs₀.ne']⟩

omit [InnerProductSpace ℝ H] in
private lemma pathwise_eta_q_grad_summable {gradf : H → H} {x Mx MxPrev : ℕ → H} {s₀ β₀ : ℝ}
    (hs₀ : 0 < s₀) (hx_grad_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2))
    (hMx_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖Mx k‖ ^ 2))
    (hMxPrev_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖MxPrev k‖ ^ 2)) :
    Summable (fun k : ℕ ↦ β₀ ^ 2 * ((k : ℝ) + 1) ^ 2 *
      (√s₀ * (‖gradf (x k) + Mx k‖ + ‖gradf (x (k - 1)) + MxPrev k‖)) ^ 2) := by
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (((((summable_nat_add_iff 2).2 hx_grad_sq).mul_left (16 * β₀ ^ 2 * s₀)).add
      (((summable_nat_add_iff 2).2 hMx_sq).mul_left (16 * β₀ ^ 2 * s₀))).add
      ((((summable_nat_add_iff 1).2 hx_grad_sq).mul_left (36 * β₀ ^ 2 * s₀)).add
        (((summable_nat_add_iff 2).2 hMxPrev_sq).mul_left (16 * β₀ ^ 2 * s₀))))
  let k : ℕ := j + 2
  have hk_sq : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (by dsimp only [k]; omega : k + 1 ≤ 2 * k) :
        (k : ℝ) + 1 ≤ 2 * (k : ℝ)) 2).trans_eq (by ring)
  have hk_prev_sq : ((k : ℝ) + 1) ^ 2 ≤ 9 * ((j + 1 : ℕ) : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (by dsimp only [k]; omega : k + 1 ≤ 3 * (j + 1)) :
        (k : ℝ) + 1 ≤ 3 * ((j + 1 : ℕ) : ℝ)) 2).trans_eq (by ring)
  have htri : ‖gradf (x k) + Mx k‖ + ‖gradf (x (j + 1)) + MxPrev k‖ ≤
      ‖gradf (x k)‖ + ‖Mx k‖ + (‖gradf (x (j + 1))‖ + ‖MxPrev k‖) :=
    add_le_add (norm_add_le _ _) (norm_add_le _ _)
  have h4 : (‖gradf (x k)‖ + ‖Mx k‖ + (‖gradf (x (j + 1))‖ + ‖MxPrev k‖)) ^ 2 ≤
      4 * (‖gradf (x k)‖ ^ 2 + ‖Mx k‖ ^ 2 + ‖gradf (x (j + 1))‖ ^ 2 + ‖MxPrev k‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖gradf (x k)‖ - ‖Mx k‖),
      sq_nonneg (‖gradf (x (j + 1))‖ - ‖MxPrev k‖),
      sq_nonneg (‖gradf (x k)‖ + ‖Mx k‖ - ‖gradf (x (j + 1))‖ - ‖MxPrev k‖)]
  have hg_le : (√s₀ * (‖gradf (x k) + Mx k‖ + ‖gradf (x (j + 1)) + MxPrev k‖)) ^ 2 ≤
      4 * s₀ * (‖gradf (x k)‖ ^ 2 + ‖Mx k‖ ^ 2 + ‖gradf (x (j + 1))‖ ^ 2 + ‖MxPrev k‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hs₀.le]
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) htri 2).trans h4)
      hs₀.le).trans_eq (by ring)
  have hstep1 : β₀ ^ 2 * ((k : ℝ) + 1) ^ 2 *
      (√s₀ * (‖gradf (x k) + Mx k‖ + ‖gradf (x (j + 1)) + MxPrev k‖)) ^ 2 ≤
      ((k : ℝ) + 1) ^ 2 * (4 * β₀ ^ 2 * s₀ * (‖gradf (x k)‖ ^ 2 + ‖Mx k‖ ^ 2 + ‖MxPrev k‖ ^ 2)) +
        ((k : ℝ) + 1) ^ 2 * (4 * β₀ ^ 2 * s₀ * ‖gradf (x (j + 1))‖ ^ 2) :=
    ((mul_le_mul_of_nonneg_left hg_le
      (mul_nonneg (sq_nonneg β₀) (sq_nonneg ((k : ℝ) + 1)))).trans_eq (by ring))
  have hmul1 : ((k : ℝ) + 1) ^ 2 *
      (4 * β₀ ^ 2 * s₀ * (‖gradf (x k)‖ ^ 2 + ‖Mx k‖ ^ 2 + ‖MxPrev k‖ ^ 2)) ≤
      4 * (k : ℝ) ^ 2 * (4 * β₀ ^ 2 * s₀ * (‖gradf (x k)‖ ^ 2 + ‖Mx k‖ ^ 2 + ‖MxPrev k‖ ^ 2)) :=
    mul_le_mul_of_nonneg_right hk_sq
      (by positivity : 0 ≤ 4 * β₀ ^ 2 * s₀ * (‖gradf (x k)‖ ^ 2 + ‖Mx k‖ ^ 2 + ‖MxPrev k‖ ^ 2))
  have hmul2 : ((k : ℝ) + 1) ^ 2 * (4 * β₀ ^ 2 * s₀ * ‖gradf (x (j + 1))‖ ^ 2) ≤
      9 * ((j + 1 : ℕ) : ℝ) ^ 2 * (4 * β₀ ^ 2 * s₀ * ‖gradf (x (j + 1))‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hk_prev_sq
      (by positivity : 0 ≤ 4 * β₀ ^ 2 * s₀ * ‖gradf (x (j + 1))‖ ^ 2)
  rw [show k - 1 = j + 1 from rfl]
  exact hstep1.trans ((add_le_add hmul1 hmul2).trans_eq (by ring))

private lemma pathwise_eta_vel_step {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ β₀ : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (hs_const : ∀ k, s k = s₀) (hβ_const : ∀ k, β k = β₀) (hs₀ : 0 < s₀) (hs₀L : s₀ * L ≤ 1)
    (hβ₀_nn : 0 ≤ β₀) (hα0 : 0 ≤ α) {xStar : H} {k : ℕ} (hk2 : 2 ≤ k)
    (hαk : α ≤ (k : ℝ)) (hd_coeff : (α - 1) * (k : ℝ) ≤ 2 * (α - 1) * (k : ℝ) - α ^ 2) :
    (k : ℝ) ^ 2 * (s₀ * (f (x (k + 1)) - f xStar) + (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2) +
        ((α - 1) / 2) * ((k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) ≤
      ((k : ℝ) - 1) ^ 2 * (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2) +
        ((2 * (k : ℝ) - 1) * (s₀ * (f (x k) - f xStar)) +
          β₀ ^ 2 * ((k : ℝ) + 1) ^ 2 *
            (√s₀ * (‖gradf (x k) + Mx k‖ + ‖gradf (x (k - 1)) + MxPrev k‖)) ^ 2) +
        (2 * β₀ * (k : ℝ) * (√s₀ * ‖Mx k - MxPrev k‖)) * (((k : ℝ) - 1) * ‖x k - x (k - 1)‖) +
        (s₀ * (k : ℝ) * ‖My k‖) * ((k : ℝ) * ‖x (k + 1) - x k‖) := by
  have hk1 : 1 ≤ k := by omega
  have hrec := oneStep_velocity_recursion hprob.convexOn hprob.hasLipschitzGrad hs₀ hs₀L hβ₀_nn
    hα0 hk1 hαk (xStar := xStar)
    (by simpa only [hs_const k, hs_const (k - 1), hβ_const k, hβ_const (k - 1)] using
      halg.y_step hk1)
    (by simpa only [hs_const k] using halg.x_step hk1)
  dsimp only at hrec
  have he_nn : 0 ≤ √s₀ * ‖Mx k - MxPrev k‖ := mul_nonneg (Real.sqrt_nonneg s₀) (norm_nonneg _)
  have hk_le : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith only [this]
  have ha_le : (β₀ * alphaCoeff α k * (k : ℝ) * (√s₀ * ‖Mx k - MxPrev k‖)) *
        ((k : ℝ) * ‖x k - x (k - 1)‖) ≤
      (2 * β₀ * (k : ℝ) * (√s₀ * ‖Mx k - MxPrev k‖)) * (((k : ℝ) - 1) * ‖x k - x (k - 1)‖) := by
    have h1 : β₀ * alphaCoeff α k * (k : ℝ) * (√s₀ * ‖Mx k - MxPrev k‖) ≤
        β₀ * (k : ℝ) * (√s₀ * ‖Mx k - MxPrev k‖) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (alphaCoeff_le_one hα0 k) hβ₀_nn)
        (mul_nonneg (Nat.cast_nonneg k) he_nn)
      simpa only [mul_one, mul_assoc] using hm
    have h2 : (k : ℝ) * ‖x k - x (k - 1)‖ ≤ 2 * (((k : ℝ) - 1) * ‖x k - x (k - 1)‖) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
    exact (mul_le_mul h1 h2 (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hβ₀_nn (Nat.cast_nonneg k)) he_nn)).trans_eq (by ring)
  have hdiss := mul_le_mul_of_nonneg_right hd_coeff
    (mul_nonneg one_half_pos.le (sq_nonneg ‖x k - x (k - 1)‖))
  rw [show (k : ℝ) ^ 2 * (s₀ * (f (x (k + 1)) - f xStar) +
      (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2) +
      ((α - 1) / 2) * ((k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) =
      (k : ℝ) ^ 2 * (s₀ * (f (x (k + 1)) - f xStar)) +
        (k : ℝ) ^ 2 * ((1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2) +
        (α - 1) * (k : ℝ) * ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2) by ring,
    show ((k : ℝ) - 1) ^ 2 * (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2) =
      ((k : ℝ) - 1) ^ 2 * (s₀ * (f (x k) - f xStar)) +
        ((k : ℝ) - 1) ^ 2 * ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2) by ring]
  linarith only [hrec, hdiss, ha_le]

private lemma pathwise_eta_vel_core {k₀ : ℕ} {α : ℝ} (hα3 : 3 < α)
    {W u q a b v : ℕ → ℝ} (hW_nn : ∀ k, 0 ≤ W k) (hu_nn : ∀ k ≥ k₀, 0 ≤ u k)
    (hq_nn : ∀ k ≥ k₀, 0 ≤ q k) (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (hv_nn : ∀ k, 0 ≤ v k) (ha_sum : Summable a) (hb_sum : Summable b)
    (hq_sum : Summable (fun n ↦ q (n + k₀))) (hu_le_W : ∀ k ≥ k₀, (1 / 2 : ℝ) * u k ^ 2 ≤ W k)
    (hkv_le_u : ∀ k ≥ k₀, (k : ℝ) * v k ≤ 2 * u k)
    (hstep : ∀ k ≥ k₀, W (k + 1) + ((α - 1) / 2) * ((k : ℝ) * v k ^ 2) ≤
      W k + q k + a k * u k + b k * u (k + 1)) :
    ((∃ M ≥ 0, ∀ k : ℕ, (k : ℝ) * v k ≤ M) ∧ BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * v k)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * v k ^ 2) := by
  have hd_pos : 0 < α - 1 := by linarith only [hα3]
  have htel : ∀ k ≥ k₀, W k ≤ W k₀ + ∑' n, q (n + k₀) +
      ∑ j ∈ Finset.Ico k₀ k, (b j * u (j + 1) + a j * u j) := fun k hk ↦ by
    have hsum := Finset.sum_le_sum (s := Finset.Ico k₀ k)
      (f := fun j ↦ W (j + 1) - W j) (g := fun j ↦ (b j * u (j + 1) + a j * u j) + q j)
      fun j hj ↦ by
        linarith only [hstep j (Finset.mem_Ico.1 hj).1,
          mul_nonneg (div_nonneg hd_pos.le zero_le_two)
            (mul_nonneg (Nat.cast_nonneg j) (sq_nonneg (v j)))]
    rw [show ∑ j ∈ Finset.Ico k₀ k, (W (j + 1) - W j) = W k - W k₀ by
      rw [Finset.sum_Ico_eq_sub _ hk, Finset.sum_range_sub W k,
        Finset.sum_range_sub W k₀]; ring, Finset.sum_add_distrib] at hsum
    have hq_le : ∑ j ∈ Finset.Ico k₀ k, q j ≤ ∑' n, q (n + k₀) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simpa only [add_comm k₀] using
        hq_sum.sum_le_tsum (Finset.range (k - k₀)) fun n _ ↦ hq_nn _ (Nat.le_add_left k₀ n)
    linarith only [hsum, hq_le]
  obtain ⟨U, hU_nn, hu_tail⟩ := gronwall_of_half_sq_le_sum
    (c₀ := W k₀ + ∑' n, q (n + k₀)) (a := u) (b := b) (c := a)
    (add_nonneg (hW_nn k₀) (tsum_nonneg fun n ↦ hq_nn _ (Nat.le_add_left k₀ n)))
    hu_nn hb_nn ha_nn hb_sum ha_sum fun k hk ↦ (hu_le_W k hk).trans (htel k hk)
  let M : ℝ := max (2 * U) (∑ j ∈ Finset.range k₀, (j : ℝ) * v j)
  have hvel_bdd : ∀ k : ℕ, (k : ℝ) * v k ≤ M := fun k ↦ by
    by_cases hk : k₀ ≤ k
    · exact ((hkv_le_u k hk).trans (mul_le_mul_of_nonneg_left (hu_tail k hk) zero_le_two)).trans
        (le_max_left _ _)
    · exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (hv_nn j))
        (Finset.mem_range.2 (not_le.1 hk))).trans (le_max_right _ _)
  obtain ⟨hd_shift, _⟩ := summable_and_tendsto_of_sub_add_le_from (a := W)
    (b := fun k ↦ ((α - 1) / 2) * ((k : ℝ) * v k ^ 2)) (β := fun k ↦ q k + a k * U + b k * U)
    ⟨0, by rintro _ ⟨j, rfl⟩; exact hW_nn (j + k₀)⟩
    (fun k _ ↦ mul_nonneg (div_nonneg hd_pos.le zero_le_two)
      (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (v k))))
    (fun k hk ↦ add_nonneg (add_nonneg (hq_nn k hk) (mul_nonneg (ha_nn k) hU_nn))
      (mul_nonneg (hb_nn k) hU_nn))
    ((hq_sum.add (((summable_nat_add_iff k₀).2 ha_sum).mul_right U)).add
      (((summable_nat_add_iff k₀).2 hb_sum).mul_right U))
    fun k hk ↦ by
      linarith only [hstep k hk, mul_le_mul_of_nonneg_left (hu_tail k hk) (ha_nn k),
        mul_le_mul_of_nonneg_left (hu_tail (k + 1) (hk.trans (Nat.le_succ k))) (hb_nn k)]
  have hd_all : Summable (fun k : ℕ ↦ ((α - 1) / 2) * ((k : ℝ) * v k ^ 2)) :=
    (summable_nat_add_iff k₀).1 hd_shift
  exact ⟨⟨⟨M, (mul_nonneg zero_le_two hU_nn).trans (le_max_left _ _), hvel_bdd⟩,
      ⟨M, fun _ ⟨k, hk⟩ ↦ hk ▸ hvel_bdd k⟩⟩,
    (hd_all.mul_left (2 / (α - 1))).congr fun k ↦ by field_simp [hd_pos.ne']⟩

private lemma pathwise_vel_bdd_and_sq_summable_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (hβ : ∀ k, β k = η * √(s k) / 2) :
    ((∃ M ≥ 0, ∀ k : ℕ, (k : ℝ) * ‖x k - x (k - 1)‖ ≤ M) ∧
        BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hs₀L : s₀ * L ≤ 1 := hs_const 0 ▸ halg.step_mul_L_le_one 0
  have hα0 : 0 ≤ α := by linarith only [hα3]
  have hd_pos : 0 < α - 1 := by linarith only [hα3]
  let β₀ : ℝ := β 0
  have hβ₀_nn : 0 ≤ β₀ := halg.beta_nonneg 0
  have hβ_const : ∀ k, β k = β₀ := fun k ↦ by
    dsimp only [β₀]; rw [hβ k, hβ 0, hs_const k, hs_const 0]
  have hx_grad_sq := (pathwise_const_step_grad_sq hprob halg herr hxStar hs_const).1
  have hobj_sum := pathwise_obj_weighted_summable hprob halg herr hxStar hα3
  have hscale_s0 (M : ℕ → H) (hM : Summable (fun k : ℕ ↦ s₀ * (k : ℝ) * ‖M k‖)) :
      Summable (fun k : ℕ ↦ (k : ℝ) * ‖M k‖) :=
    (hM.mul_left (1 / s₀)).congr fun k ↦ by field_simp [hs₀.ne']
  have hMx_k := hscale_s0 Mx (herr.summable_Mx.congr fun k ↦ by rw [hs_const k])
  have hMxPrev_k := hscale_s0 MxPrev (herr.summable_MxPrev.congr fun k ↦ by rw [hs_const (k - 1)])
  have hMy_s : Summable (fun k : ℕ ↦ s₀ * (k : ℝ) * ‖My k‖) :=
    herr.summable_My.congr fun k ↦ by rw [hs_const k]
  have hsq_of (M : ℕ → H) (hM : Summable (fun k : ℕ ↦ (k : ℝ) * ‖M k‖)) :
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖M k‖ ^ 2) :=
    (summable_sq_of_nonneg_of_summable
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (norm_nonneg (M k))) hM).congr fun _ ↦ by ring
  let W : ℕ → ℝ := fun k ↦ ((k : ℝ) - 1) ^ 2 *
    (s₀ * (f (x k) - f xStar) + (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2)
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) - 1) * ‖x k - x (k - 1)‖
  let q : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) - 1) * (s₀ * (f (x k) - f xStar)) +
    β₀ ^ 2 * ((k : ℝ) + 1) ^ 2 * (√s₀ * (‖gradf (x k) + Mx k‖ + ‖gradf (x (k - 1)) + MxPrev k‖)) ^ 2
  let a : ℕ → ℝ := fun k ↦ 2 * β₀ * (k : ℝ) * (√s₀ * ‖Mx k - MxPrev k‖)
  let b : ℕ → ℝ := fun k ↦ s₀ * (k : ℝ) * ‖My k‖
  let k₀ : ℕ := max (max (Nat.ceil α + 1) 2) (Nat.ceil (α ^ 2 / (α - 1)) + 1)
  have hk₀_ge2 : 2 ≤ k₀ := (le_max_right _ _).trans (le_max_left _ _)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ₀_nn)
    (Nat.cast_nonneg k)) (mul_nonneg (Real.sqrt_nonneg s₀) (norm_nonneg _))
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
    mul_nonneg (mul_nonneg hs₀.le (Nat.cast_nonneg k)) (norm_nonneg _)
  have hW_nn : ∀ k, 0 ≤ W k := fun k ↦ mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar _)) (by positivity))
  have hu_nn : ∀ k ≥ k₀, 0 ≤ u k := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact mul_nonneg (by linarith only [hk1]) (norm_nonneg _)
  have hq_nn : ∀ k ≥ k₀, 0 ≤ q k := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact add_nonneg (mul_nonneg (by linarith only [hk1])
      (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar _)))
      (mul_nonneg (mul_nonneg (sq_nonneg β₀) (sq_nonneg _)) (sq_nonneg _))
  have ha_sum : Summable a := by
    refine Summable.of_nonneg_of_le ha_nn (fun k ↦ ?_)
      ((hMx_k.mul_left (2 * β₀ * √s₀)).add (hMxPrev_k.mul_left (2 * β₀ * √s₀)))
    dsimp only [a]
    exact ((mul_le_mul_of_nonneg_left (norm_sub_le (Mx k) (MxPrev k))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ₀_nn) (Nat.cast_nonneg k))
        (Real.sqrt_nonneg s₀))).trans_eq' (by ring)).trans_eq (by ring)
  have hq_sum : Summable (fun n ↦ q (n + k₀)) := by
    have hq1 : Summable (fun k : ℕ ↦ (2 * (k : ℝ) - 1) * (s₀ * (f (x k) - f xStar))) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
        (((summable_nat_add_iff 1).2 hobj_sum).mul_left 2)
      · have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
        exact mul_nonneg (by linarith only [hj])
          (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar _))
      · rw [hs_const (j + 1)]
        linarith only [mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar (x (j + 1)))]
    exact (summable_nat_add_iff k₀).2
      (hq1.add (pathwise_eta_q_grad_summable hs₀ hx_grad_sq (hsq_of Mx hMx_k)
        (hsq_of MxPrev hMxPrev_k)))
  refine pathwise_eta_vel_core hα3 hW_nn hu_nn hq_nn ha_nn hb_nn
    (fun k ↦ norm_nonneg (x k - x (k - 1))) ha_sum hMy_s hq_sum
    (fun k _ ↦ by
      have h1 : 0 ≤ ((k : ℝ) - 1) ^ 2 * (s₀ * (f (x k) - f xStar)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg hs₀.le (sub_nonneg_of_mem_argminSet hxStar _))
      dsimp only [W, u]
      linarith only [h1, show ((k : ℝ) - 1) ^ 2 * ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2) =
        (1 / 2 : ℝ) * (((k : ℝ) - 1) * ‖x k - x (k - 1)‖) ^ 2 by ring])
    (fun k hk ↦ by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₀_ge2.trans hk
      dsimp only [u]; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hk2]) (norm_nonneg _))
    (fun k hk ↦ by
      have hk2 : 2 ≤ k := hk₀_ge2.trans hk
      have hαk : α ≤ (k : ℝ) := (Nat.le_ceil α).trans (by
        exact_mod_cast (by have := ((le_max_left _ _).trans (le_max_left _ _)).trans hk; omega))
      have hd_coeff : (α - 1) * (k : ℝ) ≤ 2 * (α - 1) * (k : ℝ) - α ^ 2 := by
        have hdiv : α ^ 2 / (α - 1) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by
          exact_mod_cast (by have := (le_max_right _ _).trans hk; omega))
        linarith only [(div_le_iff₀ hd_pos).1 hdiv]
      dsimp only [W, u, q, a, b]
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact pathwise_eta_vel_step hprob halg hs_const hβ_const hs₀ hs₀L hβ₀_nn hα0
        (xStar := xStar) hk2 hαk hd_coeff)

/-- Under supercritical viscous damping `3 < α`, constant step-size `s k = s₀`, and proportional
Hessian-driven damping `β k = η * √(s k) / 2`, the scaled velocity sequence
`k * ‖x k - x (k - 1)‖` is uniformly bounded. -/
theorem pathwise_vel_norm_bdd_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (hβ : ∀ k, β k = η * √(s k) / 2) :
    (∃ M ≥ 0, ∀ k : ℕ, (k : ℝ) * ‖x k - x (k - 1)‖ ≤ M) ∧
      BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) :=
  (pathwise_vel_bdd_and_sq_summable_of_eta hprob halg herr hxStar hα3 hs_const hβ).1

/-- Under supercritical viscous damping `3 < α`, constant step-size `s k = s₀`, and proportional
Hessian-driven damping `β k = η * √(s k) / 2`, the weighted squared velocity sequence
`k * ‖x k - x (k - 1)‖ ^ 2` is summable. -/
theorem pathwise_vel_sq_summable_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) (hβ : ∀ k, β k = η * √(s k) / 2) :
    Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) :=
  (pathwise_vel_bdd_and_sq_summable_of_eta hprob halg herr hxStar hα3 hs_const hβ).2

/-- Under supercritical viscous damping `3 < α`, constant step-size `s k = s₀`, and proportional
Hessian-driven damping `β k = η * √(s k) / 2` (`0 < η ≤ 1`), the anchored iterate distance
`‖x k - xStar‖` is uniformly bounded for every `xStar ∈ argminSet f`. -/
theorem pathwise_iterates_norm_bdd_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∃ C ≥ 0, ∀ k : ℕ, ‖x k - xStar‖ ≤ C := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hd : 0 < α - 1 := by linarith
  obtain ⟨⟨B, hB_nn, hv_bdd⟩, _⟩ := pathwise_lyapVec_norm_bdd hprob halg hxStar herr
  obtain ⟨⟨M, hM_nn, hvel_bdd⟩, _⟩ :=
    pathwise_vel_norm_bdd_of_eta hprob halg herr hxStar hα3 hs_const hβ
  have hx_grad_sq := (pathwise_const_step_grad_sq hprob halg herr hxStar hs_const).1
  let G : ℝ := √(∑' j : ℕ, (j : ℝ) ^ 2 * ‖gradf (x j)‖ ^ 2)
  have hη0 : 0 < η := hη.1
  let C : ℝ := B + M / (α - 1) + (η * s₀ / (2 * (α - 1))) * G
  refine ⟨C, by dsimp only [C, G]; positivity, fun k ↦ ?_⟩
  have hdecomp : x k - xStar = detLyapVec gradf x s β α xStar (k + 1) -
      timeScale α (k + 1) • (x (k + 1) - x k) -
      (timeScale α (k + 1) * (β k * √(s k))) • gradf (x k) := by
    rw [detLyapVec_apply, Nat.add_sub_cancel, smul_add,
      ← mul_smul (timeScale α (k + 1)) (β k * √(s k))]
    abel
  have htri : ‖x k - xStar‖ ≤ ‖detLyapVec gradf x s β α xStar (k + 1)‖ +
      ‖timeScale α (k + 1) • (x (k + 1) - x k)‖ +
      ‖(timeScale α (k + 1) * (β k * √(s k))) • gradf (x k)‖ := by
    rw [hdecomp]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hvel_k : ‖timeScale α (k + 1) • (x (k + 1) - x k)‖ ≤ M / (α - 1) := by
    rw [norm_smul, timeScale_succ, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    have h1 := hvel_bdd (k + 1); rw [Nat.add_sub_cancel] at h1
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k)
      (norm_nonneg (x (k + 1) - x k))).trans h1
  have hgrad_k : ‖(timeScale α (k + 1) * (β k * √(s k))) • gradf (x k)‖ ≤
      (η * s₀ / (2 * (α - 1))) * G := by
    have hβs : β k * √(s k) = η * s₀ / 2 := by
      rw [hβ k, hs_const k, div_mul_eq_mul_div, mul_assoc, ← sq, Real.sq_sqrt hs₀.le]
    rw [hβs, norm_smul, timeScale_succ, Real.norm_of_nonneg (by positivity),
      show (k : ℝ) / (α - 1) * (η * s₀ / 2) * ‖gradf (x k)‖ =
        (η * s₀ / (2 * (α - 1))) * ((k : ℝ) * ‖gradf (x k)‖) by field_simp [hd.ne']]
    refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)
    rw [mul_pow]
    exact hx_grad_sq.le_tsum k fun j _ ↦ by positivity
  dsimp only [C]; linarith [hv_bdd (k + 1)]

end PathwiseVelocity

/-! ### Anchor-Distance Convergence, Opial Weak Convergence, and Master Theorem -/

section PathwiseWeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma pw_inner_gradf_nonneg {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {xStar : H} (hxStar : xStar ∈ argminSet f) (w : H) :
    0 ≤ ⟪w - xStar, gradf w⟫_ℝ := by
  have h1 := ConvexOn.add_inner_le_of_hasFDerivAt hprob.convexOn
    (hprob.hasLipschitzGrad.hasFDerivAt w) xStar
  have h2 : f xStar ≤ f w := (mem_argminSet_iff_forall_le.1 hxStar) w
  rw [show xStar - w = -(w - xStar) by abel, inner_neg_right, real_inner_comm] at h1
  linarith

private lemma pw_inner_le_half_sq (u v : H) :
    ⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hcs := real_inner_le_norm u v; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma pw_neg_inner_le_half_sq (u v : H) :
    -⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  simpa only [inner_neg_left, norm_neg] using pw_inner_le_half_sq (-u) v

omit [InnerProductSpace ℝ H] in
private lemma pw_summable_gradf_norm {gradf : H → H} {x : ℕ → H}
    (hx_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2)) :
    Summable (fun k : ℕ ↦ ‖gradf (x k)‖) := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((hp.add ((summable_nat_add_iff 1).2 hx_sq)).mul_left (1 / 2 : ℝ))
  let k : ℕ := j + 1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
  have hexp : (1 / (k : ℝ) - (k : ℝ) * ‖gradf (x k)‖) ^ 2 =
      1 / (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2 - 2 * ‖gradf (x k)‖ := by
    field_simp [hk_ne]; ring
  change ‖gradf (x k)‖ ≤ (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2)
  linarith [sq_nonneg (1 / (k : ℝ) - (k : ℝ) * ‖gradf (x k)‖)]

private def pwAnchorTheta (gradf : H → H) (x : ℕ → H) (s₀ η : ℝ) (xStar : H) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ‖x k - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - xStar‖ ^ 2 +
    ((η * √s₀ / 2) * √s₀) * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ

omit [InnerProductSpace ℝ H] in
private def pwAnchorErr (gradf : H → H) (x y Mx MxPrev My : ℕ → H) (α s₀ η C : ℝ) (k : ℕ) : ℝ :=
  let γ : ℝ := (η * √s₀ / 2) * √s₀
  (1 + γ) * ‖x k - x (k - 1)‖ ^ 2 + ((3 / 2 : ℝ) * γ) * ‖x (k + 1) - x k‖ ^ 2 +
    ((α + 1) * γ * C / (k : ℝ)) * ‖gradf (x (k - 1))‖ +
    (γ / 2) * ‖gradf (x k)‖ ^ 2 + (γ / 2) * ‖gradf (x (k - 1))‖ ^ 2 +
    ((3 / 2 : ℝ) * s₀ ^ 2) * ‖gradf (y k)‖ ^ 2 + ((1 / 2 : ℝ) * s₀ ^ 2) * ‖My k‖ ^ 2 +
    (s₀ * C) * ‖My k‖ + (γ * C) * ‖Mx k‖ + (2 * γ * C) * ‖MxPrev k‖

omit [InnerProductSpace ℝ H] in
private lemma pwAnchorErr_nonneg {gradf : H → H} {x y Mx MxPrev My : ℕ → H}
    {α s₀ η C : ℝ} (hs₀ : 0 ≤ s₀) (hη0 : 0 ≤ η) (hα0 : 0 ≤ α) (hC : 0 ≤ C) (k : ℕ) :
    0 ≤ pwAnchorErr gradf x y Mx MxPrev My α s₀ η C k := by
  dsimp only [pwAnchorErr]; positivity

private lemma pw_neg_inner_y_sub_succ_le {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (hs_const : ∀ k, s k = s₀) {xStar : H} (hxStar : xStar ∈ argminSet f)
    {k : ℕ} (hk1 : 1 ≤ k) :
    -⟪x (k + 1) - xStar, y k - x (k + 1)⟫_ℝ ≤
      s₀ ^ 2 * ‖gradf (y k)‖ ^ 2 + s₀ ^ 2 * ⟪My k, gradf (y k)⟫_ℝ -
        s₀ * ⟪x (k + 1) - xStar, My k⟫_ℝ := by
  have hs₀ : 0 ≤ s₀ := hs_const 0 ▸ halg.step_nonneg 0
  have hyx : y k - x (k + 1) = s₀ • (gradf (y k) + My k) := by
    rw [halg.x_step hk1, hs_const k]; abel
  have hx_sub : x (k + 1) - xStar = (y k - xStar) - s₀ • gradf (y k) - s₀ • My k := by
    rw [halg.x_step hk1, hs_const k, smul_add]; abel
  have hmono := mul_nonneg hs₀ (pw_inner_gradf_nonneg hprob hxStar (y k))
  rw [hyx, real_inner_smul_right, inner_add_right]
  have hin : ⟪x (k + 1) - xStar, gradf (y k)⟫_ℝ =
      ⟪y k - xStar, gradf (y k)⟫_ℝ - s₀ * ‖gradf (y k)‖ ^ 2 - s₀ * ⟪My k, gradf (y k)⟫_ℝ := by
    rw [hx_sub, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  rw [hin, show -(s₀ * (⟪y k - xStar, gradf (y k)⟫_ℝ - s₀ * ‖gradf (y k)‖ ^ 2 -
      s₀ * ⟪My k, gradf (y k)⟫_ℝ + ⟪x (k + 1) - xStar, My k⟫_ℝ)) =
    -(s₀ * ⟪y k - xStar, gradf (y k)⟫_ℝ) +
      (s₀ ^ 2 * ‖gradf (y k)‖ ^ 2 + s₀ ^ 2 * ⟪My k, gradf (y k)⟫_ℝ -
        s₀ * ⟪x (k + 1) - xStar, My k⟫_ℝ) by ring]
  linarith only [hmono]

private lemma pw_anchor_theta_id {gradf : H → H} {x y Mx MxPrev My : ℕ → H}
    {s β : ℕ → ℝ} {α L s₀ η : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (hs_const : ∀ k, s k = s₀) (hβ : ∀ k, β k = η * √(s k) / 2)
    (xStar : H) {k : ℕ} (hk1 : 1 ≤ k) :
    let γ : ℝ := (η * √s₀ / 2) * √s₀
    pwAnchorTheta gradf x s₀ η xStar (k + 1) -
        alphaCoeff α k * pwAnchorTheta gradf x s₀ η xStar k =
      (-(1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 +
        alphaCoeff α k * ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 +
          ⟪x (k + 1) - x k, x k - x (k - 1)⟫_ℝ)) +
      ((α * γ / (k : ℝ)) * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ -
        (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, gradf (x (k - 1))⟫_ℝ) +
      (-(γ * ⟪x (k + 1) - x k, gradf (x k)⟫_ℝ)) +
      (γ * ⟪x (k + 1) - x (k - 1), gradf (x (k - 1))⟫_ℝ) +
      (-⟪x (k + 1) - xStar, y k - x (k + 1)⟫_ℝ) +
      (-(γ * ⟪x (k + 1) - xStar, Mx k - MxPrev k⟫_ℝ) -
        (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, MxPrev k⟫_ℝ) := by
  dsimp only
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk1).ne'
  let γ : ℝ := (η * √s₀ / 2) * √s₀
  let h : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * ‖x j - xStar‖ ^ 2
  have h3_succ : h (k + 1) - h k =
      -(1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 - ⟪x (k + 1) - xStar, x k - x (k + 1)⟫_ℝ := by
    have hsq := norm_add_sq_real (x (k + 1) - xStar) (x k - x (k + 1))
    rw [show (x (k + 1) - xStar) + (x k - x (k + 1)) = x k - xStar by abel,
      norm_sub_rev (x k) (x (k + 1))] at hsq
    dsimp only [h]; linarith only [hsq]
  have hx_dec : x k - x (k + 1) = (y k - x (k + 1)) - alphaCoeff α k • (x k - x (k - 1)) +
      γ • (gradf (x k) - gradf (x (k - 1))) + (γ / (k : ℝ)) • gradf (x (k - 1)) +
      γ • (Mx k - MxPrev k) + (γ / (k : ℝ)) • MxPrev k := by
    have hy := halg.y_step hk1
    rw [hβ k, hβ (k - 1), hs_const k, hs_const (k - 1)] at hy
    have hcoeff : γ * (1 - 1 / (k : ℝ)) = γ - γ / (k : ℝ) := by field_simp [hk_ne]
    dsimp only [γ] at hcoeff ⊢
    rw [hy, hcoeff]; simp only [smul_add, smul_sub, sub_smul]; abel
  have hvel_in : ⟪x (k + 1) - xStar, x k - x (k - 1)⟫_ℝ =
      (h k - h (k - 1)) + ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 +
        ⟪x (k + 1) - x k, x k - x (k - 1)⟫_ℝ) := by
    have h3_prev := norm_sub_sq_real (x k - xStar) (x k - x (k - 1))
    rw [show (x k - xStar) - (x k - x (k - 1)) = x (k - 1) - xStar by abel] at h3_prev
    rw [show x (k + 1) - xStar = (x k - xStar) + (x (k + 1) - x k) by abel, inner_add_left]
    dsimp only [h]; linarith only [h3_prev]
  have hgrad_diff : ⟪x (k + 1) - xStar, gradf (x k) - gradf (x (k - 1))⟫_ℝ =
      ⟪x k - xStar, gradf (x k)⟫_ℝ - ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ +
        ⟪x (k + 1) - x k, gradf (x k)⟫_ℝ - ⟪x (k + 1) - x (k - 1), gradf (x (k - 1))⟫_ℝ := by
    rw [inner_sub_right,
      show ⟪x (k + 1) - xStar, gradf (x k)⟫_ℝ =
        ⟪(x k - xStar) + (x (k + 1) - x k), gradf (x k)⟫_ℝ by congr 1; abel,
      show ⟪x (k + 1) - xStar, gradf (x (k - 1))⟫_ℝ =
        ⟪(x (k - 1) - xStar) + (x (k + 1) - x (k - 1)), gradf (x (k - 1))⟫_ℝ by congr 1; abel,
      inner_add_left, inner_add_left]; ring
  dsimp only [pwAnchorTheta]; rw [Nat.add_sub_cancel]
  change (h (k + 1) - h k + γ * ⟪x k - xStar, gradf (x k)⟫_ℝ) -
    alphaCoeff α k * (h k - h (k - 1) + γ * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ) = _
  rw [mul_add, h3_succ, hx_dec, inner_add_right, inner_add_right, inner_add_right,
    inner_add_right, inner_sub_right]
  simp only [real_inner_smul_right]
  rw [hvel_in, hgrad_diff, alphaCoeff_of_pos α hk1]; dsimp only [γ]; ring

private lemma pw_anchor_theta_step_le {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η C : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (hs_const : ∀ k, s k = s₀) (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hC_nn : 0 ≤ C)
    (hC : ∀ j : ℕ, ‖x j - xStar‖ ≤ C) {k : ℕ} (hk : Nat.ceil α + 1 ≤ k) :
    pwAnchorTheta gradf x s₀ η xStar (k + 1) -
        alphaCoeff α k * pwAnchorTheta gradf x s₀ η xStar k ≤
      pwAnchorErr gradf x y Mx MxPrev My α s₀ η C k := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hα0 : 0 ≤ α := by linarith only [halg.alpha_ge_three]
  have hk1 : 1 ≤ k := (Nat.le_add_left 1 _).trans hk
  have hαk : α ≤ (k : ℝ) := (Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ k))
  let γ : ℝ := (η * √s₀ / 2) * √s₀
  have hγ_nn : 0 ≤ γ := mul_nonneg (div_nonneg (mul_nonneg hη.1.le (Real.sqrt_nonneg s₀))
    zero_le_two) (Real.sqrt_nonneg s₀)
  have hC_le (j : ℕ) (w : H) : ⟪x j - xStar, w⟫_ℝ ≤ C * ‖w‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg w))
  have hC_neg (j : ℕ) (w : H) : -⟪x j - xStar, w⟫_ℝ ≤ C * ‖w‖ := by
    simpa only [inner_neg_right, norm_neg] using hC_le j (-w)
  have hid := pw_anchor_theta_id halg hs_const hβ xStar hk1; dsimp only at hid
  have hb_vel : -(1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 +
      alphaCoeff α k * ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 +
        ⟪x (k + 1) - x k, x k - x (k - 1)⟫_ℝ) ≤ ‖x k - x (k - 1)‖ ^ 2 := by
    have hyoung : (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 + ⟪x (k + 1) - x k, x k - x (k - 1)⟫_ℝ ≤
        ‖x k - x (k - 1)‖ ^ 2 + (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 := by
      linarith only [pw_inner_le_half_sq (x (k + 1) - x k) (x k - x (k - 1))]
    linarith only [mul_le_mul_of_nonneg_left hyoung (alphaCoeff_nonneg_of_le hαk),
      mul_le_mul_of_nonneg_right (alphaCoeff_le_one hα0 k)
        (add_nonneg (sq_nonneg ‖x k - x (k - 1)‖)
          (mul_nonneg one_half_pos.le (sq_nonneg ‖x (k + 1) - x k‖)))]
  have hb_inv_grad : (α * γ / (k : ℝ)) * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ -
      (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, gradf (x (k - 1))⟫_ℝ ≤
      ((α + 1) * γ * C / (k : ℝ)) * ‖gradf (x (k - 1))‖ := by
    have hm1 := mul_le_mul_of_nonneg_left (hC_le (k - 1) (gradf (x (k - 1))))
      (div_nonneg (mul_nonneg hα0 hγ_nn) (Nat.cast_nonneg k))
    have hm2 := mul_le_mul_of_nonneg_left (hC_neg (k + 1) (gradf (x (k - 1))))
      (div_nonneg hγ_nn (Nat.cast_nonneg k))
    linarith only [hm1, hm2, show (α * γ / (k : ℝ)) * (C * ‖gradf (x (k - 1))‖) +
      (γ / (k : ℝ)) * (C * ‖gradf (x (k - 1))‖) =
      ((α + 1) * γ * C / (k : ℝ)) * ‖gradf (x (k - 1))‖ by ring]
  have hb_gk : -(γ * ⟪x (k + 1) - x k, gradf (x k)⟫_ℝ) ≤
      (γ / 2) * ‖x (k + 1) - x k‖ ^ 2 + (γ / 2) * ‖gradf (x k)‖ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left
      (pw_neg_inner_le_half_sq (x (k + 1) - x k) (gradf (x k))) hγ_nn]
  have hb_gk_prev : γ * ⟪x (k + 1) - x (k - 1), gradf (x (k - 1))⟫_ℝ ≤
      γ * ‖x (k + 1) - x k‖ ^ 2 + γ * ‖x k - x (k - 1)‖ ^ 2 +
        (γ / 2) * ‖gradf (x (k - 1))‖ ^ 2 := by
    have hm := pow_le_pow_left₀ (norm_nonneg _)
      (by rw [show x (k + 1) - x (k - 1) = (x (k + 1) - x k) + (x k - x (k - 1)) by abel]
          exact norm_add_le _ _ :
        ‖x (k + 1) - x (k - 1)‖ ≤ ‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖) 2
    have hsq2 : ‖x (k + 1) - x (k - 1)‖ ^ 2 ≤
        2 * ‖x (k + 1) - x k‖ ^ 2 + 2 * ‖x k - x (k - 1)‖ ^ 2 := by
      nlinarith only [hm, sq_nonneg (‖x (k + 1) - x k‖ - ‖x k - x (k - 1)‖)]
    have hinner : ⟪x (k + 1) - x (k - 1), gradf (x (k - 1))⟫_ℝ ≤
        ‖x (k + 1) - x k‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖gradf (x (k - 1))‖ ^ 2 := by
      linarith only [pw_inner_le_half_sq (x (k + 1) - x (k - 1)) (gradf (x (k - 1))), hsq2]
    linarith only [mul_le_mul_of_nonneg_left hinner hγ_nn]
  have hb_y : -⟪x (k + 1) - xStar, y k - x (k + 1)⟫_ℝ ≤
      ((3 / 2 : ℝ) * s₀ ^ 2) * ‖gradf (y k)‖ ^ 2 + ((1 / 2 : ℝ) * s₀ ^ 2) * ‖My k‖ ^ 2 +
        (s₀ * C) * ‖My k‖ :=
    by linarith only [pw_neg_inner_y_sub_succ_le hprob halg hs_const hxStar hk1,
      mul_le_mul_of_nonneg_left (pw_inner_le_half_sq (My k) (gradf (y k))) (sq_nonneg s₀),
      mul_le_mul_of_nonneg_left (hC_neg (k + 1) (My k)) hs₀.le]
  have hb_err : -(γ * ⟪x (k + 1) - xStar, Mx k - MxPrev k⟫_ℝ) -
      (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, MxPrev k⟫_ℝ ≤
      (γ * C) * ‖Mx k‖ + (2 * γ * C) * ‖MxPrev k‖ := by
    have hMx_diff := (hC_neg (k + 1) (Mx k - MxPrev k)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC_nn)
    have hdiv_le : γ / (k : ℝ) ≤ γ := div_le_self hγ_nn (by exact_mod_cast hk1)
    have hm := mul_le_mul_of_nonneg_left (hC_neg (k + 1) (MxPrev k))
      (div_nonneg hγ_nn (Nat.cast_nonneg k))
    have hm2 := mul_le_mul_of_nonneg_right hdiv_le (mul_nonneg hC_nn (norm_nonneg (MxPrev k)))
    linarith only [mul_le_mul_of_nonneg_left hMx_diff hγ_nn, hm, hm2]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    hb_vel hb_inv_grad) hb_gk) hb_gk_prev) hb_y) hb_err
  exact (hid.trans_le hsum).trans_eq (by dsimp only [pwAnchorErr, γ]; ring)

private lemma pw_anchor_err_weighted_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η C : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hC_nn : 0 ≤ C) :
    Summable (fun k : ℕ ↦ (k : ℝ) * pwAnchorErr gradf x y Mx MxPrev My α s₀ η C k) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hα0 : 0 ≤ α := by linarith only [hα3]
  let γ : ℝ := (η * √s₀ / 2) * √s₀
  have hγ_nn : 0 ≤ γ := mul_nonneg (div_nonneg (mul_nonneg hη.1.le (Real.sqrt_nonneg s₀))
    zero_le_two) (Real.sqrt_nonneg s₀)
  have hv_sq := pathwise_vel_sq_summable_of_eta hprob halg herr hxStar hα3 hs_const hβ
  obtain ⟨hx_grad_sq, hy_grad_sq⟩ := pathwise_const_step_grad_sq hprob halg herr hxStar hs_const
  have hx_grad_norm := pw_summable_gradf_norm hx_grad_sq
  have hscale_s0 (M : ℕ → H) (hM : Summable (fun k : ℕ ↦ s₀ * (k : ℝ) * ‖M k‖)) :
      Summable (fun k : ℕ ↦ (k : ℝ) * ‖M k‖) :=
    (hM.mul_left (1 / s₀)).congr fun k ↦ by field_simp [hs₀.ne']
  have hMy_k := hscale_s0 My (herr.summable_My.congr fun k ↦ by rw [hs_const k])
  have hMx_k := hscale_s0 Mx (herr.summable_Mx.congr fun k ↦ by rw [hs_const k])
  have hMxPrev_k := hscale_s0 MxPrev (herr.summable_MxPrev.congr fun k ↦ by rw [hs_const (k - 1)])
  have hMy_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖My k‖ ^ 2) :=
    (summable_sq_of_nonneg_of_summable
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)) hMy_k).congr fun _ ↦ by ring
  rw [← summable_nat_add_iff 2]
  have hs1 := ((summable_nat_add_iff 2).2 hv_sq).mul_left (1 + γ)
  have hs2 := ((summable_nat_add_iff 3).2 hv_sq).mul_left ((3 / 2 : ℝ) * γ)
  have hs3 := ((summable_nat_add_iff 1).2 hx_grad_norm).mul_left ((α + 1) * γ * C)
  have hs4 := ((summable_nat_add_iff 2).2 hx_grad_sq).mul_left (γ / 2)
  have hs5 := ((summable_nat_add_iff 1).2 hx_grad_sq).mul_left γ
  have hs6 := ((summable_nat_add_iff 2).2 hy_grad_sq).mul_left ((3 / 2 : ℝ) * s₀ ^ 2)
  have hs7 := ((summable_nat_add_iff 2).2 hMy_sq).mul_left ((1 / 2 : ℝ) * s₀ ^ 2)
  have hs8 := ((summable_nat_add_iff 2).2 hMy_k).mul_left (s₀ * C)
  have hs9 := ((summable_nat_add_iff 2).2 hMx_k).mul_left (γ * C)
  have hs10 := ((summable_nat_add_iff 2).2 hMxPrev_k).mul_left (2 * γ * C)
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Nat.cast_nonneg _) (pwAnchorErr_nonneg hs₀.le hη.1.le hα0 hC_nn _))
    (fun j ↦ ?_)
    (((((((((hs1.add hs2).add hs3).add hs4).add hs5).add hs6).add hs7).add hs8).add hs9).add hs10)
  let k : ℕ := j + 2
  have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [k]; omega : 1 ≤ k)
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1_ge]
  have hk_le_succ : (k : ℝ) ≤ ((j + 3 : ℕ) : ℝ) :=
    by exact_mod_cast (by dsimp only [k]; omega : k ≤ j + 3)
  have hk_le_2prev_sq : (k : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
    have h2p : (k : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) :=
      by exact_mod_cast (by dsimp only [k]; omega : k ≤ 2 * (j + 1))
    nlinarith only [show (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left 1 j, h2p]
  have hscale {a b c d : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      a * (c * d) ≤ c * (b * d) :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab hd) hc)
  have ht2 : (k : ℝ) * (((3 / 2 : ℝ) * γ) * ‖x (k + 1) - x k‖ ^ 2) ≤
      ((3 / 2 : ℝ) * γ) * (((j + 3 : ℕ) : ℝ) * ‖x (j + 3) - x (j + 3 - 1)‖ ^ 2) := by
    simpa only [show x (j + 3) - x (j + 3 - 1) = x (k + 1) - x k from rfl] using
      hscale hk_le_succ (mul_nonneg (by norm_num) hγ_nn) (sq_nonneg _)
  have ht3 : (k : ℝ) * (((α + 1) * γ * C / (k : ℝ)) * ‖gradf (x (k - 1))‖) =
      ((α + 1) * γ * C) * ‖gradf (x (j + 1))‖ := by
    rw [show k - 1 = j + 1 from rfl]; field_simp [hk_ne]
  have ht5 : (k : ℝ) * ((γ / 2) * ‖gradf (x (k - 1))‖ ^ 2) ≤
      γ * (((j + 1 : ℕ) : ℝ) ^ 2 * ‖gradf (x (j + 1))‖ ^ 2) := by
    rw [show k - 1 = j + 1 from rfl]
    exact (hscale hk_le_2prev_sq (div_nonneg hγ_nn zero_le_two) (sq_nonneg _)).trans_eq (by ring)
  dsimp only [pwAnchorErr]; simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (le_of_eq (by ring)) ht2) ht3.le)
    (hscale hk_sq (div_nonneg hγ_nn zero_le_two) (sq_nonneg _))) ht5)
    (hscale hk_sq (mul_nonneg (by norm_num) (sq_nonneg s₀)) (sq_nonneg _)))
    (hscale hk_sq (mul_nonneg (by norm_num) (sq_nonneg s₀)) (sq_nonneg _)))
    (le_of_eq (by ring))) (le_of_eq (by ring))) (le_of_eq (by ring))

/-- Under supercritical viscous damping `3 < α`, constant step-size `s k = s₀`, and proportional
Hessian-driven damping `β k = η * √(s k) / 2` (`0 < η ≤ 1`), the anchored distance sequence
`‖x k - xStar‖` converges as `k → ∞` for every global minimizer `xStar ∈ argminSet f`. -/
theorem pathwise_anchor_norm_tendsto {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∃ r : ℝ, Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (𝓝 r) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hα0 : 0 ≤ α := by linarith only [halg.alpha_ge_three]
  obtain ⟨C, hC_nn, hC⟩ :=
    pathwise_iterates_norm_bdd_of_eta hprob halg herr hα3 hs_const hη hβ hxStar
  let γ : ℝ := (η * √s₀ / 2) * √s₀
  have hγ_nn : 0 ≤ γ := mul_nonneg (div_nonneg (mul_nonneg hη.1.le (Real.sqrt_nonneg s₀))
    zero_le_two) (Real.sqrt_nonneg s₀)
  let h : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖x k - xStar‖ ^ 2
  let θ : ℕ → ℝ := pwAnchorTheta gradf x s₀ η xStar
  let e : ℕ → ℝ := pwAnchorErr gradf x y Mx MxPrev My α s₀ η C
  let k₀ : ℕ := Nat.ceil α + 1
  have hk₀_ge1 : 1 ≤ k₀ := Nat.le_add_left 1 _
  have he_nn : ∀ k : ℕ, 0 ≤ e k := pwAnchorErr_nonneg hs₀.le hη.1.le hα0 hC_nn
  have he_sum : Summable (fun j : ℕ ↦ ((j + k₀ : ℕ) : ℝ) * e (j + k₀)) := (summable_nat_add_iff
    k₀).2 (pw_anchor_err_weighted_summable hprob halg herr hα3 hs_const hη hβ hxStar hC_nn)
  let a : ℕ → ℝ := fun k ↦ max (θ k) 0
  obtain ⟨ha_shift, _⟩ := summable_and_tendsto_mul_zero_of_le_from hk₀_ge1 halg.alpha_gt_one
    (a := a) (ω := e) (fun _ _ ↦ le_max_right _ _) (fun k _ ↦ he_nn k)
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := hk₀_ge1.trans hk
      have hαc_nn : 0 ≤ alphaCoeff α k := alphaCoeff_nonneg_of_le
        ((Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ k)))
      have hstep := pw_anchor_theta_step_le hprob halg hs_const hη hβ hxStar hC_nn hC hk
      have hθ_le : θ (k + 1) ≤ (1 - α / (k : ℝ)) * a k + e k := by
        rw [← alphaCoeff_of_pos α hk1]
        have hm := mul_le_mul_of_nonneg_left (le_max_left (θ k) 0) hαc_nn
        dsimp only [a, θ, e] at hstep hm ⊢; linarith only [hstep, hm]
      refine max_le hθ_le ?_
      rw [← alphaCoeff_of_pos α hk1]
      exact add_nonneg (mul_nonneg hαc_nn (le_max_right _ _)) (he_nn k))
    he_sum
  have ha_succ_sum : Summable (fun k : ℕ ↦ a (k + 1)) :=
    (summable_nat_add_iff 1).2 ((summable_nat_add_iff k₀).1 ha_shift)
  obtain ⟨_, l, hl⟩ := summable_and_tendsto_of_sub_add_le (a := h) (b := fun _ ↦ 0)
    (β := fun k ↦ a (k + 1)) ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ mul_nonneg (by norm_num) (sq_nonneg _)⟩
    (fun _ ↦ le_rfl) (fun _ ↦ le_max_right _ _) ha_succ_sum
    (fun k ↦ by
      have hθ_ge : h (k + 1) - h k ≤ θ (k + 1) := by
        have hm := mul_nonneg hγ_nn (pw_inner_gradf_nonneg hprob hxStar (x k))
        dsimp only [θ, pwAnchorTheta, h, γ] at hm ⊢
        rw [Nat.add_sub_cancel]; linarith only [hm]
      linarith only [hθ_ge, le_max_left (θ (k + 1)) 0])
  refine ⟨√(2 * l), ((Real.continuous_sqrt.tendsto (2 * l)).comp (hl.const_mul 2)).congr
    fun k ↦ ?_⟩
  dsimp only [Function.comp_def, h]
  rw [show 2 * (1 / 2 * ‖x k - xStar‖ ^ 2) = ‖x k - xStar‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

/-- Under supercritical viscous damping `3 < α`, constant step-size `s k = s₀`, and proportional
Hessian-driven damping `β k = η * √(s k) / 2` (`0 < η ≤ 1`) on a real Hilbert space `H`, every
pathwise IGAHD iterate sequence `x` converges weakly to a global minimizer in `argminSet f`. -/
theorem pathwise_iterates_tendsto_weak [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2) :
    ∃ xLim ∈ argminSet f,
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xLim)) := by
  refine tendsto_weak_of_opial hprob.nonempty_argminSet (fun z φ hφ hw ↦ ?_)
    (fun z hz ↦ pathwise_anchor_norm_tendsto hprob halg herr hα3 hs_const hη hβ hz)
  obtain ⟨xStar₀, hxStar₀⟩ := hprob.nonempty_argminSet
  obtain ⟨⟨C, hC_nn, hbound⟩, _⟩ := pathwise_obj_rate_O hprob halg herr hxStar₀
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hinv_zero : Tendsto (fun k : ℕ ↦ C / (s₀ * (k : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ s₀ * (k : ℝ) ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hs₀
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hmul.inv_tendsto_atTop
  have hf_zero : Tendsto (fun k : ℕ ↦ f (x k) - f xStar₀) atTop (𝓝 0) := squeeze_zero'
    (Filter.Eventually.of_forall fun k ↦ sub_nonneg_of_mem_argminSet hxStar₀ (x k))
    (eventually_atTop.2 ⟨1, fun k hk ↦ by simpa [hs_const k] using hbound k hk⟩) hinv_zero
  have hf_subseq : Tendsto (fun n : ℕ ↦ f (x (φ n)) - f xStar₀) atTop (𝓝 0) :=
    hf_zero.comp hφ.tendsto_atTop
  have hfz_le : f z ≤ f xStar₀ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let Cδ : Set H := {w : H | f w ≤ f xStar₀ + δ}
    have hclosed : IsClosed Cδ := isClosed_le hprob.hasLipschitzGrad.continuous continuous_const
    have hconv : Convex ℝ Cδ := by
      have heq : Cδ = {w ∈ Set.univ | f w ≤ f xStar₀ + δ} := by ext w; simp [Cδ]
      rw [heq]; exact hprob.convexOn.convex_le (f xStar₀ + δ)
    have hweak_closed : IsClosed ((toWeakSpace ℝ H) '' Cδ) := by
      rw [← closure_eq_iff_isClosed, ← hconv.toWeakSpace_closure (𝕜 := ℝ), hclosed.closure_eq]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hf_subseq.eventually (gt_mem_nhds hδ))
    have hmem : ∀ m : ℕ, toWeakSpace ℝ H (x (φ (m + N))) ∈ (toWeakSpace ℝ H) '' Cδ := fun m ↦
      ⟨x (φ (m + N)), by change f _ ≤ _; linarith [hN (m + N) (Nat.le_add_left N m)], rfl⟩
    have hw_shift : Tendsto (fun m : ℕ ↦ toWeakSpace ℝ H (x (φ (m + N)))) atTop
        (𝓝 (toWeakSpace ℝ H z)) := (tendsto_add_atTop_iff_nat N).2 hw
    obtain ⟨w, hwC, hw_eq⟩ :=
      hweak_closed.mem_of_tendsto hw_shift (Filter.Eventually.of_forall hmem)
    exact (toWeakSpace ℝ H).injective hw_eq ▸ hwC
  exact mem_argminSet_iff_forall_le.2 fun w ↦
    hfz_le.trans (mem_argminSet_iff_forall_le.1 hxStar₀ w)

/-- **Combined pathwise convergence guarantees for IGAHD with separated previous-iterate errors:**
under `ConvexSmoothProblem`, `IsPathwiseIGAHD` with `β k = η * √(s k) / 2` (`0 < η ≤ 1`), and
`DetSepErrorSummable`:
1. Objective suboptimality satisfies `f (x k) - f xStar = O(1 / (s k * k ^ 2))`.
2. Extrapolated gradients satisfy `∑ k, s k ^ 2 * k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞` unconditionally,
   and if `0 < ⨅ k, s k` then `∑ k, s k * k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞`,
   `∑ k, k ^ 2 * ‖gradf (x k)‖ ^ 2 < ∞`, and `∑ k, k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞`.
3. If `3 < α`, then `∑ k, s k * k * (f (x k) - f xStar) < ∞`.
4. If `3 < α` and `s k = s₀` is constant, then `(k * ‖x k - x (k - 1)‖)` is bounded above,
   `∑ k, k * ‖x k - x (k - 1)‖ ^ 2 < ∞`, and `x` converges weakly to a minimizer in `argminSet f`.
-/
theorem pathwise_inexact_igahd_convergence [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α η : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (herr : DetSepErrorSummable s Mx MxPrev My) (hη : 0 < η ∧ η ≤ 1)
    (hβ : ∀ k, β k = η * √(s k) / 2) :
    (∀ xStar ∈ argminSet f,
        (∃ C ≥ 0, ∀ k ≥ 1, f (x k) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
          (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
      Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) ∧
      (0 < ⨅ k : ℕ, s k →
        Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2)) ∧
      (3 < α → ∀ xStar ∈ argminSet f,
        Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k) - f xStar))) ∧
      (3 < α → ∀ s₀ : ℝ, (∀ k, s k = s₀) →
        BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) ∧
          ∃ xLim ∈ argminSet f,
            Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xLim))) := by
  obtain ⟨xStar₀, hxStar₀⟩ := hprob.nonempty_argminSet
  exact ⟨fun xStar hxStar ↦ pathwise_obj_rate_O_of_eta hprob halg herr hxStar hη hβ,
    pathwise_grad_y_sq_summable_repaired hprob halg herr hxStar₀,
    fun h_inf ↦ pathwise_grad_sq_summable_of_step_bddBelow hprob halg herr hxStar₀ h_inf,
    fun hα3 xStar hxStar ↦ pathwise_obj_weighted_summable_of_eta hprob halg herr hxStar hα3 hη hβ,
    fun hα3 s₀ hs_const ↦
      ⟨(pathwise_vel_norm_bdd_of_eta hprob halg herr hxStar₀ hα3 hs_const hβ).2,
        pathwise_vel_sq_summable_of_eta hprob halg herr hxStar₀ hα3 hs_const hβ,
        pathwise_iterates_tendsto_weak hprob halg herr hα3 hs_const hη hβ⟩⟩

end PathwiseWeakConvergence

end Papers.arxiv_2509_19561

end
