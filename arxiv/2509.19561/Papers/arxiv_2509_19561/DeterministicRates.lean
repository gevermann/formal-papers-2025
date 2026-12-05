module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.DeterministicLyapunov
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.arxiv_2509_19561.AuxLemmas
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Objective Value and Gradient Convergence Rates for I-IGAHD

Deterministic convergence rates on objective values and gradient norms for the Inexact Inertial
Gradient Algorithm with Hessian Driven Damping (I-IGAHD), including $\mathcal{O}(1 / (s_k k^2))$
suboptimality bounds, weighted gradient-norm square-summability, and supercritical weighted
suboptimality summability over canonical `Mathlib` and `TauCeti` inner product space infrastructure
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».summable_sq_of_nonneg_of_summable`: square-summability of nonnegative
  summable sequences.
* `Papers.«arxiv-2509.19561».detCombinedErr_norm_summable`,
  `Papers.«arxiv-2509.19561».detLyapVec_norm_bdd`,
  `Papers.«arxiv-2509.19561».detLyapVec_norm_bdd_of_eta`: summability of the combined gradient error
  and uniform boundedness of the Lyapunov vector and partial/full Lyapunov energies for arbitrary
  `0 ≤ β k < 2 * √(s k)` (and proportional specialization `β k = η * √(s k) / 2`).
* `Papers.«arxiv-2509.19561».det_obj_rate_O`,
  `Papers.«arxiv-2509.19561».det_obj_rate_O_of_eta`,
  `Papers.«arxiv-2509.19561».det_grad_x_sq_summable`,
  `Papers.«arxiv-2509.19561».det_grad_y_sq_summable_repaired`,
  `Papers.«arxiv-2509.19561».det_grad_sq_summable_of_step_bddBelow`,
  `Papers.«arxiv-2509.19561».det_obj_weighted_summable`,
  `Papers.«arxiv-2509.19561».det_obj_weighted_summable_of_eta`: unconditional objective rate,
  weighted gradient-norm square summability, and weighted suboptimality summability.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Set Topology
open scoped InnerProductSpace

/-! ### Deterministic Error Summability and Lyapunov Boundedness -/

section LyapunovBoundedness

/-- Any nonnegative summable sequence is square-summable. -/
theorem summable_sq_of_nonneg_of_summable {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hsum : Summable u) :
    Summable (fun k ↦ u k ^ 2) :=
  Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hsum.le_tsum k fun j _ ↦ hu j) (hu k))
    (hsum.mul_left (∑' j, u j))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma beta_mul_sqrt_le {gradf : H → H} {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α L : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (j : ℕ) :
    β j * √(s j) ≤ 2 * s j := by
  have hsj := halg.step_pos j
  have hsq : 2 * √(s j) * √(s j) = 2 * s j := by rw [mul_assoc, ← sq, Real.sq_sqrt hsj.le]
  linarith [mul_le_mul_of_nonneg_right (halg.beta_lt j).le (Real.sqrt_nonneg (s j))]

/-- Under `IsInexactIGAHD` (`0 ≤ β k < 2 * √(s k)`) and deterministic error summability, the
combined gradient-error sequence `detCombinedErr Mx My s β α` is norm-summable. -/
theorem detCombinedErr_norm_summable {gradf : H → H} {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α L : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My) :
    Summable (fun k ↦ ‖detCombinedErr Mx My s β α k‖) := by
  have hα : 1 < α := halg.alpha_gt_one
  have hd : 0 < α - 1 := sub_pos.2 hα
  let t1 : ℕ → ℝ := fun k ↦ (2 / (α - 1)) * (s k * (k : ℝ) * ‖Mx k‖)
  let t2 : ℕ → ℝ := fun k ↦ ‖(β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1)‖
  let t3 : ℕ → ℝ := fun k ↦ (1 / (α - 1)) * (s k * (k : ℝ) * ‖My k‖)
  have hbound : ∀ j : ℕ, ‖(β j * √(s j) * timeScale α (j + 1)) • Mx j‖ ≤ t1 j := fun j ↦ by
    have hsj := halg.step_pos j
    have hβ0 := halg.beta_nonneg j
    have ht_nn := timeScale_nonneg hα (j + 1)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), timeScale_succ]
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (beta_mul_sqrt_le halg j)
      (div_nonneg (Nat.cast_nonneg j) hd.le)) (norm_nonneg (Mx j))
    dsimp only [t1]
    rwa [show 2 * s j * ((j : ℝ) / (α - 1)) * ‖Mx j‖ =
      2 / (α - 1) * (s j * (j : ℝ) * ‖Mx j‖) by field_simp [hd.ne']] at hle
  have hsum2 : Summable t2 := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by simpa [t2] using hbound j) (herr.summable_Mx.mul_left _)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((herr.summable_Mx.mul_left (2 / (α - 1))).add hsum2).add
      (herr.summable_My.mul_left (1 / (α - 1))))
  rw [detCombinedErr_apply]
  have h3 : ‖(s k * timeScale α (k + 1)) • My k‖ ≤ t3 k := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (halg.step_nonneg k)
      (timeScale_nonneg hα (k + 1))), timeScale_succ]
    exact le_of_eq (by dsimp only [t3]; ring)
  linarith [norm_add_le ((β k * √(s k) * timeScale α (k + 1)) • Mx k -
      (β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1))
      ((s k * timeScale α (k + 1)) • My k),
    norm_sub_le ((β k * √(s k) * timeScale α (k + 1)) • Mx k)
      ((β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1)), hbound k]

private lemma uncond_lyap_dissip {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (herr : DetErrorSummable s Mx My) :
    (∃ B ≥ 0, ∀ k, ‖detLyapVec gradf x s β α xStar k‖ ≤ B) ∧
      Summable (fun κ ↦
        ⟪detLyapVec gradf x s β α xStar (κ + 1), detCombinedErr Mx My s β α κ⟫_ℝ) ∧
      (∃ l : ℝ, Tendsto (detEnergy f gradf x Mx My s β α xStar) atTop (𝓝 l)) ∧
      (∃ C ≥ 0, ∀ k, detPartialEnergy f gradf x s β α xStar k ≤ C) ∧
      Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) ∧
      (3 < α → Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k) - f xStar))) := by
  have hα : 1 < α := halg.alpha_gt_one
  have hd : 0 < α - 1 := sub_pos.2 hα
  let k₀ : ℕ := max (lyapStartIndex α) (Nat.ceil (20 * (α - 1)) + 1)
  have hk₀_lyap : lyapStartIndex α ≤ k₀ := le_max_left _ _
  have hk₀_pos : 1 ≤ k₀ := (one_le_lyapStartIndex α).trans hk₀_lyap
  have ht20_of_ge : ∀ k ≥ k₀, 20 ≤ timeScale α (k + 1) := fun k hk ↦ by
    have hceil : Nat.ceil (20 * (α - 1)) ≤ k :=
      le_trans (Nat.le_succ _) ((le_max_right _ _).trans hk)
    rw [timeScale_succ, le_div_iff₀ hd]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  let u : ℕ → H := fun k ↦
    (β k * √(s k) * timeScale α (k + 1)) • Mx k -
      (β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1)
  let my : ℕ → H := fun k ↦ (s k * timeScale α (k + 1)) • My k
  have hMx_term_le : ∀ j : ℕ, ‖(β j * √(s j) * timeScale α (j + 1)) • Mx j‖ ≤
      (2 / (α - 1)) * (s j * (j : ℝ) * ‖Mx j‖) := fun j ↦ by
    have hsj := halg.step_pos j
    have hβ0 := halg.beta_nonneg j
    have ht_nn := timeScale_nonneg hα (j + 1)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), timeScale_succ]
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (beta_mul_sqrt_le halg j)
      (div_nonneg (Nat.cast_nonneg j) hd.le)) (norm_nonneg (Mx j))
    rwa [show 2 * s j * ((j : ℝ) / (α - 1)) * ‖Mx j‖ =
      2 / (α - 1) * (s j * (j : ℝ) * ‖Mx j‖) by field_simp [hd.ne']] at hle
  have hu_sum : Summable (fun k ↦ ‖u k‖) := by
    have hprev : Summable (fun k ↦ ‖(β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1)‖) := by
      rw [← summable_nat_add_iff 1]
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ by simpa using hMx_term_le j) (herr.summable_Mx.mul_left _)
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_le _ _).trans (add_le_add (hMx_term_le k) le_rfl))
      ((herr.summable_Mx.mul_left (2 / (α - 1))).add hprev)
  have hmy_sum : Summable (fun k ↦ ‖my k‖) :=
    (herr.summable_My.mul_left (1 / (α - 1))).congr fun k ↦ by
      dsimp only [my]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (halg.step_nonneg k)
        (timeScale_nonneg hα (k + 1))), timeScale_succ]
      ring
  let Etilde : ℕ → ℝ := fun k ↦ detPartialEnergy f gradf x s β α xStar k +
    2 * s k ^ 2 * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2
  let v : ℕ → H := detLyapVec gradf x s β α xStar
  let M : ℕ → H := detCombinedErr Mx My s β α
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
  let c₀ : ℝ := Etilde k₀ + ∑' j, r₀ j
  have hc₀_nn : 0 ≤ c₀ := add_nonneg (hEtilde_nn k₀) (tsum_nonneg hr₀_nn)
  let c : ℝ := √(2 * c₀)
  let β_gron : ℕ → ℝ := fun i ↦ (if i = k₀ then 0 else 2 * ‖my (i - 1)‖) + 2 * ‖u i‖
  have hβ_gron_nn : ∀ i ≥ k₀, 0 ≤ β_gron i := fun i _ ↦ by
    dsimp only [β_gron]; split_ifs <;> positivity
  have hβ_gron_sum : Summable (fun i ↦ β_gron (i + k₀)) := by
    have hshift : Summable (fun i : ℕ ↦ if i + k₀ = k₀ then 0 else 2 * ‖my (i + k₀ - 1)‖) := by
      rw [← summable_nat_add_iff 1]
      refine (((summable_nat_add_iff k₀).2 hmy_sum).mul_left 2).congr fun i ↦ ?_
      rw [ite_eq_right_iff.2 fun h ↦ by omega, Nat.add_right_comm i 1 k₀, Nat.add_sub_cancel]
    exact hshift.add (((summable_nat_add_iff k₀).2 hu_sum).mul_left 2)
  have hv_tail := discrete_gronwall_quadratic_from (a := fun k ↦ ‖v k‖) (Real.sqrt_nonneg _)
    (fun _ _ ↦ norm_nonneg _) hβ_gron_nn hβ_gron_sum fun k hk ↦ by
      have hv_le : (1 / 2 : ℝ) * ‖v k‖ ^ 2 ≤ Etilde k := by
        dsimp only [Etilde, v]; rw [detPartialEnergy_apply]
        have h1 : 0 ≤ s k * timeScale α k ^ 2 * (f (x k) - f xStar) :=
          mul_nonneg (mul_nonneg (halg.step_nonneg k) (sq_nonneg (timeScale α k)))
            (sub_nonneg_of_mem_argminSet hxStar (x k))
        have h2 : 0 ≤ 2 * s k ^ 2 * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg (s k)))
            (timeScale_nonneg hα (k + 1))) (sq_nonneg ‖gradf (x k)‖)
        linarith
      have hmy_shift : 2 * ∑ j ∈ Finset.Ico k₀ k, ‖my j‖ * ‖v (j + 1)‖ =
          ∑ i ∈ Finset.Icc k₀ k, (if i = k₀ then 0 else 2 * ‖my (i - 1)‖) * ‖v i‖ := by
        rcases hk.eq_or_lt with rfl | hlt
        · simp
        · rw [show Finset.Icc k₀ k = insert k₀ (Finset.Ioc k₀ k) by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
            Finset.sum_insert (by simp : k₀ ∉ Finset.Ioc k₀ k),
            ite_eq_left rfl, zero_mul, zero_add, Finset.mul_sum]
          refine Finset.sum_bij (fun j _ ↦ j + 1)
            (fun j hj ↦ Finset.mem_Ioc.2 ⟨by have := (Finset.mem_Ico.1 hj).1; omega,
              (Finset.mem_Ico.1 hj).2⟩) (fun _ _ _ _ h ↦ by omega)
            (fun i hi ↦ ⟨i - 1, Finset.mem_Ico.2 ⟨Nat.le_pred_of_lt (Finset.mem_Ioc.1 hi).1,
              by have := (Finset.mem_Ioc.1 hi).2; omega⟩,
              by have := (Finset.mem_Ioc.1 hi).1; omega⟩)
            (fun j hj ↦ by
              rw [ite_eq_right_iff.2 fun h ↦ by have := (Finset.mem_Ico.1 hj).1; omega,
                Nat.add_sub_cancel]; ring)
      have hu_sub : 2 * ∑ j ∈ Finset.Ico k₀ k, ‖u j‖ * ‖v j‖ ≤
          ∑ i ∈ Finset.Icc k₀ k, 2 * ‖u i‖ * ‖v i‖ := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ 2 * ‖u i‖ * ‖v i‖)
          (fun j hj ↦ Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2.le⟩)
          (fun j _ _ ↦ by positivity)).trans' (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring))
      have hsum_gron : 2 * ∑ j ∈ Finset.Ico k₀ k, (‖my j‖ * ‖v (j + 1)‖ + ‖u j‖ * ‖v j‖) ≤
          ∑ i ∈ Finset.Icc k₀ k, β_gron i * ‖v i‖ := by
        rw [Finset.sum_add_distrib, mul_add]
        have hrhs : ∑ i ∈ Finset.Icc k₀ k, β_gron i * ‖v i‖ =
            ∑ i ∈ Finset.Icc k₀ k, (if i = k₀ then 0 else 2 * ‖my (i - 1)‖) * ‖v i‖ +
              ∑ i ∈ Finset.Icc k₀ k, 2 * ‖u i‖ * ‖v i‖ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [β_gron]; ring
        linarith
      linarith [htel k hk, Real.sq_sqrt (by positivity : 0 ≤ 2 * c₀)]
  let B : ℝ := max (c + ∑' i, β_gron (i + k₀)) (∑ j ∈ Finset.range k₀, ‖v j‖)
  have hB_nn : 0 ≤ B := (add_nonneg (Real.sqrt_nonneg _)
    (tsum_nonneg fun i ↦ hβ_gron_nn _ (Nat.le_add_left k₀ i))).trans (le_max_left _ _)
  have hv_bdd : ∀ k, ‖v k‖ ≤ B := fun k ↦ by
    by_cases hk : k₀ ≤ k
    · exact (hv_tail k hk).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j))
        (Finset.mem_range.2 (not_le.1 hk))).trans (le_max_right _ _)
  have hM_sum := detCombinedErr_norm_summable halg herr
  have hinner_sum : Summable (fun κ ↦ ⟪v (κ + 1), M κ⟫_ℝ) :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun κ ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hv_bdd (κ + 1)) (norm_nonneg (M κ))))
      (hM_sum.mul_left B)).of_abs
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
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by
    dsimp only [r]; exact add_nonneg (add_nonneg (hr₀_nn k) (mul_nonneg (norm_nonneg _) hB_nn))
      (mul_nonneg (norm_nonneg _) hB_nn)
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
      have hs_sub : Etilde (k + 1) ≤ Etilde k - (d_obj k + (qm k + g_grad k)) + r k := by
        dsimp only [d_obj, g_grad, r, r₀]; linarith [hstep_uncond k hk]
      exact hs_sub
  have hd_sum : Summable (fun n ↦ d_obj (n + k₀)) :=
    Summable.of_nonneg_of_le (fun n ↦ hd_nn _ (Nat.le_add_left k₀ n))
      (fun n ↦ le_add_of_nonneg_right (add_nonneg (hqm_nn _ (Nat.le_add_left k₀ n)) (hg_nn _)))
      hb_shift
  have hqm_sum : Summable (fun n ↦ qm (n + k₀)) :=
    Summable.of_nonneg_of_le (fun n ↦ hqm_nn _ (Nat.le_add_left k₀ n))
      (fun n ↦ le_trans (le_add_of_nonneg_right (hg_nn _))
        (le_add_of_nonneg_left (hd_nn _ (Nat.le_add_left k₀ n)))) hb_shift
  have hg_sum : Summable (fun n ↦ g_grad (n + k₀)) :=
    Summable.of_nonneg_of_le (fun n ↦ hg_nn _)
      (fun n ↦ le_trans (le_add_of_nonneg_left (hqm_nn _ (Nat.le_add_left k₀ n)))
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
        have := mul_self_le_mul_self (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : k + 1 ≤ 2 * k) : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ))
        nlinarith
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
    have ht2 : 2 ≤ timeScale α (k + 1) := by linarith [ht20_of_ge k hk_ge]
    have hqf := detQuadForm_ge_quarter_sub_two_mul_sq (halg.step_nonneg k) (halg.beta_nonneg k)
      (halg.beta_lt k).le ht2 (gradf (x k)) (gradf (y k))
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqf
        (mul_nonneg (halg.step_nonneg k) (by linarith : 0 ≤ timeScale α (k + 1))))
      (by positivity : 0 ≤ 4 * (α - 1) ^ 2)
    have ht_eq : 4 * (α - 1) ^ 2 * (s k * timeScale α (k + 1) *
        ((1 / 4 : ℝ) * s k * timeScale α (k + 1) * ‖gradf (y k)‖ ^ 2)) =
        s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2 := by
      rw [timeScale_succ]; field_simp [hd.ne']
    let Q := detQuadForm (s k) (β k) (timeScale α (k + 1)) (gradf (x k)) (gradf (y k))
    have hqm_def : qm k = s k * timeScale α (k + 1) * (Q + 2 * s k * ‖gradf (x k)‖ ^ 2) := rfl
    have hdiff_id : 4 * (α - 1) ^ 2 * (s k * timeScale α (k + 1) *
        (Q + 2 * s k * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2)) =
        4 * (α - 1) ^ 2 * qm k +
          8 * ((k : ℝ) - (α - 1)) * (s k ^ 2 * (k : ℝ) * ‖gradf (x k)‖ ^ 2) := by
      rw [hqm_def, timeScale_succ]; field_simp [hd.ne']; ring
    have hka : (k : ℝ) - (α - 1) ≤ (k : ℝ) := by linarith
    have h_extra : 8 * ((k : ℝ) - (α - 1)) * (s k ^ 2 * (k : ℝ) * ‖gradf (x k)‖ ^ 2) ≤
        8 * (s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hka (by positivity))
        (by positivity)).trans (le_of_eq (by ring))
    change s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2 ≤
      4 * (α - 1) ^ 2 * qm k + 8 * (s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2)
    linarith [show 4 * (α - 1) ^ 2 * (s k * timeScale α (k + 1) *
        (Q + 2 * s k * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2)) =
        s k * timeScale α (k + 1) * (Q + 2 * s k * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2) *
          (4 * (α - 1) ^ 2) by ring,
      show 4 * (α - 1) ^ 2 * (s k * timeScale α (k + 1) *
        ((1 / 4 : ℝ) * s k * timeScale α (k + 1) * ‖gradf (y k)‖ ^ 2)) =
        s k * timeScale α (k + 1) * ((1 / 4 : ℝ) * s k * timeScale α (k + 1) * ‖gradf (y k)‖ ^ 2) *
          (4 * (α - 1) ^ 2) by ring]
  have htail_zero : Tendsto (fun k : ℕ ↦ 2 * s k ^ 2 * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2)
      atTop (𝓝 0) := by
    have hsum_tail : Summable (fun k : ℕ ↦
        2 * s k ^ 2 * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le
        (fun j ↦ by have := timeScale_nonneg hα (j + 1 + 1); positivity) (fun j ↦ ?_)
        (((summable_nat_add_iff 1).2 hx_grad_sum).mul_left (2 / (α - 1)))
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
      have hj_sq : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hj_sq (by positivity : 0 ≤ (2 / (α - 1)) * s (j + 1) ^ 2))
        (sq_nonneg ‖gradf (x (j + 1))‖)
      rw [timeScale_succ]
      have heq1 : (2 / (α - 1)) * s (j + 1) ^ 2 * ((j + 1 : ℕ) : ℝ) *
          ‖gradf (x (j + 1))‖ ^ 2 =
          2 * s (j + 1) ^ 2 * (((j + 1 : ℕ) : ℝ) / (α - 1)) *
            ‖gradf (x (j + 1))‖ ^ 2 := by field_simp [hd.ne']
      linarith [show (2 / (α - 1)) * s (j + 1) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 *
          ‖gradf (x (j + 1))‖ ^ 2 =
        (2 / (α - 1)) * (s (j + 1) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 *
          ‖gradf (x (j + 1))‖ ^ 2) by ring]
    exact hsum_tail.tendsto_atTop_zero
  obtain ⟨ltilde, hEtilde_tendsto⟩ := hEtilde_lim
  have hpart_lim : Tendsto (detPartialEnergy f gradf x s β α xStar) atTop (𝓝 ltilde) := by
    have hsub := hEtilde_tendsto.sub htail_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by dsimp only [Etilde]; ring
  have htail_inner_lim : Tendsto (fun k : ℕ ↦ ∑' κ : ℕ,
      ⟪v (κ + k + 1), M (κ + k)⟫_ℝ) atTop (𝓝 0) := by
    have hsplit : ∀ k : ℕ, ∑' κ : ℕ, ⟪v (κ + k + 1), M (κ + k)⟫_ℝ =
        ∑' κ : ℕ, ⟪v (κ + 1), M κ⟫_ℝ - ∑ κ ∈ Finset.range k, ⟪v (κ + 1), M κ⟫_ℝ := fun k ↦ by
      linarith [hinner_sum.sum_add_tsum_nat_add k]
    simp_rw [hsplit]
    rw [← sub_self (∑' κ : ℕ, ⟪v (κ + 1), M κ⟫_ℝ)]
    exact tendsto_const_nhds.sub hinner_sum.hasSum.tendsto_sum_nat
  have hE_lim : ∃ l : ℝ, Tendsto (detEnergy f gradf x Mx My s β α xStar) atTop (𝓝 l) := by
    rw [detEnergy_def]
    exact ⟨ltilde, by simpa only [sub_zero] using hpart_lim.sub htail_inner_lim⟩
  obtain ⟨Ctilde, hCtilde⟩ := hEtilde_tendsto.bddAbove_range
  have hpart_bdd : ∃ C ≥ 0, ∀ k, detPartialEnergy f gradf x s β α xStar k ≤ C := by
    refine ⟨Ctilde, (hEtilde_nn 0).trans (hCtilde ⟨0, rfl⟩), fun k ↦ ?_⟩
    have hnn : 0 ≤ 2 * s k ^ 2 * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2 := by
      have := timeScale_nonneg hα (k + 1); positivity
    linarith [hCtilde ⟨k, rfl⟩, show Etilde k = detPartialEnergy f gradf x s β α xStar k +
      2 * s k ^ 2 * timeScale α (k + 1) * ‖gradf (x k)‖ ^ 2 from rfl]
  refine ⟨⟨B, hB_nn, hv_bdd⟩, hinner_sum, hE_lim, hpart_bdd, hx_grad_sum, hy_grad_sum,
    fun hα3 ↦ ?_⟩
  let cα : ℝ := (α - 3) / (α - 1) ^ 2
  have hcα_pos : 0 < cα := div_pos (sub_pos.2 hα3) (sq_pos_of_pos hd)
  rw [← summable_nat_add_iff k₀]
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (halg.step_nonneg _) (Nat.cast_nonneg _))
      (sub_nonneg_of_mem_argminSet hxStar _))
    (fun n ↦ ?_) (hd_sum.mul_left (1 / cα))
  have hlin := timeScale_sq_sub_ge_linear hα3 (hk₀_pos.trans (Nat.le_add_left k₀ n))
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show timeScale α (n + k₀ + 1) ^ 2 - timeScale α (n + k₀ + 1) -
      timeScale α (n + k₀) ^ 2 ≤ -(cα * ((n + k₀ : ℕ) : ℝ)) by dsimp only [cα]; linarith)
      (halg.step_nonneg (n + k₀))) (sub_nonneg_of_mem_argminSet hxStar (x (n + k₀)))
  have hle_d : cα * (s (n + k₀) * ((n + k₀ : ℕ) : ℝ) * (f (x (n + k₀)) - f xStar)) ≤
      d_obj (n + k₀) := by
    dsimp only [d_obj]; linarith [show s (n + k₀) * -(cα * ((n + k₀ : ℕ) : ℝ)) *
      (f (x (n + k₀)) - f xStar) =
      -(cα * (s (n + k₀) * ((n + k₀ : ℕ) : ℝ) * (f (x (n + k₀)) - f xStar))) by ring]
  have hmul2 := mul_le_mul_of_nonneg_left hle_d (by positivity : 0 ≤ 1 / cα)
  rwa [show 1 / cα * (cα * (s (n + k₀) * ((n + k₀ : ℕ) : ℝ) *
    (f (x (n + k₀)) - f xStar))) =
    s (n + k₀) * ((n + k₀ : ℕ) : ℝ) * (f (x (n + k₀)) - f xStar) by
      field_simp [hcα_pos.ne']] at hmul2

/-- Under the standing problem assumptions, deterministic error summability, and arbitrary
Hessian-driven damping `0 ≤ β k < 2 * √(s k)`, the Lyapunov vector `detLyapVec` is uniformly
bounded in norm, the error inner-product tail is summable, the full Lyapunov energy `detEnergy`
converges, and the partial Lyapunov energy `detPartialEnergy` is uniformly bounded above. -/
theorem detLyapVec_norm_bdd {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (herr : DetErrorSummable s Mx My) :
    (∃ B ≥ 0, ∀ k, ‖detLyapVec gradf x s β α xStar k‖ ≤ B) ∧
      Summable (fun κ ↦
        ⟪detLyapVec gradf x s β α xStar (κ + 1), detCombinedErr Mx My s β α κ⟫_ℝ) ∧
      (∃ l : ℝ, Tendsto (detEnergy f gradf x Mx My s β α xStar) atTop (𝓝 l)) ∧
      (∃ C ≥ 0, ∀ k, detPartialEnergy f gradf x s β α xStar k ≤ C) := by
  obtain ⟨h1, h2, h3, h4, _, _, _⟩ := uncond_lyap_dissip hprob halg hxStar herr
  exact ⟨h1, h2, h3, h4⟩

/-- Specialization of `detLyapVec_norm_bdd` to proportional Hessian-driven damping
`β k = η * √(s k) / 2` with `0 < η ≤ 1`. -/
theorem detLyapVec_norm_bdd_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α η : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) {xStar : H} (hxStar : xStar ∈ argminSet f)
    (herr : DetErrorSummable s Mx My) (_hη : 0 < η ∧ η ≤ 1)
    (_hβ : ∀ k, β k = η * √(s k) / 2) :
    (∃ B ≥ 0, ∀ k, ‖detLyapVec gradf x s β α xStar k‖ ≤ B) ∧
      Summable (fun κ ↦
        ⟪detLyapVec gradf x s β α xStar (κ + 1), detCombinedErr Mx My s β α κ⟫_ℝ) ∧
      (∃ l : ℝ, Tendsto (detEnergy f gradf x Mx My s β α xStar) atTop (𝓝 l)) ∧
      (∃ C ≥ 0, ∀ k, detPartialEnergy f gradf x s β α xStar k ≤ C) :=
  detLyapVec_norm_bdd hprob halg hxStar herr

end LyapunovBoundedness

/-! ### Objective Value and Gradient Convergence Guarantees -/

section ObjectiveAndGradientRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Objective suboptimality decay `f (x k) - f xStar = O(1 / (s k * k ^ 2))` under arbitrary
Hessian-driven damping `0 ≤ β k < 2 * √(s k)`. -/
theorem det_obj_rate_O {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    (∃ C ≥ 0, ∀ k ≥ 1, f (x k) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
      (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2)) := by
  obtain ⟨_, _, _, ⟨C₀, hC₀_nn, hE_bdd⟩⟩ := detLyapVec_norm_bdd hprob halg hxStar herr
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

/-- Specialization of `det_obj_rate_O` to proportional Hessian-driven damping
`β k = η * √(s k) / 2` with `0 < η ≤ 1`. -/
theorem det_obj_rate_O_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α η : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (_hη : 0 < η ∧ η ≤ 1)
    (_hβ : ∀ k, β k = η * √(s k) / 2) :
    (∃ C ≥ 0, ∀ k ≥ 1, f (x k) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
      (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2)) :=
  det_obj_rate_O hprob halg herr hxStar

private lemma grad_x_sq_summable_of_grad_y_sq_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    (hy_unw : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2)) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) := by
  have hMy_sq := summable_sq_of_nonneg_of_summable
    (fun k ↦ mul_nonneg (mul_nonneg (halg.step_nonneg k) (Nat.cast_nonneg k)) (norm_nonneg _))
    herr.summable_My
  have hx_shift : Summable (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) ^ 2 * ‖gradf (x (j + 2))‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((((summable_nat_add_iff 1).2 hy_unw).mul_left 32).add
        (((summable_nat_add_iff 1).2 hMy_sq).mul_left (8 * L ^ 2)))
    let k : ℕ := j + 1
    have hk1 : 1 ≤ k := Nat.le_add_left 1 j
    have hL_nn := hprob.hasLipschitzGrad.nonneg
    have hsk_nn := halg.step_nonneg k
    have hsL := halg.step_mul_L_le_one k
    have hlip := hprob.hasLipschitzGrad.lipschitz (x (k + 1)) (y k)
    rw [show x (k + 1) - y k = -(s k • (gradf (y k) + My k)) by rw [halg.x_step hk1]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hsk_nn] at hlip
    have hnorm_le : ‖gradf (x (k + 1))‖ ≤ 2 * ‖gradf (y k)‖ + L * s k * ‖My k‖ := by
      have htri1 : ‖gradf (x (k + 1))‖ ≤ ‖gradf (x (k + 1)) - gradf (y k)‖ + ‖gradf (y k)‖ := by
        simpa using norm_add_le (gradf (x (k + 1)) - gradf (y k)) (gradf (y k))
      nlinarith [mul_le_mul_of_nonneg_left (norm_add_le (gradf (y k)) (My k))
        (mul_nonneg hL_nn hsk_nn), norm_nonneg (gradf (y k))]
    have hsq_le :
        ‖gradf (x (k + 1))‖ ^ 2 ≤ 8 * ‖gradf (y k)‖ ^ 2 + 2 * (L * s k * ‖My k‖) ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg _) hnorm_le
      nlinarith [sq_nonneg (2 * ‖gradf (y k)‖ - L * s k * ‖My k‖)]
    have hk_sq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : k + 1 ≤ 2 * k) : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ))
      nlinarith
    change ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradf (x (k + 1))‖ ^ 2 ≤
      32 * ((k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) + 8 * L ^ 2 * (s k * (k : ℝ) * ‖My k‖) ^ 2
    linarith [mul_le_mul_of_nonneg_left hsq_le (sq_nonneg ((k + 1 : ℕ) : ℝ)),
      mul_le_mul_of_nonneg_right hk_sq
        (by positivity : 0 ≤ 8 * ‖gradf (y k)‖ ^ 2 + 2 * (L * s k * ‖My k‖) ^ 2),
      show 4 * (k : ℝ) ^ 2 * (8 * ‖gradf (y k)‖ ^ 2 + 2 * (L * s k * ‖My k‖) ^ 2) =
        32 * ((k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) + 8 * L ^ 2 * (s k * (k : ℝ) * ‖My k‖) ^ 2 by ring]
  exact (summable_nat_add_iff 2).1 hx_shift

/-- Unconditional weighted square-summability `∑ k, s k ^ 2 * k ^ 2 * ‖gradf (x k)‖ ^ 2 < ∞`
for arbitrary Hessian-driven damping `0 ≤ β k < 2 * √(s k)`. -/
theorem det_grad_x_sq_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) :=
  (uncond_lyap_dissip hprob halg hxStar herr).2.2.2.2.1

/-- Unconditional weighted square-summability `∑ k, s k ^ 2 * k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞`
for arbitrary Hessian-driven damping `0 ≤ β k < 2 * √(s k)`. -/
theorem det_grad_y_sq_summable_repaired {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) :=
  (uncond_lyap_dissip hprob halg hxStar herr).2.2.2.2.2.1

/-- When step-sizes are uniformly bounded away from zero (`0 < sMin ≤ s k`), weighted gradient
norms at both `y k` and `x k` satisfy `∑ k, s k * k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞`,
`∑ k, k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞`, and `∑ k, k ^ 2 * ‖gradf (x k)‖ ^ 2 < ∞` for arbitrary
Hessian-driven damping `0 ≤ β k < 2 * √(s k)`. -/
theorem det_grad_sq_summable_of_step_bddBelow {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α sMin : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hsMin : 0 < sMin) (hs_ge : ∀ k, sMin ≤ s k) :
    Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2) := by
  have hy_s2 := det_grad_y_sq_summable_repaired hprob halg herr hxStar
  have hy_s1 : Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ by have := halg.step_nonneg k; positivity) (fun k ↦ by
      have hsk_nn := halg.step_nonneg k
      linarith [le_mul_of_one_le_left
          (by positivity : 0 ≤ s k * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2)
          ((one_le_div hsMin).2 (hs_ge k)),
        show s k / sMin * (s k * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) =
          1 / sMin * (s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) by ring])
      (hy_s2.mul_left (1 / sMin))
  have hy_unw : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      linarith [le_mul_of_one_le_left (by positivity : 0 ≤ (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2)
          ((one_le_div hsMin).2 (hs_ge k)),
        show s k / sMin * ((k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) =
          1 / sMin * (s k * (k : ℝ) ^ 2 * ‖gradf (y k)‖ ^ 2) by ring])
      (hy_s1.mul_left (1 / sMin))
  exact ⟨hy_s1, hy_unw, grad_x_sq_summable_of_grad_y_sq_summable hprob halg herr hy_unw⟩

/-- For `α > 3`, the weighted suboptimality sequence `s k * k * (f (x k) - f xStar)` is summable
under arbitrary Hessian-driven damping `0 ≤ β k < 2 * √(s k)`. -/
theorem det_obj_weighted_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hα3 : 3 < α) :
    Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k) - f xStar)) :=
  (uncond_lyap_dissip hprob halg hxStar herr).2.2.2.2.2.2 hα3

/-- Specialization of `det_obj_weighted_summable` to proportional Hessian-driven damping
`β k = η * √(s k) / 2` with `0 < η ≤ 1`. -/
theorem det_obj_weighted_summable_of_eta {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α η : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hα3 : 3 < α) (_hη : 0 < η ∧ η ≤ 1)
    (_hβ : ∀ k, β k = η * √(s k) / 2) :
    Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k) - f xStar)) :=
  det_obj_weighted_summable hprob halg herr hxStar hα3

end ObjectiveAndGradientRates

end Papers.arxiv_2509_19561

end
