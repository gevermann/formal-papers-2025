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

public import Papers.arxiv_2509_19561.DeterministicRates
public import Papers.arxiv_2509_19561.DeterministicVelocity
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Papers.arxiv_2509_19561.AuxLemmas
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Iterate Weak Convergence and Combined Guarantees for I-IGAHD

Norm boundedness, anchor-distance convergence, Opial weak iterate convergence, and combined
convergence rate guarantees for the Inexact Inertial Gradient Algorithm with Hessian Driven
Damping (I-IGAHD) on real Hilbert spaces, formalized over canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».det_iterates_norm_bdd`: uniform norm boundedness of `x k - xStar`
  under supercritical viscous damping `α > 3` and constant step-size.
* `Papers.«arxiv-2509.19561».det_anchor_norm_tendsto`: existence of `lim_k ‖x k - xStar‖` for
  every global minimizer `xStar ∈ argminSet f`.
* `Papers.«arxiv-2509.19561».det_iterates_tendsto_weak`: weak convergence of the iterate sequence
  `x` in `WeakSpace ℝ H` to a global minimizer in `argminSet f`.
* `Papers.«arxiv-2509.19561».det_inexact_igahd_convergence`: combined deterministic objective,
  gradient, weighted suboptimality, velocity, and weak iterate convergence guarantees.
* `Papers.«arxiv-2509.19561».det_inexact_igahd_fast_convergence`,
  `Papers.«arxiv-2509.19561».det_inexact_igahd_fast_convergence_of_eta`: combined fast
  `o(1 / k ^ 2)` objective and `o(1 / k)` velocity guarantees under constant step-size and
  arbitrary `0 ≤ β k < 2 * √s₀` (and proportional specialization `β k = η * √(s k) / 2`).
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Set Topology
open scoped InnerProductSpace

/-! ### Iterate Boundedness and Anchor Distance Limit -/

section AnchorLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_gradf_nonneg_of_mem_argminSet {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {xStar : H} (hxStar : xStar ∈ argminSet f) (w : H) :
    0 ≤ ⟪w - xStar, gradf w⟫_ℝ := by
  have h1 := ConvexOn.add_inner_le_of_hasFDerivAt hprob.convexOn
    (hprob.hasLipschitzGrad.hasFDerivAt w) xStar
  have h2 : f xStar ≤ f w := (mem_argminSet_iff_forall_le.1 hxStar) w
  rw [show xStar - w = -(w - xStar) by abel, inner_neg_right, real_inner_comm] at h1
  linarith

private lemma three_point_anchor_succ (u v xStar : H) :
    (1 / 2 : ℝ) * ‖u - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖v - xStar‖ ^ 2 + (1 / 2 : ℝ) * ‖u - v‖ ^ 2 =
      -⟪u - xStar, v - u⟫_ℝ := by
  have h := norm_add_sq_real (u - xStar) (v - u)
  rw [show (u - xStar) + (v - u) = v - xStar by abel, norm_sub_rev v u] at h
  linarith

private lemma three_point_anchor_prev (v w xStar : H) :
    (1 / 2 : ℝ) * ‖v - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖w - xStar‖ ^ 2 + (1 / 2 : ℝ) * ‖v - w‖ ^ 2 =
      ⟪v - xStar, v - w⟫_ℝ := by
  have h := norm_sub_sq_real (v - xStar) (v - w)
  rw [show (v - xStar) - (v - w) = w - xStar by abel] at h
  linarith

/-- Under supercritical viscous damping `3 < α`, constant step-size `s k = s₀`, and proportional
Hessian-driven damping `β k = η * √(s k) / 2` (`0 < η ≤ 1`), the anchored iterate distance
`‖x k - xStar‖` is uniformly bounded for every `xStar ∈ argminSet f`. -/
theorem det_iterates_norm_bdd {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (herr : DetErrorSummable s Mx My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∃ C ≥ 0, ∀ k : ℕ, ‖x k - xStar‖ ≤ C := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hd : 0 < α - 1 := by linarith
  obtain ⟨⟨B, hB_nn, hv_bdd⟩, _, _, _⟩ :=
    detLyapVec_norm_bdd_of_eta hprob halg hxStar herr hη hβ
  obtain ⟨⟨M, hM_nn, hvel_bdd⟩, _⟩ :=
    det_vel_norm_bdd_of_eta hprob halg herr hxStar hα3 hs_const hβ
  obtain ⟨_, _, hx_grad_sq⟩ := det_grad_sq_summable_of_step_bddBelow hprob halg herr hxStar
    hs₀ (fun j ↦ (hs_const j).symm.le)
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
    have h1 := hvel_bdd (k + 1)
    rw [Nat.add_sub_cancel] at h1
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
  dsimp only [C]
  linarith [hv_bdd (k + 1)]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma x_sub_succ_decomp [AddCommGroup H] [Module ℝ H] {gradf : H → H}
    {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α L s₀ η : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (hs_const : ∀ k, s k = s₀)
    (hβ : ∀ k, β k = η * √(s k) / 2) {k : ℕ} (hk1 : 1 ≤ k) :
    let γ : ℝ := (η * √s₀ / 2) * √s₀
    x k - x (k + 1) = (y k - x (k + 1)) - alphaCoeff α k • (x k - x (k - 1)) +
      γ • (gradf (x k) - gradf (x (k - 1))) + (γ / (k : ℝ)) • gradf (x (k - 1)) +
      γ • (Mx k - Mx (k - 1)) + (γ / (k : ℝ)) • Mx (k - 1) := by
  dsimp only
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk1).ne'
  have hy := halg.y_step hk1
  rw [hβ k, hβ (k - 1), hs_const k, hs_const (k - 1)] at hy
  have hcoeff : η * √s₀ / 2 * √s₀ * (1 - 1 / (k : ℝ)) =
      η * √s₀ / 2 * √s₀ - η * √s₀ / 2 * √s₀ / (k : ℝ) := by field_simp [hk_ne]
  rw [hy, hcoeff]
  simp only [smul_add, smul_sub, sub_smul]
  abel

private lemma neg_inner_y_sub_succ_le {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α s₀ : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (hs_const : ∀ k, s k = s₀)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hk1 : 1 ≤ k) :
    -⟪x (k + 1) - xStar, y k - x (k + 1)⟫_ℝ ≤
      s₀ ^ 2 * ‖gradf (y k)‖ ^ 2 + s₀ ^ 2 * ⟪My k, gradf (y k)⟫_ℝ -
        s₀ * ⟪x (k + 1) - xStar, My k⟫_ℝ := by
  have hs₀ : 0 ≤ s₀ := hs_const 0 ▸ halg.step_nonneg 0
  have hyx : y k - x (k + 1) = s₀ • (gradf (y k) + My k) := by
    rw [halg.x_step hk1, hs_const k]; abel
  have hx_sub : x (k + 1) - xStar = (y k - xStar) - s₀ • gradf (y k) - s₀ • My k := by
    rw [halg.x_step hk1, hs_const k, smul_add]; abel
  have hmono := inner_gradf_nonneg_of_mem_argminSet hprob hxStar (y k)
  rw [hyx, real_inner_smul_right, inner_add_right]
  have hin : ⟪x (k + 1) - xStar, gradf (y k)⟫_ℝ =
      ⟪y k - xStar, gradf (y k)⟫_ℝ - s₀ * ‖gradf (y k)‖ ^ 2 - s₀ * ⟪My k, gradf (y k)⟫_ℝ := by
    rw [hx_sub, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  nlinarith

omit [InnerProductSpace ℝ H] in
private lemma summable_gradf_norm {gradf : H → H} {x : ℕ → H}
    (hgrad_sq : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2)) :
    Summable (fun k : ℕ ↦ ‖gradf (x k)‖) := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((hp.add ((summable_nat_add_iff 1).2 hgrad_sq)).mul_left (1 / 2 : ℝ))
  let k : ℕ := j + 1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
  have hsq : 0 ≤ (1 / (k : ℝ) - (k : ℝ) * ‖gradf (x k)‖) ^ 2 := sq_nonneg _
  have hexp : (1 / (k : ℝ) - (k : ℝ) * ‖gradf (x k)‖) ^ 2 =
      1 / (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2 - 2 * ‖gradf (x k)‖ := by
    field_simp [hk_ne]; ring
  change ‖gradf (x k)‖ ≤ (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * ‖gradf (x k)‖ ^ 2)
  linarith

private def anchorTheta (gradf : H → H) (x : ℕ → H) (s₀ η : ℝ) (xStar : H) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ‖x k - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - xStar‖ ^ 2 +
    ((η * √s₀ / 2) * √s₀) * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ

omit [InnerProductSpace ℝ H] in
private def anchorErr (gradf : H → H) (x y Mx My : ℕ → H) (α s₀ η C : ℝ) (k : ℕ) : ℝ :=
  let γ : ℝ := (η * √s₀ / 2) * √s₀
  (1 + γ) * ‖x k - x (k - 1)‖ ^ 2 + ((3 / 2 : ℝ) * γ) * ‖x (k + 1) - x k‖ ^ 2 +
    ((α + 1) * γ * C / (k : ℝ)) * ‖gradf (x (k - 1))‖ +
    (γ / 2) * ‖gradf (x k)‖ ^ 2 + (γ / 2) * ‖gradf (x (k - 1))‖ ^ 2 +
    ((3 / 2 : ℝ) * s₀ ^ 2) * ‖gradf (y k)‖ ^ 2 + ((1 / 2 : ℝ) * s₀ ^ 2) * ‖My k‖ ^ 2 +
    (s₀ * C) * ‖My k‖ + (γ * C) * ‖Mx k‖ + (2 * γ * C) * ‖Mx (k - 1)‖

private lemma inner_le_half_norm_sq_add (u v : H) :
    ⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hcs := real_inner_le_norm u v
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma neg_inner_le_half_norm_sq_add (u v : H) :
    -⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  simpa only [inner_neg_left, norm_neg] using inner_le_half_norm_sq_add (-u) v

omit [InnerProductSpace ℝ H] in
private lemma norm_add_sq_le_two_mul (u v : H) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hm := mul_self_le_mul_self (norm_nonneg _) (norm_add_le u v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma anchor_theta_step_le {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η C : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (hs_const : ∀ k, s k = s₀) (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hC_nn : 0 ≤ C)
    (hC : ∀ j : ℕ, ‖x j - xStar‖ ≤ C) {k : ℕ} (hk : Nat.ceil α + 1 ≤ k) :
    anchorTheta gradf x s₀ η xStar (k + 1) -
        alphaCoeff α k * anchorTheta gradf x s₀ η xStar k ≤
      anchorErr gradf x y Mx My α s₀ η C k := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hα0 : 0 ≤ α := by linarith [halg.alpha_ge_three]
  have hk1 : 1 ≤ k := (Nat.le_add_left 1 _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
  have hαk : α ≤ (k : ℝ) := (Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ k))
  have hαc_nn : 0 ≤ alphaCoeff α k := alphaCoeff_nonneg_of_le hαk
  have hαc_le1 : alphaCoeff α k ≤ 1 := alphaCoeff_le_one hα0 k
  let γ : ℝ := (η * √s₀ / 2) * √s₀
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; have := hη.1; positivity
  let h : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * ‖x j - xStar‖ ^ 2
  have hC_le (j : ℕ) (w : H) : ⟪x j - xStar, w⟫_ℝ ≤ C * ‖w‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg w))
  have hC_neg (j : ℕ) (w : H) : -⟪x j - xStar, w⟫_ℝ ≤ C * ‖w‖ := by
    simpa only [inner_neg_right, norm_neg] using hC_le j (-w)
  have h3_succ : h (k + 1) - h k =
      -(1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 - ⟪x (k + 1) - xStar, x k - x (k + 1)⟫_ℝ := by
    dsimp only [h]; linarith [three_point_anchor_succ (x (k + 1)) (x k) xStar]
  have h3_prev := three_point_anchor_prev (x k) (x (k - 1)) xStar
  have hx_dec := x_sub_succ_decomp halg hs_const hβ hk1; dsimp only at hx_dec
  have hin_dec : ⟪x (k + 1) - xStar, x k - x (k + 1)⟫_ℝ =
      ⟪x (k + 1) - xStar, y k - x (k + 1)⟫_ℝ -
        alphaCoeff α k * ⟪x (k + 1) - xStar, x k - x (k - 1)⟫_ℝ +
        γ * ⟪x (k + 1) - xStar, gradf (x k) - gradf (x (k - 1))⟫_ℝ +
        (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, gradf (x (k - 1))⟫_ℝ +
        γ * ⟪x (k + 1) - xStar, Mx k - Mx (k - 1)⟫_ℝ +
        (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, Mx (k - 1)⟫_ℝ := by
    rw [hx_dec, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
      inner_sub_right]
    simp only [real_inner_smul_right]; rfl
  have hvel_in : ⟪x (k + 1) - xStar, x k - x (k - 1)⟫_ℝ =
      (h k - h (k - 1)) + ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 +
        ⟪x (k + 1) - x k, x k - x (k - 1)⟫_ℝ) := by
    rw [show x (k + 1) - xStar = (x k - xStar) + (x (k + 1) - x k) by abel, inner_add_left]
    dsimp only [h]; linarith
  have hgrad_diff : ⟪x (k + 1) - xStar, gradf (x k) - gradf (x (k - 1))⟫_ℝ =
      ⟪x k - xStar, gradf (x k)⟫_ℝ - ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ +
        ⟪x (k + 1) - x k, gradf (x k)⟫_ℝ - ⟪x (k + 1) - x (k - 1), gradf (x (k - 1))⟫_ℝ := by
    rw [inner_sub_right,
      show ⟪x (k + 1) - xStar, gradf (x k)⟫_ℝ =
        ⟪(x k - xStar) + (x (k + 1) - x k), gradf (x k)⟫_ℝ by congr 1; abel,
      show ⟪x (k + 1) - xStar, gradf (x (k - 1))⟫_ℝ =
        ⟪(x (k - 1) - xStar) + (x (k + 1) - x (k - 1)), gradf (x (k - 1))⟫_ℝ by congr 1; abel,
      inner_add_left, inner_add_left]
    ring
  have hlin_prev : alphaCoeff α k * (γ * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ) =
      γ * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ -
        (α * γ / (k : ℝ)) * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ := by
    rw [alphaCoeff_of_pos α hk1]; ring
  have hid : anchorTheta gradf x s₀ η xStar (k + 1) -
      alphaCoeff α k * anchorTheta gradf x s₀ η xStar k =
      (-(1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 +
        alphaCoeff α k * ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 +
          ⟪x (k + 1) - x k, x k - x (k - 1)⟫_ℝ)) +
      ((α * γ / (k : ℝ)) * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ -
        (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, gradf (x (k - 1))⟫_ℝ) +
      (-(γ * ⟪x (k + 1) - x k, gradf (x k)⟫_ℝ)) +
      (γ * ⟪x (k + 1) - x (k - 1), gradf (x (k - 1))⟫_ℝ) +
      (-⟪x (k + 1) - xStar, y k - x (k + 1)⟫_ℝ) +
      (-(γ * ⟪x (k + 1) - xStar, Mx k - Mx (k - 1)⟫_ℝ) -
        (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, Mx (k - 1)⟫_ℝ) := by
    dsimp only [anchorTheta]; rw [Nat.add_sub_cancel]
    change (h (k + 1) - h k + γ * ⟪x k - xStar, gradf (x k)⟫_ℝ) -
      alphaCoeff α k * (h k - h (k - 1) + γ * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ) = _
    rw [mul_add, hlin_prev, h3_succ, hin_dec, hvel_in, hgrad_diff]; ring
  have hb_vel : -(1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 +
      alphaCoeff α k * ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 +
        ⟪x (k + 1) - x k, x k - x (k - 1)⟫_ℝ) ≤ ‖x k - x (k - 1)‖ ^ 2 := by
    have hyoung : (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 + ⟪x (k + 1) - x k, x k - x (k - 1)⟫_ℝ ≤
        ‖x k - x (k - 1)‖ ^ 2 + (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 := by
      linarith [inner_le_half_norm_sq_add (x (k + 1) - x k) (x k - x (k - 1))]
    linarith [mul_le_mul_of_nonneg_left hyoung hαc_nn, mul_le_mul_of_nonneg_right hαc_le1
      (by positivity : 0 ≤ ‖x k - x (k - 1)‖ ^ 2 + (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2)]
  have hb_inv_grad : (α * γ / (k : ℝ)) * ⟪x (k - 1) - xStar, gradf (x (k - 1))⟫_ℝ -
      (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, gradf (x (k - 1))⟫_ℝ ≤
      ((α + 1) * γ * C / (k : ℝ)) * ‖gradf (x (k - 1))‖ := by
    have hm1 := mul_le_mul_of_nonneg_left (hC_le (k - 1) (gradf (x (k - 1))))
      (by positivity : 0 ≤ α * γ / (k : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left (hC_neg (k + 1) (gradf (x (k - 1))))
      (by positivity : 0 ≤ γ / (k : ℝ))
    linarith [show (α * γ / (k : ℝ)) * (C * ‖gradf (x (k - 1))‖) +
      (γ / (k : ℝ)) * (C * ‖gradf (x (k - 1))‖) =
        ((α + 1) * γ * C / (k : ℝ)) * ‖gradf (x (k - 1))‖ by ring]
  have hb_gk : -(γ * ⟪x (k + 1) - x k, gradf (x k)⟫_ℝ) ≤
      (γ / 2) * ‖x (k + 1) - x k‖ ^ 2 + (γ / 2) * ‖gradf (x k)‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left
      (neg_inner_le_half_norm_sq_add (x (k + 1) - x k) (gradf (x k))) hγ_nn]
  have hb_gk_prev : γ * ⟪x (k + 1) - x (k - 1), gradf (x (k - 1))⟫_ℝ ≤
      γ * ‖x (k + 1) - x k‖ ^ 2 + γ * ‖x k - x (k - 1)‖ ^ 2 +
        (γ / 2) * ‖gradf (x (k - 1))‖ ^ 2 := by
    have hy0 := inner_le_half_norm_sq_add (x (k + 1) - x (k - 1)) (gradf (x (k - 1)))
    have hsq2 : ‖x (k + 1) - x (k - 1)‖ ^ 2 ≤
        2 * ‖x (k + 1) - x k‖ ^ 2 + 2 * ‖x k - x (k - 1)‖ ^ 2 := by
      rw [show x (k + 1) - x (k - 1) = (x (k + 1) - x k) + (x k - x (k - 1)) by abel]
      exact norm_add_sq_le_two_mul _ _
    linarith [mul_le_mul_of_nonneg_left (by linarith :
      ⟪x (k + 1) - x (k - 1), gradf (x (k - 1))⟫_ℝ ≤
        ‖x (k + 1) - x k‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖gradf (x (k - 1))‖ ^ 2) hγ_nn]
  have hb_y : -⟪x (k + 1) - xStar, y k - x (k + 1)⟫_ℝ ≤
      ((3 / 2 : ℝ) * s₀ ^ 2) * ‖gradf (y k)‖ ^ 2 + ((1 / 2 : ℝ) * s₀ ^ 2) * ‖My k‖ ^ 2 +
        (s₀ * C) * ‖My k‖ := by
    linarith [neg_inner_y_sub_succ_le hprob halg hs_const hxStar hk1,
      mul_le_mul_of_nonneg_left (inner_le_half_norm_sq_add (My k) (gradf (y k))) (sq_nonneg s₀),
      mul_le_mul_of_nonneg_left (hC_neg (k + 1) (My k)) hs₀.le]
  have hb_err : -(γ * ⟪x (k + 1) - xStar, Mx k - Mx (k - 1)⟫_ℝ) -
      (γ / (k : ℝ)) * ⟪x (k + 1) - xStar, Mx (k - 1)⟫_ℝ ≤
      (γ * C) * ‖Mx k‖ + (2 * γ * C) * ‖Mx (k - 1)‖ := by
    have hMx_diff := (hC_neg (k + 1) (Mx k - Mx (k - 1))).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC_nn)
    have hdiv_le : γ / (k : ℝ) ≤ γ := div_le_self hγ_nn (by exact_mod_cast hk1)
    have hm := mul_le_mul_of_nonneg_left (hC_neg (k + 1) (Mx (k - 1)))
      (by positivity : 0 ≤ γ / (k : ℝ))
    have hm2 := mul_le_mul_of_nonneg_right hdiv_le (by positivity : 0 ≤ C * ‖Mx (k - 1)‖)
    linarith [mul_le_mul_of_nonneg_left hMx_diff hγ_nn]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    hb_vel hb_inv_grad) hb_gk) hb_gk_prev) hb_y) hb_err
  exact (hid.trans_le hsum).trans_eq (by dsimp only [anchorErr, γ]; ring)

private lemma anchor_err_weighted_summable {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η C : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (herr : DetErrorSummable s Mx My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    {xStar : H} (hxStar : xStar ∈ argminSet f) (hC_nn : 0 ≤ C) :
    Summable (fun k : ℕ ↦ (k : ℝ) * anchorErr gradf x y Mx My α s₀ η C k) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hα0 : 0 ≤ α := by linarith
  let γ : ℝ := (η * √s₀ / 2) * √s₀
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; have := hη.1; positivity
  have hv_sq := det_vel_sq_summable_of_eta hprob halg herr hxStar hα3 hs_const hβ
  obtain ⟨_, hy_grad_sq, hx_grad_sq⟩ := det_grad_sq_summable_of_step_bddBelow hprob halg herr
    hxStar hs₀ (fun j ↦ (hs_const j).symm.le)
  have hx_grad_norm := summable_gradf_norm hx_grad_sq
  have hMy_k : Summable (fun k : ℕ ↦ (k : ℝ) * ‖My k‖) :=
    ((herr.summable_My.congr fun k ↦ by rw [hs_const k]).mul_left (1 / s₀)).congr
      fun k ↦ by field_simp [hs₀.ne']
  have hMx_k : Summable (fun k : ℕ ↦ (k : ℝ) * ‖Mx k‖) :=
    ((herr.summable_Mx.congr fun k ↦ by rw [hs_const k]).mul_left (1 / s₀)).congr
      fun k ↦ by field_simp [hs₀.ne']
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
  have hs10 := ((summable_nat_add_iff 1).2 hMx_k).mul_left (4 * γ * C)
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
    (((((((((hs1.add hs2).add hs3).add hs4).add hs5).add hs6).add hs7).add hs8).add hs9).add hs10)
  · dsimp only [anchorErr]; positivity
  · let k : ℕ := j + 2
    have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [k]; omega : 1 ≤ k)
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk_le_succ : (k : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp only [k]; omega : k ≤ j + 3)
    have hk_le_2prev : (k : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp only [k]; omega : k ≤ 2 * (j + 1))
    have hprev_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 j
    have hk_le_2prev_sq : (k : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hscale {a b c d : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
        a * (c * d) ≤ c * (b * d) :=
      (le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab hd) hc)
    have ht1 : (k : ℝ) * ((1 + γ) * ‖x k - x (k - 1)‖ ^ 2) =
        (1 + γ) * ((k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) := by ring
    have ht2 : (k : ℝ) * (((3 / 2 : ℝ) * γ) * ‖x (k + 1) - x k‖ ^ 2) ≤
        ((3 / 2 : ℝ) * γ) * (((j + 3 : ℕ) : ℝ) * ‖x (j + 3) - x (j + 3 - 1)‖ ^ 2) := by
      simpa only [show x (j + 3) - x (j + 3 - 1) = x (k + 1) - x k from rfl] using
        hscale hk_le_succ (by positivity) (sq_nonneg _)
    have ht3 : (k : ℝ) * (((α + 1) * γ * C / (k : ℝ)) * ‖gradf (x (k - 1))‖) =
        ((α + 1) * γ * C) * ‖gradf (x (j + 1))‖ := by
      rw [show k - 1 = j + 1 from rfl]; field_simp [hk_ne]
    have ht4 := hscale hk_sq (by positivity : 0 ≤ γ / 2) (sq_nonneg ‖gradf (x k)‖)
    have ht5 : (k : ℝ) * ((γ / 2) * ‖gradf (x (k - 1))‖ ^ 2) ≤
        γ * (((j + 1 : ℕ) : ℝ) ^ 2 * ‖gradf (x (j + 1))‖ ^ 2) := by
      rw [show k - 1 = j + 1 from rfl]
      exact (hscale hk_le_2prev_sq (by positivity) (sq_nonneg _)).trans_eq (by ring)
    have ht6 := hscale hk_sq (by positivity : 0 ≤ (3 / 2 : ℝ) * s₀ ^ 2) (sq_nonneg ‖gradf (y k)‖)
    have ht7 := hscale hk_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * s₀ ^ 2) (sq_nonneg ‖My k‖)
    have ht8 : (k : ℝ) * ((s₀ * C) * ‖My k‖) = (s₀ * C) * ((k : ℝ) * ‖My k‖) := by ring
    have ht9 : (k : ℝ) * ((γ * C) * ‖Mx k‖) = (γ * C) * ((k : ℝ) * ‖Mx k‖) := by ring
    have ht10 : (k : ℝ) * ((2 * γ * C) * ‖Mx (k - 1)‖) ≤
        (4 * γ * C) * (((j + 1 : ℕ) : ℝ) * ‖Mx (j + 1)‖) := by
      rw [show k - 1 = j + 1 from rfl]
      exact (hscale hk_le_2prev (by positivity) (norm_nonneg _)).trans_eq (by ring)
    dsimp only [anchorErr]
    simp only [mul_add]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add ht1.le ht2) ht3.le) ht4) ht5) ht6) ht7) ht8.le) ht9.le) ht10

/-- Under supercritical viscous damping `3 < α`, constant step-size `s k = s₀`, and proportional
Hessian-driven damping `β k = η * √(s k) / 2` (`0 < η ≤ 1`), the anchored distance sequence
`‖x k - xStar‖` converges as `k → ∞` for every global minimizer `xStar ∈ argminSet f`. -/
theorem det_anchor_norm_tendsto {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (herr : DetErrorSummable s Mx My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    {xStar : H} (hxStar : xStar ∈ argminSet f) :
    ∃ r : ℝ, Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (𝓝 r) := by
  have hs₀ : 0 < s₀ := hs_const 0 ▸ halg.step_pos 0
  have hα0 : 0 ≤ α := by linarith
  obtain ⟨C, hC_nn, hC⟩ := det_iterates_norm_bdd hprob halg herr hα3 hs_const hη hβ hxStar
  let γ : ℝ := (η * √s₀ / 2) * √s₀
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; have := hη.1; positivity
  let h : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖x k - xStar‖ ^ 2
  let θ : ℕ → ℝ := anchorTheta gradf x s₀ η xStar
  let e : ℕ → ℝ := anchorErr gradf x y Mx My α s₀ η C
  let k₀ : ℕ := Nat.ceil α + 1
  have hk₀_ge1 : 1 ≤ k₀ := Nat.le_add_left 1 _
  have he_nn : ∀ k : ℕ, 0 ≤ e k := fun k ↦ by
    dsimp only [e, anchorErr]; have := hη.1; positivity
  have he_sum : Summable (fun j : ℕ ↦ ((j + k₀ : ℕ) : ℝ) * e (j + k₀)) :=
    (summable_nat_add_iff k₀).2
      (anchor_err_weighted_summable hprob halg herr hα3 hs_const hη hβ hxStar hC_nn)
  let a : ℕ → ℝ := fun k ↦ max (θ k) 0
  obtain ⟨ha_shift, _⟩ := summable_and_tendsto_mul_zero_of_le_from hk₀_ge1 halg.alpha_gt_one
    (a := a) (ω := e) (fun _ _ ↦ le_max_right _ _) (fun k _ ↦ he_nn k)
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := hk₀_ge1.trans hk
      have hαk : α ≤ (k : ℝ) :=
        (Nat.le_ceil α).trans (by exact_mod_cast (by omega : Nat.ceil α ≤ k))
      have hαc_nn : 0 ≤ alphaCoeff α k := alphaCoeff_nonneg_of_le hαk
      have hstep := anchor_theta_step_le hprob halg hs_const hη hβ hxStar hC_nn hC hk
      have hθ_le : θ (k + 1) ≤ (1 - α / (k : ℝ)) * a k + e k := by
        rw [← alphaCoeff_of_pos α hk1]
        have hm := mul_le_mul_of_nonneg_left (le_max_left (θ k) 0) hαc_nn
        dsimp only [a, θ, e] at hstep hm ⊢
        linarith
      refine max_le hθ_le ?_
      rw [← alphaCoeff_of_pos α hk1]
      exact add_nonneg (mul_nonneg hαc_nn (le_max_right _ _)) (he_nn k))
    he_sum
  have ha_succ_sum : Summable (fun k : ℕ ↦ a (k + 1)) :=
    (summable_nat_add_iff 1).2 ((summable_nat_add_iff k₀).1 ha_shift)
  obtain ⟨_, l, hl⟩ := summable_and_tendsto_of_sub_add_le (a := h) (b := fun _ ↦ 0)
    (β := fun k ↦ a (k + 1))
    ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ by dsimp only [h]; positivity⟩
    (fun _ ↦ le_rfl) (fun _ ↦ le_max_right _ _) ha_succ_sum
    (fun k ↦ by
      have hmono := inner_gradf_nonneg_of_mem_argminSet hprob hxStar (x k)
      have hθ_ge : h (k + 1) - h k ≤ θ (k + 1) := by
        have hm := mul_nonneg hγ_nn hmono
        dsimp only [θ, anchorTheta, h, γ] at hm ⊢
        rw [Nat.add_sub_cancel]
        linarith
      linarith [hθ_ge.trans (le_max_left (θ (k + 1)) 0)])
  refine ⟨√(2 * l), ((Real.continuous_sqrt.tendsto (2 * l)).comp (hl.const_mul 2)).congr
    fun k ↦ ?_⟩
  dsimp only [Function.comp_def, h]
  rw [show 2 * (1 / 2 * ‖x k - xStar‖ ^ 2) = ‖x k - xStar‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

end AnchorLimit

/-! ### Opial Weak Convergence of Iterates -/

section WeakConvergence

/-- Under supercritical viscous damping `3 < α`, constant step-size `s k = s₀`, and proportional
Hessian-driven damping `β k = η * √(s k) / 2` (`0 < η ≤ 1`) on a real Hilbert space `H`, the
iterate sequence `x` of I-IGAHD converges weakly to a global minimizer in `argminSet f`. -/
theorem det_iterates_tendsto_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (herr : DetErrorSummable s Mx My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2) :
    ∃ xLim ∈ argminSet f,
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xLim)) := by
  refine tendsto_weak_of_opial hprob.nonempty_argminSet (fun z φ hφ hw ↦ ?_)
    (fun z hz ↦ det_anchor_norm_tendsto hprob halg herr hα3 hs_const hη hβ hz)
  obtain ⟨xStar₀, hxStar₀⟩ := hprob.nonempty_argminSet
  have hfast := (det_fast_rates_of_eta hprob halg herr hxStar₀ hα3 hs_const hβ).1
  have hf_zero : Tendsto (fun k : ℕ ↦ f (x k) - f xStar₀) atTop (𝓝 0) :=
    squeeze_zero'
      (Filter.Eventually.of_forall fun k ↦ sub_nonneg_of_mem_argminSet hxStar₀ (x k))
      (eventually_atTop.2 ⟨1, fun k hk ↦ by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact le_mul_of_one_le_left (sub_nonneg_of_mem_argminSet hxStar₀ (x k)) (by nlinarith)⟩)
      hfast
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
      ⟨x (φ (m + N)), by
        change f (x (φ (m + N))) ≤ f xStar₀ + δ
        linarith [hN (m + N) (Nat.le_add_left N m)], rfl⟩
    have hw_shift : Tendsto (fun m : ℕ ↦ toWeakSpace ℝ H (x (φ (m + N)))) atTop
        (𝓝 (toWeakSpace ℝ H z)) := (tendsto_add_atTop_iff_nat N).2 hw
    obtain ⟨w, hwC, hw_eq⟩ :=
      hweak_closed.mem_of_tendsto hw_shift (Filter.Eventually.of_forall hmem)
    exact (toWeakSpace ℝ H).injective hw_eq ▸ hwC
  exact mem_argminSet_iff_forall_le.2 fun w ↦
    hfz_le.trans (mem_argminSet_iff_forall_le.1 hxStar₀ w)

end WeakConvergence

/-! ### Combined Deterministic Convergence Theorems -/

section MasterTheorems

/-- **Combined deterministic convergence guarantees for I-IGAHD:** under the standing convex
`L`-smooth assumptions on a real Hilbert space `H`, the I-IGAHD recurrence with nonincreasing
step-sizes `s k ∈ (0, 1 / L]`, proportional Hessian-driven damping `β k = η * √(s k) / 2`
(`0 < η ≤ 1`), and weighted error summability `DetErrorSummable s Mx My`:
1. Objective suboptimality satisfies `f (x k) - f xStar = O(1 / (s k * k ^ 2))`.
2. Extrapolated gradients satisfy `∑ k, s k ^ 2 * k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞` unconditionally,
   and if `0 < ⨅ k, s k` then `∑ k, s k * k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞`,
   `∑ k, k ^ 2 * ‖gradf (x k)‖ ^ 2 < ∞`, and `∑ k, k ^ 2 * ‖gradf (y k)‖ ^ 2 < ∞`.
3. If `3 < α`, then `∑ k, s k * k * (f (x k) - f xStar) < ∞`.
4. If `3 < α` and `s k = s₀` is constant, then `(k * ‖x k - x (k - 1)‖)` is bounded above,
   `∑ k, k * ‖x k - x (k - 1)‖ ^ 2 < ∞`, and `x` converges weakly to a minimizer in `argminSet f`.
-/
theorem det_inexact_igahd_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α η : ℝ}
    (halg : IsInexactIGAHD gradf x y Mx My s β α L) (herr : DetErrorSummable s Mx My)
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2) :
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
  refine ⟨fun xStar hxStar ↦ det_obj_rate_O_of_eta hprob halg herr hxStar hη hβ,
    det_grad_y_sq_summable_repaired hprob halg herr hxStar₀,
    fun h_inf ↦ ?_,
    fun hα3 xStar hxStar ↦ det_obj_weighted_summable_of_eta hprob halg herr hxStar hα3 hη hβ,
    fun hα3 s₀ hs_const ↦
      ⟨(det_vel_norm_bdd_of_eta hprob halg herr hxStar₀ hα3 hs_const hβ).2,
        det_vel_sq_summable_of_eta hprob halg herr hxStar₀ hα3 hs_const hβ,
        det_iterates_tendsto_weak hprob halg herr hα3 hs_const hη hβ⟩⟩
  have hbdd : BddBelow (Set.range s) := ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ halg.step_nonneg k⟩
  obtain ⟨hs1, hy, hx⟩ := det_grad_sq_summable_of_step_bddBelow hprob halg herr hxStar₀
    h_inf (ciInf_le hbdd)
  exact ⟨hs1, hx, hy⟩

/-- **Fast deterministic `o(1 / k ^ 2)` objective and `o(1 / k)` velocity convergence:** under
supercritical viscous damping `3 < α`, constant step-size `s k = s₀`, arbitrary Hessian-driven
damping `0 ≤ β k < 2 * √s₀`, and weighted error summability `DetErrorSummable s Mx My`, both
`f (x k) - f xStar = o(1 / k ^ 2)` (for every `xStar ∈ argminSet f`) and
`‖x k - x (k - 1)‖ = o(1 / k)` hold as `k → ∞`. -/
theorem det_inexact_igahd_fast_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (herr : DetErrorSummable s Mx My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀) :
    (∀ xStar ∈ argminSet f,
        Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (f (x k) - f xStar)) atTop (𝓝 0) ∧
          (fun k : ℕ ↦ f (x k) - f xStar) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) atTop (𝓝 0) ∧
      (fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨xStar₀, hxStar₀⟩ := hprob.nonempty_argminSet
  obtain ⟨_, hvel_lim, _, hvel_o⟩ :=
    det_fast_rates hprob halg herr hxStar₀ hα3 hs_const
  refine ⟨fun xStar hxStar ↦ ?_, hvel_lim, hvel_o⟩
  obtain ⟨hobj_lim, _, hobj_o, _⟩ :=
    det_fast_rates hprob halg herr hxStar hα3 hs_const
  exact ⟨hobj_lim, hobj_o⟩

/-- Specialization of `det_inexact_igahd_fast_convergence` to proportional Hessian-driven damping
`β k = η * √(s k) / 2` (`0 ≤ η < 4` by `IsInexactIGAHD`) under constant step-size `s k = s₀`. -/
theorem det_inexact_igahd_fast_convergence_of_eta {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L) {x y Mx My : ℕ → H} {s β : ℕ → ℝ}
    {α s₀ η : ℝ} (halg : IsInexactIGAHD gradf x y Mx My s β α L)
    (herr : DetErrorSummable s Mx My) (hα3 : 3 < α) (hs_const : ∀ k, s k = s₀)
    (_hβ : ∀ k, β k = η * √(s k) / 2) :
    (∀ xStar ∈ argminSet f,
        Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (f (x k) - f xStar)) atTop (𝓝 0) ∧
          (fun k : ℕ ↦ f (x k) - f xStar) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) atTop (𝓝 0) ∧
      (fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) :=
  det_inexact_igahd_fast_convergence hprob halg herr hα3 hs_const

end MasterTheorems

end Papers.arxiv_2509_19561

end
