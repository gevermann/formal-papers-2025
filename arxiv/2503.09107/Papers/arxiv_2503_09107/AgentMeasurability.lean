module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling of
   Rumor Propagation in Large Populations with Network via Graphon Games", arXiv:2503.09107,
   https://arxiv.org/abs/2503.09107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09107.FBPDEOperators

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Agent-Index Measurability of Backward HJB and Forward KFP Trajectories

This module proves that the pointwise backward HJB solution `hjbAgentTrajectory G x zK zI t e`
and forward KFP distribution `agentStateTrajectory G x zK zI φ_opt t e` are measurable functions
of the agent label `x ∈ I = [0, 1]` under `HasStandingBoundsII`. All results are proved under
standard Lean axioms.

## Main declarations

- `measurable_hjbAgentTrajectory`: measurability of `x ↦ hjbAgentTrajectory G x zK zI t e` on `I`.
- `measurable_agentStateTrajectory`: measurability of `x ↦ agentStateTrajectory G x zK zI φ_opt t e`
  on `I` when driven by the optimal clamped feedback control from `hjbAgentTrajectory`.

## Source correspondence

Formalizes the measurability of the agent-indexed value functions and probability flows in the
continuum KFP-HJB system (Section `\label{sec:theory}`, Theorem `\label{existencetheorem}`) of
`arXiv:2503.09107` via Lipschitz dependence on the measurable agent parameter vector.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2503_09107

private lemma measurable_of_lipschitz_range {n : ℕ} {g : I → (Fin n → ℝ)}
    (hg : ∀ i, Measurable (fun x ↦ g x i)) {f : I → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x₁ x₂, |f x₁ - f x₂| ≤ C * ∑ i : Fin n, |g x₁ i - g x₂ i|) :
    Measurable f := by
  classical
  let h : Set.range g → ℝ := fun y ↦ f (Classical.choose y.2)
  have h_eq : ∀ x, h ⟨g x, ⟨x, rfl⟩⟩ = f x := fun x ↦ by
    have hx := Classical.choose_spec (⟨x, rfl⟩ : g x ∈ Set.range g)
    have h0 : |f (Classical.choose (⟨x, rfl⟩ : g x ∈ Set.range g)) - f x| ≤ 0 :=
      (hf _ x).trans (by simp [hx])
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have h_lip : LipschitzWith ((C * (n : ℝ)).toNNReal) h := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    let x₁ := Classical.choose y₁.2
    let x₂ := Classical.choose y₂.2
    have hx₁ : g x₁ = y₁.1 := Classical.choose_spec y₁.2
    have hx₂ : g x₂ = y₂.1 := Classical.choose_spec y₂.2
    calc |h y₁ - h y₂|
      _ ≤ C * ∑ i : Fin n, |g x₁ i - g x₂ i| := hf x₁ x₂
      _ ≤ C * ∑ _i : Fin n, dist y₁ y₂ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hC
          rw [hx₁, hx₂, ← Real.dist_eq]
          exact dist_le_pi_dist y₁.1 y₂.1 i
      _ = C * (n : ℝ) * dist y₁ y₂ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hg_meas : Measurable (fun x ↦ (⟨g x, ⟨x, rfl⟩⟩ : Set.range g)) :=
    Measurable.subtype_mk (measurable_pi_iff.mpr hg)
  have hcomp : f = h ∘ fun x ↦ (⟨g x, ⟨x, rfl⟩⟩ : Set.range g) := funext fun x ↦ (h_eq x).symm
  rw [hcomp]
  exact h_lip.continuous.measurable.comp hg_meas

private lemma abs_transitionRate_le {βS βK βI μK μI βBar μBar Abar φ zK zI : ℝ}
    (hβS0 : 0 ≤ βS) (hβK0 : 0 ≤ βK) (hβI0 : 0 ≤ βI) (hμK0 : 0 ≤ μK) (hμI0 : 0 ≤ μI)
    (hβS : βS ≤ βBar) (hβK : βK ≤ βBar) (hβI : βI ≤ βBar) (hμK : μK ≤ μBar) (hμI : μI ≤ μBar)
    (hφ : φ ∈ Icc 0 Abar) (hzK : zK ∈ Icc 0 Abar) (hzI : zI ∈ Icc 0 Abar)
    (e₁ e₂ : SKIRState) :
    |transitionRate βS βK βI μK μI φ zK zI e₁ e₂| ≤ 2 * βBar * Abar ^ 2 + μBar := by
  have hβBar : 0 ≤ βBar := hβS0.trans hβS
  have hμBar : 0 ≤ μBar := hμK0.trans hμK
  have hA : 0 ≤ Abar := hφ.1.trans hφ.2
  have h1 : βS * φ * zK ≤ βBar * Abar ^ 2 := by
    have : βS * φ ≤ βBar * Abar := by nlinarith [hφ.1, hφ.2]
    nlinarith [mul_nonneg hβS0 hφ.1, hzK.1, hzK.2]
  have h2 : βS * φ * zI ≤ βBar * Abar ^ 2 := by
    have : βS * φ ≤ βBar * Abar := by nlinarith [hφ.1, hφ.2]
    nlinarith [mul_nonneg hβS0 hφ.1, hzI.1, hzI.2]
  have h3 : βK * φ * zI ≤ βBar * Abar ^ 2 := by
    have : βK * φ ≤ βBar * Abar := by nlinarith [hφ.1, hφ.2]
    nlinarith [mul_nonneg hβK0 hφ.1, hzI.1, hzI.2]
  have h4 : βI * φ * zK ≤ βBar * Abar ^ 2 := by
    have : βI * φ ≤ βBar * Abar := by nlinarith [hφ.1, hφ.2]
    nlinarith [mul_nonneg hβI0 hφ.1, hzK.1, hzK.2]
  have hnn1 : 0 ≤ βS * φ * zK := mul_nonneg (mul_nonneg hβS0 hφ.1) hzK.1
  have hnn2 : 0 ≤ βS * φ * zI := mul_nonneg (mul_nonneg hβS0 hφ.1) hzI.1
  have hnn3 : 0 ≤ βK * φ * zI := mul_nonneg (mul_nonneg hβK0 hφ.1) hzI.1
  have hnn4 : 0 ≤ βI * φ * zK := mul_nonneg (mul_nonneg hβI0 hφ.1) hzK.1
  cases e₁ <;> cases e₂ <;> simp only [transitionRate_def, abs_zero, abs_neg]
  all_goals try positivity
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

private lemma abs_transitionRate_sub_params_le
    {βS₁ βK₁ βI₁ μK₁ μI₁ βS₂ βK₂ βI₂ μK₂ μI₂ Abar φ zK zI : ℝ}
    (hφ : φ ∈ Icc 0 Abar) (hzK : zK ∈ Icc 0 Abar) (hzI : zI ∈ Icc 0 Abar)
    (e₁ e₂ : SKIRState) :
    |transitionRate βS₁ βK₁ βI₁ μK₁ μI₁ φ zK zI e₁ e₂ -
      transitionRate βS₂ βK₂ βI₂ μK₂ μI₂ φ zK zI e₁ e₂| ≤
      (2 * Abar ^ 2 + 1) *
        (|βS₁ - βS₂| + |βK₁ - βK₂| + |βI₁ - βI₂| + |μK₁ - μK₂| + |μI₁ - μI₂|) := by
  have hA0 : 0 ≤ Abar := hφ.1.trans hφ.2
  have hφzK : |φ * zK| ≤ Abar ^ 2 := by
    rw [abs_mul, abs_of_nonneg hφ.1, abs_of_nonneg hzK.1]; nlinarith [hφ.1, hφ.2, hzK.1, hzK.2]
  have hφzI : |φ * zI| ≤ Abar ^ 2 := by
    rw [abs_mul, abs_of_nonneg hφ.1, abs_of_nonneg hzI.1]; nlinarith [hφ.1, hφ.2, hzI.1, hzI.2]
  have hφzKI : |φ * (zK + zI)| ≤ 2 * Abar ^ 2 := by
    rw [abs_mul, abs_of_nonneg hφ.1, abs_of_nonneg (add_nonneg hzK.1 hzI.1)]
    nlinarith [hφ.1, hφ.2, hzK.1, hzK.2, hzI.1, hzI.2]
  have hnn : 0 ≤ |βS₁ - βS₂| + |βK₁ - βK₂| + |βI₁ - βI₂| + |μK₁ - μK₂| + |μI₁ - μI₂| := by
    positivity
  have hdist : (2 * Abar ^ 2 + 1) *
      (|βS₁ - βS₂| + |βK₁ - βK₂| + |βI₁ - βI₂| + |μK₁ - μK₂| + |μI₁ - μI₂|) =
      (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| + (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| +
      (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| + (2 * Abar ^ 2 + 1) * |μK₁ - μK₂| +
      (2 * Abar ^ 2 + 1) * |μI₁ - μI₂| := by ring
  cases e₁ <;> cases e₂ <;> simp only [transitionRate_def, sub_self, abs_zero]
  all_goals try positivity
  all_goals rw [hdist]
  · rw [show -(βS₁ * φ * zK + βS₁ * φ * zI) - -(βS₂ * φ * zK + βS₂ * φ * zI) =
      -(φ * (zK + zI) * (βS₁ - βS₂)) by ring, abs_neg, abs_mul]
    have hm : |φ * (zK + zI)| * |βS₁ - βS₂| ≤ (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith [show 0 ≤ (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μK₁ - μK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μI₁ - μI₂| by positivity]
  · rw [show βS₁ * φ * zK - βS₂ * φ * zK = (φ * zK) * (βS₁ - βS₂) by ring, abs_mul]
    have hm : |φ * zK| * |βS₁ - βS₂| ≤ (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Abar]) (abs_nonneg _)
    linarith [show 0 ≤ (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μK₁ - μK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μI₁ - μI₂| by positivity]
  · rw [show βS₁ * φ * zI - βS₂ * φ * zI = (φ * zI) * (βS₁ - βS₂) by ring, abs_mul]
    have hm : |φ * zI| * |βS₁ - βS₂| ≤ (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Abar]) (abs_nonneg _)
    linarith [show 0 ≤ (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μK₁ - μK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μI₁ - μI₂| by positivity]
  · rw [show -(βK₁ * φ * zI + μK₁) - -(βK₂ * φ * zI + μK₂) =
      -((φ * zI) * (βK₁ - βK₂) + (μK₁ - μK₂)) by ring, abs_neg]
    have htri := abs_add_le ((φ * zI) * (βK₁ - βK₂)) (μK₁ - μK₂)
    rw [abs_mul] at htri
    have hle1 : |φ * zI| ≤ 2 * Abar ^ 2 + 1 := by linarith [sq_nonneg Abar]
    have hm : |φ * zI| * |βK₁ - βK₂| ≤ (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| :=
      mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
    linarith [show 0 ≤ (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μI₁ - μI₂| by positivity,
      show 0 ≤ 2 * Abar ^ 2 * |μK₁ - μK₂| by positivity]
  · rw [show βK₁ * φ * zI - βK₂ * φ * zI = (φ * zI) * (βK₁ - βK₂) by ring, abs_mul]
    have hm : |φ * zI| * |βK₁ - βK₂| ≤ (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Abar]) (abs_nonneg _)
    linarith [show 0 ≤ (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μK₁ - μK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μI₁ - μI₂| by positivity]
  · linarith [show 0 ≤ (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μI₁ - μI₂| by positivity,
      show 0 ≤ 2 * Abar ^ 2 * |μK₁ - μK₂| by positivity]
  · rw [show βI₁ * φ * zK - βI₂ * φ * zK = (φ * zK) * (βI₁ - βI₂) by ring, abs_mul]
    have hm : |φ * zK| * |βI₁ - βI₂| ≤ (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Abar]) (abs_nonneg _)
    linarith [show 0 ≤ (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μK₁ - μK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μI₁ - μI₂| by positivity]
  · rw [show -(βI₁ * φ * zK + μI₁) - -(βI₂ * φ * zK + μI₂) =
      -((φ * zK) * (βI₁ - βI₂) + (μI₁ - μI₂)) by ring, abs_neg]
    have htri := abs_add_le ((φ * zK) * (βI₁ - βI₂)) (μI₁ - μI₂)
    rw [abs_mul] at htri
    have hle1 : |φ * zK| ≤ 2 * Abar ^ 2 + 1 := by linarith [sq_nonneg Abar]
    have hm : |φ * zK| * |βI₁ - βI₂| ≤ (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| :=
      mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
    linarith [show 0 ≤ (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μK₁ - μK₂| by positivity,
      show 0 ≤ 2 * Abar ^ 2 * |μI₁ - μI₂| by positivity]
  · linarith [show 0 ≤ (2 * Abar ^ 2 + 1) * |βS₁ - βS₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βK₁ - βK₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |βI₁ - βI₂| by positivity,
      show 0 ≤ (2 * Abar ^ 2 + 1) * |μK₁ - μK₂| by positivity,
      show 0 ≤ 2 * Abar ^ 2 * |μI₁ - μI₂| by positivity]

private lemma abs_transitionRate_sub_control_le {βS βK βI μK μI βBar Abar α₁ α₂ zK zI : ℝ}
    (hβS0 : 0 ≤ βS) (hβK0 : 0 ≤ βK) (hβI0 : 0 ≤ βI)
    (hβS : βS ≤ βBar) (hβK : βK ≤ βBar) (hβI : βI ≤ βBar)
    (hzK : zK ∈ Icc 0 Abar) (hzI : zI ∈ Icc 0 Abar)
    (e₁ e₂ : SKIRState) :
    |transitionRate βS βK βI μK μI α₁ zK zI e₁ e₂ -
      transitionRate βS βK βI μK μI α₂ zK zI e₁ e₂| ≤
      2 * βBar * Abar * |α₁ - α₂| := by
  have hβBar0 : 0 ≤ βBar := hβS0.trans hβS
  have hA0 : 0 ≤ Abar := hzK.1.trans hzK.2
  have h1 : βS * zK ≤ 2 * βBar * Abar := by nlinarith [hzK.1, hzK.2]
  have h2 : βS * zI ≤ 2 * βBar * Abar := by nlinarith [hzI.1, hzI.2]
  have h3 : βK * zI ≤ 2 * βBar * Abar := by nlinarith [hzI.1, hzI.2]
  have h4 : βI * zK ≤ 2 * βBar * Abar := by nlinarith [hzK.1, hzK.2]
  have h5 : βS * (zK + zI) ≤ 2 * βBar * Abar := by nlinarith [hzK.1, hzK.2, hzI.1, hzI.2]
  cases e₁ <;> cases e₂ <;> simp only [transitionRate_def, sub_self, abs_zero]
  all_goals try positivity
  · rw [show -(βS * α₁ * zK + βS * α₁ * zI) - -(βS * α₂ * zK + βS * α₂ * zI) =
      -(βS * (zK + zI) * (α₁ - α₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg hβS0 (add_nonneg hzK.1 hzI.1))]
    exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  · rw [show βS * α₁ * zK - βS * α₂ * zK = βS * zK * (α₁ - α₂) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hβS0 hzK.1)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · rw [show βS * α₁ * zI - βS * α₂ * zI = βS * zI * (α₁ - α₂) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hβS0 hzI.1)]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  · rw [show -(βK * α₁ * zI + μK) - -(βK * α₂ * zI + μK) =
      -(βK * zI * (α₁ - α₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg hβK0 hzI.1)]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  · rw [show βK * α₁ * zI - βK * α₂ * zI = βK * zI * (α₁ - α₂) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hβK0 hzI.1)]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  · rw [show βI * α₁ * zK - βI * α₂ * zK = βI * zK * (α₁ - α₂) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hβI0 hzK.1)]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  · rw [show -(βI * α₁ * zK + μI) - -(βI * α₂ * zK + μI) =
      -(βI * zK * (α₁ - α₂)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg hβI0 hzK.1)]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)

private noncomputable def hjbParamField (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ)
    (t : ℝ) (u : EuclideanSpace ℝ SKIRState) : EuclideanSpace ℝ SKIRState :=
  WithLp.toLp 2 (fun e ↦
    hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI t e
      (zK t) (zI t) u
      (clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e
        (zK t) (zI t) u))

private theorem norm_hjbAgentTrajectory_agent_sub_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    (x₁ x₂ : I) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) :
    ‖(WithLp.toLp 2 (hjbAgentTrajectory G x₁ zK zI t) : EuclideanSpace ℝ SKIRState) -
      WithLp.toLp 2 (hjbAgentTrajectory G x₂ zK zI t)‖ ≤
      (32 * (2 * G.controlBound ^ 2 + 1) *
        (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) + 2) *
        Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon) *
        (|G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
          |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| +
          |G.terminalPenalty x₁ - G.terminalPenalty x₂|) := by
  have hG := hII.1
  have hA0 : 0 ≤ G.controlBound := hG.2.1
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hμBar0 : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
  let Dθ := |G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
    |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| + |G.terminalPenalty x₁ - G.terminalPenalty x₂|
  have hD0 : 0 ≤ Dθ := by positivity
  let u₁ := hjbAgentTrajectory G x₁ zK zI
  let u₂ := hjbAgentTrajectory G x₂ zK zI
  have hspec₁ := hjbAgentTrajectory_spec hII x₁ hzK_cont hzI_cont hzK_mem hzI_mem
  have hspec₂ := hjbAgentTrajectory_spec hII x₂ hzK_cont hzI_cont hzK_mem hzI_mem
  let w₁ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (u₁ s)
  let w₂ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (u₂ s)
  have hw₁_cont : ContinuousOn w₁ (Icc 0 G.horizon) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hspec₁.1)
  have hw₂_cont : ContinuousOn w₂ (Icc 0 G.horizon) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hspec₂.1)
  have hw₁_d : ∀ s ∈ Ioo 0 G.horizon, HasDerivAt w₁ (hjbParamField G x₁ zK zI s (w₁ s)) s :=
    fun s hs ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hspec₁.2.2 s hs))
  have hw₂_d : ∀ s ∈ Ioo 0 G.horizon, HasDerivAt w₂ (hjbParamField G x₂ zK zI s (w₂ s)) s :=
    fun s hs ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hspec₂.2.2 s hs))
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  let Umax := G.horizon * Lf + cBar
  have hLf_nn : 0 ≤ Lf := by
    dsimp only [Lf]; rw [runningCostBound_def]
    have h1 : 0 ≤ max ((1 / 2 : ℝ) * (lamIBar + G.controlBound) ^ 2) lamKBar :=
      le_max_of_le_right hII.2.2.1.le
    positivity
  have hUmax_nn : 0 ≤ Umax := add_nonneg (mul_nonneg hG.1.le hLf_nn) hII.2.2.2.2.1.le
  let L_HJB := 8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1
  have hL_pos : 0 < L_HJB := by dsimp [L_HJB]; positivity
  let δ := 32 * (2 * G.controlBound ^ 2 + 1) * Umax * Dθ
  have hδ0 : 0 ≤ δ := by positivity
  have hpert : ∀ s ∈ Ioo 0 G.horizon,
      ‖hjbParamField G x₁ zK zI s (w₂ s) - hjbParamField G x₂ zK zI s (w₂ s)‖ ≤ δ := by
    intro s hs
    have hs' : s ∈ Icc 0 G.horizon := Ioo_subset_Icc_self hs
    have hu₂_bd : ∀ e', |u₂ s e'| ≤ Umax := fun e' ↦ by
      have h1 := abs_hjbAgentTrajectory_le hII x₂ hzK_cont hzI_cont hzK_mem hzI_mem hs' e'
      have h2 : (G.horizon - s) * Lf ≤ G.horizon * Lf :=
        mul_le_mul_of_nonneg_right (by linarith [hs'.1]) hLf_nn
      exact h1.trans (by linarith)
    have hcoord (e : SKIRState) :
        |hjbParamField G x₁ zK zI s (w₂ s) e - hjbParamField G x₂ zK zI s (w₂ s) e| ≤
          16 * (2 * G.controlBound ^ 2 + 1) * Umax * Dθ := by
      let φ₁ := clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e
        (zK s) (zI s) (u₂ s)
      let φ₂ := clampedOptRate G.controlBound (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI s e
        (zK s) (zI s) (u₂ s)
      have hφ₁ : φ₁ ∈ Icc 0 G.controlBound := clampedOptRate_mem_Icc hA0 _ _ _ _ _ _ _ _ _
      have hφ₂ : φ₂ ∈ Icc 0 G.controlBound := clampedOptRate_mem_Icc hA0 _ _ _ _ _ _ _ _ _
      have hopt1 : hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI s e
          (zK s) (zI s) (u₂ s) φ₁ ≤
          hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI s e
            (zK s) (zI s) (u₂ s) φ₂ := by
        have hsq := hamiltonian_clampedOptRate_add_sq_le hA0 (G.βS x₁) (G.βK x₁) (G.βI x₁)
          (G.μK x₁) (G.μI x₁) G.lamK G.lamI s e (zK s) (zI s) (u₂ s) hφ₂
        have hnn : 0 ≤ (1 / 2 : ℝ) * (φ₂ - φ₁) ^ 2 := by positivity
        linarith
      have hopt2 : hamiltonian (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂) G.lamK G.lamI s e
          (zK s) (zI s) (u₂ s) φ₂ ≤
          hamiltonian (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂) G.lamK G.lamI s e
            (zK s) (zI s) (u₂ s) φ₁ := by
        have hsq := hamiltonian_clampedOptRate_add_sq_le hA0 (G.βS x₂) (G.βK x₂) (G.βI x₂)
          (G.μK x₂) (G.μI x₂) G.lamK G.lamI s e (zK s) (zI s) (u₂ s) hφ₁
        have hnn : 0 ≤ (1 / 2 : ℝ) * (φ₁ - φ₂) ^ 2 := by positivity
        linarith
      have hpair : ∀ (φ : ℝ), φ ∈ Icc 0 G.controlBound →
          |hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI s e
              (zK s) (zI s) (u₂ s) φ -
            hamiltonian (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂) G.lamK G.lamI s e
              (zK s) (zI s) (u₂ s) φ| ≤
            4 * (2 * G.controlBound ^ 2 + 1) * Umax * Dθ := by
        intro φ hφ
        have hdiff :
            hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI s e
                (zK s) (zI s) (u₂ s) φ -
              hamiltonian (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂) G.lamK G.lamI s e
                (zK s) (zI s) (u₂ s) φ =
              ∑ e' : SKIRState,
                (transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) φ
                    (zK s) (zI s) e e' -
                  transitionRate (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂) φ
                    (zK s) (zI s) e e') * u₂ s e' := by
          simp only [hamiltonian_def, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e' _ ↦ by ring
        rw [hdiff]
        calc |∑ e' : SKIRState,
                (transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) φ
                    (zK s) (zI s) e e' -
                  transitionRate (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂) φ
                    (zK s) (zI s) e e') * u₂ s e'|
          _ ≤ ∑ e' : SKIRState,
                |(transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) φ
                    (zK s) (zI s) e e' -
                  transitionRate (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂) φ
                    (zK s) (zI s) e e') * u₂ s e'| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e' : SKIRState, ((2 * G.controlBound ^ 2 + 1) * Dθ) * Umax := by
              refine Finset.sum_le_sum fun e' _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul ?_ (hu₂_bd e') (abs_nonneg _) (by positivity)
              have htp : 0 ≤ |G.terminalPenalty x₁ - G.terminalPenalty x₂| := abs_nonneg _
              exact (abs_transitionRate_sub_params_le hφ (hzK_mem s hs') (hzI_mem s hs') e e').trans
                (mul_le_mul_of_nonneg_left (by dsimp [Dθ]; linarith) (by positivity))
          _ = 4 * (2 * G.controlBound ^ 2 + 1) * Umax * Dθ := by
              rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]
              push_cast; ring
      have hub1 := (abs_le.mp (hpair φ₂ hφ₂)).2
      have hub2 := (abs_le.mp (hpair φ₁ hφ₁)).1
      have hnn : 0 ≤ 12 * (2 * G.controlBound ^ 2 + 1) * Umax * Dθ := by positivity
      change |hjbDrift (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI s e
          (zK s) (zI s) (u₂ s) φ₁ -
        hjbDrift (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂) G.lamK G.lamI s e
          (zK s) (zI s) (u₂ s) φ₂| ≤ 16 * (2 * G.controlBound ^ 2 + 1) * Umax * Dθ
      rw [hjbDrift_def, hjbDrift_def, abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [← sq_le_sq₀ (norm_nonneg _) hδ0, EuclideanSpace.real_norm_sq_eq]
    calc ∑ e : SKIRState,
          (hjbParamField G x₁ zK zI s (w₂ s) e - hjbParamField G x₂ zK zI s (w₂ s) e) ^ 2
      _ ≤ ∑ _e : SKIRState, (16 * (2 * G.controlBound ^ 2 + 1) * Umax * Dθ) ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (hjbParamField G x₁ zK zI s (w₂ s) e -
            hjbParamField G x₂ zK zI s (w₂ s) e), hcoord e]) (hcoord e)
      _ = 4 * (16 * (2 * G.controlBound ^ 2 + 1) * Umax * Dθ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; norm_num
      _ = δ ^ 2 := by dsimp [δ]; ring
  have hx₁ := hG.2.2.2.2.1 x₁
  have hβx₁ := hII.2.2.2.2.2.2.2.2.2.2.1 x₁
  have hμx₁ := hII.2.2.2.2.2.2.2.2.2.2.2 x₁
  have hlip : ∀ s ∈ Ioo 0 G.horizon,
      ∀ y ∈ (univ : Set (EuclideanSpace ℝ SKIRState)),
      ∀ z ∈ (univ : Set (EuclideanSpace ℝ SKIRState)),
        ‖hjbParamField G x₁ zK zI s y - hjbParamField G x₁ zK zI s z‖ ≤ L_HJB * ‖y - z‖ := by
    intro s hs y _ z _
    have hs' : s ∈ Icc 0 G.horizon := Ioo_subset_Icc_self hs
    have hcoord (e : SKIRState) :
        |hjbParamField G x₁ zK zI s y e - hjbParamField G x₁ zK zI s z e| ≤
          4 * (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖ := by
      let φy := clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e
        (zK s) (zI s) y
      let φz := clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e
        (zK s) (zI s) z
      have hφy : φy ∈ Icc 0 G.controlBound := clampedOptRate_mem_Icc hA0 _ _ _ _ _ _ _ _ _
      have hφz : φz ∈ Icc 0 G.controlBound := clampedOptRate_mem_Icc hA0 _ _ _ _ _ _ _ _ _
      have hopt1 : hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
          s e (zK s) (zI s) y φy ≤
          hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
            s e (zK s) (zI s) y φz := by
        have hsq := hamiltonian_clampedOptRate_add_sq_le hA0 (G.βS x₁) (G.βK x₁) (G.βI x₁)
          (G.μK x₁) (G.μI x₁) G.lamK G.lamI s e (zK s) (zI s) y hφz
        have hnn : 0 ≤ (1 / 2 : ℝ) * (φz - φy) ^ 2 := by positivity
        linarith
      have hopt2 : hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
          s e (zK s) (zI s) z φz ≤
          hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
            s e (zK s) (zI s) z φy := by
        have hsq := hamiltonian_clampedOptRate_add_sq_le hA0 (G.βS x₁) (G.βK x₁) (G.βI x₁)
          (G.μK x₁) (G.μI x₁) G.lamK G.lamI s e (zK s) (zI s) z hφy
        have hnn : 0 ≤ (1 / 2 : ℝ) * (φy - φz) ^ 2 := by positivity
        linarith
      have hpair : ∀ (φ : ℝ), φ ∈ Icc 0 G.controlBound →
          |hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
              s e (zK s) (zI s) y φ -
            hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
              s e (zK s) (zI s) z φ| ≤
            4 * (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖ := by
        intro φ hφ
        have hdiff : hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
            s e (zK s) (zI s) y φ -
            hamiltonian (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
              s e (zK s) (zI s) z φ =
            ∑ e' : SKIRState, transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
              φ (zK s) (zI s) e e' * (y e' - z e') := by
          simp only [hamiltonian_def, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [hdiff]
        calc |∑ e' : SKIRState, transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
                φ (zK s) (zI s) e e' * (y e' - z e')|
          _ ≤ ∑ e' : SKIRState, |transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
                φ (zK s) (zI s) e e' * (y e' - z e')| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e' : SKIRState, (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖ := by
              refine Finset.sum_le_sum fun e' _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul
                (abs_transitionRate_le hx₁.1 hx₁.2.1 hx₁.2.2.1 hx₁.2.2.2.1 hx₁.2.2.2.2.1
                  hβx₁.1 hβx₁.2.1 hβx₁.2.2 hμx₁.1 hμx₁.2 hφ (hzK_mem s hs') (hzI_mem s hs')
                  e e') ?_ (abs_nonneg _) (by positivity)
              simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) e'
          _ = 4 * (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖ := by
              rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]
              push_cast; ring
      have hub1 := (abs_le.mp (hpair φz hφz)).2
      have hub2 := (abs_le.mp (hpair φy hφy)).1
      change |hjbDrift (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
          s e (zK s) (zI s) y φy -
        hjbDrift (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁) G.lamK G.lamI
          s e (zK s) (zI s) z φz| ≤ 4 * (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖
      rw [hjbDrift_def, hjbDrift_def, abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_pos.le (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq]
    calc ∑ e : SKIRState, (hjbParamField G x₁ zK zI s y e - hjbParamField G x₁ zK zI s z e) ^ 2
      _ ≤ ∑ _e : SKIRState, (4 * (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖) ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (hjbParamField G x₁ zK zI s y e -
            hjbParamField G x₁ zK zI s z e), hcoord e]) (hcoord e)
      _ = 4 * (4 * (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; norm_num
      _ ≤ L_HJB ^ 2 * ‖y - z‖ ^ 2 := by
          have hle' : 2 * (4 * (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖) ≤
              L_HJB * ‖y - z‖ := by
            dsimp [L_HJB]; nlinarith [norm_nonneg (y - z)]
          calc 4 * (4 * (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖) ^ 2
            _ = (2 * (4 * (2 * βBar * G.controlBound ^ 2 + μBar) * ‖y - z‖)) ^ 2 := by ring
            _ ≤ (L_HJB * ‖y - z‖) ^ 2 := pow_le_pow_left₀ (by positivity) hle' 2
            _ = L_HJB ^ 2 * ‖y - z‖ ^ 2 := mul_pow _ _ _
  have hgr := ODE.norm_sol_sub_le_of_perturbed_right
    (v₁ := hjbParamField G x₁ zK zI) (v₂ := hjbParamField G x₂ zK zI) (s := fun _ ↦ univ)
    (L := L_HJB) (δ := δ) hw₁_cont hw₁_d (fun _ _ ↦ mem_univ _) hw₂_cont hw₂_d
    (fun _ _ ↦ mem_univ _) hlip hpert t ht
  have hwT : ‖w₁ G.horizon - w₂ G.horizon‖ ≤ 2 * Dθ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
      SKIRState.sum_eq]
    simp only [PiLp.sub_apply]
    have hS : w₁ G.horizon .S - w₂ G.horizon .S = 0 := by
      change u₁ G.horizon .S - u₂ G.horizon .S = 0
      dsimp only [u₁, u₂]
      rw [hspec₁.2.1 .S, hspec₂.2.1 .S]; simp
    have hK : w₁ G.horizon .K - w₂ G.horizon .K = 0 := by
      change u₁ G.horizon .K - u₂ G.horizon .K = 0
      dsimp only [u₁, u₂]
      rw [hspec₁.2.1 .K, hspec₂.2.1 .K]; simp
    have hR : w₁ G.horizon .R - w₂ G.horizon .R = 0 := by
      change u₁ G.horizon .R - u₂ G.horizon .R = 0
      dsimp only [u₁, u₂]
      rw [hspec₁.2.1 .R, hspec₂.2.1 .R]; simp
    have hI : (w₁ G.horizon .I - w₂ G.horizon .I) ^ 2 ≤ Dθ ^ 2 := by
      have hdiff : w₁ G.horizon .I - w₂ G.horizon .I =
          G.terminalPenalty x₁ - G.terminalPenalty x₂ := by
        change u₁ G.horizon .I - u₂ G.horizon .I = _
        dsimp only [u₁, u₂]
        rw [hspec₁.2.1 .I, hspec₂.2.1 .I]; simp
      rw [hdiff, ← sq_abs]
      refine sq_le_sq' (by linarith [abs_nonneg (G.terminalPenalty x₁ - G.terminalPenalty x₂)]) ?_
      dsimp [Dθ]; linarith [abs_nonneg (G.βS x₁ - G.βS x₂), abs_nonneg (G.βK x₁ - G.βK x₂),
        abs_nonneg (G.βI x₁ - G.βI x₂), abs_nonneg (G.μK x₁ - G.μK x₂),
        abs_nonneg (G.μI x₁ - G.μI x₂)]
    rw [hS, hK, hR]; nlinarith [sq_nonneg Dθ]
  rw [gronwallBound_of_K_ne_0 hL_pos.ne'] at hgr
  have hexp1 : Real.exp (L_HJB * (G.horizon - t)) ≤ Real.exp (L_HJB * G.horizon) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL_pos.le)
  have hexp2 : Real.exp (L_HJB * (G.horizon - t)) - 1 ≤ Real.exp (L_HJB * G.horizon) := by
    linarith
  have hdiv_le : δ / L_HJB ≤ δ := by
    rw [div_le_iff₀ hL_pos]
    have hL1 : (1 : ℝ) ≤ L_HJB := by
      dsimp [L_HJB]; linarith [show 0 ≤ 8 * (2 * βBar * G.controlBound ^ 2 + μBar) by positivity]
    exact le_mul_of_one_le_right hδ0 hL1
  have hnn_e : 0 ≤ Real.exp (L_HJB * (G.horizon - t)) - 1 := by
    have : 0 ≤ L_HJB * (G.horizon - t) := mul_nonneg hL_pos.le (sub_nonneg.mpr ht.2)
    linarith [Real.one_le_exp this]
  calc ‖w₁ t - w₂ t‖
    _ ≤ ‖w₁ G.horizon - w₂ G.horizon‖ * Real.exp (L_HJB * (G.horizon - t)) +
          δ / L_HJB * (Real.exp (L_HJB * (G.horizon - t)) - 1) := hgr
    _ ≤ (2 * Dθ) * Real.exp (L_HJB * G.horizon) + δ * Real.exp (L_HJB * G.horizon) :=
        add_le_add (mul_le_mul hwT hexp1 (Real.exp_nonneg _) (by positivity))
          (mul_le_mul hdiv_le hexp2 hnn_e hδ0)
    _ = (32 * (2 * G.controlBound ^ 2 + 1) * Umax + 2) * Real.exp (L_HJB * G.horizon) * Dθ := by
        dsimp [δ]; ring

/-- Measurability in the agent index `x ∈ I` of `hjbAgentTrajectory G x zK zI t e`. -/
theorem measurable_hjbAgentTrajectory {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) (e : SKIRState) :
    Measurable (fun x : I ↦ hjbAgentTrajectory G x zK zI t e) := by
  have hG := hII.1
  have hA0 : 0 ≤ G.controlBound := hG.2.1
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hμBar0 : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
  have hLf_nn : 0 ≤ runningCostBound lamKBar lamIBar G.controlBound := by
    rw [runningCostBound_def]
    have h1 : 0 ≤ max ((1 / 2 : ℝ) * (lamIBar + G.controlBound) ^ 2) lamKBar :=
      le_max_of_le_right hII.2.2.1.le
    positivity
  have hU_nn : 0 ≤ G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar :=
    add_nonneg (mul_nonneg hG.1.le hLf_nn) hII.2.2.2.2.1.le
  let g : I → (Fin 6 → ℝ) := fun x ↦
    ![G.βS x, G.βK x, G.βI x, G.μK x, G.μI x, G.terminalPenalty x]
  let Cu := (32 * (2 * G.controlBound ^ 2 + 1) *
      (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) + 2) *
    Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)
  have hCu0 : 0 ≤ Cu := mul_nonneg (by positivity) (Real.exp_nonneg _)
  refine measurable_of_lipschitz_range (g := g) (C := Cu) (fun i ↦ ?_) hCu0 (fun x₁ x₂ ↦ ?_)
  · fin_cases i
    · exact hG.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.2.2.2.2.1
  · have hnorm :=
      norm_hjbAgentTrajectory_agent_sub_le hII hzK_cont hzI_cont hzK_mem hzI_mem x₁ x₂ ht
    have hcoord : |hjbAgentTrajectory G x₁ zK zI t e - hjbAgentTrajectory G x₂ zK zI t e| ≤
        ‖(WithLp.toLp 2 (hjbAgentTrajectory G x₁ zK zI t) : EuclideanSpace ℝ SKIRState) -
          WithLp.toLp 2 (hjbAgentTrajectory G x₂ zK zI t)‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le ((WithLp.toLp 2 (hjbAgentTrajectory G x₁ zK zI t) :
          EuclideanSpace ℝ SKIRState) - WithLp.toLp 2 (hjbAgentTrajectory G x₂ zK zI t)) e
    have hsum6 : |G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
        |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| +
        |G.terminalPenalty x₁ - G.terminalPenalty x₂| =
        ∑ i : Fin 6, |g x₁ i - g x₂ i| := by
      simp [g, Fin.sum_univ_six, add_assoc]
    rw [← hsum6]
    exact hcoord.trans hnorm

private lemma abs_clampedOptRate_agent_sub_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    {Umax Cu : ℝ} (hUmax0 : 0 ≤ Umax) (hCu0 : 0 ≤ Cu)
    (hUmax : G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar ≤ Umax)
    (hCu : ∀ (x₁ x₂ : I) {s : ℝ}, s ∈ Icc 0 G.horizon → ∀ e',
      |hjbAgentTrajectory G x₁ zK zI s e' - hjbAgentTrajectory G x₂ zK zI s e'| ≤
        Cu * (|G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
          |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| +
          |G.terminalPenalty x₁ - G.terminalPenalty x₂|))
    (x₁ x₂ : I) {s : ℝ} (hs' : s ∈ Icc 0 G.horizon) (e' : SKIRState) :
    |clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e' (zK s) (zI s)
        (hjbAgentTrajectory G x₁ zK zI s) -
      clampedOptRate G.controlBound (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI s e' (zK s) (zI s)
        (hjbAgentTrajectory G x₂ zK zI s)| ≤
      (lamIBar + 4 * G.controlBound * Umax + 4 * βBar * G.controlBound * Cu) *
        (|G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
          |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| +
          |G.terminalPenalty x₁ - G.terminalPenalty x₂|) := by
  have hG := hII.1
  have hA0 : 0 ≤ G.controlBound := hG.2.1
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hlamI0 : 0 ≤ lamIBar := hII.2.2.2.1.le
  have hx₁ := hG.2.2.2.2.1 x₁
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  have hLf_nn : 0 ≤ Lf := by
    dsimp only [Lf]; rw [runningCostBound_def]
    exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
  let Dθ := |G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
    |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| + |G.terminalPenalty x₁ - G.terminalPenalty x₂|
  have hDθ0 : 0 ≤ Dθ := by positivity
  let u₁ := hjbAgentTrajectory G x₁ zK zI
  let u₂ := hjbAgentTrajectory G x₂ zK zI
  have hu_diff : ∀ e0, |u₁ s e0 - u₂ s e0| ≤ Cu * Dθ := fun e0 ↦ hCu x₁ x₂ hs' e0
  have hu₂_bd : ∀ e0, |u₂ s e0| ≤ Umax := fun e0 ↦ by
    have h1 := abs_hjbAgentTrajectory_le hII x₂ hzK_cont hzI_cont hzK_mem hzI_mem hs' e0
    have h2 : (G.horizon - s) * Lf ≤ G.horizon * Lf :=
      mul_le_mul_of_nonneg_right (by linarith [hs'.1]) hLf_nn
    exact h1.trans (by linarith)
  have hclamp := abs_clampedOptRate_sub_le G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁)
    (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI G.lamI s s e' e' (zK s) (zI s) (zK s) (zI s)
    (u₁ s) (u₂ s)
  refine hclamp.trans ?_
  have hβS₁ : |G.βS x₁| ≤ βBar := by
    rw [abs_of_nonneg hx₁.1]; exact (hII.2.2.2.2.2.2.2.2.2.2.1 x₁).1
  have hβK₁ : |G.βK x₁| ≤ βBar := by
    rw [abs_of_nonneg hx₁.2.1]; exact (hII.2.2.2.2.2.2.2.2.2.2.1 x₁).2.1
  have hβI₁ : |G.βI x₁| ≤ βBar := by
    rw [abs_of_nonneg hx₁.2.2.1]; exact (hII.2.2.2.2.2.2.2.2.2.2.1 x₁).2.2
  have huSK : |u₂ s .S - u₂ s .K| ≤ 2 * Umax :=
    (abs_sub_le (u₂ s .S) 0 (u₂ s .K)).trans (by simp; linarith [hu₂_bd .S, hu₂_bd .K])
  have huSI : |u₂ s .S - u₂ s .I| ≤ 2 * Umax :=
    (abs_sub_le (u₂ s .S) 0 (u₂ s .I)).trans (by simp; linarith [hu₂_bd .S, hu₂_bd .I])
  have huKI : |u₂ s .K - u₂ s .I| ≤ 2 * Umax :=
    (abs_sub_le (u₂ s .K) 0 (u₂ s .I)).trans (by simp; linarith [hu₂_bd .K, hu₂_bd .I])
  have huIK : |u₂ s .I - u₂ s .K| ≤ 2 * Umax :=
    (abs_sub_le (u₂ s .I) 0 (u₂ s .K)).trans (by simp; linarith [hu₂_bd .I, hu₂_bd .K])
  have huSK' : |(u₁ s .S - u₂ s .S) - (u₁ s .K - u₂ s .K)| ≤ 2 * (Cu * Dθ) :=
    (abs_sub _ _).trans (by linarith [hu_diff .S, hu_diff .K])
  have huSI' : |(u₁ s .S - u₂ s .S) - (u₁ s .I - u₂ s .I)| ≤ 2 * (Cu * Dθ) :=
    (abs_sub _ _).trans (by linarith [hu_diff .S, hu_diff .I])
  have huKI' : |(u₁ s .K - u₂ s .K) - (u₁ s .I - u₂ s .I)| ≤ 2 * (Cu * Dθ) :=
    (abs_sub _ _).trans (by linarith [hu_diff .K, hu_diff .I])
  have huIK' : |(u₁ s .I - u₂ s .I) - (u₁ s .K - u₂ s .K)| ≤ 2 * (Cu * Dθ) :=
    (abs_sub _ _).trans (by linarith [hu_diff .I, hu_diff .K])
  have hβS_le : |G.βS x₁ - G.βS x₂| ≤ Dθ := by
    dsimp [Dθ]; linarith [abs_nonneg (G.βK x₁ - G.βK x₂),
      abs_nonneg (G.βI x₁ - G.βI x₂), abs_nonneg (G.μK x₁ - G.μK x₂),
      abs_nonneg (G.μI x₁ - G.μI x₂), abs_nonneg (G.terminalPenalty x₁ - G.terminalPenalty x₂)]
  have hβK_le : |G.βK x₁ - G.βK x₂| ≤ Dθ := by
    dsimp [Dθ]; linarith [abs_nonneg (G.βS x₁ - G.βS x₂),
      abs_nonneg (G.βI x₁ - G.βI x₂), abs_nonneg (G.μK x₁ - G.μK x₂),
      abs_nonneg (G.μI x₁ - G.μI x₂), abs_nonneg (G.terminalPenalty x₁ - G.terminalPenalty x₂)]
  have hβI_le : |G.βI x₁ - G.βI x₂| ≤ Dθ := by
    dsimp [Dθ]; linarith [abs_nonneg (G.βS x₁ - G.βS x₂),
      abs_nonneg (G.βK x₁ - G.βK x₂), abs_nonneg (G.μK x₁ - G.μK x₂),
      abs_nonneg (G.μI x₁ - G.μI x₂), abs_nonneg (G.terminalPenalty x₁ - G.terminalPenalty x₂)]
  have hCφ_eq : (lamIBar + 4 * G.controlBound * Umax + 4 * βBar * G.controlBound * Cu) * Dθ =
      (lamIBar + 4 * G.controlBound * Umax) * Dθ +
      (4 * βBar * G.controlBound * Cu) * Dθ := by ring
  cases e' <;> simp only [unconstrainedOptRate_S, unconstrainedOptRate_K,
    unconstrainedOptRate_I, unconstrainedOptRate_R, sub_self, abs_zero]
  · have hid : 1 + G.βS x₁ * zK s * (u₁ s .S - u₁ s .K) +
        G.βS x₁ * zI s * (u₁ s .S - u₁ s .I) -
        (1 + G.βS x₂ * zK s * (u₂ s .S - u₂ s .K) +
          G.βS x₂ * zI s * (u₂ s .S - u₂ s .I)) =
        (G.βS x₁ - G.βS x₂) * (zK s * (u₂ s .S - u₂ s .K) + zI s * (u₂ s .S - u₂ s .I)) +
        G.βS x₁ * zK s * ((u₁ s .S - u₂ s .S) - (u₁ s .K - u₂ s .K)) +
        G.βS x₁ * zI s * ((u₁ s .S - u₂ s .S) - (u₁ s .I - u₂ s .I)) := by ring
    rw [hid]
    have ht1 := abs_add_le
      ((G.βS x₁ - G.βS x₂) * (zK s * (u₂ s .S - u₂ s .K) + zI s * (u₂ s .S - u₂ s .I)) +
        G.βS x₁ * zK s * ((u₁ s .S - u₂ s .S) - (u₁ s .K - u₂ s .K)))
      (G.βS x₁ * zI s * ((u₁ s .S - u₂ s .S) - (u₁ s .I - u₂ s .I)))
    have ht2 := abs_add_le
      ((G.βS x₁ - G.βS x₂) * (zK s * (u₂ s .S - u₂ s .K) + zI s * (u₂ s .S - u₂ s .I)))
      (G.βS x₁ * zK s * ((u₁ s .S - u₂ s .S) - (u₁ s .K - u₂ s .K)))
    have hb1 : |zK s * (u₂ s .S - u₂ s .K) + zI s * (u₂ s .S - u₂ s .I)| ≤
        4 * G.controlBound * Umax := by
      have h := abs_add_le (zK s * (u₂ s .S - u₂ s .K)) (zI s * (u₂ s .S - u₂ s .I))
      rw [abs_mul, abs_mul, abs_of_nonneg (hzK_mem s hs').1,
        abs_of_nonneg (hzI_mem s hs').1] at h
      have h1 := mul_le_mul (hzK_mem s hs').2 huSK (abs_nonneg _) hA0
      have h2 := mul_le_mul (hzI_mem s hs').2 huSI (abs_nonneg _) hA0
      linarith
    simp only [abs_mul, abs_of_nonneg (hzK_mem s hs').1,
      abs_of_nonneg (hzI_mem s hs').1] at ht1 ht2
    have hm1 : |G.βS x₁ - G.βS x₂| * |zK s * (u₂ s .S - u₂ s .K) +
        zI s * (u₂ s .S - u₂ s .I)| ≤ 4 * G.controlBound * Umax * |G.βS x₁ - G.βS x₂| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
    have hm2 : |G.βS x₁| * zK s * |(u₁ s .S - u₂ s .S) - (u₁ s .K - u₂ s .K)| ≤
        2 * βBar * G.controlBound * (Cu * Dθ) := by
      have h1 : |G.βS x₁| * zK s ≤ βBar * G.controlBound :=
        mul_le_mul hβS₁ (hzK_mem s hs').2 (hzK_mem s hs').1 hβBar0
      calc |G.βS x₁| * zK s * |(u₁ s .S - u₂ s .S) - (u₁ s .K - u₂ s .K)|
        _ ≤ (βBar * G.controlBound) * (2 * (Cu * Dθ)) :=
            mul_le_mul h1 huSK' (abs_nonneg _) (by positivity)
        _ = 2 * βBar * G.controlBound * (Cu * Dθ) := by ring
    have hm3 : |G.βS x₁| * zI s * |(u₁ s .S - u₂ s .S) - (u₁ s .I - u₂ s .I)| ≤
        2 * βBar * G.controlBound * (Cu * Dθ) := by
      have h1 : |G.βS x₁| * zI s ≤ βBar * G.controlBound :=
        mul_le_mul hβS₁ (hzI_mem s hs').2 (hzI_mem s hs').1 hβBar0
      calc |G.βS x₁| * zI s * |(u₁ s .S - u₂ s .S) - (u₁ s .I - u₂ s .I)|
        _ ≤ (βBar * G.controlBound) * (2 * (Cu * Dθ)) :=
            mul_le_mul h1 huSI' (abs_nonneg _) (by positivity)
        _ = 2 * βBar * G.controlBound * (Cu * Dθ) := by ring
    have hd1 : 4 * G.controlBound * Umax * |G.βS x₁ - G.βS x₂| ≤
        (lamIBar + 4 * G.controlBound * Umax) * Dθ :=
      mul_le_mul (by linarith [hII.2.2.2.1.le]) hβS_le (abs_nonneg _) (by positivity)
    rw [hCφ_eq]
    linarith
  · have hid : 1 + G.βK x₁ * zI s * (u₁ s .K - u₁ s .I) -
        (1 + G.βK x₂ * zI s * (u₂ s .K - u₂ s .I)) =
        (G.βK x₁ - G.βK x₂) * (zI s * (u₂ s .K - u₂ s .I)) +
        G.βK x₁ * zI s * ((u₁ s .K - u₂ s .K) - (u₁ s .I - u₂ s .I)) := by ring
    rw [hid]
    have ht := abs_add_le
      ((G.βK x₁ - G.βK x₂) * (zI s * (u₂ s .K - u₂ s .I)))
      (G.βK x₁ * zI s * ((u₁ s .K - u₂ s .K) - (u₁ s .I - u₂ s .I)))
    simp only [abs_mul, abs_of_nonneg (hzI_mem s hs').1] at ht
    have hb1 : zI s * |u₂ s .K - u₂ s .I| ≤ 2 * G.controlBound * Umax :=
      (mul_le_mul (hzI_mem s hs').2 huKI (abs_nonneg _) hA0).trans_eq (by ring)
    have hm1 : |G.βK x₁ - G.βK x₂| * (zI s * |u₂ s .K - u₂ s .I|) ≤
        2 * G.controlBound * Umax * |G.βK x₁ - G.βK x₂| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
    have hm2 : |G.βK x₁| * zI s * |(u₁ s .K - u₂ s .K) - (u₁ s .I - u₂ s .I)| ≤
        2 * βBar * G.controlBound * (Cu * Dθ) := by
      have h1 : |G.βK x₁| * zI s ≤ βBar * G.controlBound :=
        mul_le_mul hβK₁ (hzI_mem s hs').2 (hzI_mem s hs').1 hβBar0
      calc |G.βK x₁| * zI s * |(u₁ s .K - u₂ s .K) - (u₁ s .I - u₂ s .I)|
        _ ≤ (βBar * G.controlBound) * (2 * (Cu * Dθ)) :=
            mul_le_mul h1 huKI' (abs_nonneg _) (by positivity)
        _ = 2 * βBar * G.controlBound * (Cu * Dθ) := by ring
    have hd1 : 2 * G.controlBound * Umax * |G.βK x₁ - G.βK x₂| ≤
        (lamIBar + 4 * G.controlBound * Umax) * Dθ :=
      mul_le_mul (by linarith [hII.2.2.2.1.le, show 0 ≤ G.controlBound * Umax by positivity])
        hβK_le (abs_nonneg _) (by positivity)
    have hd2 : 2 * βBar * G.controlBound * (Cu * Dθ) ≤
        (4 * βBar * G.controlBound * Cu) * Dθ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by linarith [show 0 ≤ βBar * G.controlBound * Cu by positivity]) hDθ0
    rw [hCφ_eq]
    linarith
  · have hid : (1 / 2 : ℝ) * (G.lamI s + 1 + G.βI x₁ * zK s * (u₁ s .I - u₁ s .K)) -
        (1 / 2 : ℝ) * (G.lamI s + 1 + G.βI x₂ * zK s * (u₂ s .I - u₂ s .K)) =
        ((1 / 2 : ℝ) * (G.βI x₁ - G.βI x₂)) * (zK s * (u₂ s .I - u₂ s .K)) +
        (1 / 2 : ℝ) * G.βI x₁ * zK s * ((u₁ s .I - u₂ s .I) - (u₁ s .K - u₂ s .K)) := by ring
    rw [hid]
    have ht := abs_add_le
      (((1 / 2 : ℝ) * (G.βI x₁ - G.βI x₂)) * (zK s * (u₂ s .I - u₂ s .K)))
      ((1 / 2 : ℝ) * G.βI x₁ * zK s * ((u₁ s .I - u₂ s .I) - (u₁ s .K - u₂ s .K)))
    simp only [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
      abs_of_nonneg (hzK_mem s hs').1] at ht
    have hb1 : zK s * |u₂ s .I - u₂ s .K| ≤ 2 * G.controlBound * Umax :=
      (mul_le_mul (hzK_mem s hs').2 huIK (abs_nonneg _) hA0).trans_eq (by ring)
    have hm1 : (1 / 2 : ℝ) * |G.βI x₁ - G.βI x₂| * (zK s * |u₂ s .I - u₂ s .K|) ≤
        G.controlBound * Umax * |G.βI x₁ - G.βI x₂| := by
      calc (1 / 2 : ℝ) * |G.βI x₁ - G.βI x₂| * (zK s * |u₂ s .I - u₂ s .K|)
        _ ≤ (1 / 2 : ℝ) * |G.βI x₁ - G.βI x₂| * (2 * G.controlBound * Umax) :=
            mul_le_mul_of_nonneg_left hb1 (by positivity)
        _ = G.controlBound * Umax * |G.βI x₁ - G.βI x₂| := by ring
    have hm2 : (1 / 2 : ℝ) * |G.βI x₁| * zK s *
        |(u₁ s .I - u₂ s .I) - (u₁ s .K - u₂ s .K)| ≤
        βBar * G.controlBound * (Cu * Dθ) := by
      have h1 : (1 / 2 : ℝ) * |G.βI x₁| * zK s ≤ (1 / 2 : ℝ) * βBar * G.controlBound := by
        have := mul_le_mul hβI₁ (hzK_mem s hs').2 (hzK_mem s hs').1 hβBar0
        linarith
      calc (1 / 2 : ℝ) * |G.βI x₁| * zK s *
            |(u₁ s .I - u₂ s .I) - (u₁ s .K - u₂ s .K)|
        _ ≤ ((1 / 2 : ℝ) * βBar * G.controlBound) * (2 * (Cu * Dθ)) :=
            mul_le_mul h1 huIK' (abs_nonneg _) (by positivity)
        _ = βBar * G.controlBound * (Cu * Dθ) := by ring
    have hd1 : G.controlBound * Umax * |G.βI x₁ - G.βI x₂| ≤
        (lamIBar + 4 * G.controlBound * Umax) * Dθ :=
      mul_le_mul (by linarith [hII.2.2.2.1.le, show 0 ≤ G.controlBound * Umax by positivity])
        hβI_le (abs_nonneg _) (by positivity)
    have hd2 : βBar * G.controlBound * (Cu * Dθ) ≤
        (4 * βBar * G.controlBound * Cu) * Dθ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by linarith [show 0 ≤ βBar * G.controlBound * Cu by positivity]) hDθ0
    rw [hCφ_eq]
    linarith
  · have : 0 ≤ lamIBar := hII.2.2.2.1.le
    positivity

private lemma norm_kfpParamField_sub_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    {Umax Cu Cφ : ℝ} (hUmax0 : 0 ≤ Umax) (hCu0 : 0 ≤ Cu) (hCφ0 : 0 ≤ Cφ)
    (hUmax : G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar ≤ Umax)
    (hCφ : lamIBar + 4 * G.controlBound * Umax + 4 * βBar * G.controlBound * Cu ≤ Cφ)
    (hCu : ∀ (y₁ y₂ : I) {s : ℝ}, s ∈ Icc 0 G.horizon → ∀ e',
      |hjbAgentTrajectory G y₁ zK zI s e' - hjbAgentTrajectory G y₂ zK zI s e'| ≤
        Cu * (|G.βS y₁ - G.βS y₂| + |G.βK y₁ - G.βK y₂| + |G.βI y₁ - G.βI y₂| +
          |G.μK y₁ - G.μK y₂| + |G.μI y₁ - G.μI y₂| +
          |G.terminalPenalty y₁ - G.terminalPenalty y₂|))
    (x₁ x₂ : I) {s : ℝ} (hs' : s ∈ Icc 0 G.horizon)
    {p₂ : SKIRState → ℝ} (hp₂_dist : IsStateDist p₂) :
    let φ₁ : SKIRState → ℝ := fun e' ↦
      clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e'
        (zK s) (zI s) (hjbAgentTrajectory G x₁ zK zI s)
    let φ₂ : SKIRState → ℝ := fun e' ↦
      clampedOptRate G.controlBound (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI s e'
        (zK s) (zI s) (hjbAgentTrajectory G x₂ zK zI s)
    let DΘ := (|G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
        |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| +
        |G.terminalPenalty x₁ - G.terminalPenalty x₂|) +
      (|G.initDist x₁ .S - G.initDist x₂ .S| + |G.initDist x₁ .K - G.initDist x₂ .K| +
        |G.initDist x₁ .I - G.initDist x₂ .I| + |G.initDist x₁ .R - G.initDist x₂ .R|)
    ‖(WithLp.toLp 2 (kolmogorovDrift (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
        φ₁ (zK s) (zI s) p₂) : EuclideanSpace ℝ SKIRState) -
      WithLp.toLp 2 (kolmogorovDrift (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
        φ₂ (zK s) (zI s) p₂)‖ ≤
      8 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) * DΘ := by
  dsimp only
  have hG := hII.1
  have hA0 : 0 ≤ G.controlBound := hG.2.1
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hx₁ := hG.2.2.2.2.1 x₁
  let Dθ := |G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
    |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| + |G.terminalPenalty x₁ - G.terminalPenalty x₂|
  let D0 := |G.initDist x₁ .S - G.initDist x₂ .S| + |G.initDist x₁ .K - G.initDist x₂ .K| +
    |G.initDist x₁ .I - G.initDist x₂ .I| + |G.initDist x₁ .R - G.initDist x₂ .R|
  let DΘ := Dθ + D0
  have hDθ0 : 0 ≤ Dθ := by positivity
  have hD00 : 0 ≤ D0 := by positivity
  have hDΘ0 : 0 ≤ DΘ := add_nonneg hDθ0 hD00
  let δ := 8 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) * DΘ
  have hδ0 : 0 ≤ δ := by positivity
  let φ₁ : SKIRState → ℝ := fun e' ↦
    clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e'
      (zK s) (zI s) (hjbAgentTrajectory G x₁ zK zI s)
  let φ₂ : SKIRState → ℝ := fun e' ↦
    clampedOptRate G.controlBound (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI s e'
      (zK s) (zI s) (hjbAgentTrajectory G x₂ zK zI s)
  have hφ_diff : ∀ e', |φ₁ e' - φ₂ e'| ≤ Cφ * DΘ := fun e' ↦
    (abs_clampedOptRate_agent_sub_le hII hzK_cont hzI_cont hzK_mem hzI_mem
      hUmax0 hCu0 hUmax hCu x₁ x₂ hs' e').trans
      (mul_le_mul hCφ (by dsimp [DΘ]; linarith) hDθ0 hCφ0)
  have hcoord (e0 : SKIRState) :
      |kolmogorovDrift (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
          φ₁ (zK s) (zI s) p₂ e0 -
        kolmogorovDrift (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
          φ₂ (zK s) (zI s) p₂ e0| ≤
        4 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) * DΘ := by
    have hdiff : kolmogorovDrift (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
          φ₁ (zK s) (zI s) p₂ e0 -
        kolmogorovDrift (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
          φ₂ (zK s) (zI s) p₂ e0 =
        ∑ e' : SKIRState, p₂ e' *
          (transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
              (φ₁ e') (zK s) (zI s) e' e0 -
            transitionRate (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
              (φ₂ e') (zK s) (zI s) e' e0) := by
      simp only [kolmogorovDrift_def, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff]
    calc |∑ e' : SKIRState, p₂ e' *
            (transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
                (φ₁ e') (zK s) (zI s) e' e0 -
              transitionRate (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
                (φ₂ e') (zK s) (zI s) e' e0)|
      _ ≤ ∑ e' : SKIRState, |p₂ e' *
            (transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
                (φ₁ e') (zK s) (zI s) e' e0 -
              transitionRate (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
                (φ₂ e') (zK s) (zI s) e' e0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e' : SKIRState,
            (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) * DΘ := by
          refine Finset.sum_le_sum fun e' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hp₂_dist.nonneg e')]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hp₂_dist.le_one e')).trans ?_
          let qA := transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
            (φ₁ e') (zK s) (zI s) e' e0
          let qB := transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
            (φ₂ e') (zK s) (zI s) e' e0
          let qC := transitionRate (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
            (φ₂ e') (zK s) (zI s) e' e0
          have hqAB : |qA - qB| ≤ 2 * βBar * G.controlBound * (Cφ * DΘ) :=
            (abs_transitionRate_sub_control_le hx₁.1 hx₁.2.1 hx₁.2.2.1
              (hII.2.2.2.2.2.2.2.2.2.2.1 x₁).1 (hII.2.2.2.2.2.2.2.2.2.2.1 x₁).2.1
              (hII.2.2.2.2.2.2.2.2.2.2.1 x₁).2.2 (hzK_mem s hs') (hzI_mem s hs') e' e0).trans
              (mul_le_mul_of_nonneg_left (hφ_diff e') (by positivity))
          have htp : 0 ≤ |G.terminalPenalty x₁ - G.terminalPenalty x₂| := abs_nonneg _
          have hqBC : |qB - qC| ≤ (2 * G.controlBound ^ 2 + 1) * DΘ :=
            (abs_transitionRate_sub_params_le (clampedOptRate_mem_Icc hA0 _ _ _ _ _ _ _ _ _)
              (hzK_mem s hs') (hzI_mem s hs') e' e0).trans
              (mul_le_mul_of_nonneg_left (by dsimp [DΘ, Dθ]; linarith) (by positivity))
          have htri := abs_sub_le qA qB qC
          linarith
      _ = 4 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) * DΘ := by
          rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]
          push_cast; ring
  rw [← sq_le_sq₀ (norm_nonneg _) hδ0, EuclideanSpace.real_norm_sq_eq]
  calc ∑ e0 : SKIRState,
        (kolmogorovDrift (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
            φ₁ (zK s) (zI s) p₂ e0 -
          kolmogorovDrift (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
            φ₂ (zK s) (zI s) p₂ e0) ^ 2
    _ ≤ ∑ _e0 : SKIRState,
          (4 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) * DΘ) ^ 2 := by
        refine Finset.sum_le_sum fun e0 _ ↦ ?_
        rw [← sq_abs]
        have h0 := abs_nonneg
          (kolmogorovDrift (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
              φ₁ (zK s) (zI s) p₂ e0 -
            kolmogorovDrift (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
              φ₂ (zK s) (zI s) p₂ e0)
        exact sq_le_sq' (by linarith [hcoord e0]) (hcoord e0)
    _ = 4 * (4 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) * DΘ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; norm_num
    _ = δ ^ 2 := by dsimp [δ]; ring

private lemma norm_agentStateTrajectory_agent_sub_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    (x₁ x₂ : I) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) :
    let Lf := runningCostBound lamKBar lamIBar G.controlBound
    let Umax := G.horizon * Lf + cBar
    let Cu := (32 * (2 * G.controlBound ^ 2 + 1) * Umax + 2) *
      Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)
    let Cφ := lamIBar + 4 * G.controlBound * Umax + 4 * βBar * G.controlBound * Cu
    let Cp := (8 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) + 2) *
      Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)
    let φ₁ : ℝ → SKIRState → ℝ := fun s e' ↦
      clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e'
        (zK s) (zI s) (hjbAgentTrajectory G x₁ zK zI s)
    let φ₂ : ℝ → SKIRState → ℝ := fun s e' ↦
      clampedOptRate G.controlBound (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI s e'
        (zK s) (zI s) (hjbAgentTrajectory G x₂ zK zI s)
    ‖(WithLp.toLp 2 (agentStateTrajectory G x₁ zK zI φ₁ t) : EuclideanSpace ℝ SKIRState) -
      WithLp.toLp 2 (agentStateTrajectory G x₂ zK zI φ₂ t)‖ ≤
      Cp * (|G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
        |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| +
        |G.terminalPenalty x₁ - G.terminalPenalty x₂| +
        (|G.initDist x₁ .S - G.initDist x₂ .S| + |G.initDist x₁ .K - G.initDist x₂ .K| +
          |G.initDist x₁ .I - G.initDist x₂ .I| + |G.initDist x₁ .R - G.initDist x₂ .R|)) := by
  dsimp only
  have hG := hII.1
  have hA0 : 0 ≤ G.controlBound := hG.2.1
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hμBar0 : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  let Umax := G.horizon * Lf + cBar
  have hLf_nn : 0 ≤ Lf := by
    dsimp only [Lf]; rw [runningCostBound_def]
    exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
  have hUmax_nn : 0 ≤ Umax := add_nonneg (mul_nonneg hG.1.le hLf_nn) hII.2.2.2.2.1.le
  obtain ⟨Cu, hCu0, hCu_eq, hCu⟩ : ∃ Cu : ℝ, 0 ≤ Cu ∧
      Cu = (32 * (2 * G.controlBound ^ 2 + 1) * Umax + 2) *
        Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon) ∧
      ∀ (y₁ y₂ : I) {s : ℝ}, s ∈ Icc 0 G.horizon → ∀ e',
        |hjbAgentTrajectory G y₁ zK zI s e' - hjbAgentTrajectory G y₂ zK zI s e'| ≤
          Cu * (|G.βS y₁ - G.βS y₂| + |G.βK y₁ - G.βK y₂| + |G.βI y₁ - G.βI y₂| +
            |G.μK y₁ - G.μK y₂| + |G.μI y₁ - G.μI y₂| +
            |G.terminalPenalty y₁ - G.terminalPenalty y₂|) := by
    refine ⟨(32 * (2 * G.controlBound ^ 2 + 1) * Umax + 2) *
      Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon),
      mul_nonneg (by positivity) (Real.exp_nonneg _), rfl, fun y₁ y₂ {s} hs e' ↦ ?_⟩
    have h1 := norm_hjbAgentTrajectory_agent_sub_le hII hzK_cont hzI_cont hzK_mem hzI_mem y₁ y₂ hs
    have h2 : |hjbAgentTrajectory G y₁ zK zI s e' - hjbAgentTrajectory G y₂ zK zI s e'| ≤
        ‖(WithLp.toLp 2 (hjbAgentTrajectory G y₁ zK zI s) : EuclideanSpace ℝ SKIRState) -
          WithLp.toLp 2 (hjbAgentTrajectory G y₂ zK zI s)‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le ((WithLp.toLp 2 (hjbAgentTrajectory G y₁ zK zI s) :
          EuclideanSpace ℝ SKIRState) - WithLp.toLp 2 (hjbAgentTrajectory G y₂ zK zI s)) e'
    exact h2.trans h1
  let Cφ := lamIBar + 4 * G.controlBound * Umax + 4 * βBar * G.controlBound * Cu
  have hCφ0 : 0 ≤ Cφ := by
    have : 0 ≤ lamIBar := hII.2.2.2.1.le
    positivity
  let Cp := (8 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) + 2) *
    Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)
  let Dθ := |G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
    |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| + |G.terminalPenalty x₁ - G.terminalPenalty x₂|
  let D0 := |G.initDist x₁ .S - G.initDist x₂ .S| + |G.initDist x₁ .K - G.initDist x₂ .K| +
    |G.initDist x₁ .I - G.initDist x₂ .I| + |G.initDist x₁ .R - G.initDist x₂ .R|
  let DΘ := Dθ + D0
  have hDθ0 : 0 ≤ Dθ := by positivity
  have hD00 : 0 ≤ D0 := by positivity
  have hDΘ0 : 0 ≤ DΘ := add_nonneg hDθ0 hD00
  let u₁ := hjbAgentTrajectory G x₁ zK zI
  let u₂ := hjbAgentTrajectory G x₂ zK zI
  have hu_spec₁ := hjbAgentTrajectory_spec hII x₁ hzK_cont hzI_cont hzK_mem hzI_mem
  have hu_spec₂ := hjbAgentTrajectory_spec hII x₂ hzK_cont hzI_cont hzK_mem hzI_mem
  let φ₁ : ℝ → SKIRState → ℝ := fun s e' ↦
    clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e' (zK s) (zI s) (u₁ s)
  let φ₂ : ℝ → SKIRState → ℝ := fun s e' ↦
    clampedOptRate G.controlBound (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI s e' (zK s) (zI s) (u₂ s)
  have hφ_cont : ∀ (x : I) (u : ℝ → SKIRState → ℝ),
      (∀ e', ContinuousOn (fun s ↦ u s e') (Icc 0 G.horizon)) →
      IsAdmissibleControl G (fun s e' ↦
        clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
          (zK s) (zI s) (u s)) := fun x u huc ↦ by
    refine ⟨fun e' ↦ ?_, fun _ _ _ ↦ clampedOptRate_mem_Icc hA0 _ _ _ _ _ _ _ _ _⟩
    have hunc : ContinuousOn (fun s ↦
        unconstrainedOptRate (G.βS x) (G.βK x) (G.βI x) G.lamI s e' (zK s) (zI s) (u s))
        (Icc 0 G.horizon) := by
      cases e' <;> simp only [unconstrainedOptRate_S, unconstrainedOptRate_K,
        unconstrainedOptRate_I, unconstrainedOptRate_R]
      · exact (continuousOn_const.add ((continuousOn_const.mul hzK_cont).mul
          ((huc .S).sub (huc .K)))).add
          ((continuousOn_const.mul hzI_cont).mul ((huc .S).sub (huc .I)))
      · exact continuousOn_const.add ((continuousOn_const.mul hzI_cont).mul
          ((huc .K).sub (huc .I)))
      · exact continuousOn_const.mul ((hG.2.2.1.add continuousOn_const).add
          ((continuousOn_const.mul hzK_cont).mul ((huc .I).sub (huc .K))))
      · exact continuousOn_const
    exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hunc
  have hadm₁ := hφ_cont x₁ u₁ hu_spec₁.1
  have hadm₂ := hφ_cont x₂ u₂ hu_spec₂.1
  have hx₁ := hG.2.2.2.2.1 x₁
  have hx₂ := hG.2.2.2.2.1 x₂
  have hμx₁ := hII.2.2.2.2.2.2.2.2.2.2.2 x₁
  let p₁ := agentStateTrajectory G x₁ zK zI φ₁
  let p₂ := agentStateTrajectory G x₂ zK zI φ₂
  have hspec₁ := agentStateTrajectory_spec G x₁ hG.1.le hx₁.1 hx₁.2.1 hx₁.2.2.1 hx₁.2.2.2.1
    hx₁.2.2.2.2.1 (hG.2.2.2.2.2.1 x₁) hzK_cont hzI_cont (fun s hs ↦ (hzK_mem s hs).1)
    (fun s hs ↦ (hzI_mem s hs).1) hadm₁
  have hspec₂ := agentStateTrajectory_spec G x₂ hG.1.le hx₂.1 hx₂.2.1 hx₂.2.2.1 hx₂.2.2.2.1
    hx₂.2.2.2.2.1 (hG.2.2.2.2.2.1 x₂) hzK_cont hzI_cont (fun s hs ↦ (hzK_mem s hs).1)
    (fun s hs ↦ (hzI_mem s hs).1) hadm₂
  let q₁ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (p₁ s)
  let q₂ : ℝ → EuclideanSpace ℝ SKIRState := fun s ↦ WithLp.toLp 2 (p₂ s)
  let v₁ : ℝ → EuclideanSpace ℝ SKIRState → EuclideanSpace ℝ SKIRState := fun s q ↦
    WithLp.toLp 2 (kolmogorovDrift (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
      (φ₁ s) (zK s) (zI s) q)
  let v₂ : ℝ → EuclideanSpace ℝ SKIRState → EuclideanSpace ℝ SKIRState := fun s q ↦
    WithLp.toLp 2 (kolmogorovDrift (G.βS x₂) (G.βK x₂) (G.βI x₂) (G.μK x₂) (G.μI x₂)
      (φ₂ s) (zK s) (zI s) q)
  have hq₁_cont : ContinuousOn q₁ (Icc 0 G.horizon) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hspec₁.1.1)
  have hq₂_cont : ContinuousOn q₂ (Icc 0 G.horizon) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hspec₂.1.1)
  have hq₁_d : ∀ s ∈ Ioo 0 G.horizon, HasDerivAt q₁ (v₁ s (q₁ s)) s := fun s hs ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hspec₁.1.2.2 s hs))
  have hq₂_d : ∀ s ∈ Ioo 0 G.horizon, HasDerivAt q₂ (v₂ s (q₂ s)) s := fun s hs ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr (hspec₂.1.2.2 s hs))
  let L_KFP := 8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1
  have hL_pos : 0 < L_KFP := by
    have : 0 ≤ 8 * (2 * βBar * G.controlBound ^ 2 + μBar) := by positivity
    dsimp [L_KFP]; linarith
  let δ := 8 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) * DΘ
  have hδ0 : 0 ≤ δ := by positivity
  have hpert : ∀ s ∈ Ioo 0 G.horizon, ‖v₁ s (q₂ s) - v₂ s (q₂ s)‖ ≤ δ := fun s hs ↦
    norm_kfpParamField_sub_le hII hzK_cont hzI_cont hzK_mem hzI_mem hUmax_nn hCu0 hCφ0
      le_rfl le_rfl hCu x₁ x₂ (Ioo_subset_Icc_self hs) (hspec₂.2 s (Ioo_subset_Icc_self hs))
  let Qmax := 2 * βBar * G.controlBound ^ 2 + μBar
  have hQmax0 : 0 ≤ Qmax := by positivity
  have hlip_kfp : ∀ s ∈ Ioo 0 G.horizon,
      ∀ a ∈ ODE.boxCube SKIRState 0 1, ∀ b ∈ ODE.boxCube SKIRState 0 1,
        ‖v₁ s a - v₁ s b‖ ≤ L_KFP * ‖a - b‖ := by
    intro s hs a _ b _
    have hs' : s ∈ Icc 0 G.horizon := Ioo_subset_Icc_self hs
    have hcoord (e0 : SKIRState) : |v₁ s a e0 - v₁ s b e0| ≤ 4 * Qmax * ‖a - b‖ := by
      have hdiff : v₁ s a e0 - v₁ s b e0 =
          ∑ e' : SKIRState, (a e' - b e') *
            transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
              (φ₁ s e') (zK s) (zI s) e' e0 := by
        simp only [v₁, kolmogorovDrift_def, ← Finset.sum_sub_distrib, ← sub_mul]
      rw [hdiff]
      calc |∑ e' : SKIRState, (a e' - b e') *
              transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
                (φ₁ s e') (zK s) (zI s) e' e0|
        _ ≤ ∑ e' : SKIRState, |(a e' - b e') *
              transitionRate (G.βS x₁) (G.βK x₁) (G.βI x₁) (G.μK x₁) (G.μI x₁)
                (φ₁ s e') (zK s) (zI s) e' e0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e' : SKIRState, ‖a - b‖ * Qmax := by
            refine Finset.sum_le_sum fun e' _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul ?_
              (abs_transitionRate_le hx₁.1 hx₁.2.1 hx₁.2.2.1 hx₁.2.2.2.1 hx₁.2.2.2.2.1
                (hII.2.2.2.2.2.2.2.2.2.2.1 x₁).1 (hII.2.2.2.2.2.2.2.2.2.2.1 x₁).2.1
                (hII.2.2.2.2.2.2.2.2.2.2.1 x₁).2.2 hμx₁.1 hμx₁.2 (hadm₁.2 s hs' e')
                (hzK_mem s hs') (hzI_mem s hs') e' e0)
              (abs_nonneg _) (norm_nonneg _)
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (a - b) e'
        _ = 4 * Qmax * ‖a - b‖ := by
            rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]
            push_cast; ring
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_pos.le (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq]
    calc ∑ e0 : SKIRState, (v₁ s a e0 - v₁ s b e0) ^ 2
      _ ≤ ∑ _e0 : SKIRState, (4 * Qmax * ‖a - b‖) ^ 2 := by
          refine Finset.sum_le_sum fun e0 _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (v₁ s a e0 - v₁ s b e0), hcoord e0])
            (hcoord e0)
      _ = 4 * (4 * Qmax * ‖a - b‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, SKIRState.card_eq, nsmul_eq_mul]; norm_num
      _ ≤ L_KFP ^ 2 * ‖a - b‖ ^ 2 := by
          have hle' : 2 * (4 * Qmax * ‖a - b‖) ≤ L_KFP * ‖a - b‖ := by
            dsimp [L_KFP, Qmax]; nlinarith [norm_nonneg (a - b)]
          calc 4 * (4 * Qmax * ‖a - b‖) ^ 2
            _ = (2 * (4 * Qmax * ‖a - b‖)) ^ 2 := by ring
            _ ≤ (L_KFP * ‖a - b‖) ^ 2 := pow_le_pow_left₀ (by positivity) hle' 2
            _ = L_KFP ^ 2 * ‖a - b‖ ^ 2 := mul_pow _ _ _
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := v₁) (v₂ := v₂) (s := fun _ ↦ ODE.boxCube SKIRState 0 1)
    (x := q₁) (y := q₂)
    (L := L_KFP) (δ := δ) hq₁_cont hq₁_d
    (fun s hs e0 ↦ ⟨(hspec₁.2 s (Ioo_subset_Icc_self hs)).nonneg e0,
      (hspec₁.2 s (Ioo_subset_Icc_self hs)).le_one e0⟩)
    hq₂_cont hq₂_d
    (fun s hs e0 ↦ ⟨(hspec₂.2 s (Ioo_subset_Icc_self hs)).nonneg e0,
      (hspec₂.2 s (Ioo_subset_Icc_self hs)).le_one e0⟩)
    hlip_kfp hpert t ht
  have hq0 : ‖q₁ 0 - q₂ 0‖ ≤ 2 * DΘ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
      SKIRState.sum_eq]
    have hcoord0 (e0 : SKIRState) : (q₁ 0 e0 - q₂ 0 e0) ^ 2 ≤ DΘ ^ 2 := by
      have hd0 : q₁ 0 e0 - q₂ 0 e0 = G.initDist x₁ e0 - G.initDist x₂ e0 := by
        change p₁ 0 e0 - p₂ 0 e0 = _
        dsimp only [p₁, p₂]
        rw [hspec₁.1.2.1 e0, hspec₂.1.2.1 e0]
      rw [hd0, ← sq_abs]
      refine sq_le_sq' (by linarith [abs_nonneg (G.initDist x₁ e0 - G.initDist x₂ e0)]) ?_
      cases e0 <;> dsimp [DΘ, D0] <;>
        linarith [abs_nonneg (G.initDist x₁ .S - G.initDist x₂ .S),
          abs_nonneg (G.initDist x₁ .K - G.initDist x₂ .K),
          abs_nonneg (G.initDist x₁ .I - G.initDist x₂ .I),
          abs_nonneg (G.initDist x₁ .R - G.initDist x₂ .R)]
    have hsum4 : (q₁ 0 .S - q₂ 0 .S) ^ 2 +
        ((q₁ 0 .K - q₂ 0 .K) ^ 2 + ((q₁ 0 .I - q₂ 0 .I) ^ 2 + (q₁ 0 .R - q₂ 0 .R) ^ 2)) ≤
        4 * DΘ ^ 2 := by
      linarith only [hcoord0 .S, hcoord0 .K, hcoord0 .I, hcoord0 .R]
    simpa only [PiLp.sub_apply, add_assoc, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsum4
  rw [gronwallBound_of_K_ne_0 hL_pos.ne'] at hgr
  have hexp1 : Real.exp (L_KFP * (t - 0)) ≤ Real.exp (L_KFP * G.horizon) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL_pos.le)
  have hexp2 : Real.exp (L_KFP * (t - 0)) - 1 ≤ Real.exp (L_KFP * G.horizon) := by linarith
  have hdiv_le : δ / L_KFP ≤ δ := by
    rw [div_le_iff₀ hL_pos]
    have hL1 : (1 : ℝ) ≤ L_KFP := by
      dsimp [L_KFP]; linarith [show 0 ≤ 8 * (2 * βBar * G.controlBound ^ 2 + μBar) by positivity]
    exact le_mul_of_one_le_right hδ0 hL1
  have hnn_e : 0 ≤ Real.exp (L_KFP * (t - 0)) - 1 := by
    have : 0 ≤ L_KFP * (t - 0) := mul_nonneg hL_pos.le (sub_nonneg.mpr ht.1)
    linarith [Real.one_le_exp this]
  calc ‖q₁ t - q₂ t‖
    _ ≤ ‖q₁ 0 - q₂ 0‖ * Real.exp (L_KFP * (t - 0)) +
          δ / L_KFP * (Real.exp (L_KFP * (t - 0)) - 1) := hgr
    _ ≤ (2 * DΘ) * Real.exp (L_KFP * G.horizon) + δ * Real.exp (L_KFP * G.horizon) :=
        add_le_add (mul_le_mul hq0 hexp1 (Real.exp_nonneg _) (by positivity))
          (mul_le_mul hdiv_le hexp2 hnn_e hδ0)
    _ = _ := by
        dsimp only [Cp, Cφ, δ, Umax, Lf, DΘ, Dθ, D0]
        rw [hCu_eq]; ring

/-- Measurability in the agent index `x ∈ I` of `agentStateTrajectory` driven by the optimal
clamped feedback control from `hjbAgentTrajectory`. -/
theorem measurable_agentStateTrajectory {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_mem : ∀ t ∈ Icc 0 G.horizon, zK t ∈ Icc 0 G.controlBound)
    (hzI_mem : ∀ t ∈ Icc 0 G.horizon, zI t ∈ Icc 0 G.controlBound)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) (e : SKIRState) :
    Measurable (fun x : I ↦
      agentStateTrajectory G x zK zI
        (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
          (zK s) (zI s) (hjbAgentTrajectory G x zK zI s)) t e) := by
  have hG := hII.1
  have hA0 : 0 ≤ G.controlBound := hG.2.1
  have hβBar0 : 0 ≤ βBar := hII.2.2.2.2.2.1.le
  have hμBar0 : 0 ≤ μBar := hII.2.2.2.2.2.2.1.le
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  let Umax := G.horizon * Lf + cBar
  have hLf_nn : 0 ≤ Lf := by
    dsimp only [Lf]; rw [runningCostBound_def]
    exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
  have hUmax_nn : 0 ≤ Umax := add_nonneg (mul_nonneg hG.1.le hLf_nn) hII.2.2.2.2.1.le
  let Cu := (32 * (2 * G.controlBound ^ 2 + 1) * Umax + 2) *
    Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)
  have hCu0 : 0 ≤ Cu := mul_nonneg (by positivity) (Real.exp_nonneg _)
  let Cφ := lamIBar + 4 * G.controlBound * Umax + 4 * βBar * G.controlBound * Cu
  have hCφ0 : 0 ≤ Cφ := by
    have : 0 ≤ lamIBar := hII.2.2.2.1.le
    positivity
  let Cp := (8 * (2 * G.controlBound ^ 2 + 1 + 2 * βBar * G.controlBound * Cφ) + 2) *
    Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)
  have hCp0 : 0 ≤ Cp := mul_nonneg (by positivity) (Real.exp_nonneg _)
  let g : I → (Fin 10 → ℝ) := fun x ↦
    ![G.βS x, G.βK x, G.βI x, G.μK x, G.μI x, G.terminalPenalty x,
      G.initDist x .S, G.initDist x .K, G.initDist x .I, G.initDist x .R]
  refine measurable_of_lipschitz_range (g := g) (C := Cp) (fun i ↦ ?_) hCp0 (fun x₁ x₂ ↦ ?_)
  · fin_cases i
    · exact hG.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hG.2.2.2.2.2.2.2.2.2.2.2.2 .S
    · exact hG.2.2.2.2.2.2.2.2.2.2.2.2 .K
    · exact hG.2.2.2.2.2.2.2.2.2.2.2.2 .I
    · exact hG.2.2.2.2.2.2.2.2.2.2.2.2 .R
  · have hnorm :=
      norm_agentStateTrajectory_agent_sub_le hII hzK_cont hzI_cont hzK_mem hzI_mem x₁ x₂ ht
    have hcoord : |agentStateTrajectory G x₁ zK zI
          (fun s e' ↦ clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e'
            (zK s) (zI s) (hjbAgentTrajectory G x₁ zK zI s)) t e -
        agentStateTrajectory G x₂ zK zI
          (fun s e' ↦ clampedOptRate G.controlBound (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI s e'
            (zK s) (zI s) (hjbAgentTrajectory G x₂ zK zI s)) t e| ≤
        ‖(WithLp.toLp 2 (agentStateTrajectory G x₁ zK zI
            (fun s e' ↦ clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e'
              (zK s) (zI s) (hjbAgentTrajectory G x₁ zK zI s)) t) :
            EuclideanSpace ℝ SKIRState) -
          WithLp.toLp 2 (agentStateTrajectory G x₂ zK zI
            (fun s e' ↦ clampedOptRate G.controlBound (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI s e'
              (zK s) (zI s) (hjbAgentTrajectory G x₂ zK zI s)) t)‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le ((WithLp.toLp 2 (agentStateTrajectory G x₁ zK zI
            (fun s e' ↦ clampedOptRate G.controlBound (G.βS x₁) (G.βK x₁) (G.βI x₁) G.lamI s e'
              (zK s) (zI s) (hjbAgentTrajectory G x₁ zK zI s)) t) :
            EuclideanSpace ℝ SKIRState) -
          WithLp.toLp 2 (agentStateTrajectory G x₂ zK zI
            (fun s e' ↦ clampedOptRate G.controlBound (G.βS x₂) (G.βK x₂) (G.βI x₂) G.lamI s e'
              (zK s) (zI s) (hjbAgentTrajectory G x₂ zK zI s)) t)) e
    have hsum10 : |G.βS x₁ - G.βS x₂| + |G.βK x₁ - G.βK x₂| + |G.βI x₁ - G.βI x₂| +
        |G.μK x₁ - G.μK x₂| + |G.μI x₁ - G.μI x₂| +
        |G.terminalPenalty x₁ - G.terminalPenalty x₂| +
        (|G.initDist x₁ .S - G.initDist x₂ .S| + |G.initDist x₁ .K - G.initDist x₂ .K| +
          |G.initDist x₁ .I - G.initDist x₂ .I| + |G.initDist x₁ .R - G.initDist x₂ .R|) =
        ∑ i : Fin 10, |g x₁ i - g x₂ i| := by
      simp [g, Fin.sum_univ_succ, add_assoc]
    rw [← hsum10]
    exact hcoord.trans hnorm

end Papers.arxiv_2503_09107
