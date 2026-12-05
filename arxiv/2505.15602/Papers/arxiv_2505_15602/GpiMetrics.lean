module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mean Absolute Error Evaluation Metrics

Formalization of the Section 5, Appendix C, and Appendix D.1 Mean Absolute Error evaluation
metrics of
Patrick Cheridito, Jean-Loup Dupret, and Donatien Hainaut, *"Deep Learning for Continuous-Time
Stochastic Control with Jumps"* (`arXiv:2505.15602v3`), proved under standard Lean axioms.

## Main declarations

* Test-set MAE evaluation metrics: `gpiPinnMaeV`, `gpiPinnMaeV_apply`, `gpiPinnMaeV_nonneg`,
  `gpiPinnMaeV_self`, `gpiPinnMaeV_comm`, `gpiPinnMaeV_triangle`, `gpiPinnMaeV_eq_zero_iff`,
  `gpiPinnMaeAlpha`, `gpiPinnMaeAlpha_nonneg`, `gpiPinnMaeAlpha_self`, `gpiPinnMaeAlpha_comm`,
  `gpiPinnMaeAlpha_triangle`, `gpiPinnMaeAlpha_eq_zero_iff`.

## Source correspondence

* `GPI2.tex`:
  * Section 5 (`\label{sec:num}`, line 612), Appendix C (`\label{lqr2}`, line
    936), and Appendix D.1 (`\label{optcv}`, line 1074): `gpiPinnMaeV`, `gpiPinnMaeV_apply`,
    `gpiPinnMaeV_nonneg`, `gpiPinnMaeV_self`, `gpiPinnMaeV_comm`, `gpiPinnMaeV_triangle`,
    `gpiPinnMaeV_eq_zero_iff`, `gpiPinnMaeAlpha`, `gpiPinnMaeAlpha_nonneg`, `gpiPinnMaeAlpha_self`,
    `gpiPinnMaeAlpha_comm`, `gpiPinnMaeAlpha_triangle`, `gpiPinnMaeAlpha_eq_zero_iff`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

/-! ### Mean Absolute Error (MAE) Evaluation Metrics -/

section MaeMetrics

variable {d M : ℕ} (txSample : Fin M → ℝ × EuclideanSpace ℝ (Fin d))

/-- Test-set Mean Absolute Error $\mathrm{MAE}_V$ for the value function approximation, defined via
`NeuralNetwork.meanAbsError` over the $M$ test points. -/
abbrev gpiPinnMaeV (vApprox vTrue : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  NeuralNetwork.meanAbsError (fun i : Fin M ↦ vApprox (txSample i))
    (fun i : Fin M ↦ vTrue (txSample i))

/-- Definitional sum formula for $\mathrm{MAE}_V$, expanded via `NeuralNetwork.meanAbsError_def`. -/
theorem gpiPinnMaeV_apply (vApprox vTrue : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    gpiPinnMaeV txSample vApprox vTrue =
      (1 / (M : ℝ)) * ∑ i : Fin M, |vApprox (txSample i) - vTrue (txSample i)| := by
  rw [gpiPinnMaeV, NeuralNetwork.meanAbsError_def, Fintype.card_fin, div_eq_mul_inv, mul_comm,
    one_div]

/-- Nonnegativity of $\mathrm{MAE}_V \ge 0$. -/
theorem gpiPinnMaeV_nonneg (vApprox vTrue : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ gpiPinnMaeV txSample vApprox vTrue :=
  NeuralNetwork.meanAbsError_nonneg _ _

/-- Self-distance vanishes for $\mathrm{MAE}_V$. -/
theorem gpiPinnMaeV_self (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    gpiPinnMaeV txSample v v = 0 :=
  NeuralNetwork.meanAbsError_self _

/-- Symmetry of $\mathrm{MAE}_V$. -/
theorem gpiPinnMaeV_comm (v₁ v₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    gpiPinnMaeV txSample v₁ v₂ = gpiPinnMaeV txSample v₂ v₁ :=
  NeuralNetwork.meanAbsError_comm _ _

/-- Triangle inequality for $\mathrm{MAE}_V$. -/
theorem gpiPinnMaeV_triangle (v₁ v₂ v₃ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    gpiPinnMaeV txSample v₁ v₃ ≤ gpiPinnMaeV txSample v₁ v₂ + gpiPinnMaeV txSample v₂ v₃ :=
  NeuralNetwork.meanAbsError_triangle _ _ _

/-- $\mathrm{MAE}_V = 0$ iff $v_{\mathrm{approx}}$ agrees with $v_{\mathrm{true}}$ at every test
point. -/
theorem gpiPinnMaeV_eq_zero_iff (vApprox vTrue : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    gpiPinnMaeV txSample vApprox vTrue = 0 ↔
      ∀ i : Fin M, vApprox (txSample i) = vTrue (txSample i) :=
  (NeuralNetwork.meanAbsError_eq_zero_iff _ _).trans funext_iff

section MaeAlpha

variable {A : Type*} [NormedAddCommGroup A]

/-- Test-set Mean Absolute Error $\mathrm{MAE}_\alpha$ for the control policy approximation. -/
def gpiPinnMaeAlpha (αApprox αTrue : ℝ × EuclideanSpace ℝ (Fin d) → A) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, ‖αApprox (txSample i) - αTrue (txSample i)‖

theorem gpiPinnMaeAlpha_def (αApprox : ℝ × EuclideanSpace ℝ (Fin d) → A) :
    gpiPinnMaeAlpha txSample αApprox = fun αTrue ↦
      (1 / (M : ℝ)) * ∑ i : Fin M, ‖αApprox (txSample i) - αTrue (txSample i)‖ := by
  ext αTrue; rw [gpiPinnMaeAlpha]

@[simp, grind =]
theorem gpiPinnMaeAlpha_apply (αApprox αTrue : ℝ × EuclideanSpace ℝ (Fin d) → A) :
    gpiPinnMaeAlpha txSample αApprox αTrue =
      (1 / (M : ℝ)) * ∑ i : Fin M, ‖αApprox (txSample i) - αTrue (txSample i)‖ := by
  rw [gpiPinnMaeAlpha]

/-- Nonnegativity of $\mathrm{MAE}_\alpha \ge 0$. -/
theorem gpiPinnMaeAlpha_nonneg (αApprox αTrue : ℝ × EuclideanSpace ℝ (Fin d) → A) :
    0 ≤ gpiPinnMaeAlpha txSample αApprox αTrue :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Self-distance vanishes for $\mathrm{MAE}_\alpha$. -/
theorem gpiPinnMaeAlpha_self (α : ℝ × EuclideanSpace ℝ (Fin d) → A) :
    gpiPinnMaeAlpha txSample α α = 0 := by simp [gpiPinnMaeAlpha_apply]

/-- Symmetry of $\mathrm{MAE}_\alpha$. -/
theorem gpiPinnMaeAlpha_comm (α₁ α₂ : ℝ × EuclideanSpace ℝ (Fin d) → A) :
    gpiPinnMaeAlpha txSample α₁ α₂ = gpiPinnMaeAlpha txSample α₂ α₁ := by
  simp only [gpiPinnMaeAlpha_apply, norm_sub_rev]

/-- Triangle inequality for $\mathrm{MAE}_\alpha$. -/
theorem gpiPinnMaeAlpha_triangle (α₁ α₂ α₃ : ℝ × EuclideanSpace ℝ (Fin d) → A) :
    gpiPinnMaeAlpha txSample α₁ α₃ ≤
      gpiPinnMaeAlpha txSample α₁ α₂ + gpiPinnMaeAlpha txSample α₂ α₃ := by
  rw [gpiPinnMaeAlpha_apply, gpiPinnMaeAlpha_apply, gpiPinnMaeAlpha_apply, ← mul_add,
    ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    norm_sub_le_norm_sub_add_norm_sub (α₁ (txSample i)) (α₂ (txSample i)) (α₃ (txSample i)))
    (by positivity)

/-- For $M > 0$, $\mathrm{MAE}_\alpha = 0$ iff $\alpha_{\mathrm{approx}} = \alpha_{\mathrm{true}}$
on the test batch. -/
theorem gpiPinnMaeAlpha_eq_zero_iff (αApprox αTrue : ℝ × EuclideanSpace ℝ (Fin d) → A)
    (hM : 0 < M) : gpiPinnMaeAlpha txSample αApprox αTrue = 0 ↔
      ∀ i : Fin M, αApprox (txSample i) = αTrue (txSample i) := by
  rw [gpiPinnMaeAlpha_apply, mul_eq_zero,
    or_iff_right (one_div_ne_zero (Nat.cast_ne_zero.mpr hM.ne')),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]; simp [sub_eq_zero]

end MaeAlpha

end MaeMetrics

end Papers.arxiv_2505_15602

end
