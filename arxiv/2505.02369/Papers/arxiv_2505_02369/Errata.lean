module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent-Daniel Yun, "Sharpness-Aware
   Minimization with Z-Score Gradient Filtering", arXiv:2505.02369 (v1),
   https://arxiv.org/abs/2505.02369. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_02369/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One-Step Descent Counterexample for `arXiv:2505.02369v1`

Formalizes a concrete counterexample to the deterministic (`σ_Ω = 0`) single-step descent claim
in Lemma 3 (`contents/4-theoretical-analysis.tex:38-52` and
`contents/appendix/a-convergence.tex:147-161`, inherited by Theorem 4 at
`contents/4-theoretical-analysis.tex:54-68` and `contents/appendix/a-convergence.tex:292-314`,
and by Corollary 5) of Vincent-Daniel Yun, *Sharpness-Aware Minimization with Z-Score Gradient
Filtering* (`arXiv:2505.02369v1`).

In `contents/appendix/a-convergence.tex:170-174`, the derivation replaces $L(w_{t+1/2})$ by
$L(w_t)$ when applying $\beta$-smoothness to $w_{t+1} = w_{t+1/2} - \eta \nabla L_t(w_{t+1/2})$,
omitting the ascent-step loss increase $L(w_{t+1/2}) - L(w_t)$. On the $1$-smooth quadratic
$L(x) = \|x\|^2 / 2$ over $\mathbb{R}^1$ with $\beta = 1$, $\eta = 1/4$, $r = 1/2$, and
$w_0 = e_0 \neq 0$, we obtain $w_{1/2} = \frac{3}{2} e_0$ and $w_1 = \frac{9}{8} e_0$, so
$L(w_1) = 81/128 > 1/2 = L(w_0) > 7/16 = L(w_0) - \frac{\eta}{4}\|\nabla L(w_0)\|^2$.

## Main declarations
- `quadLoss`: the $1$-smooth quadratic loss $x \mapsto \|x\|^2 / 2$ on `EuclideanSpace ℝ (Fin 1)`.
- `errata_lemma3_counterexample`: existence of `(w₀, β, η, r)` satisfying all standing hypotheses
  of Lemma 3 in the deterministic (`σ_Ω = 0`) regime for which the claimed descent inequality
  `quadLoss w₀ - (η / 4) * ‖id w₀‖ ^ 2 < quadLoss wNext` strictly fails (`7 / 16 < 81 / 128`).
- `errata_lemma3_loss_strictly_increases`: on the same witness, the objective value itself strictly
  increases (`quadLoss w₀ < quadLoss wNext`, since `1 / 2 < 81 / 128`).

## Source correspondence
- `contents/4-theoretical-analysis.tex:38-52` & `contents/appendix/a-convergence.tex:147-161`:
  one-step ZSharp-SAM descent claim (Lemma 3).
- `contents/appendix/a-convergence.tex:170-174`: step replacing $L(w_{t+1/2})$ by $L(w_t)$.
- `contents/4-theoretical-analysis.tex:54-68` & `contents/appendix/a-convergence.tex:292-314`:
  convergence rate claim (Theorem 4) built on the one-step descent inequality.
-/

public section

namespace Papers.arxiv_2505_02369

noncomputable section

/-- One-dimensional quadratic test loss `L(x) = ‖x‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def quadLoss (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖x‖ ^ 2 / 2

/-- Unapplied definitional equality for `quadLoss`. -/
theorem quadLoss_def : quadLoss = fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2 :=
  rfl

/-- Pointwise evaluation of `quadLoss`. -/
@[simp, grind =]
theorem quadLoss_apply (x : EuclideanSpace ℝ (Fin 1)) : quadLoss x = ‖x‖ ^ 2 / 2 :=
  rfl

private lemma unitVec_ne_zero : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp at h0

private lemma norm_unitVec : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
  simp

private lemma quadLoss_counterexample_eval :
    let w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let wHalf := w₀ + (1 / 2 : ℝ) • id w₀
    let wNext := wHalf - (1 / 4 : ℝ) • id wHalf
    quadLoss w₀ - ((1 / 4 : ℝ) / 4) * ‖id w₀‖ ^ 2 = 7 / 16 ∧
      quadLoss w₀ = 1 / 2 ∧
      quadLoss wNext = 81 / 128 := by
  dsimp only [id_eq]
  set w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hw₀ : ‖w₀‖ = 1 := norm_unitVec
  have hwHalf : w₀ + (1 / 2 : ℝ) • w₀ = (3 / 2 : ℝ) • w₀ := by
    module
  have hwNext : (3 / 2 : ℝ) • w₀ - (1 / 4 : ℝ) • ((3 / 2 : ℝ) • w₀) = (9 / 8 : ℝ) • w₀ := by
    module
  rw [hwHalf, hwNext]
  simp only [quadLoss_apply, norm_smul, Real.norm_eq_abs, hw₀]
  norm_num

/-- Concrete counterexample to the deterministic (`σ_Ω = 0`) one-step descent inequality
`L(w₁) ≤ L(w₀) - (η / 4) * ‖∇L(w₀)‖ ^ 2`: for the `1`-smooth quadratic `quadLoss` on
`EuclideanSpace ℝ (Fin 1)` with `β = 1`, `η = 1 / 4`, `r = 1 / 2`, and
`w₀ = EuclideanSpace.single 0 1`, all hypotheses hold while
`quadLoss w₀ - (η / 4) * ‖id w₀‖ ^ 2 = 7 / 16 < 81 / 128 = quadLoss wNext`. -/
theorem errata_lemma3_counterexample :
    ∃ (w₀ : EuclideanSpace ℝ (Fin 1)) (β η r : ℝ),
      0 < β ∧
      TauCeti.HasLipschitzGrad β quadLoss id ∧
      0 < η ∧ η ≤ 1 / (4 * β) ∧
      0 < r ∧ β ^ 2 * r ^ 2 ≤ 1 / 4 ∧
      w₀ ≠ 0 ∧
      let wHalf := w₀ + r • id w₀
      let wNext := wHalf - η • id wHalf
      quadLoss w₀ - (η / 4) * ‖id w₀‖ ^ 2 < quadLoss wNext := by
  refine ⟨EuclideanSpace.single 0 1, 1, 1 / 4, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · exact TauCeti.hasLipschitzGrad_half_norm_sq
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact unitVec_ne_zero
  · obtain ⟨h_lhs, _, h_rhs⟩ := quadLoss_counterexample_eval
    dsimp only
    linarith

/-- On the same concrete counterexample (`β = 1`, `η = 1 / 4`, `r = 1 / 2`,
`w₀ = EuclideanSpace.single 0 1`), the quadratic loss itself strictly increases after one
deterministic ZSharp-SAM step (`1 / 2 < 81 / 128`). -/
theorem errata_lemma3_loss_strictly_increases :
    let w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let r : ℝ := 1 / 2
    let η : ℝ := 1 / 4
    let wHalf := w₀ + r • id w₀
    let wNext := wHalf - η • id wHalf
    quadLoss w₀ < quadLoss wNext := by
  obtain ⟨_, h₀, hNext⟩ := quadLoss_counterexample_eval
  dsimp only
  linarith

end

end Papers.arxiv_2505_02369
