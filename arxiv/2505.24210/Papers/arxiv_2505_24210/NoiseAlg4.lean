module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Tan, Weizhen Wang, Andrea L.
   Bertozzi, Ernest K. Ryu, "STORK: Faster Diffusion And Flow Matching Sampling By Resolving
   Both Stiffness And Structure-Dependence", arXiv:2505.24210 (v2),
   https://arxiv.org/abs/2505.24210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24210.ModelsAndStiffness
public import Papers.arxiv_2505_24210.AlgorithmsAndTaylor

/-!
# Noise-DM STORK-4 Rollout (`v1` Algorithm 4 / `v2` Appendix E)

Formalization of the noise-predicting DM STORK-4 rollout (`alg:STORK_noise_main` in
`arXiv:2505.24210v1`, summarized in prose in `v2` `iclr2026_conference.tex` Appendix E), which pairs
predictor points `(x_{M - 1/2}, x̃_{M - 1})` with second-order `dmNoiseStepNonauto` Taylor updates
on steps `i = M, M - 1, M - 2` before switching to third-order 4-point Taylor updates in the main
phase (`i + 4 ≤ M`).

## Main declarations

* `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout`,
  `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout_of_le`,
  `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout_step_one`,
  `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout_step_two`,
  `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout_step_three`,
  `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout_step`:
  Algorithm 4 backward rollout generalized to arbitrary variable meshes via Newton divided
  differences (`ddDeriv1`, `ddDeriv2`, `ddDeriv*FourPt`) and repaired `dmNoiseStepNonauto`, with
  step unfolding lemmas.
* `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout_uniform_startUp_one`,
  `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout_uniform_startUp_two`,
  `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout_uniform_startUp_three`,
  `Papers.«arxiv-2505.24210».storkNoise4Alg4Rollout_uniform_main`:
  exact algebraic recovery of the literal uniform-grid finite-difference formulas
  (`appendix.tex:123-124`, `132-133`, `136-138`) at every start-up and main-phase step.

## Source correspondence

* `arXiv:2505.24210v2` (`iclr2026_conference.tex`), Appendix E (`app:alg`, prose reference to
  noise-based DM algorithms), instantiating the `arXiv:2505.24210v1`-only pseudocode
  `alg:STORK_noise_main` (`storkNoise4Alg4Rollout`) with variable-mesh divided differences.
-/

public section

namespace Papers.arxiv_2505_24210

open NumericalAnalysis

/-! ### Algorithm 4 Noise-DM Rollout (`appendix.tex:113-144`) -/

section Alg4Def

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private noncomputable def dd2TaylorAtAlg4 (g₀ g₁ g₂ : E) (s₀ s₁ s₂ dt : ℝ) : E :=
  taylorVelocity2 g₀ (ddDeriv1 s₀ s₁ s₂ g₀ g₁ g₂) (ddDeriv2 s₀ s₁ s₂ g₀ g₁ g₂) dt

private noncomputable def dd3TaylorAtAlg4 (g₀ g₁ g₂ g₃ : E) (s₀ s₁ s₂ s₃ dt : ℝ) : E :=
  taylorVelocity3 g₀ (ddDeriv1FourPt s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃)
    (ddDeriv2FourPt s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃) (ddDeriv3FourPt s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃) dt

/-- Backward noise-DM STORK-4 rollout matching Algorithm 4 (`appendix.tex:113-144`), generalized to
variable meshes with local steps `grid (i + 1) - grid i` and Newton divided differences:
* start-up predictors `x_{M - 1/2} = startUpHalfStep` and `x̃_{M - 1} = startUpStep1`;
* `i = M - 1` (paper loop `i = M`): `dmNoiseStepNonauto` with 3-point 2nd-order Taylor at
  `(grid M, tHalf, grid (M - 1))`;
* `i = M - 2` (paper loop `i = M - 1`): `dmNoiseStepNonauto` with 3-point 2nd-order Taylor at
  `(grid (M - 1), tHalf, grid M)`;
* `i = M - 3` (paper loop `i = M - 2`): `dmNoiseStepNonauto` with 3-point 2nd-order Taylor at
  `(grid (M - 2), grid (M - 1), grid M)`;
* `i + 4 ≤ M`: `dmNoiseStepNonauto` with 4-point 3rd-order Taylor (`ddDeriv*FourPt`). -/
noncomputable def storkNoise4Alg4Rollout {s : ℕ} (T : ButcherTableau s) (f g σ : ℝ → ℝ)
    (ε : E → ℝ → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E) (i : ℕ) : E :=
  let v : ℝ → E → E := fun t x ↦ dmRhs f g σ (ε x t) x t
  let hM : ℝ := grid M - grid (M - 1)
  let tHalf : ℝ := grid M - (1 / 2 : ℝ) * hM
  let xHalf : E := startUpHalfStep v (grid M) hM xM
  let xTilde : E := startUpStep1 v (grid M) hM xM
  if M ≤ i then xM
  else if i + 1 = M then
    let e0 := ε xM (grid M)
    let e1 := ε xHalf tHalf
    let e2 := ε xTilde (grid (M - 1))
    ButcherTableau.dmNoiseStepNonauto T f g σ ε
      (fun j ↦ dd2TaylorAtAlg4 e0 e1 e2 (grid M) tHalf (grid (M - 1))
        ((grid i - grid M) * T.nodes j))
      (grid M) (grid i - grid M) xM
  else if i + 2 = M then
    let y1 := storkNoise4Alg4Rollout T f g σ ε grid M xM (M - 1)
    let e0 := ε y1 (grid (M - 1))
    let e1 := ε xHalf tHalf
    let e2 := ε xM (grid M)
    ButcherTableau.dmNoiseStepNonauto T f g σ ε
      (fun j ↦ dd2TaylorAtAlg4 e0 e1 e2 (grid (M - 1)) tHalf (grid M)
        ((grid i - grid (M - 1)) * T.nodes j))
      (grid (M - 1)) (grid i - grid (M - 1)) y1
  else if i + 3 = M then
    let y1 := storkNoise4Alg4Rollout T f g σ ε grid M xM (M - 2)
    let y2 := storkNoise4Alg4Rollout T f g σ ε grid M xM (M - 1)
    let e0 := ε y1 (grid (M - 2))
    let e1 := ε y2 (grid (M - 1))
    let e2 := ε xM (grid M)
    ButcherTableau.dmNoiseStepNonauto T f g σ ε
      (fun j ↦ dd2TaylorAtAlg4 e0 e1 e2 (grid (M - 2)) (grid (M - 1)) (grid M)
        ((grid i - grid (M - 2)) * T.nodes j))
      (grid (M - 2)) (grid i - grid (M - 2)) y1
  else
    let y1 := storkNoise4Alg4Rollout T f g σ ε grid M xM (i + 1)
    let e1 := ε y1 (grid (i + 1))
    let e2 := ε (storkNoise4Alg4Rollout T f g σ ε grid M xM (i + 2)) (grid (i + 2))
    let e3 := ε (storkNoise4Alg4Rollout T f g σ ε grid M xM (i + 3)) (grid (i + 3))
    let e4 := ε (storkNoise4Alg4Rollout T f g σ ε grid M xM (i + 4)) (grid (i + 4))
    ButcherTableau.dmNoiseStepNonauto T f g σ ε
      (fun j ↦ dd3TaylorAtAlg4 e1 e2 e3 e4 (grid (i + 1)) (grid (i + 2)) (grid (i + 3))
        (grid (i + 4)) ((grid i - grid (i + 1)) * T.nodes j))
      (grid (i + 1)) (grid i - grid (i + 1)) y1
termination_by M - i
decreasing_by all_goals omega

/-- Unfolding `storkNoise4Alg4Rollout` for `M ≤ i`. -/
@[simp, grind =]
lemma storkNoise4Alg4Rollout_of_le {s : ℕ} (T : ButcherTableau s) (f g σ : ℝ → ℝ)
    (ε : E → ℝ → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E) {i : ℕ} (hi : M ≤ i) :
    storkNoise4Alg4Rollout T f g σ ε grid M xM i = xM := by
  unfold storkNoise4Alg4Rollout
  simp [hi]

/-- Step `i + 1 = M` (`appendix.tex:120-125`) of `storkNoise4Alg4Rollout`. -/
lemma storkNoise4Alg4Rollout_step_one {s : ℕ} (T : ButcherTableau s) (f g σ : ℝ → ℝ)
    (ε : E → ℝ → E) (grid : ℕ → ℝ) {M i : ℕ} (hi : i + 1 = M) (xM : E) :
    storkNoise4Alg4Rollout T f g σ ε grid M xM i =
      let v : ℝ → E → E := fun t x ↦ dmRhs f g σ (ε x t) x t
      let hM := grid M - grid (M - 1)
      let tHalf := grid M - (1 / 2 : ℝ) * hM
      let xHalf := startUpHalfStep v (grid M) hM xM
      let xTilde := startUpStep1 v (grid M) hM xM
      let e0 := ε xM (grid M)
      let e1 := ε xHalf tHalf
      let e2 := ε xTilde (grid (M - 1))
      ButcherTableau.dmNoiseStepNonauto T f g σ ε
        (fun j ↦ taylorVelocity2 e0 (ddDeriv1 (grid M) tHalf (grid (M - 1)) e0 e1 e2)
          (ddDeriv2 (grid M) tHalf (grid (M - 1)) e0 e1 e2) ((grid i - grid M) * T.nodes j))
        (grid M) (grid i - grid M) xM := by
  conv_lhs =>
    unfold storkNoise4Alg4Rollout
    rw [ite_eq_right (by omega), ite_eq_left hi]
  rfl

/-- Step `i + 2 = M` (`appendix.tex:126-134`, `i = M - 1`) of `storkNoise4Alg4Rollout`. -/
lemma storkNoise4Alg4Rollout_step_two {s : ℕ} (T : ButcherTableau s) (f g σ : ℝ → ℝ)
    (ε : E → ℝ → E) (grid : ℕ → ℝ) {M i : ℕ} (hi : i + 2 = M) (xM : E) :
    storkNoise4Alg4Rollout T f g σ ε grid M xM i =
      let v : ℝ → E → E := fun t x ↦ dmRhs f g σ (ε x t) x t
      let hM := grid M - grid (M - 1)
      let tHalf := grid M - (1 / 2 : ℝ) * hM
      let xHalf := startUpHalfStep v (grid M) hM xM
      let y1 := storkNoise4Alg4Rollout T f g σ ε grid M xM (M - 1)
      let e0 := ε y1 (grid (M - 1))
      let e1 := ε xHalf tHalf
      let e2 := ε xM (grid M)
      ButcherTableau.dmNoiseStepNonauto T f g σ ε
        (fun j ↦ taylorVelocity2 e0 (ddDeriv1 (grid (M - 1)) tHalf (grid M) e0 e1 e2)
          (ddDeriv2 (grid (M - 1)) tHalf (grid M) e0 e1 e2)
          ((grid i - grid (M - 1)) * T.nodes j))
        (grid (M - 1)) (grid i - grid (M - 1)) y1 := by
  conv_lhs =>
    unfold storkNoise4Alg4Rollout
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]
  rfl

/-- Step `i + 3 = M` (`appendix.tex:126-134`, `i = M - 2`) of `storkNoise4Alg4Rollout`. -/
lemma storkNoise4Alg4Rollout_step_three {s : ℕ} (T : ButcherTableau s) (f g σ : ℝ → ℝ)
    (ε : E → ℝ → E) (grid : ℕ → ℝ) {M i : ℕ} (hi : i + 3 = M) (xM : E) :
    storkNoise4Alg4Rollout T f g σ ε grid M xM i =
      let y1 := storkNoise4Alg4Rollout T f g σ ε grid M xM (M - 2)
      let y2 := storkNoise4Alg4Rollout T f g σ ε grid M xM (M - 1)
      let e0 := ε y1 (grid (M - 2))
      let e1 := ε y2 (grid (M - 1))
      let e2 := ε xM (grid M)
      ButcherTableau.dmNoiseStepNonauto T f g σ ε
        (fun j ↦ taylorVelocity2 e0 (ddDeriv1 (grid (M - 2)) (grid (M - 1)) (grid M) e0 e1 e2)
          (ddDeriv2 (grid (M - 2)) (grid (M - 1)) (grid M) e0 e1 e2)
          ((grid i - grid (M - 2)) * T.nodes j))
        (grid (M - 2)) (grid i - grid (M - 2)) y1 := by
  conv_lhs =>
    unfold storkNoise4Alg4Rollout
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]
  rfl

/-- Main-phase step `i + 4 ≤ M` (`appendix.tex:135-140`) of `storkNoise4Alg4Rollout`. -/
lemma storkNoise4Alg4Rollout_step {s : ℕ} (T : ButcherTableau s) (f g σ : ℝ → ℝ)
    (ε : E → ℝ → E) (grid : ℕ → ℝ) {M i : ℕ} (hi : i + 4 ≤ M) (xM : E) :
    storkNoise4Alg4Rollout T f g σ ε grid M xM i =
      let y1 := storkNoise4Alg4Rollout T f g σ ε grid M xM (i + 1)
      let e1 := ε y1 (grid (i + 1))
      let e2 := ε (storkNoise4Alg4Rollout T f g σ ε grid M xM (i + 2)) (grid (i + 2))
      let e3 := ε (storkNoise4Alg4Rollout T f g σ ε grid M xM (i + 3)) (grid (i + 3))
      let e4 := ε (storkNoise4Alg4Rollout T f g σ ε grid M xM (i + 4)) (grid (i + 4))
      ButcherTableau.dmNoiseStepNonauto T f g σ ε
        (fun j ↦ taylorVelocity3 e1
          (ddDeriv1FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4)) e1 e2 e3 e4)
          (ddDeriv2FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4)) e1 e2 e3 e4)
          (ddDeriv3FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4)) e1 e2 e3 e4)
          ((grid i - grid (i + 1)) * T.nodes j))
        (grid (i + 1)) (grid i - grid (i + 1)) y1 := by
  conv_lhs =>
    unfold storkNoise4Alg4Rollout
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  rfl

/-! ### Exact Uniform-Mesh Match with Literal Algorithm 4 Finite Differences -/

/-- On a uniform first step `grid M - grid (M - 1) = h` (`h ≠ 0`), the divided-difference
first/second derivatives at `(grid M, tHalf, grid (M - 1))` recover the literal formulas
`(3 e₀ - 4 e₁ + e₂) / h` and `(e₀ - 2 e₁ + e₂) / (0.25 h^2)` (`appendix.tex:123-124`). -/
theorem storkNoise4Alg4Rollout_uniform_startUp_one {tM h : ℝ} (hh : h ≠ 0) (e0 e1 e2 : E) :
    ddDeriv1 tM (tM - (1 / 2 : ℝ) * h) (tM - h) e0 e1 e2 =
      h⁻¹ • ((3 : ℝ) • e0 - (4 : ℝ) • e1 + e2) ∧
    ddDeriv2 tM (tM - (1 / 2 : ℝ) * h) (tM - h) e0 e1 e2 =
      ((0.25 : ℝ) * h ^ 2)⁻¹ • (e0 - (2 : ℝ) • e1 + e2) := by
  have hneg : -(h / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hh two_ne_zero)
  constructor
  · have h1 := ddDeriv1_uniform tM (-(h / 2)) hneg e0 e1 e2
    rw [show tM + -(h / 2) = tM - (1 / 2 : ℝ) * h by ring,
      show tM + 2 * -(h / 2) = tM - h by ring] at h1
    rw [h1, fd3Deriv1_apply, show (2 * -(h / 2))⁻¹ = -(h⁻¹) by ring]
    module
  · have h2 := ddDeriv2_uniform tM (-(h / 2)) hneg e0 e1 e2
    rw [show tM + -(h / 2) = tM - (1 / 2 : ℝ) * h by ring,
      show tM + 2 * -(h / 2) = tM - h by ring] at h2
    rw [h2, fd3Deriv2_apply, show (-(h / 2)) ^ 2 = (0.25 : ℝ) * h ^ 2 by ring]

/-- On `grid M - grid (M - 1) = h` (`h ≠ 0`), the divided differences at
`(grid (M - 1), tHalf, grid M)` recover `fd3Deriv1`/`fd3Deriv2` at `dt = h / 2`
(`appendix.tex:128, 132-133`). -/
theorem storkNoise4Alg4Rollout_uniform_startUp_two {tM h : ℝ} (hh : h ≠ 0) (e0 e1 e2 : E) :
    ddDeriv1 (tM - h) (tM - (1 / 2 : ℝ) * h) tM e0 e1 e2 = fd3Deriv1 e0 e1 e2 (h / 2) ∧
    ddDeriv2 (tM - h) (tM - (1 / 2 : ℝ) * h) tM e0 e1 e2 = fd3Deriv2 e0 e1 e2 (h / 2) := by
  have hdt : h / 2 ≠ 0 := div_ne_zero hh two_ne_zero
  have h1 := ddDeriv1_uniform (tM - h) (h / 2) hdt e0 e1 e2
  have h2 := ddDeriv2_uniform (tM - h) (h / 2) hdt e0 e1 e2
  rw [show (tM - h) + h / 2 = tM - (1 / 2 : ℝ) * h by ring,
    show (tM - h) + 2 * (h / 2) = tM by ring] at h1 h2
  exact ⟨h1, h2⟩

/-- On uniform steps `grid M - grid (M - 1) = grid (M - 1) - grid (M - 2) = h` (`h ≠ 0`),
the divided differences at `(grid (M - 2), grid (M - 1), grid M)` recover `fd3Deriv1`/`fd3Deriv2`
at `dt = h` (`appendix.tex:130, 132-133`). -/
theorem storkNoise4Alg4Rollout_uniform_startUp_three {tM h : ℝ} (hh : h ≠ 0) (e0 e1 e2 : E) :
    ddDeriv1 (tM - 2 * h) (tM - h) tM e0 e1 e2 = fd3Deriv1 e0 e1 e2 h ∧
    ddDeriv2 (tM - 2 * h) (tM - h) tM e0 e1 e2 = fd3Deriv2 e0 e1 e2 h := by
  have h1 := ddDeriv1_uniform (tM - 2 * h) h hh e0 e1 e2
  have h2 := ddDeriv2_uniform (tM - 2 * h) h hh e0 e1 e2
  rw [show (tM - 2 * h) + h = tM - h by ring,
    show (tM - 2 * h) + 2 * h = tM by ring] at h1 h2
  exact ⟨h1, h2⟩

/-- On uniform main-phase steps `s₀, s₀ + h, s₀ + 2h, s₀ + 3h` (`h ≠ 0`), the 4-point divided
differences recover `fd4Deriv1`, `fd4Deriv2`, and `fd4Deriv3` (`appendix.tex:136-138`). -/
theorem storkNoise4Alg4Rollout_uniform_main {s₀ h : ℝ} (hh : h ≠ 0) (e0 e1 e2 e3 : E) :
    ddDeriv1FourPt s₀ (s₀ + h) (s₀ + 2 * h) (s₀ + 3 * h) e0 e1 e2 e3 =
      fd4Deriv1 e0 e1 e2 e3 h ∧
    ddDeriv2FourPt s₀ (s₀ + h) (s₀ + 2 * h) (s₀ + 3 * h) e0 e1 e2 e3 =
      fd4Deriv2 e0 e1 e2 e3 h ∧
    ddDeriv3FourPt s₀ (s₀ + h) (s₀ + 2 * h) (s₀ + 3 * h) e0 e1 e2 e3 =
      fd4Deriv3 e0 e1 e2 e3 h :=
  ⟨ddDeriv1FourPt_uniform s₀ h hh e0 e1 e2 e3,
   ddDeriv2FourPt_uniform s₀ h hh e0 e1 e2 e3,
   ddDeriv3FourPt_uniform s₀ h hh e0 e1 e2 e3⟩

end Alg4Def

end Papers.arxiv_2505_24210
