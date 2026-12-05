module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19284.FirstKindWitnesses
public import Papers.arxiv_2510_19284.SecondKindWitnesses
public import Papers.arxiv_2510_19284.BacklundGeometry

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Refutation Theorems

Formal machine-checked counterexamples and refutations under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the four statement-level mathematical discrepancies
identified in the compiled source preprint `main.tex`
(`arXiv:2510.19284v1`, submitted 2025-10-22; see `README.md#formalization-notes`):

1. **`erratum_swapped_log_inPlaneEquilibrium_counterexample`** (`main.tex:209-210`,
   `\eqref{eq:membrane_equilibrium}`$_{1,2}$):
   The unit circular cylinder reparametrized by `r(x, y) = (cos(e^x), sin(e^x), y)` on `ℝ²`
   with `A₁ = e^x`, `A₂ = 1`, `κ₁ = -1`, `κ₂ = 0`, normal load `q_n = 1`, and stresses
   `T₁ = 1`, `T₂ = 0` inhabits `MembraneOSurface Set.univ 1`, yet violates the printed
   swapped-scale-factor equation `(T₁)_x + (\log A₁)_x (T₁ - T₂) = 0` everywhere on `ℝ²`.
2. **`erratum_cor_demoulin_omega_secondKind_sign_disproof`** (`main.tex:484-485`,
   Corollary 4.8, 2nd kind):
   On `pseudosphereMembraneOSurfaceSecondKind 1 one_ne_zero` at `pt = (1, 0)`,
   `((κ₁)_x / (κ₁ - κ₂)) (A₁ / A₂) = α_x = -1 / cosh 1 ≠ 0`, refuting `-\alpha_x`.
3. **`erratum_thm_main2_2nd_cosh_typo_disproof`** (`main.tex:777`):
   On `pseudosphere_thm_main2_2nd_witness` at `pt = (3 / 2, 1 / 20)`, `0 < h' pt` and
   `α' pt ≠ 0`, so `cos (α' pt) < cosh (α' pt)` and `A₂' ≠ sin (α') - h' cosh (α')`.
4. **`erratum_bianchi_darboux_matrix_signs_disproof`** (`main.tex:873, 896`, Example 5.3):
   On `bianchi_darboux_cmc_witness` at `pt = 0`, `λ_x(0) = -75 / 16 ≠ -125 / 16` and
   `μ_y(0) = 45 / 16 ≠ 155 / 16`, refuting the printed matrix signs in Example 5.3.

## Main declarations

- `Papers.arxiv_2510_19284.reparamCylinderSurface`,
  `Papers.arxiv_2510_19284.reparamCylinderMembraneOSurface`,
  `Papers.arxiv_2510_19284.erratum_swapped_log_inPlaneEquilibrium_counterexample`,
  `Papers.arxiv_2510_19284.erratum_cor_demoulin_omega_secondKind_sign_disproof`,
  `Papers.arxiv_2510_19284.erratum_thm_main2_2nd_cosh_typo_disproof`,
  `Papers.arxiv_2510_19284.erratum_bianchi_darboux_matrix_signs_disproof`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Erratum 1 (`main.tex:209-210`): swapped scale factors in `\eqref{eq:membrane_equilibrium}`
-/

private lemma hasDerivAt_cos_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (Real.exp t))
      (-Real.sin (Real.exp x) * Real.exp x) x :=
  (Real.hasDerivAt_cos (Real.exp x)).comp x (Real.hasDerivAt_exp x)

private lemma hasDerivAt_sin_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (Real.exp t))
      (Real.cos (Real.exp x) * Real.exp x) x :=
  (Real.hasDerivAt_sin (Real.exp x)).comp x (Real.hasDerivAt_exp x)

private lemma reparamCylinder_rx (pt : Plane2) :
    partialX (fun z ↦ vec3 (Real.cos (Real.exp (z 0)))
      (Real.sin (Real.exp (z 0))) (z 1)) pt =
      vec3 (-Real.sin (Real.exp (pt 0)) * Real.exp (pt 0))
        (Real.cos (Real.exp (pt 0)) * Real.exp (pt 0)) 0 := by
  have hc0 := diff_comp_coord0 (pt := pt) (hasDerivAt_cos_exp (pt 0)).differentiableAt
  have hs0 := diff_comp_coord0 (pt := pt) (hasDerivAt_sin_exp (pt 0)).differentiableAt
  rw [partialX_vec3_of_diff hc0 hs0 (diff_coord1 pt),
    partialX_comp_coord0 (hasDerivAt_cos_exp (pt 0)),
    partialX_comp_coord0 (hasDerivAt_sin_exp (pt 0)),
    partialX_comp_coord1 (f := fun t : ℝ ↦ t) differentiableAt_id]

private lemma reparamCylinder_ry (pt : Plane2) :
    partialY (fun z ↦ vec3 (Real.cos (Real.exp (z 0)))
      (Real.sin (Real.exp (z 0))) (z 1)) pt = vec3 0 0 1 := by
  have hc0 := diff_comp_coord0 (pt := pt) (hasDerivAt_cos_exp (pt 0)).differentiableAt
  have hs0 := diff_comp_coord0 (pt := pt) (hasDerivAt_sin_exp (pt 0)).differentiableAt
  rw [partialY_vec3_of_diff hc0 hs0 (diff_coord1 pt),
    partialY_comp_coord0 (hasDerivAt_cos_exp (pt 0)).differentiableAt,
    partialY_comp_coord0 (hasDerivAt_sin_exp (pt 0)).differentiableAt,
    partialY_comp_coord1 (f := fun t : ℝ ↦ t) (hasDerivAt_id (pt 1))]

private lemma reparamCylinder_unitNormal (pt : Plane2) :
    ParametricSurface.unitNormal (fun z ↦ vec3 (Real.cos (Real.exp (z 0)))
      (Real.sin (Real.exp (z 0))) (z 1)) pt =
      vec3 (Real.cos (Real.exp (pt 0))) (Real.sin (Real.exp (pt 0))) 0 := by
  have hnc : ParametricSurface.normalCross (fun z ↦ vec3 (Real.cos (Real.exp (z 0)))
      (Real.sin (Real.exp (z 0))) (z 1)) pt =
      Real.exp (pt 0) •
        vec3 (Real.cos (Real.exp (pt 0))) (Real.sin (Real.exp (pt 0))) 0 := by
    rw [ParametricSurface.normalCross_def, ParametricSurface.paramTangent_def, ← partialX_def,
      ParametricSurface.paramTangent_def, ← partialY_def,
      reparamCylinder_rx, reparamCylinder_ry, cross_vec3, smul_vec3]
    ext i; fin_cases i <;> simp <;> ring
  have hnorm_vec :
      ‖vec3 (Real.cos (Real.exp (pt 0))) (Real.sin (Real.exp (pt 0))) 0‖ = 1 :=
    norm_vec3_eq_one (by linarith [Real.sin_sq_add_cos_sq (Real.exp (pt 0))])
  have hexp : 0 < Real.exp (pt 0) := Real.exp_pos (pt 0)
  rw [ParametricSurface.unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg hexp.le,
    hnorm_vec, mul_one, smul_smul, inv_mul_cancel₀ hexp.ne', one_smul]

/-- Reparametrized unit circular cylinder `r(x, y) = (cos(e^x), sin(e^x), y)` on `ℝ²`,
having `A₁(x, y) = e^x`, `A₂(x, y) = 1`, `κ₁ = -1`, `κ₂ = 0`, and `p = q = 0`. -/
def reparamCylinderSurface : CurvatureLineSurface Set.univ where
  r pt := vec3 (Real.cos (Real.exp (pt 0))) (Real.sin (Real.exp (pt 0))) (pt 1)
  X pt := vec3 (-Real.sin (Real.exp (pt 0))) (Real.cos (Real.exp (pt 0))) 0
  Y _ := vec3 0 0 1
  A₁ pt := Real.exp (pt 0)
  A₂ _ := 1
  p _ := 0
  q _ := 0
  κ₁ _ := -1
  κ₂ _ := 0
  isOpen_U := isOpen_univ
  contDiff_r := (contDiff_vec3
    (Real.contDiff_cos.comp (Real.contDiff_exp.comp contDiff_coord0))
    (Real.contDiff_sin.comp (Real.contDiff_exp.comp contDiff_coord0))
    contDiff_coord1).contDiffOn
  contDiff_X := (contDiff_vec3
    (Real.contDiff_sin.comp (Real.contDiff_exp.comp contDiff_coord0)).neg
    (Real.contDiff_cos.comp (Real.contDiff_exp.comp contDiff_coord0))
    contDiff_const).contDiffOn
  contDiff_Y := contDiffOn_const
  contDiff_A₁ := (Real.contDiff_exp.comp contDiff_coord0).contDiffOn
  contDiff_A₂ := contDiffOn_const
  contDiff_p := contDiffOn_const
  contDiff_q := contDiffOn_const
  contDiff_κ₁ := contDiffOn_const
  contDiff_κ₂ := contDiffOn_const
  A₁_pos pt _ := Real.exp_pos (pt 0)
  A₂_pos _ _ := zero_lt_one
  inner_XX pt _ := by rw [inner_vec3]; linarith [Real.sin_sq_add_cos_sq (Real.exp (pt 0))]
  inner_YY _ _ := by rw [inner_vec3]; ring
  inner_XY _ _ := by rw [inner_vec3]; ring
  rx_eq pt _ := by
    rw [reparamCylinder_rx, smul_vec3]
    ext i; fin_cases i <;> simp <;> ring
  ry_eq pt _ := by rw [reparamCylinder_ry, one_smul]
  Xy_eq pt _ := by
    have hc0 := diff_comp_coord0 (pt := pt) (hasDerivAt_cos_exp (pt 0)).differentiableAt
    have hs0 := diff_comp_coord0 (pt := pt) (hasDerivAt_sin_exp (pt 0)).differentiableAt
    rw [partialY_vec3_of_diff (diff_neg_plane hs0) hc0 (differentiableAt_const (0 : ℝ)),
      partialY_comp_coord0 (f := fun t : ℝ ↦ -Real.sin (Real.exp t))
        (hasDerivAt_sin_exp (pt 0)).differentiableAt.neg,
      partialY_comp_coord0 (hasDerivAt_cos_exp (pt 0)).differentiableAt]
    ext i; fin_cases i <;> simp [partialY_def]
  Yx_eq _ _ := by simp [partialX_def]
  A₁y_eq pt _ := by
    rw [partialY_comp_coord0 Real.differentiable_exp.differentiableAt, zero_mul]
  A₂x_eq _ _ := by simp [partialX_def]
  Nx_eq pt _ := by
    have hc0 := diff_comp_coord0 (pt := pt) (hasDerivAt_cos_exp (pt 0)).differentiableAt
    have hs0 := diff_comp_coord0 (pt := pt) (hasDerivAt_sin_exp (pt 0)).differentiableAt
    have hev : ParametricSurface.unitNormal (fun z ↦ vec3 (Real.cos (Real.exp (z 0)))
        (Real.sin (Real.exp (z 0))) (z 1)) =
        fun z ↦ vec3 (Real.cos (Real.exp (z 0))) (Real.sin (Real.exp (z 0))) 0 :=
      funext reparamCylinder_unitNormal
    rw [hev, partialX_vec3_of_diff hc0 hs0 (differentiableAt_const (0 : ℝ)),
      partialX_comp_coord0 (hasDerivAt_cos_exp (pt 0)),
      partialX_comp_coord0 (hasDerivAt_sin_exp (pt 0)), smul_vec3]
    ext i; fin_cases i <;> simp [partialX_def] <;> ring
  Ny_eq pt _ := by
    have hc0 := diff_comp_coord0 (pt := pt) (hasDerivAt_cos_exp (pt 0)).differentiableAt
    have hs0 := diff_comp_coord0 (pt := pt) (hasDerivAt_sin_exp (pt 0)).differentiableAt
    have hev : ParametricSurface.unitNormal (fun z ↦ vec3 (Real.cos (Real.exp (z 0)))
        (Real.sin (Real.exp (z 0))) (z 1)) =
        fun z ↦ vec3 (Real.cos (Real.exp (z 0))) (Real.sin (Real.exp (z 0))) 0 :=
      funext reparamCylinder_unitNormal
    rw [hev, partialY_vec3_of_diff hc0 hs0 (differentiableAt_const (0 : ℝ)),
      partialY_comp_coord0 (hasDerivAt_cos_exp (pt 0)).differentiableAt,
      partialY_comp_coord0 (hasDerivAt_sin_exp (pt 0)).differentiableAt]
    ext i; fin_cases i <;> simp [partialY_def]
  H₀y_eq pt _ := by
    rw [partialY_comp_coord0 (f := fun t : ℝ ↦ -(-1 : ℝ) * Real.exp t)
      (Real.differentiable_exp.differentiableAt.const_mul _), zero_mul]
  K₀x_eq _ _ := by simp [partialX_def]

@[simp] theorem reparamCylinderSurface_A₁_def :
    reparamCylinderSurface.A₁ = fun pt ↦ Real.exp (pt 0) := by rfl

@[simp] theorem reparamCylinderSurface_A₂_def :
    reparamCylinderSurface.A₂ = fun _ ↦ 1 := by rfl

@[simp] theorem reparamCylinderSurface_κ₁ (pt : Plane2) :
    reparamCylinderSurface.κ₁ pt = -1 := by rfl

@[simp] theorem reparamCylinderSurface_κ₂ (pt : Plane2) :
    reparamCylinderSurface.κ₂ pt = 0 := by rfl

/-- Global `MembraneOSurface Set.univ 1` instance on `reparamCylinderSurface` with hoop stress
`T₁ = 1`, axial stress `T₂ = 0`, and normal load `q_n = 1`. -/
def reparamCylinderMembraneOSurface : MembraneOSurface Set.univ 1 where
  toCurvatureLineSurface := reparamCylinderSurface
  T₁ _ := 1
  T₂ _ := 0
  differentiable_T₁ _ _ := differentiableAt_const _
  differentiable_T₂ _ _ := differentiableAt_const _
  equilibrium := by
    rw [MembraneEquilibrium_def, InPlaneEquilibrium_def, OutOfPlaneEquilibrium_def]
    refine ⟨fun pt _ ↦ ?_, fun pt _ ↦ by simp⟩
    rw [show reparamCylinderSurface.A₂ = fun _ ↦ 1 from rfl,
      show reparamCylinderSurface.A₁ = fun z ↦ Real.exp (z 0) from rfl]
    refine ⟨by simp [partialX_def], ?_⟩
    rw [partialY_comp_coord0 Real.differentiable_exp.differentiableAt, zero_div, zero_mul]
    simp [partialY_def]

@[simp] theorem reparamCylinderMembraneOSurface_toCurvatureLineSurface :
    reparamCylinderMembraneOSurface.toCurvatureLineSurface = reparamCylinderSurface := by rfl

@[simp] theorem reparamCylinderMembraneOSurface_T₁ (pt : Plane2) :
    reparamCylinderMembraneOSurface.T₁ pt = 1 := by rfl

@[simp] theorem reparamCylinderMembraneOSurface_T₂ (pt : Plane2) :
    reparamCylinderMembraneOSurface.T₂ pt = 0 := by rfl

theorem reparamCylinderMembraneOSurface_T₁_def :
    reparamCylinderMembraneOSurface.T₁ = fun _ ↦ 1 := by rfl

theorem reparamCylinderMembraneOSurface_T₂_def :
    reparamCylinderMembraneOSurface.T₂ = fun _ ↦ 0 := by rfl

/-- **Disproof & counterexample for Erratum 1 (`main.tex:209-210`,
`\eqref{eq:membrane_equilibrium}`$_{1,2}$)**:
`reparamCylinderMembraneOSurface : MembraneOSurface Set.univ 1` satisfies the true Lamé membrane
equilibrium equations (with `q_n = 1 ≠ 0` and distinct principal curvatures `κ₁ = -1 ≠ 0 = κ₂`),
yet the printed swapped-scale-factor equation `(T₁)_x + (\log A₁)_x (T₁ - T₂) = 0` evaluates to
`1 ≠ 0` everywhere on `ℝ²`. -/
theorem erratum_swapped_log_inPlaneEquilibrium_counterexample :
    (reparamCylinderMembraneOSurface.κ₁ 0 ≠ reparamCylinderMembraneOSurface.κ₂ 0 ∧
      ∀ pt : Plane2,
        partialX reparamCylinderMembraneOSurface.T₁ pt +
          (partialX reparamCylinderMembraneOSurface.A₁ pt /
            reparamCylinderMembraneOSurface.A₁ pt) *
            (reparamCylinderMembraneOSurface.T₁ pt - reparamCylinderMembraneOSurface.T₂ pt) = 1 ∧
        partialX reparamCylinderMembraneOSurface.T₁ pt +
          (partialX reparamCylinderMembraneOSurface.A₁ pt /
            reparamCylinderMembraneOSurface.A₁ pt) *
            (reparamCylinderMembraneOSurface.T₁ pt - reparamCylinderMembraneOSurface.T₂ pt) ≠ 0) ∧
    ¬ (∀ {U : Set Plane2} {q_n : ℝ} (_hqn : q_n ≠ 0) (M : MembraneOSurface U q_n),
      ∀ pt ∈ U,
        partialX M.T₁ pt + (partialX M.A₁ pt / M.A₁ pt) * (M.T₁ pt - M.T₂ pt) = 0 ∧
        partialY M.T₂ pt + (partialY M.A₂ pt / M.A₂ pt) * (M.T₂ pt - M.T₁ pt) = 0) := by
  have hval : ∀ pt : Plane2,
      partialX reparamCylinderMembraneOSurface.T₁ pt +
        (partialX reparamCylinderMembraneOSurface.A₁ pt /
          reparamCylinderMembraneOSurface.A₁ pt) *
          (reparamCylinderMembraneOSurface.T₁ pt - reparamCylinderMembraneOSurface.T₂ pt) = 1 := by
    intro pt
    have hT₁x : partialX reparamCylinderMembraneOSurface.T₁ pt = 0 := by
      rw [reparamCylinderMembraneOSurface_T₁_def]; simp [partialX_def]
    have hA₁x : partialX reparamCylinderMembraneOSurface.A₁ pt = Real.exp (pt 0) := by
      rw [show reparamCylinderMembraneOSurface.A₁ = fun z ↦ Real.exp (z 0) from rfl]
      exact partialX_comp_coord0 (Real.hasDerivAt_exp (pt 0))
    rw [hT₁x, hA₁x]
    simp
  refine ⟨⟨by simp, fun pt ↦ ⟨hval pt, by rw [hval pt]; exact one_ne_zero⟩⟩, ?_⟩
  intro hbad
  have h0 := (hbad (U := Set.univ) (q_n := 1) one_ne_zero reparamCylinderMembraneOSurface 0
    trivial).1
  rw [hval 0] at h0
  exact one_ne_zero h0

/-! ### Erratum 2 (`main.tex:484-485`): sign of `α_x` in Corollary 4.8 (2nd kind) -/

/-- **Disproof for Erratum 2 (`main.tex:484-485`, Corollary 4.8, 2nd kind)**:
On `M := pseudosphereMembraneOSurfaceSecondKind 1 one_ne_zero` at `pt = (1, 0)`,
`((κ₁)_x / (κ₁ - κ₂)) (A₁ / A₂) = α_x = -1 / cosh 1 ≠ 0`, refuting the printed right-hand side
`-α_x` in `main.tex:484-485`. -/
theorem erratum_cor_demoulin_omega_secondKind_sign_disproof :
    let M := pseudosphereMembraneOSurfaceSecondKind 1 one_ne_zero
    let pt : Plane2 := WithLp.toLp 2 ![1, 0]
    (pt ∈ {z : Plane2 | 0 < z 0} ∧
      partialX M.α pt = -1 / Real.cosh 1 ∧
      partialX M.α pt ≠ 0 ∧
      (partialX M.κ₁ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₁ pt / M.A₂ pt) ≠ -partialX M.α pt) ∧
    ¬ (∀ {U : Set Plane2} {q_n : ℝ} (M : MembraneOSurfaceSecondKind U q_n),
      ∀ pt ∈ U,
        (partialX M.κ₁ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₁ pt / M.A₂ pt) = -partialX M.α pt ∧
        (partialY M.κ₂ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₂ pt / M.A₁ pt) = -partialY M.α pt) := by
  dsimp only
  let M := pseudosphereMembraneOSurfaceSecondKind 1 one_ne_zero
  let pt : Plane2 := WithLp.toLp 2 ![1, 0]
  have hpt : pt ∈ {z : Plane2 | 0 < z 0} := by norm_num [pt]
  have hαx : partialX M.α pt = -1 / Real.cosh 1 := by
    simpa [pt] using pseudosphere_alpha_partialX one_ne_zero hpt
  have hαx_ne : partialX M.α pt ≠ 0 := by
    rw [hαx]
    exact div_ne_zero (by norm_num) (Real.cosh_pos 1).ne'
  have hid := (cor_demoulin_omega_secondKind M).1 pt hpt |>.1
  have hneq : (partialX M.κ₁ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₁ pt / M.A₂ pt) ≠
      -partialX M.α pt := by
    rw [hid]
    intro heq
    exact hαx_ne (by linarith)
  refine ⟨⟨hpt, hαx, hαx_ne, hneq⟩, ?_⟩
  intro hbad
  exact hneq (hbad M pt hpt).1

/-! ### Erratum 3 (`main.tex:777`): `cosh α'` typo in Theorem 5.2 -/

/-- **Disproof for Erratum 3 (`main.tex:777`)**:
On `pseudosphere_thm_main2_2nd_witness` at `pt = (3 / 2, 1 / 20) ∈ U_ps`, we have `0 < h' pt` and
`sin (α' pt) ≠ 0`, hence `α' pt ≠ 0` and `cos (α' pt) ≤ 1 < cosh (α' pt)`, so
`A₂' = sin (α') - h' cos (α') ≠ sin (α') - h' cosh (α')`. This directly refutes the printed
`cosh α'` formula in `main.tex:777` under all standing hypotheses of Theorem 5.2. -/
theorem erratum_thm_main2_2nd_cosh_typo_disproof :
    (let U_ps : Set Plane2 :=
      {pt : Plane2 | 1 < pt 0 ∧ pt 0 < 2 ∧ 0 < pt 1 ∧ pt 1 < 1 / 10}
    let M := pseudosphereMembraneOSurfaceSecondKind 2 (by norm_num)
    let om : Plane2 → ℝ := fun pt ↦ 1 - Real.tanh (pt 0) * Real.sin (2 * pt 1)
    let phi : Plane2 → ℝ := fun pt ↦ Real.sin (2 * pt 1) / Real.cosh (pt 0)
    let chi : Plane2 → ℝ := fun pt ↦ 8 / 3 - om pt
    let nu : Plane2 → ℝ := fun z ↦ backlundNu 2 (om z) (phi z) (chi z)
    let α' : Plane2 → ℝ := fun z ↦ backlundSecondKindAlpha (M.h z) (M.α z) (M.ξ z) (om z) (phi z)
    let h' : Plane2 → ℝ := fun z ↦ backlundSecondKindH 2 (M.h z) (M.ξ z) (om z) (phi z) (chi z)
    let pt : Plane2 := WithLp.toLp 2 ![3 / 2, 1 / 20]
    let K₀ := -Real.exp (M.ξ pt) * Real.cos (M.α pt)
    let A₂ := Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt)
    let A₂b := (2 / 2 : ℝ) * Real.exp (-M.ξ pt) *
      ((1 - M.h pt ^ 2) * Real.cos (M.α pt) + 2 * M.h pt * Real.sin (M.α pt))
    let K := backlundAuxK 2 (3 / 2) K₀ A₂ A₂b (om pt) (phi pt) (nu pt)
    pt ∈ U_ps ∧
    backlundA₂ A₂ K (3 / 2) (om pt) (phi pt) (nu pt) ≠
      Real.sin (α' pt) - h' pt * Real.cosh (α' pt)) ∧
    ¬ (∀ {U : Set Plane2} {q_n m : ℝ} {h α ξ lam mu om phi chi : Plane2 → ℝ},
      IsOpen U → m ≠ 0 →
      ContDiffOn ℝ 2 h U → ContDiffOn ℝ 2 α U → ContDiffOn ℝ 2 ξ U →
      ContDiffOn ℝ 2 lam U → ContDiffOn ℝ 2 mu U →
      ContDiffOn ℝ 2 om U → ContDiffOn ℝ 2 phi U → ContDiffOn ℝ 2 chi U →
      (∀ pt ∈ U, Real.sin (α pt) ≠ 0) →
      (∀ pt ∈ U, Real.cos (α pt) ≠ 0) →
      (∀ pt ∈ U, om pt ≠ 0) →
      (∀ pt ∈ U, backlundNu q_n (om pt) (phi pt) (chi pt) ≠ 0) →
      (∀ pt ∈ U, 0 < (q_n / 2) * (om pt / backlundNu q_n (om pt) (phi pt) (chi pt)) *
        Real.exp (-ξ pt) * (1 + backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) ^ 2)) →
      (∀ pt ∈ U,
        Real.sin (backlundSecondKindAlpha (h pt) (α pt) (ξ pt) (om pt) (phi pt)) ≠ 0) →
      (∀ pt ∈ U,
        Real.cos (backlundSecondKindAlpha (h pt) (α pt) (ξ pt) (om pt) (phi pt)) ≠ 0) →
      GoverningSecondKind U h α ξ →
      ScalarLaxPair U q_n m
        (fun z ↦ -partialY α z - partialY ξ z * (Real.sin (α z) / Real.cos (α z)))
        (fun z ↦ partialX α z - partialX ξ z * (Real.cos (α z) / Real.sin (α z)))
        (fun z ↦ Real.cos (α z) + h z * Real.sin (α z))
        (fun z ↦ Real.sin (α z) - h z * Real.cos (α z))
        (fun z ↦ -(q_n / 2) * Real.exp (-ξ z) *
          ((1 - h z ^ 2) * Real.sin (α z) - 2 * h z * Real.cos (α z)))
        (fun z ↦ (q_n / 2) * Real.exp (-ξ z) *
          ((1 - h z ^ 2) * Real.cos (α z) + 2 * h z * Real.sin (α z)))
        (fun z ↦ Real.exp (ξ z) * Real.sin (α z))
        (fun z ↦ -Real.exp (ξ z) * Real.cos (α z))
        lam mu om phi chi →
      (∀ pt ∈ U, scalarLaxPairInvariant q_n m (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0) →
      ∀ pt ∈ U,
        let nu := backlundNu q_n (om pt) (phi pt) (chi pt)
        let α' := backlundSecondKindAlpha (h pt) (α pt) (ξ pt) (om pt) (phi pt)
        let h' := backlundSecondKindH q_n (h pt) (ξ pt) (om pt) (phi pt) (chi pt)
        let K₀ := -Real.exp (ξ pt) * Real.cos (α pt)
        let A₂ := Real.sin (α pt) - h pt * Real.cos (α pt)
        let A₂b := (q_n / 2) * Real.exp (-ξ pt) *
          ((1 - h pt ^ 2) * Real.cos (α pt) + 2 * h pt * Real.sin (α pt))
        let K := backlundAuxK q_n m K₀ A₂ A₂b (om pt) (phi pt) nu
        backlundA₂ A₂ K m (om pt) (phi pt) nu = Real.sin α' - h' * Real.cosh α') := by
  dsimp only
  obtain ⟨hU_open, hpt₀, hbounds, hgov, hlax, hback, _⟩ := pseudosphere_thm_main2_2nd_witness
  set pt : Plane2 := WithLp.toLp 2 ![3 / 2, 1 / 20]
  set M := pseudosphereMembraneOSurfaceSecondKind 2 (by norm_num)
  set om : Plane2 → ℝ := fun pt ↦ 1 - Real.tanh (pt 0) * Real.sin (2 * pt 1)
  set phi : Plane2 → ℝ := fun pt ↦ Real.sin (2 * pt 1) / Real.cosh (pt 0)
  set chi : Plane2 → ℝ := fun pt ↦ 8 / 3 - om pt
  set nu : Plane2 → ℝ := fun z ↦ backlundNu 2 (om z) (phi z) (chi z)
  set α' : Plane2 → ℝ := fun z ↦ backlundSecondKindAlpha (M.h z) (M.α z) (M.ξ z) (om z) (phi z)
  set h' : Plane2 → ℝ := fun z ↦ backlundSecondKindH 2 (M.h z) (M.ξ z) (om z) (phi z) (chi z)
  obtain ⟨_, _, hhp_pos, hsin_α'_ne, _, _⟩ := hbounds pt hpt₀
  have hA₂_eq := (hback pt hpt₀).2.1
  have hα'_ne_zero : α' pt ≠ 0 := by
    intro h0
    apply hsin_α'_ne
    rw [h0, Real.sin_zero]
  have hcos_lt_cosh : Real.cos (α' pt) < Real.cosh (α' pt) :=
    lt_of_le_of_lt (Real.cos_le_one _) (Real.one_lt_cosh.mpr hα'_ne_zero)
  have hneq :
      backlundA₂ (Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt))
        (backlundAuxK 2 (3 / 2) (-Real.exp (M.ξ pt) * Real.cos (M.α pt))
          (Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt))
          ((2 / 2 : ℝ) * Real.exp (-M.ξ pt) *
            ((1 - M.h pt ^ 2) * Real.cos (M.α pt) + 2 * M.h pt * Real.sin (M.α pt)))
          (om pt) (phi pt) (nu pt))
        (3 / 2) (om pt) (phi pt) (nu pt) ≠
      Real.sin (α' pt) - h' pt * Real.cosh (α' pt) := by
    rw [hA₂_eq]
    intro heq
    have hm : h' pt * Real.cos (α' pt) = h' pt * Real.cosh (α' pt) := by linarith
    have hlt : h' pt * Real.cos (α' pt) < h' pt * Real.cosh (α' pt) :=
      mul_lt_mul_of_pos_left hcos_lt_cosh hhp_pos
    linarith
  refine ⟨⟨hpt₀, hneq⟩, ?_⟩
  intro hbad
  have hU_sub :
      {z : Plane2 | 1 < z 0 ∧ z 0 < 2 ∧ 0 < z 1 ∧ z 1 < 1 / 10} ⊆ {z : Plane2 | 0 < z 0} :=
    fun _ hz ↦ lt_trans zero_lt_one hz.1
  have hnu_pos : ∀ z ∈ {z : Plane2 | 1 < z 0 ∧ z 0 < 2 ∧ 0 < z 1 ∧ z 1 < 1 / 10},
      0 < nu z := fun z hz ↦ (hbounds z hz).2.1
  have h2c1 : ContDiff ℝ 2 (fun z : Plane2 ↦ 2 * z 1) := contDiff_const.mul contDiff_coord1
  have hbad_pt := hbad (U := {z : Plane2 | 1 < z 0 ∧ z 0 < 2 ∧ 0 < z 1 ∧ z 1 < 1 / 10})
    (q_n := 2) (m := 3 / 2)
    hU_open (by norm_num) (M.contDiff_h.mono hU_sub) (M.contDiff_α.mono hU_sub)
    (M.contDiff_ξ.mono hU_sub)
    ((((Real.contDiff_sin.comp h2c1).neg).div (Real.contDiff_cosh.comp contDiff_coord0)
      fun _ ↦ (Real.cosh_pos _).ne').contDiffOn)
    ((contDiff_const.mul (Real.contDiff_cos.comp h2c1)).contDiffOn)
    ((contDiff_const.sub ((contDiff_tanh.comp contDiff_coord0).mul
      (Real.contDiff_sin.comp h2c1))).contDiffOn)
    (((Real.contDiff_sin.comp h2c1).div (Real.contDiff_cosh.comp contDiff_coord0)
      fun _ ↦ (Real.cosh_pos _).ne').contDiffOn)
    ((contDiff_const.sub (contDiff_const.sub ((contDiff_tanh.comp contDiff_coord0).mul
      (Real.contDiff_sin.comp h2c1)))).contDiffOn)
    (fun z hz ↦ M.sin_α_ne_zero z (hU_sub hz))
    (fun z hz ↦ M.cos_α_ne_zero z (hU_sub hz))
    (fun z hz ↦ (hbounds z hz).1.ne')
    (fun z hz ↦ (hnu_pos z hz).ne')
    (fun z hz ↦ by
      obtain ⟨hom, hnu, _, _, _, _⟩ := hbounds z hz
      have hnu' : 0 < backlundNu 2 (om z) (phi z) (chi z) := hnu
      simp only [M, pseudosphereMembraneOSurfaceSecondKind_ξ, neg_zero, Real.exp_zero]
      exact mul_pos (mul_pos (mul_pos (by norm_num) (div_pos hom hnu')) one_pos) (by positivity))
    (fun z hz ↦ (hbounds z hz).2.2.2.1)
    (fun z hz ↦ (hbounds z hz).2.2.2.2.1)
    hgov hlax (fun z hz ↦ (hbounds z hz).2.2.2.2.2) pt hpt₀
  exact hneq hbad_pt

/-! ### Erratum 4 (`main.tex:873, 896`): matrix signs in Example 5.3 (Bianchi–Darboux) -/

/-- **Disproof for Erratum 4 (`main.tex:873, 896`, Example 5.3)**:
On `bianchi_darboux_cmc_witness` (`q_n = 2`, `m = 25 / 32`, `α = 0`, `m_bar = 25 / 32`) at
`pt = 0`, the true derivatives satisfy `λ_x(0) = -75 / 16` and `μ_y(0) = 45 / 16`, whereas the
printed matrices at `main.tex:873, 896` yield `-125 / 16` (`+m_bar e^α σ`) and `+155 / 16`
(`+cosh α ω` and `+m_bar e^α σ`). -/
theorem erratum_bianchi_darboux_matrix_signs_disproof :
    let α : Plane2 → ℝ := fun _ ↦ 0
    let lam : Plane2 → ℝ := fun pt ↦ -(15 / 4) * Real.sin (5 * pt 0 / 4)
    let mu : Plane2 → ℝ := fun pt ↦ (15 / 4) * Real.sinh (3 * pt 1 / 4)
    let om : Plane2 → ℝ := fun pt ↦ 5 * Real.cosh (3 * pt 1 / 4)
    let phi : Plane2 → ℝ := fun pt ↦ 5 * Real.cosh (3 * pt 1 / 4) + 3 * Real.cos (5 * pt 0 / 4)
    let chi : Plane2 → ℝ := fun pt ↦ 2 * phi pt
    let m_bar : ℝ := (25 / 32 : ℝ) * 2 / 2
    let sigma : Plane2 → ℝ := fun z ↦ phi z - 2 * om z
    ScalarLaxPair Set.univ 2 (25 / 32)
      (partialY α) (partialX α)
      (fun z ↦ Real.exp (α z)) (fun z ↦ Real.exp (α z))
      (fun z ↦ 2 * Real.exp (α z)) (fun z ↦ 2 * Real.exp (α z))
      (fun z ↦ Real.sinh (α z)) (fun z ↦ Real.cosh (α z))
      lam mu om phi chi ∧
    partialX lam 0 = -(75 / 16) ∧
    partialX lam 0 ≠
      -partialY α 0 * mu 0 - Real.sinh (α 0) * om 0 -
        m_bar * Real.exp (-α 0) * phi 0 + m_bar * Real.exp (α 0) * sigma 0 ∧
    partialY mu 0 = 45 / 16 ∧
    partialY mu 0 ≠
      -partialX α 0 * lam 0 + Real.cosh (α 0) * om 0 +
        m_bar * Real.exp (-α 0) * phi 0 + m_bar * Real.exp (α 0) * sigma 0 := by
  dsimp only
  obtain ⟨hlax, _, hderiv, _⟩ := bianchi_darboux_cmc_witness
  obtain ⟨⟨hlx, _, _, _, _⟩, ⟨_, hmy, _, _, _⟩⟩ := hderiv 0
  have hαx : partialX (fun _ : Plane2 ↦ (0 : ℝ)) 0 = 0 := by simp [partialX_def]
  have hαy : partialY (fun _ : Plane2 ↦ (0 : ℝ)) 0 = 0 := by simp [partialY_def]
  have hz0 : (0 : Plane2) 0 = 0 := rfl
  have hz1 : (0 : Plane2) 1 = 0 := rfl
  have hlx_val : partialX (fun pt : Plane2 ↦ -(15 / 4) * Real.sin (5 * pt 0 / 4)) 0 =
      -(75 / 16) := by
    rw [hlx, hαy]
    dsimp only
    rw [hz0, hz1]
    simp only [mul_zero, zero_div, neg_zero, Real.sinh_zero, Real.cosh_zero, Real.exp_zero,
      Real.cos_zero]
    norm_num
  have hmy_val : partialY (fun pt : Plane2 ↦ (15 / 4) * Real.sinh (3 * pt 1 / 4)) 0 =
      45 / 16 := by
    rw [hmy, hαx]
    dsimp only
    rw [hz0, hz1]
    simp only [mul_zero, zero_div, neg_zero, Real.cosh_zero, Real.exp_zero, Real.cos_zero,
      Real.sin_zero]
    norm_num
  refine ⟨hlax, hlx_val, ?_, hmy_val, ?_⟩
  · rw [hlx_val, hαy, hz0, hz1]
    simp only [mul_zero, zero_div, neg_zero, Real.sinh_zero, Real.cosh_zero, Real.exp_zero,
      Real.cos_zero]
    norm_num
  · rw [hmy_val, hαx, hz0, hz1]
    simp only [mul_zero, zero_div, neg_zero, Real.cosh_zero, Real.exp_zero, Real.cos_zero,
      Real.sin_zero]
    norm_num

end Papers.arxiv_2510_19284

end
