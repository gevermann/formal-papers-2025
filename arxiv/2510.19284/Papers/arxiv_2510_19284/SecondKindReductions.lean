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

public import Papers.arxiv_2510_19284.GoverningSecondKind

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Kind Reductions and Demoulin's Ω-Surface Corollary

Formalization of the 2nd-kind geometric reductions and corollaries in Section 4 of Yoshiki
Jikumaru, *On the governing equations of membrane O
surfaces* (`arXiv:2510.19284v1`):

1. **Second fundamental form and distinct principal curvatures**:
   explicit matrix formula `secondFundFormMat_secondKind` (Remark 4.3, `main.tex:398-402`) and
   strict distinctness `κ₁ - κ₂ = -e^ξ / (A₁ A₂) ≠ 0` (`secondKind_principalCurvatures_distinct`).
2. **Pseudospherical / sine-Gordon reduction (Example 4.6, `main.tex:440-456`)**:
   when `ξ = 0`, `h` is constant and `α` solves `-α_{xx} + α_{yy} + sin α cos α = 0`; when
   further `h = 0`, the surface is pseudospherical (`gaussCurvature = -1`) with
   `T₁ = (q_n / 2) cot α` and `T₂ = -(q_n / 2) tan α`.
3. **Liouville reduction at `α = π / 4` (Example 4.7, `main.tex:458-465`)**:
   `(e^{-ξ})_{xy} = 0` and `ξ_{xx} + ξ_{yy} + (1 / 2) e^{2ξ} = 0`.
4. **Demoulin's `Ω`-surface corollary (Corollary 4.8, 2nd kind, `main.tex:482-488`)**:
   `((κ₁)_x / (κ₁ - κ₂)) (A₁ / A₂) = α_x`, `((κ₂)_y / (κ₁ - κ₂)) (A₂ / A₁) = α_y`, and the
   `Ω`-surface compatibility equation with `U = V = 1` and `ε = i` (`ε² = -1`).

## Main declarations

- `Papers.arxiv_2510_19284.secondFundFormMat_secondKind`,
  `Papers.arxiv_2510_19284.secondKind_principalCurvatures_distinct`,
  `Papers.arxiv_2510_19284.pseudospherical_secondKind_sineGordon`,
  `Papers.arxiv_2510_19284.liouville_secondKind_pi_div_four`,
  `Papers.arxiv_2510_19284.cor_demoulin_omega_secondKind`.

## Source correspondence

- `main.tex` (`\label{sec:1st_2nd_kind}`, `arXiv:2510.19284v1`):
  - Remark 4.3 (2nd kind, `main.tex:398-402`): `secondFundFormMat_secondKind`.
  - Example 4.6 (`main.tex:440-456`): `pseudospherical_secondKind_sineGordon`.
  - Example 4.7 (`main.tex:458-465`): `liouville_secondKind_pi_div_four`.
  - Corollary 4.8 (2nd kind, `main.tex:482-488`):
    `secondKind_principalCurvatures_distinct`, `cor_demoulin_omega_secondKind`.

## Formalization Notes

- Corollary 4.8 (2nd kind, `main.tex:484-485`): prints `-\alpha_x` and `-\alpha_y` for the
  principal-curvature derivative ratios instead of `+\alpha_x` and `+\alpha_y`
  (`cor_demoulin_omega_secondKind`; see `README.md#formalization-notes` §2).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-- **Remark 4.3 (`main.tex:398-402`)**: Second fundamental form matrix `\mathrm{II}` for a
membrane O surface of the 2nd kind. -/
theorem secondFundFormMat_secondKind {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.secondFundFormMat M.r pt =
      !![-Real.exp (M.ξ pt) * Real.sin (M.α pt) *
            (Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt)), 0;
        0, -Real.exp (M.ξ pt) * Real.cos (M.α pt) *
            (M.h pt * Real.cos (M.α pt) - Real.sin (M.α pt))] := by
  rw [M.toCurvatureLineSurface.secondFundFormMat_eq hpt,
    CurvatureLineSurface.H₀_def, CurvatureLineSurface.K₀_def,
    M.H₀_eq pt hpt, M.K₀_eq pt hpt, M.A₁_eq pt hpt, M.A₂_eq pt hpt]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Distinctness of principal curvatures on a 2nd-kind membrane O surface**:
`κ₁ - κ₂ = -e^ξ / (A₁ A₂)` and `κ₁ ≠ κ₂` everywhere on `U`. -/
theorem secondKind_principalCurvatures_distinct {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    M.κ₁ pt - M.κ₂ pt = -Real.exp (M.ξ pt) / (M.A₁ pt * M.A₂ pt) ∧
    M.κ₁ pt ≠ M.κ₂ pt := by
  have hA₁_ne := M.A₁_ne_zero hpt
  have hA₂_ne := M.A₂_ne_zero hpt
  have hprod_ne : M.A₁ pt * M.A₂ pt ≠ 0 := mul_ne_zero hA₁_ne hA₂_ne
  have hdiff : M.κ₁ pt - M.κ₂ pt = -Real.exp (M.ξ pt) / (M.A₁ pt * M.A₂ pt) := by
    have h1 := M.H₀_eq pt hpt
    have h2 := M.K₀_eq pt hpt
    have hsc2 : Real.sin (M.α pt) ^ 2 + Real.cos (M.α pt) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (M.α pt)
    have hmul : (M.κ₁ pt - M.κ₂ pt) * (M.A₁ pt * M.A₂ pt) = -Real.exp (M.ξ pt) := by
      have h1' : M.κ₁ pt * M.A₁ pt = -Real.exp (M.ξ pt) * Real.sin (M.α pt) := by linarith
      have h2' : M.κ₂ pt * M.A₂ pt = Real.exp (M.ξ pt) * Real.cos (M.α pt) := by linarith
      calc
        (M.κ₁ pt - M.κ₂ pt) * (M.A₁ pt * M.A₂ pt)
          = (M.κ₁ pt * M.A₁ pt) * M.A₂ pt - (M.κ₂ pt * M.A₂ pt) * M.A₁ pt := by ring
        _ = (-Real.exp (M.ξ pt) * Real.sin (M.α pt)) *
              (Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt)) -
            (Real.exp (M.ξ pt) * Real.cos (M.α pt)) *
              (Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt)) := by
            rw [h1', h2', M.A₁_eq pt hpt, M.A₂_eq pt hpt]
        _ = -Real.exp (M.ξ pt) * (Real.sin (M.α pt) ^ 2 + Real.cos (M.α pt) ^ 2) := by ring
        _ = -Real.exp (M.ξ pt) := by rw [hsc2, mul_one]
    exact eq_div_of_mul_eq hprod_ne hmul
  have hdiff_ne : M.κ₁ pt - M.κ₂ pt ≠ 0 := by
    rw [hdiff]
    exact div_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _)) hprod_ne
  exact ⟨hdiff, sub_ne_zero.mp hdiff_ne⟩

/-- **Example 4.6 (`main.tex:440-456`)**:
In the 2nd-kind case with `ξ = 0`, `h` is constant (`h_x = h_y = 0`) and `α` solves the
sine-Gordon equation `-α_{xx} + α_{yy} + \sin α \cos α = 0`. When `h = 0`,
`T₁ = (q_n / 2) \cot α`, `T₂ = -(q_n / 2) \tan α`, `\mathrm{I} = \cos^2 α \, dx^2 +
\sin^2 α \, dy^2`, `\mathrm{II} = \sin α \cos α (-dx^2 + dy^2)`, and the surface is
pseudospherical (`gaussCurvature = -1`). -/
theorem pseudospherical_secondKind_sineGordon {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n)
    (hξ : ∀ pt ∈ U, M.ξ pt = 0) :
    (∀ pt ∈ U,
      partialX M.h pt = 0 ∧ partialY M.h pt = 0 ∧
      -partialXX M.α pt + partialYY M.α pt + Real.sin (M.α pt) * Real.cos (M.α pt) = 0) ∧
    ((∀ pt ∈ U, M.h pt = 0) →
      ∀ pt ∈ U,
        M.T₁ pt = (q_n / 2) * (Real.cos (M.α pt) / Real.sin (M.α pt)) ∧
        M.T₂ pt = -(q_n / 2) * (Real.sin (M.α pt) / Real.cos (M.α pt)) ∧
        ParametricSurface.firstFundForm M.r pt =
          !![Real.cos (M.α pt) ^ 2, 0; 0, Real.sin (M.α pt) ^ 2] ∧
        ParametricSurface.secondFundFormMat M.r pt =
          !![-Real.sin (M.α pt) * Real.cos (M.α pt), 0;
            0, Real.sin (M.α pt) * Real.cos (M.α pt)] ∧
        ParametricSurface.gaussCurvature M.r pt = -1) := by
  obtain ⟨_, _, hgov, hstress⟩ := thm_main1_2nd M
  rw [GoverningSecondKind_def] at hgov
  have hξ_ev : ∀ pt ∈ U, M.ξ =ᶠ[nhds pt] fun _ ↦ (0 : ℝ) := fun pt hpt ↦ by
    filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz using hξ z hz
  have hξx : ∀ pt ∈ U, partialX M.ξ pt = 0 := fun pt hpt ↦ by
    rw [partialX_def, (hξ_ev pt hpt).fderiv_eq]; simp
  have hξy : ∀ pt ∈ U, partialY M.ξ pt = 0 := fun pt hpt ↦ by
    rw [partialY_def, (hξ_ev pt hpt).fderiv_eq]; simp
  refine ⟨fun pt hpt ↦ ?_, fun hh0 pt hpt ↦ ?_⟩
  · obtain ⟨hhx, hhy, _, hsg⟩ := hgov pt hpt
    rw [hξx pt hpt, mul_zero] at hhx
    rw [hξy pt hpt, mul_zero] at hhy
    have hevX : (fun z ↦ -partialX M.α z +
        partialX M.ξ z * (Real.cos (M.α z) / Real.sin (M.α z))) =ᶠ[nhds pt]
        fun z ↦ -partialX M.α z := by
      filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz using by simp [hξx z hz]
    have hevY : (fun z ↦ partialY M.α z +
        partialY M.ξ z * (Real.sin (M.α z) / Real.cos (M.α z))) =ᶠ[nhds pt] partialY M.α := by
      filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz using by simp [hξy z hz]
    have hnegX : partialX (fun z ↦ -partialX M.α z) pt = -partialXX M.α pt := by
      rw [partialX_neg, ← partialXX_def]
    rw [partialX_def, hevX.fderiv_eq, ← partialX_def, hnegX,
      partialY_def, hevY.fderiv_eq, ← partialY_def, ← partialYY_def,
      hξ pt hpt, mul_zero, Real.exp_zero, one_mul] at hsg
    exact ⟨hhx, hhy, hsg⟩
  · have hsin := M.sin_α_ne_zero pt hpt
    have hcos := M.cos_α_ne_zero pt hpt
    obtain ⟨hT₁, hT₂⟩ := hstress pt hpt
    rw [hξ pt hpt, hh0 pt hpt, neg_zero, Real.exp_zero] at hT₁ hT₂
    have hT₁' : M.T₁ pt = (q_n / 2) * (Real.cos (M.α pt) / Real.sin (M.α pt)) := by
      rw [hT₁]; field_simp [hsin]; ring
    have hT₂' : M.T₂ pt = -(q_n / 2) * (Real.sin (M.α pt) / Real.cos (M.α pt)) := by
      rw [hT₂]; field_simp [hcos]; ring
    have hI : ParametricSurface.firstFundForm M.r pt =
        !![Real.cos (M.α pt) ^ 2, 0; 0, Real.sin (M.α pt) ^ 2] := by
      rw [M.toCurvatureLineSurface.firstFundForm_eq hpt, M.A₁_eq pt hpt, M.A₂_eq pt hpt,
        hh0 pt hpt]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hII : ParametricSurface.secondFundFormMat M.r pt =
        !![-Real.sin (M.α pt) * Real.cos (M.α pt), 0;
          0, Real.sin (M.α pt) * Real.cos (M.α pt)] := by
      rw [secondFundFormMat_secondKind M hpt, hξ pt hpt, hh0 pt hpt, Real.exp_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    have hgauss : ParametricSurface.gaussCurvature M.r pt = -1 := by
      rw [M.toCurvatureLineSurface.gaussCurvature_eq hpt]
      have hκ₁ : M.κ₁ pt = -Real.sin (M.α pt) / Real.cos (M.α pt) := by
        have h1 := M.H₀_eq pt hpt
        rw [hξ pt hpt, Real.exp_zero, one_mul, M.A₁_eq pt hpt, hh0 pt hpt, zero_mul, add_zero]
          at h1
        field_simp [hcos] at h1 ⊢
        linarith
      have hκ₂ : M.κ₂ pt = Real.cos (M.α pt) / Real.sin (M.α pt) := by
        have h2 := M.K₀_eq pt hpt
        rw [hξ pt hpt, Real.exp_zero, M.A₂_eq pt hpt, hh0 pt hpt] at h2
        field_simp [hsin] at h2 ⊢
        linear_combination -h2
      rw [hκ₁, hκ₂]
      field_simp [hsin, hcos]
    exact ⟨hT₁', hT₂', hI, hII, hgauss⟩

/-- **Example 4.7 (`main.tex:458-465`)**:
In the 2nd-kind case with `α = π / 4`, the governing equations `\eqref{eq:2nd_govern}`$_{2,3}$
reduce to `(e^{-ξ})_{xy} = 0` and the Liouville equation `ξ_{xx} + ξ_{yy} + (1/2) e^{2ξ} = 0`. -/
theorem liouville_secondKind_pi_div_four {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n)
    (hα : ∀ pt ∈ U, M.α pt = Real.pi / 4) :
    ∀ pt ∈ U,
      partialXY (fun z ↦ Real.exp (-M.ξ z)) pt = 0 ∧
      partialXX M.ξ pt + partialYY M.ξ pt + (1 / 2 : ℝ) * Real.exp (2 * M.ξ pt) = 0 := by
  obtain ⟨_, _, hgov, _⟩ := thm_main1_2nd M
  rw [GoverningSecondKind_def] at hgov
  intro pt hpt
  have hU := M.isOpen_U.mem_nhds hpt
  have hξ : DifferentiableAt ℝ M.ξ pt := (M.contDiff_ξ.contDiffAt hU).differentiableAt (by simp)
  have hα_ev : M.α =ᶠ[nhds pt] fun _ ↦ Real.pi / 4 := by
    filter_upwards [hU] with z hz using hα z hz
  have hαx : partialX M.α pt = 0 := by rw [partialX_def, hα_ev.fderiv_eq]; simp
  have hαy : partialY M.α pt = 0 := by rw [partialY_def, hα_ev.fderiv_eq]; simp
  obtain ⟨_, _, hξxy, hliouv⟩ := hgov pt hpt
  rw [hαx, hαy] at hξxy
  ring_nf at hξxy
  have hcot : ∀ z ∈ U, Real.cos (M.α z) / Real.sin (M.α z) = 1 := by
    intro z hz; rw [hα z hz, Real.cos_pi_div_four, Real.sin_pi_div_four]; norm_num
  have htan : ∀ z ∈ U, Real.sin (M.α z) / Real.cos (M.α z) = 1 := by
    intro z hz; rw [hα z hz, Real.sin_pi_div_four, Real.cos_pi_div_four]; norm_num
  have hevX : (fun z ↦ -partialX M.α z +
      partialX M.ξ z * (Real.cos (M.α z) / Real.sin (M.α z))) =ᶠ[nhds pt] partialX M.ξ := by
    filter_upwards [hU] with z hz
    have hαz : partialX M.α z = 0 := by
      have hev : M.α =ᶠ[nhds z] fun _ ↦ Real.pi / 4 := by
        filter_upwards [M.isOpen_U.mem_nhds hz] with w hw using hα w hw
      rw [partialX_def, hev.fderiv_eq]; simp
    simp [hαz, hcot z hz]
  have hevY : (fun z ↦ partialY M.α z +
      partialY M.ξ z * (Real.sin (M.α z) / Real.cos (M.α z))) =ᶠ[nhds pt] partialY M.ξ := by
    filter_upwards [hU] with z hz
    have hαz : partialY M.α z = 0 := by
      have hev : M.α =ᶠ[nhds z] fun _ ↦ Real.pi / 4 := by
        filter_upwards [M.isOpen_U.mem_nhds hz] with w hw using hα w hw
      rw [partialY_def, hev.fderiv_eq]; simp
    simp [hαz, htan z hz]
  rw [partialX_def, hevX.fderiv_eq, ← partialX_def, ← partialXX_def,
    partialY_def, hevY.fderiv_eq, ← partialY_def, ← partialYY_def,
    hα pt hpt, Real.sin_pi_div_four, Real.cos_pi_div_four] at hliouv
  have hsqrt : Real.exp (2 * M.ξ pt) * (√2 / 2) * (√2 / 2) =
      (1 / 2 : ℝ) * Real.exp (2 * M.ξ pt) := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * Real.exp (2 * M.ξ pt) * h2
  rw [hsqrt] at hliouv
  refine ⟨?_, hliouv⟩
  have hexp_ev : partialX (fun z ↦ Real.exp (-M.ξ z)) =ᶠ[nhds pt]
      fun z ↦ -Real.exp (-M.ξ z) * partialX M.ξ z := by
    filter_upwards [hU] with z hz
    have hξz := (M.contDiff_ξ.contDiffAt (M.isOpen_U.mem_nhds hz)).differentiableAt (by simp)
    rw [partialX_exp (f := fun w ↦ -M.ξ w) hξz.neg, partialX_neg]
    ring
  have hξx_diff : DifferentiableAt ℝ (partialX M.ξ) pt := by
    rw [show partialX M.ξ = fun z ↦ fderiv ℝ M.ξ z (EuclideanSpace.single 0 1) from
      funext (partialX_def M.ξ)]
    exact (((M.contDiff_ξ.contDiffAt hU).fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hexp_diff : DifferentiableAt ℝ (fun z ↦ -Real.exp (-M.ξ z)) pt :=
    (Real.differentiable_exp.differentiableAt.comp pt hξ.neg).neg
  rw [partialXY_def, partialY_def, hexp_ev.fderiv_eq, ← partialY_def,
    partialY_mul (f := fun z ↦ -Real.exp (-M.ξ z)) (g := partialX M.ξ) hexp_diff hξx_diff]
  have hy_exp : partialY (fun z ↦ -Real.exp (-M.ξ z)) pt =
      Real.exp (-M.ξ pt) * partialY M.ξ pt := by
    rw [partialY_neg, partialY_exp (f := fun z ↦ -M.ξ z) hξ.neg, partialY_neg]
    ring
  rw [hy_exp, ← partialXY_def, hξxy]
  ring

/-- **Corollary 4.8 (2nd kind, `main.tex:482-488`)**:
For a membrane O surface of the 2nd kind,
`((κ₁)_x / (κ₁ - κ₂)) (A₁ / A₂) = α_x` and `((κ₂)_y / (κ₁ - κ₂)) (A₂ / A₁) = α_y`
(printed with a minor sign typo `-\alpha_x, -\alpha_y` in `main.tex:484-485`);
in particular, it satisfies Demoulin's `Ω`-surface equation (`\eqref{eq:appendix_Omega}`) with
`U = V = 1` and `ε = i` (`ε^2 = -1`). -/
theorem cor_demoulin_omega_secondKind {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) :
    (∀ pt ∈ U,
      (partialX M.κ₁ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₁ pt / M.A₂ pt) = partialX M.α pt ∧
      (partialY M.κ₂ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₂ pt / M.A₁ pt) = partialY M.α pt) ∧
    (∀ pt ∈ U,
      partialY (fun z ↦ (partialX M.κ₁ z / (M.κ₁ z - M.κ₂ z)) * (M.A₁ z / M.A₂ z)) pt +
        (-1 : ℝ) *
          partialX (fun z ↦ (partialY M.κ₂ z / (M.κ₁ z - M.κ₂ z)) * (M.A₂ z / M.A₁ z)) pt = 0) := by
  obtain ⟨_, _, hgov, _⟩ := thm_main1_2nd M
  rw [GoverningSecondKind_def] at hgov
  have h_id : ∀ pt ∈ U,
      (partialX M.κ₁ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₁ pt / M.A₂ pt) = partialX M.α pt ∧
      (partialY M.κ₂ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₂ pt / M.A₁ pt) = partialY M.α pt := by
    intro pt hpt
    have hU := M.isOpen_U.mem_nhds hpt
    have hh := (M.contDiff_h.contDiffAt hU).differentiableAt (by simp)
    have hα := (M.contDiff_α.contDiffAt hU).differentiableAt (by simp)
    have hξ := (M.contDiff_ξ.contDiffAt hU).differentiableAt (by simp)
    have hsin := M.sin_α_ne_zero pt hpt
    have hcos := M.cos_α_ne_zero pt hpt
    have hexp := Real.exp_ne_zero (M.ξ pt)
    have hsc2 : Real.sin (M.α pt) ^ 2 + Real.cos (M.α pt) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (M.α pt)
    have hA₁_ne := M.A₁_ne_zero hpt
    have hA₂_ne := M.A₂_ne_zero hpt
    obtain ⟨hhx, hhy, _, _⟩ := hgov pt hpt
    obtain ⟨hdiff_κ, hκ_ne⟩ := secondKind_principalCurvatures_distinct M hpt
    have hκ_sub_ne : M.κ₁ pt - M.κ₂ pt ≠ 0 := sub_ne_zero.mpr hκ_ne
    have hκ₁_ev : M.κ₁ =ᶠ[nhds pt] fun z ↦
        -(Real.exp (M.ξ z) * Real.sin (M.α z)) /
          (Real.cos (M.α z) + M.h z * Real.sin (M.α z)) := by
      filter_upwards [hU] with z hz
      have h1 := M.H₀_eq z hz
      rw [M.A₁_eq z hz] at h1
      have hA1z : Real.cos (M.α z) + M.h z * Real.sin (M.α z) ≠ 0 := by
        rw [← M.A₁_eq z hz]; exact M.A₁_ne_zero hz
      field_simp [hA1z] at h1 ⊢
      linarith
    have hκ₂_ev : M.κ₂ =ᶠ[nhds pt] fun z ↦
        (Real.exp (M.ξ z) * Real.cos (M.α z)) /
          (Real.sin (M.α z) - M.h z * Real.cos (M.α z)) := by
      filter_upwards [hU] with z hz
      have h2 := M.K₀_eq z hz
      rw [M.A₂_eq z hz] at h2
      have hA2z : Real.sin (M.α z) - M.h z * Real.cos (M.α z) ≠ 0 := by
        rw [← M.A₂_eq z hz]; exact M.A₂_ne_zero hz
      field_simp [hA2z] at h2 ⊢
      linarith
    have hA₁_val : M.A₁ pt = Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt) := M.A₁_eq pt hpt
    have hA₂_val : M.A₂ pt = Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt) := M.A₂_eq pt hpt
    have hden1 : Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt) ≠ 0 := hA₁_val ▸ hA₁_ne
    have hden2 : Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt) ≠ 0 := hA₂_val ▸ hA₂_ne
    have hκ₁x : partialX M.κ₁ pt = -Real.exp (M.ξ pt) * partialX M.α pt / M.A₁ pt ^ 2 := by
      rw [partialX_def, hκ₁_ev.fderiv_eq, ← partialX_def,
        partialX_div
          (f := fun z ↦ -(Real.exp (M.ξ z) * Real.sin (M.α z)))
          (g := fun z ↦ Real.cos (M.α z) + M.h z * Real.sin (M.α z))
          ((Real.differentiable_exp.differentiableAt.comp pt hξ).mul
            (Real.differentiable_sin.differentiableAt.comp pt hα)).neg
          ((Real.differentiable_cos.differentiableAt.comp pt hα).add
            (hh.mul (Real.differentiable_sin.differentiableAt.comp pt hα))) hden1]
      have hnum : partialX (fun z ↦ -(Real.exp (M.ξ z) * Real.sin (M.α z))) pt =
          -(Real.exp (M.ξ pt) * partialX M.ξ pt * Real.sin (M.α pt) +
            Real.exp (M.ξ pt) * Real.cos (M.α pt) * partialX M.α pt) := by
        rw [partialX_neg, partialX_mul
            (f := fun z ↦ Real.exp (M.ξ z)) (g := fun z ↦ Real.sin (M.α z))
            (Real.differentiable_exp.differentiableAt.comp pt hξ)
            (Real.differentiable_sin.differentiableAt.comp pt hα),
          partialX_exp hξ, partialX_sin hα]
        ring
      have hden_d : partialX (fun z ↦ Real.cos (M.α z) + M.h z * Real.sin (M.α z)) pt =
          (-Real.sin (M.α pt) + M.h pt * Real.cos (M.α pt)) * partialX M.α pt +
            partialX M.h pt * Real.sin (M.α pt) := by
        rw [partialX_add
          (f := fun z ↦ Real.cos (M.α z)) (g := fun z ↦ M.h z * Real.sin (M.α z))
          (Real.differentiable_cos.differentiableAt.comp pt hα)
          (hh.mul (Real.differentiable_sin.differentiableAt.comp pt hα)),
          partialX_mul (f := M.h) (g := fun z ↦ Real.sin (M.α z))
            hh (Real.differentiable_sin.differentiableAt.comp pt hα),
          partialX_cos hα, partialX_sin hα]
        ring
      rw [hnum, hden_d, hhx, hA₁_val]
      congr 1
      field_simp [hsin]
      linear_combination -partialX M.α pt * hsc2
    have hκ₂y : partialY M.κ₂ pt = -Real.exp (M.ξ pt) * partialY M.α pt / M.A₂ pt ^ 2 := by
      rw [partialY_def, hκ₂_ev.fderiv_eq, ← partialY_def,
        partialY_div
          (f := fun z ↦ Real.exp (M.ξ z) * Real.cos (M.α z))
          (g := fun z ↦ Real.sin (M.α z) - M.h z * Real.cos (M.α z))
          ((Real.differentiable_exp.differentiableAt.comp pt hξ).mul
            (Real.differentiable_cos.differentiableAt.comp pt hα))
          ((Real.differentiable_sin.differentiableAt.comp pt hα).sub
            (hh.mul (Real.differentiable_cos.differentiableAt.comp pt hα))) hden2]
      have hnum : partialY (fun z ↦ Real.exp (M.ξ z) * Real.cos (M.α z)) pt =
          Real.exp (M.ξ pt) * partialY M.ξ pt * Real.cos (M.α pt) -
            Real.exp (M.ξ pt) * Real.sin (M.α pt) * partialY M.α pt := by
        rw [partialY_mul
          (f := fun z ↦ Real.exp (M.ξ z)) (g := fun z ↦ Real.cos (M.α z))
          (Real.differentiable_exp.differentiableAt.comp pt hξ)
          (Real.differentiable_cos.differentiableAt.comp pt hα), partialY_exp hξ, partialY_cos hα]
        ring
      have hden_d : partialY (fun z ↦ Real.sin (M.α z) - M.h z * Real.cos (M.α z)) pt =
          (Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt)) * partialY M.α pt -
            partialY M.h pt * Real.cos (M.α pt) := by
        rw [partialY_sub
            (f := fun z ↦ Real.sin (M.α z)) (g := fun z ↦ M.h z * Real.cos (M.α z))
            (Real.differentiable_sin.differentiableAt.comp pt hα)
            (hh.mul (Real.differentiable_cos.differentiableAt.comp pt hα)),
          partialY_mul (f := M.h) (g := fun z ↦ Real.cos (M.α z))
            hh (Real.differentiable_cos.differentiableAt.comp pt hα),
          partialY_sin hα, partialY_cos hα]
        ring
      rw [hnum, hden_d, hhy, hA₂_val]
      congr 1
      field_simp [hcos]
      linear_combination -partialY M.α pt * hsc2
    refine ⟨?_, ?_⟩
    · rw [hκ₁x]
      field_simp [hκ_sub_ne, hA₂_ne]
      rw [hdiff_κ]
      field_simp [hexp, hA₁_ne, hA₂_ne]
    · rw [hκ₂y]
      field_simp [hκ_sub_ne, hA₁_ne]
      rw [hdiff_κ]
      field_simp [hexp, hA₁_ne, hA₂_ne]
  refine ⟨h_id, fun pt hpt ↦ ?_⟩
  have hU := M.isOpen_U.mem_nhds hpt
  have hev1 : (fun z ↦ (partialX M.κ₁ z / (M.κ₁ z - M.κ₂ z)) * (M.A₁ z / M.A₂ z)) =ᶠ[nhds pt]
      partialX M.α := by
    filter_upwards [hU] with z hz using (h_id z hz).1
  have hev2 : (fun z ↦ (partialY M.κ₂ z / (M.κ₁ z - M.κ₂ z)) * (M.A₂ z / M.A₁ z)) =ᶠ[nhds pt]
      partialY M.α := by
    filter_upwards [hU] with z hz using (h_id z hz).2
  rw [partialY_def, hev1.fderiv_eq, ← partialY_def, ← partialXY_def,
    partialX_def, hev2.fderiv_eq, ← partialX_def, ← partialYX_def,
    partialXY_eq_partialYX (M.contDiff_α.contDiffAt hU)]
  ring

end Papers.arxiv_2510_19284

end
