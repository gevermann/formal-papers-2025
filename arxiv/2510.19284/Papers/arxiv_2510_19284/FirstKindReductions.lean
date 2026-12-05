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

public import Papers.arxiv_2510_19284.GoverningFirstKind

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second Fundamental Form, CMC Reduction, and Demoulin Ω-Surfaces (1st Kind)

Formalization of the reductions and corollaries for membrane O surfaces of the 1st kind in
Section 4 of Yoshiki Jikumaru, *On the governing equations of
membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Second fundamental form (`secondFundFormMat_firstKind`, Remark 4.3)** and **principal
   curvature separation (`firstKind_principalCurvatures_distinct`)**.
2. **CMC / elliptic sinh-Gordon reduction (`cmc_firstKind_sinhGordon`)**:
   for `ξ = 0`, `h` is constant and `α` solves `α_{xx} + α_{yy} + \sinh α \cosh α = 0`; when
   `h = 1`, the stresses are isotropic and homogeneous (`T₁ = T₂ = q_n`) and mean curvature is
   `-1/2`.
3. **Demoulin's `Ω`-surface corollary (`cor_demoulin_omega_firstKind`, Corollary 4.8)**:
   every membrane O surface of the 1st kind satisfies the `Ω`-surface equation with
   `U = V = 1`, `ε = 1`.

## Main declarations

- `Papers.arxiv_2510_19284.secondFundFormMat_firstKind`,
  `Papers.arxiv_2510_19284.firstKind_principalCurvatures_distinct`,
  `Papers.arxiv_2510_19284.cmc_firstKind_sinhGordon`,
  `Papers.arxiv_2510_19284.cor_demoulin_omega_firstKind`.

## Source correspondence

- `main.tex` (`\label{sec:1st_2nd_kind}`, `arXiv:2510.19284v1`):
  - Remark 4.3 (1st kind, `main.tex:392-397`): `secondFundFormMat_firstKind`.
  - `\label{ex:cmc}` (`main.tex:410-438`): `cmc_firstKind_sinhGordon`.
  - Corollary 4.8 (1st kind, `main.tex:475-481`):
    `firstKind_principalCurvatures_distinct`, `cor_demoulin_omega_firstKind`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Second fundamental form, CMC example, and Demoulin's `Ω` corollary -/

/-- **Remark 4.3 (`main.tex:392-397`)**: Second fundamental form matrix `\mathrm{II}` for a
membrane O surface of the 1st kind. -/
theorem secondFundFormMat_firstKind {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.secondFundFormMat M.r pt =
      !![-Real.exp (M.ξ pt) * Real.sinh (M.α pt) *
            (Real.cosh (M.α pt) + M.h pt * Real.sinh (M.α pt)), 0;
        0, -Real.exp (M.ξ pt) * Real.cosh (M.α pt) *
            (Real.sinh (M.α pt) + M.h pt * Real.cosh (M.α pt))] := by
  rw [M.toCurvatureLineSurface.secondFundFormMat_eq hpt,
    CurvatureLineSurface.H₀_def, CurvatureLineSurface.K₀_def,
    M.H₀_eq pt hpt, M.K₀_eq pt hpt, M.A₁_eq pt hpt, M.A₂_eq pt hpt]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Principal curvature separation for the 1st kind**:
`κ₁ - κ₂ = e^ξ / (A₁ A₂)` and in particular `κ₁ ≠ κ₂` everywhere on `U`. -/
theorem firstKind_principalCurvatures_distinct {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    M.κ₁ pt - M.κ₂ pt = Real.exp (M.ξ pt) / (M.A₁ pt * M.A₂ pt) ∧
    M.κ₁ pt ≠ M.κ₂ pt := by
  have hA₁_ne : M.A₁ pt ≠ 0 := M.A₁_ne_zero hpt
  have hA₂_ne : M.A₂ pt ≠ 0 := M.A₂_ne_zero hpt
  have h1 : M.κ₁ pt = -(Real.exp (M.ξ pt) * Real.sinh (M.α pt)) / M.A₁ pt := by
    have hH := M.H₀_eq pt hpt
    field_simp [hA₁_ne]
    linarith
  have h2 : M.κ₂ pt = -(Real.exp (M.ξ pt) * Real.cosh (M.α pt)) / M.A₂ pt := by
    have hK := M.K₀_eq pt hpt
    field_simp [hA₂_ne]
    linarith
  have hdiff : M.κ₁ pt - M.κ₂ pt = Real.exp (M.ξ pt) / (M.A₁ pt * M.A₂ pt) := by
    have hch2 : Real.cosh (M.α pt) ^ 2 - Real.sinh (M.α pt) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (M.α pt)
    rw [h1, h2]
    field_simp [hA₁_ne, hA₂_ne]
    rw [M.A₁_eq pt hpt, M.A₂_eq pt hpt]
    linear_combination hch2
  refine ⟨hdiff, ?_⟩
  rw [← sub_ne_zero, hdiff]
  exact div_ne_zero (Real.exp_ne_zero _) (mul_ne_zero hA₁_ne hA₂_ne)

/-- **Example 4.5 (`\label{ex:cmc}`, `main.tex:410-438`)**:
In the 1st-kind case with `ξ = 0`, `h` is constant (`h_x = h_y = 0`) and `α` solves the elliptic
sinh-Gordon equation `α_{xx} + α_{yy} + \sinh α \cosh α = 0`. When `h = 1`, the membrane stresses
are isotropic and homogeneous (`T₁ = T₂ = q_n`), `A₁ = A₂ = e^α`, `H₀ = \sinh α`, `K₀ = \cosh α`,
`p = α_y`, `q = α_x`, `\overline{A}_1 = \overline{A}_2 = q_n e^α`,
`\mathrm{I} = e^{2α}(dx^2 + dy^2)`, `\mathrm{II} = -e^α(\sinh α \, dx^2 + \cosh α \, dy^2)`,
and the mean curvature is constant equal to `-1/2`. -/
theorem cmc_firstKind_sinhGordon {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n)
    (hξ : ∀ pt ∈ U, M.ξ pt = 0) :
    (∀ pt ∈ U,
      partialX M.h pt = 0 ∧ partialY M.h pt = 0 ∧
      partialXX M.α pt + partialYY M.α pt + Real.sinh (M.α pt) * Real.cosh (M.α pt) = 0) ∧
    ((∀ pt ∈ U, M.h pt = 1) →
      ∀ pt ∈ U,
        M.T₁ pt = q_n ∧ M.T₂ pt = q_n ∧
        M.A₁ pt = Real.exp (M.α pt) ∧ M.A₂ pt = Real.exp (M.α pt) ∧
        M.p pt = partialY M.α pt ∧ M.q pt = partialX M.α pt ∧
        combescureStressA₁ M.T₂ M.A₁ pt = q_n * Real.exp (M.α pt) ∧
        combescureStressA₂ M.T₁ M.A₂ pt = q_n * Real.exp (M.α pt) ∧
        M.toCurvatureLineSurface.H₀ pt = Real.sinh (M.α pt) ∧
        M.toCurvatureLineSurface.K₀ pt = Real.cosh (M.α pt) ∧
        ParametricSurface.firstFundForm M.r pt =
          !![Real.exp (2 * M.α pt), 0; 0, Real.exp (2 * M.α pt)] ∧
        ParametricSurface.secondFundFormMat M.r pt =
          !![-Real.exp (M.α pt) * Real.sinh (M.α pt), 0;
            0, -Real.exp (M.α pt) * Real.cosh (M.α pt)] ∧
        ParametricSurface.meanCurvature M.r pt = -(1 / 2 : ℝ)) := by
  obtain ⟨_, _, hgov, hstress⟩ := thm_main1_1st M
  rw [GoverningFirstKind_def] at hgov
  have hξ_ev : ∀ pt ∈ U, M.ξ =ᶠ[nhds pt] fun _ ↦ (0 : ℝ) := fun pt hpt ↦ by
    filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz using hξ z hz
  have hξx : ∀ pt ∈ U, partialX M.ξ pt = 0 := fun pt hpt ↦ by
    rw [partialX_def, (hξ_ev pt hpt).fderiv_eq]; simp
  have hξy : ∀ pt ∈ U, partialY M.ξ pt = 0 := fun pt hpt ↦ by
    rw [partialY_def, (hξ_ev pt hpt).fderiv_eq]; simp
  refine ⟨fun pt hpt ↦ ?_, fun hh1 pt hpt ↦ ?_⟩
  · obtain ⟨hhx, hhy, _, hsg⟩ := hgov pt hpt
    rw [hξx pt hpt, mul_zero] at hhx
    rw [hξy pt hpt, mul_zero] at hhy
    have hevX : (fun z ↦ partialX M.α z +
        partialX M.ξ z * (Real.cosh (M.α z) / Real.sinh (M.α z))) =ᶠ[nhds pt] partialX M.α := by
      filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz using by simp [hξx z hz]
    have hevY : (fun z ↦ partialY M.α z +
        partialY M.ξ z * (Real.sinh (M.α z) / Real.cosh (M.α z))) =ᶠ[nhds pt] partialY M.α := by
      filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz using by simp [hξy z hz]
    rw [partialX_def, hevX.fderiv_eq, ← partialX_def, ← partialXX_def,
      partialY_def, hevY.fderiv_eq, ← partialY_def, ← partialYY_def,
      hξ pt hpt, mul_zero, Real.exp_zero, one_mul] at hsg
    exact ⟨hhx, hhy, hsg⟩
  · have hexp_α : Real.cosh (M.α pt) + Real.sinh (M.α pt) = Real.exp (M.α pt) :=
      Real.cosh_add_sinh (M.α pt)
    have hexp_pos : Real.exp (M.α pt) ≠ 0 := Real.exp_ne_zero _
    have hA₁ : M.A₁ pt = Real.exp (M.α pt) := by
      rw [M.A₁_eq pt hpt, hh1 pt hpt, one_mul, hexp_α]
    have hA₂ : M.A₂ pt = Real.exp (M.α pt) := by
      rw [M.A₂_eq pt hpt, hh1 pt hpt, one_mul, add_comm, hexp_α]
    obtain ⟨hT₁, hT₂⟩ := hstress pt hpt
    rw [hξ pt hpt, hh1 pt hpt, neg_zero, Real.exp_zero] at hT₁ hT₂
    have hT₁' : M.T₁ pt = q_n := by
      rw [hT₁]
      have hden : Real.sinh (M.α pt) + 1 * Real.cosh (M.α pt) = Real.exp (M.α pt) := by linarith
      rw [hden]
      field_simp [hexp_pos]
      linear_combination (2 * q_n) * hexp_α
    have hT₂' : M.T₂ pt = q_n := by
      rw [hT₂]
      have hden : Real.cosh (M.α pt) + 1 * Real.sinh (M.α pt) = Real.exp (M.α pt) := by linarith
      rw [hden]
      field_simp [hexp_pos]
      linear_combination (2 * q_n) * hexp_α
    have hH₀ : M.toCurvatureLineSurface.H₀ pt = Real.sinh (M.α pt) := by
      rw [CurvatureLineSurface.H₀_def, M.H₀_eq pt hpt, hξ pt hpt, Real.exp_zero, one_mul]
    have hK₀ : M.toCurvatureLineSurface.K₀ pt = Real.cosh (M.α pt) := by
      rw [CurvatureLineSurface.K₀_def, M.K₀_eq pt hpt, hξ pt hpt, Real.exp_zero, one_mul]
    have hp_eq : M.p pt = partialY M.α pt := by
      rw [M.toCurvatureLineSurface.p_eq_H₀y_div_K₀ hpt
        (by rw [hK₀]; exact (Real.cosh_pos _).ne')]
      have hH₀_ev : M.toCurvatureLineSurface.H₀ =ᶠ[nhds pt] fun z ↦ Real.sinh (M.α z) := by
        filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz
        rw [CurvatureLineSurface.H₀_def, M.H₀_eq z hz, hξ z hz, Real.exp_zero, one_mul]
      have hα := (M.contDiff_α.contDiffAt (M.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)
      rw [partialY_def, hH₀_ev.fderiv_eq, ← partialY_def, partialY_sinh hα, hK₀,
        mul_div_cancel_left₀ _ (Real.cosh_pos _).ne']
    have hq_eq : M.q pt = partialX M.α pt := by
      rw [M.toCurvatureLineSurface.q_eq_K₀x_div_H₀ hpt
        (by rw [hH₀]; exact M.sinh_α_ne_zero pt hpt)]
      have hK₀_ev : M.toCurvatureLineSurface.K₀ =ᶠ[nhds pt] fun z ↦ Real.cosh (M.α z) := by
        filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz
        rw [CurvatureLineSurface.K₀_def, M.K₀_eq z hz, hξ z hz, Real.exp_zero, one_mul]
      have hα := (M.contDiff_α.contDiffAt (M.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)
      rw [partialX_def, hK₀_ev.fderiv_eq, ← partialX_def, partialX_cosh hα, hH₀,
        mul_div_cancel_left₀ _ (M.sinh_α_ne_zero pt hpt)]
    have h2α : Real.exp (M.α pt) ^ 2 = Real.exp (2 * M.α pt) := by
      rw [two_mul, Real.exp_add, sq]
    have hI : ParametricSurface.firstFundForm M.r pt =
        !![Real.exp (2 * M.α pt), 0; 0, Real.exp (2 * M.α pt)] := by
      rw [M.toCurvatureLineSurface.firstFundForm_eq hpt, hA₁, hA₂, h2α]
    have hII : ParametricSurface.secondFundFormMat M.r pt =
        !![-Real.exp (M.α pt) * Real.sinh (M.α pt), 0;
          0, -Real.exp (M.α pt) * Real.cosh (M.α pt)] := by
      rw [secondFundFormMat_firstKind M hpt, hξ pt hpt, hh1 pt hpt, Real.exp_zero,
        show Real.cosh (M.α pt) + 1 * Real.sinh (M.α pt) = Real.exp (M.α pt) by linarith,
        show Real.sinh (M.α pt) + 1 * Real.cosh (M.α pt) = Real.exp (M.α pt) by linarith]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hmean : ParametricSurface.meanCurvature M.r pt = -(1 / 2 : ℝ) := by
      rw [M.toCurvatureLineSurface.meanCurvature_eq hpt]
      have hκ₁ : M.κ₁ pt = -Real.sinh (M.α pt) / Real.exp (M.α pt) := by
        have h1 := M.H₀_eq pt hpt
        rw [hξ pt hpt, Real.exp_zero, one_mul, hA₁] at h1
        field_simp [hexp_pos] at h1 ⊢
        linarith
      have hκ₂ : M.κ₂ pt = -Real.cosh (M.α pt) / Real.exp (M.α pt) := by
        have h2 := M.K₀_eq pt hpt
        rw [hξ pt hpt, Real.exp_zero, one_mul, hA₂] at h2
        field_simp [hexp_pos] at h2 ⊢
        linarith
      rw [hκ₁, hκ₂]
      field_simp [hexp_pos]
      linarith
    exact ⟨hT₁', hT₂', hA₁, hA₂, hp_eq, hq_eq,
      by rw [combescureStressA₁_def, hT₂', hA₁],
      by rw [combescureStressA₂_def, hT₁', hA₂],
      hH₀, hK₀, hI, hII, hmean⟩

/-- **Corollary 4.8 (1st kind, `main.tex:475-481`)**:
For a membrane O surface of the 1st kind,
`((κ₁)_x / (κ₁ - κ₂)) (A₁ / A₂) = -α_x` and `((κ₂)_y / (κ₁ - κ₂)) (A₂ / A₁) = α_y`;
in particular, it satisfies Demoulin's `Ω`-surface equation (`\eqref{eq:appendix_Omega}`) with
`U = V = 1` and `ε = 1` (`ε^2 = 1`). -/
theorem cor_demoulin_omega_firstKind {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) :
    (∀ pt ∈ U,
      (partialX M.κ₁ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₁ pt / M.A₂ pt) = -partialX M.α pt ∧
      (partialY M.κ₂ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₂ pt / M.A₁ pt) = partialY M.α pt) ∧
    (∀ pt ∈ U,
      partialY (fun z ↦ (partialX M.κ₁ z / (M.κ₁ z - M.κ₂ z)) * (M.A₁ z / M.A₂ z)) pt +
        (1 : ℝ) *
          partialX (fun z ↦ (partialY M.κ₂ z / (M.κ₁ z - M.κ₂ z)) * (M.A₂ z / M.A₁ z)) pt = 0) := by
  obtain ⟨_, _, hgov, _⟩ := thm_main1_1st M
  rw [GoverningFirstKind_def] at hgov
  have h_id : ∀ pt ∈ U,
      (partialX M.κ₁ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₁ pt / M.A₂ pt) = -partialX M.α pt ∧
      (partialY M.κ₂ pt / (M.κ₁ pt - M.κ₂ pt)) * (M.A₂ pt / M.A₁ pt) = partialY M.α pt := by
    intro pt hpt
    have hU := M.isOpen_U.mem_nhds hpt
    have hh := (M.contDiff_h.contDiffAt hU).differentiableAt (by simp)
    have hα := (M.contDiff_α.contDiffAt hU).differentiableAt (by simp)
    have hξ := (M.contDiff_ξ.contDiffAt hU).differentiableAt (by simp)
    have hsh := M.sinh_α_ne_zero pt hpt
    have hch : Real.cosh (M.α pt) ≠ 0 := (Real.cosh_pos (M.α pt)).ne'
    have hexp := Real.exp_ne_zero (M.ξ pt)
    have hch2 : Real.cosh (M.α pt) ^ 2 - Real.sinh (M.α pt) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (M.α pt)
    have hA₁_ne := M.A₁_ne_zero hpt
    have hA₂_ne := M.A₂_ne_zero hpt
    obtain ⟨hhx, hhy, _, _⟩ := hgov pt hpt
    have hκ₁_ev : M.κ₁ =ᶠ[nhds pt] fun z ↦
        -(Real.exp (M.ξ z) * Real.sinh (M.α z)) /
          (Real.cosh (M.α z) + M.h z * Real.sinh (M.α z)) := by
      filter_upwards [hU] with z hz
      have h1 := M.H₀_eq z hz
      rw [M.A₁_eq z hz] at h1
      have hA1z : Real.cosh (M.α z) + M.h z * Real.sinh (M.α z) ≠ 0 := by
        rw [← M.A₁_eq z hz]; exact M.A₁_ne_zero hz
      field_simp [hA1z] at h1 ⊢
      linarith
    have hκ₂_ev : M.κ₂ =ᶠ[nhds pt] fun z ↦
        -(Real.exp (M.ξ z) * Real.cosh (M.α z)) /
          (Real.sinh (M.α z) + M.h z * Real.cosh (M.α z)) := by
      filter_upwards [hU] with z hz
      have h2 := M.K₀_eq z hz
      rw [M.A₂_eq z hz] at h2
      have hA2z : Real.sinh (M.α z) + M.h z * Real.cosh (M.α z) ≠ 0 := by
        rw [← M.A₂_eq z hz]; exact M.A₂_ne_zero hz
      field_simp [hA2z] at h2 ⊢
      linarith
    have hdiff_κ : M.κ₁ pt - M.κ₂ pt = Real.exp (M.ξ pt) / (M.A₁ pt * M.A₂ pt) :=
      (firstKind_principalCurvatures_distinct M hpt).1
    have hA₁_val : M.A₁ pt = Real.cosh (M.α pt) + M.h pt * Real.sinh (M.α pt) := M.A₁_eq pt hpt
    have hA₂_val : M.A₂ pt = Real.sinh (M.α pt) + M.h pt * Real.cosh (M.α pt) := M.A₂_eq pt hpt
    have hden1 : Real.cosh (M.α pt) + M.h pt * Real.sinh (M.α pt) ≠ 0 := hA₁_val ▸ hA₁_ne
    have hden2 : Real.sinh (M.α pt) + M.h pt * Real.cosh (M.α pt) ≠ 0 := hA₂_val ▸ hA₂_ne
    have hκ₁x : partialX M.κ₁ pt = -Real.exp (M.ξ pt) * partialX M.α pt / M.A₁ pt ^ 2 := by
      rw [partialX_def, hκ₁_ev.fderiv_eq, ← partialX_def,
        partialX_div
          (f := fun z ↦ -(Real.exp (M.ξ z) * Real.sinh (M.α z)))
          (g := fun z ↦ Real.cosh (M.α z) + M.h z * Real.sinh (M.α z))
          ((Real.differentiable_exp.differentiableAt.comp pt hξ).mul
            (Real.differentiable_sinh.differentiableAt.comp pt hα)).neg
          ((Real.differentiable_cosh.differentiableAt.comp pt hα).add
            (hh.mul (Real.differentiable_sinh.differentiableAt.comp pt hα))) hden1]
      have hnum : partialX (fun z ↦ -(Real.exp (M.ξ z) * Real.sinh (M.α z))) pt =
          -(Real.exp (M.ξ pt) * partialX M.ξ pt * Real.sinh (M.α pt) +
            Real.exp (M.ξ pt) * Real.cosh (M.α pt) * partialX M.α pt) := by
        rw [partialX_neg, partialX_mul
          (f := fun z ↦ Real.exp (M.ξ z)) (g := fun z ↦ Real.sinh (M.α z))
          (Real.differentiable_exp.differentiableAt.comp pt hξ)
          (Real.differentiable_sinh.differentiableAt.comp pt hα),
          partialX_exp hξ, partialX_sinh hα]
        ring
      have hden_d : partialX (fun z ↦ Real.cosh (M.α z) + M.h z * Real.sinh (M.α z)) pt =
          (Real.sinh (M.α pt) + M.h pt * Real.cosh (M.α pt)) * partialX M.α pt +
            partialX M.h pt * Real.sinh (M.α pt) := by
        rw [partialX_add
          (f := fun z ↦ Real.cosh (M.α z)) (g := fun z ↦ M.h z * Real.sinh (M.α z))
          (Real.differentiable_cosh.differentiableAt.comp pt hα)
          (hh.mul (Real.differentiable_sinh.differentiableAt.comp pt hα)),
          partialX_mul (f := M.h) (g := fun z ↦ Real.sinh (M.α z))
            hh (Real.differentiable_sinh.differentiableAt.comp pt hα),
          partialX_cosh hα, partialX_sinh hα]
        ring
      rw [hnum, hden_d, hhx, hA₁_val]
      congr 1
      field_simp [hsh]
      linear_combination -partialX M.α pt * hch2
    have hκ₂y : partialY M.κ₂ pt = Real.exp (M.ξ pt) * partialY M.α pt / M.A₂ pt ^ 2 := by
      rw [partialY_def, hκ₂_ev.fderiv_eq, ← partialY_def,
        partialY_div
          (f := fun z ↦ -(Real.exp (M.ξ z) * Real.cosh (M.α z)))
          (g := fun z ↦ Real.sinh (M.α z) + M.h z * Real.cosh (M.α z))
          ((Real.differentiable_exp.differentiableAt.comp pt hξ).mul
            (Real.differentiable_cosh.differentiableAt.comp pt hα)).neg
          ((Real.differentiable_sinh.differentiableAt.comp pt hα).add
            (hh.mul (Real.differentiable_cosh.differentiableAt.comp pt hα))) hden2]
      have hnum : partialY (fun z ↦ -(Real.exp (M.ξ z) * Real.cosh (M.α z))) pt =
          -(Real.exp (M.ξ pt) * partialY M.ξ pt * Real.cosh (M.α pt) +
            Real.exp (M.ξ pt) * Real.sinh (M.α pt) * partialY M.α pt) := by
        rw [partialY_neg, partialY_mul
          (f := fun z ↦ Real.exp (M.ξ z)) (g := fun z ↦ Real.cosh (M.α z))
          (Real.differentiable_exp.differentiableAt.comp pt hξ)
          (Real.differentiable_cosh.differentiableAt.comp pt hα),
          partialY_exp hξ, partialY_cosh hα]
        ring
      have hden_d : partialY (fun z ↦ Real.sinh (M.α z) + M.h z * Real.cosh (M.α z)) pt =
          (Real.cosh (M.α pt) + M.h pt * Real.sinh (M.α pt)) * partialY M.α pt +
            partialY M.h pt * Real.cosh (M.α pt) := by
        rw [partialY_add
          (f := fun z ↦ Real.sinh (M.α z)) (g := fun z ↦ M.h z * Real.cosh (M.α z))
          (Real.differentiable_sinh.differentiableAt.comp pt hα)
          (hh.mul (Real.differentiable_cosh.differentiableAt.comp pt hα)),
          partialY_mul (f := M.h) (g := fun z ↦ Real.cosh (M.α z))
            hh (Real.differentiable_cosh.differentiableAt.comp pt hα),
          partialY_sinh hα, partialY_cosh hα]
        ring
      rw [hnum, hden_d, hhy, hA₂_val]
      congr 1
      field_simp [hch]
      linear_combination partialY M.α pt * hch2
    refine ⟨?_, ?_⟩
    · rw [hκ₁x, hdiff_κ]
      field_simp [hexp, hA₁_ne, hA₂_ne]
    · rw [hκ₂y, hdiff_κ]
      field_simp [hexp, hA₁_ne, hA₂_ne]
  refine ⟨h_id, fun pt hpt ↦ ?_⟩
  have hU := M.isOpen_U.mem_nhds hpt
  have hev1 : (fun z ↦ (partialX M.κ₁ z / (M.κ₁ z - M.κ₂ z)) * (M.A₁ z / M.A₂ z)) =ᶠ[nhds pt]
      fun z ↦ -partialX M.α z := by
    filter_upwards [hU] with z hz using (h_id z hz).1
  have hev2 : (fun z ↦ (partialY M.κ₂ z / (M.κ₁ z - M.κ₂ z)) * (M.A₂ z / M.A₁ z)) =ᶠ[nhds pt]
      partialY M.α := by
    filter_upwards [hU] with z hz using (h_id z hz).2
  rw [partialY_def, hev1.fderiv_eq, ← partialY_def, partialY_neg, ← partialXY_def,
    partialX_def, hev2.fderiv_eq, ← partialX_def, ← partialYX_def, one_mul,
    partialXY_eq_partialYX (M.contDiff_α.contDiffAt hU)]
  ring

end Papers.arxiv_2510_19284

end
