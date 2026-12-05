module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A parameterized
   block-splitting preconditioner for indefinite least squares problem", arXiv:2507.16938 (v3),
   https://arxiv.org/abs/2507.16938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.16938/README.md.
-/

public import Papers.arxiv_2507_16938.Convergence

import PaperLib.Analysis.Complex.UnitDiskStability
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Optimal Parameter and Convergence Factor for the PBS Iteration (`Thm2`)

This module formalizes Theorem 2 (`\label{Thm2}`, `IndLS-Revised.tex`, Section 2) of Davod Khojasteh
Salkuyeh, *A parameterized block-splitting preconditioner for indefinite least squares problem*
(`arXiv:2507.16938v3`, `IndLS-Revised.tex`):

1. **Optimal parameter and convergence factor definitions (`\label{Thm2}`)**:
   - `pbsAlphaOpt A₁ A₂ = 2 / (1 + √(1 - pbsMuMax A₁ A₂))` (`α_opt`), specializing to `1` in
     the classical least-squares limit `A₂ = 0`.
   - `pbsOptimalRadius A₁ A₂ = pbsMuMax A₁ A₂ / (1 + √(1 - pbsMuMax A₁ A₂))` (`ρ(𝒢_{α_opt})`),
     specializing to `0` when `A₂ = 0`.
   - Analytical parabola-line tangency (`pbsParabola_sub_line_eq_sq`, illustrating Figure 1
     `\label{FigA}`) and exclusion of the second root `α₋ = 2 / (1 - √(1 - μ))` from the
     convergence interval (`pbsAlphaMinus_gt_one_add_inv`, `IndLS-Revised.tex`, Section 2).
   - Strict membership `pbsAlphaOpt A₁ A₂ ∈ Set.Ioo 0 (1 + 1 / pbsMuMax A₁ A₂)` and
     `pbsOptimalRadius A₁ A₂ ∈ Set.Ioo 0 1` whenever `A₁.rank = Fintype.card n`,
     `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `A₂ ≠ 0`.
2. **Exact optimal spectral radius and global minimization (`\label{Thm2}`)**:
   - `spectralRadius_pbsIterMatrix_pbsAlphaOpt`:
     `spectralRadius ℂ ((pbsIterMatrix A₁ A₂ (pbsAlphaOpt A₁ A₂)).map Complex.ofReal)` equals
     `ENNReal.ofReal (pbsOptimalRadius A₁ A₂)`.
   - `spectralRadius_pbsIterMatrix_pbsAlphaOpt_lt_of_ne`: strict optimality over every `α ≠ α_opt`.
   - `isLeast_spectralRadius_pbsIterMatrix` and `isLeast_spectralRadius_pbsIterMatrix_univ`:
     `pbsAlphaOpt A₁ A₂` attains the minimum spectral radius over both the positive convergence
     interval `Set.Ioo 0 (1 + 1 / pbsMuMax A₁ A₂)` and all `α : ℝ`.

## Main declarations

- `one_lt_one_add_inv_pbsMuMax`, `pbsAlphaOpt`, `pbsAlphaOpt_def`, `pbsAlphaOpt_zero_right`,
  `pbsOptimalRadius`, `pbsOptimalRadius_def`, `pbsOptimalRadius_zero_right`,
  `pbsParabola_sub_line_eq_sq`, `pbsAlphaMinus_gt_one_add_inv`,
  `pbsAlphaOpt_mem_Ioo`, `pbsOptimalRadius_mem_Ioo`.
- `spectralRadius_pbsIterMatrix_pbsAlphaOpt`,
  `spectralRadius_pbsIterMatrix_pbsAlphaOpt_lt_of_ne`,
  `isLeast_spectralRadius_pbsIterMatrix`,
  `isLeast_spectralRadius_pbsIterMatrix_univ`.

## Source correspondence

- Remark 1 (`IndLS-Revised.tex`, Section 2): `one_lt_one_add_inv_pbsMuMax`.
- `\label{Thm2}` proof and Figure 1 (`\label{FigA}`, `IndLS-Revised.tex`, Section 2):
  `pbsParabola_sub_line_eq_sq`, `pbsAlphaMinus_gt_one_add_inv`.
- `\label{Thm2}` (`IndLS-Revised.tex`, Section 2): `pbsAlphaOpt`, `pbsOptimalRadius`,
  `pbsAlphaOpt_mem_Ioo`, `pbsOptimalRadius_mem_Ioo`,
  `spectralRadius_pbsIterMatrix_pbsAlphaOpt`,
  `spectralRadius_pbsIterMatrix_pbsAlphaOpt_lt_of_ne`,
  `isLeast_spectralRadius_pbsIterMatrix`,
  `isLeast_spectralRadius_pbsIterMatrix_univ`.

## Formalization notes

None (`IndLS-Revised.tex` prints `μ ≠ 0` and `μ α² - 4 α + 4 = 0` in the proof of `\label{Thm2}`,
matching the formalization; see `Papers/arxiv-2507.16938/README.md` under `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2507_16938

open Matrix
open scoped MatrixOrder NNReal ENNReal

section Theorem2

variable {p q n : Type*}

/-- When `A₁` has full column rank and `A₂ ≠ 0`, `1 < 1 + 1 / pbsMuMax A₁ A₂`. -/
theorem one_lt_one_add_inv_pbsMuMax [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hA₂ : A₂ ≠ 0) :
    (1 : ℝ) < 1 + 1 / pbsMuMax A₁ A₂ := by
  have hμ_pos : 0 < pbsMuMax A₁ A₂ := (pbsMuMax_pos_iff hA₁).mpr hA₂
  linarith [one_div_pos.mpr hμ_pos]

/-- Optimal PBS parameter `α_opt = 2 / (1 + √(1 - μ_max))` (`\label{Thm2}`). -/
noncomputable def pbsAlphaOpt [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 - pbsMuMax A₁ A₂))

/-- Definitional unfolding of `pbsAlphaOpt`. -/
theorem pbsAlphaOpt_def [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) :
    pbsAlphaOpt A₁ A₂ = 2 / (1 + Real.sqrt (1 - pbsMuMax A₁ A₂)) := rfl

/-- When `A₂ = 0`, `pbsAlphaOpt A₁ 0 = 1`. -/
@[simp, grind =]
theorem pbsAlphaOpt_zero_right [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) :
    pbsAlphaOpt A₁ (0 : Matrix q n ℝ) = 1 := by
  simp [pbsAlphaOpt_def]
  norm_num

/-- Optimal PBS convergence factor `μ_max / (1 + √(1 - μ_max))` (`\label{Thm2}`). -/
noncomputable def pbsOptimalRadius [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) : ℝ :=
  pbsMuMax A₁ A₂ / (1 + Real.sqrt (1 - pbsMuMax A₁ A₂))

/-- Definitional unfolding of `pbsOptimalRadius`. -/
theorem pbsOptimalRadius_def [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) :
    pbsOptimalRadius A₁ A₂ = pbsMuMax A₁ A₂ / (1 + Real.sqrt (1 - pbsMuMax A₁ A₂)) := rfl

/-- When `A₂ = 0`, `pbsOptimalRadius A₁ 0 = 0`. -/
@[simp, grind =]
theorem pbsOptimalRadius_zero_right [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) :
    pbsOptimalRadius A₁ (0 : Matrix q n ℝ) = 0 := by
  simp [pbsOptimalRadius_def]

section OptimalBounds

variable [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]

private lemma pbsOptimalRadius_identities {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let α := 2 / (1 + Real.sqrt (1 - μ))
    let r := μ / (1 + Real.sqrt (1 - μ))
    1 < α ∧ α < 2 ∧ 0 < r ∧ r < μ ∧ r < 1 ∧
      α * μ = 2 * r ∧ (α - 1) * μ = r ^ 2 := by
  set s := Real.sqrt (1 - μ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - μ := Real.sq_sqrt (by linarith)
  have hs_lt : s < 1 := by nlinarith [hs_pos, hs_sq, hμ0]
  have h1s_pos : 0 < 1 + s := by linarith
  have h1s_gt : 1 < 1 + s := by linarith
  have h1s_lt : 1 + s < 2 := by linarith
  set α := 2 / (1 + s)
  set r := μ / (1 + s)
  have hα_gt : 1 < α := (one_lt_div h1s_pos).mpr h1s_lt
  have hα_lt : α < 2 := (div_lt_iff₀ h1s_pos).mpr (by linarith)
  have hr_pos : 0 < r := div_pos hμ0 h1s_pos
  have hr_lt_μ : r < μ := div_lt_self hμ0 h1s_gt
  have hr_lt_one : r < 1 := hr_lt_μ.trans hμ1
  have hr_eq : r = 1 - s := by
    rw [show r = μ / (1 + s) from rfl, div_eq_iff h1s_pos.ne']
    nlinarith [hs_sq]
  have hαμ : α * μ = 2 * r := by
    dsimp [α, r]; field_simp [h1s_pos.ne']
  have hα1μ : (α - 1) * μ = r ^ 2 := by
    rw [hr_eq, show α = 2 / (1 + s) from rfl]
    field_simp [h1s_pos.ne']
    nlinarith [hs_sq]
  exact ⟨hα_gt, hα_lt, hr_pos, hr_lt_μ, hr_lt_one, hαμ, hα1μ⟩

/-- **Parabola-line tangency (`\label{Thm2}`, Figure 1 `\label{FigA}`, `IndLS-Revised.tex`,
Section 2)**: for `0 < μ ≤ 1`, the parabola `f(λ) = λ ^ 2 / μ` lies above the line
`g_{α₊}(λ) = α₊ * λ + (1 - α₊)` with slope `α₊ = 2 / (1 + √(1 - μ))` and touches it tangentially
at the unique point `λ = r = μ / (1 + √(1 - μ))`, with exact difference `(λ - r) ^ 2 / μ`. -/
theorem pbsParabola_sub_line_eq_sq {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (lam : ℝ) :
    let «α₊» := 2 / (1 + Real.sqrt (1 - μ))
    let r := μ / (1 + Real.sqrt (1 - μ))
    lam ^ 2 / μ - («α₊» * lam + (1 - «α₊»)) = (lam - r) ^ 2 / μ ∧
      «α₊» * lam + (1 - «α₊») ≤ lam ^ 2 / μ ∧
      («α₊» * lam + (1 - «α₊») = lam ^ 2 / μ ↔ lam = r) := by
  dsimp only
  set s : ℝ := Real.sqrt (1 - μ)
  have hs_sq : s ^ 2 = 1 - μ := Real.sq_sqrt (sub_nonneg.mpr hμ1)
  have h1s_pos : 0 < 1 + s := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  have hid : lam ^ 2 / μ - (2 / (1 + s) * lam + (1 - 2 / (1 + s))) =
      (lam - μ / (1 + s)) ^ 2 / μ := by
    field_simp [hμ0.ne', h1s_pos.ne']
    nlinarith [hs_sq]
  have hle : 2 / (1 + s) * lam + (1 - 2 / (1 + s)) ≤ lam ^ 2 / μ := by
    have hnonneg : 0 ≤ (lam - μ / (1 + s)) ^ 2 / μ := div_nonneg (sq_nonneg _) hμ0.le
    linarith [hid, hnonneg]
  refine ⟨hid, hle, ?_⟩
  rw [eq_comm, ← sub_eq_zero, hid, div_eq_zero_iff, or_iff_left hμ0.ne', sq_eq_zero_iff,
    sub_eq_zero]

/-- **Out-of-interval exclusion of `α₋` (`\label{Thm2}`, `IndLS-Revised.tex`, Section 2)**: for
`0 < μ ≤ μ_max < 1`, the second tangent root `α₋ = 2 / (1 - √(1 - μ))` satisfies
`1 + 1 / μ_max < α₋`, so `α₋` lies strictly outside the convergence interval
`(0, 1 + 1 / μ_max)`. -/
theorem pbsAlphaMinus_gt_one_add_inv {μ μ_max : ℝ} (hμ0 : 0 < μ) (hμ_le : μ ≤ μ_max)
    (hμ1 : μ_max < 1) :
    1 + 1 / μ_max < 2 / (1 - Real.sqrt (1 - μ)) := by
  set s : ℝ := Real.sqrt (1 - μ)
  have hμ_lt : μ < 1 := hμ_le.trans_lt hμ1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hμ_lt)
  have hs_sq : s ^ 2 = 1 - μ := Real.sq_sqrt (sub_pos.mpr hμ_lt).le
  have hs_lt : s < 1 := by nlinarith [hs_pos, hs_sq, hμ0]
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have hinv_le : 1 / μ_max ≤ 1 / μ := one_div_le_one_div_of_le hμ0 hμ_le
  have hone_lt : 1 < 1 / μ := (one_lt_div hμ0).mpr hμ_lt
  have hα_eq : 2 / (1 - s) = 2 * (1 + s) / μ := by
    field_simp [h1s_pos.ne', hμ0.ne']
    nlinarith [hs_sq]
  have hlt_α : 2 / μ < 2 / (1 - s) := by
    rw [hα_eq]
    exact div_lt_div_of_pos_right (by linarith) hμ0
  have htwo_eq : 1 / μ + 1 / μ = 2 / μ := by ring
  linarith

/-- Under `A₁.rank = Fintype.card n`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `A₂ ≠ 0`,
`pbsAlphaOpt A₁ A₂ ∈ Set.Ioo 0 (1 + 1 / pbsMuMax A₁ A₂)`. -/
theorem pbsAlphaOpt_mem_Ioo {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hA₂ : A₂ ≠ 0) :
    pbsAlphaOpt A₁ A₂ ∈ Set.Ioo 0 (1 + 1 / pbsMuMax A₁ A₂) := by
  have ⟨_, hμ1⟩ := pbsMuMax_mem_Ico hA₁ hSPD
  have hμ0 : 0 < pbsMuMax A₁ A₂ := (pbsMuMax_pos_iff hA₁).mpr hA₂
  obtain ⟨hα_gt, hα_lt, _⟩ := pbsOptimalRadius_identities hμ0 hμ1
  have htwo_lt : 2 < 1 + 1 / pbsMuMax A₁ A₂ := by
    have h1_lt : 1 < 1 / pbsMuMax A₁ A₂ := (one_lt_div hμ0).mpr hμ1
    linarith
  exact ⟨zero_lt_one.trans hα_gt, hα_lt.trans htwo_lt⟩

/-- Under `A₁.rank = Fintype.card n`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `A₂ ≠ 0`,
`0 < pbsOptimalRadius A₁ A₂ < 1`. -/
theorem pbsOptimalRadius_mem_Ioo {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hA₂ : A₂ ≠ 0) :
    pbsOptimalRadius A₁ A₂ ∈ Set.Ioo 0 1 := by
  have ⟨_, hμ1⟩ := pbsMuMax_mem_Ico hA₁ hSPD
  have hμ0 : 0 < pbsMuMax A₁ A₂ := (pbsMuMax_pos_iff hA₁).mpr hA₂
  obtain ⟨_, _, hr_pos, _, hr_lt, _⟩ := pbsOptimalRadius_identities hμ0 hμ1
  exact ⟨hr_pos, hr_lt⟩

end OptimalBounds

section OptimalSpectral

variable [Fintype p] [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n]

/-- **Optimal convergence factor (`\label{Thm2}`)**: assuming `A₁.rank = Fintype.card n` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the spectral radius at `pbsAlphaOpt A₁ A₂` equals
`ENNReal.ofReal (pbsOptimalRadius A₁ A₂)`. -/
theorem spectralRadius_pbsIterMatrix_pbsAlphaOpt {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((pbsIterMatrix A₁ A₂ (pbsAlphaOpt A₁ A₂)).map Complex.ofReal) =
      ENNReal.ofReal (pbsOptimalRadius A₁ A₂) := by
  by_cases hA₂ : A₂ = 0
  · subst hA₂
    rw [pbsAlphaOpt_zero_right, pbsOptimalRadius_zero_right, ENNReal.ofReal_zero]
    exact spectralRadius_pbsIterMatrix_eq_zero_of_zero hA₁ 1
  · have hne_n : Nonempty n := not_isEmpty_iff.mp fun _ ↦ hA₂ (Subsingleton.elim A₂ 0)
    have hP := posDef_transpose_mul_self_of_rank hA₁
    have ⟨_, hμ1⟩ := pbsMuMax_mem_Ico hA₁ hSPD
    have hμ0 : 0 < pbsMuMax A₁ A₂ := (pbsMuMax_pos_iff hA₁).mpr hA₂
    set μmax := pbsMuMax A₁ A₂
    set α := pbsAlphaOpt A₁ A₂
    set r := pbsOptimalRadius A₁ A₂
    obtain ⟨hα_gt_raw, _, hr_pos_raw, _, _, hαμ_raw, hα1μ_raw⟩ :=
      pbsOptimalRadius_identities hμ0 hμ1
    have hα_gt : 1 < α := hα_gt_raw
    have hr_pos : 0 < r := hr_pos_raw
    have hαμ : α * μmax = 2 * r := hαμ_raw
    have hα1μ : (α - 1) * μmax = r ^ 2 := hα1μ_raw
    have hupper : spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) ≤
        ENNReal.ofReal r := by
      refine spectralRadius_le_ofReal_of_forall_eigenvalue_norm_le fun lam v hv heig ↦ ?_
      by_cases hlam0 : lam = 0
      · simpa [hlam0] using hr_pos.le
      · obtain ⟨μ, hμ_ge, hμ_le, _, hq⟩ :=
          pbsIterMatrix_nonzero_eigenvalue_quadratic hA₁ hSPD α hlam0 hv heig
        have hw_quad : ((r ^ 2 : ℝ) : ℂ) * (lam / (r : ℂ)) ^ 2 +
            ((-α * μ * r : ℝ) : ℂ) * (lam / (r : ℂ)) + (((α - 1) * μ : ℝ) : ℂ) = 0 := by
          have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          push_cast
          field_simp [hrC]
          linear_combination hq
        have hpos_r2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        have hc1 : 0 ≤ r ^ 2 + (-α * μ * r) + (α - 1) * μ := by
          have hmul_id : μmax * (r ^ 2 + (-α * μ * r) + (α - 1) * μ) =
              r ^ 2 * (μmax - μ) := by
            linear_combination -(μ * r) * hαμ + μ * hα1μ
          have hnonneg : 0 ≤ μmax * (r ^ 2 + (-α * μ * r) + (α - 1) * μ) := by
            rw [hmul_id]
            exact mul_nonneg hpos_r2.le (sub_nonneg.mpr hμ_le)
          nlinarith [hμ0]
        have hc2 : 0 ≤ r ^ 2 - (-α * μ * r) + (α - 1) * μ := by
          have h1 : 0 ≤ α * μ * r := mul_nonneg (mul_nonneg (by linarith) hμ_ge) hr_pos.le
          have h2 : 0 ≤ (α - 1) * μ := mul_nonneg (by linarith) hμ_ge
          linarith
        have hc3 : |(α - 1) * μ| ≤ r ^ 2 := by
          have hnn : 0 ≤ (α - 1) * μ := mul_nonneg (by linarith) hμ_ge
          rw [abs_of_nonneg hnn]
          calc
            (α - 1) * μ ≤ (α - 1) * μmax := mul_le_mul_of_nonneg_left hμ_le (by linarith)
            _ = r ^ 2 := hα1μ
        have hnorm_w := Polynomial.norm_le_one_of_pos_quadratic hpos_r2 hc1 hc2 hc3 hw_quad
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
          div_le_one hr_pos] at hnorm_w
        exact hnorm_w
    have hlower : ENNReal.ofReal r ≤
        spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) := by
      obtain ⟨x, hx, hQx⟩ := (isGreatest_pbsMuMax A₂ hA₁).1
      have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hroot : (r : ℂ) ^ 2 - (α : ℂ) * (μmax : ℂ) * (r : ℂ) +
          ((α : ℂ) - 1) * (μmax : ℂ) = 0 := by
        have hreal : r ^ 2 - α * μmax * r + (α - 1) * μmax = 0 := by
          nlinarith [hαμ, hα1μ]
        exact_mod_cast hreal
      obtain ⟨v, hv, hGv⟩ := exists_eigenvector_pbsIterMatrix_of_quadratic_root A₂ α hP hx hQx
        hrC_ne hroot
      have hmem : (r : ℂ) ∈ spectrum ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) :=
        mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hGv⟩
      have hle : (‖(r : ℂ)‖₊ : ℝ≥0∞) ≤
          spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂
          (f := fun k (_ : k ∈ spectrum ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal)) ↦
            (‖k‖₊ : ℝ≥0∞))
          (r : ℂ) hmem
      have hr_nn : ENNReal.ofReal r = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr_pos]
      exact hr_nn.symm ▸ hle
    exact le_antisymm hupper hlower

private lemma exists_quadratic_root_norm_gt_of_ne {μ α : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hα : α ≠ 2 / (1 + Real.sqrt (1 - μ))) :
    ∃ z : ℂ, z ≠ 0 ∧ z ^ 2 - (α : ℂ) * (μ : ℂ) * z + ((α : ℂ) - 1) * (μ : ℂ) = 0 ∧
      μ / (1 + Real.sqrt (1 - μ)) < ‖z‖ := by
  set αopt := 2 / (1 + Real.sqrt (1 - μ))
  set r := μ / (1 + Real.sqrt (1 - μ))
  obtain ⟨_, _, hr_pos, _, _, hαμ, hα1μ⟩ := pbsOptimalRadius_identities hμ0 hμ1
  set Δ : ℝ := (α * μ) ^ 2 - 4 * (α - 1) * μ
  have hΔ_id : Δ = (2 * r - α * μ) ^ 2 - 4 * (r ^ 2 - α * μ * r + (α - 1) * μ) := by
    dsimp [Δ]; ring
  have hp_id : r ^ 2 - α * μ * r + (α - 1) * μ = (α - αopt) * μ * (1 - r) := by
    have h0 : r ^ 2 - αopt * μ * r + (αopt - 1) * μ = 0 := by nlinarith [hαμ, hα1μ]
    linarith
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · have hp_neg : r ^ 2 - α * μ * r + (α - 1) * μ < 0 := by
      rw [hp_id]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hμ0)
        (by nlinarith [pbsOptimalRadius_identities hμ0 hμ1])
    have hΔ_gt : (2 * r - α * μ) ^ 2 < Δ := by linarith [hΔ_id]
    have hΔ_pos : 0 < Δ := lt_of_le_of_lt (sq_nonneg _) hΔ_gt
    have hsqrt_gt : |2 * r - α * μ| < Real.sqrt Δ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_gt
    have h2r_lt : 2 * r < α * μ + Real.sqrt Δ := by
      linarith [le_abs_self (2 * r - α * μ), hsqrt_gt]
    let x : ℝ := (α * μ + Real.sqrt Δ) / 2
    have hx_gt : r < x := by dsimp [x]; linarith
    have hx_pos : 0 < x := hr_pos.trans hx_gt
    refine ⟨(x : ℂ), Complex.ofReal_ne_zero.mpr hx_pos.ne', ?_, ?_⟩
    · have hreal : x ^ 2 - α * μ * x + (α - 1) * μ = 0 := by
        have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
        dsimp [x]
        nlinarith [hsq]
      exact_mod_cast hreal
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos] using hx_gt
  · by_cases hΔ : Δ < 0
    · let rePart : ℝ := α * μ / 2
      let imPart : ℝ := Real.sqrt (-Δ) / 2
      let z : ℂ := ⟨rePart, imPart⟩
      have him_pos : 0 < imPart := by
        dsimp [imPart]
        exact div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)) two_pos
      have hz_ne : z ≠ 0 := fun h0 ↦ him_pos.ne' (by simpa [z] using congrArg Complex.im h0)
      have hz_norm_sq : ‖z‖ ^ 2 = (α - 1) * μ := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hsq : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt (neg_pos.mpr hΔ).le
        dsimp [z, rePart, imPart, Δ] at *
        nlinarith [hsq]
      have hz_gt : r < ‖z‖ := by
        have hgt1 : αopt - 1 < α - 1 := by linarith
        have hr_sq : r ^ 2 < ‖z‖ ^ 2 := by
          rw [hz_norm_sq, ← hα1μ]
          exact mul_lt_mul_of_pos_right hgt1 hμ0
        nlinarith [norm_nonneg z, hr_pos]
      refine ⟨z, hz_ne, ?_, hz_gt⟩
      have hsq : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt (neg_pos.mpr hΔ).le
      apply Complex.ext
      · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero, z]
        dsimp [rePart, imPart, Δ] at *
        nlinarith [hsq]
      · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero, sub_zero, z]
        dsimp [rePart, imPart]
        ring
    · have hΔ_nn : 0 ≤ Δ := not_lt.mp hΔ
      let x : ℝ := (α * μ + Real.sqrt Δ) / 2
      have hx_gt : r < x := by
        have h1 : 2 * r = αopt * μ := hαμ.symm
        have h2 : αopt * μ < α * μ := mul_lt_mul_of_pos_right hgt hμ0
        have h3 : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg _
        dsimp [x]; linarith
      have hx_pos : 0 < x := hr_pos.trans hx_gt
      refine ⟨(x : ℂ), Complex.ofReal_ne_zero.mpr hx_pos.ne', ?_, ?_⟩
      · have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_nn
        have hreal : x ^ 2 - α * μ * x + (α - 1) * μ = 0 := by
          dsimp [x]; nlinarith [hsq]
        exact_mod_cast hreal
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos] using hx_gt

/-- **Strict global optimality of `pbsAlphaOpt` (`\label{Thm2}`)**: assuming
`A₁.rank = Fintype.card n`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `A₂ ≠ 0`, every parameter
`α ≠ pbsAlphaOpt A₁ A₂` gives strictly larger spectral radius than `pbsAlphaOpt A₁ A₂`. -/
theorem spectralRadius_pbsIterMatrix_pbsAlphaOpt_lt_of_ne {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hA₁ : A₁.rank = Fintype.card n)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hA₂ : A₂ ≠ 0) {α : ℝ}
    (hα : α ≠ pbsAlphaOpt A₁ A₂) :
    spectralRadius ℂ ((pbsIterMatrix A₁ A₂ (pbsAlphaOpt A₁ A₂)).map Complex.ofReal) <
      spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) := by
  have hne_n : Nonempty n := not_isEmpty_iff.mp fun _ ↦ hA₂ (Subsingleton.elim A₂ 0)
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have ⟨_, hμ1⟩ := pbsMuMax_mem_Ico hA₁ hSPD
  have hμ0 : 0 < pbsMuMax A₁ A₂ := (pbsMuMax_pos_iff hA₁).mpr hA₂
  obtain ⟨x, hx, hQx⟩ := (isGreatest_pbsMuMax A₂ hA₁).1
  obtain ⟨z, hz0, hquad, hz_gt⟩ := exists_quadratic_root_norm_gt_of_ne hμ0 hμ1 hα
  obtain ⟨v, hv, hGv⟩ := exists_eigenvector_pbsIterMatrix_of_quadratic_root A₂ α hP hx hQx hz0 hquad
  have hmem : z ∈ spectrum ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hGv⟩
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂
      (f := fun k (_ : k ∈ spectrum ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal)) ↦
        (‖k‖₊ : ℝ≥0∞))
      z hmem
  have hlt : ENNReal.ofReal (pbsOptimalRadius A₁ A₂) < ENNReal.ofReal ‖z‖ :=
    (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr hz0)).mpr hz_gt
  rw [spectralRadius_pbsIterMatrix_pbsAlphaOpt hA₁ hSPD]
  have hz_nn : ENNReal.ofReal ‖z‖ = (‖z‖₊ : ℝ≥0∞) := by
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  exact hlt.trans_le (hz_nn ▸ hle)

/-- **Minimization over the convergence interval (`\label{Thm2}`)**: assuming
`A₁.rank = Fintype.card n`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `A₂ ≠ 0`, `pbsAlphaOpt A₁ A₂`
attains the minimum spectral radius `ENNReal.ofReal (pbsOptimalRadius A₁ A₂)` over
`Set.Ioo 0 (1 + 1 / pbsMuMax A₁ A₂)`. -/
theorem isLeast_spectralRadius_pbsIterMatrix {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hA₂ : A₂ ≠ 0) :
    IsLeast
      ((fun α : ℝ ↦ spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal)) ''
        Set.Ioo 0 (1 + 1 / pbsMuMax A₁ A₂))
      (ENNReal.ofReal (pbsOptimalRadius A₁ A₂)) := by
  refine ⟨⟨pbsAlphaOpt A₁ A₂, pbsAlphaOpt_mem_Ioo hA₁ hSPD hA₂,
    spectralRadius_pbsIterMatrix_pbsAlphaOpt hA₁ hSPD⟩, ?_⟩
  rintro _ ⟨α, _, rfl⟩
  dsimp only
  by_cases hα : α = pbsAlphaOpt A₁ A₂
  · rw [hα, spectralRadius_pbsIterMatrix_pbsAlphaOpt hA₁ hSPD]
  · rw [← spectralRadius_pbsIterMatrix_pbsAlphaOpt hA₁ hSPD]
    exact (spectralRadius_pbsIterMatrix_pbsAlphaOpt_lt_of_ne hA₁ hSPD hA₂ hα).le

/-- **Global minimization over all parameters (`\label{Thm2}`)**: assuming
`A₁.rank = Fintype.card n` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `pbsAlphaOpt A₁ A₂` minimizes
`spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal)` over all `α : ℝ`. -/
theorem isLeast_spectralRadius_pbsIterMatrix_univ {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    IsLeast
      (Set.range fun α : ℝ ↦ spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal))
      (ENNReal.ofReal (pbsOptimalRadius A₁ A₂)) := by
  refine ⟨⟨pbsAlphaOpt A₁ A₂, spectralRadius_pbsIterMatrix_pbsAlphaOpt hA₁ hSPD⟩, ?_⟩
  rintro _ ⟨α, rfl⟩
  dsimp only
  by_cases hA₂ : A₂ = 0
  · subst hA₂
    rw [pbsOptimalRadius_zero_right, ENNReal.ofReal_zero,
      spectralRadius_pbsIterMatrix_eq_zero_of_zero hA₁ α]
  · by_cases hα : α = pbsAlphaOpt A₁ A₂
    · rw [hα, spectralRadius_pbsIterMatrix_pbsAlphaOpt hA₁ hSPD]
    · rw [← spectralRadius_pbsIterMatrix_pbsAlphaOpt hA₁ hSPD]
      exact (spectralRadius_pbsIterMatrix_pbsAlphaOpt_lt_of_ne hA₁ hSPD hA₂ hα).le

end OptimalSpectral

end Theorem2

end Papers.arxiv_2507_16938
