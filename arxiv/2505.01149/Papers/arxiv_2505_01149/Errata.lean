module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Shen, Simon Levin, Denis D.
   Patterson, "Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and
   timescale separation", arXiv:2505.01149 (v1), https://arxiv.org/abs/2505.01149v1, DOI:
   https://doi.org/10.1007/s00285-026-02363-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01149.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Formalization Notes Counterexamples for the FGBA Forest-Savanna Model

This module establishes compiling counterexamples on canonical carriers under all standing
ecological parameter assumptions (`γ, q, βG, βF, φG, φA, μ > 0`, `0 < sG, sF`, `0 < g₀ < g₁`,
`0 < f₀ < f₁`, `0 < L`) for the literal misstatements and typographical errors in
`arXiv:2505.01149v1`.

## Main declarations

* `not_gbaTriangle_backward_invariant`, `exists_gba_sol_leaving_triangle_backward`: Proposition 1
  (`arXiv:2505.01149v1`, line 382) states invariance of `gbaTriangle` for all `t ∈ ℝ`, whereas
  every local solution starting at `(0, 1/2) ∈ gbaTriangle` exits `gbaTriangle` for negative time
  `t < 0` near `0`, and such a local solution exists for smooth sigmoidal flammability under all
  standing parameter positivity hypotheses.
* `not_fgbaTetrahedron_backward_invariant`, `exists_fgba_sol_leaving_tetrahedron_backward`:
  Proposition 4 (`arXiv:2505.01149v1`, line 491) states invariance of `fgbaTetrahedron` for all
  `t ∈ ℝ`, whereas every local solution starting at `(0, 0, 1/2) ∈ fgbaTetrahedron` exits
  `fgbaTetrahedron` for `t < 0` near `0`, and such a local solution exists under all standing
  parameter positivity hypotheses.
* `gbaEquilibriumCurveF_counterexample_sign_interval`: in the proof of Proposition 2
  (`arXiv:2505.01149v1`, line 674), `\mathcal{F} > 0` on `(0, √(q / βG))` fails for `q < βG`
  (witnessed at `γ = 1, q = 1, βG = 4, G = 1/3 ∈ (0, 1/2)`).
* `gbaEquilibriumCurveF_deriv_ne_squared_denom`: in the proof of Theorem 1
  (`arXiv:2505.01149v1`, line 410), `(γ q / (γ + q)^2)(βG / q - 1 / G^2)` differs from the true
  derivative `\mathcal{F}'(G) = (γ q / (γ + q))(βG / q - 1 / G^2)`.
* `transcritical_delta_mu_coeff_erratum`, `d1_g0_coeff_erratum`, `d2_coeff_erratum`,
  `lowerLinearRegime_slope_erratum`, `elbowForestF_sign_erratum`,
  `burnBranchDerivBelow_missing_F_erratum`: counterexamples under positive ecological and Table 2
  parameters to the `δμ̃` coefficient (`-1 / (φ + βF)^2`, line 517), the `g₀` coefficient in `d₁`
  (line 735), the `(q + φ)` factor in `d₂` (line 737), the lower linear-regime slope (line 826),
  the sign of `F*` (`(q - βG) / (βG - βF)`, line 838), and the omitted factor `F` in
  `\overline{B}'(F)` below `F*` (line 844).
* `paperArgZeroTwoPi`, `paperPeriodicSqDist`, `paperPeriodicSqDist_not_symm`,
  `paperPeriodicSqDist_ne_periodicSqDist_and_scaling_failure`: counterexamples to symmetry, exact
  torus distance `periodicSqDist`, and quadratic `L^2` scaling for the periodic squared-distance
  formula printed in Section 2.1 (`arXiv:2505.01149v1`, lines 199-201).

## Source correspondence

* `arxiv_plain_version.tex` (`arXiv:2505.01149v1`):
  - Section 2.1 (lines 199-201): `paperPeriodicSqDist_not_symm`,
    `paperPeriodicSqDist_ne_periodicSqDist_and_scaling_failure`.
  - Section 3.1, Proposition 1 (line 382) and Theorem 1 proof (line 410):
    `not_gbaTriangle_backward_invariant`, `exists_gba_sol_leaving_triangle_backward`,
    `gbaEquilibriumCurveF_deriv_ne_squared_denom`.
  - Section 3.2, Proposition 4 (line 491) and transcritical expansion (line 517):
    `not_fgbaTetrahedron_backward_invariant`, `exists_fgba_sol_leaving_tetrahedron_backward`,
    `transcritical_delta_mu_coeff_erratum`.
  - Appendix A, Proposition 2 proof (line 674):
    `gbaEquilibriumCurveF_counterexample_sign_interval`.
  - Appendix B (lines 735, 737) and Appendix D (lines 826, 838, 844): `d1_g0_coeff_erratum`,
    `d2_coeff_erratum`, `lowerLinearRegime_slope_erratum`, `elbowForestF_sign_erratum`,
    `burnBranchDerivBelow_missing_F_erratum`.
-/

public section

namespace Papers.arxiv_2505_01149

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Propositions 1 and 4: Failure of Backward-Time Invariance (`t < 0`) -/

private theorem exists_neg_lt_zero_of_hasDerivAt_pos {f : ℝ → ℝ} {d ε : ℝ}
    (hf0 : f 0 = 0) (hd : 0 < d) (hε : 0 < ε) (hderiv : HasDerivAt f d 0) :
    ∃ t ∈ Ioo (-ε) 0, f t < 0 := by
  have hslope : Tendsto (slope f 0) (𝓝[<] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hderiv).1
  obtain ⟨t, ht_slope, ht_Ioo⟩ :=
    ((hslope.eventually (Ioi_mem_nhds hd)).and (Ioo_mem_nhdsLT (neg_lt_zero.mpr hε))).exists
  refine ⟨t, ht_Ioo, ?_⟩
  rw [slope_def_field, hf0, sub_zero, sub_zero, div_pos_iff] at ht_slope
  rcases ht_slope with ⟨_, ht_pos⟩ | ⟨hft_neg, _⟩
  · exfalso; linarith [ht_Ioo.2]
  · exact hft_neg

/-- Any curve `x : ℝ → Fin 2 → ℝ` starting at `(0, 1/2) ∈ gbaTriangle` that satisfies the GBA ODE
`x' = gbaField2 γ q βG ΦG x` at `t = 0` with `γ > 0` takes values outside `gbaTriangle` for all
sufficiently small `t < 0`. -/
theorem not_gbaTriangle_backward_invariant
    {γ q βG : ℝ} (hγ : 0 < γ) (ΦG : ℝ → ℝ) {x : ℝ → Fin 2 → ℝ}
    (hx0 : x 0 = ![0, 1 / 2])
    (hderiv : HasDerivAt x (gbaField2 γ q βG ΦG (x 0)) 0) :
    x 0 ∈ gbaTriangle ∧ ∃ t < 0, x t 0 < 0 ∧ x t ∉ gbaTriangle := by
  have hmem0 : x 0 ∈ gbaTriangle := by
    rw [hx0, mem_gbaTriangle_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hv0 : gbaField2 γ q βG ΦG (x 0) 0 = γ / 2 := by
    rw [gbaField2_zero, hx0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hd0 : HasDerivAt (fun t ↦ x t 0) (γ / 2) 0 := hv0 ▸ hasDerivAtFilter_pi.mp hderiv 0
  obtain ⟨t, ht_Ioo, ht_neg⟩ :=
    exists_neg_lt_zero_of_hasDerivAt_pos (by simp [hx0]) (half_pos hγ) zero_lt_one hd0
  exact ⟨hmem0, t, ht_Ioo.2, ht_neg,
    fun htri ↦ by rw [mem_gbaTriangle_iff] at htri; linarith [htri.1]⟩

/-- Counterexample to the literal `"for all times t ∈ ℝ"` claim in Proposition 1
(`arXiv:2505.01149v1`, line 382): for any `γ > 0` and any real parameters `q, βG, g₀, g₁, θG, sG`
(in particular every positive ecological parameter tuple with `0 < g₀ < g₁` and `0 < sG`),
Picard–Lindelöf yields a genuine local `C¹` solution `x` of `gbaField2` on `(-ε, ε)` starting at
`x 0 = ![0, 1/2] ∈ gbaTriangle` that exits `gbaTriangle` at some `t ∈ (-ε, 0)` with `x t 0 < 0`. -/
theorem exists_gba_sol_leaving_triangle_backward
    {γ q βG g₀ g₁ θG sG : ℝ} (hγ : 0 < γ) :
    let ΦG := sigmoidFlammability g₀ g₁ θG sG
    ∃ ε > 0, ∃ x : ℝ → Fin 2 → ℝ,
      x 0 ∈ gbaTriangle ∧
      (∀ t ∈ Ioo (-ε) ε, HasDerivAt x (gbaField2 γ q βG ΦG (x t)) t) ∧
      ∃ t ∈ Ioo (-ε) 0, x t 0 < 0 ∧ x t ∉ gbaTriangle := by
  intro ΦG
  have hΦ_c1 : ContDiff ℝ 1 ΦG := (contDiff_sigmoidFlammability g₀ g₁ θG).of_le le_top
  have hv0_cd :
      ContDiff ℝ 1
        (fun x : Fin 2 → ℝ ↦ γ * (1 - x 0 - x 1) - ΦG (x 0) * x 0 - βG * x 1 * x 0) := by
    fun_prop
  have hv1_cd :
      ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ ΦG (x 0) * x 0 + βG * x 0 * x 1 - q * x 1) := by
    fun_prop
  have hv_smooth : ContDiff ℝ 1 (gbaField2 γ q βG ΦG) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa only [Fin.zero_eta, gbaField2_zero] using hv0_cd
    · simpa only [Fin.mk_one, gbaField2_one] using hv1_cd
  let x₀ : Fin 2 → ℝ := ![0, 1 / 2]
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ :=
    IsPicardLindelof.of_contDiffAt_one (x₀ := x₀) hv_smooth.contDiffAt
  obtain ⟨x, hx0, hx_dw⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self hr.le)
  simp only [zero_sub, zero_add] at hx0 hx_dw
  have hx_deriv : ∀ t ∈ Ioo (-ε) ε, HasDerivAt x (gbaField2 γ q βG ΦG (x t)) t := fun t ht ↦
    (hx_dw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hmem0 : x 0 ∈ gbaTriangle := by
    rw [hx0, mem_gbaTriangle_iff]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hv0 : gbaField2 γ q βG ΦG (x 0) 0 = γ / 2 := by
    rw [gbaField2_zero, hx0]; simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hd0 : HasDerivAt (fun t ↦ x t 0) (γ / 2) 0 :=
    hv0 ▸ hasDerivAtFilter_pi.mp (hx_deriv 0 h0_mem) 0
  obtain ⟨t, ht_Ioo, ht_neg⟩ :=
    exists_neg_lt_zero_of_hasDerivAt_pos (by simp [hx0, x₀]) (half_pos hγ) hε hd0
  exact ⟨ε, hε, x, hmem0, hx_deriv, t, ht_Ioo, ht_neg,
    fun htri ↦ by rw [mem_gbaTriangle_iff] at htri; linarith [htri.1]⟩

/-- Any curve `x : ℝ → Fin 3 → ℝ` starting at `(0, 0, 1/2) ∈ fgbaTetrahedron` that satisfies the
3D FGBA ODE `x' = fgbaField3 φG φA βF βG μ q γ ΦG ΦF x` at `t = 0` with `γ > 0` takes values
outside `fgbaTetrahedron` for all sufficiently small `t < 0`. -/
theorem not_fgbaTetrahedron_backward_invariant
    {φG φA βF βG μ q γ : ℝ} (hγ : 0 < γ) (ΦG ΦF : ℝ → ℝ) {x : ℝ → Fin 3 → ℝ}
    (hx0 : x 0 = ![0, 0, 1 / 2])
    (hderiv : HasDerivAt x (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x 0)) 0) :
    x 0 ∈ fgbaTetrahedron ∧ ∃ t < 0, x t 1 < 0 ∧ x t ∉ fgbaTetrahedron := by
  have hmem0 : x 0 ∈ fgbaTetrahedron := by
    rw [hx0, mem_fgbaTetrahedron_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
  have hv1 : fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x 0) 1 = γ / 2 := by
    rw [fgbaField3_one, hx0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  have hd1 : HasDerivAt (fun t ↦ x t 1) (γ / 2) 0 := hv1 ▸ hasDerivAtFilter_pi.mp hderiv 1
  obtain ⟨t, ht_Ioo, ht_neg⟩ :=
    exists_neg_lt_zero_of_hasDerivAt_pos (by simp [hx0]) (half_pos hγ) zero_lt_one hd1
  exact ⟨hmem0, t, ht_Ioo.2, ht_neg,
    fun htet ↦ by rw [mem_fgbaTetrahedron_iff] at htet; linarith [htet.2.1]⟩

/-- Counterexample to the literal `"for all times t ∈ ℝ"` claim in Proposition 4
(`arXiv:2505.01149v1`, line 491): for any `γ > 0` and any real parameters
`φG, φA, βF, βG, μ, q, g₀, g₁, f₀, f₁, θG, θF, sG, sF` (in particular every positive ecological
parameter tuple), Picard–Lindelöf yields a genuine local `C¹` solution `x` of `fgbaField3` on
`(-ε, ε)` starting at `x 0 = ![0, 0, 1/2] ∈ fgbaTetrahedron` that exits `fgbaTetrahedron` at some
`t ∈ (-ε, 0)` with `x t 1 < 0`. -/
theorem exists_fgba_sol_leaving_tetrahedron_backward
    {φG φA βF βG μ q γ g₀ g₁ f₀ f₁ θG θF sG sF : ℝ} (hγ : 0 < γ) :
    let ΦG := sigmoidFlammability g₀ g₁ θG sG
    let ΦF := sigmoidFlammability f₀ f₁ θF sF
    ∃ ε > 0, ∃ x : ℝ → Fin 3 → ℝ,
      x 0 ∈ fgbaTetrahedron ∧
      (∀ t ∈ Ioo (-ε) ε, HasDerivAt x (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t)) t) ∧
      ∃ t ∈ Ioo (-ε) 0, x t 1 < 0 ∧ x t ∉ fgbaTetrahedron := by
  intro ΦG ΦF
  have hΦG_c1 : ContDiff ℝ 1 ΦG := (contDiff_sigmoidFlammability g₀ g₁ θG).of_le le_top
  have hΦF_c1 : ContDiff ℝ 1 ΦF := (contDiff_sigmoidFlammability f₀ f₁ θF).of_le le_top
  have hv0_cd :
      ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦
        (φG * x 1 + φA * (1 - x 0 - x 1 - x 2)) * x 0 - βF * x 2 * x 0 -
          ΦF (x 1) * x 0 - μ * x 0) := by
    fun_prop
  have hv1_cd :
      ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦
        γ * (1 - x 0 - x 1 - x 2) + μ * x 0 - φG * x 0 * x 1 - ΦG (x 1) * x 1 -
          βG * x 2 * x 1) := by
    fun_prop
  have hv2_cd :
      ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦
        ΦG (x 1) * x 1 + ΦF (x 1) * x 0 + (βG * x 1 + βF * x 0) * x 2 - q * x 2) := by
    fun_prop
  have hv_smooth : ContDiff ℝ 1 (fgbaField3 φG φA βF βG μ q γ ΦG ΦF) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa only [Fin.zero_eta, fgbaField3_zero] using hv0_cd
    · simpa only [Fin.mk_one, fgbaField3_one] using hv1_cd
    · simpa only [Fin.reduceFinMk, fgbaField3_two] using hv2_cd
  let x₀ : Fin 3 → ℝ := ![0, 0, 1 / 2]
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ :=
    IsPicardLindelof.of_contDiffAt_one (x₀ := x₀) hv_smooth.contDiffAt
  obtain ⟨x, hx0, hx_dw⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self hr.le)
  simp only [zero_sub, zero_add] at hx0 hx_dw
  have hx_deriv :
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt x (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t)) t := fun t ht ↦
    (hx_dw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hmem0 : x 0 ∈ fgbaTetrahedron := by
    rw [hx0, mem_fgbaTetrahedron_iff]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hv1 : fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x 0) 1 = γ / 2 := by
    rw [fgbaField3_one, hx0]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  have hd1 : HasDerivAt (fun t ↦ x t 1) (γ / 2) 0 :=
    hv1 ▸ hasDerivAtFilter_pi.mp (hx_deriv 0 h0_mem) 1
  obtain ⟨t, ht_Ioo, ht_neg⟩ :=
    exists_neg_lt_zero_of_hasDerivAt_pos (by simp [hx0, x₀]) (half_pos hγ) hε hd1
  exact ⟨ε, hε, x, hmem0, hx_deriv, t, ht_Ioo, ht_neg,
    fun htet ↦ by rw [mem_fgbaTetrahedron_iff] at htet; linarith [htet.2.1]⟩

/-! ### 2. Proposition 2 Sign Interval and Theorem 1 Derivative Factor -/

/-- Counterexample to the sign-interval claim in the proof of Proposition 2
(`arXiv:2505.01149v1`, line 674): for `γ = 1, q = 1, βG = 4` (`0 < q < βG`, with
`√(q / βG) = 1 / 2`), the point `G = 1 / 3` lies strictly inside `(0, √(q / βG))`, yet
`gbaEquilibriumCurveF 1 1 4 (1 / 3) = -1 / 3 < 0` because the true sign-change root of
`\mathcal{F}` in `(0, 1)` is `q / βG = 1 / 4`, not `√(q / βG) = 1 / 2`. -/
theorem gbaEquilibriumCurveF_counterexample_sign_interval :
    let γ : ℝ := 1
    let q : ℝ := 1
    let βG : ℝ := 4
    let G : ℝ := 1 / 3
    0 < γ ∧ 0 < q ∧ q < βG ∧
      G ∈ Ioo 0 (Real.sqrt (q / βG)) ∧
      gbaEquilibriumCurveF γ q βG G = -1 / 3 ∧
      gbaEquilibriumCurveF γ q βG G < 0 := by
  dsimp only
  have hsqrt : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hsqrt, mem_Ioo]; norm_num
  · rw [gbaEquilibriumCurveF_apply]; norm_num
  · rw [gbaEquilibriumCurveF_apply]; norm_num

private theorem hasDerivAt_gbaEquilibriumCurveF {γ q βG G : ℝ} (hq : q ≠ 0) (hG : G ≠ 0) :
    HasDerivAt (gbaEquilibriumCurveF γ q βG)
      ((γ * q / (γ + q)) * (βG / q - 1 / G ^ 2)) G := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) G := by
    simpa using (hasDerivAt_id G).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * (γ * q / (γ + q))) (-(γ * q / (γ + q))) G := by
    simpa using h1.mul_const (γ * q / (γ + q))
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-1 / G ^ 2) G := by
    simpa [one_div, neg_div] using hasDerivAt_inv hG
  change HasDerivAt (fun x ↦ gbaEquilibriumCurveF γ q βG x) _ G
  simp only [gbaEquilibriumCurveF_def]
  refine (h2.mul (hinv.sub_const (βG / q))).congr_deriv ?_
  field_simp [hq, hG]
  ring

/-- Counterexample to the squared-denominator formula `(γ q / (γ + q)^2) (βG / q - 1 / G^2)`
printed in the proof of Theorem 1 (`arXiv:2505.01149v1`, line 410): at `γ = 1, q = 1, βG = 1` and
`G = 1 / 2 ∈ (0, 1)`, `deriv (gbaEquilibriumCurveF 1 1 1) (1 / 2) = -3 / 2`, whereas the line 410
formula evaluates to `-3 / 4 ≠ -3 / 2`. -/
theorem gbaEquilibriumCurveF_deriv_ne_squared_denom :
    let γ : ℝ := 1
    let q : ℝ := 1
    let βG : ℝ := 1
    let G : ℝ := 1 / 2
    0 < γ ∧ 0 < q ∧ 0 < βG ∧ G ∈ Ioo 0 1 ∧
      deriv (gbaEquilibriumCurveF γ q βG) G = -3 / 2 ∧
      (γ * q / (γ + q) ^ 2) * (βG / q - 1 / G ^ 2) = -3 / 4 ∧
      deriv (gbaEquilibriumCurveF γ q βG) G ≠
        (γ * q / (γ + q) ^ 2) * (βG / q - 1 / G ^ 2) := by
  dsimp only
  have hd : deriv (gbaEquilibriumCurveF 1 1 1) (1 / 2) = -3 / 2 := by
    rw [(hasDerivAt_gbaEquilibriumCurveF (γ := 1) (βG := 1) one_ne_zero (by norm_num)).deriv]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [mem_Ioo]; norm_num, hd,
    by norm_num, by rw [hd]; norm_num⟩

/-! ### 3. Section 3.2, Appendix B, and Appendix D Algebraic Errata -/

/-- Counterexample to the `δμ̃` coefficient `-1 / (φ + βF)^2` in the first-order transcritical
perturbation relation (`arXiv:2505.01149v1`, line 517): differentiating `(φ - μ̃) / (φ + βF)` with
respect to `μ̃` gives `-1 / (φ + βF)`, and for `φ = 1, βF = 1` (`φ, βF > 0`) one has
`-1 / (φ + βF)^2 = -1 / 4 ≠ -1 / 2 = -1 / (φ + βF)`. -/
theorem transcritical_delta_mu_coeff_erratum :
    let φ : ℝ := 1
    let βF : ℝ := 1
    0 < φ ∧ 0 < βF ∧
      (∀ μTilde : ℝ, HasDerivAt (fun m : ℝ ↦ (φ - m) / (φ + βF)) (-1 / (φ + βF)) μTilde) ∧
      -1 / (φ + βF) ^ 2 ≠ -1 / (φ + βF) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun μTilde ↦ ?_, by norm_num⟩
  have h1 : HasDerivAt (fun m : ℝ ↦ (1 : ℝ) - m) (-1) μTilde := by
    simpa using (hasDerivAt_id μTilde).const_sub (1 : ℝ)
  exact h1.div_const ((1 : ℝ) + 1)

/-- Counterexample to the `g₀` coefficient `((q - βF)(βF - βG)) / (q - βG)^3` in `d₁` printed in
Appendix B (`arXiv:2505.01149v1`, line 735): for `βG = 50, q = 30, βF = 10, γ = 1, φ = 1`
(`0 < βF < q < βG`, `γ, φ > 0`), the exact mixed partial derivative
`∂_{g₀} \overline{B}'(0)|_{(0,0)}` (`hasDerivAt_burnBranchDerivAtZero_g0`) equals
`(q - βF) / (βG - q)^2 = 1 / 20`, whereas the printed coefficient equals `1 / 10 ≠ 1 / 20`. -/
theorem d1_g0_coeff_erratum :
    let βF : ℝ := 10
    let q : ℝ := 30
    let βG : ℝ := 50
    let γ : ℝ := 1
    let φ : ℝ := 1
    0 < βF ∧ βF < q ∧ q < βG ∧ 0 < γ ∧ 0 < φ ∧
      HasDerivAt (fun g₀ ↦ burnBranchDerivAtZero βF βG q γ φ g₀ 0)
        ((q - βF) / (βG - q) ^ 2) 0 ∧
      (q - βF) / (βG - q) ^ 2 = 1 / 20 ∧
      ((q - βF) * (βF - βG)) / (q - βG) ^ 3 = 1 / 10 ∧
      ((q - βF) * (βF - βG)) / (q - βG) ^ 3 ≠ (q - βF) / (βG - q) ^ 2 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hasDerivAt_burnBranchDerivAtZero_g0 (by norm_num) (by norm_num) (by norm_num),
    by norm_num, by norm_num, by norm_num⟩

/-- Counterexample to the `(q + \varphi)` factor in the leading-order quadratic coefficient `d_2`
printed in Appendix B (`arXiv:2505.01149v1`, line 737): at the Section 3.2.1 parameters
`\beta_F = 10, q = 30, \beta_G = 50, \gamma = 10, \varphi = 1` (`0 < \beta_F < q < \beta_G`,
`0 < \gamma, \varphi`), the exact second-order Taylor coefficient
`\frac{1}{2}\overline{B}''(0)|_{g_0 = f_0 = 0}` (`hasDerivAt_deriv_burnBranchRoot_zero`) equals
`d2Zero = -243 / 16000`, whereas the printed expression replacing `(q + \gamma)` with
`(q + \varphi)` evaluates to `-189 / 16000 ≠ -243 / 16000`. -/
theorem d2_coeff_erratum :
    let βF : ℝ := 10
    let q : ℝ := 30
    let βG : ℝ := 50
    let γ : ℝ := 10
    let φ : ℝ := 1
    let paperD2Zero : ℝ :=
      q * φ * ((βF - βG) * (q + φ) + (q - βG) * φ) / (βG * (q + γ) ^ 3)
    0 < βF ∧ βF < q ∧ q < βG ∧ 0 < γ ∧ 0 < φ ∧
      HasDerivAt (burnBranchDerivBelow βF βG q γ φ) (2 * d2Zero βF βG q γ φ) 0 ∧
      HasDerivAt (deriv (burnBranchRoot βF βG q γ φ 0 0)) (2 * d2Zero βF βG q γ φ) 0 ∧
      d2Zero βF βG q γ φ = -243 / 16000 ∧
      paperD2Zero = -189 / 16000 ∧
      paperD2Zero ≠ d2Zero βF βG q γ φ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hasDerivAt_burnBranchDerivBelow_zero (by norm_num) (by norm_num),
    hasDerivAt_deriv_burnBranchRoot_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_, by norm_num, ?_⟩
  · rw [d2Zero_apply]; norm_num
  · rw [d2Zero_apply]; norm_num

/-- Counterexample to the lower linear-regime slope printed in Appendix D (`arXiv:2505.01149v1`,
line 826): solving `\mu = \varphi(1 - F) - (\varphi + \beta_F)(d_0 + d_1 F) - f_0` for `F`
(`lowerLinearRegime_forest_formula`) yields slope `-1 / (\varphi + (\varphi + \beta_F) d_1)`,
which at `βG = 50, q = 30, βF = 10, γ = 1, φ = 1` equals `-4805 / 4101`, whereas the printed
formula `(βG (q + γ)^2) / (βF (βF - βG) γ (q + γ) + q βF (βG - q) φ)` omits the minus sign and
`\varphi` terms, evaluating to `-4805 / 640 ≠ -4805 / 4101`. -/
theorem lowerLinearRegime_slope_erratum :
    let βF : ℝ := 10
    let q : ℝ := 30
    let βG : ℝ := 50
    let γ : ℝ := 1
    let φ : ℝ := 1
    let exactSlope : ℝ := -1 / (φ + (φ + βF) * d1Zero βF βG q γ φ)
    let paperSlope : ℝ :=
      (βG * (q + γ) ^ 2) / (βF * (βF - βG) * γ * (q + γ) + q * βF * (βG - q) * φ)
    0 < βF ∧ βF < q ∧ q < βG ∧ 0 < γ ∧ 0 < φ ∧
      exactSlope = -4805 / 4101 ∧
      paperSlope = -4805 / 640 ∧
      paperSlope ≠ exactSlope := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · rw [d1Zero_apply]; norm_num
  · rw [d1Zero_apply]; norm_num

/-- Counterexample to the elbow-point sign `F* = (q - βG) / (βG - βF)` printed in Appendix D
(`arXiv:2505.01149v1`, line 838): under the Table 2 timescale-separated parameters
`βG = 50000, q = 20000, βF = 25, γ = 500, φ = 1`, the printed value `(q - βG) / (βG - βF) =
-1200 / 1999` is strictly negative and `c₁` at `g₀ = 0` equals `60000 ≠ 0` there, whereas
`elbowForestF q βG βF = 1200 / 1999 ∈ (0, 1)` is the unique zero of `burnQuadC1 βF βG q γ φ 0`. -/
theorem elbowForestF_sign_erratum :
    let βF : ℝ := 25
    let q : ℝ := 20000
    let βG : ℝ := 50000
    let γ : ℝ := 500
    let φ : ℝ := 1
    let paperFStar : ℝ := (q - βG) / (βG - βF)
    0 < βF ∧ βF < q ∧ q < βG ∧ 0 < γ ∧ 0 < φ ∧
      paperFStar < 0 ∧
      burnQuadC1 βF βG q γ φ 0 paperFStar = 60000 ∧
      burnQuadC1 βF βG q γ φ 0 paperFStar ≠ 0 ∧
      elbowForestF q βG βF ∈ Ioo 0 1 ∧
      burnQuadC1 βF βG q γ φ 0 (elbowForestF q βG βF) = 0 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · rw [burnQuadC1_apply]; norm_num
  · rw [burnQuadC1_apply]; norm_num
  · rw [elbowForestF_apply, mem_Ioo]; norm_num
  · rw [(burnQuadC1_zero_limit_eq_zero_iff (by norm_num))]

/-- Formula printed in Appendix D (`arXiv:2505.01149v1`, line 844) for `\overline{B}'(F)` when
`F < F*` at `g₀ = f₀ = 0`, omitting the factor `F` in `q * βF * (γ + 2 * φ)`. -/
noncomputable def paperBurnBranchDerivBelow (βF βG q γ φ F : ℝ) : ℝ :=
  (-q ^ 2 * φ + q * βG * (-γ + φ - 2 * F * φ) + (βF - βG) * (γ + F * φ) ^ 2 +
    q * βF * (γ + 2 * φ)) / (βG * (q + γ + F * φ) ^ 2)

/-- Counterexample to `paperBurnBranchDerivBelow` (`arXiv:2505.01149v1`, line 844): under the
Table 2 parameters `βG = 50000, q = 20000, βF = 25, γ = 500, φ = 1` at `F = 1 / 2 < F*`, the
printed expression exceeds the true derivative `burnBranchDerivBelow` of `burnBranchRoot`
(`hasDerivAt_burnBranchRoot_zero_lt_elbow`) by `q βF φ (2 - 2 F) / (βG (q + γ + F φ)^2) > 0`. -/
theorem burnBranchDerivBelow_missing_F_erratum :
    let βF : ℝ := 25
    let q : ℝ := 20000
    let βG : ℝ := 50000
    let γ : ℝ := 500
    let φ : ℝ := 1
    let F : ℝ := 1 / 2
    0 < βF ∧ βF < q ∧ q < βG ∧ 0 < γ ∧ 0 < φ ∧
      F ∈ Ioo 0 (elbowForestF q βG βF) ∧
      HasDerivAt (burnBranchRoot βF βG q γ φ 0 0) (burnBranchDerivBelow βF βG q γ φ F) F ∧
      paperBurnBranchDerivBelow βF βG q γ φ F - burnBranchDerivBelow βF βG q γ φ F =
        q * βF * φ * (2 - 2 * F) / (βG * (q + γ + F * φ) ^ 2) ∧
      paperBurnBranchDerivBelow βF βG q γ φ F ≠ burnBranchDerivBelow βF βG q γ φ F := by
  dsimp only
  have hF_mem : (1 / 2 : ℝ) ∈ Ioo 0 (elbowForestF 20000 50000 25) := by
    rw [elbowForestF_apply, mem_Ioo]; norm_num
  have hd : HasDerivAt (burnBranchRoot 25 50000 20000 500 1 0 0)
      (burnBranchDerivBelow 25 50000 20000 500 1 (1 / 2)) (1 / 2) :=
    hasDerivAt_burnBranchRoot_zero_lt_elbow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hF_mem.2
  have hdiff :
      paperBurnBranchDerivBelow 25 50000 20000 500 1 (1 / 2) -
        burnBranchDerivBelow 25 50000 20000 500 1 (1 / 2) =
      20000 * 25 * 1 * (2 - 2 * (1 / 2)) / (50000 * (20000 + 500 + (1 / 2) * 1) ^ 2) := by
    rw [paperBurnBranchDerivBelow, burnBranchDerivBelow_apply]; ring
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hF_mem, hd, hdiff, ?_⟩
  intro heq
  have hzero :
      paperBurnBranchDerivBelow 25 50000 20000 500 1 (1 / 2) -
        burnBranchDerivBelow 25 50000 20000 500 1 (1 / 2) = 0 := sub_eq_zero.mpr heq
  rw [hdiff] at hzero
  norm_num at hzero

/-! ### 4. Section 2.1 Periodic Squared-Distance Prefactor and Branch Range -/

/-- Argument representative in `[0, 2π)` of `e^{i θ}`, given by `θ - 2π ⌊θ / (2π)⌋`, matching the
branch specification `"where the argument function has range [0, 2π)"` in Section 2.1
(`arXiv:2505.01149v1`, line 201). -/
noncomputable def paperArgZeroTwoPi (θ : ℝ) : ℝ :=
  Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi)

/-- Literal periodic squared-distance expression printed in Section 2.1 (`arXiv:2505.01149v1`,
lines 199-201) with prefactor `L / (2π)` and `[0, 2π)` argument representative. -/
noncomputable def paperPeriodicSqDist (L : ℝ) (r s : ℝ × ℝ) : ℝ :=
  (L / (2 * Real.pi)) *
    (paperArgZeroTwoPi (2 * Real.pi * (r.1 - s.1) / L) ^ 2 +
      paperArgZeroTwoPi (2 * Real.pi * (r.2 - s.2) / L) ^ 2)

/-- `paperArgZeroTwoPi θ` always lies in `[0, 2π)` and defines the same point on the unit circle
(`cos`, `sin`) as `θ`. -/
theorem paperArgZeroTwoPi_mem_Ico_and_trig (θ : ℝ) :
    paperArgZeroTwoPi θ ∈ Ico 0 (2 * Real.pi) ∧
      Real.cos (paperArgZeroTwoPi θ) = Real.cos θ ∧
      Real.sin (paperArgZeroTwoPi θ) = Real.sin θ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [paperArgZeroTwoPi, mem_Ico]
  have h1 : Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi) < 2 * Real.pi := by
    calc Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi)
        < 1 * (2 * Real.pi) := mul_lt_mul_of_pos_right (Int.fract_lt_one _) h2pi
      _ = 2 * Real.pi := one_mul _
  have hshift : Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi) =
      θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    rw [Int.fract, sub_mul, div_mul_cancel₀ _ h2pi.ne']
  refine ⟨⟨mul_nonneg (Int.fract_nonneg _) h2pi.le, h1⟩, ?_, ?_⟩
  · rw [hshift, Real.cos_sub_int_mul_two_pi]
  · rw [hshift, Real.sin_sub_int_mul_two_pi]

/-- Symmetry failure of the `[0, 2π)` branch in `paperPeriodicSqDist` (`arXiv:2505.01149v1`,
lines 199-201): for any `L > 0`, taking `r = (L / 4, 0)` and `s = (0, 0)` in `[0, L] × [0, L]`
gives `paperPeriodicSqDist L r s = L * π / 8`, whereas reversing the points gives
`paperPeriodicSqDist L s r = 9 * L * π / 8 ≠ paperPeriodicSqDist L r s`. -/
theorem paperPeriodicSqDist_not_symm {L : ℝ} (hL : 0 < L) :
    let r : ℝ × ℝ := (L / 4, 0)
    let s : ℝ × ℝ := (0, 0)
    r.1 ∈ Icc 0 L ∧ r.2 ∈ Icc 0 L ∧ s.1 ∈ Icc 0 L ∧ s.2 ∈ Icc 0 L ∧
      paperPeriodicSqDist L r s = L * Real.pi / 8 ∧
      paperPeriodicSqDist L s r = 9 * L * Real.pi / 8 ∧
      paperPeriodicSqDist L r s ≠ paperPeriodicSqDist L s r := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have harg0 : paperArgZeroTwoPi 0 = 0 := by simp [paperArgZeroTwoPi]
  have harg_q : paperArgZeroTwoPi (2 * Real.pi * (L / 4 - 0) / L) = Real.pi / 2 := by
    rw [paperArgZeroTwoPi,
      show 2 * Real.pi * (L / 4 - 0) / L / (2 * Real.pi) = (1 / 4 : ℝ) by
        field_simp [hL.ne', h2pi_ne]; ring,
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    ring
  have harg_nq : paperArgZeroTwoPi (2 * Real.pi * (0 - L / 4) / L) = 3 * Real.pi / 2 := by
    rw [paperArgZeroTwoPi,
      show 2 * Real.pi * (0 - L / 4) / L / (2 * Real.pi) = (-1 / 4 : ℝ) by
        field_simp [hL.ne', h2pi_ne]; ring,
      show (-1 / 4 : ℝ) = (3 / 4 : ℝ) - 1 by norm_num, Int.fract_sub_one,
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    ring
  have h0_zero : 2 * Real.pi * ((0 : ℝ) - 0) / L = 0 := by ring
  have hrs : paperPeriodicSqDist L (L / 4, 0) (0, 0) = L * Real.pi / 8 := by
    rw [paperPeriodicSqDist, harg_q, h0_zero, harg0]; field_simp [h2pi_ne]; ring
  have hsr : paperPeriodicSqDist L (0, 0) (L / 4, 0) = 9 * L * Real.pi / 8 := by
    rw [paperPeriodicSqDist, harg_nq, h0_zero, harg0]; field_simp [h2pi_ne]; ring
  refine ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩,
    hrs, hsr, ?_⟩
  rw [hrs, hsr]
  intro heq
  have : 8 * (L * Real.pi / 8) = 8 * (9 * L * Real.pi / 8) := congrArg (8 * ·) heq
  nlinarith [mul_pos hL hpi]

/-- Prefactor and quadratic-scaling failure of `paperPeriodicSqDist` (`arXiv:2505.01149v1`,
line 199): even in the displacement direction `r.1 ≥ s.1` where the `[0, 2π)` branch needs no
wrap, at `L = 4 * π > 0` with `r = (1, 0), s = (0, 0)`, the true torus squared distance
`periodicSqDist L ((1, 0) : TorusSquare L) (0, 0)` equals `1`, whereas `paperPeriodicSqDist L r s`
equals `1 / 2 ≠ 1` because `L / (2π) = 2` replaces `(L / (2π))^2 = 4`; moreover, scaling both `L`
and the coordinates `(r, s)` by `2` multiplies `paperPeriodicSqDist` by `2` instead of `2^2 = 4`.
-/
theorem paperPeriodicSqDist_ne_periodicSqDist_and_scaling_failure :
    let L : ℝ := 4 * Real.pi
    let r : ℝ × ℝ := (1, 0)
    let s : ℝ × ℝ := (0, 0)
    0 < L ∧ r.1 ∈ Icc 0 L ∧ s.1 ∈ Icc 0 L ∧
      periodicSqDist L ((r.1 : AddCircle L), (r.2 : AddCircle L))
        ((s.1 : AddCircle L), (s.2 : AddCircle L)) = 1 ∧
      paperPeriodicSqDist L r s = 1 / 2 ∧
      paperPeriodicSqDist L r s ≠
        periodicSqDist L ((r.1 : AddCircle L), (r.2 : AddCircle L))
          ((s.1 : AddCircle L), (s.2 : AddCircle L)) ∧
      paperPeriodicSqDist (2 * L) (2 * r.1, 2 * r.2) (2 * s.1, 2 * s.2) =
        2 * paperPeriodicSqDist L r s ∧
      paperPeriodicSqDist (2 * L) (2 * r.1, 2 * r.2) (2 * s.1, 2 * s.2) ≠
        2 ^ 2 * paperPeriodicSqDist L r s := by
  dsimp only
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hL : 0 < 4 * Real.pi := by linarith
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hdist1 :
      dist ((1 : ℝ) : AddCircle (4 * Real.pi)) ((0 : ℝ) : AddCircle (4 * Real.pi)) = 1 := by
    rw [dist_eq_norm, QuotientAddGroup.mk_zero, sub_zero,
      (AddCircle.norm_coe_eq_abs_iff (4 * Real.pi) hL.ne').mpr]
    · norm_num
    · rw [abs_one, abs_of_pos hL]; linarith
  have htorus :
      periodicSqDist (4 * Real.pi)
        (((1 : ℝ) : AddCircle (4 * Real.pi)), ((0 : ℝ) : AddCircle (4 * Real.pi)))
        (((0 : ℝ) : AddCircle (4 * Real.pi)), ((0 : ℝ) : AddCircle (4 * Real.pi))) = 1 := by
    rw [periodicSqDist_def, hdist1, dist_self]; norm_num
  have harg_1 :
      paperArgZeroTwoPi (2 * Real.pi * ((1 : ℝ) - 0) / (4 * Real.pi)) = 1 / 2 := by
    rw [paperArgZeroTwoPi,
      show 2 * Real.pi * ((1 : ℝ) - 0) / (4 * Real.pi) / (2 * Real.pi) = 1 / (4 * Real.pi) by
        field_simp [h2pi_ne]; ring,
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hL).mpr (by linarith)⟩]
    field_simp [h2pi_ne]; norm_num
  have harg_2 :
      paperArgZeroTwoPi (2 * Real.pi * (2 * (1 : ℝ) - 2 * 0) / (2 * (4 * Real.pi))) = 1 / 2 := by
    rw [show 2 * Real.pi * (2 * (1 : ℝ) - 2 * 0) / (2 * (4 * Real.pi)) =
      2 * Real.pi * ((1 : ℝ) - 0) / (4 * Real.pi) by field_simp [h2pi_ne], harg_1]
  have harg0_1 : paperArgZeroTwoPi (2 * Real.pi * ((0 : ℝ) - 0) / (4 * Real.pi)) = 0 := by
    rw [show 2 * Real.pi * ((0 : ℝ) - 0) / (4 * Real.pi) = 0 by ring]; simp [paperArgZeroTwoPi]
  have harg0_2 :
      paperArgZeroTwoPi (2 * Real.pi * (2 * (0 : ℝ) - 2 * 0) / (2 * (4 * Real.pi))) = 0 := by
    rw [show 2 * Real.pi * (2 * (0 : ℝ) - 2 * 0) / (2 * (4 * Real.pi)) = 0 by ring]
    simp [paperArgZeroTwoPi]
  have hpaper1 : paperPeriodicSqDist (4 * Real.pi) (1, 0) (0, 0) = 1 / 2 := by
    rw [paperPeriodicSqDist, harg_1, harg0_1]; field_simp [h2pi_ne]; ring
  have hpaper2 :
      paperPeriodicSqDist (2 * (4 * Real.pi)) (2 * 1, 2 * 0) (2 * 0, 2 * 0) = 1 := by
    rw [paperPeriodicSqDist, harg_2, harg0_2]; field_simp [h2pi_ne]; ring
  refine ⟨hL, ⟨by norm_num, by linarith⟩, ⟨le_rfl, hL.le⟩, htorus, hpaper1, ?_, ?_, ?_⟩
  · rw [hpaper1, htorus]; norm_num
  · rw [hpaper2, hpaper1]; norm_num
  · rw [hpaper2, hpaper1]; norm_num

end Papers.arxiv_2505_01149
