module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Downing, Jesper Lykke Jacobsen,
   Rongvoram Nivesvivat, Sylvain Ribault, Hubert Saleur, "Reflecting boundary conditions in
   critical loop models", arXiv:2512.10400 (v3), https://arxiv.org/abs/2512.10400. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_10400/README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Papers.arxiv_2512_10400.BulkStructure

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Disc One-Point Functions and Discrete Boundary Criterion

This module formalizes the position-dependent and momentum-space disc one-point functions,
boundary cosmological constants, shift equations, Fourier-series general solution, dual-shift
collapse, degenerate one-point recurrence, discrete boundary criterion, and Liouville ZZ/FZZT
specializations from Sections 2.1, 2.3 (`sec:bndry fields`), and 3.3 (`sec:dopf`) of
*Reflecting boundary conditions in critical loop models*
(`diag_bdy.tex`, `arXiv:2512.10400v3`), under standard Lean
axioms.

## Main declarations

* Disc one-point functions & boundary cosmological constants: `discOnePoint`, `discOnePointPos`,
  `bdyCosmoConst`, `bdyCosmoConstDual`, `discOnePointZZ`, `bdyCosmoConstZZ`, `discOnePointFZZT`,
  together with position-dependence (`discOnePointPos_eq_norm_sub_conj`,
  `discOnePointPos_at_half_I`), parity, continuity, and `β ↔ β⁻¹` duality lemmas.
* Shift equations & Fourier-series solution: `discOnePoint_shift_beta_inv`,
  `discOnePoint_shift_beta`, `bdyCosmoConst_add_int_mul_beta`, `bdyCosmoConst_eq_iff`,
  `seriesSol`, `seriesSol_odd`, and `seriesSol_shift_beta_inv`.
* Dual-shift collapse: `complex_exp_linearIndependent`, `complex_sin_linearIndependent`,
  `bdyCosmoConstDual_add_int_mul_beta_eq_iff`, `bdyCosmoConstDual_add_int_mul_beta_ne`,
  `dualShift_collapse`, and `dualShift_collapse_of_nonResonant`.
* Degenerate one-point recurrence: `degenerateOnePoint_recurrence_eq` and
  `degenerateOnePoint_recurrence_div`.
* Discrete boundary criterion & Liouville checks: `discOnePoint_kac_one_two_eq`,
  `discreteCriterion_eq_iff_sin`, `discreteCriterion_iff`, `discreteCriterion_pos_nat`,
  `discOnePoint_kac_one_s_eq_degenerate`, `discOnePointZZ_shift_beta_inv`,
  `discOnePointZZ_criterion`, `discOnePointZZ_criterion_div`, `discOnePointFZZT_shift_beta_inv`,
  `discOnePointFZZT_kac_one_two_eq`, `discOnePointFZZT_criterion`,
  `discOnePointFZZT_shift_beta`, `discOnePointFZZT_kac_two_one_eq`,
  `discOnePointFZZT_dual_criterion`, `discOnePointFZZT_no_common_criterion`,
  `bdyCosmoConst_kac_eq_ZZ`, `bdyCosmoConst_kac_neg_eq_ZZ`, and
  `discOnePointFZZT_sub_eq_two_mul_discOnePointZZ`.

## Source correspondence

* Section 2.1 (`diag_bdy.tex`, lines 397–408): reflecting vs. sticky boundary conditions and
  position-dependent disc one-point function `\eqref{sol}` (`discOnePointPos`, `discOnePoint`).
* Section 2.3 (`sec:bndry fields`, `diag_bdy.tex`, lines 483–508): continuous vs. discrete
  reflecting boundary conditions (`σ ≠ P_{(0,S)}` vs. `σ = P_{(0,S)}`,
  `\eqref{tab:bndry fields}`).
* Section 3.3 (`sec:dopf`, `diag_bdy.tex`, lines 900–973): first shift equation `\eqref{mvsv}`,
  Fourier-series solution `\eqref{sisz}`, second shift equation (`diag_bdy.tex:922`) and
  collapse to `\eqref{sol}` (`diag_bdy.tex:935`), degenerate ratio `\eqref{mvv}` and recurrence
  (`diag_bdy.tex:946–950`), discrete boundary criterion `\eqref{ass}`, Liouville ZZ `\eqref{zz}`
  and FZZT `\eqref{fzzt}` checks, and ZZ as linear combination of two FZZT boundaries
  (`diag_bdy.tex:972`).

## Formalization notes

* The dual-shift collapse theorems (`dualShift_collapse`, `dualShift_collapse_of_nonResonant`)
  are proved for finite-support Fourier combinations (`s : Finset ℤ`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_10400

open Filter
open scoped Real Topology

/-! ### Disc 1-point functions and boundary cosmological constants -/

/-- Disc one-point function `⟨V_P⟩_σ = sin(4πσP)` for diagonal fields. -/
def discOnePoint (σ P : ℂ) : ℂ :=
  Complex.sin (4 * ↑π * σ * P)

/-- Defining equation for `discOnePoint`. -/
theorem discOnePoint_def :
    discOnePoint = fun σ P : ℂ ↦ Complex.sin (4 * ↑π * σ * P) := by
  rfl

/-- Evaluation formula for `discOnePoint`. -/
@[simp]
theorem discOnePoint_apply (σ P : ℂ) :
    discOnePoint σ P = Complex.sin (4 * ↑π * σ * P) := by
  rfl

/-- Boundary cosmological constant `μ_σ = 2 cos(2πβ⁻¹σ)`. -/
def bdyCosmoConst (β σ : ℂ) : ℂ :=
  2 * Complex.cos (2 * ↑π * β⁻¹ * σ)

/-- Defining equation for `bdyCosmoConst`. -/
theorem bdyCosmoConst_def :
    bdyCosmoConst = fun β σ : ℂ ↦ 2 * Complex.cos (2 * ↑π * β⁻¹ * σ) := by
  rfl

/-- Evaluation formula for `bdyCosmoConst`. -/
@[simp]
theorem bdyCosmoConst_apply (β σ : ℂ) :
    bdyCosmoConst β σ = 2 * Complex.cos (2 * ↑π * β⁻¹ * σ) := by
  rfl

/-- Dual boundary cosmological constant `\bar{μ}_σ = 2 cos(2πβσ)`. -/
def bdyCosmoConstDual (β σ : ℂ) : ℂ :=
  2 * Complex.cos (2 * ↑π * β * σ)

/-- Defining equation for `bdyCosmoConstDual`. -/
theorem bdyCosmoConstDual_def :
    bdyCosmoConstDual = fun β σ : ℂ ↦ 2 * Complex.cos (2 * ↑π * β * σ) := by
  rfl

/-- Evaluation formula for `bdyCosmoConstDual`. -/
@[simp]
theorem bdyCosmoConstDual_apply (β σ : ℂ) :
    bdyCosmoConstDual β σ = 2 * Complex.cos (2 * ↑π * β * σ) := by
  rfl

/-- Zamolodchikov–Zamolodchikov (ZZ) disc one-point function
`⟨V_P⟩_{(m,n)} = sin(2πβmP) sin(2πβ⁻¹nP)`. -/
def discOnePointZZ (β : ℂ) (m n : ℕ) (P : ℂ) : ℂ :=
  Complex.sin (2 * ↑π * β * m * P) * Complex.sin (2 * ↑π * β⁻¹ * n * P)

/-- Defining equation for `discOnePointZZ`. -/
theorem discOnePointZZ_def :
    discOnePointZZ = fun (β : ℂ) (m n : ℕ) (P : ℂ) ↦
      Complex.sin (2 * ↑π * β * m * P) * Complex.sin (2 * ↑π * β⁻¹ * n * P) := by
  rfl

/-- Evaluation formula for `discOnePointZZ`. -/
@[simp]
theorem discOnePointZZ_apply (β : ℂ) (m n : ℕ) (P : ℂ) :
    discOnePointZZ β m n P =
      Complex.sin (2 * ↑π * β * m * P) * Complex.sin (2 * ↑π * β⁻¹ * n * P) := by
  rfl

/-- ZZ boundary cosmological constant `μ_{(m,n)} = 2(-1)^m cos(πβ⁻²n)`. -/
def bdyCosmoConstZZ (β : ℂ) (m n : ℕ) : ℂ :=
  2 * (-1 : ℂ) ^ m * Complex.cos (↑π * (β ^ 2)⁻¹ * n)

/-- Defining equation for `bdyCosmoConstZZ`. -/
theorem bdyCosmoConstZZ_def :
    bdyCosmoConstZZ = fun (β : ℂ) (m n : ℕ) ↦
      2 * (-1 : ℂ) ^ m * Complex.cos (↑π * (β ^ 2)⁻¹ * n) := by
  rfl

/-- Evaluation formula for `bdyCosmoConstZZ`. -/
@[simp]
theorem bdyCosmoConstZZ_apply (β : ℂ) (m n : ℕ) :
    bdyCosmoConstZZ β m n = 2 * (-1 : ℂ) ^ m * Complex.cos (↑π * (β ^ 2)⁻¹ * n) := by
  rfl

/-- Fateev–Zamolodchikov–Zamolodchikov–Teschner (FZZT) disc one-point function
`⟨V_P⟩_σ = cos(4πσP)`. -/
def discOnePointFZZT (σ P : ℂ) : ℂ :=
  Complex.cos (4 * ↑π * σ * P)

/-- Defining equation for `discOnePointFZZT`. -/
theorem discOnePointFZZT_def :
    discOnePointFZZT = fun σ P : ℂ ↦ Complex.cos (4 * ↑π * σ * P) := by
  rfl

/-- Evaluation formula for `discOnePointFZZT`. -/
@[simp]
theorem discOnePointFZZT_apply (σ P : ℂ) :
    discOnePointFZZT σ P = Complex.cos (4 * ↑π * σ * P) := by
  rfl

/-- Disc one-point function `⟨V_P⟩_σ` is odd in the bulk momentum `P`. -/
theorem discOnePoint_odd (σ P : ℂ) :
    discOnePoint σ (-P) = -discOnePoint σ P := by
  simp only [discOnePoint_apply, mul_neg, Complex.sin_neg]

/-- Disc one-point function `⟨V_P⟩_σ` is odd in the boundary parameter `σ`. -/
theorem discOnePoint_neg_left (σ P : ℂ) :
    discOnePoint (-σ) P = -discOnePoint σ P := by
  simp only [discOnePoint_apply, mul_neg, neg_mul, Complex.sin_neg]

/-- Disc one-point function vanishes at `σ = 0`. -/
theorem discOnePoint_zero_left (P : ℂ) : discOnePoint 0 P = 0 := by
  simp only [discOnePoint_apply, mul_zero, zero_mul, Complex.sin_zero]

/-- Disc one-point function vanishes at `P = 0`. -/
theorem discOnePoint_zero_right (σ : ℂ) : discOnePoint σ 0 = 0 := by
  simp only [discOnePoint_apply, mul_zero, Complex.sin_zero]

/-- Disc one-point function `⟨V_P⟩_σ` is continuous in `P`. -/
theorem continuous_discOnePoint (σ : ℂ) : Continuous (discOnePoint σ) := by
  change Continuous fun P : ℂ ↦ Complex.sin (4 * ↑π * σ * P)
  exact Complex.continuous_sin.comp (continuous_const.mul continuous_id)

/-- Continuity limit `lim_{P → P₀} ⟨V_P⟩_σ = ⟨V_{P₀}⟩_σ`. -/
theorem tendsto_discOnePoint (σ P₀ : ℂ) :
    Tendsto (discOnePoint σ) (𝓝 P₀) (𝓝 (discOnePoint σ P₀)) :=
  (continuous_discOnePoint σ).continuousAt.tendsto

/-- Boundary cosmological constant `μ_σ` is invariant under `σ ↦ -σ`. -/
theorem bdyCosmoConst_neg (β σ : ℂ) : bdyCosmoConst β (-σ) = bdyCosmoConst β σ := by
  simp only [bdyCosmoConst_apply, mul_neg, Complex.cos_neg]

/-- Dual boundary cosmological constant `\bar{μ}_σ` is invariant under `σ ↦ -σ`. -/
theorem bdyCosmoConstDual_neg (β σ : ℂ) :
    bdyCosmoConstDual β (-σ) = bdyCosmoConstDual β σ := by
  simp only [bdyCosmoConstDual_apply, mul_neg, Complex.cos_neg]

/-- Duality relating `\bar{μ}_σ(β)` and `μ_σ(β⁻¹)`. -/
theorem bdyCosmoConstDual_eq_bdyCosmoConst_inv (β σ : ℂ) :
    bdyCosmoConstDual β σ = bdyCosmoConst β⁻¹ σ := by
  simp only [bdyCosmoConstDual_apply, bdyCosmoConst_apply, inv_inv]

/-- ZZ disc one-point function is even in `P`. -/
theorem discOnePointZZ_even (β : ℂ) (m n : ℕ) (P : ℂ) :
    discOnePointZZ β m n (-P) = discOnePointZZ β m n P := by
  simp only [discOnePointZZ_apply, mul_neg, Complex.sin_neg, neg_mul, neg_neg]

/-- FZZT disc one-point function is even in `P`. -/
theorem discOnePointFZZT_even (σ P : ℂ) :
    discOnePointFZZT σ (-P) = discOnePointFZZT σ P := by
  simp only [discOnePointFZZT_apply, mul_neg, Complex.cos_neg]

/-- Position-dependent disc one-point function on the upper half-plane (`\eqref{sol}`,
`diag_bdy.tex:405`): `⟨V_P(z, \bar z)⟩_σ = ⟨V_P⟩_σ / |z - \bar z|^{2Δ(P)}`. -/
def discOnePointPos (β σ P : ℂ) (z : UpperHalfPlane) : ℂ :=
  discOnePoint σ P / ((2 * z.im : ℝ) : ℂ) ^ (2 * conformalDimBeta β P)

/-- Defining equation for `discOnePointPos`. -/
theorem discOnePointPos_def :
    discOnePointPos = fun (β σ P : ℂ) (z : UpperHalfPlane) ↦
      discOnePoint σ P / ((2 * z.im : ℝ) : ℂ) ^ (2 * conformalDimBeta β P) := by
  rfl

/-- Evaluation formula for `discOnePointPos`. -/
@[simp]
theorem discOnePointPos_apply (β σ P : ℂ) (z : UpperHalfPlane) :
    discOnePointPos β σ P z =
      discOnePoint σ P / ((2 * z.im : ℝ) : ℂ) ^ (2 * conformalDimBeta β P) := by
  rfl

/-- Equivalence of `discOnePointPos` with the `\eqref{sol}` denominator `|z - \bar z|`. -/
theorem discOnePointPos_eq_norm_sub_conj (β σ P : ℂ) (z : UpperHalfPlane) :
    discOnePointPos β σ P z =
      discOnePoint σ P /
        (‖(z : ℂ) - starRingEnd ℂ (z : ℂ)‖ : ℂ) ^ (2 * conformalDimBeta β P) := by
  have hnorm : ((2 * z.im : ℝ) : ℂ) = (‖(z : ℂ) - starRingEnd ℂ (z : ℂ)‖ : ℂ) := by
    have h2im : 0 ≤ 2 * z.im := by linarith [z.im_pos]
    rw [Complex.sub_conj (z : ℂ), UpperHalfPlane.coe_im, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg h2im]
  rw [discOnePointPos_apply, hnorm]

/-- Position-dependent disc one-point function is odd in the bulk momentum `P`. -/
theorem discOnePointPos_odd (β σ P : ℂ) (z : UpperHalfPlane) :
    discOnePointPos β σ (-P) z = -discOnePointPos β σ P z := by
  simp only [discOnePointPos_apply, discOnePoint_odd, conformalDimBeta_neg, neg_div]

/-- Position-dependent disc one-point function is odd in the boundary parameter `σ`. -/
theorem discOnePointPos_neg_left (β σ P : ℂ) (z : UpperHalfPlane) :
    discOnePointPos β (-σ) P z = -discOnePointPos β σ P z := by
  simp only [discOnePointPos_apply, discOnePoint_neg_left, neg_div]

/-- Position-dependent disc one-point function is invariant under `β ↦ β⁻¹`. -/
theorem discOnePointPos_inv (β σ P : ℂ) (z : UpperHalfPlane) :
    discOnePointPos β⁻¹ σ P z = discOnePointPos β σ P z := by
  simp only [discOnePointPos_apply, conformalDimBeta_inv]

/-- At `Im(z) = 1 / 2`, `discOnePointPos` reduces to `discOnePoint σ P` (`\eqref{sol}`). -/
theorem discOnePointPos_at_half_I (β σ P : ℂ) {z : UpperHalfPlane} (hz : z.im = 1 / 2) :
    discOnePointPos β σ P z = discOnePoint σ P := by
  rw [discOnePointPos_apply, hz]
  norm_num [Complex.one_cpow]

/-! ### Shift equations and Fourier-series solution -/

/-- First shift equation `μ_σ ⟨V_P⟩_σ = ⟨V_{P + (2β)⁻¹}⟩_σ + ⟨V_{P - (2β)⁻¹}⟩_σ` for `β ≠ 0`. -/
theorem discOnePoint_shift_beta_inv {β : ℂ} (hβ : β ≠ 0) (σ P : ℂ) :
    bdyCosmoConst β σ * discOnePoint σ P =
      discOnePoint σ (P + (2 * β)⁻¹) + discOnePoint σ (P - (2 * β)⁻¹) := by
  have hplus : 4 * ↑π * σ * (P + (2 * β)⁻¹) = 4 * ↑π * σ * P + 2 * ↑π * β⁻¹ * σ := by
    field_simp [hβ]; ring
  have hminus : 4 * ↑π * σ * (P - (2 * β)⁻¹) = 4 * ↑π * σ * P - 2 * ↑π * β⁻¹ * σ := by
    field_simp [hβ]; ring
  rw [bdyCosmoConst_apply, discOnePoint_apply, discOnePoint_apply, discOnePoint_apply,
    hplus, hminus, Complex.sin_add, Complex.sin_sub]
  ring

/-- Second shift equation `\bar{μ}_σ ⟨V_P⟩_σ = ⟨V_{P + β/2}⟩_σ + ⟨V_{P - β/2}⟩_σ`. -/
theorem discOnePoint_shift_beta (β σ P : ℂ) :
    bdyCosmoConstDual β σ * discOnePoint σ P =
      discOnePoint σ (P + β / 2) + discOnePoint σ (P - β / 2) := by
  have hplus : 4 * ↑π * σ * (P + β / 2) = 4 * ↑π * σ * P + 2 * ↑π * β * σ := by ring
  have hminus : 4 * ↑π * σ * (P - β / 2) = 4 * ↑π * σ * P - 2 * ↑π * β * σ := by ring
  rw [bdyCosmoConstDual_apply, discOnePoint_apply, discOnePoint_apply, discOnePoint_apply,
    hplus, hminus, Complex.sin_add, Complex.sin_sub]
  ring

/-- Periodicity `μ_{σ₀ + kβ} = μ_{σ₀}` for `k ∈ ℤ` when `β ≠ 0`. -/
theorem bdyCosmoConst_add_int_mul_beta {β : ℂ} (hβ : β ≠ 0) (σ₀ : ℂ) (k : ℤ) :
    bdyCosmoConst β (σ₀ + k * β) = bdyCosmoConst β σ₀ := by
  have harg : 2 * ↑π * β⁻¹ * (σ₀ + k * β) = 2 * ↑π * β⁻¹ * σ₀ + k * (2 * ↑π) := by
    field_simp [hβ]
  rw [bdyCosmoConst_apply, bdyCosmoConst_apply, harg, Complex.cos_add_int_mul_two_pi]

/-- Characterization of equal boundary cosmological constants `μ_σ = μ_{σ₀}` for `β ≠ 0`. -/
theorem bdyCosmoConst_eq_iff {β : ℂ} (hβ : β ≠ 0) (σ σ₀ : ℂ) :
    bdyCosmoConst β σ = bdyCosmoConst β σ₀ ↔ ∃ k : ℤ, σ = σ₀ + k * β ∨ σ = -σ₀ + k * β := by
  simp only [bdyCosmoConst_apply]
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hcoeff : 2 * ↑π * β⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero htwo (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (inv_ne_zero hβ)
  rw [mul_right_inj' htwo, eq_comm, Complex.cos_eq_cos_iff]
  constructor
  · rintro ⟨k, hk | hk⟩
    · refine ⟨k, Or.inl (mul_left_cancel₀ hcoeff ?_)⟩
      rw [hk]; field_simp [hβ]; ring
    · refine ⟨k, Or.inr (mul_left_cancel₀ hcoeff ?_)⟩
      rw [hk]; field_simp [hβ]; ring
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨k, Or.inl (by field_simp [hβ]; ring)⟩
    · exact ⟨k, Or.inr (by field_simp [hβ]; ring)⟩

/-- General Fourier-series solution `\sum_{k ∈ ℤ} c_k sin(4π(σ₀ + kβ)P)` to the first shift
equation and parity constraint. -/
def seriesSol (β σ₀ : ℂ) (c : ℤ → ℂ) (P : ℂ) : ℂ :=
  ∑' k : ℤ, c k * discOnePoint (σ₀ + k * β) P

/-- Defining equation for `seriesSol`. -/
theorem seriesSol_def :
    seriesSol = fun (β σ₀ : ℂ) (c : ℤ → ℂ) (P : ℂ) ↦
      ∑' k : ℤ, c k * discOnePoint (σ₀ + k * β) P := by
  rfl

/-- Evaluation formula for `seriesSol`. -/
@[simp]
theorem seriesSol_apply (β σ₀ : ℂ) (c : ℤ → ℂ) (P : ℂ) :
    seriesSol β σ₀ c P = ∑' k : ℤ, c k * discOnePoint (σ₀ + k * β) P := by
  rfl

/-- Summability of `seriesSol` at `P` implies summability at `-P`. -/
theorem seriesSol_summable_neg {β σ₀ : ℂ} {c : ℤ → ℂ} {P : ℂ}
    (hP : Summable fun k : ℤ ↦ c k * discOnePoint (σ₀ + k * β) P) :
    Summable fun k : ℤ ↦ c k * discOnePoint (σ₀ + k * β) (-P) := by
  simpa only [discOnePoint_odd, mul_neg] using hP.neg

/-- The general Fourier-series solution `seriesSol` is odd in `P`. -/
theorem seriesSol_odd (β σ₀ : ℂ) (c : ℤ → ℂ) (P : ℂ) :
    seriesSol β σ₀ c (-P) = -seriesSol β σ₀ c P := by
  simp only [seriesSol_apply, discOnePoint_odd, mul_neg, tsum_neg]

/-- Summability of the shifted series at `P ± (2β)⁻¹` implies summability at `P` whenever
`μ_{σ₀} ≠ 0`. -/
theorem seriesSol_summable_of_shift {β : ℂ} (hβ : β ≠ 0) {σ₀ : ℂ}
    (hμ : bdyCosmoConst β σ₀ ≠ 0) {c : ℤ → ℂ} {P : ℂ}
    (hplus : Summable fun k : ℤ ↦ c k * discOnePoint (σ₀ + k * β) (P + (2 * β)⁻¹))
    (hminus : Summable fun k : ℤ ↦ c k * discOnePoint (σ₀ + k * β) (P - (2 * β)⁻¹)) :
    Summable fun k : ℤ ↦ c k * discOnePoint (σ₀ + k * β) P := by
  have hsum := hplus.add hminus
  have hterm :
      (fun k : ℤ ↦
          c k * discOnePoint (σ₀ + k * β) (P + (2 * β)⁻¹) +
            c k * discOnePoint (σ₀ + k * β) (P - (2 * β)⁻¹)) =
        fun k : ℤ ↦ bdyCosmoConst β σ₀ * (c k * discOnePoint (σ₀ + k * β) P) := by
    ext k
    rw [← mul_add, ← discOnePoint_shift_beta_inv hβ, bdyCosmoConst_add_int_mul_beta hβ]
    ring
  rw [hterm] at hsum
  simpa only [inv_mul_cancel_left₀ hμ] using hsum.mul_left (bdyCosmoConst β σ₀)⁻¹

/-- The general Fourier-series solution `seriesSol` satisfies the first shift equation with
cosmological constant `μ_{σ₀}` under summability at the shifted arguments. -/
theorem seriesSol_shift_beta_inv {β : ℂ} (hβ : β ≠ 0) (σ₀ : ℂ) (c : ℤ → ℂ) (P : ℂ)
    (hplus : Summable fun k : ℤ ↦ c k * discOnePoint (σ₀ + k * β) (P + (2 * β)⁻¹))
    (hminus : Summable fun k : ℤ ↦ c k * discOnePoint (σ₀ + k * β) (P - (2 * β)⁻¹)) :
    bdyCosmoConst β σ₀ * seriesSol β σ₀ c P =
      seriesSol β σ₀ c (P + (2 * β)⁻¹) + seriesSol β σ₀ c (P - (2 * β)⁻¹) := by
  simp only [seriesSol_apply]
  rw [← tsum_mul_left, ← hplus.tsum_add hminus]
  refine tsum_congr fun k ↦ ?_
  rw [← mul_add, ← discOnePoint_shift_beta_inv hβ, bdyCosmoConst_add_int_mul_beta hβ]
  ring

/-! ### Dual-shift collapse (`diag_bdy.tex:922` → `\eqref{sol}`) -/

/-- Linear independence of complex exponentials `P ↦ exp(ω_i P)` for distinct frequencies `ω_i`. -/
theorem complex_exp_linearIndependent {ι : Type*} (s : Finset ι) (ω : ι → ℂ) (a : ι → ℂ)
    (hinj : Set.InjOn ω s)
    (hzero : ∀ P : ℂ, ∑ i ∈ s, a i * Complex.exp (ω i * P) = 0) :
    ∀ i ∈ s, a i = 0 := by
  let M : ℝ := ∑ p ∈ s ×ˢ s, ‖ω p.1 - ω p.2‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let t : ℝ := Real.pi / (M + 1)
  have ht_pos : 0 < t := div_pos Real.pi_pos (by linarith)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  let e : Fin s.card ≃ s := s.equivFin.symm
  let v : Fin s.card → ℂ := fun j ↦ Complex.exp (ω (e j) * (t : ℂ))
  have hv_inj : Function.Injective v := by
    intro j₁ j₂ hv
    by_contra hj
    have hene : (e j₁ : ι) ≠ (e j₂ : ι) := fun h ↦ hj (e.injective (Subtype.ext h))
    have hω_ne : ω (e j₁) ≠ ω (e j₂) := fun h ↦ hene (hinj (e j₁).2 (e j₂).2 h)
    have hsub_ne : (ω (e j₁) - ω (e j₂)) * (t : ℂ) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hω_ne) ht_ne
    have hv' : Complex.exp (ω (e j₁) * (t : ℂ)) = Complex.exp (ω (e j₂) * (t : ℂ)) := hv
    have hexp_eq : Complex.exp ((ω (e j₁) - ω (e j₂)) * (t : ℂ)) = 1 := by
      rw [sub_mul, Complex.exp_sub, hv', div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul] at hn
      exact hsub_ne hn
    have hbound : ‖ω (e j₁) - ω (e j₂)‖ ≤ M :=
      Finset.single_le_sum (f := fun p : ι × ι ↦ ‖ω p.1 - ω p.2‖)
        (fun p _ ↦ norm_nonneg _)
        (a := ((e j₁ : ι), (e j₂ : ι))) (Finset.mem_product.mpr ⟨(e j₁).2, (e j₂).2⟩)
    have hnorm_lt : ‖(ω (e j₁) - ω (e j₂)) * (t : ℂ)‖ < 2 * Real.pi := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      calc
        ‖ω (e j₁) - ω (e j₂)‖ * t ≤ M * (Real.pi / (M + 1)) :=
          mul_le_mul_of_nonneg_right hbound ht_pos.le
        _ < (M + 1) * (Real.pi / (M + 1)) := mul_lt_mul_of_pos_right (lt_add_one M) ht_pos
        _ = Real.pi := mul_div_cancel₀ Real.pi (by linarith)
        _ < 2 * Real.pi := lt_two_mul_self Real.pi_pos
    have hnorm_ge : 2 * Real.pi ≤ ‖(ω (e j₁) - ω (e j₂)) * (t : ℂ)‖ := by
      rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_two,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith [Real.pi_pos]
    linarith
  have hpow_zero : ∀ i : Fin s.card, ∑ j : Fin s.card, a (e j) * v j ^ (i : ℕ) = 0 := by
    intro i
    have hsum := hzero ((i : ℂ) * (t : ℂ))
    rw [← s.sum_coe_sort (fun x ↦ a x * Complex.exp (ω x * ((i : ℂ) * (t : ℂ))))] at hsum
    rw [← Equiv.sum_comp e (fun x : s ↦ a x * Complex.exp (ω x * ((i : ℂ) * (t : ℂ))))] at hsum
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [v, ← Complex.exp_nat_mul]
    congr 2; ring
  have hvec := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv_inj hpow_zero
  intro i hi
  simpa using congrFun hvec (e.symm ⟨i, hi⟩)

/-- Linear independence of complex sines `P ↦ sin(ω_i P)` for nonzero frequencies pairwise
distinct up to sign. -/
theorem complex_sin_linearIndependent {ι : Type*} (s : Finset ι) (ω : ι → ℂ) (a : ι → ℂ)
    (hne : ∀ i ∈ s, ω i ≠ 0)
    (hdiff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ω i ≠ ω j ∧ ω i ≠ -ω j)
    (hzero : ∀ P : ℂ, ∑ i ∈ s, a i * Complex.sin (ω i * P) = 0) :
    ∀ i ∈ s, a i = 0 := by
  let t : Finset (ι ⊕ ι) := s.disjSum s
  let lam : ι ⊕ ι → ℂ := Sum.elim (fun i ↦ Complex.I * ω i) (fun i ↦ -Complex.I * ω i)
  let b : ι ⊕ ι → ℂ := Sum.elim a (fun i ↦ -a i)
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have hinj : Set.InjOn lam t := by
    rintro (i | i) hi (j | j) hj hlam
    · simp only [t, Finset.mem_coe, Finset.inl_mem_disjSum] at hi hj
      have heq : ω i = ω j := mul_left_cancel₀ hI_ne hlam
      by_contra hij
      exact (hdiff i hi j hj (fun h ↦ hij (congrArg Sum.inl h))).1 heq
    · simp only [t, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj
      simp only [lam, Sum.elim_inl, Sum.elim_inr, neg_mul] at hlam
      rw [← mul_neg] at hlam
      have heq : ω i = -ω j := mul_left_cancel₀ hI_ne hlam
      by_cases hij : i = j
      · subst hij
        have h2 : 2 * ω i = 0 := by linear_combination heq
        exact False.elim (hne i hi ((mul_eq_zero.mp h2).resolve_left two_ne_zero))
      · exact False.elim ((hdiff i hi j hj hij).2 heq)
    · simp only [t, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj
      simp only [lam, Sum.elim_inl, Sum.elim_inr, neg_mul] at hlam
      rw [← mul_neg] at hlam
      have heq : ω j = -ω i := mul_left_cancel₀ hI_ne hlam.symm
      by_cases hij : j = i
      · subst hij
        have h2 : 2 * ω j = 0 := by linear_combination heq
        exact False.elim (hne j hj ((mul_eq_zero.mp h2).resolve_left two_ne_zero))
      · exact False.elim ((hdiff j hj i hi hij).2 heq)
    · simp only [t, Finset.mem_coe, Finset.inr_mem_disjSum] at hi hj
      have heq : ω i = ω j := mul_left_cancel₀ (neg_ne_zero.mpr hI_ne) hlam
      by_contra hij
      exact (hdiff i hi j hj (fun h ↦ hij (congrArg Sum.inr h))).1 heq
  have hsum : ∀ P : ℂ, ∑ x ∈ t, b x * Complex.exp (lam x * P) = 0 := by
    intro P
    rw [Finset.sum_disjSum]
    simp only [b, lam, Sum.elim_inl, Sum.elim_inr]
    have hP := congrArg (fun z : ℂ ↦ 2 * Complex.I * z) (hzero P)
    rw [mul_zero, Finset.mul_sum] at hP
    rw [← Finset.sum_add_distrib, ← hP]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := Complex.exp_mul_I (ω i * P)
    have h2 := Complex.exp_mul_I (-(ω i * P))
    rw [Complex.cos_neg, Complex.sin_neg] at h2
    have hexp1 : Complex.I * ω i * P = ω i * P * Complex.I := by ring
    have hexp2 : -Complex.I * ω i * P = -(ω i * P) * Complex.I := by ring
    rw [hexp1, hexp2, h1, h2]
    ring
  have hb := complex_exp_linearIndependent t lam b hinj hsum
  intro i hi
  exact hb (Sum.inl i) (Finset.mem_disjSum.mpr (Or.inl ⟨i, hi, rfl⟩))

/-- Exact resonance condition `\bar{μ}_{σ₀ + kβ} = \bar{μ}_{σ₀}`. -/
theorem bdyCosmoConstDual_add_int_mul_beta_eq_iff (β σ₀ : ℂ) (k : ℤ) :
    bdyCosmoConstDual β (σ₀ + k * β) = bdyCosmoConstDual β σ₀ ↔
      ∃ m : ℤ, (k : ℂ) * β ^ 2 = m ∨ 2 * β * σ₀ + (k : ℂ) * β ^ 2 = m := by
  simp only [bdyCosmoConstDual_apply]
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hpi : (2 : ℂ) * ↑π ≠ 0 := mul_ne_zero htwo (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_right_inj' htwo, eq_comm, Complex.cos_eq_cos_iff]
  constructor
  · rintro ⟨m, hm | hm⟩
    · refine ⟨m, Or.inl (mul_left_cancel₀ hpi ?_)⟩
      linear_combination hm
    · refine ⟨m, Or.inr (mul_left_cancel₀ hpi ?_)⟩
      linear_combination hm
  · rintro ⟨m, hm | hm⟩
    · refine ⟨m, Or.inl ?_⟩
      linear_combination (2 * ↑π) * hm
    · refine ⟨m, Or.inr ?_⟩
      linear_combination (2 * ↑π) * hm

/-- Non-rationality of `β⁻²` implies non-rationality of `β²` (and `β ≠ 0`). -/
theorem irrational_sq_of_irrational_inv_sq {β : ℂ} (hinv : ∀ q : ℚ, (β ^ 2)⁻¹ ≠ q) :
    ∀ q : ℚ, β ^ 2 ≠ q := by
  have hβ2 : β ^ 2 ≠ 0 := by
    intro h0
    have h := hinv 0
    rw [h0, inv_zero, Rat.cast_zero] at h
    exact h rfl
  intro q hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero] at hq
    exact hβ2 hq
  apply hinv q⁻¹
  rw [hq, Rat.cast_inv]

/-- Non-rationality of `β²` implies `β ≠ 0`. -/
theorem ne_zero_of_irrational_sq {β : ℂ} (hβ2 : ∀ q : ℚ, β ^ 2 ≠ q) : β ≠ 0 := by
  intro h0
  have h := hβ2 0
  rw [h0, zero_pow two_ne_zero, Rat.cast_zero] at h
  exact h rfl

/-- Non-rationality of `β²` and non-resonance of `2βσ₀` ensure
`\bar{μ}_{σ₀ + kβ} ≠ \bar{μ}_{σ₀}` for all nonzero `k ∈ ℤ`. -/
theorem bdyCosmoConstDual_add_int_mul_beta_ne {β σ₀ : ℂ}
    (hβ2 : ∀ q : ℚ, β ^ 2 ≠ q)
    (hres : ∀ k m : ℤ, k ≠ 0 → 2 * β * σ₀ + (k : ℂ) * β ^ 2 ≠ m)
    {k : ℤ} (hk : k ≠ 0) :
    bdyCosmoConstDual β (σ₀ + k * β) ≠ bdyCosmoConstDual β σ₀ := by
  rw [Ne, bdyCosmoConstDual_add_int_mul_beta_eq_iff]
  rintro ⟨m, hm | hm⟩
  · have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    apply hβ2 (m / k)
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact eq_div_of_mul_eq hk0 (by simpa [mul_comm] using hm)
  · exact hres k m hk hm

/-- At discrete parameters `σ₀ = P_{(0,S)}`, non-rationality of `β²` alone ensures
`\bar{μ}_{σ₀ + kβ} ≠ \bar{μ}_{σ₀}` for all nonzero `k ∈ ℤ`. -/
theorem bdyCosmoConstDual_kac_zero_add_int_mul_beta_ne {β : ℂ}
    (hβ2 : ∀ q : ℚ, β ^ 2 ≠ q) (S : ℤ) {k : ℤ} (hk : k ≠ 0) :
    bdyCosmoConstDual β (kacMomentum β 0 S + k * β) ≠
      bdyCosmoConstDual β (kacMomentum β 0 S) := by
  have hβ : β ≠ 0 := ne_zero_of_irrational_sq hβ2
  refine bdyCosmoConstDual_add_int_mul_beta_ne hβ2 (fun k' m hk' hm ↦ ?_) hk
  have hk0 : (k' : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk'
  have h2b : 2 * β * kacMomentum β 0 S = -S := by
    rw [kacMomentum_apply]; field_simp [hβ]; ring
  rw [h2b] at hm
  apply hβ2 ((m + S) / k')
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_intCast, Rat.cast_intCast, Rat.cast_intCast]
  exact eq_div_of_mul_eq hk0 (by linear_combination hm)

/-- Collapse of a finite Fourier-series solution to a single term under the second shift
equation (`diag_bdy.tex:922` → `\eqref{sol}`). -/
theorem dualShift_collapse {β σ₀ : ℂ} {s : Finset ℤ} {c : ℤ → ℂ} {f : ℂ → ℂ}
    (hf_eq : ∀ P : ℂ, f P = ∑ k ∈ s, c k * discOnePoint (σ₀ + k * β) P)
    (hf_shift : ∀ P : ℂ, bdyCosmoConstDual β σ₀ * f P = f (P + β / 2) + f (P - β / 2))
    (hne : ∀ k ∈ s, σ₀ + k * β ≠ 0)
    (hdiff : ∀ k₁ ∈ s, ∀ k₂ ∈ s, k₁ ≠ k₂ →
      σ₀ + k₁ * β ≠ σ₀ + k₂ * β ∧ σ₀ + k₁ * β ≠ -(σ₀ + k₂ * β))
    (hnonres : ∀ k ∈ s, k ≠ 0 →
      bdyCosmoConstDual β (σ₀ + k * β) ≠ bdyCosmoConstDual β σ₀) :
    (∀ k ∈ s, k ≠ 0 → c k = 0) ∧
      (∀ P : ℂ, f P = if 0 ∈ s then c 0 * discOnePoint σ₀ P else 0) := by
  let ω : ℤ → ℂ := fun k ↦ 4 * ↑π * (σ₀ + k * β)
  let a : ℤ → ℂ := fun k ↦ c k * (bdyCosmoConstDual β (σ₀ + k * β) - bdyCosmoConstDual β σ₀)
  have h4pi : (4 : ℂ) * ↑π ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hω_ne : ∀ k ∈ s, ω k ≠ 0 := fun k hk ↦ mul_ne_zero h4pi (hne k hk)
  have hω_diff : ∀ k₁ ∈ s, ∀ k₂ ∈ s, k₁ ≠ k₂ → ω k₁ ≠ ω k₂ ∧ ω k₁ ≠ -ω k₂ := by
    intro k₁ hk₁ k₂ hk₂ hne12
    rcases hdiff k₁ hk₁ k₂ hk₂ hne12 with ⟨h1, h2⟩
    refine ⟨fun h ↦ h1 (mul_left_cancel₀ h4pi h), fun h ↦ h2 (mul_left_cancel₀ h4pi ?_)⟩
    dsimp only [ω] at h
    rw [← mul_neg] at h
    exact h
  have hzero : ∀ P : ℂ, ∑ k ∈ s, a k * Complex.sin (ω k * P) = 0 := by
    intro P
    have hs := hf_shift P
    rw [hf_eq P, hf_eq (P + β / 2), hf_eq (P - β / 2), Finset.mul_sum,
      ← Finset.sum_add_distrib] at hs
    have hdiff_sum :
        ∑ k ∈ s, (c k * discOnePoint (σ₀ + k * β) (P + β / 2) +
          c k * discOnePoint (σ₀ + k * β) (P - β / 2)) -
          ∑ k ∈ s, bdyCosmoConstDual β σ₀ * (c k * discOnePoint (σ₀ + k * β) P) = 0 :=
      sub_eq_zero.mpr hs.symm
    rw [← Finset.sum_sub_distrib] at hdiff_sum
    refine Eq.trans ?_ hdiff_sum
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hshift_k := discOnePoint_shift_beta β (σ₀ + k * β) P
    simp only [a, ω]
    rw [← discOnePoint_apply (σ₀ + k * β) P]
    linear_combination c k * hshift_k
  have ha := complex_sin_linearIndependent s ω a hω_ne hω_diff hzero
  have hc : ∀ k ∈ s, k ≠ 0 → c k = 0 := fun k hk hkn ↦
    (mul_eq_zero.mp (ha k hk)).resolve_right (sub_ne_zero.mpr (hnonres k hk hkn))
  refine ⟨hc, fun P ↦ ?_⟩
  rw [hf_eq P]
  by_cases h0 : (0 : ℤ) ∈ s
  · simp only [h0, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp only [Int.cast_zero, zero_mul, add_zero]
    · intro k hk hkn; rw [hc k hk hkn, zero_mul]
    · intro habs; exact False.elim (habs h0)
  · simp only [h0, ↓reduceIte]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [hc k hk (fun h ↦ h0 (h ▸ hk)), zero_mul]

/-- Dual-shift collapse under non-rationality of `β²` and non-resonance of `2βσ₀`. -/
theorem dualShift_collapse_of_nonResonant {β σ₀ : ℂ} {s : Finset ℤ} {c : ℤ → ℂ} {f : ℂ → ℂ}
    (hβ2 : ∀ q : ℚ, β ^ 2 ≠ q)
    (hσ₀ : ∀ k : ℤ, σ₀ + k * β ≠ 0)
    (hres : ∀ k m : ℤ, k ≠ 0 → 2 * β * σ₀ + (k : ℂ) * β ^ 2 ≠ m)
    (hf_eq : ∀ P : ℂ, f P = ∑ k ∈ s, c k * discOnePoint (σ₀ + k * β) P)
    (hf_shift : ∀ P : ℂ, bdyCosmoConstDual β σ₀ * f P = f (P + β / 2) + f (P - β / 2)) :
    (∀ k ∈ s, k ≠ 0 → c k = 0) ∧
      (∀ P : ℂ, f P = if 0 ∈ s then c 0 * discOnePoint σ₀ P else 0) := by
  have hβ : β ≠ 0 := ne_zero_of_irrational_sq hβ2
  have hσ₀_ne : σ₀ ≠ 0 := by simpa using hσ₀ 0
  refine dualShift_collapse hf_eq hf_shift (fun k _ ↦ hσ₀ k) ?_ ?_
  · intro k₁ _ k₂ _ hne12
    refine ⟨?_, ?_⟩
    · intro heq
      have hmul : ((k₁ - k₂ : ℤ) : ℂ) * β = 0 := by push_cast; linear_combination heq
      rcases mul_eq_zero.mp hmul with hdiff0 | hβ0
      · exact hne12 (sub_eq_zero.mp (Int.cast_eq_zero.mp hdiff0))
      · exact hβ hβ0
    · intro heq
      have hmul : 2 * β * σ₀ + ((k₁ + k₂ : ℤ) : ℂ) * β ^ 2 = 0 := by
        push_cast; linear_combination β * heq
      by_cases hsum : k₁ + k₂ = 0
      · have h0 : 2 * β * σ₀ = 0 := by simpa [hsum] using hmul
        rcases mul_eq_zero.mp h0 with h2b | hσ
        · exact hβ ((mul_eq_zero.mp h2b).resolve_left two_ne_zero)
        · exact hσ₀_ne hσ
      · exact hres (k₁ + k₂) 0 hsum (by simpa using hmul)
  · exact fun k _ hk ↦ bdyCosmoConstDual_add_int_mul_beta_ne hβ2 hres hk

/-! ### Degenerate 1-point recurrence (`\eqref{mvv}`, `diag_bdy.tex:946–950`) -/

/-- Exact product form of the degenerate one-point recurrence without division:
`sin(2πβ⁻¹σ) g(s) = sin(2πβ⁻¹σs) g(1)` for all `s : ℕ`. -/
theorem degenerateOnePoint_recurrence_eq {β σ : ℂ} {g : ℕ → ℂ}
    (hg0 : g 0 = 0)
    (hrec : ∀ s ≥ 1, bdyCosmoConst β σ * g s = g (s + 1) + g (s - 1)) :
    ∀ s : ℕ,
      Complex.sin (2 * ↑π * β⁻¹ * σ) * g s = Complex.sin (2 * ↑π * β⁻¹ * σ * s) * g 1 := by
  intro s
  induction s using Nat.twoStepInduction with
  | zero => simp [hg0]
  | one => simp
  | more k ih0 ih1 =>
    have hk := hrec (k + 1) (by omega)
    have hstep : g (k + 2) = bdyCosmoConst β σ * g (k + 1) - g k := by
      have hk' : bdyCosmoConst β σ * g (k + 1) = g (k + 2) + g k := by simpa using hk
      exact eq_sub_of_add_eq hk'.symm
    let x : ℂ := 2 * ↑π * β⁻¹ * σ
    have htrig :
        2 * Complex.cos x * Complex.sin (x * ↑(k + 1)) - Complex.sin (x * ↑k) =
          Complex.sin (x * ↑(k + 2)) := by
      have h1 : x * ↑(k + 2) = x * ↑(k + 1) + x := by push_cast; ring
      have h2 : x * ↑k = x * ↑(k + 1) - x := by push_cast; ring
      rw [h1, h2, Complex.sin_add, Complex.sin_sub]; ring
    calc
      Complex.sin x * g (k + 2)
        = bdyCosmoConst β σ * (Complex.sin x * g (k + 1)) - Complex.sin x * g k := by
          rw [hstep]; ring
      _ = 2 * Complex.cos x * (Complex.sin (x * ↑(k + 1)) * g 1) -
            Complex.sin (x * ↑k) * g 1 := by
          rw [bdyCosmoConst_apply, ih1, ih0]
      _ = Complex.sin (x * ↑(k + 2)) * g 1 := by rw [← htrig]; ring

/-- Ratio form of the degenerate one-point recurrence (`diag_bdy.tex:950`):
`g(s) = (sin(2πβ⁻¹σs) / sin(2πβ⁻¹σ)) g(1)` when `sin(2πβ⁻¹σ) ≠ 0`. -/
theorem degenerateOnePoint_recurrence_div {β σ : ℂ} {g : ℕ → ℂ}
    (hg0 : g 0 = 0)
    (hrec : ∀ s ≥ 1, bdyCosmoConst β σ * g s = g (s + 1) + g (s - 1))
    (hsne : Complex.sin (2 * ↑π * β⁻¹ * σ) ≠ 0) (s : ℕ) :
    g s = (Complex.sin (2 * ↑π * β⁻¹ * σ * s) / Complex.sin (2 * ↑π * β⁻¹ * σ)) * g 1 := by
  have heq := degenerateOnePoint_recurrence_eq hg0 hrec s
  rw [div_mul_eq_mul_div, eq_div_iff hsne, mul_comm]
  exact heq

/-! ### Discrete boundary criterion and Liouville checks -/

/-- Exact relation between `⟨V_{P_{(1,2)}}⟩_σ` and `μ_σ ⟨V_{P_{(1,1)}}⟩_σ` for `β ≠ 0`. -/
theorem discOnePoint_kac_one_two_eq {β : ℂ} (hβ : β ≠ 0) (σ : ℂ) :
    discOnePoint σ (kacMomentum β 1 2) =
      bdyCosmoConst β σ * discOnePoint σ (kacMomentum β 1 1) - Complex.sin (2 * ↑π * β * σ) := by
  have hshift := discOnePoint_shift_beta_inv hβ σ (kacMomentum β 1 1)
  have hp : kacMomentum β 1 1 + (2 * β)⁻¹ = kacMomentum β 1 0 := by
    rw [kacMomentum_add_shift, sub_self]
  have hm : kacMomentum β 1 1 - (2 * β)⁻¹ = kacMomentum β 1 2 := by
    rw [kacMomentum_sub_shift]; norm_num
  have h10 : discOnePoint σ (kacMomentum β 1 0) = Complex.sin (2 * ↑π * β * σ) := by
    rw [discOnePoint_apply, kacMomentum_apply]; congr 1; ring
  rw [hp, hm, h10] at hshift
  exact eq_sub_of_add_eq' hshift.symm

/-- Recurrence satisfied by `s ↦ ⟨V_{P_{(1,s)}}⟩_σ` for `s ≥ 1`. -/
theorem discOnePoint_kac_one_s_rec {β : ℂ} (hβ : β ≠ 0) (σ : ℂ) {s : ℕ} (hs : 1 ≤ s) :
    bdyCosmoConst β σ * discOnePoint σ (kacMomentum β 1 s) =
      discOnePoint σ (kacMomentum β 1 (s + 1 : ℕ)) +
        discOnePoint σ (kacMomentum β 1 (s - 1 : ℕ)) := by
  have hshift := discOnePoint_shift_beta_inv hβ σ (kacMomentum β 1 s)
  have hp : kacMomentum β 1 s + (2 * β)⁻¹ = kacMomentum β 1 (s - 1 : ℕ) := by
    rw [kacMomentum_add_shift, Nat.cast_sub hs, Nat.cast_one]
  have hm : kacMomentum β 1 s - (2 * β)⁻¹ = kacMomentum β 1 (s + 1 : ℕ) := by
    rw [kacMomentum_sub_shift, Nat.cast_add, Nat.cast_one]
  rw [hp, hm, add_comm] at hshift
  exact hshift

/-- First equivalence in the discrete boundary criterion (`\eqref{ass}`, `diag_bdy.tex:487–489`):
`⟨V_{P_{(1,2)}}⟩_σ / ⟨V_{P_{(1,1)}}⟩_σ = μ_σ ↔ sin(2πβσ) = 0`. -/
theorem discreteCriterion_eq_iff_sin {β : ℂ} (hβ : β ≠ 0) {σ : ℂ}
    (hne : discOnePoint σ (kacMomentum β 1 1) ≠ 0) :
    discOnePoint σ (kacMomentum β 1 2) / discOnePoint σ (kacMomentum β 1 1) =
        bdyCosmoConst β σ ↔
      Complex.sin (2 * ↑π * β * σ) = 0 := by
  rw [div_eq_iff hne, discOnePoint_kac_one_two_eq hβ, sub_eq_self]

/-- Zero set of `sin(2πβσ)` in terms of Kac momenta `P_{(0,S)}`. -/
theorem sin_two_pi_mul_eq_zero_iff {β : ℂ} (hβ : β ≠ 0) (σ : ℂ) :
    Complex.sin (2 * ↑π * β * σ) = 0 ↔ ∃ S : ℤ, σ = kacMomentum β 0 S := by
  rw [Complex.sin_eq_zero_iff]
  have hpi : (2 : ℂ) * ↑π * β ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hβ
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, mul_left_cancel₀ hpi ?_⟩
    rw [hk, kacMomentum_apply]; push_cast; field_simp [hβ]; ring
  · rintro ⟨S, rfl⟩
    refine ⟨-S, ?_⟩
    rw [kacMomentum_apply]; push_cast; field_simp [hβ]; ring

/-- Full discrete boundary criterion (`\eqref{ass}`, `diag_bdy.tex:487–489`) over nonzero integers
`S ∈ ℤ \ {0}`. -/
theorem discreteCriterion_iff {β : ℂ} (hβ : β ≠ 0) {σ : ℂ}
    (hne : discOnePoint σ (kacMomentum β 1 1) ≠ 0) :
    discOnePoint σ (kacMomentum β 1 2) / discOnePoint σ (kacMomentum β 1 1) =
        bdyCosmoConst β σ ↔
      ∃ S : ℤ, S ≠ 0 ∧ σ = kacMomentum β 0 S := by
  rw [discreteCriterion_eq_iff_sin hβ hne, sin_two_pi_mul_eq_zero_iff hβ]
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨S, ?_, rfl⟩
    rintro rfl
    apply hne
    rw [Int.cast_zero, kacMomentum_zero_left, mul_zero, zero_div, discOnePoint_zero_left]
  · rintro ⟨S, -, rfl⟩
    exact ⟨S, rfl⟩

/-- Discrete boundary criterion up to overall sign in terms of positive integers `S ∈ ℕ*`
(`\eqref{tab:bndry fields}`, `diag_bdy.tex:489–491`). -/
theorem discreteCriterion_pos_nat {β : ℂ} (hβ : β ≠ 0) {σ : ℂ}
    (hne : discOnePoint σ (kacMomentum β 1 1) ≠ 0) :
    discOnePoint σ (kacMomentum β 1 2) / discOnePoint σ (kacMomentum β 1 1) =
        bdyCosmoConst β σ ↔
      ∃ S : ℕ, 1 ≤ S ∧ (σ = kacMomentum β 0 S ∨ σ = -kacMomentum β 0 S) := by
  rw [discreteCriterion_iff hβ hne]
  constructor
  · rintro ⟨S, hS0, rfl⟩
    set N := S.natAbs
    refine ⟨N, Int.natAbs_pos.mpr hS0, ?_⟩
    rcases Int.natAbs_eq S with h | h
    · left
      have hS : (S : ℂ) = N := by simpa [N] using congrArg (Int.cast : ℤ → ℂ) h
      rw [hS]
    · right
      have hS : (S : ℂ) = -(N : ℂ) := by simpa [N] using congrArg (Int.cast : ℤ → ℂ) h
      rw [kacMomentum_zero_left, kacMomentum_zero_left, hS]
      ring
  · rintro ⟨S, hS, rfl | rfl⟩
    · exact ⟨(S : ℤ), by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne', by simp⟩
    · refine ⟨-(S : ℤ), by omega, ?_⟩
      simp only [Int.cast_neg, Int.cast_natCast, kacMomentum_zero_left]; ring

/-- At discrete parameters satisfying `sin(2πβσ) = 0`, `⟨V_{P_{(1,s)}}⟩_σ` obeys the degenerate
one-point formula `\eqref{ass}` for all `s : ℕ`. -/
theorem discOnePoint_kac_one_s_eq_degenerate {β : ℂ} (hβ : β ≠ 0) {σ : ℂ}
    (hsin : Complex.sin (2 * ↑π * β * σ) = 0) (s : ℕ) :
    Complex.sin (2 * ↑π * β⁻¹ * σ) * discOnePoint σ (kacMomentum β 1 s) =
      Complex.sin (2 * ↑π * β⁻¹ * σ * s) * discOnePoint σ (kacMomentum β 1 1) := by
  have hg0 : discOnePoint σ (kacMomentum β 1 (0 : ℕ)) = 0 := by
    rw [Nat.cast_zero, discOnePoint_apply, kacMomentum_apply]
    convert hsin using 2; ring
  simpa only [Nat.cast_one] using degenerateOnePoint_recurrence_eq
    (g := fun n : ℕ ↦ discOnePoint σ (kacMomentum β 1 n)) hg0
    (fun n hn ↦ discOnePoint_kac_one_s_rec hβ σ hn) s

private theorem complex_sin_add_nat_mul_pi (x : ℂ) (m : ℕ) :
    Complex.sin (x + m * ↑π) = (-1 : ℂ) ^ m * Complex.sin x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc, Complex.sin_add_pi, ih, pow_succ']; ring

private theorem complex_sin_sub_nat_mul_pi (x : ℂ) (m : ℕ) :
    Complex.sin (x - m * ↑π) = (-1 : ℂ) ^ m * Complex.sin x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, sub_add_eq_sub_sub, Complex.sin_sub_pi, ih, pow_succ']; ring

/-- Shift equation satisfied by the ZZ disc one-point function `\eqref{zz}`. -/
theorem discOnePointZZ_shift_beta_inv {β : ℂ} (hβ : β ≠ 0) (m n : ℕ) (P : ℂ) :
    bdyCosmoConstZZ β m n * discOnePointZZ β m n P =
      discOnePointZZ β m n (P + (2 * β)⁻¹) + discOnePointZZ β m n (P - (2 * β)⁻¹) := by
  have h1p : 2 * ↑π * β * m * (P + (2 * β)⁻¹) = 2 * ↑π * β * m * P + m * ↑π := by
    field_simp [hβ]
  have h1m : 2 * ↑π * β * m * (P - (2 * β)⁻¹) = 2 * ↑π * β * m * P - m * ↑π := by
    field_simp [hβ]
  have h2p : 2 * ↑π * β⁻¹ * n * (P + (2 * β)⁻¹) = 2 * ↑π * β⁻¹ * n * P + ↑π * (β ^ 2)⁻¹ * n := by
    field_simp [hβ]
  have h2m : 2 * ↑π * β⁻¹ * n * (P - (2 * β)⁻¹) = 2 * ↑π * β⁻¹ * n * P - ↑π * (β ^ 2)⁻¹ * n := by
    field_simp [hβ]
  rw [bdyCosmoConstZZ_apply, discOnePointZZ_apply, discOnePointZZ_apply, discOnePointZZ_apply,
    h1p, h1m, h2p, h2m, complex_sin_add_nat_mul_pi, complex_sin_sub_nat_mul_pi,
    Complex.sin_add, Complex.sin_sub]
  ring

/-- ZZ boundary consistency `\eqref{ass}` for all `(m, n) ∈ ℕ²`:
`⟨V_{P_{(1,2)}}⟩_{(m,n)} = μ_{(m,n)} ⟨V_{P_{(1,1)}}⟩_{(m,n)}`. -/
theorem discOnePointZZ_criterion {β : ℂ} (hβ : β ≠ 0) (m n : ℕ) :
    discOnePointZZ β m n (kacMomentum β 1 2) =
      bdyCosmoConstZZ β m n * discOnePointZZ β m n (kacMomentum β 1 1) := by
  have hshift := discOnePointZZ_shift_beta_inv hβ m n (kacMomentum β 1 1)
  have hp : kacMomentum β 1 1 + (2 * β)⁻¹ = kacMomentum β 1 0 := by
    rw [kacMomentum_add_shift, sub_self]
  have hm : kacMomentum β 1 1 - (2 * β)⁻¹ = kacMomentum β 1 2 := by
    rw [kacMomentum_sub_shift]; norm_num
  have h10 : discOnePointZZ β m n (kacMomentum β 1 0) = 0 := by
    rw [discOnePointZZ_apply, kacMomentum_apply]
    have harg : 2 * ↑π * β⁻¹ * n * ((β * 1 - β⁻¹ * 0) / 2) = (n : ℂ) * ↑π := by
      field_simp [hβ]; ring
    rw [harg, Complex.sin_nat_mul_pi, mul_zero]
  rw [hp, hm, h10, zero_add] at hshift
  exact hshift.symm

/-- Ratio form of the ZZ discrete boundary check when `⟨V_{P_{(1,1)}}⟩_{(m,n)} ≠ 0`. -/
theorem discOnePointZZ_criterion_div {β : ℂ} (hβ : β ≠ 0) {m n : ℕ}
    (hne : discOnePointZZ β m n (kacMomentum β 1 1) ≠ 0) :
    discOnePointZZ β m n (kacMomentum β 1 2) / discOnePointZZ β m n (kacMomentum β 1 1) =
      bdyCosmoConstZZ β m n := by
  rw [div_eq_iff hne]
  exact discOnePointZZ_criterion hβ m n

/-- Shift equation satisfied by the FZZT disc one-point function `\eqref{fzzt}`. -/
theorem discOnePointFZZT_shift_beta_inv {β : ℂ} (hβ : β ≠ 0) (σ P : ℂ) :
    bdyCosmoConst β σ * discOnePointFZZT σ P =
      discOnePointFZZT σ (P + (2 * β)⁻¹) + discOnePointFZZT σ (P - (2 * β)⁻¹) := by
  have hplus : 4 * ↑π * σ * (P + (2 * β)⁻¹) = 4 * ↑π * σ * P + 2 * ↑π * β⁻¹ * σ := by
    field_simp [hβ]; ring
  have hminus : 4 * ↑π * σ * (P - (2 * β)⁻¹) = 4 * ↑π * σ * P - 2 * ↑π * β⁻¹ * σ := by
    field_simp [hβ]; ring
  rw [bdyCosmoConst_apply, discOnePointFZZT_apply, discOnePointFZZT_apply, discOnePointFZZT_apply,
    hplus, hminus, Complex.cos_add, Complex.cos_sub]
  ring

/-- Exact relation between `⟨V_{P_{(1,2)}}⟩_σ^{\text{FZZT}}` and
`μ_σ ⟨V_{P_{(1,1)}}⟩_σ^{\text{FZZT}}`. -/
theorem discOnePointFZZT_kac_one_two_eq {β : ℂ} (hβ : β ≠ 0) (σ : ℂ) :
    discOnePointFZZT σ (kacMomentum β 1 2) =
      bdyCosmoConst β σ * discOnePointFZZT σ (kacMomentum β 1 1) -
        Complex.cos (2 * ↑π * β * σ) := by
  have hshift := discOnePointFZZT_shift_beta_inv hβ σ (kacMomentum β 1 1)
  have hp : kacMomentum β 1 1 + (2 * β)⁻¹ = kacMomentum β 1 0 := by
    rw [kacMomentum_add_shift, sub_self]
  have hm : kacMomentum β 1 1 - (2 * β)⁻¹ = kacMomentum β 1 2 := by
    rw [kacMomentum_sub_shift]; norm_num
  have h10 : discOnePointFZZT σ (kacMomentum β 1 0) = Complex.cos (2 * ↑π * β * σ) := by
    rw [discOnePointFZZT_apply, kacMomentum_apply]; congr 1; ring
  rw [hp, hm, h10] at hshift
  exact eq_sub_of_add_eq' hshift.symm

/-- FZZT boundary ratio criterion: holds precisely on the half-integer Kac values
`σ = P_{(0, k + 1/2)}` (`k ∈ ℤ`). -/
theorem discOnePointFZZT_criterion {β : ℂ} (hβ : β ≠ 0) {σ : ℂ}
    (hne : discOnePointFZZT σ (kacMomentum β 1 1) ≠ 0) :
    discOnePointFZZT σ (kacMomentum β 1 2) / discOnePointFZZT σ (kacMomentum β 1 1) =
        bdyCosmoConst β σ ↔
      ∃ k : ℤ, σ = kacMomentum β 0 ((k : ℂ) + 1 / 2) := by
  rw [div_eq_iff hne, discOnePointFZZT_kac_one_two_eq hβ, sub_eq_self, Complex.cos_eq_zero_iff]
  have hpi : (2 : ℂ) * ↑π * β ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hβ
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m - 1, mul_left_cancel₀ hpi ?_⟩
    rw [hm, kacMomentum_apply]; push_cast; field_simp [hβ]; ring
  · rintro ⟨k, rfl⟩
    refine ⟨-k - 1, ?_⟩
    rw [kacMomentum_apply]; push_cast; field_simp [hβ]; ring

/-- Second shift equation satisfied by the FZZT disc one-point function. -/
theorem discOnePointFZZT_shift_beta (β σ P : ℂ) :
    bdyCosmoConstDual β σ * discOnePointFZZT σ P =
      discOnePointFZZT σ (P + β / 2) + discOnePointFZZT σ (P - β / 2) := by
  have hplus : 4 * ↑π * σ * (P + β / 2) = 4 * ↑π * σ * P + 2 * ↑π * β * σ := by ring
  have hminus : 4 * ↑π * σ * (P - β / 2) = 4 * ↑π * σ * P - 2 * ↑π * β * σ := by ring
  rw [bdyCosmoConstDual_apply, discOnePointFZZT_apply, discOnePointFZZT_apply,
    discOnePointFZZT_apply, hplus, hminus, Complex.cos_add, Complex.cos_sub]
  ring

/-- Exact relation between `⟨V_{P_{(2,1)}}⟩_σ^{\text{FZZT}}` and
`\bar{μ}_σ ⟨V_{P_{(1,1)}}⟩_σ^{\text{FZZT}}`. -/
theorem discOnePointFZZT_kac_two_one_eq (β σ : ℂ) :
    discOnePointFZZT σ (kacMomentum β 2 1) =
      bdyCosmoConstDual β σ * discOnePointFZZT σ (kacMomentum β 1 1) -
        Complex.cos (2 * ↑π * β⁻¹ * σ) := by
  have hshift := discOnePointFZZT_shift_beta β σ (kacMomentum β 1 1)
  have hp : kacMomentum β 1 1 + β / 2 = kacMomentum β 2 1 := by
    rw [kacMomentum_add_half_beta]; norm_num
  have hm : kacMomentum β 1 1 - β / 2 = kacMomentum β 0 1 := by
    rw [kacMomentum_sub_half_beta, sub_self]
  have h01 : discOnePointFZZT σ (kacMomentum β 0 1) = Complex.cos (2 * ↑π * β⁻¹ * σ) := by
    rw [discOnePointFZZT_apply, kacMomentum_apply,
      show 4 * ↑π * σ * ((β * 0 - β⁻¹ * 1) / 2) = -(2 * ↑π * β⁻¹ * σ) by ring, Complex.cos_neg]
  rw [hp, hm, h01] at hshift
  exact eq_sub_of_add_eq hshift.symm

/-- Dual (`V_{\langle 2,1\rangle}^d`) FZZT boundary ratio criterion: holds precisely on the
half-integer Kac values `σ = P_{(m + 1/2, 0)}` (`m ∈ ℤ`). -/
theorem discOnePointFZZT_dual_criterion {β : ℂ} (hβ : β ≠ 0) {σ : ℂ}
    (hne : discOnePointFZZT σ (kacMomentum β 1 1) ≠ 0) :
    discOnePointFZZT σ (kacMomentum β 2 1) / discOnePointFZZT σ (kacMomentum β 1 1) =
        bdyCosmoConstDual β σ ↔
      ∃ m : ℤ, σ = kacMomentum β ((m : ℂ) + 1 / 2) 0 := by
  rw [div_eq_iff hne, discOnePointFZZT_kac_two_one_eq, sub_eq_self, Complex.cos_eq_zero_iff]
  have hpi : (2 : ℂ) * ↑π * β⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (inv_ne_zero hβ)
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, mul_left_cancel₀ hpi ?_⟩
    rw [hm, kacMomentum_apply]; field_simp [hβ]; ring
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [kacMomentum_apply]; field_simp [hβ]; ring

/-- When `β² ∉ ℚ`, no parameter `σ` satisfies both the `V_{\langle 1,2\rangle}^d` and
`V_{\langle 2,1\rangle}^d` FZZT ratio criteria simultaneously (`diag_bdy.tex:972`). -/
theorem discOnePointFZZT_no_common_criterion {β : ℂ} (hβ2 : ∀ q : ℚ, β ^ 2 ≠ q) {σ : ℂ}
    (hne : discOnePointFZZT σ (kacMomentum β 1 1) ≠ 0) :
    ¬(discOnePointFZZT σ (kacMomentum β 1 2) / discOnePointFZZT σ (kacMomentum β 1 1) =
        bdyCosmoConst β σ ∧
      discOnePointFZZT σ (kacMomentum β 2 1) / discOnePointFZZT σ (kacMomentum β 1 1) =
        bdyCosmoConstDual β σ) := by
  have hβ : β ≠ 0 := ne_zero_of_irrational_sq hβ2
  rintro ⟨h1, h2⟩
  obtain ⟨k, hk⟩ := (discOnePointFZZT_criterion hβ hne).mp h1
  obtain ⟨m, hm⟩ := (discOnePointFZZT_dual_criterion hβ hne).mp h2
  have heq : kacMomentum β 0 ((k : ℂ) + 1 / 2) = kacMomentum β ((m : ℂ) + 1 / 2) 0 :=
    hk.symm.trans hm
  rw [kacMomentum_apply, kacMomentum_apply] at heq
  have hm0 : (2 * (m : ℂ) + 1) ≠ 0 := by norm_cast; omega
  apply hβ2 (-(2 * k + 1) / (2 * m + 1))
  push_cast
  refine eq_div_of_mul_eq hm0 ?_
  have hmul := congrArg (fun z : ℂ ↦ 4 * β * z) heq
  field_simp [hβ] at hmul
  linear_combination -hmul

private theorem complex_cos_add_nat_mul_pi (x : ℂ) (m : ℕ) :
    Complex.cos (x + m * ↑π) = (-1 : ℂ) ^ m * Complex.cos x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc, Complex.cos_add_pi, ih, pow_succ']
    ring

private theorem complex_cos_sub_nat_mul_pi (x : ℂ) (m : ℕ) :
    Complex.cos (x - m * ↑π) = (-1 : ℂ) ^ m * Complex.cos x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, sub_add_eq_sub_sub, Complex.cos_sub_pi, ih, pow_succ']
    ring

/-- Boundary cosmological constant coincidence `μ_{P_{(m,n)}} = μ_{(m,n)}`
(`diag_bdy.tex:972`). -/
theorem bdyCosmoConst_kac_eq_ZZ {β : ℂ} (hβ : β ≠ 0) (m n : ℕ) :
    bdyCosmoConst β (kacMomentum β m (n : ℤ)) = bdyCosmoConstZZ β m n := by
  have harg : 2 * ↑π * β⁻¹ * kacMomentum β m (n : ℤ) =
      (m : ℂ) * ↑π - ↑π * (β ^ 2)⁻¹ * (n : ℂ) := by
    rw [kacMomentum_apply, Int.cast_natCast]
    field_simp [hβ]
  rw [bdyCosmoConst_apply, bdyCosmoConstZZ_apply, harg, ← Complex.cos_neg,
    neg_sub, complex_cos_sub_nat_mul_pi]
  ring

/-- Boundary cosmological constant coincidence `μ_{P_{(m,-n)}} = μ_{(m,n)}`
(`diag_bdy.tex:972`). -/
theorem bdyCosmoConst_kac_neg_eq_ZZ {β : ℂ} (hβ : β ≠ 0) (m n : ℕ) :
    bdyCosmoConst β (kacMomentum β m (-(n : ℤ))) = bdyCosmoConstZZ β m n := by
  have harg : 2 * ↑π * β⁻¹ * kacMomentum β m (-(n : ℤ)) =
      ↑π * (β ^ 2)⁻¹ * (n : ℂ) + (m : ℂ) * ↑π := by
    rw [kacMomentum_apply]
    push_cast
    field_simp [hβ]
    ring
  rw [bdyCosmoConst_apply, bdyCosmoConstZZ_apply, harg, complex_cos_add_nat_mul_pi]
  ring

/-- ZZ disc one-point function as a linear combination of two FZZT disc one-point functions
(`diag_bdy.tex:972`):
`⟨V_P⟩_{P_{(m,n)}}^{\text{FZZT}} - ⟨V_P⟩_{P_{(m,-n)}}^{\text{FZZT}} = 2 ⟨V_P⟩_{(m,n)}`. -/
theorem discOnePointFZZT_sub_eq_two_mul_discOnePointZZ (β : ℂ) (m n : ℕ) (P : ℂ) :
    discOnePointFZZT (kacMomentum β m (n : ℤ)) P -
      discOnePointFZZT (kacMomentum β m (-(n : ℤ))) P =
      2 * discOnePointZZ β m n P := by
  have hpos : 4 * ↑π * kacMomentum β m (n : ℤ) * P =
      2 * ↑π * β * m * P - 2 * ↑π * β⁻¹ * n * P := by
    rw [kacMomentum_apply]
    push_cast
    ring
  have hneg : 4 * ↑π * kacMomentum β m (-(n : ℤ)) * P =
      2 * ↑π * β * m * P + 2 * ↑π * β⁻¹ * n * P := by
    rw [kacMomentum_apply]
    push_cast
    ring
  rw [discOnePointFZZT_apply, discOnePointFZZT_apply, discOnePointZZ_apply,
    hpos, hneg, Complex.cos_sub, Complex.cos_add]
  ring

end Papers.arxiv_2512_10400

end
