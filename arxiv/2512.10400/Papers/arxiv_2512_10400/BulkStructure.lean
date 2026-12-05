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

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Bulk Structure Constants and Degenerate Fusion for Critical Loop Models

This module formalizes the bulk conformal parameters, loop weights, degenerate fusion elements,
field renormalization, sphere two-point structure constants, and non-diagonal boundary dichotomy
from Sections 1, 2, 3.1, and 3.2 of *Reflecting boundary conditions in critical loop models*
(`diag_bdy.tex`, `arXiv:2512.10400v3`), under standard Lean axioms.

## Main declarations

* Bulk parameters, Kac table & loop weights: `centralCharge`, `centralCharge_re_lt_thirteen_iff`,
  `conformalDim`, `conformalDimBeta`, `kacMomentum`, `loopWeightOfMomentum`, `IsNonDiagKac`,
  `nonDiagSpin_kac`, together with `β ↔ β⁻¹` duality, reflection symmetry, `Δ_β(P_{(1,1)}) = 0`,
  `w(P_{(1,1)}) = -2 cos(πβ²)`, conformal spin `Δ_β(P_{(r,-s)}) - Δ_β(P_{(r,s)}) = r * s`, and
  index shift identities.
* Degenerate fusion & field renormalization: `diagFusion`, `diagFusionPlus`, `diagFusionMinus`,
  `nonDiagFusion_zero_left`, `fieldRenorm`, `fieldRenormOneTwo`, oddness `λ_{-P} = -λ_P`,
  anti-invariance `λ_P(β⁻¹) = -λ_P(β)` (`fieldRenorm_inv`), ratio invariance
  `fieldRenorm_ratio_inv`, counterexample `fieldRenorm_inv_counterexample` to literal
  `β ↦ β⁻¹` invariance (`diag_bdy.tex:705`), and `sphereTwoPoint_shift_of_diagAux`.
* Sphere two-point structure constant: `sphereTwoPoint`, `sphereTwoPointTwoOne`,
  `sphereTwoPointOneTwo`, parity, `β ↔ β⁻¹` duality, values at `P_{(1,1)}`, `P_{(2,1)}`,
  `P_{(1,2)}`, and both shift equations (`sphereTwoPoint_shift_beta`,
  `sphereTwoPoint_shift_beta_inv`).
* Non-diagonal boundary dichotomy & fusion: `nonDiagFusion`, `bpzCompatibilityPoly`,
  `bpzCompatibilityPoly_eq_zero_iff`, `nonDiag_onePoint_mul_eq_zero`, `nonDiag_bdy_dichotomy`,
  `nonDiag_shift_compat_neg_one`, `nonDiag_shift_compat_one`, and analytic vanishing
  `tendsto_nonDiagFusion_plus` and `tendsto_nonDiagFusion_minus`.

## Source correspondence

* Section 1 (`diag_bdy.tex`, lines 106–339): bulk diagonal vs. non-diagonal fields and
  reflecting-boundary characterization (lines 228–271, citing `\eqref{tab:bulk fields}`).
* Section 2 (`sec:main results`, `diag_bdy.tex`, lines 341–395): parameters `\eqref{cdp}` (line
  350), OPE convergence criterion `Re c < 13 ↔ Re β² > 0` (line 352), bulk-field table
  `\eqref{tab:bulk fields}` (lines 355–373; non-diagonal spectrum at lines 368–370), loop weights
  `\eqref{nwp}` (lines 376–377), field rescaling `\eqref{eq:diag rescale}` (line 386), parity
  `\eqref{odd}` (line 390), and diagonal/non-diagonal relation `\eqref{eq:non-diag to diag}` (line
  394).
* Section 3.1 (`sec:scbc`, `diag_bdy.tex`, lines 581–746): sphere four-point crossing
  `\eqref{4sphere}` (lines 592–634), fusion relation `\eqref{eq:diagF}` (lines 637–674) and
  `f_P^±` (line 677), normalization condition `\eqref{eq:diag aux}` (line 696), degenerate
  rescaling `\eqref{eq:scaling}` (line 701), `β ↔ β⁻¹` remark (line 705), and sphere two-point
  structure constant `\eqref{bp}` (lines 712–717).
* Section 3.2 (`sec:dand`, `diag_bdy.tex`, lines 748–899): BPZ compatibility condition (lines
  758–760), non-diagonal fusion `\eqref{eq:nondiagF}` (line 872), shift equation `\eqref{mvrs}`
  (line 877), spin vanishing `\eqref{conf}` (line 882), boundary dichotomy `\eqref{mv}` (line 887),
  and sticky consistency check `\eqref{eq:nondiag check}` (lines 895–898).

## Formalization notes

* `diag_bdy.tex:705` (`arXiv:2512.10400v3`) states that `λ_P` is invariant under `β → β⁻¹`.
  Under `\eqref{eq:diag rescale}` (`diag_bdy.tex:386`), `λ_P` is anti-invariant:
  `λ_P(β⁻¹) = -λ_P(β)` (`fieldRenorm_inv`), witnessed by `fieldRenorm_inv_counterexample` at
  `β = 3/4, P = 1/10`. The ratio `λ_{P₁} / λ_{P₂}` entering the shift-equation rescaling IS
  invariant (`fieldRenorm_ratio_inv`), so the shift equations (lines 706–710) remain valid.
* `fieldRenorm` takes `β : ℝ` because `Complex.doubleGamma` in
  `PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension` is formalized over `β : ℝ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_10400

open Filter
open scoped Real Topology

/-! ### Bulk parameters and Kac table -/

/-- Central charge `c(β) = 13 - 6β² - 6β⁻²`. -/
def centralCharge (β : ℂ) : ℂ :=
  13 - 6 * β ^ 2 - 6 * (β ^ 2)⁻¹

/-- Defining equation for `centralCharge`. -/
theorem centralCharge_def :
    centralCharge = fun β : ℂ ↦ 13 - 6 * β ^ 2 - 6 * (β ^ 2)⁻¹ := by
  rfl

/-- Evaluation formula for `centralCharge`. -/
@[simp]
theorem centralCharge_apply (β : ℂ) :
    centralCharge β = 13 - 6 * β ^ 2 - 6 * (β ^ 2)⁻¹ := by
  rfl

/-- Conformal dimension `Δ(c, P) = (c - 1) / 24 + P²`. -/
def conformalDim (c P : ℂ) : ℂ :=
  (c - 1) / 24 + P ^ 2

/-- Defining equation for `conformalDim`. -/
theorem conformalDim_def :
    conformalDim = fun c P : ℂ ↦ (c - 1) / 24 + P ^ 2 := by
  rfl

/-- Evaluation formula for `conformalDim`. -/
@[simp]
theorem conformalDim_apply (c P : ℂ) :
    conformalDim c P = (c - 1) / 24 + P ^ 2 := by
  rfl

/-- Conformal dimension `Δ_β(P) = Δ(c(β), P)` parametrized by `β`. -/
def conformalDimBeta (β P : ℂ) : ℂ :=
  conformalDim (centralCharge β) P

/-- Defining equation for `conformalDimBeta`. -/
theorem conformalDimBeta_def :
    conformalDimBeta = fun β P : ℂ ↦ conformalDim (centralCharge β) P := by
  rfl

/-- Evaluation formula for `conformalDimBeta`. -/
@[simp]
theorem conformalDimBeta_apply (β P : ℂ) :
    conformalDimBeta β P = conformalDim (centralCharge β) P := by
  rfl

/-- Kac momentum `P_{(r,s)} = (βr - β⁻¹s) / 2`. -/
def kacMomentum (β r s : ℂ) : ℂ :=
  (β * r - β⁻¹ * s) / 2

/-- Defining equation for `kacMomentum`. -/
theorem kacMomentum_def :
    kacMomentum = fun β r s : ℂ ↦ (β * r - β⁻¹ * s) / 2 := by
  rfl

/-- Evaluation formula for `kacMomentum`. -/
@[simp]
theorem kacMomentum_apply (β r s : ℂ) :
    kacMomentum β r s = (β * r - β⁻¹ * s) / 2 := by
  rfl

/-- Central charge is invariant under `β ↦ β⁻¹`. -/
theorem centralCharge_inv (β : ℂ) : centralCharge β⁻¹ = centralCharge β := by
  simp only [centralCharge_apply, inv_pow, inv_inv]
  ring

/-- Characterization `Re(c(β)) < 13 ↔ Re(β²) > 0` (`diag_bdy.tex:352`). -/
theorem centralCharge_re_lt_thirteen_iff (β : ℂ) :
    (centralCharge β).re < 13 ↔ 0 < (β ^ 2).re := by
  by_cases hβ : β = 0
  · subst hβ
    simp [centralCharge_apply]
  · have hz : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
    have hnorm : 0 < Complex.normSq (β ^ 2) := Complex.normSq_pos.mpr hz
    have hre : (centralCharge β).re =
        13 - 6 * ((β ^ 2).re * (1 + (Complex.normSq (β ^ 2))⁻¹)) := by
      simp only [centralCharge_apply, Complex.sub_re, Complex.re_ofNat, Complex.mul_re,
        Complex.im_ofNat, zero_mul, sub_zero, Complex.inv_re, div_eq_mul_inv]
      ring
    rw [hre]
    have hpos : 0 < 1 + (Complex.normSq (β ^ 2))⁻¹ :=
      add_pos zero_lt_one (inv_pos.mpr hnorm)
    have hmul : 0 < (β ^ 2).re * (1 + (Complex.normSq (β ^ 2))⁻¹) ↔ 0 < (β ^ 2).re :=
      mul_pos_iff_of_pos_right hpos
    rw [← hmul]
    constructor <;> intro h <;> linarith

/-- Conformal dimension in terms of `β` and `P` for `β ≠ 0`. -/
theorem conformalDimBeta_eq {β : ℂ} (hβ : β ≠ 0) (P : ℂ) :
    conformalDimBeta β P = P ^ 2 - (β - β⁻¹) ^ 2 / 4 := by
  simp only [conformalDimBeta_apply, conformalDim_apply, centralCharge_apply]
  field_simp [hβ]
  ring

/-- Conformal dimension is even in the momentum `P`. -/
theorem conformalDimBeta_neg (β P : ℂ) :
    conformalDimBeta β (-P) = conformalDimBeta β P := by
  simp only [conformalDimBeta_apply, conformalDim_apply, neg_sq]

/-- Conformal dimension is invariant under `β ↦ β⁻¹`. -/
theorem conformalDimBeta_inv (β P : ℂ) :
    conformalDimBeta β⁻¹ P = conformalDimBeta β P := by
  simp only [conformalDimBeta_apply, centralCharge_inv]

/-- The identity Kac momentum `P_{(1,1)}` has zero conformal dimension for `β ≠ 0`. -/
theorem conformalDimBeta_kac_one_one {β : ℂ} (hβ : β ≠ 0) :
    conformalDimBeta β (kacMomentum β 1 1) = 0 := by
  rw [conformalDimBeta_eq hβ, kacMomentum_apply]
  ring

/-- Conformal spin `Δ_β(P_{(r,-s)}) - Δ_β(P_{(r,s)}) = rs` for `β ≠ 0`. -/
theorem conformalSpin_kac {β : ℂ} (hβ : β ≠ 0) (r s : ℂ) :
    conformalDimBeta β (kacMomentum β r (-s)) - conformalDimBeta β (kacMomentum β r s) =
      r * s := by
  simp only [conformalDimBeta_apply, conformalDim_apply, kacMomentum_apply]
  field_simp [hβ]
  ring

/-- Non-diagonal bulk field index condition `r ∈ (1/2)ℕ^*` and `s ∈ (1/r)ℤ`
(`\eqref{tab:bulk fields}`). -/
def IsNonDiagKac (r s : ℂ) : Prop :=
  (∃ n : ℕ, 0 < n ∧ r = (n : ℂ) / 2) ∧ ∃ m : ℤ, r * s = (m : ℂ)

/-- Defining equation for `IsNonDiagKac`. -/
theorem IsNonDiagKac_def :
    IsNonDiagKac = fun r s : ℂ ↦
      (∃ n : ℕ, 0 < n ∧ r = (n : ℂ) / 2) ∧ ∃ m : ℤ, r * s = (m : ℂ) := by
  rfl

/-- Evaluation formula for `IsNonDiagKac`. -/
@[simp]
theorem IsNonDiagKac_iff (r s : ℂ) :
    IsNonDiagKac r s ↔
      (∃ n : ℕ, 0 < n ∧ r = (n : ℂ) / 2) ∧ ∃ m : ℤ, r * s = (m : ℂ) := by
  rfl

/-- Any non-diagonal Kac index pair `(r, s)` satisfies `r ≠ 0`. -/
theorem IsNonDiagKac.ne_zero {r s : ℂ} (h : IsNonDiagKac r s) : r ≠ 0 := by
  rcases h with ⟨⟨n, hn, rfl⟩, _⟩
  exact div_ne_zero (Nat.cast_ne_zero.mpr hn.ne') two_ne_zero

/-- The non-diagonal Kac index condition is symmetric under `s ↦ -s`. -/
theorem IsNonDiagKac.neg_snd {r s : ℂ} (h : IsNonDiagKac r s) : IsNonDiagKac r (-s) := by
  rcases h with ⟨hr, m, hm⟩
  exact ⟨hr, -m, by rw [mul_neg, hm, Int.cast_neg]⟩

/-- Non-vacuity witness for `IsNonDiagKac` at `(r, s) = (1 / 2, 2)`. -/
theorem isNonDiagKac_nonvacuous : IsNonDiagKac (1 / 2) 2 :=
  ⟨⟨1, Nat.one_pos, by norm_num⟩, ⟨1, by norm_num⟩⟩

/-- Conformal spin of a non-diagonal bulk field `V_{(r,s)}` (`\eqref{tab:bulk fields}`):
for `r = n / 2` (`0 < n`) and `s = m / r` (`m : ℤ`),
`Δ_β(P_{(r,s)}) - Δ_β(P_{(r,-s)}) = -m`. -/
theorem nonDiagSpin_kac {β : ℂ} (hβ : β ≠ 0) {n : ℕ} (hn : 0 < n) (m : ℤ) :
    conformalDimBeta β (kacMomentum β ((n : ℂ) / 2) ((m : ℂ) / ((n : ℂ) / 2))) -
      conformalDimBeta β (kacMomentum β ((n : ℂ) / 2) (-((m : ℂ) / ((n : ℂ) / 2)))) =
      -(m : ℂ) := by
  have hr : (n : ℂ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn.ne') two_ne_zero
  rw [← neg_sub, conformalSpin_kac hβ, mul_div_cancel₀ _ hr]

/-- For any `r, s : ℂ` with `r * s = m`, `Δ_β(P_{(r,s)}) - Δ_β(P_{(r,-s)}) = -m`. -/
theorem conformalSpin_kac_of_mul_eq_int {β r s : ℂ} {m : ℤ} (hβ : β ≠ 0)
    (hrs : r * s = (m : ℂ)) :
    conformalDimBeta β (kacMomentum β r s) - conformalDimBeta β (kacMomentum β r (-s)) =
      -(m : ℂ) := by
  rw [← hrs, ← neg_sub, conformalSpin_kac hβ r s]

/-- Conformal spin of any non-diagonal bulk field in `IsNonDiagKac` is an integer. -/
theorem IsNonDiagKac.spin_eq_int {β r s : ℂ} (hβ : β ≠ 0) (h : IsNonDiagKac r s) :
    ∃ m : ℤ, conformalDimBeta β (kacMomentum β r s) -
      conformalDimBeta β (kacMomentum β r (-s)) = -(m : ℂ) := by
  rcases h with ⟨_, m, hrs⟩
  exact ⟨m, conformalSpin_kac_of_mul_eq_int hβ hrs⟩

/-- Negating both Kac indices negates the Kac momentum. -/
theorem kacMomentum_neg (β r s : ℂ) :
    kacMomentum β (-r) (-s) = -kacMomentum β r s := by
  simp only [kacMomentum_apply]
  ring

/-- Inverting `β` swaps and negates the Kac indices. -/
theorem kacMomentum_inv (β r s : ℂ) :
    kacMomentum β⁻¹ r s = -kacMomentum β s r := by
  simp only [kacMomentum_apply, inv_inv]
  ring

/-- Inverting `β` while swapping and negating indices leaves `kacMomentum` invariant. -/
theorem kacMomentum_inv_neg (β r s : ℂ) :
    kacMomentum β⁻¹ (-s) (-r) = kacMomentum β r s := by
  rw [kacMomentum_inv, kacMomentum_neg, neg_neg]

/-- Kac momentum at `r = 0`. -/
theorem kacMomentum_zero_left (β s : ℂ) :
    kacMomentum β 0 s = -β⁻¹ * s / 2 := by
  simp only [kacMomentum_apply]
  ring

/-- Shifting `P_{(r,s)}` by `+(2β)⁻¹` decrements `s` by `1`. -/
theorem kacMomentum_add_shift (β r s : ℂ) :
    kacMomentum β r s + (2 * β)⁻¹ = kacMomentum β r (s - 1) := by
  simp only [kacMomentum_apply, mul_inv]
  ring

/-- Shifting `P_{(r,s)}` by `-(2β)⁻¹` increments `s` by `1`. -/
theorem kacMomentum_sub_shift (β r s : ℂ) :
    kacMomentum β r s - (2 * β)⁻¹ = kacMomentum β r (s + 1) := by
  simp only [kacMomentum_apply, mul_inv]
  ring

/-- Shifting `P_{(r,s)}` by `+β/2` increments `r` by `1`. -/
theorem kacMomentum_add_half_beta (β r s : ℂ) :
    kacMomentum β r s + β / 2 = kacMomentum β (r + 1) s := by
  simp only [kacMomentum_apply]
  ring

/-- Shifting `P_{(r,s)}` by `-β/2` decrements `r` by `1`. -/
theorem kacMomentum_sub_half_beta (β r s : ℂ) :
    kacMomentum β r s - β / 2 = kacMomentum β (r - 1) s := by
  simp only [kacMomentum_apply]
  ring

/-- Loop weight `w(P) = 2 cos(2π P β)` for a loop surrounding a diagonal field `V_P`
(`\eqref{nwp}`). -/
def loopWeightOfMomentum (β P : ℂ) : ℂ :=
  2 * Complex.cos (2 * ↑π * P * β)

/-- Defining equation for `loopWeightOfMomentum`. -/
theorem loopWeightOfMomentum_def :
    loopWeightOfMomentum = fun β P : ℂ ↦ 2 * Complex.cos (2 * ↑π * P * β) := by
  rfl

/-- Evaluation formula for `loopWeightOfMomentum`. -/
@[simp]
theorem loopWeightOfMomentum_apply (β P : ℂ) :
    loopWeightOfMomentum β P = 2 * Complex.cos (2 * ↑π * P * β) := by
  rfl

/-- Loop weight `w(P)` is even in the momentum `P`. -/
theorem loopWeightOfMomentum_neg (β P : ℂ) :
    loopWeightOfMomentum β (-P) = loopWeightOfMomentum β P := by
  simp only [loopWeightOfMomentum_apply, mul_neg, neg_mul, Complex.cos_neg]

/-- Loop weight `w(P)` is invariant under interchiral shifts `P ↦ P + k β⁻¹`. -/
theorem loopWeightOfMomentum_add_int_mul_beta_inv {β : ℂ} (hβ : β ≠ 0) (P : ℂ) (k : ℤ) :
    loopWeightOfMomentum β (P + k * β⁻¹) = loopWeightOfMomentum β P := by
  simp only [loopWeightOfMomentum_apply]
  have harg : 2 * ↑π * (P + (k : ℂ) * β⁻¹) * β = 2 * ↑π * P * β + k * (2 * ↑π) := by
    field_simp [hβ]
  rw [harg, Complex.cos_periodic.int_mul]

/-- Empty-loop weight `n = w(P_{(1,1)}) = -2 cos(πβ²)` (`\eqref{nwp}`). -/
theorem loopWeightOfMomentum_kac_one_one {β : ℂ} (hβ : β ≠ 0) :
    loopWeightOfMomentum β (kacMomentum β 1 1) = -2 * Complex.cos (↑π * β ^ 2) := by
  have harg : 2 * ↑π * kacMomentum β 1 1 * β = ↑π * β ^ 2 - ↑π := by
    rw [kacMomentum_apply]
    field_simp [hβ]
  rw [loopWeightOfMomentum_apply, harg, Complex.cos_sub_pi]
  ring

/-! ### Sphere 4-point degenerate fusion and field renormalization -/

/-- Unified diagonal degenerate fusion matrix element `f_P^ε` for `ε = ±1`
(`diag_bdy.tex:677`). -/
def diagFusion (β P ε : ℂ) : ℂ :=
  Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (1 + ε * (2 * P * β⁻¹)) /
    (Complex.Gamma ((β ^ 2)⁻¹) * Complex.Gamma ((β ^ 2)⁻¹ + ε * (2 * P * β⁻¹)))

/-- Defining equation for `diagFusion`. -/
theorem diagFusion_def :
    diagFusion = fun β P ε : ℂ ↦
      Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (1 + ε * (2 * P * β⁻¹)) /
        (Complex.Gamma ((β ^ 2)⁻¹) * Complex.Gamma ((β ^ 2)⁻¹ + ε * (2 * P * β⁻¹))) := by
  rfl

/-- Evaluation formula for `diagFusion`. -/
@[simp]
theorem diagFusion_apply (β P ε : ℂ) :
    diagFusion β P ε =
      Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (1 + ε * (2 * P * β⁻¹)) /
        (Complex.Gamma ((β ^ 2)⁻¹) * Complex.Gamma ((β ^ 2)⁻¹ + ε * (2 * P * β⁻¹))) := by
  rfl

/-- Plus-branch diagonal degenerate fusion matrix element `f_P^+`. -/
def diagFusionPlus (β P : ℂ) : ℂ :=
  diagFusion β P 1

/-- Defining equation for `diagFusionPlus`. -/
theorem diagFusionPlus_def :
    diagFusionPlus = fun β P : ℂ ↦ diagFusion β P 1 := by
  rfl

/-- Evaluation formula for `diagFusionPlus`. -/
@[simp]
theorem diagFusionPlus_apply (β P : ℂ) :
    diagFusionPlus β P = diagFusion β P 1 := by
  rfl

/-- Expanded Gamma-function form of `diagFusionPlus`. -/
theorem diagFusionPlus_eq (β P : ℂ) :
    diagFusionPlus β P =
      Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (1 + 2 * P * β⁻¹) /
        (Complex.Gamma ((β ^ 2)⁻¹) * Complex.Gamma ((β ^ 2)⁻¹ + 2 * P * β⁻¹)) := by
  simp only [diagFusionPlus_apply, diagFusion_apply, one_mul]

/-- Minus-branch diagonal degenerate fusion matrix element `f_P^-`. -/
def diagFusionMinus (β P : ℂ) : ℂ :=
  diagFusion β P (-1)

/-- Defining equation for `diagFusionMinus`. -/
theorem diagFusionMinus_def :
    diagFusionMinus = fun β P : ℂ ↦ diagFusion β P (-1) := by
  rfl

/-- Evaluation formula for `diagFusionMinus`. -/
@[simp]
theorem diagFusionMinus_apply (β P : ℂ) :
    diagFusionMinus β P = diagFusion β P (-1) := by
  rfl

/-- Expanded Gamma-function form of `diagFusionMinus`. -/
theorem diagFusionMinus_eq (β P : ℂ) :
    diagFusionMinus β P =
      Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (1 - 2 * P * β⁻¹) /
        (Complex.Gamma ((β ^ 2)⁻¹) * Complex.Gamma ((β ^ 2)⁻¹ - 2 * P * β⁻¹)) := by
  simp only [diagFusionMinus_apply, diagFusion_apply, neg_one_mul, ← sub_eq_add_neg]

/-- Negating the momentum `P` negates the sign `ε` in `diagFusion`. -/
theorem diagFusion_neg_momentum (β P ε : ℂ) :
    diagFusion β (-P) ε = diagFusion β P (-ε) := by
  simp only [diagFusion_apply, mul_neg, neg_mul]

/-- Negating `P` swaps `diagFusionPlus` and `diagFusionMinus`. -/
theorem diagFusionPlus_neg (β P : ℂ) :
    diagFusionPlus β (-P) = diagFusionMinus β P :=
  diagFusion_neg_momentum β P 1

/-- Field renormalization factor `λ_P(β)` for diagonal bulk fields (`\eqref{eq:diag rescale}`). -/
def fieldRenorm (β : ℝ) (P : ℂ) : ℂ :=
  (128 * P / ((β : ℂ) - (β : ℂ)⁻¹)) *
    ((Complex.sin (2 * ↑π * P * (β : ℂ)) * Complex.doubleGamma β (2 * P) *
        Complex.doubleGamma β (β : ℂ) ^ 2 /
      (Complex.sin (↑π * (β : ℂ) ^ 2) * Complex.doubleGamma β (2 * (β : ℂ)))) *
     (Complex.sin (2 * ↑π * P * (β : ℂ)⁻¹) * Complex.doubleGamma β (-2 * P) *
        Complex.doubleGamma β ((β : ℂ)⁻¹) ^ 2 /
      (Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) * Complex.doubleGamma β (2 * (β : ℂ)⁻¹))))

/-- Defining equation for `fieldRenorm`. -/
theorem fieldRenorm_def :
    fieldRenorm = fun (β : ℝ) (P : ℂ) ↦
      (128 * P / ((β : ℂ) - (β : ℂ)⁻¹)) *
        ((Complex.sin (2 * ↑π * P * (β : ℂ)) * Complex.doubleGamma β (2 * P) *
            Complex.doubleGamma β (β : ℂ) ^ 2 /
          (Complex.sin (↑π * (β : ℂ) ^ 2) * Complex.doubleGamma β (2 * (β : ℂ)))) *
         (Complex.sin (2 * ↑π * P * (β : ℂ)⁻¹) * Complex.doubleGamma β (-2 * P) *
            Complex.doubleGamma β ((β : ℂ)⁻¹) ^ 2 /
          (Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) * Complex.doubleGamma β (2 * (β : ℂ)⁻¹)))) := by
  rfl

/-- Evaluation formula for `fieldRenorm`. -/
@[simp]
theorem fieldRenorm_apply (β : ℝ) (P : ℂ) :
    fieldRenorm β P =
      (128 * P / ((β : ℂ) - (β : ℂ)⁻¹)) *
        ((Complex.sin (2 * ↑π * P * (β : ℂ)) * Complex.doubleGamma β (2 * P) *
            Complex.doubleGamma β (β : ℂ) ^ 2 /
          (Complex.sin (↑π * (β : ℂ) ^ 2) * Complex.doubleGamma β (2 * (β : ℂ)))) *
         (Complex.sin (2 * ↑π * P * (β : ℂ)⁻¹) * Complex.doubleGamma β (-2 * P) *
            Complex.doubleGamma β ((β : ℂ)⁻¹) ^ 2 /
          (Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) * Complex.doubleGamma β (2 * (β : ℂ)⁻¹)))) := by
  rfl

/-- Degenerate field renormalization factor `λ_{\langle 1,2\rangle}` (`\eqref{eq:scaling}`). -/
def fieldRenormOneTwo (β : ℂ) : ℂ :=
  -(4 * (Real.sqrt Real.pi : ℂ) * (4 * β) ^ (-4 * (β ^ 2)⁻¹)) /
    Complex.Gamma ((β ^ 2)⁻¹ - 1 / 2)

/-- Defining equation for `fieldRenormOneTwo`. -/
theorem fieldRenormOneTwo_def :
    fieldRenormOneTwo = fun β : ℂ ↦
      -(4 * (Real.sqrt Real.pi : ℂ) * (4 * β) ^ (-4 * (β ^ 2)⁻¹)) /
        Complex.Gamma ((β ^ 2)⁻¹ - 1 / 2) := by
  rfl

/-- Evaluation formula for `fieldRenormOneTwo`. -/
@[simp]
theorem fieldRenormOneTwo_apply (β : ℂ) :
    fieldRenormOneTwo β =
      -(4 * (Real.sqrt Real.pi : ℂ) * (4 * β) ^ (-4 * (β ^ 2)⁻¹)) /
        Complex.Gamma ((β ^ 2)⁻¹ - 1 / 2) := by
  rfl

/-- `fieldRenormOneTwo β` is nonzero whenever `β ≠ 0` and `β⁻² - 1/2 ∉ -ℕ`. -/
theorem fieldRenormOneTwo_ne_zero {β : ℂ} (hβ : β ≠ 0)
    (hΓ : ∀ n : ℕ, (β ^ 2)⁻¹ - 1 / 2 ≠ -(n : ℂ)) :
    fieldRenormOneTwo β ≠ 0 := by
  rw [fieldRenormOneTwo_apply]
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hbase : 4 * β ≠ 0 := mul_ne_zero (by norm_num) hβ
  have hcpow : (4 * β) ^ (-4 * (β ^ 2)⁻¹) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hbase)
  have hnum : -(4 * (Real.sqrt Real.pi : ℂ) * (4 * β) ^ (-4 * (β ^ 2)⁻¹)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hsqrt) hcpow)
  exact div_ne_zero hnum (Complex.Gamma_ne_zero hΓ)

/-- Field renormalization `λ_P` is odd in the momentum `P` (`\eqref{odd}`). -/
theorem fieldRenorm_neg (β : ℝ) (P : ℂ) :
    fieldRenorm β (-P) = -fieldRenorm β P := by
  simp only [fieldRenorm_apply, mul_neg, neg_mul, Complex.sin_neg, neg_neg]
  ring

/-- Field renormalization `λ_P` is anti-invariant under `β ↦ β⁻¹`: `λ_P(β⁻¹) = -λ_P(β)`. -/
theorem fieldRenorm_inv (β : ℝ) (P : ℂ) :
    fieldRenorm β⁻¹ P = -fieldRenorm β P := by
  simp only [fieldRenorm_apply, Complex.ofReal_inv, inv_inv, inv_pow, Complex.doubleGamma_inv]
  rw [← neg_sub (β : ℂ) (β : ℂ)⁻¹, div_neg]
  ring

/-- The ratio `λ_{P₁} / λ_{P₂}` is invariant under `β ↦ β⁻¹` (recovering the ratio invariance
needed for the `V^d_{\langle 2,1\rangle}` shift equation at `diag_bdy.tex:705–707`). -/
theorem fieldRenorm_ratio_inv (β : ℝ) (P₁ P₂ : ℂ) :
    fieldRenorm β⁻¹ P₁ / fieldRenorm β⁻¹ P₂ = fieldRenorm β P₁ / fieldRenorm β P₂ := by
  rw [fieldRenorm_inv, fieldRenorm_inv, neg_div_neg_eq]

private theorem doubleGamma_ofReal_ne_zero {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    Complex.doubleGamma b (x : ℂ) ≠ 0 := by
  rw [← Real.doubleGamma_ofReal]
  exact Complex.ofReal_ne_zero.mpr (Real.doubleGamma_pos hb hx).ne'

private theorem complex_sin_mul_pi_ne_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Complex.sin ((c * Real.pi : ℝ) : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_sin, Complex.ofReal_ne_zero]
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hc0 Real.pi_pos) (by nlinarith [Real.pi_pos])).ne'

/-- Explicit counterexample at `β = 3/4, P = 1/10` refuting literal `β ↦ β⁻¹` invariance of
`λ_P` (`diag_bdy.tex:705`), since `λ_P(β⁻¹) = -λ_P(β)` and `λ_P(β) ≠ 0`. -/
theorem fieldRenorm_inv_counterexample :
    fieldRenorm (3 / 4 : ℝ)⁻¹ (1 / 10) ≠ fieldRenorm (3 / 4 : ℝ) (1 / 10) := by
  have hpref : (128 * (1 / 10 : ℂ) / (((3 / 4 : ℝ) : ℂ) - ((3 / 4 : ℝ) : ℂ)⁻¹)) ≠ 0 := by
    norm_num
  have hs1 : Complex.sin (2 * ↑π * (1 / 10 : ℂ) * ((3 / 4 : ℝ) : ℂ)) ≠ 0 := by
    have harg : 2 * ↑π * (1 / 10 : ℂ) * ((3 / 4 : ℝ) : ℂ) = (((3 / 20 : ℝ) * Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact complex_sin_mul_pi_ne_zero (by norm_num) (by norm_num)
  have hs2 : Complex.sin (2 * ↑π * (1 / 10 : ℂ) * ((3 / 4 : ℝ) : ℂ)⁻¹) ≠ 0 := by
    have harg : 2 * ↑π * (1 / 10 : ℂ) * ((3 / 4 : ℝ) : ℂ)⁻¹ =
        (((4 / 15 : ℝ) * Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact complex_sin_mul_pi_ne_zero (by norm_num) (by norm_num)
  have hs3 : Complex.sin (↑π * ((3 / 4 : ℝ) : ℂ) ^ 2) ≠ 0 := by
    have harg : ↑π * ((3 / 4 : ℝ) : ℂ) ^ 2 = (((9 / 16 : ℝ) * Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact complex_sin_mul_pi_ne_zero (by norm_num) (by norm_num)
  have hs4 : Complex.sin (↑π * (((3 / 4 : ℝ) : ℂ) ^ 2)⁻¹) ≠ 0 := by
    have harg : ↑π * (((3 / 4 : ℝ) : ℂ) ^ 2)⁻¹ = (((7 / 9 : ℝ) * Real.pi : ℝ) : ℂ) + ↑π := by
      push_cast
      ring
    rw [harg, Complex.sin_add_pi, neg_ne_zero]
    exact complex_sin_mul_pi_ne_zero (by norm_num) (by norm_num)
  have hg_pos1 : Complex.doubleGamma (3 / 4 : ℝ) (2 * (1 / 10 : ℂ)) ≠ 0 := by
    have harg : (2 * (1 / 10 : ℂ)) = ((1 / 5 : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    exact doubleGamma_ofReal_ne_zero (by norm_num) (by norm_num)
  have hg_pos2 : Complex.doubleGamma (3 / 4 : ℝ) ((3 / 4 : ℝ) : ℂ) ≠ 0 :=
    doubleGamma_ofReal_ne_zero (by norm_num) (by norm_num)
  have hg_pos3 : Complex.doubleGamma (3 / 4 : ℝ) (2 * ((3 / 4 : ℝ) : ℂ)) ≠ 0 := by
    have harg : 2 * ((3 / 4 : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    exact doubleGamma_ofReal_ne_zero (by norm_num) (by norm_num)
  have hg_pos4 : Complex.doubleGamma (3 / 4 : ℝ) (((3 / 4 : ℝ) : ℂ)⁻¹) ≠ 0 := by
    have harg : ((3 / 4 : ℝ) : ℂ)⁻¹ = ((4 / 3 : ℝ) : ℂ) := by push_cast; norm_num
    rw [harg]
    exact doubleGamma_ofReal_ne_zero (by norm_num) (by norm_num)
  have hg_pos5 : Complex.doubleGamma (3 / 4 : ℝ) (2 * ((3 / 4 : ℝ) : ℂ)⁻¹) ≠ 0 := by
    have harg : 2 * ((3 / 4 : ℝ) : ℂ)⁻¹ = ((8 / 3 : ℝ) : ℂ) := by push_cast; norm_num
    rw [harg]
    exact doubleGamma_ofReal_ne_zero (by norm_num) (by norm_num)
  have hg_neg : Complex.doubleGamma (3 / 4 : ℝ) (-2 * (1 / 10 : ℂ)) ≠ 0 := by
    refine Complex.doubleGamma_ne_zero (by norm_num) fun m n heq ↦ ?_
    have hre := congrArg Complex.re heq
    norm_num at hre
    rcases m with _ | m <;> rcases n with _ | n
    · norm_num at hre
    · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
  have hfr : fieldRenorm (3 / 4 : ℝ) (1 / 10) ≠ 0 := by
    rw [fieldRenorm_apply]
    refine mul_ne_zero hpref (mul_ne_zero ?_ ?_)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero hs1 hg_pos1) (pow_ne_zero 2 hg_pos2))
        (mul_ne_zero hs3 hg_pos3)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero hs2 hg_neg) (pow_ne_zero 2 hg_pos4))
        (mul_ne_zero hs4 hg_pos5)
  intro heq
  rw [fieldRenorm_inv] at heq
  have h2 : (2 : ℂ) * fieldRenorm (3 / 4 : ℝ) (1 / 10) = 0 := by
    linear_combination -heq
  exact hfr ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Under `B_{\langle 1,1\rangle} = 1` and `C_P^± f_P^± = 1`, the sphere 4-point crossing shift
equation simplifies to `B_{\langle 1,2\rangle} B_P = B_{P + (2β)⁻¹} + B_{P - (2β)⁻¹}`. -/
theorem sphereTwoPoint_shift_of_diagAux
    {β P B11 B12 Cplus Cminus : ℂ} {B : ℂ → ℂ}
    (hB11 : B11 = 1)
    (hplus : Cplus * diagFusionPlus β P = 1)
    (hminus : Cminus * diagFusionMinus β P = 1)
    (hcross : B12 * B P / B11 =
      (Cplus * diagFusionPlus β P) ^ 2 * B (P + (2 * β)⁻¹) +
        (Cminus * diagFusionMinus β P) ^ 2 * B (P - (2 * β)⁻¹)) :
    B12 * B P = B (P + (2 * β)⁻¹) + B (P - (2 * β)⁻¹) := by
  rw [hB11, div_one, hplus, hminus, one_pow, one_mul, one_mul] at hcross
  exact hcross

/-- Variant of `sphereTwoPoint_shift_of_diagAux` assuming `C_P^± = (f_P^±)⁻¹` and `f_P^± ≠ 0`. -/
theorem sphereTwoPoint_shift_of_diagAux_inv
    {β P B11 B12 : ℂ} {B : ℂ → ℂ}
    (hB11 : B11 = 1)
    (hfplus : diagFusionPlus β P ≠ 0)
    (hfminus : diagFusionMinus β P ≠ 0)
    (hcross : B12 * B P / B11 =
      ((diagFusionPlus β P)⁻¹ * diagFusionPlus β P) ^ 2 * B (P + (2 * β)⁻¹) +
        ((diagFusionMinus β P)⁻¹ * diagFusionMinus β P) ^ 2 * B (P - (2 * β)⁻¹)) :
    B12 * B P = B (P + (2 * β)⁻¹) + B (P - (2 * β)⁻¹) :=
  sphereTwoPoint_shift_of_diagAux hB11 (inv_mul_cancel₀ hfplus) (inv_mul_cancel₀ hfminus) hcross

/-! ### Sphere 2-point structure constants -/

/-- Sphere two-point structure constant `B_P(β)` for diagonal fields. -/
def sphereTwoPoint (β P : ℂ) : ℂ :=
  -((Complex.sin (2 * ↑π * β * P) * Complex.sin (2 * ↑π * β⁻¹ * P)) /
    (Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹)))

/-- Defining equation for `sphereTwoPoint`. -/
theorem sphereTwoPoint_def :
    sphereTwoPoint = fun β P : ℂ ↦
      -((Complex.sin (2 * ↑π * β * P) * Complex.sin (2 * ↑π * β⁻¹ * P)) /
        (Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹))) := by
  rfl

/-- Evaluation formula for `sphereTwoPoint`. -/
@[simp]
theorem sphereTwoPoint_apply (β P : ℂ) :
    sphereTwoPoint β P =
      -((Complex.sin (2 * ↑π * β * P) * Complex.sin (2 * ↑π * β⁻¹ * P)) /
        (Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹))) := by
  rfl

/-- Degenerate sphere two-point constant `B_{\langle 2,1\rangle} = -2 cos(πβ²)`. -/
def sphereTwoPointTwoOne (β : ℂ) : ℂ :=
  -2 * Complex.cos (↑π * β ^ 2)

/-- Defining equation for `sphereTwoPointTwoOne`. -/
theorem sphereTwoPointTwoOne_def :
    sphereTwoPointTwoOne = fun β : ℂ ↦ -2 * Complex.cos (↑π * β ^ 2) := by
  rfl

/-- Evaluation formula for `sphereTwoPointTwoOne`. -/
@[simp]
theorem sphereTwoPointTwoOne_apply (β : ℂ) :
    sphereTwoPointTwoOne β = -2 * Complex.cos (↑π * β ^ 2) := by
  rfl

/-- Degenerate sphere two-point constant `B_{\langle 1,2\rangle} = -2 cos(πβ⁻²)`. -/
def sphereTwoPointOneTwo (β : ℂ) : ℂ :=
  -2 * Complex.cos (↑π * (β ^ 2)⁻¹)

/-- Defining equation for `sphereTwoPointOneTwo`. -/
theorem sphereTwoPointOneTwo_def :
    sphereTwoPointOneTwo = fun β : ℂ ↦ -2 * Complex.cos (↑π * (β ^ 2)⁻¹) := by
  rfl

/-- Evaluation formula for `sphereTwoPointOneTwo`. -/
@[simp]
theorem sphereTwoPointOneTwo_apply (β : ℂ) :
    sphereTwoPointOneTwo β = -2 * Complex.cos (↑π * (β ^ 2)⁻¹) := by
  rfl

/-- Duality relating `B_{\langle 1,2\rangle}(β)` and `B_{\langle 2,1\rangle}(β⁻¹)`. -/
theorem sphereTwoPointOneTwo_eq_twoOne_inv (β : ℂ) :
    sphereTwoPointOneTwo β = sphereTwoPointTwoOne β⁻¹ := by
  simp only [sphereTwoPointOneTwo_apply, sphereTwoPointTwoOne_apply, inv_pow]

/-- Sphere two-point structure constant `B_P` is even in `P`. -/
theorem sphereTwoPoint_neg (β P : ℂ) :
    sphereTwoPoint β (-P) = sphereTwoPoint β P := by
  simp only [sphereTwoPoint_apply, mul_neg, Complex.sin_neg]
  ring

/-- Sphere two-point structure constant `B_P` is invariant under `β ↦ β⁻¹`. -/
theorem sphereTwoPoint_inv (β P : ℂ) :
    sphereTwoPoint β⁻¹ P = sphereTwoPoint β P := by
  simp only [sphereTwoPoint_apply, inv_inv, inv_pow]
  rw [mul_comm (Complex.sin (2 * ↑π * β⁻¹ * P)), mul_comm (Complex.sin (↑π * (β ^ 2)⁻¹))]

/-- Normalization `B_{P_{(1,1)}} = 1` away from denominator zeros. -/
theorem sphereTwoPoint_one_one {β : ℂ} (hβ : β ≠ 0)
    (hs1 : Complex.sin (↑π * β ^ 2) ≠ 0)
    (hs2 : Complex.sin (↑π * (β ^ 2)⁻¹) ≠ 0) :
    sphereTwoPoint β (kacMomentum β 1 1) = 1 := by
  have h1 : 2 * ↑π * β * kacMomentum β 1 1 = ↑π * β ^ 2 - ↑π := by
    rw [kacMomentum_apply]
    field_simp [hβ]
  have h2 : 2 * ↑π * β⁻¹ * kacMomentum β 1 1 = ↑π - ↑π * (β ^ 2)⁻¹ := by
    rw [kacMomentum_apply]
    field_simp [hβ]
  rw [sphereTwoPoint_apply, h1, h2, Complex.sin_sub_pi, Complex.sin_pi_sub,
    neg_mul, neg_div, neg_neg, div_self (mul_ne_zero hs1 hs2)]

/-- Specialization `B_{P_{(2,1)}} = B_{\langle 2,1\rangle}` away from denominator zeros. -/
theorem sphereTwoPoint_two_one {β : ℂ} (hβ : β ≠ 0)
    (hs1 : Complex.sin (↑π * β ^ 2) ≠ 0)
    (hs2 : Complex.sin (↑π * (β ^ 2)⁻¹) ≠ 0) :
    sphereTwoPoint β (kacMomentum β 2 1) = sphereTwoPointTwoOne β := by
  have h1 : 2 * ↑π * β * kacMomentum β 2 1 = 2 * (↑π * β ^ 2) - ↑π := by
    rw [kacMomentum_apply]
    field_simp [hβ]
  have h2 : 2 * ↑π * β⁻¹ * kacMomentum β 2 1 = 2 * ↑π - ↑π * (β ^ 2)⁻¹ := by
    rw [kacMomentum_apply]
    field_simp [hβ]
  rw [sphereTwoPoint_apply, sphereTwoPointTwoOne_apply, h1, h2, Complex.sin_sub_pi,
    Complex.sin_two_mul, Complex.sin_two_pi_sub]
  have hnum : -(2 * Complex.sin (↑π * β ^ 2) * Complex.cos (↑π * β ^ 2)) *
      -Complex.sin (↑π * (β ^ 2)⁻¹) =
      2 * Complex.cos (↑π * β ^ 2) *
        (Complex.sin (↑π * β ^ 2) * Complex.sin (↑π * (β ^ 2)⁻¹)) := by
    ring
  rw [hnum, mul_div_cancel_right₀ _ (mul_ne_zero hs1 hs2)]
  ring

/-- Specialization `B_{P_{(1,2)}} = B_{\langle 1,2\rangle}` away from denominator zeros. -/
theorem sphereTwoPoint_one_two {β : ℂ} (hβ : β ≠ 0)
    (hs1 : Complex.sin (↑π * β ^ 2) ≠ 0)
    (hs2 : Complex.sin (↑π * (β ^ 2)⁻¹) ≠ 0) :
    sphereTwoPoint β (kacMomentum β 1 2) = sphereTwoPointOneTwo β := by
  have hmem : kacMomentum β 1 2 = -kacMomentum β⁻¹ 2 1 := by
    rw [kacMomentum_inv, neg_neg]
  rw [hmem, sphereTwoPoint_neg, ← sphereTwoPoint_inv, sphereTwoPointOneTwo_eq_twoOne_inv]
  refine sphereTwoPoint_two_one (inv_ne_zero hβ) ?_ ?_
  · simpa only [inv_pow] using hs2
  · simpa only [inv_pow, inv_inv] using hs1

/-- First shift equation `B_{\langle 2,1\rangle} B_P = B_{P + β/2} + B_{P - β/2}`. -/
theorem sphereTwoPoint_shift_beta {β : ℂ} (hβ : β ≠ 0) (P : ℂ) :
    sphereTwoPointTwoOne β * sphereTwoPoint β P =
      sphereTwoPoint β (P + β / 2) + sphereTwoPoint β (P - β / 2) := by
  have hplus1 : 2 * ↑π * β * (P + β / 2) = 2 * ↑π * β * P + ↑π * β ^ 2 := by ring
  have hminus1 : 2 * ↑π * β * (P - β / 2) = 2 * ↑π * β * P - ↑π * β ^ 2 := by ring
  have hplus2 : 2 * ↑π * β⁻¹ * (P + β / 2) = 2 * ↑π * β⁻¹ * P + ↑π := by
    field_simp [hβ]
  have hminus2 : 2 * ↑π * β⁻¹ * (P - β / 2) = 2 * ↑π * β⁻¹ * P - ↑π := by
    field_simp [hβ]
  rw [sphereTwoPointTwoOne_apply, sphereTwoPoint_apply, sphereTwoPoint_apply,
    sphereTwoPoint_apply, hplus1, hminus1, hplus2, hminus2, Complex.sin_add_pi,
    Complex.sin_sub_pi, Complex.sin_add, Complex.sin_sub]
  ring

/-- Second shift equation `B_{\langle 1,2\rangle} B_P = B_{P + (2β)⁻¹} + B_{P - (2β)⁻¹}`. -/
theorem sphereTwoPoint_shift_beta_inv {β : ℂ} (hβ : β ≠ 0) (P : ℂ) :
    sphereTwoPointOneTwo β * sphereTwoPoint β P =
      sphereTwoPoint β (P + (2 * β)⁻¹) + sphereTwoPoint β (P - (2 * β)⁻¹) := by
  have hshift : β⁻¹ / 2 = (2 * β)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, mul_comm]
  have h := sphereTwoPoint_shift_beta (inv_ne_zero hβ) P
  simp_rw [sphereTwoPoint_inv, ← sphereTwoPointOneTwo_eq_twoOne_inv, hshift] at h
  exact h

/-! ### Non-diagonal boundary dichotomy and fusion elements -/

/-- Non-diagonal degenerate fusion matrix element `f_{(r,s)}^\pm` (`sgn = 1` or `-1`). -/
def nonDiagFusion (β r s sgn : ℂ) : ℂ :=
  Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (1 - sgn * (2 * kacMomentum β r s * β⁻¹)) /
    (Complex.Gamma ((β ^ 2)⁻¹ - sgn * r) * Complex.Gamma ((1 + sgn * s) * (β ^ 2)⁻¹))

/-- Defining equation for `nonDiagFusion`. -/
theorem nonDiagFusion_def :
    nonDiagFusion = fun β r s sgn : ℂ ↦
      Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) *
          Complex.Gamma (1 - sgn * (2 * kacMomentum β r s * β⁻¹)) /
        (Complex.Gamma ((β ^ 2)⁻¹ - sgn * r) * Complex.Gamma ((1 + sgn * s) * (β ^ 2)⁻¹)) := by
  rfl

/-- Evaluation formula for `nonDiagFusion`. -/
@[simp]
theorem nonDiagFusion_apply (β r s sgn : ℂ) :
    nonDiagFusion β r s sgn =
      Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) *
          Complex.Gamma (1 - sgn * (2 * kacMomentum β r s * β⁻¹)) /
        (Complex.Gamma ((β ^ 2)⁻¹ - sgn * r) * Complex.Gamma ((1 + sgn * s) * (β ^ 2)⁻¹)) := by
  rfl

/-- Substituting `(r, s) = (0, 2Pβ)` in `nonDiagFusion` (`\eqref{eq:nondiagF}`) recovers the
diagonal degenerate fusion element `diagFusion` (`diag_bdy.tex:677`). -/
theorem nonDiagFusion_zero_left {β : ℂ} (hβ : β ≠ 0) (P ε : ℂ) :
    nonDiagFusion β 0 (2 * P * β) ε = diagFusion β P ε := by
  have h1 : 1 - ε * (2 * kacMomentum β 0 (2 * P * β) * β⁻¹) = 1 + ε * (2 * P * β⁻¹) := by
    rw [kacMomentum_apply]
    field_simp [hβ]
    ring
  have h2 : (1 + ε * (2 * P * β)) * (β ^ 2)⁻¹ = (β ^ 2)⁻¹ + ε * (2 * P * β⁻¹) := by
    field_simp [hβ]
  simp only [nonDiagFusion_apply, diagFusion_apply, mul_zero, sub_zero, h1, h2]

/-- Compatibility polynomial from the two second-order BPZ equations for
`\langle V_{\langle 1,2\rangle}^d \psi_{p_1} \psi_{p_2} \rangle`. -/
def bpzCompatibilityPoly (β p₁ p₂ : ℂ) : ℂ :=
  (p₁ + p₂) * (p₁ - p₂) *
    ((p₁ + p₂ + β⁻¹) * (p₁ + p₂ - β⁻¹) * (p₁ - p₂ + β⁻¹) * (p₁ - p₂ - β⁻¹))

/-- Defining equation for `bpzCompatibilityPoly`. -/
theorem bpzCompatibilityPoly_def :
    bpzCompatibilityPoly = fun β p₁ p₂ : ℂ ↦
      (p₁ + p₂) * (p₁ - p₂) *
        ((p₁ + p₂ + β⁻¹) * (p₁ + p₂ - β⁻¹) * (p₁ - p₂ + β⁻¹) * (p₁ - p₂ - β⁻¹)) := by
  rfl

/-- Evaluation formula for `bpzCompatibilityPoly`. -/
@[simp]
theorem bpzCompatibilityPoly_apply (β p₁ p₂ : ℂ) :
    bpzCompatibilityPoly β p₁ p₂ =
      (p₁ + p₂) * (p₁ - p₂) *
        ((p₁ + p₂ + β⁻¹) * (p₁ + p₂ - β⁻¹) * (p₁ - p₂ + β⁻¹) * (p₁ - p₂ - β⁻¹)) := by
  rfl

/-- Difference-of-squares factorization of `bpzCompatibilityPoly`. -/
theorem bpzCompatibilityPoly_eq_sq (β p₁ p₂ : ℂ) :
    bpzCompatibilityPoly β p₁ p₂ =
      (p₁ ^ 2 - p₂ ^ 2) * ((p₁ + p₂) ^ 2 - (β ^ 2)⁻¹) * ((p₁ - p₂) ^ 2 - (β ^ 2)⁻¹) := by
  rw [bpzCompatibilityPoly_apply, ← inv_pow]
  ring

/-- Root characterization of the BPZ compatibility polynomial. -/
theorem bpzCompatibilityPoly_eq_zero_iff (β p₁ p₂ : ℂ) :
    bpzCompatibilityPoly β p₁ p₂ = 0 ↔
      p₁ = -p₂ ∨ p₁ = p₂ ∨ p₁ + p₂ = -β⁻¹ ∨ p₁ + p₂ = β⁻¹ ∨
        p₁ - p₂ = -β⁻¹ ∨ p₁ - p₂ = β⁻¹ := by
  rw [bpzCompatibilityPoly_apply]
  simp only [mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]
  tauto

/-- Conformal invariance and the `s = 0` shift equation force `μ * \langle V_{(r,0)}\rangle = 0`
for all `r ≠ 0`. -/
theorem nonDiag_onePoint_mul_eq_zero
    {μ : ℂ} {cPlus cMinus : ℂ → ℂ} {V_nd : ℂ → ℂ → ℂ}
    (hconf : ∀ r s : ℂ, r * s ≠ 0 → V_nd r s = 0)
    (hshift : ∀ r : ℂ, μ * V_nd r 0 = cPlus r * V_nd r 1 + cMinus r * V_nd r (-1)) :
    ∀ r : ℂ, r ≠ 0 → μ * V_nd r 0 = 0 := by
  intro r hr
  have h1 : V_nd r 1 = 0 := hconf r 1 (by simpa only [mul_one] using hr)
  have hm1 : V_nd r (-1) = 0 :=
    hconf r (-1) (by simpa only [mul_neg, mul_one, neg_ne_zero] using hr)
  rw [hshift r, h1, hm1, mul_zero, mul_zero, add_zero]

/-- Dichotomy between diagonal (`μ ≠ 0`) and non-diagonal (`∃ r ≠ 0, V_nd r 0 ≠ 0`) boundary
conditions. -/
theorem nonDiag_bdy_dichotomy
    {μ : ℂ} {cPlus cMinus : ℂ → ℂ} {V_nd : ℂ → ℂ → ℂ}
    (hconf : ∀ r s : ℂ, r * s ≠ 0 → V_nd r s = 0)
    (hshift : ∀ r : ℂ, μ * V_nd r 0 = cPlus r * V_nd r 1 + cMinus r * V_nd r (-1)) :
    (μ ≠ 0 → ∀ r : ℂ, r ≠ 0 → V_nd r 0 = 0) ∧
      ((∃ r : ℂ, r ≠ 0 ∧ V_nd r 0 ≠ 0) → μ = 0) := by
  have hmul := nonDiag_onePoint_mul_eq_zero hconf hshift
  refine ⟨fun hμ r hr ↦ ?_, fun ⟨r, hr, hV⟩ ↦ ?_⟩
  · exact (mul_eq_zero.mp (hmul r hr)).resolve_left hμ
  · exact (mul_eq_zero.mp (hmul r hr)).resolve_right hV

/-- Shift-equation specialization at `s = -1`:
`C_{(r,-1)}^+ f_{(r,-1)}^+ \langle V_{(r,0)}\rangle = 0`. -/
theorem nonDiag_shift_compat_neg_one
    {μ : ℂ} {CPlus CMinus : ℂ → ℂ → ℂ} {V_nd : ℂ → ℂ → ℂ} (β : ℂ)
    (hconf : ∀ r s : ℂ, r * s ≠ 0 → V_nd r s = 0)
    (hshift : ∀ r s : ℂ,
      μ * V_nd r s =
        CPlus r s * nonDiagFusion β r s 1 * V_nd r (s + 1) +
          CMinus r s * nonDiagFusion β r s (-1) * V_nd r (s - 1)) :
    ∀ r : ℂ, r ≠ 0 → CPlus r (-1) * nonDiagFusion β r (-1) 1 * V_nd r 0 = 0 := by
  intro r hr
  have hm1 : V_nd r (-1) = 0 :=
    hconf r (-1) (by simpa only [mul_neg, mul_one, neg_ne_zero] using hr)
  have hm2 : V_nd r (-1 - 1) = 0 :=
    hconf r (-1 - 1) (mul_ne_zero hr (by norm_num))
  have hs := hshift r (-1)
  rw [hm1, hm2, mul_zero, mul_zero, add_zero, neg_add_cancel] at hs
  exact hs.symm

/-- Shift-equation specialization at `s = 1`:
`C_{(r,1)}^- f_{(r,1)}^- \langle V_{(r,0)}\rangle = 0`. -/
theorem nonDiag_shift_compat_one
    {μ : ℂ} {CPlus CMinus : ℂ → ℂ → ℂ} {V_nd : ℂ → ℂ → ℂ} (β : ℂ)
    (hconf : ∀ r s : ℂ, r * s ≠ 0 → V_nd r s = 0)
    (hshift : ∀ r s : ℂ,
      μ * V_nd r s =
        CPlus r s * nonDiagFusion β r s 1 * V_nd r (s + 1) +
          CMinus r s * nonDiagFusion β r s (-1) * V_nd r (s - 1)) :
    ∀ r : ℂ, r ≠ 0 → CMinus r 1 * nonDiagFusion β r 1 (-1) * V_nd r 0 = 0 := by
  intro r hr
  have h1 : V_nd r 1 = 0 := hconf r 1 (by simpa only [mul_one] using hr)
  have h2 : V_nd r (1 + 1) = 0 := hconf r (1 + 1) (mul_ne_zero hr (by norm_num))
  have hs := hshift r 1
  rw [h1, h2, mul_zero, mul_zero, zero_add, sub_self] at hs
  exact hs.symm

private theorem tendsto_nonDiagFusion_sgn {β r sgn : ℂ}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hβ : β ≠ 0)
    (hden : Complex.Gamma ((β ^ 2)⁻¹ - sgn * r) ≠ 0)
    (hnum : ∀ n : ℕ, 1 - sgn * r - (β ^ 2)⁻¹ ≠ -(n : ℂ)) :
    Tendsto (fun s' : ℂ ↦ nonDiagFusion β r s' sgn) (𝓝[≠] (-sgn)) (𝓝 0) := by
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hbeta_sq_inv_ne : (β ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hβ)
  let w : ℂ → ℂ := fun s' ↦ (1 + sgn * s') * (β ^ 2)⁻¹
  let u : ℂ → ℂ := fun s' ↦ 1 - sgn * (2 * kacMomentum β r s' * β⁻¹)
  have hw_tend : Tendsto w (𝓝[≠] (-sgn)) (𝓝 0) := by
    have h0 : (1 + sgn * (-sgn)) * (β ^ 2)⁻¹ = 0 := by
      rw [mul_neg, hsgn_sq, add_neg_cancel, zero_mul]
    rw [← h0]
    exact (((continuous_const.add (continuous_const.mul continuous_id)).mul
      continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hw_ne : ∀ᶠ s' in 𝓝[≠] (-sgn), w s' ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs'
    refine mul_ne_zero ?_ hbeta_sq_inv_ne
    intro h0
    apply hs'
    have hmul := congrArg (fun z ↦ sgn * z) h0
    rw [mul_add, mul_one, ← mul_assoc, hsgn_sq, one_mul, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  have hw1_tend : Tendsto (fun s' ↦ Complex.Gamma (w s' + 1)) (𝓝[≠] (-sgn)) (𝓝 1) := by
    have hw_add : Tendsto (fun s' ↦ w s' + 1) (𝓝[≠] (-sgn)) (𝓝 1) := by
      simpa only [zero_add] using hw_tend.add_const 1
    simpa only [Function.comp_def, Complex.Gamma_one] using
      Complex.continuousAt_Gamma_one.tendsto.comp hw_add
  have hw1_ne : ∀ᶠ s' in 𝓝[≠] (-sgn), Complex.Gamma (w s' + 1) ≠ 0 :=
    hw1_tend.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have hu_eq : ∀ s' : ℂ, u s' = 1 - sgn * r + sgn * (β ^ 2)⁻¹ * s' := by
    intro s'
    simp only [u, kacMomentum_apply]
    field_simp [hβ]
    ring
  have hu_lim : u (-sgn) = 1 - sgn * r - (β ^ 2)⁻¹ := by
    rw [hu_eq, mul_neg, mul_comm (sgn * (β ^ 2)⁻¹) sgn, ← mul_assoc, hsgn_sq, one_mul]
    ring
  have hu_tend : Tendsto (fun s' ↦ Complex.Gamma (u s')) (𝓝[≠] (-sgn))
      (𝓝 (Complex.Gamma (1 - sgn * r - (β ^ 2)⁻¹))) := by
    rw [← hu_lim]
    have hcont_u : Continuous u := by
      simp_rw [funext hu_eq]
      exact continuous_const.add (continuous_const.mul continuous_id)
    have hcont_G : ContinuousAt Complex.Gamma (u (-sgn)) := by
      rw [hu_lim]
      exact Complex.continuousAt_Gamma _ hnum
    exact (hcont_G.tendsto.comp hcont_u.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have heq : (fun s' ↦ nonDiagFusion β r s' sgn) =ᶠ[𝓝[≠] (-sgn)]
      fun s' ↦
        (Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (u s') * w s') /
          (Complex.Gamma ((β ^ 2)⁻¹ - sgn * r) * Complex.Gamma (w s' + 1)) := by
    filter_upwards [hw_ne, hw1_ne] with s' hws' hw1s'
    simp only [nonDiagFusion_apply]
    change Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (u s') /
        (Complex.Gamma ((β ^ 2)⁻¹ - sgn * r) * Complex.Gamma (w s')) =
      Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (u s') * w s' /
        (Complex.Gamma ((β ^ 2)⁻¹ - sgn * r) * Complex.Gamma (w s' + 1))
    rw [Complex.Gamma_add_one (w s') hws']
    have hGw_ne : Complex.Gamma (w s') ≠ 0 := by
      intro h0
      rw [Complex.Gamma_add_one (w s') hws', h0, mul_zero] at hw1s'
      exact hw1s' rfl
    field_simp [hden, hws', hGw_ne]
  refine Tendsto.congr' heq.symm ?_
  have hnum_tend : Tendsto
      (fun s' ↦ Complex.Gamma (2 * (β ^ 2)⁻¹ - 1) * Complex.Gamma (u s') * w s')
      (𝓝[≠] (-sgn)) (𝓝 0) := by
    have hlim := ((hu_tend.const_mul (Complex.Gamma (2 * (β ^ 2)⁻¹ - 1))).mul hw_tend)
    simpa only [mul_zero] using hlim
  have hden_tend : Tendsto
      (fun s' ↦ Complex.Gamma ((β ^ 2)⁻¹ - sgn * r) * Complex.Gamma (w s' + 1))
      (𝓝[≠] (-sgn)) (𝓝 (Complex.Gamma ((β ^ 2)⁻¹ - sgn * r))) := by
    simpa only [mul_one] using hw1_tend.const_mul (Complex.Gamma ((β ^ 2)⁻¹ - sgn * r))
  have hdiv := hnum_tend.div hden_tend hden
  rw [zero_div] at hdiv
  exact hdiv

/-- Analytic vanishing of `f_{(r,-1)}^+` in the punctured limit `s' → -1`, assuming `β ≠ 0`,
nonzero denominator `Γ(β⁻² - r) ≠ 0`, and non-singular numerator `1 - r - β⁻² ∉ -ℕ`. -/
theorem tendsto_nonDiagFusion_plus {β r : ℂ}
    (hβ : β ≠ 0)
    (hden : Complex.Gamma ((β ^ 2)⁻¹ - r) ≠ 0)
    (hnum : ∀ n : ℕ, 1 - r - (β ^ 2)⁻¹ ≠ -(n : ℂ)) :
    Tendsto (fun s' : ℂ ↦ nonDiagFusion β r s' 1) (𝓝[≠] (-1)) (𝓝 0) := by
  exact tendsto_nonDiagFusion_sgn (β := β) (r := r) (sgn := 1) (Or.inl rfl) hβ
    (by simpa only [one_mul] using hden) (by simpa only [one_mul] using hnum)

/-- Analytic vanishing of `f_{(r,1)}^-` in the punctured limit `s' → 1`, assuming `β ≠ 0`,
nonzero denominator `Γ(β⁻² + r) ≠ 0`, and non-singular numerator `1 + r - β⁻² ∉ -ℕ`. -/
theorem tendsto_nonDiagFusion_minus {β r : ℂ}
    (hβ : β ≠ 0)
    (hden : Complex.Gamma ((β ^ 2)⁻¹ + r) ≠ 0)
    (hnum : ∀ n : ℕ, 1 + r - (β ^ 2)⁻¹ ≠ -(n : ℂ)) :
    Tendsto (fun s' : ℂ ↦ nonDiagFusion β r s' (-1)) (𝓝[≠] 1) (𝓝 0) := by
  have h := tendsto_nonDiagFusion_sgn (β := β) (r := r) (sgn := -1) (Or.inr rfl) hβ
    (by simpa only [neg_mul, one_mul, sub_neg_eq_add] using hden)
    (by simpa only [neg_mul, one_mul, sub_neg_eq_add] using hnum)
  simpa only [neg_neg] using h

end Papers.arxiv_2512_10400

end
