module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.MonotoneIteration

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sinusoidal and Polynomial Upper Solutions and First Iterates for the Melan Equation

This module develops under standard Lean axioms the explicit sinusoidal and quartic polynomial
Navier upper-solution profiles for the normalized nonlinear nonlocal fourth-order Melan boundary
value problem, proving operator-domain regularity, second- and fourth-derivative formulas, spatial
integrals, curvature infima, upper-solution load verification, shifted linearization parameter
identities, closed-form first lower and upper iterates under uniform constant loads, midpoint
maximization, exact iterate proportionality, and benchmark parameter estimates.

## Main declarations

* `Papers.arxiv_2512_24915.sinUpperSol`, `Papers.arxiv_2512_24915.inDomainDK_sinUpperSol`,
  `Papers.arxiv_2512_24915.integral_sinUpperSol`,
  `Papers.arxiv_2512_24915.sInf_deriv2_sinUpperSol`: sinusoidal Navier profile
  `β(x) = λ sin(π x / L)`, iterated derivatives, domain membership, integral, and `β''` infimum.
* `Papers.arxiv_2512_24915.isUpperSol_sinUpperSol`,
  `Papers.arxiv_2512_24915.sinusoidal_paramM_eq`,
  `Papers.arxiv_2512_24915.sinusoidal_paramN_eq`,
  `Papers.arxiv_2512_24915.sinusoidal_uniqueness_cond_iff`: sinusoidal upper-solution criterion,
  shifted parameter formulas, and algebraic equivalence of the uniqueness bound.
* `Papers.arxiv_2512_24915.remark_5_2_melanShiftedF_eq`,
  `Papers.arxiv_2512_24915.remark_5_2_iterSeq_succ_sol`,
  `Papers.arxiv_2512_24915.melanLowerSeq_one_const`,
  `Papers.arxiv_2512_24915.melanShiftedF_sinUpperSol_const`,
  `Papers.arxiv_2512_24915.melanUpperSeq_one_sinUpperSol_const`,
  `Papers.arxiv_2512_24915.melanUpperSeq_one_sinUpperSol_const_eq_mul`: shifted operator
  formula, closed-form first iterates `α₁, β₁` under constant loads, midpoint maximum, and ratio.
* `Papers.arxiv_2512_24915.example51_load_cond`,
  `Papers.arxiv_2512_24915.example51_paramM_eq`,
  `Papers.arxiv_2512_24915.example51_paramN_eq`,
  `Papers.arxiv_2512_24915.example51_sigma_cond`,
  `Papers.arxiv_2512_24915.example51_uniqueness_cond`: benchmark parameter and load bounds.
* `Papers.arxiv_2512_24915.polyUpperSol`, `Papers.arxiv_2512_24915.inDomainDK_polyUpperSol`,
  `Papers.arxiv_2512_24915.polyUpperSol_nonneg`,
  `Papers.arxiv_2512_24915.deriv2_polyUpperSol_nonpos`: quartic polynomial Navier upper profile.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 5: equations `(5.1)`–`(5.9)`,
  Remark 5.2, and Example 5.1; Section 6: equations `(6.20)`–`(6.21)`, `(6.28)`, `(6.30)`, and
  Remark 6.3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Sinusoidal Navier Upper-Solution Profile -/

section SinusoidalProfile

/-- Sinusoidal Navier upper-solution profile `β(x) = λ sin(π x / L)` on `[0, L]`. -/
def sinUpperSol (lam L x : ℝ) : ℝ := lam * Real.sin (Real.pi / L * x)

/-- Definitional unfolding of `sinUpperSol`. -/
theorem sinUpperSol_def (lam L : ℝ) :
    sinUpperSol lam L = fun x ↦ lam * Real.sin (Real.pi / L * x) := by rfl

/-- Pointwise evaluation of `sinUpperSol`. -/
@[simp, grind =]
theorem sinUpperSol_apply (lam L x : ℝ) :
    sinUpperSol lam L x = lam * Real.sin (Real.pi / L * x) := by rfl

/-- Left-endpoint vanishing `sinUpperSol lam L 0 = 0`. -/
theorem sinUpperSol_zero (lam L : ℝ) : sinUpperSol lam L 0 = 0 := by simp [sinUpperSol_apply]

/-- Right-endpoint vanishing `sinUpperSol lam L L = 0` for `L ≠ 0`. -/
theorem sinUpperSol_span {L : ℝ} (lam : ℝ) (hL : L ≠ 0) : sinUpperSol lam L L = 0 := by
  rw [sinUpperSol_apply, div_mul_cancel₀ _ hL, Real.sin_pi, mul_zero]

/-- Smoothness of `sinUpperSol lam L` of arbitrary order on `ℝ`. -/
theorem contDiff_sinUpperSol (lam L : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (sinUpperSol lam L) := by
  rw [sinUpperSol_def]
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma iteratedDeriv_two_sinUpperSol_eq (lam L : ℝ) :
    iteratedDeriv 2 (sinUpperSol lam L) =
      fun x ↦ -(lam * (Real.pi / L) ^ 2) * Real.sin (Real.pi / L * x) := by
  have hd1 : iteratedDeriv 1 (sinUpperSol lam L) =
      fun x ↦ lam * (Real.pi / L) * Real.cos (Real.pi / L * x) := funext fun x ↦ by
    rw [iteratedDeriv_one, sinUpperSol_def]
    exact (((((hasDerivAt_id' x).const_mul (Real.pi / L)).sin).const_mul lam).congr_deriv
      (by ring)).deriv
  ext x; rw [iteratedDeriv_succ, hd1]
  exact (((((hasDerivAt_id' x).const_mul (Real.pi / L)).cos).const_mul
    (lam * (Real.pi / L))).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_four_sinUpperSol_eq (lam L : ℝ) :
    iteratedDeriv 4 (sinUpperSol lam L) =
      fun x ↦ lam * (Real.pi / L) ^ 4 * Real.sin (Real.pi / L * x) := by
  have hd3 : iteratedDeriv 3 (sinUpperSol lam L) =
      fun x ↦ -(lam * (Real.pi / L) ^ 3) * Real.cos (Real.pi / L * x) := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_two_sinUpperSol_eq]
    exact (((((hasDerivAt_id' x).const_mul (Real.pi / L)).sin).const_mul
      (-(lam * (Real.pi / L) ^ 2))).congr_deriv (by ring)).deriv
  ext x; rw [iteratedDeriv_succ, hd3]
  exact (((((hasDerivAt_id' x).const_mul (Real.pi / L)).cos).const_mul
    (-(lam * (Real.pi / L) ^ 3))).congr_deriv (by ring)).deriv

/-- Second derivative of `sinUpperSol lam L` on `[0, L]` (`0 < L`). -/
theorem iteratedDerivWithin_two_sinUpperSol {L : ℝ} (hL : 0 < L) (lam : ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (sinUpperSol lam L) (Icc 0 L) x =
      -(lam * (Real.pi / L) ^ 2) * Real.sin (Real.pi / L * x) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL (contDiff_sinUpperSol lam L) hx,
    iteratedDeriv_two_sinUpperSol_eq]

/-- Fourth derivative of `sinUpperSol lam L` on `[0, L]` (`0 < L`). -/
theorem iteratedDerivWithin_four_sinUpperSol {L : ℝ} (hL : 0 < L) (lam : ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 4 (sinUpperSol lam L) (Icc 0 L) x =
      lam * (Real.pi / L) ^ 4 * Real.sin (Real.pi / L * x) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL (contDiff_sinUpperSol lam L) hx,
    iteratedDeriv_four_sinUpperSol_eq]

/-- For every `0 < L` and `lam : ℝ`, `sinUpperSol lam L` belongs to `InDomainDK L`. -/
theorem inDomainDK_sinUpperSol {L : ℝ} (hL : 0 < L) (lam : ℝ) :
    InDomainDK L (sinUpperSol lam L) := by
  refine inDomainDK_iff.mpr
    ⟨MemW41Icc.of_contDiffOn hL.le (contDiff_sinUpperSol lam L).contDiffOn,
      isNavierBC_iff.mpr ⟨sinUpperSol_zero lam L, sinUpperSol_span lam hL.ne', ?_, ?_⟩⟩
  · rw [iteratedDerivWithin_two_sinUpperSol hL lam (left_mem_Icc.mpr hL.le)]; simp
  · rw [iteratedDerivWithin_two_sinUpperSol hL lam (right_mem_Icc.mpr hL.le),
      div_mul_cancel₀ _ hL.ne', Real.sin_pi, mul_zero]

private lemma sin_pi_div_mul_nonneg {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    0 ≤ Real.sin (Real.pi / L * x) := by
  have hpiL : 0 ≤ Real.pi / L := div_nonneg Real.pi_pos.le hL.le
  refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpiL hx.1) ?_
  exact (mul_le_mul_of_nonneg_left hx.2 hpiL).trans_eq (div_mul_cancel₀ _ hL.ne')

/-- Nonnegativity `0 ≤ sinUpperSol lam L x` on `[0, L]` for `0 ≤ lam` and `0 < L`. -/
theorem sinUpperSol_nonneg {lam L x : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    0 ≤ sinUpperSol lam L x :=
  (sinUpperSol_apply lam L x).symm ▸ mul_nonneg hlam (sin_pi_div_mul_nonneg hL hx)

/-- Concavity bound `β''(x) ≤ 0` for `sinUpperSol lam L` on `[0, L]` (`0 ≤ lam`, `0 < L`). -/
theorem deriv2_sinUpperSol_nonpos {lam L x : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (sinUpperSol lam L) (Icc 0 L) x ≤ 0 := by
  rw [iteratedDerivWithin_two_sinUpperSol hL lam hx]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hlam (sq_nonneg _))) (sin_pi_div_mul_nonneg hL hx)

/-- Pointwise ordering `0 ≤ (0 : ℝ → ℝ) x ≤ β(x)` and `β''(x) ≤ (0 : ℝ → ℝ)''(x) ≤ 0` on
`[0, L]` for `0 ≤ lam` and `0 < L`. -/
theorem sinUpperSol_order_zero {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L) :
    ∀ x ∈ Icc 0 L, 0 ≤ (0 : ℝ → ℝ) x ∧ (0 : ℝ → ℝ) x ≤ sinUpperSol lam L x ∧
      iteratedDerivWithin 2 (sinUpperSol lam L) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 L) x ∧
      iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 L) x ≤ 0 := fun x hx ↦ by
  have hd0 : iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 L) x = 0 := by simp
  rw [hd0, Pi.zero_apply]
  exact ⟨le_rfl, sinUpperSol_nonneg hlam hL hx, deriv2_sinUpperSol_nonpos hlam hL hx, le_rfl⟩

/-- Spatial integral `∫₀^L λ sin(π x / L) dx = 2 λ L / π` for `0 < L`. -/
theorem integral_sinUpperSol {L : ℝ} (hL : 0 < L) (lam : ℝ) :
    ∫ x in 0..L, sinUpperSol lam L x = 2 * lam * L / Real.pi := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  let F : ℝ → ℝ := fun x ↦ -lam * (L / Real.pi) * Real.cos (Real.pi / L * x)
  have hderiv : ∀ x, HasDerivAt F (sinUpperSol lam L x) x := fun x ↦ by
    refine ((((hasDerivAt_id' x).const_mul (Real.pi / L)).cos).const_mul
      (-lam * (L / Real.pi))).congr_deriv ?_
    rw [sinUpperSol_apply]; field_simp [hL.ne', hpi]
  have hint : IntervalIntegrable (sinUpperSol lam L) volume 0 L :=
    (contDiff_sinUpperSol lam L (k := 0)).continuous.intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint]
  dsimp only [F]
  rw [div_mul_cancel₀ _ hL.ne', mul_zero, Real.cos_pi, Real.cos_zero]
  field_simp [hpi]; ring

/-- Exact curvature infimum `sInf (β'' '' [0, L]) = -(λ π² / L²)` (`0 ≤ lam`, `0 < L`). -/
theorem sInf_deriv2_sinUpperSol {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L) :
    sInf (iteratedDerivWithin 2 (sinUpperSol lam L) (Icc 0 L) '' Icc 0 L) =
      -(lam * (Real.pi ^ 2 / L ^ 2)) := by
  set S := iteratedDerivWithin 2 (sinUpperSol lam L) (Icc 0 L) '' Icc 0 L
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hmem_mid : -(lam * (Real.pi ^ 2 / L ^ 2)) ∈ S := ⟨L / 2, hmid, by
    rw [iteratedDerivWithin_two_sinUpperSol hL lam hmid, div_pow,
      show Real.pi / L * (L / 2) = Real.pi / 2 by field_simp [hL.ne'], Real.sin_pi_div_two,
      mul_one]⟩
  have hlb : ∀ y ∈ S, -(lam * (Real.pi ^ 2 / L ^ 2)) ≤ y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [iteratedDerivWithin_two_sinUpperSol hL lam hx, div_pow]
    have hcoeff : 0 ≤ lam * (Real.pi ^ 2 / L ^ 2) := by positivity
    nlinarith [Real.sin_le_one (Real.pi / L * x)]
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem_mid) (le_csInf ⟨_, hmem_mid⟩ hlb)

end SinusoidalProfile

/-! ### Sinusoidal Upper-Solution Verification and Parameter Identities -/

section UpperSolutionAndParameters

/-- Verification that `sinUpperSol lam L` is a strong upper solution of the normalized Melan
problem whenever `p` satisfies the sinusoidal majorant inequality a.e. on `(0, L)`. -/
theorem isUpperSol_sinUpperSol {a b c lam L : ℝ} (hL : 0 < L) {p : ℝ → ℝ}
    (hp : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      p x ≤ (lam * (Real.pi ^ 4 / L ^ 4) + a * lam * (Real.pi ^ 2 / L ^ 2) +
          2 * b * lam ^ 2 * (Real.pi / L)) * Real.sin (Real.pi / L * x) +
        2 * lam * c * (L / Real.pi)) :
    IsUpperSol a b c L p (sinUpperSol lam L) := by
  refine isUpperSol_iff.mpr ⟨inDomainDK_sinUpperSol hL lam, ?_⟩
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hxIoo
  rw [iteratedDerivWithin_four_sinUpperSol hL lam hxIcc,
    iteratedDerivWithin_two_sinUpperSol hL lam hxIcc, integral_sinUpperSol hL lam, div_pow,
    div_pow]
  refine hx.trans_eq ?_
  field_simp [hL.ne', Real.pi_pos.ne']; ring

/-- Exact parameter identity `a + b ∫₀^L sinUpperSol lam L = a + 2 b λ (L / π)` (`0 < L`). -/
theorem sinusoidal_paramM_eq {L : ℝ} (hL : 0 < L) (a b lam : ℝ) :
    a + b * (∫ x in 0..L, sinUpperSol lam L x) = a + 2 * b * lam * (L / Real.pi) := by
  rw [integral_sinUpperSol hL lam]; ring

/-- Exact parameter identity `c - b sInf (β'' '' [0, L]) = c + b λ (π² / L²)` (`0 ≤ lam`,
`0 < L`). -/
theorem sinusoidal_paramN_eq {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L) (b c : ℝ) :
    c - b * sInf (iteratedDerivWithin 2 (sinUpperSol lam L) (Icc 0 L) '' Icc 0 L) =
      c + b * lam * (Real.pi ^ 2 / L ^ 2) := by
  rw [sInf_deriv2_sinUpperSol hlam hL]; ring

private lemma sinusoidal_uniqueness_gap_eq {a b c lam M N L : ℝ} (hL : 0 < L)
    (hM : M = a + 2 * b * lam * (L / Real.pi))
    (hN : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) :
    L ^ 2 / 4 * ((L ^ 3 * N / 4 + M) -
        (a + b * (∫ x in 0..L, (0 : ℝ → ℝ) x) + L ^ 3 / 4 * c)) =
      lam * (L ^ 3 / 4) * (2 * b / Real.pi + b * Real.pi ^ 2 / 4) := by
  have hi0 : (∫ x in 0..L, (0 : ℝ → ℝ) x) = 0 := intervalIntegral.integral_zero
  rw [hi0, hM, hN]; field_simp [hL.ne', Real.pi_pos.ne']; ring

/-- Algebraic equivalence between `λ (L³ / 4) (2 b / π + b π² / 4) ≤ 1` and the non-strict
contraction parameter bound with lower solution `α = 0`. -/
theorem sinusoidal_uniqueness_cond_iff {a b c lam M N L : ℝ} (hL : 0 < L)
    (hM : M = a + 2 * b * lam * (L / Real.pi))
    (hN : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) :
    lam * (L ^ 3 / 4) * (2 * b / Real.pi + b * Real.pi ^ 2 / 4) ≤ 1 ↔
      L ^ 3 * N / 4 + M - 4 / L ^ 2 ≤
        a + b * (∫ x in 0..L, (0 : ℝ → ℝ) x) + L ^ 3 / 4 * c := by
  rw [← sinusoidal_uniqueness_gap_eq hL hM hN]
  have hpos : 0 < L ^ 2 / 4 := by positivity
  have hone : (1 : ℝ) = L ^ 2 / 4 * (4 / L ^ 2) := by field_simp [hL.ne']
  exact ⟨fun h ↦ by rw [hone] at h; linarith [(mul_le_mul_iff_right₀ hpos).mp h],
    fun h ↦ by rw [hone]; exact (mul_le_mul_iff_right₀ hpos).mpr (by linarith)⟩

/-- Strict-inequality counterpart of `sinusoidal_uniqueness_cond_iff` (`0 < L`). -/
theorem sinusoidal_uniqueness_strict_iff {a b c lam M N L : ℝ} (hL : 0 < L)
    (hM : M = a + 2 * b * lam * (L / Real.pi))
    (hN : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) :
    lam * (L ^ 3 / 4) * (2 * b / Real.pi + b * Real.pi ^ 2 / 4) < 1 ↔
      L ^ 3 * N / 4 + M - 4 / L ^ 2 <
        a + b * (∫ x in 0..L, (0 : ℝ → ℝ) x) + L ^ 3 / 4 * c := by
  rw [← sinusoidal_uniqueness_gap_eq hL hM hN]
  have hpos : 0 < L ^ 2 / 4 := by positivity
  have hone : (1 : ℝ) = L ^ 2 / 4 * (4 / L ^ 2) := by field_simp [hL.ne']
  exact ⟨fun h ↦ by rw [hone] at h; linarith [(mul_lt_mul_iff_right₀ hpos).mp h],
    fun h ↦ by rw [hone]; exact (mul_lt_mul_iff_right₀ hpos).mpr (by linarith)⟩

end UpperSolutionAndParameters

/-! ### Shifted Operator Formula and Closed-Form First Iterates under Constant Load -/

section ConstantLoadFirstIterates

/-- Explicit expansion of `melanShiftedF` when `M = a + 2 b λ (L / π)` and
`N = c + b λ (π² / L²)`. -/
theorem remark_5_2_melanShiftedF_eq {a b c lam M N L : ℝ}
    (hM : M = a + 2 * b * lam * (L / Real.pi))
    (hN : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) (p u : ℝ → ℝ) (x : ℝ) :
    melanShiftedF a b c M N L p u x =
      p x + b * iteratedDerivWithin 2 u (Icc 0 L) x * (∫ t in 0..L, u t) -
        2 * b * lam * (L / Real.pi) * iteratedDerivWithin 2 u (Icc 0 L) x +
        b * lam * (Real.pi ^ 2 / L ^ 2) * (∫ t in 0..L, u t) := by
  rw [melanShiftedF_apply, melanRhsF_apply, hM, hN]; ring

/-- Explicit linearized Navier boundary value problem satisfied by each iterate
`y_{n+1} = melanIterSeq a b c M N L p y₀ (n + 1)` under sinusoidal shifted parameters. -/
theorem remark_5_2_iterSeq_succ_sol {a b c lam M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N)
    (hL : 0 < L) (hM_eq : M = a + 2 * b * lam * (L / Real.pi))
    (hN_eq : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) {p y₀ : ℝ → ℝ} (n : ℕ)
    (hp : IntegrableOn p (Icc 0 L))
    (hyn : ContDiffOn ℝ 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L)) :
    let yn := melanIterSeq a b c M N L p y₀ n
    let yn1 := melanIterSeq a b c M N L p y₀ (n + 1)
    InDomainDK L yn1 ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      iteratedDerivWithin 4 yn1 (Icc 0 L) x -
          (a + 2 * b * lam * (L / Real.pi)) * iteratedDerivWithin 2 yn1 (Icc 0 L) x +
        (c + b * lam * (Real.pi ^ 2 / L ^ 2)) * (∫ t in 0..L, yn1 t) =
        p x + b * iteratedDerivWithin 2 yn (Icc 0 L) x * (∫ t in 0..L, yn t) -
          2 * b * lam * (L / Real.pi) * iteratedDerivWithin 2 yn (Icc 0 L) x +
          b * lam * (Real.pi ^ 2 / L ^ 2) * (∫ t in 0..L, yn t) := by
  obtain ⟨hdk, hae⟩ := isLessStiffSol_iff.mp
    (remark_4_1_isLessStiffSol_melanIterOp (a := a) (b := b) (c := c) hM hN0 hL hp hyn)
  refine ⟨by simpa only [melanIterSeq_succ] using hdk, ?_⟩
  filter_upwards [hae] with x hx
  rw [opG_apply, remark_5_2_melanShiftedF_eq hM_eq hN_eq] at hx
  rw [← hM_eq, ← hN_eq]
  simpa only [melanIterSeq_succ] using hx

private lemma melanShiftedF_zero_eq (a b c M N L : ℝ) (p : ℝ → ℝ) :
    melanShiftedF a b c M N L p 0 = p := by
  ext x
  have hd0 : iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 L) x = 0 := by simp
  have hi0 : (∫ t in 0..L, (0 : ℝ → ℝ) t) = 0 := intervalIntegral.integral_zero
  rw [melanShiftedF_apply, melanRhsF_apply, hd0, hi0]; ring

/-- Exact cancellation of curvature terms in `melanShiftedF` at `u = sinUpperSol lam L` for any
load `p` (`0 < L`, `M = a + 2 b λ (L / π)`, `N = c + b λ (π² / L²)`). -/
theorem melanShiftedF_sinUpperSol {a b c lam M N L : ℝ} (hL : 0 < L)
    (hM : M = a + 2 * b * lam * (L / Real.pi))
    (hN : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) (p : ℝ → ℝ) (x : ℝ) :
    melanShiftedF a b c M N L p (sinUpperSol lam L) x =
      p x + 2 * b * lam ^ 2 * Real.pi / L := by
  rw [remark_5_2_melanShiftedF_eq hM hN p (sinUpperSol lam L) x, integral_sinUpperSol hL lam]
  field_simp [hL.ne', Real.pi_pos.ne']; ring

/-- Under a uniform constant load `p₀`, `melanShiftedF` evaluated at `sinUpperSol lam L` reduces
to `p₀ + 2 b λ² π / L`. -/
theorem melanShiftedF_sinUpperSol_const {a b c lam M N L : ℝ} (hL : 0 < L)
    (hM : M = a + 2 * b * lam * (L / Real.pi))
    (hN : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) (p₀ x : ℝ) :
    melanShiftedF a b c M N L (fun _ ↦ p₀) (sinUpperSol lam L) x =
      p₀ + 2 * b * lam ^ 2 * Real.pi / L :=
  melanShiftedF_sinUpperSol hL hM hN (fun _ ↦ p₀) x

/-- Closed-form first lower iterate `α₁(x)` from `α₀ = 0` under constant load `p₀` on `[0, L]`. -/
theorem melanLowerSeq_one_const {a b c M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N) (hL : 0 < L)
    (p₀ : ℝ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    melanLowerSeq a b c M N L (fun _ ↦ p₀) 0 1 x =
      (p₀ / (1 + N * melanZeta M L)) *
        ((L * x - x ^ 2) / (2 * M) - melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) := by
  have hden : 1 + N * melanZeta M L ≠ 0 :=
    (by linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le] : 0 < 1 + N * melanZeta M L).ne'
  rw [melanLowerSeq_succ, melanLowerSeq_zero, melanIterOp_apply, melanShiftedF_zero_eq,
    lessStiffAnalyticSol_const hM hL hden p₀ x, integral_greenK_right hM hL hx]

/-- Closed-form first upper iterate `β₁(x)` from `β₀ = sinUpperSol lam L` under constant load `p₀`
on `[0, L]`. -/
theorem melanUpperSeq_one_sinUpperSol_const {a b c lam M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N)
    (hL : 0 < L) (hM_eq : M = a + 2 * b * lam * (L / Real.pi))
    (hN_eq : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) (p₀ : ℝ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    melanUpperSeq a b c M N L (fun _ ↦ p₀) (sinUpperSol lam L) 1 x =
      ((p₀ + 2 * b * lam ^ 2 * Real.pi / L) / (1 + N * melanZeta M L)) *
        ((L * x - x ^ 2) / (2 * M) - melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) := by
  have hden : 1 + N * melanZeta M L ≠ 0 :=
    (by linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le] : 0 < 1 + N * melanZeta M L).ne'
  have hF : melanShiftedF a b c M N L (fun _ ↦ p₀) (sinUpperSol lam L) =
      fun _ ↦ p₀ + 2 * b * lam ^ 2 * Real.pi / L :=
    funext (melanShiftedF_sinUpperSol_const hL hM_eq hN_eq p₀)
  rw [melanUpperSeq_succ, melanUpperSeq_zero, melanIterOp_apply, hF,
    lessStiffAnalyticSol_const hM hL hden _ x, integral_greenK_right hM hL hx]

/-- Midpoint maximization `α₁(x) ≤ α₁(L / 2)` on `[0, L]` for `0 ≤ p₀`. -/
theorem melanLowerSeq_one_const_le_mid {a b c M N L p₀ : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N)
    (hL : 0 < L) (hp₀ : 0 ≤ p₀) {x : ℝ} (hx : x ∈ Icc 0 L) :
    melanLowerSeq a b c M N L (fun _ ↦ p₀) 0 1 x ≤
      melanLowerSeq a b c M N L (fun _ ↦ p₀) 0 1 (L / 2) := by
  have hden_pos : 0 < 1 + N * melanZeta M L :=
    by linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le]
  rw [melanLowerSeq_succ, melanLowerSeq_zero, melanIterOp_apply, melanIterOp_apply,
    melanShiftedF_zero_eq, lessStiffAnalyticSol_const hM hL hden_pos.ne' p₀ x,
    lessStiffAnalyticSol_const hM hL hden_pos.ne' p₀ (L / 2)]
  exact mul_le_mul_of_nonneg_left (integral_greenK_right_le_mid hM hL hx)
    (div_nonneg hp₀ hden_pos.le)

/-- Midpoint maximization `β₁(x) ≤ β₁(L / 2)` on `[0, L]` for `0 ≤ p₀` and `0 ≤ b`. -/
theorem melanUpperSeq_one_sinUpperSol_const_le_mid {a b c lam M N L p₀ : ℝ} (hb : 0 ≤ b)
    (hM : 0 < M) (hN0 : 0 ≤ N) (hL : 0 < L) (hp₀ : 0 ≤ p₀)
    (hM_eq : M = a + 2 * b * lam * (L / Real.pi))
    (hN_eq : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    melanUpperSeq a b c M N L (fun _ ↦ p₀) (sinUpperSol lam L) 1 x ≤
      melanUpperSeq a b c M N L (fun _ ↦ p₀) (sinUpperSol lam L) 1 (L / 2) := by
  have hden_pos : 0 < 1 + N * melanZeta M L :=
    by linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le]
  have hF : melanShiftedF a b c M N L (fun _ ↦ p₀) (sinUpperSol lam L) =
      fun _ ↦ p₀ + 2 * b * lam ^ 2 * Real.pi / L :=
    funext (melanShiftedF_sinUpperSol_const hL hM_eq hN_eq p₀)
  have hc_nn : 0 ≤ p₀ + 2 * b * lam ^ 2 * Real.pi / L := by
    have hpi : 0 < Real.pi := Real.pi_pos; positivity
  rw [melanUpperSeq_succ, melanUpperSeq_zero, melanIterOp_apply, melanIterOp_apply, hF,
    lessStiffAnalyticSol_const hM hL hden_pos.ne' _ x,
    lessStiffAnalyticSol_const hM hL hden_pos.ne' _ (L / 2)]
  exact mul_le_mul_of_nonneg_left (integral_greenK_right_le_mid hM hL hx)
    (div_nonneg hc_nn hden_pos.le)

private lemma lessStiffAnalyticSol_const_eq_mul (M N L c₀ x : ℝ) :
    lessStiffAnalyticSol M N L (fun _ ↦ c₀) x =
      c₀ * lessStiffAnalyticSol M N L (fun _ ↦ 1) x := by
  have hg : ∀ z : ℝ, greenKOp M L (fun _ ↦ c₀) z = c₀ * greenKOp M L (fun _ ↦ 1) z := fun z ↦ by
    rw [greenKOp_apply, greenKOp_apply, intervalIntegral.integral_mul_const]; simp [mul_comm]
  rw [lessStiffAnalyticSol_apply, lessStiffAnalyticSol_apply, hg x,
    intervalIntegral.integral_congr fun u _ ↦ hg u, intervalIntegral.integral_const_mul]; ring

/-- Exact proportionality `β₁(x) = ((p₀ + 2 b λ² π / L) / p₀) * α₁(x)` under `p₀ ≠ 0`. -/
theorem melanUpperSeq_one_sinUpperSol_const_eq_mul {a b c lam M N L p₀ : ℝ} (hL : 0 < L)
    (hp₀ : p₀ ≠ 0) (hM_eq : M = a + 2 * b * lam * (L / Real.pi))
    (hN_eq : N = c + b * lam * (Real.pi ^ 2 / L ^ 2)) (x : ℝ) :
    melanUpperSeq a b c M N L (fun _ ↦ p₀) (sinUpperSol lam L) 1 x =
      ((p₀ + 2 * b * lam ^ 2 * Real.pi / L) / p₀) *
        melanLowerSeq a b c M N L (fun _ ↦ p₀) 0 1 x := by
  have hF : melanShiftedF a b c M N L (fun _ ↦ p₀) (sinUpperSol lam L) =
      fun _ ↦ p₀ + 2 * b * lam ^ 2 * Real.pi / L :=
    funext (melanShiftedF_sinUpperSol_const hL hM_eq hN_eq p₀)
  rw [melanUpperSeq_succ, melanUpperSeq_zero, melanLowerSeq_succ, melanLowerSeq_zero,
    melanIterOp_apply, melanIterOp_apply, hF, melanShiftedF_zero_eq,
    lessStiffAnalyticSol_const_eq_mul M N L _ x, lessStiffAnalyticSol_const_eq_mul M N L p₀ x]
  field_simp [hp₀]

end ConstantLoadFirstIterates

/-! ### Benchmark Parameter and Load Verification (`a = b = c = p₀ = 1/10`, `L = 2`, `λ = π/4`) -/

section BenchmarkVerification

/-- Pointwise sinusoidal upper-solution load bound on `[0, 2]` for `a = b = c = p₀ = 1 / 10`,
`L = 2`, and `λ = π / 4`. -/
theorem example51_load_cond {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    (1 / 10 : ℝ) ≤
      (Real.pi / 4 * (Real.pi ^ 4 / 2 ^ 4) +
          1 / 10 * (Real.pi / 4) * (Real.pi ^ 2 / 2 ^ 2) +
        2 * (1 / 10) * (Real.pi / 4) ^ 2 * (Real.pi / 2)) *
        Real.sin (Real.pi / 2 * x) +
      2 * (Real.pi / 4) * (1 / 10) * (2 / Real.pi) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hconst : 2 * (Real.pi / 4) * (1 / 10) * (2 / Real.pi) = (1 / 10 : ℝ) := by
    field_simp [hpi_pos.ne']; ring
  have hsin : 0 ≤ Real.sin (Real.pi / 2 * x) :=
    sin_pi_div_mul_nonneg (by norm_num : (0 : ℝ) < 2) hx
  have hcoeff : 0 ≤ Real.pi / 4 * (Real.pi ^ 4 / 2 ^ 4) +
      1 / 10 * (Real.pi / 4) * (Real.pi ^ 2 / 2 ^ 2) +
      2 * (1 / 10) * (Real.pi / 4) ^ 2 * (Real.pi / 2) := by positivity
  linarith [mul_nonneg hcoeff hsin]

/-- Strong upper-solution property of `sinUpperSol (π / 4) 2` for `a = b = c = p₀ = 1 / 10`. -/
theorem example51_isUpperSol :
    IsUpperSol (1 / 10) (1 / 10) (1 / 10) 2 (fun _ ↦ 1 / 10) (sinUpperSol (Real.pi / 4) 2) := by
  refine isUpperSol_sinUpperSol (by norm_num : (0 : ℝ) < 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact example51_load_cond (Ioo_subset_Icc_self hx)

/-- Evaluation `M = 1 / 5` for `a = b = 1 / 10`, `L = 2`, `λ = π / 4`. -/
theorem example51_paramM_eq :
    (1 / 10 : ℝ) + 2 * (1 / 10) * (Real.pi / 4) * (2 / Real.pi) = 1 / 5 := by
  field_simp [Real.pi_pos.ne']; ring

/-- Integral form `1 / 10 + (1 / 10) ∫₀² β(x) dx = 1 / 5` for `L = 2`, `λ = π / 4`. -/
theorem example51_integral_paramM_eq :
    (1 / 10 : ℝ) + 1 / 10 * (∫ x in (0 : ℝ)..2, sinUpperSol (Real.pi / 4) 2 x) = 1 / 5 := by
  rw [sinusoidal_paramM_eq (by norm_num : (0 : ℝ) < 2), example51_paramM_eq]

/-- Evaluation `N = (16 + π³) / 160` for `b = c = 1 / 10`, `L = 2`, `λ = π / 4`. -/
theorem example51_paramN_eq :
    (1 / 10 : ℝ) + 1 / 10 * (Real.pi / 4) * (Real.pi ^ 2 / 2 ^ 2) = (16 + Real.pi ^ 3) / 160 := by
  ring

/-- Infimum form `1 / 10 - (1 / 10) sInf (β'' '' [0, 2]) = (16 + π³) / 160`. -/
theorem example51_sInf_paramN_eq :
    (1 / 10 : ℝ) -
        1 / 10 * sInf (iteratedDerivWithin 2 (sinUpperSol (Real.pi / 4) 2) (Icc 0 2) '' Icc 0 2) =
      (16 + Real.pi ^ 3) / 160 := by
  rw [sinusoidal_paramN_eq (by positivity) (by norm_num : (0 : ℝ) < 2), example51_paramN_eq]

/-- Maximum-principle applicability bound `N ≤ (4 M / L³) σ(√M L)` for `a = b = c = 1 / 10`,
`L = 2`, `λ = π / 4`. -/
theorem example51_sigma_cond :
    (1 / 10 : ℝ) + 1 / 10 * (Real.pi / 4) * (Real.pi ^ 2 / 2 ^ 2) ≤
      4 * ((1 / 10 : ℝ) + 2 * (1 / 10) * (Real.pi / 4) * (2 / Real.pi)) / 2 ^ 3 *
        melanSigma (√((1 / 10 : ℝ) + 2 * (1 / 10) * (Real.pi / 4) * (2 / Real.pi)) * 2) := by
  rw [example51_paramM_eq, example51_paramN_eq]; exact example51_sigma_threshold

/-- Contraction-uniqueness bound `(π / 4) (2³ / 4) (2 (1/10) / π + (1/10) π² / 4) ≤ 1`. -/
theorem example51_uniqueness_cond :
    Real.pi / 4 * (2 ^ 3 / 4) * (2 * (1 / 10) / Real.pi + 1 / 10 * Real.pi ^ 2 / 4) ≤ 1 := by
  have heq :
      Real.pi / 4 * (2 ^ 3 / 4) * (2 * (1 / 10) / Real.pi + 1 / 10 * Real.pi ^ 2 / 4) =
        1 / 10 + Real.pi ^ 3 / 80 := by field_simp [Real.pi_pos.ne']; ring
  rw [heq]
  have hpi3 : Real.pi ^ 3 < 3.15 ^ 3 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2, sq_nonneg Real.pi]
  linarith

end BenchmarkVerification

/-! ### Alternative Quartic Polynomial Navier Upper-Solution Profile -/

section PolynomialProfile

/-- Quartic polynomial Navier upper-solution profile `β(x) = λ x (x³ - 2 L x² + L³)`. -/
def polyUpperSol (lam L x : ℝ) : ℝ := lam * x * (x ^ 3 - 2 * L * x ^ 2 + L ^ 3)

/-- Definitional unfolding of `polyUpperSol`. -/
theorem polyUpperSol_def (lam L : ℝ) :
    polyUpperSol lam L = fun x ↦ lam * x * (x ^ 3 - 2 * L * x ^ 2 + L ^ 3) := by rfl

/-- Pointwise evaluation of `polyUpperSol`. -/
@[simp, grind =]
theorem polyUpperSol_apply (lam L x : ℝ) :
    polyUpperSol lam L x = lam * x * (x ^ 3 - 2 * L * x ^ 2 + L ^ 3) := by rfl

/-- Smoothness of `polyUpperSol lam L` of arbitrary order on `ℝ`. -/
theorem contDiff_polyUpperSol (lam L : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (polyUpperSol lam L) := by
  rw [polyUpperSol_def]
  exact (contDiff_const.mul contDiff_id).mul
    (((contDiff_id.pow 3).sub (contDiff_const.mul (contDiff_id.pow 2))).add contDiff_const)

private lemma iteratedDeriv_two_polyUpperSol_eq (lam L : ℝ) :
    iteratedDeriv 2 (polyUpperSol lam L) = fun x ↦ 12 * lam * x * (x - L) := by
  have hd1 : iteratedDeriv 1 (polyUpperSol lam L) =
      fun x ↦ lam * (4 * x ^ 3 - 6 * L * x ^ 2 + L ^ 3) := funext fun x ↦ by
    have hpoly : polyUpperSol lam L = fun t ↦ lam * (t ^ 4 - 2 * L * t ^ 3 + L ^ 3 * t) := by
      ext t; rw [polyUpperSol_apply]; ring
    rw [iteratedDeriv_one, hpoly]
    exact (((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul (2 * L))).add
      ((hasDerivAt_id' x).const_mul (L ^ 3))).const_mul lam).congr_deriv
      (by push_cast; ring)).deriv
  ext x; rw [iteratedDeriv_succ, hd1]
  exact ((((((hasDerivAt_pow 3 x).const_mul 4).sub
    ((hasDerivAt_pow 2 x).const_mul (6 * L))).add (hasDerivAt_const x (L ^ 3))).const_mul
    lam).congr_deriv (by push_cast; ring)).deriv

/-- Second derivative `(polyUpperSol lam L)''(x) = 12 λ x (x - L)` on `[0, L]` (`0 < L`). -/
theorem iteratedDerivWithin_two_polyUpperSol {L : ℝ} (hL : 0 < L) (lam : ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (polyUpperSol lam L) (Icc 0 L) x = 12 * lam * x * (x - L) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL (contDiff_polyUpperSol lam L) hx,
    iteratedDeriv_two_polyUpperSol_eq]

/-- For every `0 < L` and `lam : ℝ`, `polyUpperSol lam L` belongs to `InDomainDK L`. -/
theorem inDomainDK_polyUpperSol {L : ℝ} (hL : 0 < L) (lam : ℝ) :
    InDomainDK L (polyUpperSol lam L) := by
  refine inDomainDK_iff.mpr
    ⟨MemW41Icc.of_contDiffOn hL.le (contDiff_polyUpperSol lam L).contDiffOn,
      isNavierBC_iff.mpr ⟨by simp [polyUpperSol_apply], by rw [polyUpperSol_apply]; ring, ?_, ?_⟩⟩
  · rw [iteratedDerivWithin_two_polyUpperSol hL lam (left_mem_Icc.mpr hL.le)]; ring
  · rw [iteratedDerivWithin_two_polyUpperSol hL lam (right_mem_Icc.mpr hL.le)]; ring

/-- Nonnegativity `0 ≤ polyUpperSol lam L x` on `[0, L]` for `0 ≤ lam`. -/
theorem polyUpperSol_nonneg {lam L x : ℝ} (hlam : 0 ≤ lam) (hx : x ∈ Icc 0 L) :
    0 ≤ polyUpperSol lam L x := by
  rw [polyUpperSol_apply, show x ^ 3 - 2 * L * x ^ 2 + L ^ 3 =
    (L - x) * ((L - x) * (L + x) + L * x) by ring]
  have hx0 : 0 ≤ x := hx.1
  have hL_nn : 0 ≤ L := hx.1.trans hx.2
  have hsub : 0 ≤ L - x := sub_nonneg.mpr hx.2
  positivity

/-- Concavity bound `(polyUpperSol lam L)''(x) ≤ 0` on `[0, L]` for `0 ≤ lam` and `0 < L`. -/
theorem deriv2_polyUpperSol_nonpos {lam L x : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (polyUpperSol lam L) (Icc 0 L) x ≤ 0 := by
  rw [iteratedDerivWithin_two_polyUpperSol hL lam hx]
  have hx0 : 0 ≤ x := hx.1
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx.2)

end PolynomialProfile

end Papers.arxiv_2512_24915

end
