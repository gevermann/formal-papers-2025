module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou,
"Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions",
arXiv:2505.07183 (v1), https://arxiv.org/abs/2505.07183.
Original paper copyright (c) 2025 Xiaorong Zou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Collocation.SineInterpolation

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Dyadic Odd Periodic Sine Interpolation, IFFT Coefficients, and Non-Periodic Cut-Off Extension

Formalization of Section 2 ("Trigonometric Interpolation on Non-Periodic Functions") of Xiaorong
Zou, *"Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary
Conditions"* (`arXiv:2505.07183v1`), under standard Lean axioms.

Starting from a dyadic grid size `N = 2 M = 2^(q + 1)` (`q ≥ 1`) on `[-b, b]`, this module
establishes:
1. Existence, uniqueness, and closed-form sine-series coefficients for degree `M - 1` odd
   `2b`-periodic trigonometric interpolation on the `N` equispaced grid nodes `x_j = -b + j λ`
   with `λ = 2b / N`.
2. Exact inversion between the `N`-point complex discrete Fourier transform (`complexDFT`) and
   inverse discrete Fourier transform (`complexIDFT`), together with the imaginary-part identity
   `a_j (-1)^j = 2 Im(IDFT(y)_j)` for real sample vectors `y`.
3. Smooth plateau cut-off extension on `[s - δ, e + δ]` (`o = s - δ`, `b = e + δ - o`),
   `C^(K + 1)` regularity preservation, odd `2b`-periodic extension, shifted trigonometric
   interpolation `\hat{f}_M(x) = F_M(x - o)` with nodal exactness on `[s, e]`, and a concrete
   quadratic witness on `[1, 3]`.

## Main declarations

* **Dyadic grid & odd `2b`-periodic sine interpolation**:
  `Papers.arxiv_2505_07183.dyadicHalfCount`, `Papers.arxiv_2505_07183.dyadicGridCount`,
  `Papers.arxiv_2505_07183.dyadicGridCount_eq_two_mul_dyadicHalfCount`,
  `Papers.arxiv_2505_07183.two_le_dyadicHalfCount`,
  `Papers.arxiv_2505_07183.even_dyadicHalfCount`,
  `Papers.arxiv_2505_07183.dyadicGridStep`, `Papers.arxiv_2505_07183.dyadicGridNode`,
  `Papers.arxiv_2505_07183.dyadicGridNode_eq_oddPeriodicGridNode`,
  `Papers.arxiv_2505_07183.oddDyadicTrigPoly`, `Papers.arxiv_2505_07183.oddDyadicCoeff`,
  `Papers.arxiv_2505_07183.oddDyadicCoeff_eq_oddSineInterpCoeff`,
  `Papers.arxiv_2505_07183.oddDyadicTrigPoly_oddDyadicCoeff_eq`,
  `Papers.arxiv_2505_07183.existsUnique_oddDyadicTrigPoly_interp`,
  `Papers.arxiv_2505_07183.oddDyadicCoeff_oddDyadicTrigPoly`.
* **Complex DFT/IDFT inversion & imaginary-part coefficient identity**:
  `Papers.arxiv_2505_07183.complexDFT`, `Papers.arxiv_2505_07183.complexIDFT`,
  `Papers.arxiv_2505_07183.complexIDFT_complexDFT`,
  `Papers.arxiv_2505_07183.complexDFT_complexIDFT`,
  `Papers.arxiv_2505_07183.oddDyadicCoeff_mul_neg_one_pow_eq_two_mul_im_complexIDFT`,
  `Papers.arxiv_2505_07183.im_complexIDFT_ofReal_zero`,
  `Papers.arxiv_2505_07183.im_complexIDFT_ofReal_dyadicHalfCount`.
* **Non-periodic cut-off extension & shifted trigonometric interpolation**:
  `Papers.arxiv_2505_07183.cutoffOrigin`, `Papers.arxiv_2505_07183.cutoffHalfPeriod`,
  `Papers.arxiv_2505_07183.cutoffHalfPeriod_pos`, `Papers.arxiv_2505_07183.IsIntervalCutoff`,
  `Papers.arxiv_2505_07183.isIntervalCutoff_of_continuous_of_lt`,
  `Papers.arxiv_2505_07183.isIntervalCutoff_smoothCutoff`,
  `Papers.arxiv_2505_07183.contDiff_and_isIntervalCutoff_smoothCutoff`,
  `Papers.arxiv_2505_07183.cutoffPeriodicExt`, `Papers.arxiv_2505_07183.odd_cutoffPeriodicExt`,
  `Papers.arxiv_2505_07183.periodic_cutoffPeriodicExt`,
  `Papers.arxiv_2505_07183.cutoffPeriodicExt_eq_on_Icc`,
  `Papers.arxiv_2505_07183.contDiffOn_cutoffWindowed`,
  `Papers.arxiv_2505_07183.contDiffOn_cutoffPeriodicExt_shift`,
  `Papers.arxiv_2505_07183.nonperiodicTrigCoeff`,
  `Papers.arxiv_2505_07183.nonperiodicTrigInterp`,
  `Papers.arxiv_2505_07183.nonperiodicTrigInterp_eq_sum`,
  `Papers.arxiv_2505_07183.nonperiodicTrigInterp_eq_of_mem_Icc`,
  `Papers.arxiv_2505_07183.nonperiodicTrigInterp_quadratic_witness`.

## Source correspondence

* `arXiv:2505.07183v1`, §2:
  * `\label{main_thm}`, `\label{aj_odd}`
    (lines 74–90): dyadic odd `2b`-periodic sine interpolation on `N = 2M = 2^(q + 1)` grid nodes.
  * Line 93: inverse discrete Fourier transform imaginary-part formula for `{a_j (-1)^j}`.
  * `\label{ob}` and lines 98–120: smooth plateau cut-off extension on `[s - δ, e + δ]`, odd
    `2b`-periodic extension, and shifted non-periodic trigonometric interpolation `\hat{f}_M` on
    `[s, e]`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff

namespace Papers.arxiv_2505_07183

/-! ### 1. Dyadic Grid and Odd `2b`-Periodic Trigonometric Interpolation -/

section DyadicOddInterp

/-- Dyadic half-period mode bound `M = 2 ^ q`. -/
def dyadicHalfCount (q : ℕ) : ℕ := 2 ^ q
theorem dyadicHalfCount_def (q : ℕ) : dyadicHalfCount q = 2 ^ q := rfl
@[simp, grind =] theorem dyadicHalfCount_apply (q : ℕ) : dyadicHalfCount q = 2 ^ q := rfl

/-- `dyadicHalfCount q` is strictly positive for every `q : ℕ`. -/
theorem dyadicHalfCount_pos (q : ℕ) : 0 < dyadicHalfCount q := by
  rw [dyadicHalfCount_def]; positivity

/-- `1 ≤ dyadicHalfCount q` for every `q : ℕ`. -/
theorem one_le_dyadicHalfCount (q : ℕ) : 1 ≤ dyadicHalfCount q :=
  Nat.succ_le_of_lt (dyadicHalfCount_pos q)

/-- Whenever `1 ≤ q`, the dyadic half-count satisfies `2 ≤ dyadicHalfCount q`. -/
theorem two_le_dyadicHalfCount {q : ℕ} (hq : 1 ≤ q) : 2 ≤ dyadicHalfCount q := by
  rw [dyadicHalfCount_def]
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq

/-- Whenever `1 ≤ q`, `dyadicHalfCount q = 2 ^ q` is even. -/
theorem even_dyadicHalfCount {q : ℕ} (hq : 1 ≤ q) : Even (dyadicHalfCount q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [dyadicHalfCount_def, pow_succ']
  exact even_two_mul (2 ^ r)

/-- Full-period dyadic grid node count `N = 2 ^ (q + 1)`. -/
def dyadicGridCount (q : ℕ) : ℕ := 2 ^ (q + 1)
theorem dyadicGridCount_def (q : ℕ) : dyadicGridCount q = 2 ^ (q + 1) := rfl
@[simp, grind =] theorem dyadicGridCount_apply (q : ℕ) : dyadicGridCount q = 2 ^ (q + 1) := rfl

/-- `dyadicGridCount q` is strictly positive for every `q : ℕ`. -/
theorem dyadicGridCount_pos (q : ℕ) : 0 < dyadicGridCount q := by
  rw [dyadicGridCount_def]; positivity

/-- Dyadic full-grid factorization `N = 2 M`, i.e., `dyadicGridCount q = 2 * dyadicHalfCount q`. -/
theorem dyadicGridCount_eq_two_mul_dyadicHalfCount (q : ℕ) :
    dyadicGridCount q = 2 * dyadicHalfCount q := by
  rw [dyadicGridCount_def, dyadicHalfCount_def, pow_succ']

/-- Whenever `1 ≤ q`, the full dyadic grid has at least `4` nodes (`4 ≤ dyadicGridCount q`). -/
theorem four_le_dyadicGridCount {q : ℕ} (hq : 1 ≤ q) : 4 ≤ dyadicGridCount q := by
  have h2 := two_le_dyadicHalfCount hq
  have hmul := dyadicGridCount_eq_two_mul_dyadicHalfCount q
  omega

/-- Equispaced dyadic grid spacing `λ = 2 b / N` on `[-b, b]` for `N = dyadicGridCount q`. -/
noncomputable def dyadicGridStep (b : ℝ) (q : ℕ) : ℝ := 2 * b / (dyadicGridCount q : ℝ)
theorem dyadicGridStep_def (b : ℝ) (q : ℕ) :
    dyadicGridStep b q = 2 * b / (dyadicGridCount q : ℝ) := rfl
@[simp, grind =] theorem dyadicGridStep_apply (b : ℝ) (q : ℕ) :
    dyadicGridStep b q = 2 * b / (dyadicGridCount q : ℝ) := rfl

/-- Half-period expression `λ = b / M` for `dyadicGridStep b q`. -/
theorem dyadicGridStep_eq_div_dyadicHalfCount (b : ℝ) (q : ℕ) :
    dyadicGridStep b q = b / (dyadicHalfCount q : ℝ) := by
  rw [dyadicGridStep_def, dyadicGridCount_eq_two_mul_dyadicHalfCount, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left b _ two_ne_zero]

/-- Strict positivity of `dyadicGridStep b q` when `0 < b`. -/
theorem dyadicGridStep_pos {b : ℝ} (hb : 0 < b) (q : ℕ) : 0 < dyadicGridStep b q := by
  rw [dyadicGridStep_def]
  have hN : (0 : ℝ) < dyadicGridCount q := by exact_mod_cast dyadicGridCount_pos q
  positivity

/-- The `j`-th equispaced dyadic grid node `x_j = -b + j λ` on `[-b, b)`. -/
noncomputable def dyadicGridNode (b : ℝ) (q : ℕ) (j : ℕ) : ℝ := -b + (j : ℝ) * dyadicGridStep b q
theorem dyadicGridNode_def (b : ℝ) (q : ℕ) (j : ℕ) :
    dyadicGridNode b q j = -b + (j : ℝ) * dyadicGridStep b q := rfl
@[simp, grind =] theorem dyadicGridNode_apply (b : ℝ) (q : ℕ) (j : ℕ) :
    dyadicGridNode b q j = -b + (j : ℝ) * dyadicGridStep b q := rfl

/-- `dyadicGridNode b q j` coincides with `SineCollocation.oddPeriodicGridNode` at half-count
`M = dyadicHalfCount q`. -/
theorem dyadicGridNode_eq_oddPeriodicGridNode (b : ℝ) (q : ℕ) (j : ℕ) :
    dyadicGridNode b q j = SineCollocation.oddPeriodicGridNode b (dyadicHalfCount q) j := by
  rw [dyadicGridNode_def, dyadicGridStep_def, dyadicGridCount_eq_two_mul_dyadicHalfCount,
    SineCollocation.oddPeriodicGridNode_apply, Nat.cast_mul, Nat.cast_ofNat]

/-- The initial dyadic grid node `x_0` equals `-b`. -/
theorem dyadicGridNode_zero (b : ℝ) (q : ℕ) : dyadicGridNode b q 0 = -b := by
  rw [dyadicGridNode_def, Nat.cast_zero, zero_mul, add_zero]

/-- The midpoint dyadic grid node `x_M` (`M = dyadicHalfCount q`) equals `0`. -/
theorem dyadicGridNode_dyadicHalfCount (b : ℝ) (q : ℕ) :
    dyadicGridNode b q (dyadicHalfCount q) = 0 := by
  have hM : (dyadicHalfCount q : ℝ) ≠ 0 := by exact_mod_cast (dyadicHalfCount_pos q).ne'
  rw [dyadicGridNode_def, dyadicGridStep_eq_div_dyadicHalfCount, mul_div_cancel₀ _ hM]
  ring

/-- Every dyadic grid node `dyadicGridNode b q k.1` (`k : Fin (dyadicGridCount q)`) lies in
`[-b, b)` whenever `0 < b`. -/
theorem dyadicGridNode_mem_Ico {b : ℝ} (hb : 0 < b) (q : ℕ) (k : Fin (dyadicGridCount q)) :
    dyadicGridNode b q k.1 ∈ Set.Ico (-b) b := by
  have hstep := dyadicGridStep_pos hb q
  have hN : (0 : ℝ) < dyadicGridCount q := by exact_mod_cast dyadicGridCount_pos q
  have hk_lt : (k.1 : ℝ) < dyadicGridCount q := by exact_mod_cast k.2
  rw [dyadicGridNode_def]
  refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg k.1) hstep.le], ?_⟩
  rw [dyadicGridStep_def]
  have hprod : (k.1 : ℝ) * (2 * b / (dyadicGridCount q : ℝ)) < 2 * b := by
    rw [show (k.1 : ℝ) * (2 * b / (dyadicGridCount q : ℝ)) =
      ((k.1 : ℝ) * (2 * b)) / (dyadicGridCount q : ℝ) by ring, div_lt_iff₀ hN]
    nlinarith
  linarith

/-- Odd sine trigonometric polynomial `f_M(x) = ∑_{0 < j < M} a_j sin(j π x / b)` of degree at
most `M - 1` (`M = dyadicHalfCount q`). -/
noncomputable def oddDyadicTrigPoly (b : ℝ) (q : ℕ)
    (a : Fin (dyadicHalfCount q - 1) → ℝ) (x : ℝ) : ℝ :=
  SineCollocation.sinePoly b (dyadicHalfCount q) a x
theorem oddDyadicTrigPoly_def (b : ℝ) (q : ℕ) (a : Fin (dyadicHalfCount q - 1) → ℝ) :
    oddDyadicTrigPoly b q a = SineCollocation.sinePoly b (dyadicHalfCount q) a := rfl
@[simp, grind =] theorem oddDyadicTrigPoly_apply (b : ℝ) (q : ℕ)
    (a : Fin (dyadicHalfCount q - 1) → ℝ) (x : ℝ) :
    oddDyadicTrigPoly b q a x = SineCollocation.sinePoly b (dyadicHalfCount q) a x := rfl

/-- Explicit finite sine-series expansion of `oddDyadicTrigPoly b q a x`. -/
theorem oddDyadicTrigPoly_eq_sum (b : ℝ) (q : ℕ)
    (a : Fin (dyadicHalfCount q - 1) → ℝ) (x : ℝ) :
    oddDyadicTrigPoly b q a x =
      ∑ j : Fin (dyadicHalfCount q - 1),
        a j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) := by
  rw [oddDyadicTrigPoly_apply, SineCollocation.sinePoly_apply]

/-- `oddDyadicTrigPoly b q a` is odd on `ℝ`. -/
theorem odd_oddDyadicTrigPoly (b : ℝ) (q : ℕ) (a : Fin (dyadicHalfCount q - 1) → ℝ) :
    Function.Odd (oddDyadicTrigPoly b q a) := by
  rw [oddDyadicTrigPoly_def]
  exact SineCollocation.odd_sinePoly b (dyadicHalfCount q) a

/-- `oddDyadicTrigPoly b q a` is `2 * b`-periodic when `b ≠ 0`. -/
theorem periodic_oddDyadicTrigPoly {b : ℝ} (hb : b ≠ 0) (q : ℕ)
    (a : Fin (dyadicHalfCount q - 1) → ℝ) :
    Function.Periodic (oddDyadicTrigPoly b q a) (2 * b) := by
  rw [oddDyadicTrigPoly_def]
  exact SineCollocation.periodic_sinePoly hb (dyadicHalfCount q) a

/-- `oddDyadicTrigPoly b q a` is `C^n` on `ℝ` for every `n : WithTop ℕ∞`. -/
theorem contDiff_oddDyadicTrigPoly {n : WithTop ℕ∞} (b : ℝ) (q : ℕ)
    (a : Fin (dyadicHalfCount q - 1) → ℝ) :
    ContDiff ℝ n (oddDyadicTrigPoly b q a) := by
  rw [oddDyadicTrigPoly_def]
  exact SineCollocation.contDiff_sinePoly b (dyadicHalfCount q) a

/-- Closed-form discrete sine interpolation coefficient
`a_{j+1} = (2 / N) ∑_{0 < k < N} (-1)^{j+1} y_k sin(2 π (j + 1) k / N)` for `N = 2^(q + 1)` and
`0 ≤ j < M - 1` (`M = 2^q`). -/
noncomputable def oddDyadicCoeff (q : ℕ) (y : Fin (dyadicGridCount q) → ℝ)
    (j : Fin (dyadicHalfCount q - 1)) : ℝ :=
  (2 / (dyadicGridCount q : ℝ)) *
    ∑ k ∈ Finset.univ.filter (fun k : Fin (dyadicGridCount q) ↦ 0 < k.1),
      (-1 : ℝ) ^ (j.1 + 1) * y k *
        Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) / (dyadicGridCount q : ℝ))

theorem oddDyadicCoeff_def (q : ℕ) (y : Fin (dyadicGridCount q) → ℝ)
    (j : Fin (dyadicHalfCount q - 1)) :
    oddDyadicCoeff q y j =
      (2 / (dyadicGridCount q : ℝ)) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (dyadicGridCount q) ↦ 0 < k.1),
          (-1 : ℝ) ^ (j.1 + 1) * y k *
            Real.sin
              (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) / (dyadicGridCount q : ℝ)) := rfl

@[simp, grind =]
theorem oddDyadicCoeff_apply (q : ℕ) (y : Fin (dyadicGridCount q) → ℝ)
    (j : Fin (dyadicHalfCount q - 1)) :
    oddDyadicCoeff q y j =
      (2 / (dyadicGridCount q : ℝ)) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (dyadicGridCount q) ↦ 0 < k.1),
          (-1 : ℝ) ^ (j.1 + 1) * y k *
            Real.sin
              (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) / (dyadicGridCount q : ℝ)) := rfl

/-- Full-grid sum representation of `oddDyadicCoeff` over all `k : Fin (dyadicGridCount q)`
(since the `k = 0` summand vanishes). -/
theorem oddDyadicCoeff_eq_sum_univ (q : ℕ) (y : Fin (dyadicGridCount q) → ℝ)
    (j : Fin (dyadicHalfCount q - 1)) :
    oddDyadicCoeff q y j =
      (2 / (dyadicGridCount q : ℝ)) *
        ∑ k : Fin (dyadicGridCount q),
          (-1 : ℝ) ^ (j.1 + 1) * y k *
            Real.sin
              (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) / (dyadicGridCount q : ℝ)) := by
  rw [oddDyadicCoeff_def, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 < k.1
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk, show k.1 = 0 by omega, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
      mul_zero]

/-- `oddDyadicCoeff` agrees with `SineCollocation.oddSineInterpCoeff` at `M = dyadicHalfCount q`
along the canonical index identification `2 * dyadicHalfCount q = dyadicGridCount q`. -/
theorem oddDyadicCoeff_eq_oddSineInterpCoeff (q : ℕ) (y : Fin (dyadicGridCount q) → ℝ)
    (j : Fin (dyadicHalfCount q - 1)) :
    oddDyadicCoeff q y j =
      SineCollocation.oddSineInterpCoeff (dyadicHalfCount q)
        (fun k ↦ y (Fin.cast (dyadicGridCount_eq_two_mul_dyadicHalfCount q).symm k)) j := by
  have hN := dyadicGridCount_eq_two_mul_dyadicHalfCount q
  rw [oddDyadicCoeff_eq_sum_univ, SineCollocation.oddSineInterpCoeff_eq_sum_univ]
  have hcast : (dyadicGridCount q : ℝ) = 2 * (dyadicHalfCount q : ℝ) := by
    rw [hN, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast]
  congr 1
  refine (Equiv.sum_comp (Fin.castOrderIso hN.symm).toEquiv fun k : Fin (dyadicGridCount q) ↦
    (-1 : ℝ) ^ (j.1 + 1) * y k *
      Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) /
        (2 * (dyadicHalfCount q : ℝ)))).symm

/-- For any odd `2 * b`-periodic function `f` (`0 < b`, `1 ≤ q`), `oddDyadicTrigPoly` with
coefficients `oddDyadicCoeff` interpolates `f` at all `dyadicGridCount q` equispaced grid nodes
on `[-b, b)`. -/
theorem oddDyadicTrigPoly_oddDyadicCoeff_eq {b : ℝ} {q : ℕ} (hb : 0 < b) (hq : 1 ≤ q)
    {f : ℝ → ℝ} (hodd : Function.Odd f) (hper : Function.Periodic f (2 * b))
    (k : Fin (dyadicGridCount q)) :
    oddDyadicTrigPoly b q (oddDyadicCoeff q (fun r ↦ f (dyadicGridNode b q r.1)))
      (dyadicGridNode b q k.1) = f (dyadicGridNode b q k.1) := by
  have hM : 1 ≤ dyadicHalfCount q := Nat.one_le_of_lt (two_le_dyadicHalfCount hq)
  have hN := dyadicGridCount_eq_two_mul_dyadicHalfCount q
  have hcoeff : oddDyadicCoeff q (fun r ↦ f (dyadicGridNode b q r.1)) =
      SineCollocation.oddSineInterpCoeff (dyadicHalfCount q)
        (fun r ↦ f (SineCollocation.oddPeriodicGridNode b (dyadicHalfCount q) r.1)) := by
    ext j
    rw [oddDyadicCoeff_eq_oddSineInterpCoeff]
    simp only [Fin.val_cast, dyadicGridNode_eq_oddPeriodicGridNode]
  let k' : Fin (2 * dyadicHalfCount q) := Fin.cast hN k
  have hk_val : k'.1 = k.1 := rfl
  rw [oddDyadicTrigPoly_apply, hcoeff, dyadicGridNode_eq_oddPeriodicGridNode, ← hk_val]
  exact SineCollocation.sinePoly_oddSineInterpCoeff_eq hb hM hodd hper k'

/-- **Existence and uniqueness of dyadic odd `2 * b`-periodic sine interpolation**:
for `0 < b`, `1 ≤ q`, and any odd `2 * b`-periodic function `f : ℝ → ℝ`, there exists a unique
coefficient vector `a : Fin (dyadicHalfCount q - 1) → ℝ` such that `oddDyadicTrigPoly b q a`
agrees with `f` at all `N = dyadicGridCount q` equispaced grid nodes on `[-b, b)`. -/
theorem existsUnique_oddDyadicTrigPoly_interp {b : ℝ} {q : ℕ} (hb : 0 < b) (hq : 1 ≤ q)
    {f : ℝ → ℝ} (hodd : Function.Odd f) (hper : Function.Periodic f (2 * b)) :
    ∃! a : Fin (dyadicHalfCount q - 1) → ℝ,
      ∀ k : Fin (dyadicGridCount q),
        oddDyadicTrigPoly b q a (dyadicGridNode b q k.1) = f (dyadicGridNode b q k.1) := by
  have hM : 1 ≤ dyadicHalfCount q := Nat.one_le_of_lt (two_le_dyadicHalfCount hq)
  have hN := dyadicGridCount_eq_two_mul_dyadicHalfCount q
  obtain ⟨_, _, hc_uniq⟩ :=
    SineCollocation.existsUnique_sinePoly_interp_of_odd_periodic hb hM hodd hper
  refine ⟨oddDyadicCoeff q (fun r ↦ f (dyadicGridNode b q r.1)),
    oddDyadicTrigPoly_oddDyadicCoeff_eq hb hq hodd hper, fun a ha ↦ ?_⟩
  have ha' : ∀ k : Fin (2 * dyadicHalfCount q),
      SineCollocation.sinePoly b (dyadicHalfCount q) a
        (SineCollocation.oddPeriodicGridNode b (dyadicHalfCount q) k.1) =
      f (SineCollocation.oddPeriodicGridNode b (dyadicHalfCount q) k.1) := fun k ↦ by
    have hk := ha (Fin.cast hN.symm k)
    rwa [oddDyadicTrigPoly_apply, Fin.val_cast, dyadicGridNode_eq_oddPeriodicGridNode] at hk
  have hc0 : ∀ k : Fin (2 * dyadicHalfCount q),
      SineCollocation.sinePoly b (dyadicHalfCount q)
        (oddDyadicCoeff q (fun r ↦ f (dyadicGridNode b q r.1)))
        (SineCollocation.oddPeriodicGridNode b (dyadicHalfCount q) k.1) =
      f (SineCollocation.oddPeriodicGridNode b (dyadicHalfCount q) k.1) := fun k ↦ by
    have hk := oddDyadicTrigPoly_oddDyadicCoeff_eq hb hq hodd hper (Fin.cast hN.symm k)
    rwa [oddDyadicTrigPoly_apply, Fin.val_cast, dyadicGridNode_eq_oddPeriodicGridNode] at hk
  exact (hc_uniq a ha').trans (hc_uniq _ hc0).symm

/-- Exact coefficient recovery: `oddDyadicCoeff` applied to the grid evaluations of any sine
polynomial `oddDyadicTrigPoly b q a` (`0 < b`, `1 ≤ q`) recovers `a` identically. -/
theorem oddDyadicCoeff_oddDyadicTrigPoly {b : ℝ} {q : ℕ} (hb : 0 < b) (hq : 1 ≤ q)
    (a : Fin (dyadicHalfCount q - 1) → ℝ) :
    oddDyadicCoeff q (fun k ↦ oddDyadicTrigPoly b q a (dyadicGridNode b q k.1)) = a := by
  have hodd := odd_oddDyadicTrigPoly b q a
  have hper := periodic_oddDyadicTrigPoly hb.ne' q a
  obtain ⟨c, _, hc_uniq⟩ := existsUnique_oddDyadicTrigPoly_interp hb hq hodd hper
  exact (hc_uniq _ (oddDyadicTrigPoly_oddDyadicCoeff_eq hb hq hodd hper)).trans
    (hc_uniq a fun _ ↦ rfl).symm

end DyadicOddInterp

/-! ### 2. Complex DFT/IDFT Inversion and Imaginary-Part Coefficient Identity -/

section ComplexDFT

/-- Standard `N`-point complex discrete Fourier transform
`X_k = ∑_{j = 0}^{N - 1} x_j exp(-2 π i j k / N)`. -/
noncomputable def complexDFT (N : ℕ) (x : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ j : Fin N,
    x j * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))

theorem complexDFT_def (N : ℕ) (x : Fin N → ℂ) (k : Fin N) :
    complexDFT N x k =
      ∑ j : Fin N,
        x j * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) := rfl

@[simp, grind =]
theorem complexDFT_apply (N : ℕ) (x : Fin N → ℂ) (k : Fin N) :
    complexDFT N x k =
      ∑ j : Fin N,
        x j * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) := rfl

/-- Standard `N`-point complex inverse discrete Fourier transform
`x_j = (1 / N) ∑_{k = 0}^{N - 1} y_k exp(2 π i j k / N)`. -/
noncomputable def complexIDFT (N : ℕ) (y : Fin N → ℂ) (j : Fin N) : ℂ :=
  (1 / (N : ℂ)) *
    ∑ k : Fin N,
      y k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))

theorem complexIDFT_def (N : ℕ) (y : Fin N → ℂ) (j : Fin N) :
    complexIDFT N y j =
      (1 / (N : ℂ)) *
        ∑ k : Fin N,
          y k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) := rfl

@[simp, grind =]
theorem complexIDFT_apply (N : ℕ) (y : Fin N → ℂ) (j : Fin N) :
    complexIDFT N y j =
      (1 / (N : ℂ)) *
        ∑ k : Fin N,
          y k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) := rfl

private lemma sum_dft_character_orthog {N : ℕ} (hN : 0 < N) (j m : Fin N) :
    (∑ k : Fin N,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))) =
      if j = m then (N : ℂ) else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hjm : j = m
  · subst hjm
    rw [ite_eq_left rfl]
    have h1 : ∀ k : Fin N,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) = 1 :=
      fun k ↦ by rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    simp_rw [h1]
    simp
  · rw [ite_eq_right hjm]
    let d : ℤ := (j.1 : ℤ) - (m.1 : ℤ)
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (N : ℂ))
    have hterm : ∀ k : Fin N,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) =
          ζ ^ k.1 := fun k ↦ by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; dsimp [d]; push_cast; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) N]
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul,
        show (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (N : ℂ)) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hd_eq : (d : ℂ) = (n : ℂ) * (N : ℂ) := by
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (d : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (N : ℂ)) := by
          calc (2 * (Real.pi : ℂ) * Complex.I) * (d : ℂ)
              = (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (N : ℂ)) * (N : ℂ) := by
                  field_simp [hN_ne]
            _ = ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (N : ℂ) := by rw [hn]
            _ = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (N : ℂ)) := by ring
        exact mul_left_cancel₀ h2pi_ne hmul
      have hd_int : d = n * (N : ℤ) := by exact_mod_cast hd_eq
      have hj_lt : (j.1 : ℤ) < N := by exact_mod_cast j.2
      have hm_lt : (m.1 : ℤ) < N := by exact_mod_cast m.2
      have hd_lower : -(N : ℤ) < d := by dsimp [d]; omega
      have hd_upper : d < (N : ℤ) := by dsimp [d]; omega
      have hn0 : n = 0 := by
        rcases lt_trichotomy n 0 with hlt | rfl | hgt
        · exfalso; nlinarith [ (by omega : n ≤ -1) ]
        · rfl
        · exfalso; nlinarith [ (by omega : 1 ≤ n) ]
      have hj_eq_m : j.1 = m.1 := by rw [hn0, zero_mul] at hd_int; dsimp [d] at hd_int; omega
      exact hjm (Fin.ext hj_eq_m)
    rw [geom_sum_eq hζ_ne N, hζN, sub_self, zero_div]

/-- **Exact DFT inversion (`complexIDFT ∘ complexDFT = id`)**: for `0 < N`, `complexIDFT N` is the
left inverse of `complexDFT N` on `Fin N → ℂ`. -/
theorem complexIDFT_complexDFT {N : ℕ} (hN : 0 < N) (x : Fin N → ℂ) :
    complexIDFT N (complexDFT N x) = x := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext j
  rw [complexIDFT_apply]
  simp only [complexDFT_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin N,
      (∑ k : Fin N,
        x m * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))) =
        x m * if j = m then (N : ℂ) else 0 := fun m ↦ by
    rw [← sum_dft_character_orthog hN j m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp [hN_ne]

/-- **Exact IDFT inversion (`complexDFT ∘ complexIDFT = id`)**: for `0 < N`, `complexIDFT N` is the
right inverse of `complexDFT N` on `Fin N → ℂ`. -/
theorem complexDFT_complexIDFT {N : ℕ} (hN : 0 < N) (y : Fin N → ℂ) :
    complexDFT N (complexIDFT N y) = y := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext k
  rw [complexDFT_apply]
  have hpull :
      (∑ j : Fin N,
        complexIDFT N y j *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))) =
      (1 / (N : ℂ)) * ∑ j : Fin N, ∑ m : Fin N,
        y m * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (m.1 : ℂ) / (N : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [complexIDFT_apply, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hpull, Finset.sum_comm]
  have hinner : ∀ m : Fin N,
      (∑ j : Fin N,
        y m * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (m.1 : ℂ) / (N : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)))) =
        y m * if m = k then (N : ℂ) else 0 := fun m ↦ by
    rw [← sum_dft_character_orthog hN m k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (m.1 : ℂ) / (N : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (j.1 : ℂ) / (N : ℂ) := by ring
    have h2 : -2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (N : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (j.1 : ℂ) / (N : ℂ) := by ring
    rw [h1, h2]; ring
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hN_ne]

/-- Index bound embedding harmonic index `j.1 + 1` (`j : Fin (dyadicHalfCount q - 1)`) into the
full dyadic frequency range `Fin (dyadicGridCount q)`. -/
theorem add_one_lt_dyadicGridCount {q : ℕ} (j : Fin (dyadicHalfCount q - 1)) :
    j.1 + 1 < dyadicGridCount q := by
  have hj := j.2
  have hN := dyadicGridCount_eq_two_mul_dyadicHalfCount q
  omega

/-- **IFFT imaginary-part coefficient identity**: for any real sample vector
`y : Fin (dyadicGridCount q) → ℝ` and harmonic index `j : Fin (dyadicHalfCount q - 1)`,
`oddDyadicCoeff q y j * (-1) ^ (j + 1) = 2 * Im(complexIDFT N y (j + 1))`. -/
theorem oddDyadicCoeff_mul_neg_one_pow_eq_two_mul_im_complexIDFT {q : ℕ}
    (y : Fin (dyadicGridCount q) → ℝ) (j : Fin (dyadicHalfCount q - 1)) :
    oddDyadicCoeff q y j * (-1 : ℝ) ^ (j.1 + 1) =
      2 * (complexIDFT (dyadicGridCount q) (fun k ↦ (y k : ℂ))
        ⟨j.1 + 1, add_one_lt_dyadicGridCount j⟩).im := by
  have hpow : (-1 : ℝ) ^ (j.1 + 1) * (-1 : ℝ) ^ (j.1 + 1) = 1 := by
    rw [← pow_add, ← two_mul]; exact (even_two_mul (j.1 + 1)).neg_one_pow
  rw [oddDyadicCoeff_eq_sum_univ, mul_assoc, Finset.sum_mul, complexIDFT_apply]
  have him_scale :
      ((1 / (dyadicGridCount q : ℂ)) *
        ∑ k : Fin (dyadicGridCount q),
          (y k : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((j.1 + 1 : ℕ) : ℂ) * (k.1 : ℂ) / (dyadicGridCount q : ℂ))).im =
      (1 / (dyadicGridCount q : ℝ)) *
        ∑ k : Fin (dyadicGridCount q),
          y k * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) /
            (dyadicGridCount q : ℝ)) := by
    rw [show (1 / (dyadicGridCount q : ℂ)) = (((1 / (dyadicGridCount q : ℝ)) : ℝ) : ℂ) by
        push_cast; rfl,
      Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let θ : ℝ := 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) / (dyadicGridCount q : ℝ)
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((j.1 + 1 : ℕ) : ℂ) * (k.1 : ℂ) /
        (dyadicGridCount q : ℂ) = (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [harg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [him_scale, ← mul_assoc, show (2 : ℝ) * (1 / (dyadicGridCount q : ℝ)) =
    2 / (dyadicGridCount q : ℝ) by ring]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination y k *
    Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) / (dyadicGridCount q : ℝ)) * hpow

/-- For any real sample vector `y`, the `0`-th mode of `complexIDFT (dyadicGridCount q)` has zero
imaginary part. -/
theorem im_complexIDFT_ofReal_zero (q : ℕ) (y : Fin (dyadicGridCount q) → ℝ) :
    (complexIDFT (dyadicGridCount q) (fun k ↦ (y k : ℂ)) ⟨0, dyadicGridCount_pos q⟩).im = 0 := by
  rw [complexIDFT_apply,
    show (1 / (dyadicGridCount q : ℂ)) = (((1 / (dyadicGridCount q : ℝ)) : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.im_ofReal_mul, Complex.im_sum]
  simp

/-- For any real sample vector `y`, the Nyquist mode `M = dyadicHalfCount q` of
`complexIDFT (dyadicGridCount q)` has zero imaginary part. -/
theorem im_complexIDFT_ofReal_dyadicHalfCount (q : ℕ) (y : Fin (dyadicGridCount q) → ℝ) :
    (complexIDFT (dyadicGridCount q) (fun k ↦ (y k : ℂ))
      ⟨dyadicHalfCount q, by
        have := dyadicHalfCount_pos q
        have := dyadicGridCount_eq_two_mul_dyadicHalfCount q
        omega⟩).im = 0 := by
  have hM_ne : (dyadicHalfCount q : ℝ) ≠ 0 := by exact_mod_cast (dyadicHalfCount_pos q).ne'
  rw [complexIDFT_apply,
    show (1 / (dyadicGridCount q : ℂ)) = (((1 / (dyadicGridCount q : ℝ)) : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.im_ofReal_mul, Complex.im_sum]
  have hzero : ∀ k : Fin (dyadicGridCount q),
      ((y k : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (dyadicHalfCount q : ℂ) * (k.1 : ℂ) / (dyadicGridCount q : ℂ))).im = 0 := fun k ↦ by
    let θ : ℝ := (k.1 : ℝ) * Real.pi
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (dyadicHalfCount q : ℂ) * (k.1 : ℂ) /
        (dyadicGridCount q : ℂ) = (θ : ℂ) * Complex.I := by
      have hcast : (dyadicGridCount q : ℂ) = 2 * (dyadicHalfCount q : ℂ) := by
        rw [dyadicGridCount_eq_two_mul_dyadicHalfCount, Nat.cast_mul, Nat.cast_ofNat]
      have hMc : (dyadicHalfCount q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_ne
      rw [hcast]; dsimp [θ]; push_cast; field_simp [hMc]
    rw [harg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    dsimp [θ]; rw [Real.sin_nat_mul_pi, mul_zero]
  simp_rw [hzero]
  simp

end ComplexDFT

/-! ### 3. Non-Periodic Cut-Off Extension and Shifted Trigonometric Interpolation -/

section NonperiodicCutoff

/-- Left cut-off origin `o = s - δ` shifting `[s - δ, e + δ]` to `[0, b]`. -/
def cutoffOrigin (s δ : ℝ) : ℝ := s - δ
theorem cutoffOrigin_def (s δ : ℝ) : cutoffOrigin s δ = s - δ := rfl
@[simp, grind =] theorem cutoffOrigin_apply (s δ : ℝ) : cutoffOrigin s δ = s - δ := rfl

/-- Extended cut-off half-period `b = e + δ - o = e - s + 2 δ`. -/
def cutoffHalfPeriod (s e δ : ℝ) : ℝ := e + δ - cutoffOrigin s δ
theorem cutoffHalfPeriod_def (s e δ : ℝ) :
    cutoffHalfPeriod s e δ = e + δ - cutoffOrigin s δ := rfl
@[simp, grind =] theorem cutoffHalfPeriod_apply (s e δ : ℝ) :
    cutoffHalfPeriod s e δ = e + δ - cutoffOrigin s δ := rfl

/-- Expanded formula `cutoffHalfPeriod s e δ = e - s + 2 * δ`. -/
theorem cutoffHalfPeriod_eq (s e δ : ℝ) : cutoffHalfPeriod s e δ = e - s + 2 * δ := by
  rw [cutoffHalfPeriod_def, cutoffOrigin_def]; ring

/-- Strict positivity of `cutoffHalfPeriod s e δ` when `s < e` and `0 < δ`. -/
theorem cutoffHalfPeriod_pos {s e δ : ℝ} (hse : s < e) (hδ : 0 < δ) :
    0 < cutoffHalfPeriod s e δ := by
  rw [cutoffHalfPeriod_eq]; linarith

/-- Plateau cut-off property on `[s, e]` with transition margin `δ`: `h = 1` on `[s, e]` and
`h = 0` outside `(s - δ, e + δ)` (including the endpoints `s - δ` and `e + δ`). -/
def IsIntervalCutoff (s e δ : ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc s e, h x = 1) ∧ (∀ x, x ≤ s - δ ∨ e + δ ≤ x → h x = 0)

theorem isIntervalCutoff_def (s e δ : ℝ) (h : ℝ → ℝ) :
    IsIntervalCutoff s e δ h =
      ((∀ x ∈ Set.Icc s e, h x = 1) ∧ (∀ x, x ≤ s - δ ∨ e + δ ≤ x → h x = 0)) := rfl

@[simp, grind =]
theorem isIntervalCutoff_iff {s e δ : ℝ} {h : ℝ → ℝ} :
    IsIntervalCutoff s e δ h ↔
      (∀ x ∈ Set.Icc s e, h x = 1) ∧ (∀ x, x ≤ s - δ ∨ e + δ ≤ x → h x = 0) := Iff.rfl

/-- On `[s, e]`, any `IsIntervalCutoff s e δ h` evaluates to `1`. -/
theorem IsIntervalCutoff.eq_one_of_mem_Icc {s e δ x : ℝ} {h : ℝ → ℝ}
    (hh : IsIntervalCutoff s e δ h) (hx : x ∈ Set.Icc s e) : h x = 1 :=
  hh.1 x hx

/-- For `x ≤ s - δ`, any `IsIntervalCutoff s e δ h` vanishes. -/
theorem IsIntervalCutoff.eq_zero_of_le {s e δ x : ℝ} {h : ℝ → ℝ}
    (hh : IsIntervalCutoff s e δ h) (hx : x ≤ s - δ) : h x = 0 :=
  hh.2 x (Or.inl hx)

/-- For `e + δ ≤ x`, any `IsIntervalCutoff s e δ h` vanishes. -/
theorem IsIntervalCutoff.eq_zero_of_ge {s e δ x : ℝ} {h : ℝ → ℝ}
    (hh : IsIntervalCutoff s e δ h) (hx : e + δ ≤ x) : h x = 0 :=
  hh.2 x (Or.inr hx)

/-- Any continuous function `h : ℝ → ℝ` equal to `1` on `[s, e]` and vanishing on the strict
exterior `{x | x < s - δ ∨ e + δ < x}` also vanishes at the boundary points `s - δ` and `e + δ`,
hence satisfies `IsIntervalCutoff s e δ h`. -/
theorem isIntervalCutoff_of_continuous_of_lt {s e δ : ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) (h1 : ∀ x ∈ Set.Icc s e, h x = 1)
    (h0 : ∀ x, x < s - δ ∨ e + δ < x → h x = 0) :
    IsIntervalCutoff s e δ h := by
  refine ⟨h1, fun x hx ↦ ?_⟩
  have hclosed : IsClosed {t : ℝ | h t = 0} := isClosed_eq hc continuous_const
  rcases hx with hle | hge
  · have hsub : Set.Iic (s - δ) ⊆ {t : ℝ | h t = 0} := by
      rw [← closure_Iio]
      exact closure_minimal (fun t ht ↦ h0 t (Or.inl ht)) hclosed
    exact hsub hle
  · have hsub : Set.Ici (e + δ) ⊆ {t : ℝ | h t = 0} := by
      rw [← closure_Ioi]
      exact closure_minimal (fun t ht ↦ h0 t (Or.inr ht)) hclosed
    exact hsub hge

/-- For `0 < δ`, `SineCollocation.smoothCutoff s e δ` satisfies `IsIntervalCutoff s e δ`. -/
theorem isIntervalCutoff_smoothCutoff {s e δ : ℝ} (hδ : 0 < δ) :
    IsIntervalCutoff s e δ (SineCollocation.smoothCutoff s e δ) := by
  refine ⟨fun x hx ↦ SineCollocation.smoothCutoff_eq_one_of_mem_Icc hδ hx, fun x hx ↦ ?_⟩
  rcases hx with hle | hge
  · exact SineCollocation.smoothCutoff_eq_zero_of_le hδ hle
  · exact SineCollocation.smoothCutoff_eq_zero_of_ge hδ hge

/-- For `0 < δ`, `SineCollocation.smoothCutoff s e δ` is globally `C^∞` on `ℝ` and satisfies
`IsIntervalCutoff s e δ`. -/
theorem contDiff_and_isIntervalCutoff_smoothCutoff {s e δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (SineCollocation.smoothCutoff s e δ) ∧
      IsIntervalCutoff s e δ (SineCollocation.smoothCutoff s e δ) :=
  ⟨SineCollocation.contDiff_smoothCutoff s e δ, isIntervalCutoff_smoothCutoff hδ⟩

/-- Odd `2b`-periodic extension of the shifted cut-off windowed function
`x ↦ h(x + o) f(x + o)` (`o = cutoffOrigin s δ`, `b = cutoffHalfPeriod s e δ`) from `[0, b]` to
`ℝ`. -/
noncomputable def cutoffPeriodicExt (s e δ : ℝ) (h f : ℝ → ℝ) : ℝ → ℝ :=
  SineCollocation.oddPeriodicExtend (cutoffHalfPeriod s e δ)
    (fun x ↦ h (x + cutoffOrigin s δ) * f (x + cutoffOrigin s δ))

theorem cutoffPeriodicExt_def (s e δ : ℝ) (h f : ℝ → ℝ) :
    cutoffPeriodicExt s e δ h f =
      SineCollocation.oddPeriodicExtend (cutoffHalfPeriod s e δ)
        (fun x ↦ h (x + cutoffOrigin s δ) * f (x + cutoffOrigin s δ)) := rfl

@[simp, grind =]
theorem cutoffPeriodicExt_apply (s e δ : ℝ) (h f : ℝ → ℝ) (x : ℝ) :
    cutoffPeriodicExt s e δ h f x =
      SineCollocation.oddPeriodicExtend (cutoffHalfPeriod s e δ)
        (fun t ↦ h (t + cutoffOrigin s δ) * f (t + cutoffOrigin s δ)) x := rfl

/-- When `s < e` and `0 < δ`, `cutoffPeriodicExt s e δ h f` is periodic with period
`2 * cutoffHalfPeriod s e δ`. -/
theorem periodic_cutoffPeriodicExt {s e δ : ℝ} (hse : s < e) (hδ : 0 < δ) (h f : ℝ → ℝ) :
    Function.Periodic (cutoffPeriodicExt s e δ h f) (2 * cutoffHalfPeriod s e δ) := by
  rw [cutoffPeriodicExt_def]
  exact SineCollocation.periodic_oddPeriodicExtend (cutoffHalfPeriod_pos hse hδ).ne' _

/-- When `s < e`, `0 < δ`, and `IsIntervalCutoff s e δ h`, `cutoffPeriodicExt s e δ h f` is odd on
`ℝ`. -/
theorem odd_cutoffPeriodicExt {s e δ : ℝ} (hse : s < e) (hδ : 0 < δ) {h : ℝ → ℝ}
    (hh : IsIntervalCutoff s e δ h) (f : ℝ → ℝ) :
    Function.Odd (cutoffPeriodicExt s e δ h f) := by
  rw [cutoffPeriodicExt_def]
  refine SineCollocation.odd_oddPeriodicExtend (cutoffHalfPeriod_pos hse hδ) ?_ ?_
  · rw [zero_add, cutoffOrigin_def, hh.eq_zero_of_le le_rfl, zero_mul]
  · rw [show cutoffHalfPeriod s e δ + cutoffOrigin s δ = e + δ by
        rw [cutoffHalfPeriod_def]; ring,
      hh.eq_zero_of_ge le_rfl, zero_mul]

/-- On `[0, cutoffHalfPeriod s e δ]`, `cutoffPeriodicExt s e δ h f` agrees with the shifted
windowed function `x ↦ h(x + o) f(x + o)` whenever `s < e`, `0 < δ`, and
`IsIntervalCutoff s e δ h`. -/
theorem cutoffPeriodicExt_eq_windowed_of_mem_Icc {s e δ x : ℝ} (hse : s < e) (hδ : 0 < δ)
    {h : ℝ → ℝ} (hh : IsIntervalCutoff s e δ h) (f : ℝ → ℝ)
    (hx : x ∈ Set.Icc 0 (cutoffHalfPeriod s e δ)) :
    cutoffPeriodicExt s e δ h f x = h (x + cutoffOrigin s δ) * f (x + cutoffOrigin s δ) := by
  rw [cutoffPeriodicExt_apply]
  refine SineCollocation.oddPeriodicExtend_eq_of_mem_Icc (cutoffHalfPeriod_pos hse hδ) ?_ hx
  rw [show cutoffHalfPeriod s e δ + cutoffOrigin s δ = e + δ by
      rw [cutoffHalfPeriod_def]; ring,
    hh.eq_zero_of_ge le_rfl, zero_mul]

/-- On `[s - δ, e + δ]`, `x ↦ cutoffPeriodicExt s e δ h f (x - cutoffOrigin s δ)` agrees with the
windowed product `x ↦ h x * f x` whenever `s < e`, `0 < δ`, and `IsIntervalCutoff s e δ h`. -/
theorem cutoffPeriodicExt_sub_cutoffOrigin_eq_of_mem_Icc {s e δ x : ℝ} (hse : s < e) (hδ : 0 < δ)
    {h : ℝ → ℝ} (hh : IsIntervalCutoff s e δ h) (f : ℝ → ℝ)
    (hx : x ∈ Set.Icc (s - δ) (e + δ)) :
    cutoffPeriodicExt s e δ h f (x - cutoffOrigin s δ) = h x * f x := by
  have hx_shift : x - cutoffOrigin s δ ∈ Set.Icc 0 (cutoffHalfPeriod s e δ) := by
    rw [cutoffOrigin_def, cutoffHalfPeriod_eq]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [cutoffPeriodicExt_eq_windowed_of_mem_Icc hse hδ hh f hx_shift, sub_add_cancel]

/-- On `[s, e]`, shifting `cutoffPeriodicExt s e δ h f` back by `cutoffOrigin s δ` recovers `f`
identically whenever `s < e`, `0 < δ`, and `IsIntervalCutoff s e δ h`. -/
theorem cutoffPeriodicExt_eq_on_Icc {s e δ x : ℝ} (hse : s < e) (hδ : 0 < δ) {h : ℝ → ℝ}
    (hh : IsIntervalCutoff s e δ h) (f : ℝ → ℝ) (hx : x ∈ Set.Icc s e) :
    cutoffPeriodicExt s e δ h f (x - cutoffOrigin s δ) = f x := by
  have hx_ext : x ∈ Set.Icc (s - δ) (e + δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [cutoffPeriodicExt_sub_cutoffOrigin_eq_of_mem_Icc hse hδ hh f hx_ext,
    hh.eq_one_of_mem_Icc hx, one_mul]

/-- If `h` and `f` are `C^(K + 1)` on `[s - δ, e + δ]`, then both `x ↦ h x * f x` on
`[s - δ, e + δ]` and the shifted windowed function `x ↦ h(x + o) * f(x + o)` on
`[0, cutoffHalfPeriod s e δ]` are `C^(K + 1)`. -/
theorem contDiffOn_cutoffWindowed {s e δ : ℝ} {K : ℕ} {h f : ℝ → ℝ}
    (hh : ContDiffOn ℝ (K + 1 : ℕ) h (Set.Icc (s - δ) (e + δ)))
    (hf : ContDiffOn ℝ (K + 1 : ℕ) f (Set.Icc (s - δ) (e + δ))) :
    ContDiffOn ℝ (K + 1 : ℕ) (fun x ↦ h x * f x) (Set.Icc (s - δ) (e + δ)) ∧
      ContDiffOn ℝ (K + 1 : ℕ)
        (fun x ↦ h (x + cutoffOrigin s δ) * f (x + cutoffOrigin s δ))
        (Set.Icc 0 (cutoffHalfPeriod s e δ)) := by
  have hprod := hh.mul hf
  refine ⟨hprod, hprod.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx ↦ ?_⟩
  rw [cutoffOrigin_def]
  have hb := cutoffHalfPeriod_eq s e δ
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- When `s < e`, `0 < δ`, `IsIntervalCutoff s e δ h`, and `h, f` are `C^(K + 1)` on
`[s - δ, e + δ]`, the shifted periodic extension `x ↦ cutoffPeriodicExt s e δ h f (x - o)` is
`C^(K + 1)` on `[s - δ, e + δ]`. -/
theorem contDiffOn_cutoffPeriodicExt_shift {s e δ : ℝ} {K : ℕ} (hse : s < e) (hδ : 0 < δ)
    {h f : ℝ → ℝ} (hh_cut : IsIntervalCutoff s e δ h)
    (hh : ContDiffOn ℝ (K + 1 : ℕ) h (Set.Icc (s - δ) (e + δ)))
    (hf : ContDiffOn ℝ (K + 1 : ℕ) f (Set.Icc (s - δ) (e + δ))) :
    ContDiffOn ℝ (K + 1 : ℕ) (fun x ↦ cutoffPeriodicExt s e δ h f (x - cutoffOrigin s δ))
      (Set.Icc (s - δ) (e + δ)) :=
  (contDiffOn_cutoffWindowed hh hf).1.congr fun _ hx ↦
    cutoffPeriodicExt_sub_cutoffOrigin_eq_of_mem_Icc hse hδ hh_cut f hx

/-- Sine interpolation coefficient vector `a_j` (`j : Fin (dyadicHalfCount q - 1)`) of the odd
`2b`-periodic cut-off extension `cutoffPeriodicExt s e δ h f`. -/
noncomputable def nonperiodicTrigCoeff (s e δ : ℝ) (q : ℕ) (h f : ℝ → ℝ) :
    Fin (dyadicHalfCount q - 1) → ℝ :=
  oddDyadicCoeff q (fun k ↦
    cutoffPeriodicExt s e δ h f (dyadicGridNode (cutoffHalfPeriod s e δ) q k.1))

theorem nonperiodicTrigCoeff_def (s e δ : ℝ) (q : ℕ) (h f : ℝ → ℝ) :
    nonperiodicTrigCoeff s e δ q h f =
      oddDyadicCoeff q (fun k ↦
        cutoffPeriodicExt s e δ h f (dyadicGridNode (cutoffHalfPeriod s e δ) q k.1)) := rfl

@[simp, grind =]
theorem nonperiodicTrigCoeff_apply (s e δ : ℝ) (q : ℕ) (h f : ℝ → ℝ)
    (j : Fin (dyadicHalfCount q - 1)) :
    nonperiodicTrigCoeff s e δ q h f j =
      oddDyadicCoeff q (fun k ↦
        cutoffPeriodicExt s e δ h f (dyadicGridNode (cutoffHalfPeriod s e δ) q k.1)) j := rfl

/-- Shifted trigonometric sine interpolant `\hat{f}_M(x) = F_M(x - o)` approximating a
non-periodic function `f` on `[s, e]` via plateau cut-off extension on `[s - δ, e + δ]`. -/
noncomputable def nonperiodicTrigInterp (s e δ : ℝ) (q : ℕ) (h f : ℝ → ℝ) (x : ℝ) : ℝ :=
  oddDyadicTrigPoly (cutoffHalfPeriod s e δ) q (nonperiodicTrigCoeff s e δ q h f)
    (x - cutoffOrigin s δ)

theorem nonperiodicTrigInterp_def (s e δ : ℝ) (q : ℕ) (h f : ℝ → ℝ) :
    nonperiodicTrigInterp s e δ q h f =
      fun x ↦ oddDyadicTrigPoly (cutoffHalfPeriod s e δ) q (nonperiodicTrigCoeff s e δ q h f)
        (x - cutoffOrigin s δ) := rfl

@[simp, grind =]
theorem nonperiodicTrigInterp_apply (s e δ : ℝ) (q : ℕ) (h f : ℝ → ℝ) (x : ℝ) :
    nonperiodicTrigInterp s e δ q h f x =
      oddDyadicTrigPoly (cutoffHalfPeriod s e δ) q (nonperiodicTrigCoeff s e δ q h f)
        (x - cutoffOrigin s δ) := rfl

/-- Explicit shifted sine-series formula
`\hat{f}_M(x) = ∑_{0 < j < M} a_j sin(j π (x - o) / b)` for `nonperiodicTrigInterp`. -/
theorem nonperiodicTrigInterp_eq_sum (s e δ : ℝ) (q : ℕ) (h f : ℝ → ℝ) (x : ℝ) :
    nonperiodicTrigInterp s e δ q h f x =
      ∑ j : Fin (dyadicHalfCount q - 1),
        nonperiodicTrigCoeff s e δ q h f j *
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (x - cutoffOrigin s δ) /
            cutoffHalfPeriod s e δ) := by
  rw [nonperiodicTrigInterp_apply, oddDyadicTrigPoly_eq_sum]

/-- `nonperiodicTrigInterp s e δ q h f` is globally `C^n` on `ℝ` for every `n : WithTop ℕ∞`. -/
theorem contDiff_nonperiodicTrigInterp {n : WithTop ℕ∞} (s e δ : ℝ) (q : ℕ) (h f : ℝ → ℝ) :
    ContDiff ℝ n (nonperiodicTrigInterp s e δ q h f) := by
  rw [nonperiodicTrigInterp_def]
  exact (contDiff_oddDyadicTrigPoly (cutoffHalfPeriod s e δ) q
    (nonperiodicTrigCoeff s e δ q h f)).comp (contDiff_id.sub contDiff_const)

/-- **Nodal exactness of non-periodic cut-off trigonometric interpolation on `[s, e]`**:
for `s < e`, `0 < δ`, `1 ≤ q`, any plateau cut-off `IsIntervalCutoff s e δ h`, and any
`f : ℝ → ℝ`, `nonperiodicTrigInterp s e δ q h f` agrees exactly with `f` at every shifted dyadic
grid node `x_k = dyadicGridNode b q k.1 + o` lying in `[s, e]`. -/
theorem nonperiodicTrigInterp_eq_of_mem_Icc {s e δ : ℝ} {q : ℕ} (hse : s < e) (hδ : 0 < δ)
    (hq : 1 ≤ q) {h : ℝ → ℝ} (hh : IsIntervalCutoff s e δ h) (f : ℝ → ℝ)
    (k : Fin (dyadicGridCount q))
    (hk : dyadicGridNode (cutoffHalfPeriod s e δ) q k.1 + cutoffOrigin s δ ∈ Set.Icc s e) :
    nonperiodicTrigInterp s e δ q h f
      (dyadicGridNode (cutoffHalfPeriod s e δ) q k.1 + cutoffOrigin s δ) =
      f (dyadicGridNode (cutoffHalfPeriod s e δ) q k.1 + cutoffOrigin s δ) := by
  have hb := cutoffHalfPeriod_pos hse hδ
  have hodd := odd_cutoffPeriodicExt hse hδ hh f
  have hper := periodic_cutoffPeriodicExt hse hδ h f
  rw [nonperiodicTrigInterp_apply, add_sub_cancel_right, nonperiodicTrigCoeff_def,
    oddDyadicTrigPoly_oddDyadicCoeff_eq hb hq hodd hper k]
  have heq := cutoffPeriodicExt_eq_on_Icc hse hδ hh f hk
  rwa [add_sub_cancel_right] at heq

/-- **Concrete non-degenerate intended-domain witness** on `[s, e] = [1, 3]` with `δ = 1`,
`q = 2` (`M = 4, N = 8`), `h = SineCollocation.smoothCutoff 1 3 1`, and the neither-odd nor
`2b`-periodic quadratic function `f(x) = x ^ 2`, certifying exact nodal agreement at
`x = 1, 2, 3 ∈ [1, 3]`. -/
theorem nonperiodicTrigInterp_quadratic_witness :
    ¬ Function.Odd (fun x : ℝ ↦ x ^ 2) ∧
      ¬ Function.Periodic (fun x : ℝ ↦ x ^ 2) (2 * cutoffHalfPeriod 1 3 1) ∧
      nonperiodicTrigInterp 1 3 1 2 (SineCollocation.smoothCutoff 1 3 1)
        (fun x ↦ x ^ 2) 1 = 1 ∧
      nonperiodicTrigInterp 1 3 1 2 (SineCollocation.smoothCutoff 1 3 1)
        (fun x ↦ x ^ 2) 2 = 4 ∧
      nonperiodicTrigInterp 1 3 1 2 (SineCollocation.smoothCutoff 1 3 1)
        (fun x ↦ x ^ 2) 3 = 9 := by
  have hnot_odd : ¬ Function.Odd (fun x : ℝ ↦ x ^ 2) := fun h ↦ by
    have h1 := h 1; norm_num at h1
  have hnot_per : ¬ Function.Periodic (fun x : ℝ ↦ x ^ 2) (2 * cutoffHalfPeriod 1 3 1) := fun h ↦ by
    have h0 := h 0; norm_num [cutoffHalfPeriod_apply, cutoffOrigin_apply] at h0
  have hse : (1 : ℝ) < 3 := by norm_num
  have hδ : (0 : ℝ) < 1 := by norm_num
  have hq : 1 ≤ 2 := by omega
  have hh := isIntervalCutoff_smoothCutoff (s := 1) (e := 3) hδ
  have hnode : ∀ k : ℕ,
      dyadicGridNode (cutoffHalfPeriod 1 3 1) 2 k + cutoffOrigin 1 1 = (k : ℝ) - 4 := fun k ↦ by
    norm_num [dyadicGridNode_apply, dyadicGridStep_apply, dyadicGridCount_apply,
      cutoffHalfPeriod_apply, cutoffOrigin_apply]
    ring
  have heval1 := nonperiodicTrigInterp_eq_of_mem_Icc hse hδ hq hh (fun x : ℝ ↦ x ^ 2)
    ⟨5, by decide⟩ (by rw [hnode 5]; norm_num)
  have heval2 := nonperiodicTrigInterp_eq_of_mem_Icc hse hδ hq hh (fun x : ℝ ↦ x ^ 2)
    ⟨6, by decide⟩ (by rw [hnode 6]; norm_num)
  have heval3 := nonperiodicTrigInterp_eq_of_mem_Icc hse hδ hq hh (fun x : ℝ ↦ x ^ 2)
    ⟨7, by decide⟩ (by rw [hnode 7]; norm_num)
  rw [hnode 5, show ((5 : ℕ) : ℝ) - 4 = 1 by norm_num, show (1 : ℝ) ^ 2 = 1 by norm_num] at heval1
  rw [hnode 6, show ((6 : ℕ) : ℝ) - 4 = 2 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num] at heval2
  rw [hnode 7, show ((7 : ℕ) : ℝ) - 4 = 3 by norm_num, show (3 : ℝ) ^ 2 = 9 by norm_num] at heval3
  exact ⟨hnot_odd, hnot_per, heval1, heval2, heval3⟩

end NonperiodicCutoff

end Papers.arxiv_2505_07183
