module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Functional equation arising
   in behavioral sciences: solvability and collocation scheme in Hölder spaces",
   arXiv:2502.15324, https://arxiv.org/abs/2502.15324, DOI:
   https://doi.org/10.1016/j.apnum.2025.02.010. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_15324.CollocationUniformRate

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Lacunary Counterexample Series (`k = 0` and `k = 1`) on `H_0^{1/2}[0, 1]`

Constructs the valid `γ = 1 / 2` equation parameters (`cePhi`, `cePhi1`, `cePhi2`, `ceContraction`),
oscillatory sine-squared building blocks (`sinSqInterval`, `sinSqDerivInterval`), and lacunary
exact solutions `counterExFunK0 ∈ H_0^{1/2}[0, 1]` and `counterExFunK1 ∈ H_0^{1, 1/2}[0, 1]` used in
`CollocationCounterexamples` to refute the log-free uniform convergence rates printed in
`\label{thm:Convergence}`.

## Main declarations

* `Papers.arxiv_2502_15324.ceGammaPos`, `Papers.arxiv_2502_15324.ceGammaLt`,
  `Papers.arxiv_2502_15324.ceGammaLe`: exponent bounds for `γ = 1 / 2`.
* `Papers.arxiv_2502_15324.cePhi`, `Papers.arxiv_2502_15324.cePhi1`,
  `Papers.arxiv_2502_15324.cePhi2`, `Papers.arxiv_2502_15324.ceContraction`: valid `γ = 1 / 2`
  equation data satisfying all standing and collocation contraction hypotheses.
* `Papers.arxiv_2502_15324.ceExp`, `Papers.arxiv_2502_15324.ceGrid`,
  `Papers.arxiv_2502_15324.sinSqInterval`, `Papers.arxiv_2502_15324.sinSqDerivInterval`,
  `Papers.arxiv_2502_15324.modeK0`, `Papers.arxiv_2502_15324.modeK1`,
  `Papers.arxiv_2502_15324.counterExFunK0`, `Papers.arxiv_2502_15324.counterExRhsK0`,
  `Papers.arxiv_2502_15324.counterExFunK1`, `Papers.arxiv_2502_15324.counterExRhsK1`: lacunary
  sine-squared modes, exact solutions, and corresponding right-hand sides.

## Source correspondence

Supports the `\label{thm:Convergence}` (`k = 0, 1`) counterexample analysis for
`collocationHolder.tex`.

## Formalization Notes

None (supporting module for `CollocationCounterexamples`).
-/

@[expose] public section

noncomputable section
namespace Papers.arxiv_2502_15324

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Valid `γ = 1 / 2` Functional Equation Parameters -/

section EquationParameters

/-- Positivity `0 < (1 / 2 : ℝ≥0)` of the counterexample Hölder exponent. -/
theorem ceGammaPos : (0 : ℝ≥0) < 1 / 2 := by norm_num

/-- Strict upper bound `(1 / 2 : ℝ≥0) < 1` of the counterexample Hölder exponent. -/
theorem ceGammaLt : (1 / 2 : ℝ≥0) < 1 := by norm_num

/-- Non-strict upper bound `(1 / 2 : ℝ≥0) ≤ 1` of the counterexample Hölder exponent. -/
theorem ceGammaLe : (1 / 2 : ℝ≥0) ≤ 1 := ceGammaLt.le

/-- Weight coefficient `φ(t) = t` in `HolderInterval (1 / 2) 0 1`. -/
def cePhi : HolderInterval (1 / 2) 0 1 := idInterval (1 / 2) ceGammaPos ceGammaLe

/-- Definitional formula for `cePhi`. -/
theorem cePhi_def : cePhi = idInterval (1 / 2) ceGammaPos ceGammaLe := rfl

@[simp, grind =]
theorem cePhi_apply (t : Set.Icc (0 : ℝ) 1) : cePhi t = t :=
  idInterval_apply (1 / 2) ceGammaPos ceGammaLe t

/-- `cePhi` belongs to `boundarySet (1 / 2) 0 1 zero_le_one`. -/
theorem cePhiBoundary : cePhi ∈ boundarySet (1 / 2) 0 1 zero_le_one :=
  idInterval_mem_boundarySet (1 / 2) ceGammaPos ceGammaLe

/-- First delay map `φ₁(t) = 1` in `HolderInterval 1 0 1` (the `α = 0` learning branch). -/
def cePhi1 : HolderInterval 1 0 1 := HolderInterval.const 1

/-- Definitional formula for `cePhi1`. -/
theorem cePhi1_def : cePhi1 = HolderInterval.const 1 := rfl

@[simp, grind =]
theorem cePhi1_apply (t : Set.Icc (0 : ℝ) 1) : cePhi1 t = 1 :=
  HolderInterval.const_apply 1 t

/-- `cePhi1` maps `[0, 1]` into `[0, 1]`. -/
theorem cePhi1Mem (t : Set.Icc (0 : ℝ) 1) : cePhi1 t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cePhi1_apply]; exact ⟨zero_le_one, le_rfl⟩

/-- Right-endpoint condition `cePhi1(1) = 1`. -/
theorem cePhi1One : cePhi1 ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1 :=
  cePhi1_apply _

/-- Second delay map `φ₂(t) = (1 / 26) * t` in `HolderInterval 1 0 1`. -/
def cePhi2 : HolderInterval 1 0 1 := affineInterval (1 / 26) 0

/-- Definitional formula for `cePhi2`. -/
theorem cePhi2_def : cePhi2 = affineInterval (1 / 26) 0 := rfl

@[simp, grind =]
theorem cePhi2_apply (t : Set.Icc (0 : ℝ) 1) : cePhi2 t = (1 / 26 : ℝ) * t := by
  rw [cePhi2_def, affineInterval_apply, add_zero]

/-- `cePhi2` maps `[0, 1]` into `[0, 1]`. -/
theorem cePhi2Mem (t : Set.Icc (0 : ℝ) 1) : cePhi2 t ∈ Set.Icc (0 : ℝ) 1 :=
  affineInterval_left_mem_Icc (by norm_num) (by norm_num) t

/-- Left-endpoint condition `cePhi2(0) = 0`. -/
theorem cePhi2Zero : cePhi2 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  rw [cePhi2_apply, Subtype.coe_mk, mul_zero]

/-- Verification of the strict collocation contraction hypothesis
`2 * ‖cePhi‖ * (‖cePhi2‖ ^ (1 / 2) + (‖cePhi1‖ - cePhi1(0)) ^ (1 / 2)) < (1 + √2)⁻¹`:
the left-hand side equals `2 / √26`, and `2 * (1 + √2) < √26` since `4 * √2 < 7`. -/
theorem ceContraction :
    2 * ‖cePhi‖ * (‖cePhi2‖ ^ ((1 / 2 : ℝ≥0) : ℝ) +
      (‖cePhi1‖ - cePhi1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ ((1 / 2 : ℝ≥0) : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)))⁻¹ := by
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, cePhi_def,
    norm_idInterval (1 / 2) ceGammaPos ceGammaLe, cePhi2_def,
    norm_affineInterval_left (by norm_num : (0 : ℝ) ≤ 1 / 26), cePhi1_def,
    HolderInterval.norm_const zero_le_one 1, HolderInterval.const_apply, abs_one, sub_self,
    Real.zero_rpow (by norm_num), add_zero, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
  have hsqrt2 : 4 * Real.sqrt 2 < 7 := by
    have hsq : (4 * Real.sqrt 2) ^ 2 < (7 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hprod : 2 * (1 + Real.sqrt 2) < Real.sqrt 26 := by
    have hsq : (2 * (1 + Real.sqrt 2)) ^ 2 < (Real.sqrt 26) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 26]
  have hs26 : 0 < Real.sqrt 26 := Real.sqrt_pos.mpr (by norm_num)
  have h1s2 : 0 < 1 + Real.sqrt 2 := by positivity
  rw [show 2 * 1 * (1 / Real.sqrt 26) = 2 / Real.sqrt 26 by ring, div_lt_iff₀ hs26,
    inv_eq_one_div, div_mul_eq_mul_div, lt_div_iff₀ h1s2]; linarith

/-- Evaluation of `nonlocalOp cePhi cePhi1 cePhi2` on any element `v ∈ H_0^{1/2}[0, 1]`. -/
theorem nonlocalOp_ce_vanishing_apply (v : vanishingSubspace (1 / 2) 0 1 zero_le_one)
    (t : Set.Icc (0 : ℝ) 1) :
    nonlocalOp cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem v.1 t =
      (1 - (t : ℝ)) * v.1 ⟨(1 / 26 : ℝ) * t, by
        rw [← cePhi2_apply]; exact cePhi2Mem t⟩ := by
  have h1 : (⟨cePhi1 t, cePhi1Mem t⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (cePhi1_apply t)
  have hv1 : v.1 ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 :=
    (mem_vanishingSubspace_iff.mp v.2).2
  have h2 : (⟨cePhi2 t, cePhi2Mem t⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨(1 / 26 : ℝ) * t, by rw [← cePhi2_apply]; exact cePhi2Mem t⟩ :=
    Subtype.ext (cePhi2_apply t)
  rw [nonlocalOp_apply, cePhi_apply, h1, hv1, mul_zero, zero_add, h2]

end EquationParameters

/-! ### 2. Lacunary Oscillatory Modes and Exact Solutions (`k = 0` and `k = 1`) -/

section ModesAndSeries

/-- Lacunary exponent sequence `ceExp s = 4 ^ (s + 1)`. -/
def ceExp (s : ℕ) : ℕ := 4 ^ (s + 1)

/-- Definitional formula for `ceExp`. -/
theorem ceExp_def (s : ℕ) : ceExp s = 4 ^ (s + 1) := rfl

/-- Lacunary grid sequence `ceGrid s = 26 ^ (ceExp s)`. -/
def ceGrid (s : ℕ) : ℕ := 26 ^ ceExp s

/-- Definitional formula for `ceGrid`. -/
theorem ceGrid_def (s : ℕ) : ceGrid s = 26 ^ ceExp s := rfl

/-- Positivity `0 < ceGrid s` of every lacunary grid count. -/
theorem ceGrid_pos (s : ℕ) : 0 < ceGrid s := Nat.pow_pos (by norm_num)

/-- Pointwise derivative of `y ↦ sin (π * N * y) ^ 2`. -/
theorem hasDerivAt_sinSqRaw (N : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.sin (Real.pi * N * y)) ^ 2)
      (Real.pi * N * Real.sin (2 * Real.pi * N * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * N * y) (Real.pi * N) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (Real.pi * (N : ℝ))
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * N * y))
      (Real.cos (Real.pi * N * x) * (Real.pi * N)) x :=
    (Real.hasDerivAt_sin (Real.pi * N * x)).comp x hlin
  refine (hsin.pow 2).congr_deriv ?_
  have htwo := Real.sin_two_mul (Real.pi * N * x)
  rw [show 2 * (Real.pi * (N : ℝ) * x) = 2 * Real.pi * N * x by ring] at htwo
  rw [htwo]; ring

private lemma hasDerivAt_sinSqDerivRaw (N : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.pi * N * Real.sin (2 * Real.pi * N * y))
      (2 * Real.pi ^ 2 * (N : ℝ) ^ 2 * Real.cos (2 * Real.pi * N * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * N * y) (2 * Real.pi * N) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * Real.pi * (N : ℝ))
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * N * y))
      (Real.cos (2 * Real.pi * N * x) * (2 * Real.pi * N)) x :=
    (Real.hasDerivAt_sin (2 * Real.pi * N * x)).comp x hlin
  exact (hsin.const_mul (Real.pi * (N : ℝ))).congr_deriv (by ring)

/-- Global Lipschitz bound `|(sin (π N x))^2 - (sin (π N y))^2| ≤ π N |x - y|`. -/
theorem abs_sinSqRaw_sub_le_lip (N : ℕ) (x y : ℝ) :
    |(Real.sin (Real.pi * N * x)) ^ 2 - (Real.sin (Real.pi * N * y)) ^ 2| ≤
      Real.pi * N * |x - y| := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ ↦ (Real.sin (Real.pi * N * z)) ^ 2)
    (f' := fun z : ℝ ↦ Real.pi * N * Real.sin (2 * Real.pi * N * z))
    (C := Real.pi * N) (fun z _ ↦ (hasDerivAt_sinSqRaw N z).hasDerivWithinAt)
    (fun z _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi * (N : ℝ))]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hmvt

/-- Global Lipschitz bound `|π N sin (2 π N x) - π N sin (2 π N y)| ≤ 2 π^2 N^2 |x - y|`. -/
theorem abs_sinSqDerivRaw_sub_le_lip (N : ℕ) (x y : ℝ) :
    |Real.pi * N * Real.sin (2 * Real.pi * N * x) -
        Real.pi * N * Real.sin (2 * Real.pi * N * y)| ≤
      2 * Real.pi ^ 2 * (N : ℝ) ^ 2 * |x - y| := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ ↦ Real.pi * N * Real.sin (2 * Real.pi * N * z))
    (f' := fun z : ℝ ↦ 2 * Real.pi ^ 2 * (N : ℝ) ^ 2 * Real.cos (2 * Real.pi * N * z))
    (C := 2 * Real.pi ^ 2 * (N : ℝ) ^ 2)
    (fun z _ ↦ (hasDerivAt_sinSqDerivRaw N z).hasDerivWithinAt)
    (fun z _ ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2 * (N : ℝ) ^ 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hmvt

private lemma holderOnWith_sinSqRaw_half (N : ℕ) :
    HolderOnWith (Real.toNNReal (Real.sqrt Real.pi * (N : ℝ) ^ (1 / 2 : ℝ))) (1 / 2)
      (fun x : ℝ ↦ (Real.sin (Real.pi * N * x)) ^ 2) (Set.Icc 0 1) := by
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  have h1 : |(Real.sin (Real.pi * N * x)) ^ 2 - (Real.sin (Real.pi * N * y)) ^ 2| ≤ 1 := by
    have hx0 : 0 ≤ (Real.sin (Real.pi * N * x)) ^ 2 := sq_nonneg _
    have hy0 : 0 ≤ (Real.sin (Real.pi * N * y)) ^ 2 := sq_nonneg _
    have hx1 : (Real.sin (Real.pi * N * x)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hy1 : (Real.sin (Real.pi * N * y)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : |(Real.sin (Real.pi * N * x)) ^ 2 - (Real.sin (Real.pi * N * y)) ^ 2| ^ 2 ≤
      (Real.sqrt Real.pi * (N : ℝ) ^ (1 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ)) ^ 2 := by
    have hprod : |(Real.sin (Real.pi * N * x)) ^ 2 - (Real.sin (Real.pi * N * y)) ^ 2| ^ 2 ≤
        1 * (Real.pi * N * |x - y|) := by
      rw [sq]; exact mul_le_mul h1 (abs_sinSqRaw_sub_le_lip N x y) (abs_nonneg _) zero_le_one
    have hrhs : (Real.sqrt Real.pi * (N : ℝ) ^ (1 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ)) ^ 2 =
        Real.pi * N * |x - y| := by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (abs_nonneg _)]
    linarith
  have hle : |(Real.sin (Real.pi * N * x)) ^ 2 - (Real.sin (Real.pi * N * y)) ^ 2| ≤
      Real.sqrt Real.pi * (N : ℝ) ^ (1 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ) := by
    nlinarith [abs_nonneg ((Real.sin (Real.pi * N * x)) ^ 2 - (Real.sin (Real.pi * N * y)) ^ 2),
      show 0 ≤ Real.sqrt Real.pi * (N : ℝ) ^ (1 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ) by positivity]
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
    show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]; exact hle

private lemma holderOnWith_sinSqDerivRaw_half (N : ℕ) :
    HolderOnWith (Real.toNNReal (2 * Real.sqrt (Real.pi ^ 3) * (N : ℝ) ^ (3 / 2 : ℝ))) (1 / 2)
      (fun x : ℝ ↦ Real.pi * N * Real.sin (2 * Real.pi * N * x)) (Set.Icc 0 1) := by
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  have h2 : |Real.pi * N * Real.sin (2 * Real.pi * N * x) -
      Real.pi * N * Real.sin (2 * Real.pi * N * y)| ≤ 2 * Real.pi * N := by
    have hsub : Real.pi * N * Real.sin (2 * Real.pi * N * x) -
        Real.pi * N * Real.sin (2 * Real.pi * N * y) =
        Real.pi * N * (Real.sin (2 * Real.pi * N * x) - Real.sin (2 * Real.pi * N * y)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi * (N : ℝ))]
    have hs1 := Real.abs_sin_le_one (2 * Real.pi * N * x)
    have hs2 := Real.abs_sin_le_one (2 * Real.pi * N * y)
    have hs : |Real.sin (2 * Real.pi * N * x) - Real.sin (2 * Real.pi * N * y)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    calc Real.pi * N * |Real.sin (2 * Real.pi * N * x) - Real.sin (2 * Real.pi * N * y)|
        ≤ Real.pi * N * 2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * Real.pi * N := by ring
  have hN3 : ((N : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (N : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hsq : |Real.pi * N * Real.sin (2 * Real.pi * N * x) -
      Real.pi * N * Real.sin (2 * Real.pi * N * y)| ^ 2 ≤
      (2 * Real.sqrt (Real.pi ^ 3) * (N : ℝ) ^ (3 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ)) ^ 2 := by
    have hprod : |Real.pi * N * Real.sin (2 * Real.pi * N * x) -
        Real.pi * N * Real.sin (2 * Real.pi * N * y)| ^ 2 ≤
        (2 * Real.pi * N) * (2 * Real.pi ^ 2 * (N : ℝ) ^ 2 * |x - y|) := by
      rw [sq]
      exact mul_le_mul h2 (abs_sinSqDerivRaw_sub_le_lip N x y) (abs_nonneg _) (by positivity)
    have hrhs : (2 * Real.sqrt (Real.pi ^ 3) * (N : ℝ) ^ (3 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ)) ^ 2 =
        4 * Real.pi ^ 3 * (N : ℝ) ^ 3 * |x - y| := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hN3, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (abs_nonneg _)]; ring
    linarith
  have hle : |Real.pi * N * Real.sin (2 * Real.pi * N * x) -
      Real.pi * N * Real.sin (2 * Real.pi * N * y)| ≤
      2 * Real.sqrt (Real.pi ^ 3) * (N : ℝ) ^ (3 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ) := by
    nlinarith [abs_nonneg (Real.pi * N * Real.sin (2 * Real.pi * N * x) -
      Real.pi * N * Real.sin (2 * Real.pi * N * y)),
      show 0 ≤ 2 * Real.sqrt (Real.pi ^ 3) * (N : ℝ) ^ (3 / 2 : ℝ) * |x - y| ^ (1 / 2 : ℝ) by
        positivity]
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
    show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]; exact hle

/-- Unscaled oscillatory function `t ↦ sin(π * N * t) ^ 2` in `HolderInterval (1 / 2) 0 1`. -/
def sinSqInterval (N : ℕ) : HolderInterval (1 / 2) 0 1 :=
  HolderInterval.ofHolderOnWith ceGammaPos (K := Real.toNNReal
    (Real.sqrt Real.pi * (N : ℝ) ^ (1 / 2 : ℝ)))
    (f := fun x : ℝ ↦ (Real.sin (Real.pi * N * x)) ^ 2)
    (by exact holderOnWith_sinSqRaw_half N)

@[simp, grind =]
theorem sinSqInterval_apply (N : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    sinSqInterval N t = (Real.sin (Real.pi * N * t)) ^ 2 := by
  rw [sinSqInterval, HolderInterval.ofHolderOnWith_apply]

/-- `sinSqInterval N` vanishes at `0` and `1`, so it lies in
`vanishingSubspace (1 / 2) 0 1 zero_le_one`. -/
theorem sinSqInterval_mem_vanishingSubspace (N : ℕ) :
    sinSqInterval N ∈ vanishingSubspace (1 / 2) 0 1 zero_le_one := by
  rw [mem_vanishingSubspace_iff, sinSqInterval_apply, sinSqInterval_apply, Subtype.coe_mk,
    Subtype.coe_mk, mul_zero, Real.sin_zero, zero_pow two_ne_zero, mul_one, mul_comm Real.pi,
    Real.sin_nat_mul_pi, zero_pow two_ne_zero]
  exact ⟨rfl, rfl⟩

/-- `H^{1/2}` norm bound `‖sinSqInterval N‖ ≤ √π * N ^ (1 / 2)`. -/
theorem norm_sinSqInterval_le (N : ℕ) :
    ‖sinSqInterval N‖ ≤ Real.sqrt Real.pi * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have h0 := (mem_vanishingSubspace_iff.mp (sinSqInterval_mem_vanishingSubspace N)).1
  have heq : (sinSqInterval N : Set.Icc (0 : ℝ) 1 → ℝ) =
      fun t : Set.Icc (0 : ℝ) 1 ↦ (Real.sin (Real.pi * N * t)) ^ 2 := funext (sinSqInterval_apply N)
  have hnn : (nnHolderNorm (1 / 2) (sinSqInterval N : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ≤
      (Real.toNNReal (Real.sqrt Real.pi * (N : ℝ) ^ (1 / 2 : ℝ)) : ℝ) := by
    rw [heq]; exact_mod_cast ((holderOnWith_sinSqRaw_half N).holderWith
      (f := fun x : ℝ ↦ (Real.sin (Real.pi * N * x)) ^ 2)).nnholderNorm_le
  rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, h0, abs_zero, zero_add,
    HolderInterval.seminorm_def]; exact hnn.trans_eq (Real.coe_toNNReal _ (by positivity))

/-- Derivative `t ↦ π * N * sin(2 * π * N * t)` of `sinSqInterval N` in
`HolderInterval (1 / 2) 0 1`. -/
def sinSqDerivInterval (N : ℕ) : HolderInterval (1 / 2) 0 1 :=
  HolderInterval.ofHolderOnWith ceGammaPos (K := Real.toNNReal
    (2 * Real.sqrt (Real.pi ^ 3) * (N : ℝ) ^ (3 / 2 : ℝ)))
    (f := fun x : ℝ ↦ Real.pi * N * Real.sin (2 * Real.pi * N * x))
    (by exact holderOnWith_sinSqDerivRaw_half N)

@[simp, grind =]
theorem sinSqDerivInterval_apply (N : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    sinSqDerivInterval N t = Real.pi * N * Real.sin (2 * Real.pi * N * t) := by
  rw [sinSqDerivInterval, HolderInterval.ofHolderOnWith_apply]

private lemma norm_sinSqDerivInterval_le (N : ℕ) :
    ‖sinSqDerivInterval N‖ ≤ 2 * Real.sqrt (Real.pi ^ 3) * (N : ℝ) ^ (3 / 2 : ℝ) := by
  have h0 : sinSqDerivInterval N ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    rw [sinSqDerivInterval_apply, Subtype.coe_mk, mul_zero, Real.sin_zero, mul_zero]
  have heq : (sinSqDerivInterval N : Set.Icc (0 : ℝ) 1 → ℝ) =
      fun t : Set.Icc (0 : ℝ) 1 ↦ Real.pi * N * Real.sin (2 * Real.pi * N * t) :=
    funext (sinSqDerivInterval_apply N)
  have hnn : (nnHolderNorm (1 / 2) (sinSqDerivInterval N : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ≤
      (Real.toNNReal (2 * Real.sqrt (Real.pi ^ 3) * (N : ℝ) ^ (3 / 2 : ℝ)) : ℝ) := by
    rw [heq]; exact_mod_cast ((holderOnWith_sinSqDerivRaw_half N).holderWith
      (f := fun x : ℝ ↦ Real.pi * N * Real.sin (2 * Real.pi * N * x))).nnholderNorm_le
  rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, h0, abs_zero, zero_add,
    HolderInterval.seminorm_def]; exact hnn.trans_eq (Real.coe_toNNReal _ (by positivity))

private lemma holderOnWith_sinSq_one (N : ℕ) :
    HolderOnWith (Real.toNNReal (Real.pi * N)) 1
      (fun x : ℝ ↦ (Real.sin (Real.pi * N * x)) ^ 2) (Set.Icc 0 1) :=
  HolderOnWith.of_dist_le fun x _ y _ ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, Real.rpow_one,
      Real.coe_toNNReal _ (by positivity)]
    exact abs_sinSqRaw_sub_le_lip N x y

private lemma holderOnWith_sinSqDeriv_one (N : ℕ) :
    HolderOnWith (Real.toNNReal (2 * Real.pi ^ 2 * (N : ℝ) ^ 2)) 1
      (fun x : ℝ ↦ Real.pi * N * Real.sin (2 * Real.pi * N * x)) (Set.Icc 0 1) :=
  HolderOnWith.of_dist_le fun x _ y _ ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, Real.rpow_one,
      Real.coe_toNNReal _ (by positivity)]
    exact abs_sinSqDerivRaw_sub_le_lip N x y

/-- Lipschitz (`γ = 1`) representative of `t ↦ sin(π * N * t) ^ 2` in `C1HolderInterval 1`. -/
def sinSqC1Lip (N : ℕ) : C1HolderInterval 1 (zero_lt_one' ℝ) where
  toFun := HolderInterval.ofHolderOnWith one_pos
    (K := Real.toNNReal (Real.pi * N))
    (f := fun x : ℝ ↦ (Real.sin (Real.pi * N * x)) ^ 2)
    (by exact holderOnWith_sinSq_one N)
  derivFun := HolderInterval.ofHolderOnWith one_pos
    (K := Real.toNNReal (2 * Real.pi ^ 2 * (N : ℝ) ^ 2))
    (f := fun x : ℝ ↦ Real.pi * N * Real.sin (2 * Real.pi * N * x))
    (by exact holderOnWith_sinSqDeriv_one N)
  hasDerivWithinAt t ht := by
    rw [HolderInterval.ofHolderOnWith_apply]
    refine (hasDerivAt_sinSqRaw N t).hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
    · rw [HolderInterval.ofHolderOnWith_apply, Set.projIcc_of_mem zero_le_one hx]
    · rw [HolderInterval.ofHolderOnWith_apply, Set.projIcc_of_mem zero_le_one ht]

/-- Pointwise evaluation of `sinSqC1Lip N` via `toFun`. -/
theorem sinSqC1Lip_toFun_apply (N : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    (sinSqC1Lip N).toFun t = (Real.sin (Real.pi * N * t)) ^ 2 := by
  rw [sinSqC1Lip, HolderInterval.ofHolderOnWith_apply]

@[simp]
theorem sinSqC1Lip_apply (N : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    sinSqC1Lip N t = (Real.sin (Real.pi * N * t)) ^ 2 :=
  sinSqC1Lip_toFun_apply N t

/-- Casting `sinSqC1Lip N` from `C1HolderInterval 1` to `HolderInterval (1 / 2)` recovers
`sinSqInterval N`. -/
theorem sinSqC1Lip_toHolderInterval (N : ℕ) :
    (sinSqC1Lip N).toHolderInterval ceGammaPos ceGammaLe = sinSqInterval N :=
  HolderInterval.ext fun t ↦ by
    rw [C1HolderInterval.toHolderInterval_apply, sinSqInterval_apply,
      ← C1HolderInterval.toFun_apply, sinSqC1Lip_toFun_apply]

/-- `C^{1,1}` norm bound `‖sinSqC1Lip N‖ ≤ 2 * π ^ 2 * N ^ 2`. -/
theorem norm_sinSqC1Lip_le (N : ℕ) : ‖sinSqC1Lip N‖ ≤ 2 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by
  have hto0 : (sinSqC1Lip N).toFun ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    rw [sinSqC1Lip_toFun_apply, Subtype.coe_mk, mul_zero, Real.sin_zero, zero_pow two_ne_zero]
  have hd_eq : ∀ t : Set.Icc (0 : ℝ) 1,
      (sinSqC1Lip N).derivFun t = Real.pi * N * Real.sin (2 * Real.pi * N * t) := fun t ↦ by
    rw [sinSqC1Lip, HolderInterval.ofHolderOnWith_apply]
  have hd0 : (sinSqC1Lip N).derivFun ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    rw [hd_eq, Subtype.coe_mk, mul_zero, Real.sin_zero, mul_zero]
  have heq : ((sinSqC1Lip N).derivFun : Set.Icc (0 : ℝ) 1 → ℝ) =
      fun t : Set.Icc (0 : ℝ) 1 ↦ Real.pi * N * Real.sin (2 * Real.pi * N * t) := funext hd_eq
  have hnn : (nnHolderNorm 1 ((sinSqC1Lip N).derivFun : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ≤
      (Real.toNNReal (2 * Real.pi ^ 2 * (N : ℝ) ^ 2) : ℝ) := by
    rw [heq]; exact_mod_cast ((holderOnWith_sinSqDeriv_one N).holderWith
      (f := fun x : ℝ ↦ Real.pi * N * Real.sin (2 * Real.pi * N * x))).nnholderNorm_le
  rw [C1HolderInterval.norm_def, hto0, abs_zero, zero_add,
    HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, hd0, abs_zero, zero_add,
    HolderInterval.seminorm_def]; exact hnn.trans_eq (Real.coe_toNNReal _ (by positivity))

/-- Normalized `k = 0` oscillatory mode `N_s ^ (-1 / 2) * sin(π * N_s * t) ^ 2` in
`vanishingSubspace (1 / 2) 0 1 zero_le_one`. -/
def modeK0 (s : ℕ) : vanishingSubspace (1 / 2) 0 1 zero_le_one :=
  ((ceGrid s : ℝ) ^ (-1 / 2 : ℝ)) •
    ⟨sinSqInterval (ceGrid s), sinSqInterval_mem_vanishingSubspace (ceGrid s)⟩

/-- Definitional formula for `modeK0`. -/
theorem modeK0_def (s : ℕ) :
    modeK0 s = ((ceGrid s : ℝ) ^ (-1 / 2 : ℝ)) •
      ⟨sinSqInterval (ceGrid s), sinSqInterval_mem_vanishingSubspace (ceGrid s)⟩ := rfl

@[simp, grind =]
theorem modeK0_apply (s : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    (modeK0 s).1 t = (ceGrid s : ℝ) ^ (-1 / 2 : ℝ) * (Real.sin (Real.pi * ceGrid s * t)) ^ 2 := by
  rw [modeK0_def, Submodule.coe_smul, HolderInterval.smul_apply, sinSqInterval_apply]

/-- Normalized `k = 1` oscillatory mode `N_s ^ (-3 / 2) * sin(π * N_s * t) ^ 2` in
`C1HolderInterval (1 / 2) zero_lt_one`. -/
def modeK1 (s : ℕ) : C1HolderInterval (1 / 2) (zero_lt_one' ℝ) where
  toFun := ((ceGrid s : ℝ) ^ (-3 / 2 : ℝ)) • sinSqInterval (ceGrid s)
  derivFun := ((ceGrid s : ℝ) ^ (-3 / 2 : ℝ)) • sinSqDerivInterval (ceGrid s)
  hasDerivWithinAt t ht := by
    rw [HolderInterval.smul_apply, sinSqDerivInterval_apply]
    have hd := ((hasDerivAt_sinSqRaw (ceGrid s) t).const_mul
      ((ceGrid s : ℝ) ^ (-3 / 2 : ℝ))).hasDerivWithinAt (s := Set.Icc 0 1)
    refine hd.congr (fun x hx ↦ ?_) ?_
    · rw [HolderInterval.smul_apply, sinSqInterval_apply, Set.projIcc_of_mem zero_le_one hx]
    · rw [HolderInterval.smul_apply, sinSqInterval_apply, Set.projIcc_of_mem zero_le_one ht]

@[simp]
theorem modeK1_toFun (s : ℕ) :
    (modeK1 s).toFun = ((ceGrid s : ℝ) ^ (-3 / 2 : ℝ)) • sinSqInterval (ceGrid s) := rfl

@[simp]
theorem modeK1_derivFun (s : ℕ) :
    (modeK1 s).derivFun = ((ceGrid s : ℝ) ^ (-3 / 2 : ℝ)) • sinSqDerivInterval (ceGrid s) := rfl

@[simp, grind =]
theorem modeK1_apply (s : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    modeK1 s t = (ceGrid s : ℝ) ^ (-3 / 2 : ℝ) * (Real.sin (Real.pi * ceGrid s * t)) ^ 2 := by
  rw [← C1HolderInterval.toFun_apply, modeK1_toFun, HolderInterval.smul_apply, sinSqInterval_apply]

/-- Uniform `H^{1/2}` norm bound `(ceGrid s) ^ (-p) * ‖sinSqInterval (ceGrid s)‖ ≤ √π` for
`1 / 2 ≤ p`. -/
theorem norm_sinSqMode_rpow_le {p : ℝ} (hp : 1 / 2 ≤ p) (s : ℕ) :
    (ceGrid s : ℝ) ^ (-p) * ‖sinSqInterval (ceGrid s)‖ ≤ Real.sqrt Real.pi := by
  have hpos : (0 : ℝ) < ceGrid s := Nat.cast_pos.mpr (ceGrid_pos s)
  have hpow : (ceGrid s : ℝ) ^ (-p) ≤ (ceGrid s : ℝ) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (ceGrid_pos s)) (by linarith)
  calc (ceGrid s : ℝ) ^ (-p) * ‖sinSqInterval (ceGrid s)‖
      ≤ (ceGrid s : ℝ) ^ (-1 / 2 : ℝ) * ‖sinSqInterval (ceGrid s)‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ (ceGrid s : ℝ) ^ (-1 / 2 : ℝ) * (Real.sqrt Real.pi * (ceGrid s : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_sinSqInterval_le (ceGrid s)) (by positivity)
    _ = Real.sqrt Real.pi * ((ceGrid s : ℝ) ^ (-1 / 2 : ℝ) * (ceGrid s : ℝ) ^ (1 / 2 : ℝ)) := by
        ring
    _ = Real.sqrt Real.pi := by
        rw [← Real.rpow_add hpos, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero,
          mul_one]

/-- Uniform `H^{1/2}` norm bound `‖modeK0 s‖ ≤ √π`. -/
theorem norm_modeK0_le (s : ℕ) : ‖modeK0 s‖ ≤ Real.sqrt Real.pi := by
  change ‖((ceGrid s : ℝ) ^ (-1 / 2 : ℝ)) • sinSqInterval (ceGrid s)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  simpa only [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using
    norm_sinSqMode_rpow_le (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2) s

/-- Summability of the dyadic weights `s ↦ 2 ^ (-(s + 1))`. -/
theorem summable_ceWeight : Summable (fun s : ℕ ↦ (2 : ℝ)⁻¹ ^ (s + 1)) := by
  simpa only [pow_succ'] using
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)).mul_left
      (2 : ℝ)⁻¹

/-- Lacunary counterexample solution `f = ∑' s, 2 ^ (-(s + 1)) • modeK0 s` in `H_0^{1/2}[0, 1]`. -/
def counterExFunK0 : vanishingSubspace (1 / 2) 0 1 zero_le_one :=
  ∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1)) • modeK0 s

/-- Definitional formula for `counterExFunK0`. -/
theorem counterExFunK0_def :
    counterExFunK0 = ∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1)) • modeK0 s := rfl

/-- Nonhomogeneous right-hand side `k = f - T f` in `H_0^{1/2}[0, 1]` whose exact solution is
`counterExFunK0`. -/
def counterExRhsK0 : vanishingSubspace (1 / 2) 0 1 zero_le_one :=
  counterExFunK0 - nonlocalOpVanishing cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem
    cePhiBoundary cePhi1One cePhi2Zero counterExFunK0

/-- Definitional formula for `counterExRhsK0`. -/
theorem counterExRhsK0_def :
    counterExRhsK0 = counterExFunK0 - nonlocalOpVanishing cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem
      cePhiBoundary cePhi1One cePhi2Zero counterExFunK0 := rfl

/-- `counterExFunK0` is the unique solution `nonhomogeneousSolver ... counterExRhsK0` of
`f = T f + counterExRhsK0`. -/
theorem nonhomogeneousSolver_counterExRhsK0 :
    nonhomogeneousSolver cePhi1Mem cePhi2Mem cePhiBoundary cePhi1One cePhi2Zero
      (contraction_lt_one_of_collocation ceContraction) counterExRhsK0 = counterExFunK0 :=
  ((eq_nonlocalOpVanishing_add_iff cePhi1Mem cePhi2Mem cePhiBoundary cePhi1One cePhi2Zero
    (contraction_lt_one_of_collocation ceContraction) counterExFunK0 counterExRhsK0).mp
      (by rw [counterExRhsK0_def]; abel)).symm

private lemma summable_modeK1_toFun :
    Summable (fun s : ℕ ↦ ((2 : ℝ)⁻¹ ^ (s + 1)) • (modeK1 s).toFun) :=
  Summable.of_norm_bounded (summable_ceWeight.mul_right (Real.sqrt Real.pi)) fun s ↦ by
    rw [modeK1_toFun, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [show -(3 / 2 : ℝ) = -3 / 2 by ring] using
        norm_sinSqMode_rpow_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) s) (by positivity)

private lemma summable_modeK1_derivFun :
    Summable (fun s : ℕ ↦ ((2 : ℝ)⁻¹ ^ (s + 1)) • (modeK1 s).derivFun) :=
  Summable.of_norm_bounded
      (summable_ceWeight.mul_right (2 * Real.sqrt (Real.pi ^ 3))) fun s ↦ by
    have hpos : (0 : ℝ) < ceGrid s := Nat.cast_pos.mpr (ceGrid_pos s)
    rw [modeK1_derivFun, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have hbd : (ceGrid s : ℝ) ^ (-3 / 2 : ℝ) * ‖sinSqDerivInterval (ceGrid s)‖ ≤
        2 * Real.sqrt (Real.pi ^ 3) := by
      calc (ceGrid s : ℝ) ^ (-3 / 2 : ℝ) * ‖sinSqDerivInterval (ceGrid s)‖
          ≤ (ceGrid s : ℝ) ^ (-3 / 2 : ℝ) *
              (2 * Real.sqrt (Real.pi ^ 3) * (ceGrid s : ℝ) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (norm_sinSqDerivInterval_le (ceGrid s)) (by positivity)
        _ = 2 * Real.sqrt (Real.pi ^ 3) := by
            rw [mul_left_comm, ← Real.rpow_add hpos, show (-3 / 2 : ℝ) + 3 / 2 = 0 by norm_num,
              Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left hbd (by positivity)

private lemma counterExFunK1_hasDerivWithinAt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun x ↦ (∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1)) • (modeK1 s).toFun)
        (Set.projIcc 0 1 zero_le_one x))
      ((∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1)) • (modeK1 s).derivFun) ⟨t, ht⟩) (Set.Icc 0 1) t := by
  let g : ℕ → ℝ → ℝ := fun s y ↦
    (2 : ℝ)⁻¹ ^ (s + 1) * ((ceGrid s : ℝ) ^ (-3 / 2 : ℝ) * (Real.sin (Real.pi * ceGrid s * y)) ^ 2)
  let g' : ℕ → ℝ → ℝ := fun s y ↦
    (2 : ℝ)⁻¹ ^ (s + 1) * ((ceGrid s : ℝ) ^ (-3 / 2 : ℝ) *
      (Real.pi * ceGrid s * Real.sin (2 * Real.pi * ceGrid s * y)))
  have hg : ∀ s y, HasDerivAt (g s) (g' s y) y := fun s y ↦
    ((hasDerivAt_sinSqRaw (ceGrid s) y).const_mul ((ceGrid s : ℝ) ^ (-3 / 2 : ℝ))).const_mul
      ((2 : ℝ)⁻¹ ^ (s + 1))
  have hg' : ∀ s y, ‖g' s y‖ ≤ (2 : ℝ)⁻¹ ^ (s + 1) * Real.pi := fun s y ↦ by
    have hpow : (ceGrid s : ℝ) ^ (-3 / 2 : ℝ) * ceGrid s ≤ 1 := by
      have hp : (ceGrid s : ℝ) ^ (-3 / 2 : ℝ) * ceGrid s = (ceGrid s : ℝ) ^ (-1 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (ceGrid s : ℝ)]
        rw [← Real.rpow_add (Nat.cast_pos.mpr (ceGrid_pos s))]; norm_num
      rw [hp]
      exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (ceGrid_pos s)) (by norm_num)
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity)]
    have hsin := Real.abs_sin_le_one (2 * Real.pi * ceGrid s * y)
    have hmid : (ceGrid s : ℝ) ^ (-3 / 2 : ℝ) *
        (Real.pi * ceGrid s * |Real.sin (2 * Real.pi * ceGrid s * y)|) ≤ Real.pi := by
      calc (ceGrid s : ℝ) ^ (-3 / 2 : ℝ) *
            (Real.pi * ceGrid s * |Real.sin (2 * Real.pi * ceGrid s * y)|)
          ≤ (ceGrid s : ℝ) ^ (-3 / 2 : ℝ) * (Real.pi * ceGrid s * 1) := by gcongr
        _ = Real.pi * ((ceGrid s : ℝ) ^ (-3 / 2 : ℝ) * ceGrid s) := by ring
        _ ≤ Real.pi * 1 := by gcongr
        _ = Real.pi := mul_one _
    exact mul_le_mul_of_nonneg_left hmid (by positivity)
  have hg0 : Summable (fun s : ℕ ↦ g s 0) := by
    have hz : (fun s : ℕ ↦ g s 0) = 0 := funext fun s ↦ by
      dsimp only [g]; rw [mul_zero, Real.sin_zero, zero_pow two_ne_zero, mul_zero, mul_zero]; rfl
    rw [hz]; exact summable_zero
  have htsum := (hasDerivAt_tsum (summable_ceWeight.mul_right Real.pi) hg hg' hg0 t)
    |>.hasDerivWithinAt (s := Set.Icc 0 1)
  have heval_to : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      (∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1)) • (modeK1 s).toFun) ⟨x, hx⟩ = ∑' s : ℕ, g s x :=
    fun x hx ↦ by
      have hm := (HolderInterval.evalCLM (γ := 1 / 2) ⟨x, hx⟩).map_tsum summable_modeK1_toFun
      rw [HolderInterval.evalCLM_apply] at hm
      exact hm.trans (tsum_congr fun s ↦ by
        rw [HolderInterval.evalCLM_apply, HolderInterval.smul_apply, C1HolderInterval.toFun_apply,
          modeK1_apply])
  have heval_der : (∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1)) • (modeK1 s).derivFun) ⟨t, ht⟩ =
      ∑' s : ℕ, g' s t := by
    have hm := (HolderInterval.evalCLM (γ := 1 / 2) ⟨t, ht⟩).map_tsum summable_modeK1_derivFun
    rw [HolderInterval.evalCLM_apply] at hm
    exact hm.trans (tsum_congr fun s ↦ by
      rw [HolderInterval.evalCLM_apply, HolderInterval.smul_apply, modeK1_derivFun,
        HolderInterval.smul_apply, sinSqDerivInterval_apply])
  rw [heval_der]
  exact htsum.congr (fun x hx ↦ by rw [Set.projIcc_of_mem zero_le_one hx, heval_to x hx])
    (by rw [Set.projIcc_of_mem zero_le_one ht, heval_to t ht])

/-- Lacunary counterexample solution `f = ∑' s, 2 ^ (-(s + 1)) • modeK1 s` in `H^{1, 1/2}[0, 1]`. -/
def counterExFunK1 : C1HolderInterval (1 / 2) (zero_lt_one' ℝ) where
  toFun := ∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1)) • (modeK1 s).toFun
  derivFun := ∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1)) • (modeK1 s).derivFun
  hasDerivWithinAt t ht := by exact counterExFunK1_hasDerivWithinAt t ht

@[simp]
theorem counterExFunK1_toFun :
    counterExFunK1.toFun = ∑' s : ℕ, ((2 : ℝ)⁻¹ ^ (s + 1)) • (modeK1 s).toFun := rfl

/-- `counterExFunK1` vanishes at both endpoints and therefore belongs to
`C1HolderInterval.vanishingSubspace (1 / 2) zero_lt_one`. -/
theorem counterExFunK1_mem_vanishingSubspace :
    counterExFunK1 ∈ C1HolderInterval.vanishingSubspace (1 / 2) (zero_lt_one' ℝ) := by
  rw [C1HolderInterval.mem_vanishingSubspace_iff]
  have hvan : ∀ x : Set.Icc (0 : ℝ) 1,
      (∀ s : ℕ, (modeK1 s).toFun x = 0) → counterExFunK1 x = 0 := fun x hx ↦ by
    rw [← C1HolderInterval.toFun_apply, counterExFunK1_toFun]
    have hm := (HolderInterval.evalCLM (γ := 1 / 2) x).map_tsum summable_modeK1_toFun
    rw [HolderInterval.evalCLM_apply] at hm; rw [hm]
    simp only [HolderInterval.evalCLM_apply, HolderInterval.smul_apply, hx, mul_zero, tsum_zero]
  refine ⟨hvan _ fun s ↦ ?_, hvan _ fun s ↦ ?_⟩
  · rw [modeK1_toFun, HolderInterval.smul_apply,
      (mem_vanishingSubspace_iff.mp (sinSqInterval_mem_vanishingSubspace (ceGrid s))).1, mul_zero]
  · rw [modeK1_toFun, HolderInterval.smul_apply,
      (mem_vanishingSubspace_iff.mp (sinSqInterval_mem_vanishingSubspace (ceGrid s))).2, mul_zero]

/-- `counterExFunK1.toFun` belongs to `vanishingSubspace (1 / 2) 0 1 zero_le_one`. -/
theorem counterExFunK1_toFun_mem_vanishingSubspace :
    counterExFunK1.toFun ∈ vanishingSubspace (1 / 2) 0 1 zero_le_one := by
  simpa only [mem_vanishingSubspace_iff, C1HolderInterval.toFun_apply] using
    C1HolderInterval.mem_vanishingSubspace_iff.mp counterExFunK1_mem_vanishingSubspace

/-- Nonhomogeneous right-hand side `k = f - T f` in `H_0^{1/2}[0, 1]` whose exact solution is
`counterExFunK1`. -/
def counterExRhsK1 : vanishingSubspace (1 / 2) 0 1 zero_le_one :=
  ⟨counterExFunK1.toFun, counterExFunK1_toFun_mem_vanishingSubspace⟩ -
    nonlocalOpVanishing cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem
      cePhiBoundary cePhi1One cePhi2Zero
      ⟨counterExFunK1.toFun, counterExFunK1_toFun_mem_vanishingSubspace⟩

/-- Definitional formula for `counterExRhsK1`. -/
theorem counterExRhsK1_def :
    counterExRhsK1 = ⟨counterExFunK1.toFun, counterExFunK1_toFun_mem_vanishingSubspace⟩ -
      nonlocalOpVanishing cePhi cePhi1 cePhi2 cePhi1Mem cePhi2Mem
        cePhiBoundary cePhi1One cePhi2Zero
        ⟨counterExFunK1.toFun, counterExFunK1_toFun_mem_vanishingSubspace⟩ := rfl

/-- `counterExFunK1.toFun` is the unique solution `(nonhomogeneousSolver ... counterExRhsK1).1` of
`f = T f + counterExRhsK1`. -/
theorem nonhomogeneousSolver_counterExRhsK1 :
    (nonhomogeneousSolver cePhi1Mem cePhi2Mem cePhiBoundary cePhi1One cePhi2Zero
      (contraction_lt_one_of_collocation ceContraction) counterExRhsK1).1 =
      counterExFunK1.toFun := by
  let f : vanishingSubspace (1 / 2) 0 1 zero_le_one :=
    ⟨counterExFunK1.toFun, counterExFunK1_toFun_mem_vanishingSubspace⟩
  have hf := ((eq_nonlocalOpVanishing_add_iff cePhi1Mem cePhi2Mem cePhiBoundary cePhi1One
    cePhi2Zero (contraction_lt_one_of_collocation ceContraction) f counterExRhsK1).mp
      (by rw [counterExRhsK1_def]; abel)).symm
  exact congrArg Subtype.val hf

end ModesAndSeries

end Papers.arxiv_2502_15324
