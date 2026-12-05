module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesMatched
public import Papers.arxiv_2509_14763.TwoSingularitiesPacMan

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Radial Picard–Lindelöf Singulant Continuation (`arXiv:2509.14763`, Section 5)

Constructs the global radial Picard–Lindelöf trajectory `tsGamma b c z : ℝ → ℂ` and single-valued
inverse singulant `tsInvSingulant b c z = tsGamma b c z 1` (`z = χ_0 - χ_1(X) ↦ X(z)`) on
`pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)` for all `0 < b` and `0 < c`, avoiding
branch cuts via the quadrature logarithmic lift `L(s) = ∫₀ˢ -c z / S(γ(τ)) dτ` and `k ≠ 0`
logarithmic sheet separation.
-/

public section

noncomputable section

open Complex Filter Function Metric MeasureTheory Set Topology
open scoped Interval NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Branch points, rational polynomials, logarithmic lift, and sheet-separation margin -/

/-- Upper branch point `X_+ = -c + i b`. -/
def tsBranchPlus (b c : ℝ) : ℂ :=
  -(c : ℂ) + Complex.I * (b : ℂ)

/-- Lower branch point `X_- = -c - i b = \overline{X_+}`. -/
def tsBranchMinus (b c : ℝ) : ℂ :=
  -(c : ℂ) - Complex.I * (b : ℂ)

/-- Quadratic branch polynomial `S(X) = b^2 + (c + X)^2 = (X - X_+)(X - X_-)`. -/
def tsS (b c : ℝ) (X : ℂ) : ℂ :=
  (b : ℂ) ^ 2 + ((c : ℂ) + X) ^ 2

/-- Linear denominator polynomial `D(X) = b^2 + c (c + X)`. -/
def tsD (b c : ℝ) (X : ℂ) : ℂ :=
  (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X)

/-- Logarithmic period coefficient `Λ_per = b^2 (b^2 + c^2) / c^3 > 0`. -/
def tsLambdaPer (b c : ℝ) : ℝ :=
  b ^ 2 * (b ^ 2 + c ^ 2) / c ^ 3

/-- Entire polynomial-linear singulant lift `χ̃(X, L)` avoiding `Complex.log` branch cuts. -/
def tsChiLift (b c : ℝ) (X L : ℂ) : ℂ :=
  (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
    (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2) +
    (tsLambdaPer b c : ℂ) * (L + Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ)))

/-- Explicit positive radial excess `δ_{b, c} ∈ (0, 1/8]` keeping all `k ≠ 0` logarithmic sheets
strictly outside `B(0, ‖χ_0‖ (1 + 2 δ))`. -/
def tsPacManDelta (b c : ℝ) : ℝ :=
  min (1 / 8)
    (Real.pi ^ 2 * tsLambdaPer b c ^ 2 /
      (8 * (‖tsSingulant₀ b c‖ ^ 2 + Real.pi ^ 2 * tsLambdaPer b c ^ 2)))

theorem tsBranchPlus_def (b c : ℝ) :
    tsBranchPlus b c = -(c : ℂ) + Complex.I * (b : ℂ) := by rw [tsBranchPlus]

theorem tsBranchMinus_def (b c : ℝ) :
    tsBranchMinus b c = -(c : ℂ) - Complex.I * (b : ℂ) := by rw [tsBranchMinus]

theorem tsS_def (b c : ℝ) (X : ℂ) :
    tsS b c X = (b : ℂ) ^ 2 + ((c : ℂ) + X) ^ 2 := by rw [tsS]

theorem tsD_def (b c : ℝ) (X : ℂ) :
    tsD b c X = (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X) := by rw [tsD]

theorem tsLambdaPer_def (b c : ℝ) :
    tsLambdaPer b c = b ^ 2 * (b ^ 2 + c ^ 2) / c ^ 3 := by rw [tsLambdaPer]

theorem tsChiLift_def (b c : ℝ) (X L : ℂ) :
    tsChiLift b c X L =
      (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
        (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2) +
        (tsLambdaPer b c : ℂ) * (L + Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))) := by
  rw [tsChiLift]

theorem tsPacManDelta_def (b c : ℝ) :
    tsPacManDelta b c =
      min (1 / 8)
        (Real.pi ^ 2 * tsLambdaPer b c ^ 2 /
          (8 * (‖tsSingulant₀ b c‖ ^ 2 + Real.pi ^ 2 * tsLambdaPer b c ^ 2))) := by
  rw [tsPacManDelta]

theorem tsPacManDelta_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    0 < tsPacManDelta b c := by
  have hL : 0 < tsLambdaPer b c := by dsimp only [tsLambdaPer]; positivity
  dsimp only [tsPacManDelta]
  exact lt_min (by norm_num) (div_pos (by positivity) (by positivity))

theorem tsPacManDelta_le_eighth (b c : ℝ) : tsPacManDelta b c ≤ 1 / 8 :=
  min_le_left _ _

theorem tsS_eq_mul_branches (b c : ℝ) (X : ℂ) :
    tsS b c X = (X - tsBranchPlus b c) * (X - tsBranchMinus b c) := by
  dsimp only [tsS, tsBranchPlus, tsBranchMinus]
  calc
    (b : ℂ) ^ 2 + ((c : ℂ) + X) ^ 2
      = ((c : ℂ) + X) ^ 2 - (Complex.I * (b : ℂ)) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
    _ = (X - (-(c : ℂ) + Complex.I * (b : ℂ))) *
          (X - (-(c : ℂ) - Complex.I * (b : ℂ))) := by ring

theorem tsS_eq_zero_iff (b c : ℝ) (X : ℂ) :
    tsS b c X = 0 ↔ X = tsBranchPlus b c ∨ X = tsBranchMinus b c := by
  rw [tsS_eq_mul_branches, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem tsD_div_tsS_partial_fraction {b c : ℝ} {X : ℂ}
    (hp : X ≠ tsBranchPlus b c) (hm : X ≠ tsBranchMinus b c) :
    tsD b c X / tsS b c X =
      ((c : ℂ) - Complex.I * (b : ℂ)) / (2 * (X - tsBranchPlus b c)) +
        ((c : ℂ) + Complex.I * (b : ℂ)) / (2 * (X - tsBranchMinus b c)) := by
  have h1 : X - tsBranchPlus b c ≠ 0 := sub_ne_zero.mpr hp
  have h2 : X - tsBranchMinus b c ≠ 0 := sub_ne_zero.mpr hm
  rw [tsS_eq_mul_branches]
  field_simp [h1, h2]
  dsimp only [tsD, tsBranchPlus, tsBranchMinus]
  linear_combination 2 * (b : ℂ) ^ 2 * Complex.I_sq

theorem tsChiLift_zero (b c : ℝ) : tsChiLift b c 0 0 = tsSingulant₀ b c := by
  rw [tsChiLift, tsSingulant₀_def, tsLambdaPer]
  push_cast
  ring

lemma exp_eq_exp_exists_int {u v : ℂ} (h : Complex.exp u = Complex.exp v) :
    ∃ k : ℤ, u = v + 2 * Real.pi * Complex.I * (k : ℂ) := by
  set d : ℂ := u - v
  have hexp_d : Complex.exp d = 1 := by
    dsimp only [d]
    rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero v)]
  have hd_re : d.re = 0 := by
    have hn : ‖Complex.exp d‖ = 1 := by rw [hexp_d, norm_one]
    rw [Complex.norm_exp, ← Real.exp_zero] at hn
    exact Real.exp_injective hn
  have hexp_trig := Complex.exp_eq_exp_re_mul_sin_add_cos (x := d)
  rw [hexp_d, hd_re, Complex.ofReal_zero, Complex.exp_zero, one_mul] at hexp_trig
  have hsin : Real.sin d.im = 0 := by
    have him := congr_arg Complex.im hexp_trig
    simpa [Complex.sin_ofReal_re] using him.symm
  have hcos : Real.cos d.im = 1 := by
    have hre := congr_arg Complex.re hexp_trig
    simpa [Complex.cos_ofReal_re] using hre.symm
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hcos_n : Real.cos d.im = (-1 : ℝ) ^ n := by rw [← hn, Real.cos_int_mul_pi]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k, ?_⟩
    have hd_im : d.im = 2 * Real.pi * (k : ℝ) := by rw [← hn]; push_cast; ring
    have hd_eq : d = 2 * Real.pi * Complex.I * (k : ℂ) := by
      apply Complex.ext
      · simp [hd_re]
      · simp [hd_im]
    dsimp only [d] at hd_eq
    linear_combination hd_eq
  · exfalso
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    linarith [hcos, hcos_n, hodd]

/-! ### Sheet separation for `k ≠ 0` -/

/-- Explicit positive sheet-separation margin between `B(0, ‖χ_0‖ (1 + 2 δ))` and all `k ≠ 0`
logarithmic sheets `χ_0 - 2π i k Λ_per` and `\bar{χ}_0 - 2π i k Λ_per`. -/
def tsSheetMargin (b c : ℝ) : ℝ :=
  Real.sqrt (‖tsSingulant₀ b c‖ ^ 2 + 2 * Real.pi ^ 2 * tsLambdaPer b c ^ 2) -
    ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c)

theorem tsSheetMargin_def (b c : ℝ) :
    tsSheetMargin b c =
      Real.sqrt (‖tsSingulant₀ b c‖ ^ 2 + 2 * Real.pi ^ 2 * tsLambdaPer b c ^ 2) -
        ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c) := by
  rw [tsSheetMargin]

theorem tsSheetMargin_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    0 < tsSheetMargin b c := by
  set R₀ : ℝ := ‖tsSingulant₀ b c‖
  set L : ℝ := tsLambdaPer b c
  set δ : ℝ := tsPacManDelta b c
  have hR₀ : 0 < R₀ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  have hL : 0 < L := by dsimp only [L, tsLambdaPer]; positivity
  have hδ0 : 0 < δ := tsPacManDelta_pos hb hc
  have hδ8 : δ ≤ 1 / 8 := tsPacManDelta_le_eighth b c
  have hδ_bound : R₀ ^ 2 * δ ≤ Real.pi ^ 2 * L ^ 2 / 8 := by
    have hle : δ ≤ Real.pi ^ 2 * L ^ 2 / (8 * (R₀ ^ 2 + Real.pi ^ 2 * L ^ 2)) := min_le_right _ _
    have hden_pos : 0 < 8 * (R₀ ^ 2 + Real.pi ^ 2 * L ^ 2) := by positivity
    have hm := mul_le_mul_of_nonneg_left hle (sq_nonneg R₀)
    have hfrac : R₀ ^ 2 * (Real.pi ^ 2 * L ^ 2 / (8 * (R₀ ^ 2 + Real.pi ^ 2 * L ^ 2))) ≤
        Real.pi ^ 2 * L ^ 2 / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ hden_pos (by norm_num)]
      have : 0 ≤ (Real.pi ^ 2 * L ^ 2) ^ 2 := sq_nonneg _
      nlinarith
    exact hm.trans hfrac
  have hsq_lt : (R₀ * (1 + 2 * δ)) ^ 2 < R₀ ^ 2 + 2 * Real.pi ^ 2 * L ^ 2 := by
    have h12 : (1 + 2 * δ) ^ 2 ≤ 1 + 5 * δ := by nlinarith
    have hm : R₀ ^ 2 * (1 + 2 * δ) ^ 2 ≤ R₀ ^ 2 * (1 + 5 * δ) :=
      mul_le_mul_of_nonneg_left h12 (sq_nonneg R₀)
    have hpiL : 0 < Real.pi ^ 2 * L ^ 2 := by positivity
    nlinarith
  have hlt : R₀ * (1 + 2 * δ) < Real.sqrt (R₀ ^ 2 + 2 * Real.pi ^ 2 * L ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ R₀ * (1 + 2 * δ))]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  dsimp only [tsSheetMargin, R₀, L, δ]
  linarith

private lemma norm_sheet_shift_ge {w : ℂ} {L : ℝ} (hL : 0 < L)
    (him : |w.im| ≤ (Real.pi / 2) * L) {k : ℤ} (hk : k ≠ 0) :
    Real.sqrt (‖w‖ ^ 2 + 2 * Real.pi ^ 2 * L ^ 2) ≤
      ‖w - 2 * Real.pi * Complex.I * (k : ℂ) * (L : ℂ)‖ := by
  have hk_abs : 1 ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    exact_mod_cast h1
  have him_sq : w.im ^ 2 + 2 * Real.pi ^ 2 * L ^ 2 ≤
      (w.im - 2 * Real.pi * (k : ℝ) * L) ^ 2 := by
    have h2pi_ge : 2 * Real.pi * L ≤ 2 * Real.pi * |(k : ℝ)| * L := by
      have hm := mul_le_mul_of_nonneg_left hk_abs (by positivity : 0 ≤ 2 * Real.pi)
      exact (mul_le_mul_of_nonneg_right hm hL.le).trans_eq' (by ring)
    have hdiff_abs : (3 * Real.pi / 2) * L ≤ |w.im - 2 * Real.pi * (k : ℝ) * L| := by
      have htri : |2 * Real.pi * (k : ℝ) * L| - |w.im| ≤
          |w.im - 2 * Real.pi * (k : ℝ) * L| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      have habs_k : |2 * Real.pi * (k : ℝ) * L| = 2 * Real.pi * |(k : ℝ)| * L := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hL]
      linarith
    have hsq1 : ((3 * Real.pi / 2) * L) ^ 2 ≤ (w.im - 2 * Real.pi * (k : ℝ) * L) ^ 2 := by
      rw [← sq_abs (w.im - _)]
      exact pow_le_pow_left₀ (by positivity) hdiff_abs 2
    have hsq2 : w.im ^ 2 ≤ ((Real.pi / 2) * L) ^ 2 := by
      rw [← sq_abs w.im]
      exact pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith
  have hnorm_sq : ‖w‖ ^ 2 + 2 * Real.pi ^ 2 * L ^ 2 ≤
      ‖w - 2 * Real.pi * Complex.I * (k : ℂ) * (L : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hsub : 2 * Real.pi * Complex.I * (k : ℂ) * (L : ℂ) =
        ((2 * Real.pi * (k : ℝ) * L : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hsub]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
      Complex.mul_im, add_zero]
    nlinarith
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hnorm_sq

theorem ts_sheet_sep_chi0 {b c s : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hz : ‖z‖ < ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c))
    {k : ℤ} (hk : k ≠ 0) :
    tsSheetMargin b c ≤
      ‖(tsSingulant₀ b c - (s : ℂ) * z) -
        2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ)‖ := by
  obtain ⟨him_gt, him_lt⟩ := tsSingulant₀_im_bounds hb hc
  have hL : 0 < tsLambdaPer b c := by dsimp only [tsLambdaPer]; positivity
  have him_abs : |(tsSingulant₀ b c).im| ≤ (Real.pi / 2) * tsLambdaPer b c := by
    rw [abs_of_neg him_lt, tsLambdaPer]; linarith
  have hsz_le : ‖(s : ℂ) * z‖ ≤ ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c) := by
    rw [norm_mul, Complex.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs1).trans hz.le
  have h1 := norm_sheet_shift_ge hL him_abs hk
  have htri : ‖tsSingulant₀ b c - 2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ)‖ -
      ‖(s : ℂ) * z‖ ≤
      ‖(tsSingulant₀ b c - (s : ℂ) * z) -
        2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ)‖ := by
    have hrew : (tsSingulant₀ b c - (s : ℂ) * z) -
        2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ) =
        (tsSingulant₀ b c - 2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ)) -
          (s : ℂ) * z := by ring
    rw [hrew]; exact norm_sub_norm_le _ _
  dsimp only [tsSheetMargin]
  linarith

/-! ### Branch-point exclusion radius and `k = 0` local expansion near `X_+` -/

/-- Explicit positive exclusion radius `ρ(b, c, d₀)` around `X_+` and `X_-`. -/
def tsBranchExclRadius (b c d₀ : ℝ) : ℝ :=
  min (min (b / 2) (b * Real.sqrt (b ^ 2 + c ^ 2) / (2 * (c + 1))))
    (min d₀ (tsSheetMargin b c) /
      (2 * ((b + c + 1) ^ 2 / c ^ 2 + 2 * tsLambdaPer b c * (c + 1) /
        (b * Real.sqrt (b ^ 2 + c ^ 2)) + 1)))

theorem tsBranchExclRadius_def (b c d₀ : ℝ) :
    tsBranchExclRadius b c d₀ =
      min (min (b / 2) (b * Real.sqrt (b ^ 2 + c ^ 2) / (2 * (c + 1))))
        (min d₀ (tsSheetMargin b c) /
          (2 * ((b + c + 1) ^ 2 / c ^ 2 + 2 * tsLambdaPer b c * (c + 1) /
            (b * Real.sqrt (b ^ 2 + c ^ 2)) + 1))) := by
  rw [tsBranchExclRadius]

theorem tsBranchExclRadius_pos {b c d₀ : ℝ} (hb : 0 < b) (hc : 0 < c) (hd₀ : 0 < d₀) :
    0 < tsBranchExclRadius b c d₀ := by
  have hmargin : 0 < tsSheetMargin b c := tsSheetMargin_pos hb hc
  have hL : 0 < tsLambdaPer b c := by dsimp only [tsLambdaPer]; positivity
  dsimp only [tsBranchExclRadius]
  refine lt_min (lt_min (half_pos hb) (div_pos (by positivity) (by positivity))) ?_
  exact div_pos (lt_min hd₀ hmargin) (by positivity)

lemma norm_tsD_branchPlus {b c : ℝ} (hb : 0 < b) :
    ‖tsD b c (tsBranchPlus b c)‖ = b * Real.sqrt (b ^ 2 + c ^ 2) ∧
    ‖tsD b c (tsBranchMinus b c)‖ = b * Real.sqrt (b ^ 2 + c ^ 2) := by
  have h1 : tsD b c (tsBranchPlus b c) =
      (b : ℂ) * (((b : ℝ) : ℂ) + ((c : ℝ) : ℂ) * Complex.I) := by
    dsimp only [tsD, tsBranchPlus]; ring
  have h2 : tsD b c (tsBranchMinus b c) =
      (b : ℂ) * (((b : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * Complex.I) := by
    dsimp only [tsD, tsBranchMinus]; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [h1, norm_mul, Complex.norm_of_nonneg hb.le, Complex.norm_def, Complex.normSq_add_mul_I]
  · rw [h2, norm_mul, Complex.norm_of_nonneg hb.le, Complex.norm_def, Complex.normSq_add_mul_I]
    congr 2; ring

/-- Local decomposition of `tsChiLift b c γ L` near `X_+` when `D(γ) = (b^2 + c^2) exp L`, proving
both the `k = 0` sheet selection on `pacManDomain` and the Lipschitz bound in `γ - X_+`. -/
lemma ts_branchPlus_local_sheet {b c s : ℝ} {z γ L : ℂ}
    (hb : 0 < b) (hc : 0 < c)
    (hD_inv : tsD b c γ = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp L)
    (hchi_inv : tsChiLift b c γ L = tsSingulant₀ b c - (s : ℂ) * z)
    (hw_b2 : ‖γ - tsBranchPlus b c‖ ≤ b / 2)
    (hw_D : ‖γ - tsBranchPlus b c‖ ≤ b * Real.sqrt (b ^ 2 + c ^ 2) / (2 * (c + 1))) :
    ∃ k : ℤ,
      (tsSingulant₀ b c - (s : ℂ) * z) -
        2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ) =
        (γ - tsBranchPlus b c) *
          (2 * Complex.I * (b : ℂ) * (c : ℂ) - 2 * (b : ℂ) ^ 2 +
            (c : ℂ) * (γ - tsBranchPlus b c)) / (2 * (c : ℂ) ^ 2) +
          (tsLambdaPer b c : ℂ) *
            Complex.log (1 + (c : ℂ) * (γ - tsBranchPlus b c) / tsD b c (tsBranchPlus b c)) ∧
      ‖(tsSingulant₀ b c - (s : ℂ) * z) -
        2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ)‖ ≤
        ((b + c + 1) ^ 2 / c ^ 2 +
          2 * tsLambdaPer b c * (c + 1) / (b * Real.sqrt (b ^ 2 + c ^ 2)) + 1) *
          ‖γ - tsBranchPlus b c‖ := by
  obtain ⟨hDp_norm, _⟩ := norm_tsD_branchPlus (c := c) hb
  have hDp_pos : 0 < b * Real.sqrt (b ^ 2 + c ^ 2) :=
    mul_pos hb (Real.sqrt_pos.mpr (by positivity))
  have hDp_ne : tsD b c (tsBranchPlus b c) ≠ 0 := by
    rw [← norm_pos_iff, hDp_norm]; exact hDp_pos
  have hL_pos : 0 < tsLambdaPer b c := by dsimp only [tsLambdaPer]; positivity
  have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h1ic_ne : (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    rw [Complex.zero_re] at hre
    have h1 : ((1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ)).re = 1 := by
      have heq : (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) =
          ((1 : ℝ) : ℂ) + (-(c / b) : ℝ) * Complex.I := by push_cast; ring
      simp [heq]
    linarith [h1, hre]
  set w : ℂ := γ - tsBranchPlus b c
  have hD_rel : tsD b c γ / tsD b c (tsBranchPlus b c) =
      1 + (c : ℂ) * w / tsD b c (tsBranchPlus b c) := by
    have hlin : tsD b c γ = tsD b c (tsBranchPlus b c) + (c : ℂ) * w := by
      dsimp only [tsD, w]; ring
    rw [hlin, add_div, div_self hDp_ne]
  set u_small : ℂ := (c : ℂ) * w / tsD b c (tsBranchPlus b c)
  have hu_half : ‖u_small‖ ≤ 1 / 2 := by
    dsimp only [u_small]
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hc.le, hDp_norm]
    calc
      c * ‖w‖ / (b * Real.sqrt (b ^ 2 + c ^ 2))
        ≤ (c + 1) * (b * Real.sqrt (b ^ 2 + c ^ 2) / (2 * (c + 1))) /
            (b * Real.sqrt (b ^ 2 + c ^ 2)) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [hDp_pos.ne', (by positivity : (0 : ℝ) < c + 1).ne']
  have hu_ne : 1 + u_small ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = ‖u_small‖ := by
      have : u_small = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one]
    linarith
  have hexp_eq : Complex.exp (L + Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))) =
      Complex.exp (Complex.log (1 + u_small)) := by
    rw [Complex.exp_add, Complex.exp_log h1ic_ne, Complex.exp_log hu_ne, ← hD_rel]
    have hD0 : tsD b c (tsBranchPlus b c) * (1 - Complex.I * (c : ℂ) / (b : ℂ)) =
        ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by
      dsimp only [tsD, tsBranchPlus]; push_cast; field_simp [hb_c]
      linear_combination -(b : ℂ) * (c : ℂ) ^ 2 * Complex.I_sq
    have hbc_ne : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hexpL : Complex.exp L = tsD b c γ / ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by
      rw [hD_inv, mul_div_cancel_left₀ _ hbc_ne]
    have hb_sub_ne : (b : ℂ) - Complex.I * (c : ℂ) ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      rw [Complex.zero_re] at hre
      simp at hre
      linarith
    rw [hexpL, ← hD0]
    field_simp [hDp_ne, h1ic_ne, hb_c, hb_sub_ne]
  obtain ⟨k, hk_eq⟩ := exp_eq_exp_exists_int hexp_eq
  have hpoly : (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + γ) ^ 2 -
      (b : ℂ) ^ 2 * ((c : ℂ) + 2 * γ)) / (2 * (c : ℂ) ^ 2) =
      w * (2 * Complex.I * (b : ℂ) * (c : ℂ) - 2 * (b : ℂ) ^ 2 + (c : ℂ) * w) /
        (2 * (c : ℂ) ^ 2) := by
    have hγ : γ = tsBranchPlus b c + w := by dsimp only [w]; ring
    rw [hγ]; dsimp only [tsBranchPlus]; field_simp [hc_c]
    linear_combination (b : ℂ) ^ 2 * (c : ℂ) * Complex.I_sq
  have hchi_rew : (tsSingulant₀ b c - (s : ℂ) * z) -
      2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ) =
      w * (2 * Complex.I * (b : ℂ) * (c : ℂ) - 2 * (b : ℂ) ^ 2 + (c : ℂ) * w) /
        (2 * (c : ℂ) ^ 2) +
        (tsLambdaPer b c : ℂ) * Complex.log (1 + u_small) := by
    rw [← hchi_inv, tsChiLift, hpoly, hk_eq]; ring
  refine ⟨k, hchi_rew, ?_⟩
  have hpoly_bound :
      ‖w * (2 * Complex.I * (b : ℂ) * (c : ℂ) - 2 * (b : ℂ) ^ 2 + (c : ℂ) * w) /
        (2 * (c : ℂ) ^ 2)‖ ≤ ((b + c + 1) ^ 2 / c ^ 2) * ‖w‖ := by
    rw [norm_div, norm_mul, norm_mul, norm_ofNat, Complex.norm_pow,
      Complex.norm_of_nonneg hc.le]
    have hnum_le : ‖2 * Complex.I * (b : ℂ) * (c : ℂ) - 2 * (b : ℂ) ^ 2 + (c : ℂ) * w‖ ≤
        2 * (b + c + 1) ^ 2 := by
      have ha := norm_add_le (2 * Complex.I * (b : ℂ) * (c : ℂ) - 2 * (b : ℂ) ^ 2) ((c : ℂ) * w)
      have hb1 := norm_sub_le (2 * Complex.I * (b : ℂ) * (c : ℂ)) (2 * (b : ℂ) ^ 2)
      have ht1 : ‖2 * Complex.I * (b : ℂ) * (c : ℂ)‖ = 2 * b * c := by
        rw [norm_mul, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one,
          Complex.norm_of_nonneg hb.le, Complex.norm_of_nonneg hc.le]
      have ht2 : ‖2 * (b : ℂ) ^ 2‖ = 2 * b ^ 2 := by
        rw [norm_mul, norm_ofNat, Complex.norm_pow, Complex.norm_of_nonneg hb.le]
      have ht3 : ‖(c : ℂ) * w‖ ≤ c * b := by
        rw [norm_mul, Complex.norm_of_nonneg hc.le]
        exact mul_le_mul_of_nonneg_left (hw_b2.trans (by linarith)) hc.le
      nlinarith
    calc
      ‖w‖ * ‖2 * Complex.I * (b : ℂ) * (c : ℂ) - 2 * (b : ℂ) ^ 2 + (c : ℂ) * w‖ / (2 * c ^ 2)
        ≤ ‖w‖ * (2 * (b + c + 1) ^ 2) / (2 * c ^ 2) := by gcongr
      _ = ((b + c + 1) ^ 2 / c ^ 2) * ‖w‖ := by ring
  have hlog_bound : ‖(tsLambdaPer b c : ℂ) * Complex.log (1 + u_small)‖ ≤
      (2 * tsLambdaPer b c * (c + 1) / (b * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hL_pos.le]
    have hlog_le := Complex.norm_log_one_add_half_le_self hu_half
    have hu_norm : ‖u_small‖ = c * ‖w‖ / (b * Real.sqrt (b ^ 2 + c ^ 2)) := by
      dsimp only [u_small]
      rw [norm_div, norm_mul, Complex.norm_of_nonneg hc.le, hDp_norm]
    rw [hu_norm] at hlog_le
    calc
      tsLambdaPer b c * ‖Complex.log (1 + u_small)‖
        ≤ tsLambdaPer b c * ((3 / 2) * (c * ‖w‖ / (b * Real.sqrt (b ^ 2 + c ^ 2)))) :=
          mul_le_mul_of_nonneg_left hlog_le hL_pos.le
      _ ≤ tsLambdaPer b c * (2 * ((c + 1) * ‖w‖ / (b * Real.sqrt (b ^ 2 + c ^ 2)))) := by
          gcongr <;> linarith
      _ = (2 * tsLambdaPer b c * (c + 1) / (b * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ := by ring
  rw [hchi_rew]
  have htri := norm_add_le
    (w * (2 * Complex.I * (b : ℂ) * (c : ℂ) - 2 * (b : ℂ) ^ 2 + (c : ℂ) * w) / (2 * (c : ℂ) ^ 2))
    ((tsLambdaPer b c : ℂ) * Complex.log (1 + u_small))
  have hcomb : ((b + c + 1) ^ 2 / c ^ 2) * ‖w‖ +
      (2 * tsLambdaPer b c * (c + 1) / (b * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ + ‖w‖ =
      ((b + c + 1) ^ 2 / c ^ 2 +
        2 * tsLambdaPer b c * (c + 1) / (b * Real.sqrt (b ^ 2 + c ^ 2)) + 1) * ‖w‖ := by ring
  linarith [norm_nonneg w]

theorem ts_invariant_branch_dist_ge {b c d₀ s : ℝ} {z γ L : ℂ}
    (hb : 0 < b) (hc : 0 < c) (hd₀ : 0 < d₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hz : ‖z‖ < ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c))
    (hd_plus : d₀ ≤ ‖tsSingulant₀ b c - (s : ℂ) * z‖)
    (hd_minus : d₀ ≤ ‖starRingEnd ℂ (tsSingulant₀ b c) - (s : ℂ) * z‖)
    (hD_inv : tsD b c γ = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp L)
    (hchi_inv : tsChiLift b c γ L = tsSingulant₀ b c - (s : ℂ) * z) :
    tsBranchExclRadius b c d₀ ≤ ‖γ - tsBranchPlus b c‖ ∧
    tsBranchExclRadius b c d₀ ≤ ‖γ - tsBranchMinus b c‖ := by
  set ρ := tsBranchExclRadius b c d₀
  have hL_pos : 0 < tsLambdaPer b c := by dsimp only [tsLambdaPer]; positivity
  set K_lip : ℝ := (b + c + 1) ^ 2 / c ^ 2 +
    2 * tsLambdaPer b c * (c + 1) / (b * Real.sqrt (b ^ 2 + c ^ 2)) + 1
  have hK_pos : 0 < K_lip := by dsimp only [K_lip]; positivity
  have hρ_b2 : ρ ≤ b / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_D : ρ ≤ b * Real.sqrt (b ^ 2 + c ^ 2) / (2 * (c + 1)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hρ_le : ρ ≤ min d₀ (tsSheetMargin b c) / (2 * K_lip) := min_le_right _ _
  have hK_def : ((b + c + 1) ^ 2 / c ^ 2 +
      2 * tsLambdaPer b c * (c + 1) / (b * Real.sqrt (b ^ 2 + c ^ 2)) + 1) = K_lip := rfl
  clear_value ρ K_lip
  have hρ_margin : K_lip * ρ ≤ min d₀ (tsSheetMargin b c) / 2 := by
    have hm := mul_le_mul_of_nonneg_left hρ_le hK_pos.le
    have hrew : K_lip * (min d₀ (tsSheetMargin b c) / (2 * K_lip)) =
        min d₀ (tsSheetMargin b c) / 2 := by field_simp [hK_pos.ne']
    linarith
  have hplus_case : ∀ {z' γ' L' : ℂ},
      ‖z'‖ < ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c) →
      d₀ ≤ ‖tsSingulant₀ b c - (s : ℂ) * z'‖ →
      tsD b c γ' = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp L' →
      tsChiLift b c γ' L' = tsSingulant₀ b c - (s : ℂ) * z' →
      ρ ≤ ‖γ' - tsBranchPlus b c‖ := by
    intro z' γ' L' hz' hd' hD' hchi'
    by_contra hlt
    have hlt' : ‖γ' - tsBranchPlus b c‖ < ρ := lt_of_not_ge hlt
    obtain ⟨k, _, hbound⟩ := ts_branchPlus_local_sheet hb hc hD' hchi'
      (hlt'.le.trans hρ_b2) (hlt'.le.trans hρ_D)
    rw [hK_def] at hbound
    have hlt_min : ‖(tsSingulant₀ b c - (s : ℂ) * z') -
        2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ)‖ <
        min d₀ (tsSheetMargin b c) := by
      have hk_lt : K_lip * ‖γ' - tsBranchPlus b c‖ < K_lip * ρ :=
        mul_lt_mul_of_pos_left hlt' hK_pos
      linarith [lt_min hd₀ (tsSheetMargin_pos hb hc)]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero] at hlt_min
      linarith [min_le_left d₀ (tsSheetMargin b c)]
    · have hsep := ts_sheet_sep_chi0 hb hc hs0 hs1 hz' hk0
      linarith [min_le_right d₀ (tsSheetMargin b c)]
  refine ⟨hplus_case hz hd_plus hD_inv hchi_inv, ?_⟩
  have hD_conj : tsD b c (starRingEnd ℂ γ) =
      ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp (starRingEnd ℂ L) := by
    have h := congr_arg (starRingEnd ℂ) hD_inv
    rw [map_mul, ← Complex.exp_conj] at h
    simpa [tsD] using h
  have hz_arg : ((1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ)).arg ≠ Real.pi := by
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    have hre : ((1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ)).re = 1 := by
      have heq : (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) =
          ((1 : ℝ) : ℂ) + (-(c / b) : ℝ) * Complex.I := by push_cast; ring
      simp [heq]
    linarith [hpi.1, hre]
  have hchi_conj : tsChiLift b c (starRingEnd ℂ γ) (starRingEnd ℂ L) =
      tsSingulant₀ b c - (s : ℂ) * starRingEnd ℂ z := by
    have hdiff : tsChiLift b c (starRingEnd ℂ γ) (starRingEnd ℂ L) -
        starRingEnd ℂ (tsChiLift b c γ L) =
        tsSingulant₀ b c - starRingEnd ℂ (tsSingulant₀ b c) := by
      rw [tsChiLift, tsChiLift, tsSingulant₀_def]
      simp only [map_add, map_div₀, map_sub, map_mul, map_pow, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal, ← Complex.log_conj _ hz_arg, tsLambdaPer]
      push_cast; ring
    have h := congr_arg (starRingEnd ℂ) hchi_inv
    simp only [map_sub, map_mul, Complex.conj_ofReal] at h
    linear_combination hdiff + h
  have hz_conj : ‖starRingEnd ℂ z‖ < ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c) := by
    rwa [Complex.norm_conj]
  have hd_conj : d₀ ≤ ‖tsSingulant₀ b c - (s : ℂ) * starRingEnd ℂ z‖ := by
    have heq : tsSingulant₀ b c - (s : ℂ) * starRingEnd ℂ z =
        starRingEnd ℂ (starRingEnd ℂ (tsSingulant₀ b c) - (s : ℂ) * z) := by simp
    rw [heq, Complex.norm_conj]; exact hd_minus
  have hge := hplus_case hz_conj hd_conj hD_conj hchi_conj
  have hnorm_eq : ‖starRingEnd ℂ γ - tsBranchPlus b c‖ = ‖γ - tsBranchMinus b c‖ := by
    have h1 : starRingEnd ℂ γ - tsBranchPlus b c =
        starRingEnd ℂ (γ - tsBranchMinus b c) := by
      dsimp only [tsBranchPlus, tsBranchMinus]; simp [sub_eq_add_neg]
    rw [h1, Complex.norm_conj]
  rwa [hnorm_eq] at hge

/-! ### Truncated reciprocal, global Picard–Lindelöf ODE, and invariants -/

/-- Smoothly bounded radial cutoff reciprocal matching `w⁻¹` for `‖w‖ ≥ r`. -/
def truncInv (r : ℝ) (w : ℂ) : ℂ :=
  (((max ‖w‖ r) ^ 2)⁻¹ : ℝ) • starRingEnd ℂ w

private lemma truncInv_eq_inv {r : ℝ} {w : ℂ} (hw : r ≤ ‖w‖) :
    truncInv r w = w⁻¹ := by
  dsimp only [truncInv]
  rw [max_eq_left hw, Complex.inv_def, Complex.normSq_eq_norm_sq, mul_comm]
  rfl

private lemma norm_truncInv_le {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖truncInv r w‖ ≤ 1 / r := by
  dsimp only [truncInv]
  set m : ℝ := max ‖w‖ r
  have hm_r : r ≤ m := le_max_right _ _
  have hm_w : ‖w‖ ≤ m := le_max_left _ _
  have hm_pos : 0 < m := hr.trans_le hm_r
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Complex.norm_conj]
  calc
    (m ^ 2)⁻¹ * ‖w‖ ≤ (m ^ 2)⁻¹ * m := mul_le_mul_of_nonneg_left hm_w (by positivity)
    _ = 1 / m := by field_simp [hm_pos.ne']
    _ ≤ 1 / r := one_div_le_one_div_of_le hr hm_r

private lemma dist_truncInv_le {r : ℝ} (hr : 0 < r) (w₁ w₂ : ℂ) :
    ‖truncInv r w₁ - truncInv r w₂‖ ≤ (3 / r ^ 2) * ‖w₁ - w₂‖ := by
  dsimp only [truncInv]
  set m₁ : ℝ := max ‖w₁‖ r
  set m₂ : ℝ := max ‖w₂‖ r
  have hm₁_r : r ≤ m₁ := le_max_right _ _
  have hm₂_r : r ≤ m₂ := le_max_right _ _
  have hm₂_w : ‖w₂‖ ≤ m₂ := le_max_left _ _
  have hm₁_pos : 0 < m₁ := hr.trans_le hm₁_r
  have hm₂_pos : 0 < m₂ := hr.trans_le hm₂_r
  have hsplit : (((m₁ ^ 2)⁻¹ : ℝ) • starRingEnd ℂ w₁) - (((m₂ ^ 2)⁻¹ : ℝ) • starRingEnd ℂ w₂) =
      (((m₁ ^ 2)⁻¹ : ℝ) • starRingEnd ℂ (w₁ - w₂)) +
        (((m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹ : ℝ) • starRingEnd ℂ w₂) := by
    simp only [Complex.real_smul, map_sub, Complex.ofReal_sub]
    ring
  rw [hsplit]
  have h1 : ‖(((m₁ ^ 2)⁻¹ : ℝ) • starRingEnd ℂ (w₁ - w₂))‖ ≤ (1 / r ^ 2) * ‖w₁ - w₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Complex.norm_conj, ← one_div]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hm₁_r 2))
      (norm_nonneg _)
  have hm_diff : |m₂ - m₁| ≤ ‖w₁ - w₂‖ := by
    have hmax : |max ‖w₂‖ r - max ‖w₁‖ r| ≤ |‖w₂‖ - ‖w₁‖| := by
      cases le_total ‖w₂‖ r with
      | inl hw2 =>
        cases le_total ‖w₁‖ r with
        | inl hw1 => rw [max_eq_right hw2, max_eq_right hw1, sub_self, abs_zero]; positivity
        | inr hw1 =>
          rw [max_eq_right hw2, max_eq_left hw1, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
      | inr hw2 =>
        cases le_total ‖w₁‖ r with
        | inl hw1 =>
          rw [max_eq_left hw2, max_eq_right hw1, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
          linarith
        | inr hw1 => rw [max_eq_left hw2, max_eq_left hw1]
    exact hmax.trans (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le w₁ w₂)
  have h2 : ‖(((m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹ : ℝ) • starRingEnd ℂ w₂)‖ ≤
      (2 / r ^ 2) * ‖w₁ - w₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, Complex.norm_conj]
    have hdiff_eq : |(m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹| =
        (m₁ + m₂) * |m₂ - m₁| / (m₁ ^ 2 * m₂ ^ 2) := by
      have halg : (m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹ = (m₁ + m₂) * (m₂ - m₁) / (m₁ ^ 2 * m₂ ^ 2) := by
        field_simp [hm₁_pos.ne', hm₂_pos.ne']; ring
      rw [halg, abs_div, abs_mul, abs_of_pos (add_pos hm₁_pos hm₂_pos),
        abs_of_pos (mul_pos (sq_pos_of_pos hm₁_pos) (sq_pos_of_pos hm₂_pos))]
    rw [hdiff_eq]
    have hcoeff : (m₁ + m₂) * ‖w₂‖ / (m₁ ^ 2 * m₂ ^ 2) ≤ 2 / r ^ 2 := by
      have hw_step : (m₁ + m₂) * ‖w₂‖ / (m₁ ^ 2 * m₂ ^ 2) ≤ (m₁ + m₂) / (m₁ ^ 2 * m₂) := by
        calc
          (m₁ + m₂) * ‖w₂‖ / (m₁ ^ 2 * m₂ ^ 2)
            ≤ (m₁ + m₂) * m₂ / (m₁ ^ 2 * m₂ ^ 2) := by gcongr
          _ = (m₁ + m₂) / (m₁ ^ 2 * m₂) := by field_simp [hm₁_pos.ne', hm₂_pos.ne']
      have hsplit_r : (m₁ + m₂) / (m₁ ^ 2 * m₂) = 1 / (m₁ * m₂) + 1 / m₁ ^ 2 := by
        field_simp [hm₁_pos.ne', hm₂_pos.ne']
      have hr1 : 1 / (m₁ * m₂) ≤ 1 / r ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hr)
          (by rw [sq]; exact mul_le_mul hm₁_r hm₂_r hr.le hm₁_pos.le)
      have hr2 : 1 / m₁ ^ 2 ≤ 1 / r ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hm₁_r 2)
      have h2r : 1 / r ^ 2 + 1 / r ^ 2 = 2 / r ^ 2 := by ring
      linarith
    calc
      (m₁ + m₂) * |m₂ - m₁| / (m₁ ^ 2 * m₂ ^ 2) * ‖w₂‖
        = ((m₁ + m₂) * ‖w₂‖ / (m₁ ^ 2 * m₂ ^ 2)) * |m₂ - m₁| := by ring
      _ ≤ (2 / r ^ 2) * ‖w₁ - w₂‖ :=
          mul_le_mul hcoeff hm_diff (abs_nonneg _) (by positivity)
  have htri := norm_add_le
    ((((m₁ ^ 2)⁻¹ : ℝ) • starRingEnd ℂ (w₁ - w₂)))
    ((((m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹ : ℝ) • starRingEnd ℂ w₂))
  have h3r : (1 / r ^ 2) * ‖w₁ - w₂‖ + (2 / r ^ 2) * ‖w₁ - w₂‖ =
      (3 / r ^ 2) * ‖w₁ - w₂‖ := by ring
  linarith

/-- Globally Lipschitz truncated ODE vector field coinciding with `-z * D(X) / S(X)` outside
`ball X_+ r ∪ ball X_- r`. -/
def tsTruncField (b c : ℝ) (z : ℂ) (r : ℝ) (X : ℂ) : ℂ :=
  -z * ((((c : ℂ) - Complex.I * (b : ℂ)) / 2) * truncInv r (X - tsBranchPlus b c) +
    (((c : ℂ) + Complex.I * (b : ℂ)) / 2) * truncInv r (X - tsBranchMinus b c))

theorem tsTruncField_def (b c : ℝ) (z : ℂ) (r : ℝ) (X : ℂ) :
    tsTruncField b c z r X =
      -z * ((((c : ℂ) - Complex.I * (b : ℂ)) / 2) * truncInv r (X - tsBranchPlus b c) +
        (((c : ℂ) + Complex.I * (b : ℂ)) / 2) * truncInv r (X - tsBranchMinus b c)) := by
  rw [tsTruncField]

lemma tsTruncField_eq_exact {b c r : ℝ} {z X : ℂ} (hr : 0 < r)
    (hp : r ≤ ‖X - tsBranchPlus b c‖) (hm : r ≤ ‖X - tsBranchMinus b c‖) :
    tsTruncField b c z r X = -z * (tsD b c X / tsS b c X) := by
  have hp_ne : X ≠ tsBranchPlus b c := by
    intro h; rw [h, sub_self, norm_zero] at hp; linarith
  have hm_ne : X ≠ tsBranchMinus b c := by
    intro h; rw [h, sub_self, norm_zero] at hm; linarith
  dsimp only [tsTruncField]
  rw [truncInv_eq_inv hp, truncInv_eq_inv hm, tsD_div_tsS_partial_fraction hp_ne hm_ne]
  field_simp [sub_ne_zero.mpr hp_ne, sub_ne_zero.mpr hm_ne]

private lemma norm_c_pm_ib (b c : ℝ) :
    ‖(c : ℂ) - Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) ∧
    ‖(c : ℂ) + Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
  have h1 : (c : ℂ) - Complex.I * (b : ℂ) = ((c : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (c : ℂ) + Complex.I * (b : ℂ) = ((c : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := by
    ring
  refine ⟨?_, ?_⟩
  · rw [h1, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
  · rw [h2, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring

lemma norm_tsTruncField_le {b c r : ℝ} (hr : 0 < r) (z X : ℂ) :
    ‖tsTruncField b c z r X‖ ≤ ‖z‖ * Real.sqrt (b ^ 2 + c ^ 2) / r := by
  obtain ⟨hn1, hn2⟩ := norm_c_pm_ib b c
  dsimp only [tsTruncField]
  rw [norm_mul, norm_neg]
  have ht1 := norm_truncInv_le hr (X - tsBranchPlus b c)
  have ht2 := norm_truncInv_le hr (X - tsBranchMinus b c)
  have hsum : ‖(((c : ℂ) - Complex.I * (b : ℂ)) / 2) * truncInv r (X - tsBranchPlus b c) +
      (((c : ℂ) + Complex.I * (b : ℂ)) / 2) * truncInv r (X - tsBranchMinus b c)‖ ≤
      Real.sqrt (b ^ 2 + c ^ 2) / r := by
    have htri := norm_add_le
      ((((c : ℂ) - Complex.I * (b : ℂ)) / 2) * truncInv r (X - tsBranchPlus b c))
      ((((c : ℂ) + Complex.I * (b : ℂ)) / 2) * truncInv r (X - tsBranchMinus b c))
    rw [norm_mul, norm_div, hn1, norm_ofNat, norm_mul, norm_div, hn2, norm_ofNat] at htri
    have hm1 := mul_le_mul_of_nonneg_left ht1
      (by positivity : 0 ≤ Real.sqrt (b ^ 2 + c ^ 2) / 2)
    have hm2 := mul_le_mul_of_nonneg_left ht2
      (by positivity : 0 ≤ Real.sqrt (b ^ 2 + c ^ 2) / 2)
    have hcomb : Real.sqrt (b ^ 2 + c ^ 2) / 2 * (1 / r) +
        Real.sqrt (b ^ 2 + c ^ 2) / 2 * (1 / r) = Real.sqrt (b ^ 2 + c ^ 2) / r := by ring
    linarith
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg z)).trans_eq (mul_div_assoc _ _ _).symm

lemma lipschitzWith_tsTruncField {b c r : ℝ} (hr : 0 < r) (z : ℂ) :
    LipschitzWith ⟨3 * ‖z‖ * Real.sqrt (b ^ 2 + c ^ 2) / r ^ 2, by positivity⟩
      (tsTruncField b c z r) := by
  obtain ⟨hn1, hn2⟩ := norm_c_pm_ib b c
  refine LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ ?_
  simp only [dist_eq_norm]
  have hrew : tsTruncField b c z r X₁ - tsTruncField b c z r X₂ =
      -z * ((((c : ℂ) - Complex.I * (b : ℂ)) / 2) *
          (truncInv r (X₁ - tsBranchPlus b c) - truncInv r (X₂ - tsBranchPlus b c)) +
        (((c : ℂ) + Complex.I * (b : ℂ)) / 2) *
          (truncInv r (X₁ - tsBranchMinus b c) - truncInv r (X₂ - tsBranchMinus b c))) := by
    dsimp only [tsTruncField]; ring
  rw [hrew, norm_mul, norm_neg]
  have hd1 := dist_truncInv_le hr (X₁ - tsBranchPlus b c) (X₂ - tsBranchPlus b c)
  have hd2 := dist_truncInv_le hr (X₁ - tsBranchMinus b c) (X₂ - tsBranchMinus b c)
  rw [sub_sub_sub_cancel_right] at hd1 hd2
  have htri := norm_add_le
    ((((c : ℂ) - Complex.I * (b : ℂ)) / 2) *
      (truncInv r (X₁ - tsBranchPlus b c) - truncInv r (X₂ - tsBranchPlus b c)))
    ((((c : ℂ) + Complex.I * (b : ℂ)) / 2) *
      (truncInv r (X₁ - tsBranchMinus b c) - truncInv r (X₂ - tsBranchMinus b c)))
  rw [norm_mul, norm_div, hn1, norm_ofNat, norm_mul, norm_div, hn2, norm_ofNat] at htri
  have hm1 := mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ Real.sqrt (b ^ 2 + c ^ 2) / 2)
  have hm2 := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ Real.sqrt (b ^ 2 + c ^ 2) / 2)
  have hcomb : Real.sqrt (b ^ 2 + c ^ 2) / 2 * ((3 / r ^ 2) * ‖X₁ - X₂‖) +
      Real.sqrt (b ^ 2 + c ^ 2) / 2 * ((3 / r ^ 2) * ‖X₁ - X₂‖) =
      (3 * Real.sqrt (b ^ 2 + c ^ 2) / r ^ 2) * ‖X₁ - X₂‖ := by ring
  have hsum : ‖(((c : ℂ) - Complex.I * (b : ℂ)) / 2) *
      (truncInv r (X₁ - tsBranchPlus b c) - truncInv r (X₂ - tsBranchPlus b c)) +
      (((c : ℂ) + Complex.I * (b : ℂ)) / 2) *
      (truncInv r (X₁ - tsBranchMinus b c) - truncInv r (X₂ - tsBranchMinus b c))‖ ≤
      (3 * Real.sqrt (b ^ 2 + c ^ 2) / r ^ 2) * ‖X₁ - X₂‖ := by
    linarith
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg z)).trans_eq (by
    change ‖z‖ * (3 * Real.sqrt (b ^ 2 + c ^ 2) / r ^ 2 * ‖X₁ - X₂‖) =
      (3 * ‖z‖ * Real.sqrt (b ^ 2 + c ^ 2) / r ^ 2) * ‖X₁ - X₂‖
    ring)

/-- Segment distance lower bound from `{χ_0, \bar{χ}_0}` uniformly on `ball z₀ (η / 2)` whenever
`ball z₀ η ⊆ pacManDomain χ_0 δ` (`δ ≤ 1 / 8`). -/
lemma pacMan_ball_segment_sep {χ₀ z₀ z : ℂ} {δ η s : ℝ}
    (hδ8 : δ ≤ 1 / 8) (hη : 0 < η) (hball : Metric.ball z₀ η ⊆ pacManDomain χ₀ δ)
    (hz : z ∈ Metric.ball z₀ (η / 2)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    min ((3 / 8) * ‖χ₀‖) (η / 4) ≤ ‖χ₀ - (s : ℂ) * z‖ ∧
    min ((3 / 8) * ‖χ₀‖) (η / 4) ≤ ‖starRingEnd ℂ χ₀ - (s : ℂ) * z‖ := by
  have hz_mem : z ∈ pacManDomain χ₀ δ :=
    hball (Metric.ball_subset_ball (by linarith) hz)
  rw [pacManDomain_def] at hz_mem
  have hz_norm : ‖z‖ < (5 / 4) * ‖χ₀‖ := by
    have h1 := mem_ball_zero_iff.mp hz_mem.1
    have h2 : ‖χ₀‖ * (1 + 2 * δ) ≤ (5 / 4) * ‖χ₀‖ := by
      have : 0 ≤ ‖χ₀‖ := norm_nonneg χ₀
      nlinarith
    linarith
  have hray_sep : ∀ w : ℂ, ‖w‖ = ‖χ₀‖ → radialSlit w ⊆ (pacManDomain χ₀ δ)ᶜ →
      min ((3 / 8) * ‖χ₀‖) (η / 4) ≤ ‖w - (s : ℂ) * z‖ := by
    intro w hw_norm hslit
    rcases le_or_gt s (1 / 2) with hs_half | hs_gt
    · have hsz : ‖(s : ℂ) * z‖ ≤ (5 / 8) * ‖χ₀‖ := by
        rw [norm_mul, Complex.norm_of_nonneg hs0]
        nlinarith [norm_nonneg z]
      have htri := norm_sub_norm_le w ((s : ℂ) * z)
      rw [hw_norm] at htri
      exact (min_le_left _ _).trans (by linarith)
    · have hs_pos : 0 < s := by linarith
      have ht_ge1 : 1 ≤ 1 / s := (one_le_div hs_pos).mpr hs1
      have hmem_slit : ((1 / s : ℝ) : ℂ) * w ∈ radialSlit w := by
        rw [radialSlit_def]
        exact ⟨1 / s, ht_ge1, rfl⟩
      have hnot_ball : ((1 / s : ℝ) : ℂ) * w ∉ Metric.ball z₀ η :=
        fun hb_mem ↦ hslit hmem_slit (hball hb_mem)
      rw [Metric.mem_ball, not_lt, dist_eq_norm] at hnot_ball
      have hdist_z : η / 2 ≤ ‖((1 / s : ℝ) : ℂ) * w - z‖ := by
        have hlt := Metric.mem_ball.mp hz
        rw [dist_eq_norm] at hlt
        have htri : ‖((1 / s : ℝ) : ℂ) * w - z₀‖ ≤
            ‖((1 / s : ℝ) : ℂ) * w - z‖ + ‖z - z₀‖ := by
          have hrew : ((1 / s : ℝ) : ℂ) * w - z₀ =
              (((1 / s : ℝ) : ℂ) * w - z) + (z - z₀) := by ring
          rw [hrew]; exact norm_add_le _ _
        linarith
      have hmul_eq : w - (s : ℂ) * z = (s : ℂ) * (((1 / s : ℝ) : ℂ) * w - z) := by
        have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
        push_cast; field_simp [hs_c]
      rw [hmul_eq, norm_mul, Complex.norm_of_nonneg hs0]
      have hge : (1 / 2) * (η / 2) ≤ s * ‖((1 / s : ℝ) : ℂ) * w - z‖ :=
        mul_le_mul hs_gt.le hdist_z (by positivity) hs0
      exact (min_le_right _ _).trans (by linarith)
  refine ⟨hray_sep χ₀ rfl (fun x hx hmem ↦ ?_),
    hray_sep (starRingEnd ℂ χ₀) (Complex.norm_conj χ₀) (fun x hx hmem ↦ ?_)⟩
  · rw [pacManDomain_def] at hmem; exact hmem.2 (Or.inl hx)
  · rw [pacManDomain_def] at hmem; exact hmem.2 (Or.inr hx)

/-- Invariants `D(γ s) = (b^2 + c^2) exp(L s)` and `χ̃(γ s, L s) = χ_0 - s z` along any untruncated
trajectory `γ` on `[0, T]` (`0 < T`). -/
lemma ts_ode_invariants_on_Icc {b c T : ℝ} {z : ℂ} {γ : ℝ → ℂ}
    (hc : 0 < c) (_hT : 0 < T) (hγ0 : γ 0 = 0)
    (hS_ne : ∀ t ∈ Icc 0 T, tsS b c (γ t) ≠ 0)
    (hγ' : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt γ (-z * (tsD b c (γ t) / tsS b c (γ t))) (Icc 0 T) t) :
    let L : ℝ → ℂ := fun s ↦ ∫ τ in (0 : ℝ)..s, -((c : ℂ) * z) / tsS b c (γ τ)
    ∀ s ∈ Icc 0 T,
      tsD b c (γ s) = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp (L s) ∧
      tsChiLift b c (γ s) (L s) = tsSingulant₀ b c - (s : ℂ) * z := by
  intro L s hs
  have hγ_cont : ContinuousOn γ (Icc 0 T) := fun t ht ↦ (hγ' t ht).continuousWithinAt
  set gL : ℝ → ℂ := fun τ ↦ -((c : ℂ) * z) / tsS b c (γ τ)
  have hgL_cont : ContinuousOn gL (Icc 0 T) := by
    intro t ht
    have hSt : ContinuousWithinAt (fun τ ↦ tsS b c (γ τ)) (Icc 0 T) t := by
      dsimp only [tsS]
      exact continuousWithinAt_const.add
        ((continuousWithinAt_const.add (hγ_cont t ht)).pow 2)
    exact continuousWithinAt_const.div hSt (hS_ne t ht)
  have hL_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (gL t) (Icc 0 T) t := by
    intro t ht
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hint_sub : IntervalIntegrable gL volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact (hgL_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
    exact intervalIntegral.integral_hasDerivWithinAt_right hint_sub
      (hgL_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hgL_cont t ht)
  set Inv1 : ℝ → ℂ := fun t ↦ tsD b c (γ t) * Complex.exp (-L t)
  have hInv1_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Inv1 0 (Icc 0 T) t := by
    intro t ht
    have hd_D : HasDerivWithinAt (fun τ ↦ tsD b c (γ τ))
        ((c : ℂ) * (-z * (tsD b c (γ t) / tsS b c (γ t)))) (Icc 0 T) t := by
      change HasDerivWithinAt (fun τ ↦ (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + γ τ))
        ((c : ℂ) * (-z * (tsD b c (γ t) / tsS b c (γ t)))) (Icc 0 T) t
      have h1 := ((hγ' t ht).const_add (c : ℂ)).const_mul (c : ℂ)
      exact h1.const_add ((b : ℂ) ^ 2)
    have hd_exp : HasDerivWithinAt (fun τ ↦ Complex.exp (-L τ))
        (Complex.exp (-L t) * (-gL t)) (Icc 0 T) t := by
      have hneg := (hL_deriv t ht).neg
      exact ((Complex.hasDerivAt_exp (-L t)).comp_hasDerivWithinAt t hneg).congr_deriv (by ring)
    refine (hd_D.mul hd_exp).congr_deriv ?_
    dsimp only [gL]
    have hSne := hS_ne t ht
    field_simp [hSne]
    ring
  have hInv1_const : Inv1 s = Inv1 0 := by
    have hcont1 : ContinuousOn Inv1 (Icc 0 T) := fun t ht ↦ (hInv1_deriv t ht).continuousWithinAt
    refine constant_of_has_deriv_right_zero hcont1 (fun t ht ↦ ?_) s hs
    have hd_ico : HasDerivWithinAt Inv1 0 (Ico t T) t :=
      (hInv1_deriv t ⟨ht.1, ht.2.le⟩).mono (fun x hx ↦ ⟨ht.1.trans hx.1, hx.2.le⟩)
    exact hd_ico.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun x hx ↦ ⟨hx.2, hx.1⟩⟩)
  have hL0 : L 0 = 0 := by simp [L]
  have hInv1_0 : Inv1 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by
    simp only [Inv1, hγ0, hL0, neg_zero, Complex.exp_zero, mul_one, tsD]
    push_cast; ring
  have hD_eq : tsD b c (γ s) = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp (L s) := by
    have h1 : tsD b c (γ s) * Complex.exp (-L s) = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) :=
      hInv1_const.trans hInv1_0
    calc
      tsD b c (γ s) = (tsD b c (γ s) * Complex.exp (-L s)) * Complex.exp (L s) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp (L s) := by rw [h1]
  set Inv2 : ℝ → ℂ := fun t ↦ tsChiLift b c (γ t) (L t) + (t : ℂ) * z
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hInv2_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Inv2 0 (Icc 0 T) t := by
    intro t ht
    set vγ : ℂ := -z * (tsD b c (γ t) / tsS b c (γ t))
    have hd_poly : HasDerivWithinAt
        (fun τ ↦ (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + γ τ) ^ 2 -
          (b : ℂ) ^ 2 * ((c : ℂ) + 2 * γ τ)) / (2 * (c : ℂ) ^ 2))
        (((c : ℂ) * (2 * ((c : ℂ) + γ t) * vγ) - (b : ℂ) ^ 2 * (2 * vγ)) /
          (2 * (c : ℂ) ^ 2)) (Icc 0 T) t := by
      have hcx := (hγ' t ht).const_add (c : ℂ)
      have hsq := (hcx.pow 2).const_mul (c : ℂ)
      have hlin := (((hγ' t ht).const_mul 2).const_add (c : ℂ)).const_mul ((b : ℂ) ^ 2)
      have hnum := (hsq.const_add (2 * Complex.I * (b : ℂ) ^ 3)).sub hlin
      exact (hnum.div_const (2 * (c : ℂ) ^ 2)).congr_deriv (by ring)
    have hd_Lpart : HasDerivWithinAt
        (fun τ ↦ (tsLambdaPer b c : ℂ) *
          (L τ + Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))))
        ((tsLambdaPer b c : ℂ) * gL t) (Icc 0 T) t :=
      ((hL_deriv t ht).add_const _).const_mul _
    have hd_tz : HasDerivWithinAt (fun τ : ℝ ↦ (τ : ℂ) * z) z (Icc 0 T) t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := t)).hasDerivWithinAt (s := Icc 0 T)
      exact (h.mul_const z).congr_deriv (by simp [Complex.ofRealCLM_apply])
    refine ((hd_poly.add hd_Lpart).add hd_tz).congr_deriv ?_
    have hSne := hS_ne t ht
    dsimp only [vγ, gL, tsLambdaPer, tsD, tsS] at hSne ⊢
    push_cast
    field_simp [hc_c, hSne]
    ring
  have hInv2_const : Inv2 s = Inv2 0 := by
    have hcont2 : ContinuousOn Inv2 (Icc 0 T) := fun t ht ↦ (hInv2_deriv t ht).continuousWithinAt
    refine constant_of_has_deriv_right_zero hcont2 (fun t ht ↦ ?_) s hs
    have hd_ico : HasDerivWithinAt Inv2 0 (Ico t T) t :=
      (hInv2_deriv t ⟨ht.1, ht.2.le⟩).mono (fun x hx ↦ ⟨ht.1.trans hx.1, hx.2.le⟩)
    exact hd_ico.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun x hx ↦ ⟨hx.2, hx.1⟩⟩)
  have hInv2_0 : Inv2 0 = tsSingulant₀ b c := by
    simp [Inv2, hγ0, hL0, tsChiLift_zero]
  refine ⟨hD_eq, ?_⟩
  have h2 := hInv2_const.trans hInv2_0
  dsimp only [Inv2] at h2
  linear_combination h2

/-- Existence and uniqueness of the untruncated radial trajectory `γ : ℝ → ℂ` on `Icc 0 1` for
every `z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)`. -/
theorem exists_unique_tsGamma {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) :
    ∃ γ : ℝ → ℂ, γ 0 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, tsS b c (γ s) ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt γ (-z * (tsD b c (γ s) / tsS b c (γ s))) (Icc 0 1) s) ∧
      (∀ γ₂ : ℝ → ℂ, γ₂ 0 = 0 → (∀ s ∈ Icc (0 : ℝ) 1, tsS b c (γ₂ s) ≠ 0) →
        (∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt γ₂ (-z * (tsD b c (γ₂ s) / tsS b c (γ₂ s))) (Icc 0 1) s) →
        EqOn γ γ₂ (Icc 0 1)) := by
  have hχ_ne : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hop := isOpen_pacManDomain hχ_ne (tsPacManDelta b c)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hop z hz
  have hz_ball : ‖z‖ < ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c) := by
    have hz' := hz
    rw [pacManDomain_def] at hz'
    exact mem_ball_zero_iff.mp hz'.1
  set d₀ : ℝ := min ((3 / 8) * ‖tsSingulant₀ b c‖) (η / 4)
  have hd₀_pos : 0 < d₀ :=
    lt_min (mul_pos (by norm_num) (norm_pos_iff.mpr hχ_ne)) (by linarith)
  set ρ : ℝ := tsBranchExclRadius b c d₀
  have hρ_pos : 0 < ρ := tsBranchExclRadius_pos hb hc hd₀_pos
  set r : ℝ := min (ρ / 2) (Real.sqrt (b ^ 2 + c ^ 2) / 2)
  have hr_pos : 0 < r :=
    lt_min (half_pos hρ_pos) (half_pos (Real.sqrt_pos.mpr (by positivity)))
  set L_bound : ℝ≥0 := ⟨‖z‖ * Real.sqrt (b ^ 2 + c ^ 2) / r, by positivity⟩
  set K_lip : ℝ≥0 := ⟨3 * ‖z‖ * Real.sqrt (b ^ 2 + c ^ 2) / r ^ 2, by positivity⟩
  have hpl : IsPicardLindelof (fun _ : ℝ ↦ tsTruncField b c z r)
      (tmin := 0) (tmax := 1) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (0 : ℂ) L_bound 0 L_bound K_lip := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _; exact (lipschitzWith_tsTruncField hr_pos z).lipschitzOnWith
    · intro _ _; exact continuousOn_const
    · intro _ _ x _; exact norm_tsTruncField_le hr_pos z x
    · simp
  obtain ⟨γ, hγ0, hγ_trunc⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγ_cont : ContinuousOn γ (Icc 0 1) := fun s hs ↦ (hγ_trunc s hs).continuousWithinAt
  have h_no_hit : ∀ s ∈ Icc (0 : ℝ) 1,
      r < ‖γ s - tsBranchPlus b c‖ ∧ r < ‖γ s - tsBranchMinus b c‖ := by
    by_contra hbad_ex
    set Bad : Set ℝ :=
      Icc 0 1 ∩ {s : ℝ | ‖γ s - tsBranchPlus b c‖ ≤ r ∨ ‖γ s - tsBranchMinus b c‖ ≤ r}
    have hBad_nonempty : Bad.Nonempty := by
      rcases not_forall.mp hbad_ex with ⟨s, hs⟩
      rcases not_imp.mp hs with ⟨hs_mem, hnot⟩
      refine ⟨s, hs_mem, ?_⟩
      by_contra hneither
      exact hnot ⟨lt_of_not_ge fun h1 ↦ hneither (Or.inl h1),
        lt_of_not_ge fun h2 ↦ hneither (Or.inr h2)⟩
    have hBad_closed : IsClosed Bad := by
      set g_ext : ℝ → ℂ := fun s ↦ γ (max 0 (min 1 s))
      have hg_cont : Continuous g_ext :=
        hγ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hBad_eq : Bad = Icc 0 1 ∩
          ({s : ℝ | ‖g_ext s - tsBranchPlus b c‖ ≤ r} ∪
            {s : ℝ | ‖g_ext s - tsBranchMinus b c‖ ≤ r}) := by
        ext s
        change (s ∈ Icc 0 1 ∧
            (‖γ s - tsBranchPlus b c‖ ≤ r ∨ ‖γ s - tsBranchMinus b c‖ ≤ r)) ↔
          s ∈ Icc 0 1 ∧
            (‖g_ext s - tsBranchPlus b c‖ ≤ r ∨ ‖g_ext s - tsBranchMinus b c‖ ≤ r)
        constructor
        · rintro ⟨hs, hor⟩
          have hgs : g_ext s = γ s := by
            dsimp only [g_ext]; rw [min_eq_right hs.2, max_eq_right hs.1]
          rw [hgs]; exact ⟨hs, hor⟩
        · rintro ⟨hs, hor⟩
          have hgs : g_ext s = γ s := by
            dsimp only [g_ext]; rw [min_eq_right hs.2, max_eq_right hs.1]
          rw [hgs] at hor; exact ⟨hs, hor⟩
      rw [hBad_eq]
      exact isClosed_Icc.inter
        ((isClosed_le (continuous_norm.comp (hg_cont.sub continuous_const)) continuous_const).union
          (isClosed_le (continuous_norm.comp (hg_cont.sub continuous_const)) continuous_const))
    have hBad_bdd : BddBelow Bad := ⟨0, fun s hs ↦ hs.1.1⟩
    set s₁ : ℝ := sInf Bad
    have hs₁_mem : s₁ ∈ Bad := hBad_closed.csInf_mem hBad_nonempty hBad_bdd
    have h0_not_Bad : (0 : ℝ) ∉ Bad := by
      intro h0m
      have h0p : ‖(0 : ℂ) - tsBranchPlus b c‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
        rw [zero_sub, norm_neg]
        have heq : tsBranchPlus b c = ((-c : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := by
          dsimp only [tsBranchPlus]; push_cast; ring
        rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
      have h0m' : ‖(0 : ℂ) - tsBranchMinus b c‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
        rw [zero_sub, norm_neg]
        have heq : tsBranchMinus b c = ((-c : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
          dsimp only [tsBranchMinus]; push_cast; ring
        rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
      have hr_lt : r < Real.sqrt (b ^ 2 + c ^ 2) := by
        have hle : r ≤ Real.sqrt (b ^ 2 + c ^ 2) / 2 := min_le_right _ _
        have hpos : 0 < Real.sqrt (b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
        linarith
      rcases h0m.2 with hle | hle <;> rw [hγ0] at hle <;> linarith
    have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_mem.1.1 (fun h0 ↦ h0_not_Bad (h0 ▸ hs₁_mem))
    have h_on_Icc : ∀ t ∈ Icc 0 s₁,
        r ≤ ‖γ t - tsBranchPlus b c‖ ∧ r ≤ ‖γ t - tsBranchMinus b c‖ := by
      intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt_s1 | rfl
      · have ht_not : t ∉ Bad := fun hm ↦ not_lt_of_ge (csInf_le hBad_bdd hm) hlt_s1
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, hlt_s1.le.trans hs₁_mem.1.2⟩
        have hnot_or : ¬ (‖γ t - tsBranchPlus b c‖ ≤ r ∨ ‖γ t - tsBranchMinus b c‖ ≤ r) :=
          fun hor ↦ ht_not ⟨ht_Icc, hor⟩
        exact ⟨(lt_of_not_ge fun h1 ↦ hnot_or (Or.inl h1)).le,
          (lt_of_not_ge fun h2 ↦ hnot_or (Or.inr h2)).le⟩
      · have hne_Ico : (𝓝[Ico 0 s₁] s₁).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs₁_pos.ne]
          exact ⟨hs₁_pos.le, le_rfl⟩
        have hsub_Ico : Ico 0 s₁ ⊆ Icc 0 1 := fun x hx ↦ ⟨hx.1, hx.2.le.trans hs₁_mem.1.2⟩
        have hlim1 : Tendsto (fun t ↦ ‖γ t - tsBranchPlus b c‖) (𝓝[Ico 0 s₁] s₁)
            (𝓝 ‖γ s₁ - tsBranchPlus b c‖) :=
          continuous_norm.continuousAt.tendsto.comp
            (((hγ_cont s₁ hs₁_mem.1).mono hsub_Ico).sub continuousWithinAt_const)
        have hlim2 : Tendsto (fun t ↦ ‖γ t - tsBranchMinus b c‖) (𝓝[Ico 0 s₁] s₁)
            (𝓝 ‖γ s₁ - tsBranchMinus b c‖) :=
          continuous_norm.continuousAt.tendsto.comp
            (((hγ_cont s₁ hs₁_mem.1).mono hsub_Ico).sub continuousWithinAt_const)
        have hev1 : ∀ᶠ t in 𝓝[Ico 0 s₁] s₁, r ≤ ‖γ t - tsBranchPlus b c‖ := by
          filter_upwards [self_mem_nhdsWithin] with t ht_ico
          have ht_not : t ∉ Bad := fun hm ↦ not_lt_of_ge (csInf_le hBad_bdd hm) ht_ico.2
          exact le_of_not_gt fun hlt' ↦ ht_not ⟨hsub_Ico ht_ico, Or.inl hlt'.le⟩
        have hev2 : ∀ᶠ t in 𝓝[Ico 0 s₁] s₁, r ≤ ‖γ t - tsBranchMinus b c‖ := by
          filter_upwards [self_mem_nhdsWithin] with t ht_ico
          have ht_not : t ∉ Bad := fun hm ↦ not_lt_of_ge (csInf_le hBad_bdd hm) ht_ico.2
          exact le_of_not_gt fun hlt' ↦ ht_not ⟨hsub_Ico ht_ico, Or.inr hlt'.le⟩
        exact ⟨ge_of_tendsto hlim1 hev1, ge_of_tendsto hlim2 hev2⟩
    have hS_ne_s1 : ∀ t ∈ Icc 0 s₁, tsS b c (γ t) ≠ 0 := by
      intro t ht hS0
      rcases (tsS_eq_zero_iff b c (γ t)).mp hS0 with hp | hm
      · have := (h_on_Icc t ht).1; rw [hp, sub_self, norm_zero] at this; linarith
      · have := (h_on_Icc t ht).2; rw [hm, sub_self, norm_zero] at this; linarith
    have hγ'_s1 : ∀ t ∈ Icc 0 s₁,
        HasDerivWithinAt γ (-z * (tsD b c (γ t) / tsS b c (γ t))) (Icc 0 s₁) t := by
      intro t ht
      have hd := (hγ_trunc t ⟨ht.1, ht.2.trans hs₁_mem.1.2⟩).mono
        (Icc_subset_Icc_right hs₁_mem.1.2)
      rwa [tsTruncField_eq_exact hr_pos (h_on_Icc t ht).1 (h_on_Icc t ht).2] at hd
    obtain ⟨hD_s1, hchi_s1⟩ := ts_ode_invariants_on_Icc hc hs₁_pos hγ0 hS_ne_s1 hγ'_s1
      s₁ ⟨hs₁_pos.le, le_rfl⟩
    obtain ⟨hsep_p, hsep_m⟩ := pacMan_ball_segment_sep (tsPacManDelta_le_eighth b c) hη
      hball (Metric.mem_ball_self (half_pos hη)) hs₁_pos.le hs₁_mem.1.2
    obtain ⟨hge_p, hge_m⟩ := ts_invariant_branch_dist_ge hb hc hd₀_pos hs₁_pos.le hs₁_mem.1.2
      hz_ball hsep_p hsep_m hD_s1 hchi_s1
    have hr_lt_ρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos)
    rcases hs₁_mem.2 with hle | hle <;> linarith
  have hS_ne : ∀ s ∈ Icc (0 : ℝ) 1, tsS b c (γ s) ≠ 0 := by
    intro s hs hS0
    rcases (tsS_eq_zero_iff b c (γ s)).mp hS0 with hp | hm
    · have := (h_no_hit s hs).1; rw [hp, sub_self, norm_zero] at this; linarith
    · have := (h_no_hit s hs).2; rw [hm, sub_self, norm_zero] at this; linarith
  have hγ_exact : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (-z * (tsD b c (γ s) / tsS b c (γ s))) (Icc 0 1) s := by
    intro s hs
    have hd := hγ_trunc s hs
    rwa [tsTruncField_eq_exact hr_pos (h_no_hit s hs).1.le (h_no_hit s hs).2.le] at hd
  refine ⟨γ, hγ0, hS_ne, hγ_exact, ?_⟩
  intro γ₂ hγ₂0 hS₂_ne hγ₂_exact
  have hγ₂_cont : ContinuousOn γ₂ (Icc 0 1) := fun s hs ↦ (hγ₂_exact s hs).continuousWithinAt
  have hinv₂ := ts_ode_invariants_on_Icc hc zero_lt_one hγ₂0 hS₂_ne hγ₂_exact
  have hγ₂_trunc : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt γ₂ (tsTruncField b c z r (γ₂ s)) (Ici s) s := by
    intro s hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    obtain ⟨hsep_p, hsep_m⟩ := pacMan_ball_segment_sep (tsPacManDelta_le_eighth b c) hη
      hball (Metric.mem_ball_self (half_pos hη)) hs.1 hs.2.le
    obtain ⟨hD₂, hchi₂⟩ := hinv₂ s hs_icc
    obtain ⟨hge_p, hge_m⟩ := ts_invariant_branch_dist_ge hb hc hd₀_pos hs.1 hs.2.le
      hz_ball hsep_p hsep_m hD₂ hchi₂
    have hr_le : r ≤ ρ := (min_le_left _ _).trans (half_le_self hρ_pos.le)
    have hd_ico : HasDerivWithinAt γ₂ (-z * (tsD b c (γ₂ s) / tsS b c (γ₂ s))) (Ico s 1) s :=
      (hγ₂_exact s hs_icc).mono (fun x hx ↦ ⟨hs.1.trans hx.1, hx.2.le⟩)
    have hnhds : Ico s 1 ∈ 𝓝[Ici s] s :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, hs.2, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    have hd_ici := hd_ico.mono_of_mem_nhdsWithin hnhds
    rwa [← tsTruncField_eq_exact hr_pos (hr_le.trans hge_p) (hr_le.trans hge_m)] at hd_ici
  have hγ₁_trunc : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt γ (tsTruncField b c z r (γ s)) (Ici s) s := by
    intro s hs
    have hd_ico : HasDerivWithinAt γ (tsTruncField b c z r (γ s)) (Ico s 1) s :=
      (hγ_trunc s ⟨hs.1, hs.2.le⟩).mono (fun x hx ↦ ⟨hs.1.trans hx.1, hx.2.le⟩)
    have hnhds : Ico s 1 ∈ 𝓝[Ici s] s :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, hs.2, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    exact hd_ico.mono_of_mem_nhdsWithin hnhds
  exact ODE_solution_unique (fun _ ↦ lipschitzWith_tsTruncField hr_pos z)
    hγ_cont hγ₁_trunc hγ₂_cont hγ₂_trunc (hγ0.trans hγ₂0.symm)

/-- Canonical radial trajectory `γ_z : [0, 1] → ℂ` for `z ∈ pacManDomain`. -/
def tsGamma (b c : ℝ) (z : ℂ) : ℝ → ℂ :=
  @dite _ (0 < b ∧ 0 < c ∧ z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c))
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_unique_tsGamma h.1 h.2.1 h.2.2))
    (fun _ ↦ 0)

/-- Single-valued holomorphic inverse singulant map `X(z) = γ_z(1)` on
`pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)`. -/
def tsInvSingulant (b c : ℝ) (z : ℂ) : ℂ :=
  tsGamma b c z 1

/-- Logarithmic lift `L(z) = ∫₀¹ -c z / S(γ_z(τ)) dτ` on `pacManDomain`. -/
def tsLogLift (b c : ℝ) (z : ℂ) : ℂ :=
  ∫ τ in (0 : ℝ)..1, -((c : ℂ) * z) / tsS b c (tsGamma b c z τ)

theorem tsInvSingulant_def (b c : ℝ) (z : ℂ) :
    tsInvSingulant b c z = tsGamma b c z 1 := by rw [tsInvSingulant]

theorem tsLogLift_def (b c : ℝ) (z : ℂ) :
    tsLogLift b c z = ∫ τ in (0 : ℝ)..1, -((c : ℂ) * z) / tsS b c (tsGamma b c z τ) := by
  rw [tsLogLift]

theorem tsGamma_spec {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) :
    tsGamma b c z 0 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, tsS b c (tsGamma b c z s) ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (tsGamma b c z)
          (-z * (tsD b c (tsGamma b c z s) / tsS b c (tsGamma b c z s))) (Icc 0 1) s) := by
  have hcond : 0 < b ∧ 0 < c ∧ z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
    ⟨hb, hc, hz⟩
  have hspec := Classical.choose_spec (exists_unique_tsGamma hb hc hz)
  have heq : tsGamma b c z = Classical.choose (exists_unique_tsGamma hb hc hz) := by
    rw [tsGamma]; simp only [hcond, and_self, ↓reduceDIte]
  rw [heq]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩

theorem tsInvSingulant_invariants {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) :
    tsS b c (tsInvSingulant b c z) ≠ 0 ∧
      tsD b c (tsInvSingulant b c z) =
        ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp (tsLogLift b c z) ∧
      tsChiLift b c (tsInvSingulant b c z) (tsLogLift b c z) = tsSingulant₀ b c - z := by
  obtain ⟨h0, hSne, hderiv⟩ := tsGamma_spec hb hc hz
  obtain ⟨hD, hchi⟩ := ts_ode_invariants_on_Icc hc zero_lt_one h0 hSne hderiv 1
    ⟨zero_le_one, le_rfl⟩
  simp only [Complex.ofReal_one, one_mul] at hchi
  exact ⟨hSne 1 ⟨zero_le_one, le_rfl⟩, hD, hchi⟩

@[simp]
theorem tsInvSingulant_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    tsInvSingulant b c 0 = 0 := by
  have h0_mem : (0 : ℂ) ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
    zero_mem_pacManDomain (tsSingulant₀_ne_zero hb.ne' hc) (tsPacManDelta_pos hb hc).le
  have hcond : 0 < b ∧ 0 < c ∧
      (0 : ℂ) ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) := ⟨hb, hc, h0_mem⟩
  have hspec := Classical.choose_spec (exists_unique_tsGamma hb hc h0_mem)
  have hS0 : tsS b c 0 ≠ 0 := by
    dsimp only [tsS]
    have heq : (b : ℂ) ^ 2 + ((c : ℂ) + 0) ^ 2 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < b ^ 2 + c ^ 2).ne'
  have hconst_eq := hspec.2.2.2 (fun _ ↦ 0) rfl (fun _ _ ↦ hS0) (fun s _ ↦ by
    simpa using hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (0 : ℂ))
  have heq : tsGamma b c 0 = Classical.choose (exists_unique_tsGamma hb hc h0_mem) := by
    rw [tsGamma]; simp only [hcond, and_self, ↓reduceDIte]
  rw [tsInvSingulant, heq]
  exact hconst_eq ⟨zero_le_one, le_rfl⟩

/-- Complex conjugation symmetry `X(\bar{z}) = \overline{X(z)}` on `pacManDomain`. -/
theorem tsInvSingulant_conj {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) :
    tsInvSingulant b c (starRingEnd ℂ z) = starRingEnd ℂ (tsInvSingulant b c z) := by
  have hz_conj : starRingEnd ℂ z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
    conj_mem_pacManDomain hz
  obtain ⟨h0, hSne, hderiv⟩ := tsGamma_spec hb hc hz
  set γ_c : ℝ → ℂ := fun s ↦ starRingEnd ℂ (tsGamma b c z s)
  have hγ_c0 : γ_c 0 = 0 := by simp [γ_c, h0]
  have hSc_ne : ∀ s ∈ Icc (0 : ℝ) 1, tsS b c (γ_c s) ≠ 0 := by
    intro s hs
    have heq : tsS b c (γ_c s) = starRingEnd ℂ (tsS b c (tsGamma b c z s)) := by
      simp [γ_c, tsS]
    rw [heq]
    exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr (hSne s hs)
  have hγ_c_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ_c
        (-starRingEnd ℂ z * (tsD b c (γ_c s) / tsS b c (γ_c s))) (Icc 0 1) s := by
    intro s hs
    have hd := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs)
    refine hd.congr_deriv ?_
    simp [γ_c, tsD, tsS]
  have hcond : 0 < b ∧ 0 < c ∧
      starRingEnd ℂ z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) := ⟨hb, hc, hz_conj⟩
  have hspec := Classical.choose_spec (exists_unique_tsGamma hb hc hz_conj)
  have heq := hspec.2.2.2 γ_c hγ_c0 hSc_ne hγ_c_deriv ⟨zero_le_one, le_rfl⟩
  have hg_eq : tsGamma b c (starRingEnd ℂ z) =
      Classical.choose (exists_unique_tsGamma hb hc hz_conj) := by
    rw [tsGamma]; simp only [hcond, and_self, ↓reduceDIte]
  rw [tsInvSingulant, hg_eq]
  exact heq

end Papers.arxiv_2509_14763
