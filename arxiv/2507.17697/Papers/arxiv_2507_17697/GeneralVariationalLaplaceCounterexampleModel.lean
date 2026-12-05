module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Parametric Density Model for the General Variational Laplace Counterexample

This module constructs the piecewise `C^3` building blocks (`bump4`, `ceBump`, `smoothstep3`,
`cutoffChi`), the globally normalized parametric probability density family `qY` and `pJoint` on
`ℝ × ℝ`, the induced probability measures `ceModel θ`, the true law `P0_single` at `θ₀ = 0`, its
`n`-fold i.i.d. product `P0_prod n`, and the infinite product space `P0_inf` with measure-preserving
coordinate projections, used in `GeneralVariationalLaplaceCounterexample` to refute Part 2 of
Theorem `varlaptheorem` in Janis Keck, *Frequentist Asymptotics of Variational Laplace*
(`arXiv:2507.17697`).

## Main declarations

* `Papers.arxiv_2507_17697.bump4`, `Papers.arxiv_2507_17697.ceBump`,
  `Papers.arxiv_2507_17697.smoothstep3`, `Papers.arxiv_2507_17697.cutoffChi`: explicit `C^3`
  normalized bump on `(1, 2)`, zero-mean antisymmetric bump on `(1, 3)`, smooth step on `(0, 1)`,
  and symmetric `C^3` cutoff equal to `1` on `[-1/20000, 1/20000]` and `0` outside
  `(-1/10000, 1/10000)`.
* `Papers.arxiv_2507_17697.qY`, `Papers.arxiv_2507_17697.pJoint`,
  `Papers.arxiv_2507_17697.ceModel`: genuine `C^3` probability density family on `ℝ × ℝ` with
  `∫ pJoint θ = 1` for all `θ ∈ ℝ`, `ceModel 0 = P0_single`, and identifiability `ceModel θ ≠
  P0_single` for `θ ≠ 0`.
* `Papers.arxiv_2507_17697.P0_single`, `Papers.arxiv_2507_17697.P0_prod`,
  `Papers.arxiv_2507_17697.P0_inf`: true data-generating laws and measure-preserving projections.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_17697

/-! ### 1. Piecewise `C^3` Building Blocks: `bump4`, `ceBump`, `smoothstep3`, `cutoffChi` -/

private noncomputable def glueLe (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ a then f x else g x

private lemma continuous_glueLe {a : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f a = g a) : Continuous (glueLe a f g) :=
  hf.if_le hg continuous_id continuous_const fun _ hx ↦ hx ▸ hfg

private lemma hasDerivAt_glueLe {a : ℝ} {f g f' g' : ℝ → ℝ} (hfg : f a = g a) (hfg' : f' a = g' a)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x) (x : ℝ) :
    HasDerivAt (glueLe a f g) (glueLe a f' g' x) x := by
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · have hev : glueLe a f g =ᶠ[𝓝 x] f := by
      filter_upwards [Iio_mem_nhds hlt] with y hy using ite_eq_left (le_of_lt hy)
    simpa only [glueLe, ite_eq_left hlt.le] using (hf x).congr_of_eventuallyEq hev
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
    have hL : HasDerivWithinAt (glueLe x f g) (glueLe x f' g' x) (Iic x) x :=
      (by simpa only [glueLe, le_refl, ↓reduceIte] using (hf x).hasDerivWithinAt :
        HasDerivWithinAt f (glueLe x f' g' x) (Iic x) x).congr
        (fun y hy ↦ ite_eq_left hy) (ite_eq_left le_rfl)
    have hR : HasDerivWithinAt (glueLe x f g) (glueLe x f' g' x) (Ici x) x := by
      refine (by simpa only [glueLe, le_refl, ↓reduceIte, hfg'] using (hg x).hasDerivWithinAt :
        HasDerivWithinAt g (glueLe x f' g' x) (Ici x) x).congr (fun y hy ↦ ?_)
        (by simp [glueLe, hfg])
      rcases eq_or_lt_of_le hy with rfl | hlt
      · simp [glueLe, hfg]
      · exact ite_eq_right (not_le.mpr hlt)
    exact hL.union hR
  · have hev : glueLe a f g =ᶠ[𝓝 x] g := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy using ite_eq_right (not_le.mpr hy)
    simpa only [glueLe, ite_eq_right (not_le.mpr hgt)] using (hg x).congr_of_eventuallyEq hev

private lemma ite_Ioo_eq_glueLe {a b : ℝ} {g : ℝ → ℝ} (hb : g b = 0) :
    (fun x ↦ if x ∈ Set.Ioo a b then g x else 0) =
      glueLe a (fun _ ↦ 0) (glueLe b g (fun _ ↦ 0)) := by
  ext x; simp only [glueLe, Set.mem_Ioo]
  rcases le_or_gt x a with h1 | h1
  · rw [ite_eq_right (fun h ↦ not_lt_of_ge h1 h.1), ite_eq_left h1]
  · rw [ite_eq_right (not_le.mpr h1)]
    rcases lt_or_ge x b with h2 | h2
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2.le]
    · rw [ite_eq_right (fun h ↦ not_lt_of_ge h2 h.2)]
      rcases eq_or_lt_of_le h2 with rfl | hgt
      · rw [ite_eq_left le_rfl, hb]
      · rw [ite_eq_right (not_le.mpr hgt)]

private lemma continuous_ite_Ioo {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (ha : g a = 0) (hb : g b = 0) (hg : Continuous g) :
    Continuous (fun x ↦ if x ∈ Set.Ioo a b then g x else 0) := by
  rw [ite_Ioo_eq_glueLe hb]
  exact continuous_glueLe continuous_const (continuous_glueLe hg continuous_const hb)
    (by simp [glueLe, hab.le, ha])

private lemma hasDerivAt_ite_Ioo {a b : ℝ} {g g' : ℝ → ℝ} (hab : a < b)
    (ha : g a = 0) (hb : g b = 0) (ha' : g' a = 0) (hb' : g' b = 0)
    (hg : ∀ x, HasDerivAt g (g' x) x) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ∈ Set.Ioo a b then g t else 0)
      (if x ∈ Set.Ioo a b then g' x else 0) x := by
  have hR := hasDerivAt_glueLe (a := b) (f := g) (g := fun _ ↦ 0) hb hb' hg
    (fun t ↦ hasDerivAt_const t 0)
  have hL := hasDerivAt_glueLe (a := a) (f := fun _ ↦ 0) (g := glueLe b g (fun _ ↦ 0))
    (by simp [glueLe, hab.le, ha]) (by simp [glueLe, hab.le, ha'])
    (fun t ↦ hasDerivAt_const t 0) hR x
  rw [ite_Ioo_eq_glueLe hb, congrFun (ite_Ioo_eq_glueLe hb') x]; exact hL

private lemma contDiff_three_of_hasDerivAt {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : ∀ x, HasDerivAt f (f₁ x) x) (hf₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₃ : ∀ x, HasDerivAt f₂ (f₃ x) x) (hc₃ : Continuous f₃) : ContDiff ℝ 3 f := by
  have hc₂ : ContDiff ℝ (1 : ℕ) f₂ := (contDiff_succ_iff_deriv (n := 0)).mpr
    ⟨fun x ↦ (hf₃ x).differentiableAt, by simp,
      (funext fun x ↦ (hf₃ x).deriv) ▸ contDiff_zero.mpr hc₃⟩
  have hc₁ : ContDiff ℝ (2 : ℕ) f₁ := (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun x ↦ (hf₂ x).differentiableAt, by simp, (funext fun x ↦ (hf₂ x).deriv) ▸ hc₂⟩
  exact (contDiff_succ_iff_deriv (n := 2)).mpr
    ⟨fun x ↦ (hf₁ x).differentiableAt, by simp, (funext fun x ↦ (hf₁ x).deriv) ▸ hc₁⟩

private lemma contDiff_three_ite_Ioo {a b : ℝ} {g₀ g₁ g₂ g₃ : ℝ → ℝ} (hab : a < b)
    (ha₀ : g₀ a = 0) (hb₀ : g₀ b = 0) (ha₁ : g₁ a = 0) (hb₁ : g₁ b = 0)
    (ha₂ : g₂ a = 0) (hb₂ : g₂ b = 0) (ha₃ : g₃ a = 0) (hb₃ : g₃ b = 0)
    (hd₀ : ∀ x, HasDerivAt g₀ (g₁ x) x) (hd₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (hd₂ : ∀ x, HasDerivAt g₂ (g₃ x) x) (hc₃ : Continuous g₃) :
    ContDiff ℝ 3 (fun x ↦ if x ∈ Set.Ioo a b then g₀ x else 0) :=
  contDiff_three_of_hasDerivAt (hasDerivAt_ite_Ioo hab ha₀ hb₀ ha₁ hb₁ hd₀)
    (hasDerivAt_ite_Ioo hab ha₁ hb₁ ha₂ hb₂ hd₁)
    (hasDerivAt_ite_Ioo hab ha₂ hb₂ ha₃ hb₃ hd₂) (continuous_ite_Ioo hab ha₃ hb₃ hc₃)

/-- Normalized `C^3` bump function supported on `[1, 2]`, equal to
`630 * ((u - 1) * (2 - u)) ^ 4` on `(1, 2)` and `0` elsewhere. -/
noncomputable def bump4 (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo 1 2 then 630 * ((u - 1) * (2 - u)) ^ 4 else 0

/-- Unfolding lemma for `bump4`. -/
theorem bump4_def (u : ℝ) :
    bump4 u = if u ∈ Set.Ioo 1 2 then 630 * ((u - 1) * (2 - u)) ^ 4 else 0 := by rfl

/-- `bump4 u = 0` outside `(1, 2)`. -/
@[simp]
theorem bump4_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo 1 2) : bump4 u = 0 :=
  ite_eq_right hu

/-- Formula for `bump4 u` on `(1, 2)`. -/
theorem bump4_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 1 2) :
    bump4 u = 630 * ((u - 1) * (2 - u)) ^ 4 :=
  ite_eq_left hu

/-- `bump4 u` is everywhere nonnegative. -/
theorem bump4_nonneg (u : ℝ) : 0 ≤ bump4 u := by
  by_cases hu : u ∈ Set.Ioo 1 2
  · rw [bump4_of_mem_Ioo hu]; positivity
  · rw [bump4_of_notMem_Ioo hu]

/-- Global upper bound `bump4 u ≤ 3`. -/
theorem bump4_le_three (u : ℝ) : bump4 u ≤ 3 := by
  by_cases hu : u ∈ Set.Ioo 1 2
  · rw [bump4_of_mem_Ioo hu]
    have hprod : (u - 1) * (2 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 3 / 2)]
    have hnn : 0 ≤ (u - 1) * (2 - u) := mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])
    have hpow : ((u - 1) * (2 - u)) ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hnn hprod 4
    linarith
  · rw [bump4_of_notMem_Ioo hu]; norm_num

private def polyBump0 (u : ℝ) : ℝ := 630 * ((u - 1) * (2 - u)) ^ 4
private def polyBump1 (u : ℝ) : ℝ := 2520 * ((u - 1) * (2 - u)) ^ 3 * (3 - 2 * u)
private def polyBump2 (u : ℝ) : ℝ :=
  2520 * (3 * ((u - 1) * (2 - u)) ^ 2 * (3 - 2 * u) ^ 2 - 2 * ((u - 1) * (2 - u)) ^ 3)
private def polyBump3 (u : ℝ) : ℝ :=
  2520 * (6 * ((u - 1) * (2 - u)) * (3 - 2 * u) ^ 3 -
    18 * ((u - 1) * (2 - u)) ^ 2 * (3 - 2 * u))

private lemma hasDerivAt_bumpQuad (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x - 1) * (2 - x)) (3 - 2 * u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 u := (hasDerivAt_id' u).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) u :=
    ((hasDerivAt_const u 2).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma hasDerivAt_polyBump0 (u : ℝ) : HasDerivAt polyBump0 (polyBump1 u) u := by
  unfold polyBump0 polyBump1
  exact (((hasDerivAt_bumpQuad u).pow 4).const_mul 630).congr_deriv (by ring)

private lemma hasDerivAt_polyBump1 (u : ℝ) : HasDerivAt polyBump1 (polyBump2 u) u := by
  have hl : HasDerivAt (fun x : ℝ ↦ 3 - 2 * x) (-2) u :=
    ((hasDerivAt_const u 3).fun_sub ((hasDerivAt_id' u).const_mul 2)).congr_deriv (by ring)
  have hd := (((hasDerivAt_bumpQuad u).pow 3).const_mul 2520).mul hl
  rw [show ((fun x : ℝ ↦ 2520 * ((fun x : ℝ ↦ (x - 1) * (2 - x)) ^ 3) x) *
      fun x : ℝ ↦ 3 - 2 * x) = polyBump1 from funext fun x ↦ by simp [polyBump1]] at hd
  refine hd.congr_deriv ?_; simp only [Pi.pow_apply, polyBump2]; ring

private lemma hasDerivAt_polyBump2 (u : ℝ) : HasDerivAt polyBump2 (polyBump3 u) u := by
  have hs := hasDerivAt_bumpQuad u
  have hl : HasDerivAt (fun x : ℝ ↦ 3 - 2 * x) (-2) u :=
    ((hasDerivAt_const u 3).fun_sub ((hasDerivAt_id' u).const_mul 2)).congr_deriv (by ring)
  have hd := ((((hs.pow 2).const_mul 3).mul (hl.pow 2)).fun_sub
    ((hs.pow 3).const_mul 2)).const_mul 2520
  rw [show (fun y : ℝ ↦ 2520 * (((fun y : ℝ ↦ 3 * ((fun x : ℝ ↦ (x - 1) * (2 - x)) ^ 2) y) *
      (fun x : ℝ ↦ 3 - 2 * x) ^ 2) y -
      2 * ((fun x : ℝ ↦ (x - 1) * (2 - x)) ^ 3) y)) = polyBump2 from
    funext fun x ↦ by simp [polyBump2]] at hd
  refine hd.congr_deriv ?_; simp only [Pi.pow_apply, polyBump3]; ring

private lemma hasDerivAt_bump4_explicit (u : ℝ) :
    HasDerivAt bump4 (if u ∈ Set.Ioo 1 2 then polyBump1 u else 0) u := by
  rw [funext bump4_def]
  exact hasDerivAt_ite_Ioo (by norm_num) (by norm_num [polyBump0]) (by norm_num [polyBump0])
    (by norm_num [polyBump1]) (by norm_num [polyBump1]) hasDerivAt_polyBump0 u

private lemma deriv_bump4_eq (u : ℝ) :
    deriv bump4 u = if u ∈ Set.Ioo 1 2 then polyBump1 u else 0 :=
  (hasDerivAt_bump4_explicit u).deriv

private lemma hasDerivAt_deriv_bump4_explicit (u : ℝ) :
    HasDerivAt (deriv bump4) (if u ∈ Set.Ioo 1 2 then polyBump2 u else 0) u := by
  rw [funext deriv_bump4_eq]
  exact hasDerivAt_ite_Ioo (by norm_num) (by norm_num [polyBump1]) (by norm_num [polyBump1])
    (by norm_num [polyBump2]) (by norm_num [polyBump2]) hasDerivAt_polyBump1 u

/-- `bump4` is `C^3` on `ℝ`. -/
theorem contDiff_bump4 : ContDiff ℝ 3 bump4 := by
  rw [funext bump4_def]
  exact contDiff_three_ite_Ioo (by norm_num) (by norm_num [polyBump0]) (by norm_num [polyBump0])
    (by norm_num [polyBump1]) (by norm_num [polyBump1]) (by norm_num [polyBump2])
    (by norm_num [polyBump2]) (by norm_num [polyBump3]) (by norm_num [polyBump3])
    hasDerivAt_polyBump0 hasDerivAt_polyBump1 hasDerivAt_polyBump2 (by unfold polyBump3; fun_prop)

/-- `deriv bump4 u = 0` outside `(1, 2)`. -/
@[simp]
theorem deriv_bump4_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo 1 2) : deriv bump4 u = 0 := by
  rw [deriv_bump4_eq, ite_eq_right hu]

/-- Factor bound `|deriv bump4 u| ≤ 2520 * ((u - 1) * (2 - u)) ^ 3` on `(1, 2)`. -/
theorem abs_deriv_bump4_le_mul_factor {u : ℝ} (hu : u ∈ Set.Ioo 1 2) :
    |deriv bump4 u| ≤ 2520 * ((u - 1) * (2 - u)) ^ 3 := by
  rw [deriv_bump4_eq, ite_eq_left hu]
  dsimp [polyBump1]
  have hs_nn : 0 ≤ (u - 1) * (2 - u) := mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])
  have hl_le : |3 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2520),
    abs_of_nonneg (pow_nonneg hs_nn 3)]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (pow_nonneg hs_nn 3)) hl_le

/-- Global bound `|deriv bump4 u| ≤ 40`. -/
theorem abs_deriv_bump4_le (u : ℝ) : |deriv bump4 u| ≤ 40 := by
  by_cases hu : u ∈ Set.Ioo 1 2
  · have hs_nn : 0 ≤ (u - 1) * (2 - u) := mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])
    have hs_le : (u - 1) * (2 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 3 / 2)]
    have hp : ((u - 1) * (2 - u)) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hs_nn hs_le 3
    exact (abs_deriv_bump4_le_mul_factor hu).trans (by linarith)
  · rw [deriv_bump4_of_notMem_Ioo hu, abs_zero]; norm_num

/-- `deriv (deriv bump4) u = 0` outside `(1, 2)`. -/
@[simp]
theorem deriv_deriv_bump4_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo 1 2) :
    deriv (deriv bump4) u = 0 := by
  rw [(hasDerivAt_deriv_bump4_explicit u).deriv, ite_eq_right hu]

/-- Factor bound `|deriv (deriv bump4) u| ≤ 8820 * ((u - 1) * (2 - u)) ^ 2` on `(1, 2)`. -/
theorem abs_deriv_deriv_bump4_le_mul_factor {u : ℝ} (hu : u ∈ Set.Ioo 1 2) :
    |deriv (deriv bump4) u| ≤ 8820 * ((u - 1) * (2 - u)) ^ 2 := by
  rw [(hasDerivAt_deriv_bump4_explicit u).deriv, ite_eq_left hu]
  dsimp [polyBump2]; set s := (u - 1) * (2 - u)
  have hs_nn : 0 ≤ s := mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])
  have hs_le : s ≤ 1 / 4 := by dsimp [s]; nlinarith [sq_nonneg (u - 3 / 2)]
  have hl_sq : (3 - 2 * u) ^ 2 ≤ 1 := by
    have hbd : |3 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2520)]
  have h1 : 3 * s ^ 2 * (3 - 2 * u) ^ 2 ≤ 3 * s ^ 2 :=
    mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg s)) hl_sq
  have htri : |3 * s ^ 2 * (3 - 2 * u) ^ 2 - 2 * s ^ 3| ≤ 3 * s ^ 2 + 2 * s ^ 3 :=
    (abs_sub _ _).trans (add_le_add
      (by rwa [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (sq_nonneg _))])
      (by rw [abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs_nn 3))]))
  have h2 : 2 * s ^ 3 ≤ (1 / 2) * s ^ 2 := by
    rw [show s ^ 3 = s ^ 2 * s by ring]; nlinarith [sq_nonneg s]
  nlinarith

/-- Global bound `|deriv (deriv bump4) u| ≤ 600`. -/
theorem abs_deriv_deriv_bump4_le (u : ℝ) : |deriv (deriv bump4) u| ≤ 600 := by
  by_cases hu : u ∈ Set.Ioo 1 2
  · have hs_nn : 0 ≤ (u - 1) * (2 - u) := mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])
    have hs_le : (u - 1) * (2 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 3 / 2)]
    have hp : ((u - 1) * (2 - u)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hs_nn hs_le 2
    exact (abs_deriv_deriv_bump4_le_mul_factor hu).trans (by linarith)
  · rw [deriv_deriv_bump4_of_notMem_Ioo hu, abs_zero]; norm_num

private lemma bump4_support_Ioc : Function.support bump4 ⊆ Set.Ioc 1 2 := fun u hu ↦ by
  by_contra h; exact hu (bump4_of_notMem_Ioo fun h' ↦ h ⟨h'.1, h'.2.le⟩)

private lemma integrable_bump4 : Integrable bump4 volume :=
  contDiff_bump4.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (bump4_support_Ioc.trans Set.Ioc_subset_Icc_self))

/-- `bump4` integrates to `1` over `ℝ`. -/
theorem integral_bump4 : ∫ u : ℝ, bump4 u = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset bump4_support_Ioc]
  have hcongr : Set.EqOn bump4 polyBump0 (Set.uIcc 1 2) := fun u hu ↦ by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · simp [bump4, polyBump0]
    · rcases eq_or_lt_of_le hu.2 with rfl | h2
      · simp [bump4, polyBump0]
      · exact bump4_of_mem_Ioo ⟨h1, h2⟩
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun u ↦ 630 * ((u - 1) ^ 5 / 5 - 4 * (u - 1) ^ 6 / 6 +
    6 * (u - 1) ^ 7 / 7 - 4 * (u - 1) ^ 8 / 8 + (u - 1) ^ 9 / 9)
  have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt F (polyBump0 u) u := fun u _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ x - 1) 1 u := (hasDerivAt_id' u).sub_const 1
    exact ((((((hd.pow 5).div_const 5).fun_sub (((hd.pow 6).const_mul 4).div_const 6)).fun_add
      (((hd.pow 7).const_mul 6).div_const 7)).fun_sub (((hd.pow 8).const_mul 4).div_const
      8)).fun_add ((hd.pow 9).div_const 9)).const_mul 630 |>.congr_deriv (by unfold polyBump0; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((show Continuous polyBump0 from by unfold polyBump0; fun_prop).intervalIntegrable 1 2)]
  dsimp [F]; norm_num

/-- Moment identity `∫ u, u * deriv bump4 u = -1` from integration by parts. -/
theorem integral_mul_deriv_bump4 : ∫ u : ℝ, u * deriv bump4 u = -1 := by
  have hsupp : Function.support (fun u : ℝ ↦ u * deriv bump4 u) ⊆ Set.Ioc 1 2 := fun u hu ↦ by
    by_contra h; exact hu (by simp [deriv_bump4_of_notMem_Ioo fun h' ↦ h ⟨h'.1, h'.2.le⟩])
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  have hb_int_b : IntervalIntegrable bump4 volume 1 2 :=
    contDiff_bump4.continuous.intervalIntegrable 1 2
  have hud_int : IntervalIntegrable (fun u : ℝ ↦ u * deriv bump4 u) volume 1 2 :=
    (continuous_id.mul (contDiff_bump4.continuous_deriv (by norm_num))).intervalIntegrable 1 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
    ((hasDerivAt_id' u).mul ((contDiff_bump4.differentiable
      (by norm_num)).differentiableAt.hasDerivAt)).congr_deriv (by ring)) (hb_int_b.add hud_int)
  rw [intervalIntegral.integral_add hb_int_b hud_int] at hftc
  have hb_int : ∫ u in (1 : ℝ)..2, bump4 u = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset bump4_support_Ioc, integral_bump4]
  have hb1 : bump4 1 = 0 := bump4_of_notMem_Ioo (by simp)
  have hb2 : bump4 2 = 0 := bump4_of_notMem_Ioo (by simp)
  simp only [Pi.mul_apply, hb1, hb2, mul_zero, sub_self] at hftc; linarith

/-- Antisymmetric zero-mean `C^3` bump `bump4 u - bump4 (u - 1)` supported on `[1, 3]`. -/
noncomputable def ceBump (u : ℝ) : ℝ := bump4 u - bump4 (u - 1)

/-- Unfolding lemma for `ceBump`. -/
theorem ceBump_def (u : ℝ) : ceBump u = bump4 u - bump4 (u - 1) := by rfl

private lemma ceBump_eq_bump4_of_le {u : ℝ} (hu : u ≤ 2) : ceBump u = bump4 u := by
  have h1 : u - 1 ∉ Set.Ioo 1 2 := fun h ↦ by linarith [h.1]
  simp [ceBump_def, bump4_of_notMem_Ioo h1]

private lemma ceBump_eq_neg_bump4_of_ge {u : ℝ} (hu : 2 ≤ u) : ceBump u = -bump4 (u - 1) := by
  have h1 : u ∉ Set.Ioo 1 2 := fun h ↦ by linarith [h.2]
  simp [ceBump_def, bump4_of_notMem_Ioo h1]

/-- `ceBump u = 0` outside `(1, 3)`. -/
@[simp]
theorem ceBump_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo 1 3) : ceBump u = 0 := by
  have h1 : u ∉ Set.Ioo 1 2 := fun h ↦ hu ⟨h.1, by linarith [h.2]⟩
  have h2 : u - 1 ∉ Set.Ioo 1 2 := fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [ceBump_def, bump4_of_notMem_Ioo h1, bump4_of_notMem_Ioo h2]

/-- `ceBump` is `C^3` on `ℝ`. -/
theorem contDiff_ceBump : ContDiff ℝ 3 ceBump :=
  contDiff_bump4.sub (contDiff_bump4.comp (contDiff_id.sub contDiff_const))

/-- Global bound `|ceBump u| ≤ 3`. -/
theorem abs_ceBump_le (u : ℝ) : |ceBump u| ≤ 3 := by
  rcases le_total u 2 with hu | hu
  · rw [ceBump_eq_bump4_of_le hu, abs_of_nonneg (bump4_nonneg u)]; exact bump4_le_three u
  · rw [ceBump_eq_neg_bump4_of_ge hu, abs_neg, abs_of_nonneg (bump4_nonneg _)]
    exact bump4_le_three _

private lemma deriv_ceBump_eq (u : ℝ) :
    deriv ceBump u = deriv bump4 u - deriv bump4 (u - 1) := by
  have hd : Differentiable ℝ bump4 := contDiff_bump4.differentiable (by norm_num)
  have hsub : HasDerivAt (fun x : ℝ ↦ x - 1) 1 u :=
    ((hasDerivAt_id' u).fun_sub (hasDerivAt_const u 1)).congr_deriv (by ring)
  have h2 : HasDerivAt (bump4 ∘ fun x : ℝ ↦ x - 1) (deriv bump4 (u - 1)) u :=
    ((hd (u - 1)).hasDerivAt.comp u hsub).congr_deriv (mul_one _)
  exact ((hd u).hasDerivAt.sub h2).deriv

/-- `deriv ceBump u = 0` outside `(1, 3)`. -/
@[simp]
theorem deriv_ceBump_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo 1 3) : deriv ceBump u = 0 := by
  have h1 : u ∉ Set.Ioo 1 2 := fun h ↦ hu ⟨h.1, by linarith [h.2]⟩
  have h2 : u - 1 ∉ Set.Ioo 1 2 := fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [deriv_ceBump_eq, deriv_bump4_of_notMem_Ioo h1, deriv_bump4_of_notMem_Ioo h2, sub_self]

private lemma deriv_deriv_ceBump_eq (u : ℝ) :
    deriv (deriv ceBump) u = deriv (deriv bump4) u - deriv (deriv bump4) (u - 1) := by
  have hd : Differentiable ℝ (deriv bump4) :=
    (((contDiff_succ_iff_deriv (n := 2)).mp contDiff_bump4).2.2).differentiable (by norm_num)
  have hsub : HasDerivAt (fun x : ℝ ↦ x - 1) 1 u :=
    ((hasDerivAt_id' u).fun_sub (hasDerivAt_const u 1)).congr_deriv (by ring)
  have h2 : HasDerivAt ((deriv bump4) ∘ fun x : ℝ ↦ x - 1) (deriv (deriv bump4) (u - 1)) u :=
    ((hd (u - 1)).hasDerivAt.comp u hsub).congr_deriv (mul_one _)
  rw [funext deriv_ceBump_eq]
  exact ((hd u).hasDerivAt.sub h2).deriv

/-- `deriv (deriv ceBump) u = 0` outside `(1, 3)`. -/
@[simp]
theorem deriv_deriv_ceBump_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo 1 3) :
    deriv (deriv ceBump) u = 0 := by
  have h1 : u ∉ Set.Ioo 1 2 := fun h ↦ hu ⟨h.1, by linarith [h.2]⟩
  have h2 : u - 1 ∉ Set.Ioo 1 2 := fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [deriv_deriv_ceBump_eq, deriv_deriv_bump4_of_notMem_Ioo h1,
    deriv_deriv_bump4_of_notMem_Ioo h2, sub_self]

/-- Global bound `|deriv ceBump u| ≤ 40`. -/
theorem abs_deriv_ceBump_le (u : ℝ) : |deriv ceBump u| ≤ 40 := by
  rw [deriv_ceBump_eq]
  rcases le_total u 2 with hu | hu
  · rw [deriv_bump4_of_notMem_Ioo (u := u - 1) (fun h ↦ by linarith [h.1]), sub_zero]
    exact abs_deriv_bump4_le u
  · rw [deriv_bump4_of_notMem_Ioo (u := u) (fun h ↦ by linarith [h.2]), zero_sub, abs_neg]
    exact abs_deriv_bump4_le (u - 1)

/-- Global bound `|deriv (deriv ceBump) u| ≤ 1200`. -/
theorem abs_deriv_deriv_ceBump_le (u : ℝ) : |deriv (deriv ceBump) u| ≤ 1200 := by
  rw [deriv_deriv_ceBump_eq]
  have h1 := abs_deriv_deriv_bump4_le u
  have h2 := abs_deriv_deriv_bump4_le (u - 1)
  exact (abs_sub _ _).trans (by linarith)

private lemma bump4_sub_one_support_Ioc :
    Function.support (fun u : ℝ ↦ bump4 (u - 1)) ⊆ Set.Ioc 2 3 := fun u hu ↦ by
  by_contra h
  exact hu (bump4_of_notMem_Ioo fun h' ↦ h ⟨by linarith [h'.1], by linarith [h'.2]⟩)

private lemma integrable_bump4_sub_one : Integrable (fun u : ℝ ↦ bump4 (u - 1)) volume :=
  (contDiff_bump4.continuous.comp
    (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (bump4_sub_one_support_Ioc.trans Set.Ioc_subset_Icc_self))

private lemma integral_bump4_sub_one : ∫ u : ℝ, bump4 (u - 1) = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset bump4_sub_one_support_Ioc,
    intervalIntegral.integral_comp_sub_right (f := bump4) (1 : ℝ)]
  norm_num
  rw [intervalIntegral.integral_eq_integral_of_support_subset bump4_support_Ioc, integral_bump4]

/-- `ceBump` is Lebesgue-integrable over `ℝ`. -/
theorem integrable_ceBump : Integrable ceBump volume :=
  integrable_bump4.sub integrable_bump4_sub_one

/-- `ceBump` has zero integral over `ℝ`. -/
theorem integral_ceBump : ∫ u : ℝ, ceBump u = 0 := by
  rw [show ceBump = fun u ↦ bump4 u - bump4 (u - 1) from funext ceBump_def,
    integral_sub integrable_bump4 integrable_bump4_sub_one, integral_bump4,
    integral_bump4_sub_one, sub_self]

/-- `|ceBump|` is Lebesgue-integrable over `ℝ`. -/
theorem integrable_abs_ceBump : Integrable (fun u : ℝ ↦ |ceBump u|) volume :=
  integrable_ceBump.abs

/-- Global L1 bound `∫ u, |ceBump u| ≤ 2`. -/
theorem integral_abs_ceBump_le : ∫ u : ℝ, |ceBump u| ≤ 2 := by
  have heq : (fun u : ℝ ↦ |ceBump u|) = fun u : ℝ ↦ bump4 u + bump4 (u - 1) := by
    ext u; rcases le_total u 2 with hu | hu
    · rw [ceBump_eq_bump4_of_le hu, abs_of_nonneg (bump4_nonneg u),
        bump4_of_notMem_Ioo (u := u - 1) (fun h ↦ by linarith [h.1]), add_zero]
    · rw [ceBump_eq_neg_bump4_of_ge hu, abs_neg, abs_of_nonneg (bump4_nonneg _),
        bump4_of_notMem_Ioo (u := u) (fun h ↦ by linarith [h.2]), zero_add]
  rw [heq, integral_add integrable_bump4 integrable_bump4_sub_one, integral_bump4,
    integral_bump4_sub_one]
  norm_num

private lemma integrable_sq_bump4 : Integrable (fun u : ℝ ↦ bump4 u ^ 2) volume :=
  (contDiff_bump4.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
      fun u hu ↦ by
        by_contra h
        have hnot : u ∉ Set.Ioo 1 2 := fun h' ↦ h ⟨h'.1.le, h'.2.le⟩
        exact hu (by simp [bump4_of_notMem_Ioo hnot]))

private lemma integrable_sq_bump4_sub_one :
    Integrable (fun u : ℝ ↦ bump4 (u - 1) ^ 2) volume :=
  ((contDiff_bump4.continuous.comp (continuous_id.sub continuous_const)).pow
    2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (2 : ℝ)) (b := 3))
      fun u hu ↦ by
        by_contra h
        have hnot : u - 1 ∉ Set.Ioo 1 2 := fun h' ↦
          h ⟨by linarith [h'.1], by linarith [h'.2]⟩
        exact hu (by simp [bump4_of_notMem_Ioo hnot]))

/-- `ceBump ^ 2` is Lebesgue-integrable over `ℝ`. -/
theorem integrable_sq_ceBump : Integrable (fun u : ℝ ↦ ceBump u ^ 2) volume :=
  (contDiff_ceBump.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 3))
      fun u hu ↦ by
        by_contra h
        have hnot : u ∉ Set.Ioo 1 3 := fun h' ↦ h ⟨h'.1.le, h'.2.le⟩
        exact hu (by simp [ceBump_of_notMem_Ioo hnot]))

/-- Second-moment lower bound `2 ≤ ∫ u, ceBump u ^ 2`. -/
theorem integral_sq_ceBump_ge_two : 2 ≤ ∫ u : ℝ, ceBump u ^ 2 := by
  have hsupp_sq : Function.support (fun u : ℝ ↦ bump4 u ^ 2) ⊆ Set.Ioc 1 2 := fun u hu ↦
    bump4_support_Ioc (by rintro h0; exact hu (by simp [h0]))
  have hsupp_sq1 : Function.support (fun u : ℝ ↦ bump4 (u - 1) ^ 2) ⊆ Set.Ioc 2 3 := fun u hu ↦
    bump4_sub_one_support_Ioc (by rintro h0; exact hu (by simp [h0]))
  have h1 : (1 : ℝ) ≤ ∫ u : ℝ, bump4 u ^ 2 := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp_sq]
    have hmono : ∫ u in (1 : ℝ)..2, (2 * bump4 u - 1) ≤ ∫ u in (1 : ℝ)..2, bump4 u ^ 2 :=
      intervalIntegral.integral_mono (by norm_num)
        (((contDiff_bump4.continuous.const_mul 2).sub continuous_const).intervalIntegrable 1 2)
        integrable_sq_bump4.intervalIntegrable
        (fun u ↦ by nlinarith [sq_nonneg (bump4 u - 1)])
    have hlin : ∫ u in (1 : ℝ)..2, (2 * bump4 u - 1) = 1 := by
      rw [intervalIntegral.integral_sub
          ((contDiff_bump4.continuous.const_mul 2).intervalIntegrable 1 2)
          (continuous_const.intervalIntegrable 1 2), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_integral_of_support_subset bump4_support_Ioc, integral_bump4,
        intervalIntegral.integral_const]
      norm_num
    linarith
  have h2 : ∫ u : ℝ, bump4 (u - 1) ^ 2 = ∫ u : ℝ, bump4 u ^ 2 := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp_sq1,
      ← intervalIntegral.integral_eq_integral_of_support_subset hsupp_sq,
      intervalIntegral.integral_comp_sub_right (f := fun x : ℝ ↦ bump4 x ^ 2) (1 : ℝ)]
    norm_num
  have hsq : (fun u : ℝ ↦ ceBump u ^ 2) = fun u : ℝ ↦ bump4 u ^ 2 + bump4 (u - 1) ^ 2 := by
    ext u; rcases le_total u 2 with hu | hu
    · rw [ceBump_eq_bump4_of_le hu, bump4_of_notMem_Ioo (u := u - 1) (fun h ↦ by linarith [h.1]),
        zero_pow two_ne_zero, add_zero]
    · rw [ceBump_eq_neg_bump4_of_ge hu, neg_sq,
        bump4_of_notMem_Ioo (u := u) (fun h ↦ by linarith [h.2]), zero_pow two_ne_zero, zero_add]
  rw [hsq, integral_add integrable_sq_bump4 integrable_sq_bump4_sub_one, h2]; linarith

/-- Pointwise derivative relation `HasDerivAt ceBump (deriv ceBump u) u`. -/
theorem hasDerivAt_ceBump (u : ℝ) : HasDerivAt ceBump (deriv ceBump u) u :=
  (contDiff_ceBump.differentiable (by norm_num)).differentiableAt.hasDerivAt

/-- Second derivative relation `HasDerivAt (deriv ceBump) (deriv (deriv ceBump) u) u`. -/
theorem hasDerivAt_deriv_ceBump (u : ℝ) :
    HasDerivAt (deriv ceBump) (deriv (deriv ceBump) u) u :=
  (((contDiff_succ_iff_deriv (n := 2)).mp
    contDiff_ceBump).2.2.differentiable (by norm_num)).differentiableAt.hasDerivAt

/-- `deriv (deriv ceBump)` is continuous on `ℝ`. -/
theorem continuous_deriv_deriv_ceBump : Continuous (deriv (deriv ceBump)) :=
  (((contDiff_succ_iff_deriv (n := 2)).mp contDiff_ceBump).2.2).continuous_deriv (by norm_num)

private lemma ceBump_support_Ioc : Function.support ceBump ⊆ Set.Ioc 1 3 := fun u hu ↦ by
  by_contra h
  exact hu (ceBump_of_notMem_Ioo fun h' ↦ h ⟨h'.1, h'.2.le⟩)

/-- First-moment identity `∫ u, u * deriv ceBump u = 0` from integration by parts. -/
theorem integral_mul_deriv_ceBump : ∫ u : ℝ, u * deriv ceBump u = 0 := by
  have hsupp : Function.support (fun u : ℝ ↦ u * deriv ceBump u) ⊆ Set.Ioc 1 3 := fun u hu ↦ by
    by_contra h
    exact hu (by simp [deriv_ceBump_of_notMem_Ioo fun h' ↦ h ⟨h'.1, h'.2.le⟩])
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  have hc_int : IntervalIntegrable ceBump volume 1 3 :=
    contDiff_ceBump.continuous.intervalIntegrable 1 3
  have hud_int : IntervalIntegrable (fun u : ℝ ↦ u * deriv ceBump u) volume 1 3 :=
    (continuous_id.mul (contDiff_ceBump.continuous_deriv (by norm_num))).intervalIntegrable 1 3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
    ((hasDerivAt_id' u).mul (hasDerivAt_ceBump u)).congr_deriv (by ring)) (hc_int.add hud_int)
  rw [intervalIntegral.integral_add hc_int hud_int] at hftc
  have hce_int : ∫ u in (1 : ℝ)..3, ceBump u = 0 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset ceBump_support_Ioc, integral_ceBump]
  have hc1 : ceBump 1 = 0 := ceBump_of_notMem_Ioo (by simp)
  have hc3 : ceBump 3 = 0 := ceBump_of_notMem_Ioo (by simp)
  simp only [Pi.mul_apply, hc1, hc3, mul_zero, sub_self, hce_int, zero_add] at hftc
  exact hftc

/-- Second-moment identity `∫ u, u ^ 2 * deriv (deriv ceBump) u = 0` from integration by parts. -/
theorem integral_sq_mul_deriv_deriv_ceBump : ∫ u : ℝ, u ^ 2 * deriv (deriv ceBump) u = 0 := by
  have hsupp : Function.support (fun u : ℝ ↦ u ^ 2 * deriv (deriv ceBump) u) ⊆ Set.Ioc 1 3 :=
      fun u hu ↦ by
    by_contra h
    exact hu (by simp [deriv_deriv_ceBump_of_notMem_Ioo fun h' ↦ h ⟨h'.1, h'.2.le⟩])
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  have h2c_int : IntervalIntegrable (fun u : ℝ ↦ 2 * ceBump u) volume 1 3 :=
    (contDiff_ceBump.continuous.const_mul 2).intervalIntegrable 1 3
  have hu2d2_int : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 * deriv (deriv ceBump) u) volume 1 3 :=
    ((continuous_pow 2).mul continuous_deriv_deriv_ceBump).intervalIntegrable 1 3
  let F : ℝ → ℝ := fun u ↦ u ^ 2 * deriv ceBump u - 2 * u * ceBump u
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * deriv ceBump x)
        (2 * u * deriv ceBump u + u ^ 2 * deriv (deriv ceBump) u) u :=
      ((hasDerivAt_pow 2 u).mul (hasDerivAt_deriv_ceBump u)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x * ceBump x)
        (2 * ceBump u + 2 * u * deriv ceBump u) u :=
      (((hasDerivAt_id' u).const_mul 2).mul (hasDerivAt_ceBump u)).congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by ring)) (hu2d2_int.sub h2c_int)
  rw [intervalIntegral.integral_sub hu2d2_int h2c_int] at hftc
  have hce_int : ∫ u in (1 : ℝ)..3, 2 * ceBump u = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_integral_of_support_subset ceBump_support_Ioc,
      integral_ceBump, mul_zero]
  have hc1 : ceBump 1 = 0 := ceBump_of_notMem_Ioo (by simp)
  have hc3 : ceBump 3 = 0 := ceBump_of_notMem_Ioo (by simp)
  have hd1 : deriv ceBump 1 = 0 := deriv_ceBump_of_notMem_Ioo (by simp)
  have hd3 : deriv ceBump 3 = 0 := deriv_ceBump_of_notMem_Ioo (by simp)
  dsimp only [F] at hftc
  simp only [hc1, hc3, hd1, hd3, mul_zero, sub_self, hce_int, sub_zero] at hftc
  exact hftc

/-- Smooth septic step function equal to `0` on `(-∞, 0]`, `1` on `[1, ∞)`, and
`35 t^4 - 84 t^5 + 70 t^6 - 20 t^7` on `(0, 1)`. -/
noncomputable def smoothstep3 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7

/-- Unfolding lemma for `smoothstep3`. -/
theorem smoothstep3_def (t : ℝ) :
    smoothstep3 t =
      if t ≤ 0 then 0 else if 1 ≤ t then 1 else 35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7 :=
  by rfl

private def polyStep0 (t : ℝ) : ℝ := 35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7
private def polyStep1 (t : ℝ) : ℝ := 140 * t ^ 3 * (1 - t) ^ 3
private def polyStep2 (t : ℝ) : ℝ := 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)
private def polyStep3 (t : ℝ) : ℝ :=
  840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)

private lemma hasDerivAt_polyStep0 (t : ℝ) : HasDerivAt polyStep0 (polyStep1 t) t := by
  unfold polyStep0 polyStep1
  exact (((((hasDerivAt_pow 4 t).const_mul 35).fun_sub
    ((hasDerivAt_pow 5 t).const_mul 84)).fun_add
    ((hasDerivAt_pow 6 t).const_mul 70)).fun_sub
    ((hasDerivAt_pow 7 t).const_mul 20)).congr_deriv (by ring)

private lemma hasDerivAt_polyStep1 (t : ℝ) : HasDerivAt polyStep1 (polyStep2 t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
    ((hasDerivAt_const t 1).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have hd := ((hasDerivAt_pow 3 t).const_mul 140).mul (h1.pow 3)
  rw [show ((fun x : ℝ ↦ 140 * x ^ 3) * (fun x : ℝ ↦ 1 - x) ^ 3) = polyStep1 from
    funext fun x ↦ by simp [polyStep1]] at hd
  refine hd.congr_deriv ?_; simp only [Pi.pow_apply, polyStep2]; ring

private lemma hasDerivAt_polyStep2 (t : ℝ) : HasDerivAt polyStep2 (polyStep3 t) t := by
  have heq : polyStep2 = fun x : ℝ ↦ 420 * x ^ 2 - 1680 * x ^ 3 + 2100 * x ^ 4 - 840 * x ^ 5 := by
    ext x; simp only [polyStep2]; ring
  rw [heq]; unfold polyStep3
  exact (((((hasDerivAt_pow 2 t).const_mul 420).fun_sub
    ((hasDerivAt_pow 3 t).const_mul 1680)).fun_add
    ((hasDerivAt_pow 4 t).const_mul 2100)).fun_sub
    ((hasDerivAt_pow 5 t).const_mul 840)).congr_deriv (by ring)

private lemma smoothstep3_eq_glueLe :
    smoothstep3 = glueLe 0 (fun _ ↦ 0) (glueLe 1 polyStep0 (fun _ ↦ 1)) := by
  ext t; simp only [smoothstep3, glueLe, polyStep0]
  rcases le_or_gt t 0 with h0 | h0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right (not_le.mpr h0), ite_eq_right (not_le.mpr h0)]
    rcases lt_or_ge t 1 with h1 | h1
    · rw [ite_eq_right (not_le.mpr h1), ite_eq_left h1.le]
    · rw [ite_eq_left h1]
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · rw [ite_eq_left le_rfl]; norm_num
      · rw [ite_eq_right (not_le.mpr hgt)]

private lemma hasDerivAt_smoothstep3_explicit (t : ℝ) :
    HasDerivAt smoothstep3 (if t ∈ Set.Ioo 0 1 then polyStep1 t else 0) t := by
  have hR := hasDerivAt_glueLe (a := 1) (f := polyStep0) (g := fun _ ↦ 1)
    (by norm_num [polyStep0]) (by norm_num [polyStep1])
    hasDerivAt_polyStep0 (fun x ↦ hasDerivAt_const x 1)
  have hL := hasDerivAt_glueLe (a := 0) (f := fun _ ↦ 0) (g := glueLe 1 polyStep0 (fun _ ↦ 1))
    (by simp [glueLe, polyStep0]) (by simp [glueLe, polyStep1])
    (fun x ↦ hasDerivAt_const x 0) hR t
  rw [congrFun (ite_Ioo_eq_glueLe (a := 0) (b := 1) (g := polyStep1) (by norm_num [polyStep1])) t,
    smoothstep3_eq_glueLe]
  exact hL

private lemma hasDerivAt_deriv_smoothstep3_explicit (t : ℝ) :
    HasDerivAt (deriv smoothstep3) (if t ∈ Set.Ioo 0 1 then polyStep2 t else 0) t := by
  rw [funext fun x ↦ (hasDerivAt_smoothstep3_explicit x).deriv]
  exact hasDerivAt_ite_Ioo (by norm_num) (by norm_num [polyStep1]) (by norm_num [polyStep1])
    (by norm_num [polyStep2]) (by norm_num [polyStep2]) hasDerivAt_polyStep1 t

/-- `smoothstep3` is `C^3` on `ℝ`. -/
theorem contDiff_smoothstep3 : ContDiff ℝ 3 smoothstep3 :=
  contDiff_three_of_hasDerivAt hasDerivAt_smoothstep3_explicit
    (fun t ↦ by
      simpa only [(funext fun x ↦ (hasDerivAt_smoothstep3_explicit x).deriv)] using
        hasDerivAt_deriv_smoothstep3_explicit t)
    (hasDerivAt_ite_Ioo (by norm_num) (by norm_num [polyStep2]) (by norm_num [polyStep2])
      (by norm_num [polyStep3]) (by norm_num [polyStep3]) hasDerivAt_polyStep2)
    (continuous_ite_Ioo (by norm_num) (by norm_num [polyStep3]) (by norm_num [polyStep3])
      (by unfold polyStep3; fun_prop))

private lemma monotone_smoothstep3 : Monotone smoothstep3 := by
  refine monotone_of_deriv_nonneg (contDiff_smoothstep3.differentiable (by norm_num)) fun x ↦ ?_
  rw [(hasDerivAt_smoothstep3_explicit x).deriv]
  by_cases hx : x ∈ Set.Ioo 0 1
  · rw [ite_eq_left hx]; dsimp [polyStep1]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx.1.le 3))
      (pow_nonneg (by linarith [hx.2]) 3)
  · rw [ite_eq_right hx]

/-- `smoothstep3 t ≥ 0` everywhere. -/
theorem smoothstep3_nonneg (t : ℝ) : 0 ≤ smoothstep3 t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [smoothstep3, ht]
  · simpa [smoothstep3] using monotone_smoothstep3 ht.le

/-- `smoothstep3 t ≤ 1` everywhere. -/
theorem smoothstep3_le_one (t : ℝ) : smoothstep3 t ≤ 1 := by
  rcases le_or_gt 1 t with ht | ht
  · simp [smoothstep3, ht, show ¬(t ≤ 0) by linarith]
  · calc smoothstep3 t ≤ smoothstep3 1 := monotone_smoothstep3 ht.le
      _ = 1 := by norm_num [smoothstep3]

private lemma abs_deriv_deriv_smoothstep3_le (t : ℝ) :
    |deriv (deriv smoothstep3) t| ≤ 105 / 4 := by
  rw [(hasDerivAt_deriv_smoothstep3_explicit t).deriv]
  by_cases ht : t ∈ Set.Ioo 0 1
  · rw [ite_eq_left ht]; dsimp [polyStep2]
    have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (by linarith [ht.2])
    have hpr : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hl : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq : 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) =
        420 * (t * (1 - t)) ^ 2 * (1 - 2 * t) := by ring
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
    have hp : (t * (1 - t)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hnn hpr 2
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg _)) hl).trans (by linarith)
  · rw [ite_eq_right ht, abs_zero]; norm_num

/-- Symmetric `C^3` cutoff function equal to `1` on `[-1/20000, 1/20000]` and `0` outside
`(-1/10000, 1/10000)`. -/
noncomputable def cutoffChi (θ : ℝ) : ℝ :=
  smoothstep3 (2 - 20000 * |θ|)

/-- Unfolding lemma for `cutoffChi`. -/
theorem cutoffChi_def (θ : ℝ) : cutoffChi θ = smoothstep3 (2 - 20000 * |θ|) := by rfl

/-- Symmetry of `cutoffChi`: `cutoffChi (-θ) = cutoffChi θ`. -/
theorem cutoffChi_neg (θ : ℝ) : cutoffChi (-θ) = cutoffChi θ := by
  simp [cutoffChi_def, abs_neg]

/-- `cutoffChi θ ≥ 0` everywhere. -/
theorem cutoffChi_nonneg (θ : ℝ) : 0 ≤ cutoffChi θ := smoothstep3_nonneg _

/-- `cutoffChi θ ≤ 1` everywhere. -/
theorem cutoffChi_le_one (θ : ℝ) : cutoffChi θ ≤ 1 := smoothstep3_le_one _

/-- `cutoffChi θ = 1` on `[-1/20000, 1/20000]`. -/
theorem cutoffChi_eq_one_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 1 / 20000) : cutoffChi θ = 1 := by
  rw [cutoffChi_def, smoothstep3_def, ite_eq_right (by linarith), ite_eq_left (by linarith)]

/-- `cutoffChi θ = 0` outside `(-1/10000, 1/10000)`. -/
theorem cutoffChi_eq_zero_of_le_abs {θ : ℝ} (hθ : 1 / 10000 ≤ |θ|) : cutoffChi θ = 0 := by
  rw [cutoffChi_def, smoothstep3_def, ite_eq_left (by linarith)]

private lemma cutoffChi_eventuallyEq_one {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 20000 : ℝ) (1 / 20000)) :
    cutoffChi =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using
    cutoffChi_eq_one_of_abs_le (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)

private lemma cutoffChi_eventuallyEq_zero_pos {t : ℝ} (ht : (1 / 10000 : ℝ) < t) :
    cutoffChi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 1 / 10000 < s) using
    cutoffChi_eq_zero_of_le_abs (by rw [abs_of_pos (by linarith)]; exact hs.le)

private lemma cutoffChi_eventuallyEq_zero_neg {t : ℝ} (ht : t < (-1 / 10000 : ℝ)) :
    cutoffChi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
  filter_upwards [Iio_mem_nhds ht] with s (hs : s < -1 / 10000) using
    cutoffChi_eq_zero_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith)

/-- `cutoffChi` is `C^3` on `ℝ`. -/
theorem contDiff_cutoffChi : ContDiff ℝ 3 cutoffChi := by
  rw [contDiff_iff_contDiffAt]; intro θ
  rcases lt_or_ge θ (1 / 40000) with hlt | hge
  · have hev : cutoffChi =ᶠ[𝓝 θ] fun t : ℝ ↦ smoothstep3 (2 + 20000 * t) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rcases le_or_gt t 0 with ht0 | ht0
      · simp [cutoffChi_def, abs_of_nonpos ht0]
      · rw [cutoffChi_eq_one_of_abs_le
          (by rw [abs_of_pos ht0]; linarith [show t < 1 / 40000 from ht])]
        simp [smoothstep3_def, show ¬(2 + 20000 * t ≤ 0) by linarith,
          show (1 : ℝ) ≤ 2 + 20000 * t by linarith]
    exact (contDiff_smoothstep3.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt.congr_of_eventuallyEq hev
  · have hev : cutoffChi =ᶠ[𝓝 θ] fun t : ℝ ↦ smoothstep3 (2 - 20000 * t) := by
      filter_upwards [Ioi_mem_nhds (by linarith : (-1 / 40000 : ℝ) < θ)] with t ht
      rcases le_or_gt 0 t with ht0 | ht0
      · simp [cutoffChi_def, abs_of_nonneg ht0]
      · rw [cutoffChi_eq_one_of_abs_le
          (by rw [abs_of_neg ht0]; linarith [show (-1 / 40000 : ℝ) < t from ht])]
        simp [smoothstep3_def, show ¬(2 - 20000 * t ≤ 0) by linarith,
          show (1 : ℝ) ≤ 2 - 20000 * t by linarith]
    exact (contDiff_smoothstep3.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).contDiffAt.congr_of_eventuallyEq hev

private lemma eq_zero_on_Icc_cutoff {f : ℝ → ℝ} (hcont : Continuous f)
    (hopen : ∀ t ∈ Set.Ioo (-1 / 20000 : ℝ) (1 / 20000), f t = 0) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 20000) : f θ = 0 := by
  have hmem : θ ∈ closure (Set.Ioo (-1 / 20000 : ℝ) (1 / 20000)) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨by linarith [(abs_le.mp hθ).1], by linarith [(abs_le.mp hθ).2]⟩
  exact ((IsClosed.closure_subset_iff (isClosed_eq hcont continuous_const)).mpr hopen) hmem

private lemma eq_zero_on_abs_ge_cutoff {f : ℝ → ℝ} (hcont : Continuous f)
    (hpos : ∀ t ∈ Set.Ioi (1 / 10000 : ℝ), f t = 0)
    (hneg : ∀ t ∈ Set.Iio (-1 / 10000 : ℝ), f t = 0) {θ : ℝ} (hθ : 1 / 10000 ≤ |θ|) :
    f θ = 0 := by
  rcases le_or_gt 0 θ with h0 | h0
  · exact ((IsClosed.closure_subset_iff (isClosed_eq hcont continuous_const)).mpr hpos)
      (by rwa [closure_Ioi, ← abs_of_nonneg h0])
  · exact ((IsClosed.closure_subset_iff (isClosed_eq hcont continuous_const)).mpr hneg)
      (by rw [closure_Iio]; exact show θ ≤ -1 / 10000 by rw [abs_of_neg h0] at hθ; linarith)

/-- `deriv cutoffChi θ = 0` on `[-1/20000, 1/20000]`. -/
theorem deriv_cutoffChi_eq_zero_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 1 / 20000) :
    deriv cutoffChi θ = 0 :=
  eq_zero_on_Icc_cutoff (contDiff_cutoffChi.continuous_deriv (by norm_num))
    (fun t ht ↦ by rw [(cutoffChi_eventuallyEq_one ht).deriv_eq, deriv_const]) hθ

/-- `deriv cutoffChi θ = 0` outside `(-1/10000, 1/10000)`. -/
theorem deriv_cutoffChi_eq_zero_of_le_abs {θ : ℝ} (hθ : 1 / 10000 ≤ |θ|) :
    deriv cutoffChi θ = 0 :=
  eq_zero_on_abs_ge_cutoff (contDiff_cutoffChi.continuous_deriv (by norm_num))
    (fun t ht ↦ by rw [(cutoffChi_eventuallyEq_zero_pos ht).deriv_eq, deriv_const])
    (fun t ht ↦ by rw [(cutoffChi_eventuallyEq_zero_neg ht).deriv_eq, deriv_const]) hθ

/-- Antisymmetry of `deriv cutoffChi`: `deriv cutoffChi (-θ) = -deriv cutoffChi θ`. -/
theorem deriv_cutoffChi_neg (θ : ℝ) : deriv cutoffChi (-θ) = -deriv cutoffChi θ := by
  have hd : Differentiable ℝ cutoffChi := contDiff_cutoffChi.differentiable (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ ↦ cutoffChi (-t)) (deriv cutoffChi (-θ) * (-1)) θ :=
    (hd (-θ)).hasDerivAt.comp θ (hasDerivAt_id' θ).neg
  have h2 : (fun t : ℝ ↦ cutoffChi (-t)) = cutoffChi := funext cutoffChi_neg
  rw [h2] at h1
  linarith [h1.deriv]

private lemma deriv_cutoffChi_of_pos {θ : ℝ} (hpos : 0 < θ) :
    deriv cutoffChi θ = (-20000) * deriv smoothstep3 (2 - 20000 * θ) := by
  have hev : cutoffChi =ᶠ[𝓝 θ] fun s : ℝ ↦ smoothstep3 (2 - 20000 * s) := by
    filter_upwards [Ioi_mem_nhds hpos] with s hs; simp [cutoffChi_def, abs_of_pos hs]
  have hd1 := (contDiff_smoothstep3.differentiable (by norm_num)).differentiableAt.hasDerivAt
    (x := 2 - 20000 * θ)
  have hd2 : HasDerivAt (fun s : ℝ ↦ 2 - 20000 * s) (-20000) θ :=
    ((hasDerivAt_const θ 2).fun_sub ((hasDerivAt_id' θ).const_mul 20000)).congr_deriv (by ring)
  rw [hev.deriv_eq, show (fun s : ℝ ↦ smoothstep3 (2 - 20000 * s)) =
    smoothstep3 ∘ fun s ↦ 2 - 20000 * s from rfl, (hd1.comp θ hd2).deriv, mul_comm]

private lemma deriv_cutoffChi_of_neg {θ : ℝ} (hneg : θ < 0) :
    deriv cutoffChi θ = 20000 * deriv smoothstep3 (2 + 20000 * θ) := by
  have hev : cutoffChi =ᶠ[𝓝 θ] fun s : ℝ ↦ smoothstep3 (2 + 20000 * s) := by
    filter_upwards [Iio_mem_nhds hneg] with s hs; simp [cutoffChi_def, abs_of_neg hs]
  have hd1 := (contDiff_smoothstep3.differentiable (by norm_num)).differentiableAt.hasDerivAt
    (x := 2 + 20000 * θ)
  have hd2 : HasDerivAt (fun s : ℝ ↦ 2 + 20000 * s) 20000 θ :=
    ((hasDerivAt_const θ 2).fun_add ((hasDerivAt_id' θ).const_mul 20000)).congr_deriv (by ring)
  rw [hev.deriv_eq, show (fun s : ℝ ↦ smoothstep3 (2 + 20000 * s)) =
    smoothstep3 ∘ fun s ↦ 2 + 20000 * s from rfl, (hd1.comp θ hd2).deriv, mul_comm]

/-- Global bound `|deriv cutoffChi θ| ≤ 60000`. -/
theorem abs_deriv_cutoffChi_le (θ : ℝ) : |deriv cutoffChi θ| ≤ 60000 := by
  have hstep_le : ∀ t : ℝ, |deriv smoothstep3 t| ≤ 3 := fun t ↦ by
    rw [(hasDerivAt_smoothstep3_explicit t).deriv]
    by_cases ht : t ∈ Set.Ioo 0 1
    · rw [ite_eq_left ht]; dsimp [polyStep1]
      have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (by linarith [ht.2])
      have hpr : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      rw [show 140 * t ^ 3 * (1 - t) ^ 3 = 140 * (t * (1 - t)) ^ 3 by ring,
        abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hnn 3))]
      linarith [pow_le_pow_left₀ hnn hpr 3]
    · rw [ite_eq_right ht, abs_zero]; norm_num
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · rw [deriv_cutoffChi_of_neg hneg, abs_mul, show |(20000 : ℝ)| = 20000 by norm_num]
    linarith [hstep_le (2 + 20000 * θ)]
  · rw [deriv_cutoffChi_eq_zero_of_abs_le (by norm_num), abs_zero]; norm_num
  · rw [deriv_cutoffChi_of_pos hpos, abs_mul, show |(-20000 : ℝ)| = 20000 by norm_num]
    linarith [hstep_le (2 - 20000 * θ)]

private lemma continuous_deriv_deriv_cutoffChi : Continuous (deriv (deriv cutoffChi)) :=
  (((contDiff_succ_iff_deriv (n := 2)).mp contDiff_cutoffChi).2.2).continuous_deriv (by norm_num)

/-- `deriv (deriv cutoffChi) θ = 0` on `[-1/20000, 1/20000]`. -/
theorem deriv_deriv_cutoffChi_eq_zero_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 1 / 20000) :
    deriv (deriv cutoffChi) θ = 0 :=
  eq_zero_on_Icc_cutoff continuous_deriv_deriv_cutoffChi (fun t ht ↦ by
    rw [(cutoffChi_eventuallyEq_one ht).deriv.deriv_eq]; simp) hθ

/-- `deriv (deriv cutoffChi) θ = 0` outside `(-1/10000, 1/10000)`. -/
theorem deriv_deriv_cutoffChi_eq_zero_of_le_abs {θ : ℝ} (hθ : 1 / 10000 ≤ |θ|) :
    deriv (deriv cutoffChi) θ = 0 :=
  eq_zero_on_abs_ge_cutoff continuous_deriv_deriv_cutoffChi
    (fun t ht ↦ by rw [(cutoffChi_eventuallyEq_zero_pos ht).deriv.deriv_eq]; simp)
    (fun t ht ↦ by rw [(cutoffChi_eventuallyEq_zero_neg ht).deriv.deriv_eq]; simp) hθ

/-- Symmetry of `deriv (deriv cutoffChi)`:
`deriv (deriv cutoffChi) (-θ) = deriv (deriv cutoffChi) θ`. -/
theorem deriv_deriv_cutoffChi_neg (θ : ℝ) :
    deriv (deriv cutoffChi) (-θ) = deriv (deriv cutoffChi) θ := by
  have hd : Differentiable ℝ (deriv cutoffChi) :=
    (((contDiff_succ_iff_deriv (n := 2)).mp contDiff_cutoffChi).2.2).differentiable (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ ↦ deriv cutoffChi (-t))
      (deriv (deriv cutoffChi) (-θ) * (-1)) θ :=
    (hd (-θ)).hasDerivAt.comp θ (hasDerivAt_id' θ).neg
  have h2 : (fun t : ℝ ↦ deriv cutoffChi (-t)) = fun t : ℝ ↦ -deriv cutoffChi t :=
    funext deriv_cutoffChi_neg
  rw [h2] at h1
  have h3 : HasDerivAt (fun t : ℝ ↦ -deriv cutoffChi t) (-deriv (deriv cutoffChi) θ) θ :=
    (hd θ).hasDerivAt.neg
  linarith [h1.deriv, h3.deriv]

/-- Global bound `|deriv (deriv cutoffChi) θ| ≤ 10500000000`. -/
theorem abs_deriv_deriv_cutoffChi_le (θ : ℝ) : |deriv (deriv cutoffChi) θ| ≤ 10500000000 := by
  have hd_sm : ∀ t : ℝ, HasDerivAt (deriv smoothstep3) (deriv (deriv smoothstep3) t) t :=
    fun t ↦ (hasDerivAt_deriv_smoothstep3_explicit t).deriv ▸
      hasDerivAt_deriv_smoothstep3_explicit t
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · have hev : deriv cutoffChi =ᶠ[𝓝 θ] fun s : ℝ ↦ 20000 * deriv smoothstep3 (2 + 20000 * s) :=
        by
      filter_upwards [Iio_mem_nhds hneg] with s hs using deriv_cutoffChi_of_neg hs
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 + 20000 * s) 20000 θ :=
      ((hasDerivAt_const θ 2).fun_add ((hasDerivAt_id' θ).const_mul 20000)).congr_deriv (by ring)
    have hd0 := ((hd_sm (2 + 20000 * θ)).comp θ h2).const_mul 20000
    have hd : HasDerivAt (fun s : ℝ ↦ 20000 * deriv smoothstep3 (2 + 20000 * s))
        (400000000 * deriv (deriv smoothstep3) (2 + 20000 * θ)) θ := hd0.congr_deriv (by ring)
    rw [hev.deriv_eq, hd.deriv, abs_mul, show |(400000000 : ℝ)| = 400000000 by norm_num]
    linarith [abs_deriv_deriv_smoothstep3_le (2 + 20000 * θ)]
  · rw [deriv_deriv_cutoffChi_eq_zero_of_abs_le (by norm_num), abs_zero]; norm_num
  · have hev : deriv cutoffChi =ᶠ[𝓝 θ]
        fun s : ℝ ↦ (-20000) * deriv smoothstep3 (2 - 20000 * s) := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs using deriv_cutoffChi_of_pos hs
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 - 20000 * s) (-20000) θ :=
      ((hasDerivAt_const θ 2).fun_sub ((hasDerivAt_id' θ).const_mul 20000)).congr_deriv (by ring)
    have hd0 := ((hd_sm (2 - 20000 * θ)).comp θ h2).const_mul (-20000)
    have hd : HasDerivAt (fun s : ℝ ↦ (-20000) * deriv smoothstep3 (2 - 20000 * s))
        (400000000 * deriv (deriv smoothstep3) (2 - 20000 * θ)) θ := hd0.congr_deriv (by ring)
    rw [hev.deriv_eq, hd.deriv, abs_mul, show |(400000000 : ℝ)| = 400000000 by norm_num]
    linarith [abs_deriv_deriv_smoothstep3_le (2 - 20000 * θ)]

/-! ### 2. Shrinking Scale `ceScale`, Density Family `qY`, `pJoint`, and Probability Measures -/

/-- Shrinking spatial scale `(θ ^ 2) ^ (3 / 4) = |θ| ^ (3 / 2)` for the counterexample bump. -/
noncomputable def ceScale (θ : ℝ) : ℝ :=
  (θ ^ 2) ^ (3 / 4 : ℝ)

/-- Unfolding lemma for `ceScale`. -/
theorem ceScale_def (θ : ℝ) : ceScale θ = (θ ^ 2) ^ (3 / 4 : ℝ) := by rfl

/-- At `θ = 0`, `ceScale 0 = 0`. -/
@[simp] theorem ceScale_zero : ceScale 0 = 0 := by simp [ceScale_def]

/-- Symmetry of `ceScale`: `ceScale (-θ) = ceScale θ`. -/
theorem ceScale_neg (θ : ℝ) : ceScale (-θ) = ceScale θ := by simp [ceScale_def]

/-- `ceScale θ ≥ 0` everywhere. -/
theorem ceScale_nonneg (θ : ℝ) : 0 ≤ ceScale θ :=
  Real.rpow_nonneg (sq_nonneg θ) _

/-- `ceScale θ > 0` for `θ ≠ 0`. -/
theorem ceScale_pos {θ : ℝ} (hθ : θ ≠ 0) : 0 < ceScale θ :=
  Real.rpow_pos_of_pos (sq_pos_of_ne_zero hθ) _

/-- Representation `ceScale θ = |θ| ^ (3 / 2)`. -/
theorem ceScale_eq_rpow_abs (θ : ℝ) : ceScale θ = |θ| ^ (3 / 2 : ℝ) := by
  rw [ceScale_def, ← sq_abs θ, ← Real.rpow_natCast |θ| 2, ← Real.rpow_mul (abs_nonneg θ)]
  norm_num

/-- Identity `ceScale θ ^ 2 = |θ| ^ 3`. -/
theorem ceScale_sq (θ : ℝ) : ceScale θ ^ 2 = |θ| ^ 3 := by
  rw [ceScale_eq_rpow_abs, ← Real.rpow_natCast (|θ| ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul (abs_nonneg θ), show (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- Comparison `ceScale θ ≤ |θ|` for `|θ| ≤ 1`. -/
theorem ceScale_le_abs_of_abs_le_one {θ : ℝ} (hθ : |θ| ≤ 1) : ceScale θ ≤ |θ| := by
  rw [ceScale_eq_rpow_abs]
  calc |θ| ^ (3 / 2 : ℝ) ≤ |θ| ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg θ) hθ zero_le_one (by norm_num)
    _ = |θ| := Real.rpow_one |θ|

/-- `ceScale` is continuous on `ℝ`. -/
theorem continuous_ceScale : Continuous ceScale :=
  (continuous_pow 2).rpow_const fun _ ↦ Or.inr (by norm_num)

/-- `ceScale` is Borel-measurable on `ℝ`. -/
theorem measurable_ceScale : Measurable ceScale :=
  continuous_ceScale.measurable

/-- `ceScale` is `C^3` at every `θ ≠ 0`. -/
theorem contDiffAt_ceScale {θ : ℝ} (hθ : θ ≠ 0) : ContDiffAt ℝ 3 ceScale θ :=
  ((contDiff_id.pow 2).contDiffAt).rpow_const_of_ne (sq_pos_of_ne_zero hθ).ne'

/-- Derivative of `ceScale` at `θ ≠ 0`: `(3 / 2) * ceScale θ / θ`. -/
theorem hasDerivAt_ceScale {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt ceScale (3 / 2 * ceScale θ / θ) θ := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ := by
    simpa using hasDerivAt_pow 2 θ
  have hr := hsq.rpow_const (p := (3 / 4 : ℝ)) (Or.inl (sq_pos_of_ne_zero hθ).ne')
  refine hr.congr_deriv ?_
  have hsub : (θ ^ 2) ^ (3 / 4 - 1 : ℝ) = ceScale θ / θ ^ 2 := by
    rw [Real.rpow_sub (sq_pos_of_ne_zero hθ), Real.rpow_one, ceScale_def]
  rw [hsub]; field_simp [hθ]; ring

/-- Derivative of `t ↦ y / ceScale t` at `θ ≠ 0`: `-(3 / 2) * θ⁻¹ * (y / ceScale θ)`. -/
theorem hasDerivAt_div_ceScale (y : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun t ↦ y / ceScale t) (-(3 / 2) * θ⁻¹ * (y / ceScale θ)) θ := by
  have hcs : ceScale θ ≠ 0 := (ceScale_pos hθ).ne'
  have hd := (hasDerivAt_const θ y).div (hasDerivAt_ceScale hθ) hcs
  refine hd.congr_deriv ?_
  field_simp [hcs, hθ]; ring

/-- Perturbation amplitude `1 / 1000` for the Variational Laplace counterexample model. -/
noncomputable def ceEps : ℝ := 1 / 1000

/-- Unfolding lemma for `ceEps`. -/
theorem ceEps_def : ceEps = 1 / 1000 := by rfl

/-- Marginal `C^3` probability density `qY θ` on `ℝ` for the first coordinate `y`. -/
noncomputable def qY (θ y : ℝ) : ℝ :=
  gaussianPDFReal 0 1 y + ceEps * cutoffChi θ * ceBump (y / ceScale θ)

/-- Unfolding lemma for `qY`. -/
theorem qY_def (θ y : ℝ) :
    qY θ y = gaussianPDFReal 0 1 y + ceEps * cutoffChi θ * ceBump (y / ceScale θ) := by rfl

/-- Joint `C^3` probability density `pJoint θ` on `ℝ × ℝ` at parameter `θ ∈ ℝ`. -/
noncomputable def pJoint (θ : ℝ) (yz : ℝ × ℝ) : ℝ :=
  gaussianPDFReal θ 1 yz.2 * qY θ yz.1

/-- Unfolding lemma for `pJoint`. -/
theorem pJoint_def (θ : ℝ) (yz : ℝ × ℝ) :
    pJoint θ yz = gaussianPDFReal θ 1 yz.2 * qY θ yz.1 := by rfl

/-- At `θ = 0`, `qY 0` equals the standard normal density. -/
@[simp] theorem qY_zero (y : ℝ) : qY 0 y = gaussianPDFReal 0 1 y := by
  rw [qY_def, ceScale_zero, div_zero, ceBump_of_notMem_Ioo (by simp), mul_zero, add_zero]

/-- At `θ = 0`, `pJoint 0` is the standard normal product density. -/
@[simp] theorem pJoint_zero (yz : ℝ × ℝ) :
    pJoint 0 yz = gaussianPDFReal 0 1 yz.2 * gaussianPDFReal 0 1 yz.1 := by simp [pJoint_def]

/-- Symmetry of `qY`: `qY (-θ) y = qY θ y`. -/
theorem qY_neg (θ y : ℝ) : qY (-θ) y = qY θ y := by
  simp [qY_def, cutoffChi_neg, ceScale_neg]

/-- Outside `(-1/10000, 1/10000)`, `qY θ y` equals `gaussianPDFReal 0 1 y`. -/
theorem qY_eq_of_le_abs {θ : ℝ} (hθ : 1 / 10000 ≤ |θ|) (y : ℝ) :
    qY θ y = gaussianPDFReal 0 1 y := by simp [qY_def, cutoffChi_eq_zero_of_le_abs hθ]

/-- Outside the bump support `y / ceScale θ ∈ (1, 3)`, `qY θ y` equals `gaussianPDFReal 0 1 y`. -/
theorem qY_eq_of_notMem_Ioo {θ y : ℝ} (h : y / ceScale θ ∉ Set.Ioo 1 3) :
    qY θ y = gaussianPDFReal 0 1 y := by simp [qY_def, ceBump_of_notMem_Ioo h]

/-- For fixed `y`, `θ ↦ qY θ y` equals `gaussianPDFReal 0 1 y` on a neighborhood of `0`. -/
theorem qY_eventuallyEq_near_zero (y : ℝ) :
    (fun θ ↦ qY θ y) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ gaussianPDFReal 0 1 y := by
  rcases le_or_gt y 0 with hy | hy
  · refine Eventually.of_forall fun θ ↦ qY_eq_of_notMem_Ioo fun hmem ↦ ?_
    have hle : y / ceScale θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy (ceScale_nonneg θ)
    linarith [hmem.1]
  · have hlt : ∀ᶠ θ : ℝ in 𝓝 (0 : ℝ), ceScale θ < y / 3 :=
      continuous_ceScale.continuousAt.eventually (gt_mem_nhds (by rw [ceScale_zero]; positivity))
    filter_upwards [hlt] with θ hθ
    refine qY_eq_of_notMem_Ioo fun hmem ↦ ?_
    by_cases h0 : θ = 0
    · subst h0; simp at hmem; norm_num at hmem
    · have hpos : 0 < ceScale θ := ceScale_pos h0
      have hlt' : y < 3 * ceScale θ := (div_lt_iff₀ hpos).mp hmem.2
      linarith

private lemma gaussianPDFReal_0_1_ge_of_abs_le {y : ℝ} (hy : |y| ≤ 1 / 100) :
    33 / 100 ≤ gaussianPDFReal 0 1 y := by
  rw [gaussianPDFReal_def]; dsimp only
  have hpi : 2 * Real.pi * (1 : ℝ≥0) ≤ 3 ^ 2 := by
    rw [NNReal.coe_one, mul_one]; linarith [Real.pi_lt_four]
  have hsqrt : √(2 * Real.pi * (1 : ℝ≥0)) ≤ 3 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using Real.sqrt_le_sqrt hpi
  have hsqrt_pos : 0 < √(2 * Real.pi * (1 : ℝ≥0)) := by positivity
  have hinv : (1 / 3 : ℝ) ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by
    rw [one_div]; exact inv_anti₀ hsqrt_pos hsqrt
  have hsq : y ^ 2 ≤ 1 / 10000 := by
    have hab : |y| ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hab; linarith
  have hexp : (99 / 100 : ℝ) ≤ Real.exp (-(y - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by
    have harg : (99 / 100 : ℝ) ≤ -(y - 0) ^ 2 / (2 * (1 : ℝ≥0)) + 1 := by
      rw [NNReal.coe_one, mul_one, sub_zero]; linarith
    exact harg.trans (Real.add_one_le_exp _)
  nlinarith

private lemma abs_perturbation_le (θ y : ℝ) :
    |ceEps * cutoffChi θ * ceBump (y / ceScale θ)| ≤ 3 / 1000 := by
  have hc0 := cutoffChi_nonneg θ
  have hc1 := cutoffChi_le_one θ
  have hb := abs_ceBump_le (y / ceScale θ)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num [ceEps_def] : (0 : ℝ) ≤ ceEps),
    abs_of_nonneg hc0, ceEps_def]
  nlinarith

/-- Uniform lower bound `1 / 4 ≤ qY θ y` on `|θ| < 1/10000` and `y / ceScale θ ∈ (1, 3)`. -/
theorem quarter_le_qY_of_abs_lt {θ y : ℝ} (hθ : |θ| < 1 / 10000)
    (hu : y / ceScale θ ∈ Set.Ioo 1 3) : 1 / 4 ≤ qY θ y := by
  have hne : θ ≠ 0 := by rintro rfl; simp at hu; norm_num at hu
  have hcs_pos : 0 < ceScale θ := ceScale_pos hne
  have hcs_le : ceScale θ < 1 / 10000 :=
    (ceScale_le_abs_of_abs_le_one (by linarith [hθ])).trans_lt hθ
  have hy1 : ceScale θ < y := by simpa using (lt_div_iff₀ hcs_pos).mp hu.1
  have hy3 : y < 3 * ceScale θ := (div_lt_iff₀ hcs_pos).mp hu.2
  have hy_abs : |y| ≤ 1 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hgauss := gaussianPDFReal_0_1_ge_of_abs_le (y := y) hy_abs
  have hpert := (abs_le.mp (abs_perturbation_le θ y)).1
  rw [qY_def]; linarith

/-- Lower bound `qY θ y ≥ 2⁻¹ * gaussianPDFReal 0 1 y`. -/
theorem half_gaussianPDFReal_le_qY (θ y : ℝ) : 2⁻¹ * gaussianPDFReal 0 1 y ≤ qY θ y := by
  by_cases hθ : 1 / 10000 ≤ |θ|
  · rw [qY_eq_of_le_abs hθ y]; linarith [gaussianPDFReal_nonneg 0 1 y]
  · by_cases hu : y / ceScale θ ∈ Set.Ioo 1 3
    · push Not at hθ
      have hne : θ ≠ 0 := by rintro rfl; simp at hu; norm_num at hu
      have hcs_pos : 0 < ceScale θ := ceScale_pos hne
      have hcs_le : ceScale θ < 1 / 10000 :=
        (ceScale_le_abs_of_abs_le_one (by linarith [hθ])).trans_lt hθ
      have hy1 : ceScale θ < y := by simpa using (lt_div_iff₀ hcs_pos).mp hu.1
      have hy3 : y < 3 * ceScale θ := (div_lt_iff₀ hcs_pos).mp hu.2
      have hy_abs : |y| ≤ 1 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hgauss := gaussianPDFReal_0_1_ge_of_abs_le (y := y) hy_abs
      have hpert := (abs_le.mp (abs_perturbation_le θ y)).1
      rw [qY_def]; linarith
    · rw [qY_eq_of_notMem_Ioo hu]; linarith [gaussianPDFReal_nonneg 0 1 y]

/-- `qY θ y` is strictly positive for all `θ, y ∈ ℝ`. -/
theorem qY_pos (θ y : ℝ) : 0 < qY θ y :=
  (mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 y one_ne_zero)).trans_le
    (half_gaussianPDFReal_le_qY θ y)

/-- `pJoint θ yz` is strictly positive for all `θ ∈ ℝ` and `yz ∈ ℝ × ℝ`. -/
theorem pJoint_pos (θ : ℝ) (yz : ℝ × ℝ) : 0 < pJoint θ yz :=
  mul_pos (gaussianPDFReal_pos θ 1 yz.2 one_ne_zero) (qY_pos θ yz.1)

private lemma gaussianPDFReal_le_one (m x : ℝ) : gaussianPDFReal m 1 x ≤ 1 := by
  rw [gaussianPDFReal_def]; dsimp only
  have hsqrt : 1 ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
    rw [NNReal.coe_one, mul_one, Real.le_sqrt zero_le_one (by positivity)]
    linarith [Real.two_le_pi]
  have hexp : Real.exp (-(x - m) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  nlinarith [inv_le_one_of_one_le₀ hsqrt, Real.exp_pos (-(x - m) ^ 2 / (2 * (1 : ℝ≥0)))]

/-- Global upper bound `qY θ y ≤ 4`. -/
theorem qY_le_four (θ y : ℝ) : qY θ y ≤ 4 := by
  have hg := gaussianPDFReal_le_one 0 y
  have hpert := (abs_le.mp (abs_perturbation_le θ y)).2
  rw [qY_def]; linarith

/-- Global upper bound `pJoint θ yz ≤ 4`. -/
theorem pJoint_le_four (θ : ℝ) (yz : ℝ × ℝ) : pJoint θ yz ≤ 4 := by
  rw [pJoint_def]
  nlinarith [gaussianPDFReal_le_one θ yz.2, gaussianPDFReal_nonneg θ 1 yz.2,
    qY_le_four θ yz.1, (qY_pos θ yz.1).le]

/-- `qY θ` is Lebesgue-integrable over `ℝ` for every `θ ∈ ℝ`. -/
theorem integrable_qY (θ : ℝ) : Integrable (qY θ) volume := by
  rw [show qY θ = fun y ↦ gaussianPDFReal 0 1 y +
      ceEps * cutoffChi θ * ceBump (y / ceScale θ) from funext fun y ↦ qY_def θ y]
  refine (integrable_gaussianPDFReal 0 1).add ?_
  by_cases hθ : θ = 0
  · subst hθ; simp [ceBump_of_notMem_Ioo]
  · exact (integrable_ceBump.comp_div (ceScale_pos hθ).ne').const_mul _

/-- `qY θ` integrates to `1` over `ℝ` for every `θ ∈ ℝ`. -/
theorem integral_qY_eq_one (θ : ℝ) : ∫ y : ℝ, qY θ y = 1 := by
  by_cases hθ : θ = 0
  · subst hθ; simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  · rw [show qY θ = fun y ↦ gaussianPDFReal 0 1 y +
        ceEps * cutoffChi θ * ceBump (y / ceScale θ) from funext fun y ↦ qY_def θ y,
      integral_add (integrable_gaussianPDFReal 0 1)
        ((integrable_ceBump.comp_div (ceScale_pos hθ).ne').const_mul _),
      integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      Measure.integral_comp_div ceBump (ceScale θ), smul_eq_mul, integral_ceBump, mul_zero,
      mul_zero, add_zero]

/-- `pJoint θ` is Lebesgue-integrable over `ℝ × ℝ` for every `θ ∈ ℝ`. -/
theorem integrable_pJoint (θ : ℝ) : Integrable (pJoint θ) volume := by
  rw [show pJoint θ = fun yz : ℝ × ℝ ↦ qY θ yz.1 * gaussianPDFReal θ 1 yz.2 from
    funext fun yz ↦ by rw [pJoint_def, mul_comm]]
  exact (integrable_qY θ).mul_prod (integrable_gaussianPDFReal θ 1)

/-- `pJoint θ` integrates to `1` over `ℝ × ℝ` for every `θ ∈ ℝ`. -/
theorem integral_pJoint_eq_one (θ : ℝ) : ∫ yz : ℝ × ℝ, pJoint θ yz = 1 := by
  rw [show (fun yz : ℝ × ℝ ↦ pJoint θ yz) = fun yz : ℝ × ℝ ↦
      qY θ yz.1 * gaussianPDFReal θ 1 yz.2 from funext fun yz ↦ by rw [pJoint_def, mul_comm],
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (qY θ) (gaussianPDFReal θ 1), integral_qY_eq_one θ,
    integral_gaussianPDFReal_eq_one θ one_ne_zero, mul_one]

/-- `θ ↦ qY θ y` is `C^3` on `ℝ` for every `y ∈ ℝ`. -/
theorem contDiff_qY (y : ℝ) : ContDiff ℝ 3 (fun θ ↦ qY θ y) := by
  rw [contDiff_iff_contDiffAt]; intro θ
  rcases eq_or_ne θ 0 with rfl | hθ
  · exact (contDiff_const (c := gaussianPDFReal 0 1 y)).contDiffAt.congr_of_eventuallyEq
      (qY_eventuallyEq_near_zero y)
  · rw [show (fun t ↦ qY t y) = fun t ↦
        gaussianPDFReal 0 1 y + ceEps * cutoffChi t * ceBump (y / ceScale t) from
      funext fun t ↦ qY_def t y]
    have hdiv : ContDiffAt ℝ 3 (fun t ↦ y / ceScale t) θ :=
      contDiffAt_const.div (contDiffAt_ceScale hθ) (ceScale_pos hθ).ne'
    have hbump : ContDiffAt ℝ 3 (fun t ↦ ceBump (y / ceScale t)) θ :=
      contDiff_ceBump.contDiffAt.comp θ hdiv
    exact contDiffAt_const.add ((contDiffAt_const.mul contDiff_cutoffChi.contDiffAt).mul hbump)

/-- `θ ↦ pJoint θ yz` is `C^3` on `ℝ` for every `yz ∈ ℝ × ℝ`. -/
theorem contDiff_pJoint (yz : ℝ × ℝ) : ContDiff ℝ 3 (fun θ ↦ pJoint θ yz) := by
  rw [show (fun θ ↦ pJoint θ yz) = fun θ ↦ gaussianPDFReal θ 1 yz.2 * qY θ yz.1 from
    funext fun θ ↦ pJoint_def θ yz]
  have hg : ContDiff ℝ 3 (fun θ : ℝ ↦ gaussianPDFReal θ 1 yz.2) := by
    rw [show (fun θ : ℝ ↦ gaussianPDFReal θ 1 yz.2) = fun θ : ℝ ↦
        (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(yz.2 - θ) ^ 2 / (2 * (1 : ℝ≥0))) from
      funext fun θ ↦ congrFun (gaussianPDFReal_def θ 1) yz.2]
    fun_prop
  exact hg.mul (contDiff_qY yz.1)

/-- `θ ↦ Real.log (pJoint θ yz)` is `C^3` on `ℝ` for every `yz ∈ ℝ × ℝ`. -/
theorem contDiff_log_pJoint (yz : ℝ × ℝ) : ContDiff ℝ 3 (fun θ ↦ Real.log (pJoint θ yz)) :=
  (contDiff_pJoint yz).log fun θ ↦ (pJoint_pos θ yz).ne'

/-- True data-generating distribution `N(0, 1) ⊗ N(0, 1)` on `ℝ × ℝ` at `θ₀ = 0`. -/
noncomputable def P0_single : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Unfolding lemma for `P0_single`. -/
theorem P0_single_def : P0_single = (gaussianReal 0 1).prod (gaussianReal 0 1) := by rfl

/-- `n`-fold i.i.d. product distribution on `Fin n → ℝ × ℝ` under `θ₀ = 0`. -/
noncomputable def P0_prod (n : ℕ) : Measure (Fin n → ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ P0_single

/-- Unfolding lemma for `P0_prod`. -/
theorem P0_prod_def (n : ℕ) : P0_prod n = Measure.pi fun _ : Fin n ↦ P0_single := by rfl

scoped instance instIsProbabilityMeasureP0Single : IsProbabilityMeasure P0_single := by
  rw [P0_single_def]; infer_instance

scoped instance instIsProbabilityMeasureP0Prod (n : ℕ) : IsProbabilityMeasure (P0_prod n) := by
  rw [P0_prod_def]; infer_instance

/-- Parametric statistical model `P_θ` on `ℝ × ℝ` with density `pJoint θ` wrt Lebesgue measure. -/
noncomputable def ceModel (θ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun yz ↦ ENNReal.ofReal (pJoint θ yz)

/-- Unfolding lemma for `ceModel`. -/
theorem ceModel_def (θ : ℝ) :
    ceModel θ = volume.withDensity fun yz ↦ ENNReal.ofReal (pJoint θ yz) := by rfl

/-- `qY θ` is Borel-measurable for every `θ ∈ ℝ`. -/
theorem measurable_qY (θ : ℝ) : Measurable (qY θ) := by
  rw [show qY θ = fun y ↦ gaussianPDFReal 0 1 y +
      ceEps * cutoffChi θ * ceBump (y / ceScale θ) from funext fun y ↦ qY_def θ y]
  exact (measurable_gaussianPDFReal 0 1).add
    (((contDiff_ceBump.continuous.measurable).comp (measurable_id.div_const (ceScale θ))).const_mul
      _)

/-- `pJoint θ` is Borel-measurable for every `θ ∈ ℝ`. -/
theorem measurable_pJoint (θ : ℝ) : Measurable (pJoint θ) := by
  rw [show pJoint θ = fun yz : ℝ × ℝ ↦ gaussianPDFReal θ 1 yz.2 * qY θ yz.1 from
    funext fun yz ↦ pJoint_def θ yz]
  exact ((measurable_gaussianPDFReal θ 1).comp measurable_snd).mul
    ((measurable_qY θ).comp measurable_fst)

/-- Joint Borel measurability of `(θ, yz) ↦ pJoint θ yz`. -/
theorem measurable_uncurry_pJoint : Measurable (Function.uncurry pJoint) := by
  have heq : Function.uncurry pJoint = fun p : ℝ × (ℝ × ℝ) ↦
      ((√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
        Real.exp (-(p.2.2 - p.1) ^ 2 / (2 * (1 : ℝ≥0)))) *
        (gaussianPDFReal 0 1 p.2.1 +
          ceEps * cutoffChi p.1 * ceBump (p.2.1 / ceScale p.1)) := by
    ext ⟨θ, ⟨y, z⟩⟩
    simp only [Function.uncurry_apply_pair, pJoint_def, qY_def]
    rw [congrFun (gaussianPDFReal_def θ 1) z]
  rw [heq]
  have hg : Continuous fun p : ℝ × (ℝ × ℝ) ↦
      (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(p.2.2 - p.1) ^ 2 / (2 * (1 : ℝ≥0))) := by
    fun_prop
  have h0 : Measurable fun p : ℝ × (ℝ × ℝ) ↦ gaussianPDFReal 0 1 p.2.1 :=
    (measurable_gaussianPDFReal 0 1).comp (measurable_fst.comp measurable_snd)
  have hc : Measurable fun p : ℝ × (ℝ × ℝ) ↦ ceEps * cutoffChi p.1 :=
    (contDiff_cutoffChi.continuous.comp continuous_fst).measurable.const_mul ceEps
  have hb : Measurable fun p : ℝ × (ℝ × ℝ) ↦ ceBump (p.2.1 / ceScale p.1) :=
    contDiff_ceBump.continuous.measurable.comp
      ((measurable_fst.comp measurable_snd).div (measurable_ceScale.comp measurable_fst))
  exact hg.measurable.mul (h0.add (hc.mul hb))

scoped instance instIsProbabilityMeasureCeModel (θ : ℝ) : IsProbabilityMeasure (ceModel θ) := by
  refine ⟨?_⟩
  rw [ceModel_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_pJoint θ)
      (Eventually.of_forall fun yz ↦ (pJoint_pos θ yz).le),
    integral_pJoint_eq_one θ, ENNReal.ofReal_one]

/-- At `θ = 0`, `ceModel 0` equals the true distribution `P0_single`. -/
theorem ceModel_zero_eq_P0_single : ceModel 0 = P0_single := by
  rw [P0_single_def]; symm
  refine Measure.prod_eq (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) fun s t hs ht ↦ ?_
  rw [ceModel_def, withDensity_apply _ (hs.prod ht),
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setLIntegral_prod _ (measurable_pJoint 0).ennreal_ofReal.aemeasurable]
  simp_rw [show ∀ y z, ENNReal.ofReal (pJoint 0 (y, z)) = ENNReal.ofReal (gaussianPDFReal 0 1 y) *
      ENNReal.ofReal (gaussianPDFReal 0 1 z) from fun y z ↦ by
    rw [pJoint_zero, mul_comm, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y)]]
  rw [setLIntegral_congr_fun hs fun _ _ ↦ lintegral_const_mul _
        (measurable_gaussianPDFReal 0 1).ennreal_ofReal,
    lintegral_mul_const _ (measurable_gaussianPDFReal 0 1).ennreal_ofReal,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    withDensity_apply _ hs, withDensity_apply _ ht]

/-- The second-coordinate marginal of `ceModel θ` is `gaussianReal θ 1`. -/
theorem map_snd_ceModel (θ : ℝ) : (ceModel θ).map Prod.snd = gaussianReal θ 1 := by
  ext t ht
  rw [Measure.map_apply measurable_snd ht, ceModel_def, withDensity_apply _ (measurable_snd ht),
    show Prod.snd ⁻¹' t = (Set.univ : Set ℝ) ×ˢ t by ext ⟨y, z⟩; simp,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setLIntegral_prod _ (measurable_pJoint θ).ennreal_ofReal.aemeasurable]
  simp_rw [show ∀ y z, ENNReal.ofReal (pJoint θ (y, z)) =
      ENNReal.ofReal (qY θ y) * ENNReal.ofReal (gaussianPDFReal θ 1 z) from fun y z ↦ by
    rw [pJoint_def, mul_comm, ENNReal.ofReal_mul (qY_pos θ y).le], setLIntegral_univ,
    lintegral_const_mul _ (measurable_gaussianPDFReal θ 1).ennreal_ofReal]
  rw [lintegral_mul_const _ (measurable_qY θ).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_qY θ)
      (Eventually.of_forall fun y ↦ (qY_pos θ y).le),
    integral_qY_eq_one θ, ENNReal.ofReal_one, one_mul,
    gaussianReal_of_var_ne_zero θ one_ne_zero, gaussianPDF_def, withDensity_apply _ ht]

/-- `ceModel` is identifiable at `θ₀ = 0`: `ceModel θ ≠ P0_single` whenever `θ ≠ 0`. -/
theorem ceModel_ne_P0_single {θ : ℝ} (hθ : θ ≠ 0) : ceModel θ ≠ P0_single := by
  intro heq
  have hmap : gaussianReal θ 1 = gaussianReal 0 1 := by
    rw [← map_snd_ceModel θ, heq, ← ceModel_zero_eq_P0_single, map_snd_ceModel 0]
  have hm := congrArg (fun ν : Measure ℝ ↦ ∫ z, z ∂ν) hmap
  simp only [integral_id_gaussianReal] at hm; exact hθ hm

/-- Infinite i.i.d. product probability space `(ℕ → ℝ × ℝ, P0_inf)` with marginal `P0_single`. -/
noncomputable def P0_inf : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ P0_single

/-- Unfolding lemma for `P0_inf`. -/
theorem P0_inf_def : P0_inf = Measure.infinitePi fun _ : ℕ ↦ P0_single := by rfl

scoped instance instIsProbabilityMeasureP0Inf : IsProbabilityMeasure P0_inf := by
  rw [P0_inf_def]; infer_instance

/-- Finite prefix projection `ω ↦ fun i : Fin n ↦ ω i` is measure-preserving from `P0_inf` to
`P0_prod n`. -/
theorem measurePreserving_proj_P0_inf (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → ℝ × ℝ) (i : Fin n) ↦ ω i.1) P0_inf (P0_prod n) := by
  have hmeas : Measurable (fun (ω : ℕ → ℝ × ℝ) (i : Fin n) ↦ ω i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  refine ⟨hmeas, ?_⟩
  rw [P0_prod_def]; symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), P0_inf_def]
  let t : ℕ → Set (ℝ × ℝ) := fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ
  have hpre : (fun (ω : ℕ → ℝ × ℝ) (i : Fin n) ↦ ω i.1) ⁻¹' Set.univ.pi s =
      (↑(Finset.range n) : Set ℕ).pi t := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range]
    exact ⟨fun h k hk ↦ by simpa [t, hk] using h ⟨k, hk⟩,
      fun h i ↦ by simpa [t, i.isLt] using h i.1 i.isLt⟩
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ by
    dsimp [t]; rw [dite_eq_left (Finset.mem_range.mp hk)]; exact hs _]
  calc ∏ k ∈ Finset.range n, P0_single (t k)
      = ∏ i : Fin n, P0_single (t i.1) :=
        (Fin.prod_univ_eq_prod_range (fun k ↦ P0_single (t k)) n).symm
    _ = ∏ i : Fin n, P0_single (s i) :=
        Finset.prod_congr rfl fun i _ ↦ by dsimp [t]; rw [ite_eq_left i.isLt]

end Papers.arxiv_2507_17697
