module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.ODE.Gronwall

/-!
# Zakharov-Shabat System, Wronskian, Involution, and Piecewise-`C¹` Decaying Potentials

This module formalizes the core definitions and Section 2 framework of Vladislav V. Kravchenko,
*Spectral parameter power series for Zakharov-Shabat direct and inverse scattering problems*
(`arXiv:2505.02169v1`), proved under standard Lean axioms: the Zakharov-Shabat ODE system
`IsZSSolution`, closure symmetries, global IVP uniqueness, two-component Wronskian `zsWronskian`
invariance and Cramer expansion, the spectral-reflection involution `zsTilde`, and the piecewise
`C¹` decaying potential predicate `IsPiecewiseC1Real` together with global `L¹(ℝ)` and
`q(x) → 0` decay from `L_{1,1}(ℝ)` moment conditions on `q²` and `q'`.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex intervalIntegral
open scoped ENNReal Topology

/-! ### 1. Zakharov-Shabat system, Wronskian, and involution -/

/-- Solution predicate for the Zakharov-Shabat system: `n₁' + i ρ n₁ = q n₂` and
`n₂' - i ρ n₂ = -q n₁` everywhere on `ℝ`. -/
@[nolint defsWithUnderscore]
def IsZSSolution (q : ℝ → ℝ) (ρ : ℂ) (n : ℝ → ℂ × ℂ) : Prop :=
  ∀ x : ℝ,
    HasDerivAt (fun t ↦ (n t).1) (-Complex.I * ρ * (n x).1 + (q x : ℂ) * (n x).2) x ∧
    HasDerivAt (fun t ↦ (n t).2) (Complex.I * ρ * (n x).2 - (q x : ℂ) * (n x).1) x

theorem isZSSolution_def :
    IsZSSolution = fun q ρ n ↦ ∀ x : ℝ,
      HasDerivAt (fun t ↦ (n t).1) (-Complex.I * ρ * (n x).1 + (q x : ℂ) * (n x).2) x ∧
      HasDerivAt (fun t ↦ (n t).2) (Complex.I * ρ * (n x).2 - (q x : ℂ) * (n x).1) x := by rfl

@[simp] theorem isZSSolution_iff {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ} :
    IsZSSolution q ρ n ↔ ∀ x : ℝ,
      HasDerivAt (fun t ↦ (n t).1) (-Complex.I * ρ * (n x).1 + (q x : ℂ) * (n x).2) x ∧
      HasDerivAt (fun t ↦ (n t).2) (Complex.I * ρ * (n x).2 - (q x : ℂ) * (n x).1) x := by rfl

/-- Combined pair derivative of a Zakharov-Shabat solution at `x`. -/
theorem IsZSSolution.hasDerivAt {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) (x : ℝ) :
    HasDerivAt n (-Complex.I * ρ * (n x).1 + (q x : ℂ) * (n x).2,
      Complex.I * ρ * (n x).2 - (q x : ℂ) * (n x).1) x :=
  (hn x).1.prodMk (hn x).2

/-- Every Zakharov-Shabat solution is continuous on `ℝ`. -/
theorem IsZSSolution.continuous {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) : Continuous n :=
  continuous_iff_continuousAt.mpr fun x ↦ (hn.hasDerivAt x).continuousAt

/-- The zero function solves the Zakharov-Shabat system. -/
theorem isZSSolution_zero (q : ℝ → ℝ) (ρ : ℂ) : IsZSSolution q ρ 0 :=
  fun _ ↦ by simp [hasDerivAt_const]

/-- Pointwise sum of two Zakharov-Shabat solutions at the same `q` and `ρ`. -/
theorem IsZSSolution.add {q : ℝ → ℝ} {ρ : ℂ} {n m : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) (hm : IsZSSolution q ρ m) :
    IsZSSolution q ρ (fun x ↦ n x + m x) := fun x ↦
  ⟨by convert (hn x).1.add (hm x).1 using 1; simp; ring,
   by convert (hn x).2.add (hm x).2 using 1; simp; ring⟩

/-- Pointwise negation of a Zakharov-Shabat solution. -/
theorem IsZSSolution.neg {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) : IsZSSolution q ρ (fun x ↦ -n x) := fun x ↦
  ⟨by convert (hn x).1.neg using 1; simp; ring, by convert (hn x).2.neg using 1; simp; ring⟩

/-- Pointwise difference of two Zakharov-Shabat solutions. -/
theorem IsZSSolution.sub {q : ℝ → ℝ} {ρ : ℂ} {n m : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) (hm : IsZSSolution q ρ m) :
    IsZSSolution q ρ (fun x ↦ n x - m x) := by
  simpa [sub_eq_add_neg] using hn.add hm.neg

/-- Complex scalar multiple of a Zakharov-Shabat solution. -/
theorem IsZSSolution.smul {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ} (c : ℂ)
    (hn : IsZSSolution q ρ n) : IsZSSolution q ρ (fun x ↦ c • n x) := fun x ↦
  ⟨by convert (hn x).1.const_mul c using 1; simp; ring,
   by convert (hn x).2.const_mul c using 1; simp; ring⟩

/-- Alias of `IsZSSolution.smul` for constant complex scalar multiplication. -/
theorem IsZSSolution.const_smul {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ} (c : ℂ)
    (hn : IsZSSolution q ρ n) : IsZSSolution q ρ (fun x ↦ c • n x) := hn.smul c

/-- Conjugation symmetry for real potentials: conjugating components maps `ρ` to `-conj ρ`. -/
theorem IsZSSolution.conj {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) :
    IsZSSolution q (-star ρ) (fun x ↦ (star (n x).1, star (n x).2)) := by
  intro x
  have h1 : HasDerivAt (fun t ↦ star (n t).1)
      (star (-Complex.I * ρ * (n x).1 + (q x : ℂ) * (n x).2)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hn x).1
  have h2 : HasDerivAt (fun t ↦ star (n t).2)
      (star (Complex.I * ρ * (n x).2 - (q x : ℂ) * (n x).1)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hn x).2
  exact ⟨by convert h1 using 1; simp, by convert h2 using 1; simp⟩

/-- Spatial reflection symmetry: swapping components and reflecting `x ↦ -x` reflects `q`. -/
theorem IsZSSolution.reflect {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) :
    IsZSSolution (fun x ↦ q (-x)) ρ (fun x ↦ ((n (-x)).2, (n (-x)).1)) := fun x ↦ by
  have h1 := HasDerivAt.scomp x (hn (-x)).2 (hasDerivAt_neg x)
  have h2 := HasDerivAt.scomp x (hn (-x)).1 (hasDerivAt_neg x)
  change HasDerivAt (fun t ↦ (n (-t)).2) _ x at h1
  change HasDerivAt (fun t ↦ (n (-t)).1) _ x at h2
  exact ⟨by convert h1 using 1; simp; ring, by convert h2 using 1; simp; ring⟩

/-- Potential sign-flip symmetry: negating the second component flips the sign of `q`. -/
theorem IsZSSolution.neg_potential {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n) :
    IsZSSolution (fun x ↦ -q x) ρ (fun x ↦ ((n x).1, -(n x).2)) := fun x ↦
  ⟨by convert (hn x).1 using 1; push_cast; ring,
   by convert (hn x).2.neg using 1; push_cast; ring⟩

/-- Global uniqueness of the zero solution for continuous potentials. -/
theorem IsZSSolution.eq_zero_of_apply_eq_zero {q : ℝ → ℝ} {ρ : ℂ} {n : ℝ → ℂ × ℂ} {x₀ : ℝ}
    (hq : Continuous q) (hn : IsZSSolution q ρ n) (hx₀ : n x₀ = (0, 0)) :
    ∀ x : ℝ, n x = (0, 0) := fun x ↦ by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (min x₀ x) (max x₀ x)) hq.continuousOn
  have hbound : ∀ t ∈ Icc (min x₀ x) (max x₀ x),
      ‖(-Complex.I * ρ * (n t).1 + (q t : ℂ) * (n t).2,
        Complex.I * ρ * (n t).2 - (q t : ℂ) * (n t).1)‖ ≤ (‖ρ‖ + max M 0) * ‖n t‖ := by
    intro t ht
    have hqt : ‖(q t : ℂ)‖ ≤ max M 0 :=
      (Complex.norm_real (q t)).trans_le ((hM t ht).trans (le_max_left M 0))
    have hn1 : ‖(n t).1‖ ≤ ‖n t‖ := le_max_left _ _
    have hn2 : ‖(n t).2‖ ≤ ‖n t‖ := le_max_right _ _
    rw [Prod.norm_def, max_le_iff]
    refine ⟨(norm_add_le _ _).trans ?_, (norm_sub_le _ _).trans ?_⟩
    · simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hn1 (norm_nonneg ρ))
        (mul_le_mul hqt hn2 (norm_nonneg _) (le_max_right M 0))).trans_eq (by ring)
    · simp only [norm_mul, Complex.norm_I, one_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hn2 (norm_nonneg ρ))
        (mul_le_mul hqt hn1 (norm_nonneg _) (le_max_right M 0))).trans_eq (by ring)
  exact TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (fun t _ ↦ (hn.hasDerivAt t).hasDerivWithinAt) hbound
    ⟨min_le_left x₀ x, le_max_left x₀ x⟩ hx₀ x ⟨min_le_right x₀ x, le_max_right x₀ x⟩

/-- Global initial-value uniqueness for the Zakharov-Shabat system with continuous potential. -/
theorem IsZSSolution.eq_of_apply_eq {q : ℝ → ℝ} {ρ : ℂ} {n m : ℝ → ℂ × ℂ} {x₀ : ℝ}
    (hq : Continuous q) (hn : IsZSSolution q ρ n) (hm : IsZSSolution q ρ m)
    (hx₀ : n x₀ = m x₀) : ∀ x : ℝ, n x = m x := fun x ↦
  sub_eq_zero.mp ((hn.sub hm).eq_zero_of_apply_eq_zero hq (x₀ := x₀) (sub_eq_zero.mpr hx₀) x)

/-- Two-component Wronskian `W[θ; ω] = θ₁ ω₂ - θ₂ ω₁`. -/
@[nolint defsWithUnderscore]
def zsWronskian (θ ω : ℂ × ℂ) : ℂ := θ.1 * ω.2 - θ.2 * ω.1
theorem zsWronskian_def : zsWronskian = fun θ ω ↦ θ.1 * ω.2 - θ.2 * ω.1 := by rfl
@[simp] theorem zsWronskian_apply (θ ω : ℂ × ℂ) : zsWronskian θ ω = θ.1 * ω.2 - θ.2 * ω.1 := by rfl
theorem zsWronskian_self (θ : ℂ × ℂ) : zsWronskian θ θ = 0 := by simp; ring
theorem zsWronskian_swap (θ ω : ℂ × ℂ) : zsWronskian θ ω = -zsWronskian ω θ := by simp; ring
theorem zsWronskian_add_left (θ₁ θ₂ ω : ℂ × ℂ) :
    zsWronskian (θ₁ + θ₂) ω = zsWronskian θ₁ ω + zsWronskian θ₂ ω := by simp; ring
theorem zsWronskian_add_right (θ ω₁ ω₂ : ℂ × ℂ) :
    zsWronskian θ (ω₁ + ω₂) = zsWronskian θ ω₁ + zsWronskian θ ω₂ := by simp; ring
theorem zsWronskian_smul_left (c : ℂ) (θ ω : ℂ × ℂ) :
    zsWronskian (c • θ) ω = c * zsWronskian θ ω := by simp; ring
theorem zsWronskian_smul_right (c : ℂ) (θ ω : ℂ × ℂ) :
    zsWronskian θ (c • ω) = c * zsWronskian θ ω := by simp; ring

/-- The Wronskian of any two Zakharov-Shabat solutions at the same `ρ` has zero derivative. -/
theorem hasDerivAt_zsWronskian {q : ℝ → ℝ} {ρ : ℂ} {θ ω : ℝ → ℂ × ℂ}
    (hθ : IsZSSolution q ρ θ) (hω : IsZSSolution q ρ ω) (x : ℝ) :
    HasDerivAt (fun t ↦ zsWronskian (θ t) (ω t)) 0 x := by
  have h : HasDerivAt (fun t ↦ zsWronskian (θ t) (ω t)) _ x :=
    ((hθ x).1.mul (hω x).2).sub ((hθ x).2.mul (hω x).1)
  convert h using 1; ring

/-- Constancy of the Wronskian along `ℝ` for any two Zakharov-Shabat solutions at the same `ρ`. -/
theorem zsWronskian_eq_const {q : ℝ → ℝ} {ρ : ℂ} {θ ω : ℝ → ℂ × ℂ}
    (hθ : IsZSSolution q ρ θ) (hω : IsZSSolution q ρ ω) (x y : ℝ) :
    zsWronskian (θ x) (ω x) = zsWronskian (θ y) (ω y) :=
  is_const_of_deriv_eq_zero (f := fun t ↦ zsWronskian (θ t) (ω t))
    (fun t ↦ (hasDerivAt_zsWronskian hθ hω t).differentiableAt)
    (fun t ↦ (hasDerivAt_zsWronskian hθ hω t).deriv) x y

/-- Nonvanishing Wronskian at a point guarantees `ℂ`-linear independence of `θ` and `ω`. -/
theorem linearIndependent_of_zsWronskian_ne_zero {θ ω : ℝ → ℂ × ℂ} {x₀ : ℝ}
    (hW : zsWronskian (θ x₀) (ω x₀) ≠ 0) : LinearIndependent ℂ ![θ, ω] := by
  rw [LinearIndependent.pair_iff]; intro a b hab
  have hx₀ : a • θ x₀ + b • ω x₀ = 0 := congr_fun hab x₀
  have hx1 : a * (θ x₀).1 + b * (ω x₀).1 = 0 := by simpa using congr_arg Prod.fst hx₀
  have hx2 : a * (θ x₀).2 + b * (ω x₀).2 = 0 := by simpa using congr_arg Prod.snd hx₀
  have ha : a * zsWronskian (θ x₀) (ω x₀) = 0 := by
    simp only [zsWronskian_apply]; linear_combination (ω x₀).2 * hx1 - (ω x₀).1 * hx2
  have hb : b * zsWronskian (θ x₀) (ω x₀) = 0 := by
    simp only [zsWronskian_apply]; linear_combination (θ x₀).1 * hx2 - (θ x₀).2 * hx1
  exact ⟨(mul_eq_zero.mp ha).resolve_right hW, (mul_eq_zero.mp hb).resolve_right hW⟩

/-- Cramer expansion of any Zakharov-Shabat solution `η` in a nonvanishing-Wronskian pair. -/
theorem eq_wronskian_div_comb_of_isZSSolution {q : ℝ → ℝ} {ρ : ℂ} {θ ω η : ℝ → ℂ × ℂ}
    (hθ : IsZSSolution q ρ θ) (hω : IsZSSolution q ρ ω) (hη : IsZSSolution q ρ η)
    {x₀ : ℝ} (hW : zsWronskian (θ x₀) (ω x₀) ≠ 0) (x : ℝ) :
    η x = (zsWronskian (η x₀) (ω x₀) / zsWronskian (θ x₀) (ω x₀)) • θ x +
      (zsWronskian (θ x₀) (η x₀) / zsWronskian (θ x₀) (ω x₀)) • ω x := by
  rw [← zsWronskian_eq_const hθ hω x x₀, ← zsWronskian_eq_const hη hω x x₀,
    ← zsWronskian_eq_const hθ hη x x₀]
  have hWx : zsWronskian (θ x) (ω x) ≠ 0 := (zsWronskian_eq_const hθ hω x x₀).symm ▸ hW
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
    apply mul_right_cancel₀ hWx
  · rw [add_mul, mul_right_comm _ (θ x).1, div_mul_cancel₀ _ hWx,
      mul_right_comm _ (ω x).1, div_mul_cancel₀ _ hWx]; simp [zsWronskian_apply]; ring
  · rw [add_mul, mul_right_comm _ (θ x).2, div_mul_cancel₀ _ hWx,
      mul_right_comm _ (ω x).2, div_mul_cancel₀ _ hWx]; simp [zsWronskian_apply]; ring

/-- Basis expansion of any Zakharov-Shabat solution `η` in a unit-Wronskian pair `(θ, ω)`. -/
theorem eq_wronskian_comb_of_isZSSolution {q : ℝ → ℝ} {ρ : ℂ} {θ ω η : ℝ → ℂ × ℂ}
    (hθ : IsZSSolution q ρ θ) (hω : IsZSSolution q ρ ω) (hη : IsZSSolution q ρ η)
    {x₀ : ℝ} (hW : zsWronskian (θ x₀) (ω x₀) = 1) (x : ℝ) :
    η x = zsWronskian (η x₀) (ω x₀) • θ x + zsWronskian (θ x₀) (η x₀) • ω x := by
  rw [eq_wronskian_div_comb_of_isZSSolution hθ hω hη (hW ▸ one_ne_zero) x, hW, div_one, div_one]

/-- Spectral-reflection involution `ñ(ρ, x) = (n₂(-ρ, x), -n₁(-ρ, x))`. -/
@[nolint defsWithUnderscore]
def zsTilde (n : ℂ → ℝ → ℂ × ℂ) (ρ : ℂ) (x : ℝ) : ℂ × ℂ := ((n (-ρ) x).2, -(n (-ρ) x).1)
theorem zsTilde_def : zsTilde = fun n ρ x ↦ ((n (-ρ) x).2, -(n (-ρ) x).1) := by rfl
@[simp] theorem zsTilde_apply (n : ℂ → ℝ → ℂ × ℂ) (ρ : ℂ) (x : ℝ) :
    zsTilde n ρ x = ((n (-ρ) x).2, -(n (-ρ) x).1) := by rfl
theorem zsTilde_zsTilde (n : ℂ → ℝ → ℂ × ℂ) (ρ : ℂ) (x : ℝ) :
    zsTilde (zsTilde n) ρ x = -n ρ x := by ext <;> simp

/-- `n(-ρ, ·)` solves the Zakharov-Shabat system at `-ρ` iff `ñ(ρ, ·)` solves it at `ρ`. -/
theorem isZSSolution_zsTilde_iff {q : ℝ → ℝ} {n : ℂ → ℝ → ℂ × ℂ} {ρ : ℂ} :
    IsZSSolution q (-ρ) (n (-ρ)) ↔ IsZSSolution q ρ (zsTilde n ρ) := by
  simp only [isZSSolution_iff, zsTilde_apply]
  constructor <;> intro hn x <;> refine ⟨?_, ?_⟩
  · convert (hn x).2 using 1; ring
  · have h1 : HasDerivAt (fun t ↦ -(n (-ρ) t).1) _ x := (hn x).1.neg
    convert h1 using 1; ring
  · have h2 : HasDerivAt (fun t ↦ - -(n (-ρ) t).1) _ x := (hn x).2.neg
    simp only [neg_neg] at h2
    convert h2 using 1; ring
  · convert (hn x).1 using 1; ring

/-! ### 2. Piecewise-`C¹` decaying potentials -/

/-- Real-valued function on `ℝ` that is piecewise `C¹` on every compact interval. -/
@[nolint defsWithUnderscore]
def IsPiecewiseC1Real (q : ℝ → ℝ) : Prop := ∀ a b : ℝ, TauCeti.IsPiecewiseC1On q a b
theorem isPiecewiseC1Real_def :
    IsPiecewiseC1Real = fun q ↦ ∀ a b : ℝ, TauCeti.IsPiecewiseC1On q a b := by rfl
@[simp] theorem isPiecewiseC1Real_iff {q : ℝ → ℝ} :
    IsPiecewiseC1Real q ↔ ∀ a b : ℝ, TauCeti.IsPiecewiseC1On q a b := by rfl

/-- Every piecewise-`C¹` function on `ℝ` is globally continuous. -/
theorem IsPiecewiseC1Real.continuous {q : ℝ → ℝ} (hq : IsPiecewiseC1Real q) : Continuous q := by
  rw [continuous_iff_continuousAt]; intro x
  have hc := (hq (x - 1) (x + 1)).continuousOn
  rw [uIcc_of_le (by linarith)] at hc
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Every globally `C¹` function on `ℝ` is piecewise-`C¹`. -/
theorem IsPiecewiseC1Real.of_contDiff {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) : IsPiecewiseC1Real q :=
  fun _a _b ↦ TauCeti.IsPiecewiseC1On.of_contDiffOn hq.contDiffOn

/-- The derivative of a piecewise-`C¹` function is interval-integrable on every interval. -/
theorem IsPiecewiseC1Real.intervalIntegrable_deriv {q : ℝ → ℝ} (hq : IsPiecewiseC1Real q)
    (a b : ℝ) : IntervalIntegrable (deriv q) volume a b := (hq a b).intervalIntegrable_deriv

/-- Reflection invariance of `IsPiecewiseC1Real`. -/
theorem IsPiecewiseC1Real.comp_neg {q : ℝ → ℝ} (hq : IsPiecewiseC1Real q) :
    IsPiecewiseC1Real (fun x ↦ q (-x)) :=
  fun a b ↦ by simpa using (hq (-a) (-b)).comp_const_sub 0

private theorem integral_deriv_eq_sub_of_breakpoints (n : ℕ) :
    ∀ {q : ℝ → ℝ} {a b : ℝ}, a ≤ b → ContinuousOn q (Icc a b) →
      IntervalIntegrable (deriv q) volume a b → ∀ p : Finset ℝ, p.card ≤ n →
      (p : Set ℝ) ⊆ Ioo a b →
      (∀ c d : ℝ, Icc c d ⊆ Icc a b → Disjoint (p : Set ℝ) (Ioo c d) →
        ContDiffOn ℝ 1 q (Icc c d)) →
      ∫ t in a..b, deriv q t = q b - q a := by
  induction n with
  | zero =>
    intro q a b hab hcont hint p hcard _ hC1
    have hp_empty : p = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hdiff : ContDiffOn ℝ 1 q (Icc a b) := hC1 a b Subset.rfl (by simp [hp_empty])
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont (fun x hx ↦ ?_) hint
    exact ((hdiff.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  | succ n ih =>
    intro q a b hab hcont hint p hcard hp hC1
    rcases p.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
    · exact ih hab hcont hint ∅ (Nat.zero_le n) (by simp) hC1
    · have hm_Ioo : m ∈ Ioo a b := hp hm
      let p₁ := p.filter (· < m); let p₂ := p.filter (m < ·)
      have hp₁_card : p₁.card ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le
        (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          (Finset.mem_filter.mp (hsub hm)).2.false⟩) hcard)
      have hp₂_card : p₂.card ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le
        (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          (Finset.mem_filter.mp (hsub hm)).2.false⟩) hcard)
      have hp₁_sub : (p₁ : Set ℝ) ⊆ Ioo a m := fun z hz ↦ by
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        exact ⟨(hp hz1).1, hz2⟩
      have hp₂_sub : (p₂ : Set ℝ) ⊆ Ioo m b := fun z hz ↦ by
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        exact ⟨hz2, (hp hz1).2⟩
      have hint₁ : IntervalIntegrable (deriv q) volume a m := hint.mono_set
        (by rw [uIcc_of_le hm_Ioo.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hm_Ioo.2.le)
      have hint₂ : IntervalIntegrable (deriv q) volume m b := hint.mono_set
        (by rw [uIcc_of_le hm_Ioo.2.le, uIcc_of_le hab]; exact Icc_subset_Icc_left hm_Ioo.1.le)
      have h1 : ∫ t in a..m, deriv q t = q m - q a := by
        refine ih hm_Ioo.1.le (hcont.mono (Icc_subset_Icc_right hm_Ioo.2.le)) hint₁ p₁ hp₁_card
          hp₁_sub (fun c d hcd hdisj ↦ hC1 c d (hcd.trans (Icc_subset_Icc_right hm_Ioo.2.le)) ?_)
        rw [Set.disjoint_left] at hdisj ⊢; intro z hz_p hz_Ioo
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz_p,
          lt_of_lt_of_le hz_Ioo.2 (hcd ⟨(hz_Ioo.1.trans hz_Ioo.2).le, le_rfl⟩).2⟩)) hz_Ioo
      have h2 : ∫ t in m..b, deriv q t = q b - q m := by
        refine ih hm_Ioo.2.le (hcont.mono (Icc_subset_Icc_left hm_Ioo.1.le)) hint₂ p₂ hp₂_card
          hp₂_sub (fun c d hcd hdisj ↦ hC1 c d (hcd.trans (Icc_subset_Icc_left hm_Ioo.1.le)) ?_)
        rw [Set.disjoint_left] at hdisj ⊢; intro z hz_p hz_Ioo
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz_p,
          lt_of_le_of_lt (hcd ⟨le_rfl, (hz_Ioo.1.trans hz_Ioo.2).le⟩).1 hz_Ioo.1⟩)) hz_Ioo
      rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂, h1, h2]; ring

/-- Piecewise fundamental theorem of calculus on any interval `[a, b]`. -/
theorem IsPiecewiseC1Real.sub_eq_integral_deriv {q : ℝ → ℝ} (hq : IsPiecewiseC1Real q)
    (a b : ℝ) : q b - q a = ∫ t in a..b, deriv q t := by
  have aux : ∀ {u v : ℝ}, u ≤ v → ∫ t in u..v, deriv q t = q v - q u := fun {u v} huv ↦ by
    obtain ⟨p, hp, hC1⟩ := (hq u v).exists_breakpoints
    have hcont := (hq u v).continuousOn
    rw [uIcc_of_le huv] at hcont; rw [min_eq_left huv, max_eq_right huv] at hp
    exact integral_deriv_eq_sub_of_breakpoints p.card huv hcont (hq.intervalIntegrable_deriv u v)
      p le_rfl hp (fun c d hcd hdisj ↦ hC1 c d (by rwa [uIcc_of_le huv]) hdisj)
  rcases le_total a b with hab | hba
  · exact (aux hab).symm
  · rw [intervalIntegral.integral_symm, aux hba]; ring

private theorem deriv_integrable_of_moment {q : ℝ → ℝ}
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    Integrable (deriv q) volume :=
  hqp.mono' (measurable_deriv q).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg x, abs_nonneg (deriv q x)])

private theorem sq_integrable_of_moment {q : ℝ → ℝ} (hq : Continuous q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume) :
    Integrable (fun x : ℝ ↦ (q x) ^ 2) volume :=
  hsq.mono' (hq.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (q x))]
    nlinarith [abs_nonneg x, sq_nonneg (q x)])

/-- First-moment integrability of `q²` and `|q'|` implies `q(x) → 0` as `x → +∞`. -/
theorem IsPiecewiseC1Real.tendsto_atTop_zero {q : ℝ → ℝ} (hq : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    Tendsto q atTop (𝓝 0) := by
  have hderiv_int := deriv_integrable_of_moment hqp
  have hsq_int := sq_integrable_of_moment hq.continuous hsq
  let L : ℝ := q 0 + ∫ t in Ioi (0 : ℝ), deriv q t
  have hlim : Tendsto q atTop (𝓝 L) := by
    have hftc : q = fun x ↦ q 0 + ∫ t in (0 : ℝ)..x, deriv q t := by
      ext x; linarith [hq.sub_eq_integral_deriv 0 x]
    rw [hftc]; exact tendsto_const_nhds.add
      (intervalIntegral_tendsto_integral_Ioi 0 hderiv_int.integrableOn tendsto_id)
  suffices hL : L = 0 by rwa [hL] at hlim
  by_contra hL
  have hL2 : 0 < L ^ 2 / 2 := by positivity
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((hlim.pow 2).eventually (Ici_mem_nhds (by linarith : L ^ 2 / 2 < L ^ 2)))
  let K : ℝ := (∫ x : ℝ, (q x) ^ 2) / (L ^ 2 / 2) + 1
  have hK_pos : 0 ≤ K := by
    have hint_nn : 0 ≤ ∫ x : ℝ, (q x) ^ 2 := integral_nonneg fun x ↦ sq_nonneg (q x)
    positivity
  have hc_int : (∫ _x in M..(M + K), (L ^ 2 / 2)) = K * (L ^ 2 / 2) := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  have hlow : K * (L ^ 2 / 2) ≤ ∫ x in M..(M + K), (q x) ^ 2 := by
    rw [← hc_int]; exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hsq_int.intervalIntegrable fun x hx ↦ hM x hx.1
  have hupp : ∫ x in M..(M + K), (q x) ^ 2 ≤ ∫ x : ℝ, (q x) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hsq_int (Filter.Eventually.of_forall fun x ↦ sq_nonneg (q x))
  have hKL : K * (L ^ 2 / 2) = (∫ x : ℝ, (q x) ^ 2) + L ^ 2 / 2 := by
    dsimp [K]; rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hL2), one_mul]
  linarith

/-- First-moment integrability of `q²` and `|q'|` implies `q(x) → 0` as `x → -∞`. -/
theorem IsPiecewiseC1Real.tendsto_atBot_zero {q : ℝ → ℝ} (hq : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    Tendsto q atBot (𝓝 0) := by
  have hsq' : Integrable (fun x : ℝ ↦ (1 + |x|) * (q (-x)) ^ 2) volume := by
    simpa [abs_neg] using hsq.comp_neg
  have hqp' : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv (fun t ↦ q (-t)) x|) volume := by
    simpa [deriv_comp_neg, abs_neg] using hqp.comp_neg
  exact ((hq.comp_neg.tendsto_atTop_zero hsq' hqp').comp tendsto_neg_atBot_atTop).congr
    fun x ↦ by simp

private theorem integrableOn_Ioi_of_moment {q : ℝ → ℝ} (hq : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    IntegrableOn q (Ioi 0) volume := by
  have hderiv_int := deriv_integrable_of_moment hqp
  have hlim := hq.tendsto_atTop_zero hsq hqp
  have hq_tail : ∀ x > (0 : ℝ), |q x| ≤ ∫ t in Ioi x, |deriv q t| := fun x _ ↦ by
    have heq : 0 - q x = ∫ t in Ioi x, deriv q t := tendsto_nhds_unique
      ((hlim.sub tendsto_const_nhds).congr fun b ↦ hq.sub_eq_integral_deriv x b)
      (intervalIntegral_tendsto_integral_Ioi x hderiv_int.integrableOn tendsto_id)
    have hqx : q x = -∫ t in Ioi x, deriv q t := by linarith
    rw [hqx, abs_neg, ← Real.norm_eq_abs]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans_eq (by simp [Real.norm_eq_abs])
  refine ⟨hq.continuous.aestronglyMeasurable, ?_⟩
  let K : ℝ → ℝ → ℝ≥0∞ := fun x t ↦ if x < t then ENNReal.ofReal |deriv q t| else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (isOpen_lt continuous_fst continuous_snd).measurableSet
      (((measurable_deriv q).norm.ennreal_ofReal).comp measurable_snd) measurable_const
  have h_le : ∀ x ∈ Ioi (0 : ℝ), ‖q x‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), K x t := fun x (hx : 0 < x) ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; refine (ENNReal.ofReal_le_ofReal (hq_tail x hx)).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hderiv_int.abs.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext t; by_cases hxt : x < t
    · have ht0 : 0 < t := hx.trans hxt; simp [K, hxt, ht0]
    · by_cases ht0 : 0 < t <;> simp [K, hxt, ht0]
  calc (∫⁻ x in Ioi (0 : ℝ), ‖q x‖ₑ)
      ≤ ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K x t :=
        setLIntegral_mono' measurableSet_Ioi h_le
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), K x t :=
        lintegral_lintegral_swap hK_meas.aemeasurable
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |t|) * |deriv q t|) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hind : ∀ x ∈ Ioi (0 : ℝ),
            K x t = (Ioo (0 : ℝ) t).indicator (fun _ ↦ ENNReal.ofReal |deriv q t|) x := by
          intro x (hx : 0 < x); by_cases hxt : x < t <;> simp [K, hx, hxt]
        rw [setLIntegral_congr_fun measurableSet_Ioi hind,
          setLIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
          lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_of_pos ht, abs_nonneg (deriv q t)])
    _ < ⊤ := by
        refine lt_of_le_of_lt ((setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t ↦ ?_))
          hqp.hasFiniteIntegral
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- First-moment integrability of `q²` and `|q'|` implies global `L¹` integrability of `q`. -/
theorem IsPiecewiseC1Real.integrable_of_sq_and_deriv_moment {q : ℝ → ℝ}
    (hq : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    Integrable q volume := by
  have hpos := integrableOn_Ioi_of_moment hq hsq hqp
  have hsq' : Integrable (fun x : ℝ ↦ (1 + |x|) * (q (-x)) ^ 2) volume := by
    simpa [abs_neg] using hsq.comp_neg
  have hqp' : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv (fun t ↦ q (-t)) x|) volume := by
    simpa [deriv_comp_neg, abs_neg] using hqp.comp_neg
  have hneg_pos := integrableOn_Ioi_of_moment hq.comp_neg hsq' hqp'
  have hneg : IntegrableOn q (Iio 0) volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := q) (s := Iio 0) measurableEmbedding_neg
    have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
    rw [hpre] at hmp; exact hmp.mp hneg_pos
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (hneg.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm).union hpos

end Papers.arxiv_2505_02169
