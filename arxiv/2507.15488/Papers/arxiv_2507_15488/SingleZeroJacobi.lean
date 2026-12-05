module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Orive, Joaquín Sánchez-Lara,
   Daniel Seco, "Optimal polynomial approximants and orthogonal polynomials on the unit circle.
   An electrostatic approach", arXiv:2507.15488, https://arxiv.org/abs/2507.15488. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
public import Papers.arxiv_2507_15488.InversionEquilibrium

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Single-Zero Weight `(1 - z)^a` and Non-Classical Jacobi Polynomials

Formalizes Section 3.1 (Theorem 3.1(a)–(d) and `\eqref{ODEIsmail}`) of `arXiv:2507.15488` for
`f(z) = (1 - z)^a` (`a > 0`):

* `singleZeroMeasure`, `singleZeroMoment`, `singleZeroMoment_neg`,
  `singleZeroMoment_zero_ne_zero`, `singleZeroMoment_succ` (`\eqref{example1}`, `\eqref{weight1}`).
* `singleZeroSymbol`, `singleZeroSymbol_mem_hardySubmodule`, `singleZeroMul`,
  `inner_singleZeroMul_eq`, `inner_hardyBasis_zero_singleZeroMul_X_pow`,
  `singleZeroMul_injective`, `isOPA_singleZeroMul_iff` (Theorem 3.1(a)).
* `singleZeroJacobiPoly`, `opucPhi_singleZeroMeasure`, `singleZeroJacobiPoly_ode`,
  `opucPhi_singleZeroMeasure_ode`, `opucPhi_singleZeroMeasure_root_simple`,
  `exists_split_opucPhi_singleZeroMeasure` (Theorem 3.1(b), `\eqref{ODEIsmail}`).
* `opucPhi_singleZeroMeasure_equilibrium`, `opaPoly_singleZeroMeasure_split`,
  `opaPoly_singleZeroMeasure_equilibrium`, `opaPoly_singleZeroMeasure_eq_jacobi` (Thm 3.1(c)–(d)).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal InnerProductSpace Nat Real Topology

namespace Papers.arxiv_2507_15488

/-! ### Section 3.1.1: Boundary Measure and Two-Term Moment Recurrence -/

/-- The weighted unit-circle measure `|(1 - z)^a|^2 dθ/(2π) = ‖1 - z‖^(2a) dθ/(2π)`. -/
def singleZeroMeasure (a : ℝ) : Measure Circle :=
  TauCeti.circleDensityMeasure (fun z : ℂ ↦ ‖1 - z‖ ^ (2 * a))

/-- Definitional unfolding of `singleZeroMeasure`. -/
theorem singleZeroMeasure_def (a : ℝ) :
    singleZeroMeasure a = TauCeti.circleDensityMeasure (fun z : ℂ ↦ ‖1 - z‖ ^ (2 * a)) := (rfl)

private lemma continuous_singleZeroDensity {a : ℝ} (ha : 0 < a) :
    Continuous fun z : ℂ ↦ ‖1 - z‖ ^ (2 * a) :=
  ((continuous_const.sub continuous_id).norm).rpow_const fun _ ↦ Or.inr (by linarith)

private lemma starRingEnd_eq_inv_of_norm_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : starRingEnd ℂ ζ = ζ⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ]; simp

private lemma integral_haarAddCircle_toCircle (f : ℂ → ℂ) :
    (∫ t : AddCircle (1 : ℝ), f (AddCircle.toCircle t : ℂ) ∂AddCircle.haarAddCircle) =
      Real.circleAverage f 0 1 := by
  rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) f 0 1]
  simp only [Complex.ofReal_one, one_mul, add_zero]

private lemma circlePolyInner_singleZeroMeasure_eq {a : ℝ} (ha : 0 < a) (p q : ℂ[X]) :
    circlePolyInner (singleZeroMeasure a) p q = Real.circleAverage (fun ζ : ℂ ↦
        ((‖1 - ζ‖ ^ (2 * a) : ℝ) : ℂ) * (p.eval ζ * starRingEnd ℂ (q.eval ζ))) 0 1 := by
  rw [circlePolyInner_def, singleZeroMeasure_def, TauCeti.integral_circleDensityMeasure (E := ℂ)
      ((continuous_singleZeroDensity ha).comp (continuous_circleMap 0 1)).aestronglyMeasurable
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun ζ ↦ p.eval ζ * starRingEnd ℂ (q.eval ζ))]
  simp [Complex.real_smul]

/-- For `a > 0`, `singleZeroMeasure a` is a finite Borel measure on `Circle`. -/
theorem isFiniteMeasure_singleZeroMeasure {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (singleZeroMeasure a) :=
  TauCeti.isFiniteMeasure_circleDensityMeasure
    (((continuous_singleZeroDensity ha).comp (continuous_circleMap 0 1)).intervalIntegrable
      0 (2 * π))

/-- For `a > 0`, `singleZeroMeasure a` has infinite support on `Circle`. -/
theorem infinite_support_singleZeroMeasure {a : ℝ} (ha : 0 < a) :
    (singleZeroMeasure a).support.Infinite := by
  refine ((infinite_support_circleDensityMeasure continuous_const (fun _ _ ↦ zero_lt_one)).mono
    (Set.subset_univ _) |>.sdiff (Set.finite_singleton (1 : Circle))).mono fun z hz ↦ ?_
  have hz1 : (z : ℂ) ≠ 1 := fun h ↦ hz.2 (Circle.coe_injective h)
  exact mem_support_circleDensityMeasure_of_pos (continuous_singleZeroDensity ha)
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)) _)

/-- The `m`-th trigonometric moment `∫_{T} ‖1 - z‖^(2a) z^m dθ/(2π)`. -/
def singleZeroMoment (a : ℝ) (m : ℤ) : ℂ :=
  Real.circleAverage (fun ζ : ℂ ↦ ((‖1 - ζ‖ ^ (2 * a) : ℝ) : ℂ) * ζ ^ m) 0 1

/-- Definitional unfolding of `singleZeroMoment`. -/
theorem singleZeroMoment_def (a : ℝ) (m : ℤ) : singleZeroMoment a m =
    Real.circleAverage (fun ζ : ℂ ↦ ((‖1 - ζ‖ ^ (2 * a) : ℝ) : ℂ) * ζ ^ m) 0 1 := (rfl)

/-- Identifying `circlePolyInner (singleZeroMeasure a) (X ^ j) (X ^ k)` with
`singleZeroMoment a ((j : ℤ) - k)`. -/
theorem circlePolyInner_singleZeroMeasure_X_pow {a : ℝ} (ha : 0 < a) (j k : ℕ) :
    circlePolyInner (singleZeroMeasure a) (X ^ j) (X ^ k) = singleZeroMoment a ((j : ℤ) - k) := by
  rw [circlePolyInner_singleZeroMeasure_eq ha, singleZeroMoment_def]
  refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
  rw [Metric.mem_sphere, dist_zero_right, abs_one] at hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  simp only [eval_pow, eval_X, map_pow, starRingEnd_eq_inv_of_norm_one hζ, inv_pow]
  rw [← zpow_natCast ζ j, ← zpow_natCast ζ k, ← zpow_neg, ← zpow_add₀ hζ_ne,
    ← sub_eq_add_neg (j : ℤ)]

/-- Symmetry `singleZeroMoment a (-m) = singleZeroMoment a m`. -/
theorem singleZeroMoment_neg (a : ℝ) (m : ℤ) :
    singleZeroMoment a (-m) = singleZeroMoment a m := by
  rw [singleZeroMoment_def, singleZeroMoment_def, ← integral_haarAddCircle_toCircle,
    ← integral_haarAddCircle_toCircle, ← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
  have ht0 : (AddCircle.toCircle t : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hnorm : ‖1 - (AddCircle.toCircle t : ℂ)⁻¹‖ = ‖1 - (AddCircle.toCircle t : ℂ)‖ := by
    rw [show 1 - (AddCircle.toCircle t : ℂ)⁻¹ =
      (AddCircle.toCircle t : ℂ)⁻¹ * ((AddCircle.toCircle t : ℂ) - 1) by field_simp [ht0],
      norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, norm_sub_rev]
  rw [AddCircle.toCircle_neg, Circle.coe_inv, hnorm, inv_zpow, zpow_neg, inv_inv]

/-- Nonvanishing of the zeroth moment `singleZeroMoment a 0` for `a > 0`. -/
theorem singleZeroMoment_zero_ne_zero {a : ℝ} (ha : 0 < a) : singleZeroMoment a 0 ≠ 0 := by
  have : IsFiniteMeasure (singleZeroMeasure a) := isFiniteMeasure_singleZeroMeasure ha
  have h0 := circlePolyInner_singleZeroMeasure_X_pow ha 0 0
  simp only [pow_zero, Nat.cast_zero, sub_self] at h0; rw [← h0]
  exact fun h ↦ one_ne_zero ((circlePolyInner_self_eq_zero_iff
    (infinite_support_singleZeroMeasure ha) 1).mp h)

/-- Two-term moment recurrence for `singleZeroMeasure a` (`a > 0`):
`((m : ℂ) + 1 + a) * singleZeroMoment a (m + 1) = ((m : ℂ) - a) * singleZeroMoment a m`. -/
theorem singleZeroMoment_succ {a : ℝ} (ha : 0 < a) (m : ℤ) :
    ((m : ℂ) + 1 + a) * singleZeroMoment a (m + 1) = ((m : ℂ) - a) * singleZeroMoment a m := by
  let g : ℝ → ℝ := fun θ ↦ (2 - 2 * Real.cos θ) ^ a; let e : ℝ → ℂ := fun θ ↦ circleMap 0 1 θ
  let F : ℝ → ℂ := fun θ ↦ (g θ : ℂ) * (e θ ^ m - e θ ^ (m + 1))
  let H : ℝ → ℂ := fun θ ↦
    Complex.I * (g θ : ℂ) * (((m : ℂ) - a) * e θ ^ m - ((m : ℂ) + 1 + a) * e θ ^ (m + 1))
  have hg_cont : Continuous g := (continuous_const.sub
    (continuous_const.mul Real.continuous_cos)).rpow_const fun _ ↦ Or.inr ha.le
  have he_ne : ∀ θ, e θ ≠ 0 := fun _ ↦ circleMap_ne_center one_ne_zero
  have he_zpow_d (k : ℤ) (θ : ℝ) :
      HasDerivAt (fun t ↦ e t ^ k) ((k : ℂ) * Complex.I * e θ ^ k) θ := by
    refine ((hasDerivAt_zpow k (e θ) (Or.inl (he_ne θ))).comp θ
      (hasDerivAt_circleMap 0 1 θ)).congr_deriv ?_
    rw [zpow_sub_one₀ (he_ne θ) k]
    linear_combination (k : ℂ) * Complex.I * e θ ^ k * inv_mul_cancel₀ (he_ne θ)
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * π), HasDerivAt F (H θ) θ := fun θ hθ ↦ by
    have hpos : 0 < 2 - 2 * Real.cos θ := by
      linarith [(Real.cos_le_one θ).lt_of_ne (mt (Real.cos_eq_one_iff_of_lt_of_lt
        (by linarith [hθ.1, Real.two_pi_pos]) hθ.2).mp hθ.1.ne')]
    have hg_r : HasDerivAt g (a * (2 - 2 * Real.cos θ) ^ (a - 1) * (2 * Real.sin θ)) θ :=
      (((Real.hasDerivAt_rpow_const (p := a) (Or.inl hpos.ne')).comp θ
        (((Real.hasDerivAt_cos θ).const_mul 2).const_sub 2)).congr_deriv
        (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by dsimp [g])
    refine (hg_r.ofReal_comp.mul ((he_zpow_d m θ).sub (he_zpow_d (m + 1) θ))).congr_deriv ?_
    have h_e_alg : (1 - e θ) * (2 * (Real.sin θ : ℂ)) =
        -Complex.I * (1 + e θ) * (2 - 2 * (Real.cos θ : ℂ)) := by
      rw [show e θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I by
        simp only [e, circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]]
      linear_combination -2 * Complex.I * (by exact_mod_cast Real.sin_sq_add_cos_sq θ :
          (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1) +
        2 * (1 - (Real.cos θ : ℂ)) * (Real.sin θ : ℂ) * (by simp : Complex.I ^ 2 + 1 = 0)
    have hrpow_c :
        (((2 - 2 * Real.cos θ) ^ (a - 1) : ℝ) : ℂ) * (2 - 2 * (Real.cos θ : ℂ)) = (g θ : ℂ) := by
      exact_mod_cast (show ((2 - 2 * Real.cos θ) ^ (a - 1) : ℝ) * (2 - 2 * (Real.cos θ)) = g θ by
        dsimp [g]; rw [Real.rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne'])
    have he_pow : e θ ^ (m + 1) = e θ ^ m * e θ := zpow_add_one₀ (he_ne θ) m
    have htrig : ((a * (2 - 2 * Real.cos θ) ^ (a - 1) * (2 * Real.sin θ) : ℝ) : ℂ) *
          (e θ ^ m - e θ ^ (m + 1)) = -Complex.I * (a : ℂ) * (g θ : ℂ) * (1 + e θ) * e θ ^ m := by
      rw [he_pow, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      calc (a : ℂ) * (((2 - 2 * Real.cos θ) ^ (a - 1) : ℝ) : ℂ) * (2 * (Real.sin θ : ℂ)) *
            (e θ ^ m - e θ ^ m * e θ)
        _ = (a : ℂ) * (((2 - 2 * Real.cos θ) ^ (a - 1) : ℝ) : ℂ) *
            ((1 - e θ) * (2 * (Real.sin θ : ℂ))) * e θ ^ m := by ring
        _ = (a : ℂ) * ((((2 - 2 * Real.cos θ) ^ (a - 1) : ℝ) : ℂ) * (2 - 2 * (Real.cos θ : ℂ))) *
            (-Complex.I * (1 + e θ)) * e θ ^ m := by rw [h_e_alg]; ring
        _ = -Complex.I * (a : ℂ) * (g θ : ℂ) * (1 + e θ) * e θ ^ m := by rw [hrpow_c]; ring
    dsimp only [Pi.sub_apply, H]; rw [htrig, he_pow]; push_cast; ring
  have he_z (k : ℤ) : Continuous fun θ ↦ e θ ^ k :=
    (continuous_circleMap 0 1).zpow₀ k fun θ ↦ Or.inl (he_ne θ)
  have hint (k : ℤ) : IntervalIntegrable (fun θ ↦ (g θ : ℂ) * e θ ^ k) volume 0 (2 * π) :=
    ((Complex.continuous_ofReal.comp hg_cont).mul (he_z k)).intervalIntegrable 0 (2 * π)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.two_pi_pos.le
    ((Complex.continuous_ofReal.comp hg_cont).mul ((he_z m).sub (he_z (m + 1)))).continuousOn
    hderiv ((((hint m).const_mul (Complex.I * ((m : ℂ) - a))).sub
      ((hint (m + 1)).const_mul (Complex.I * ((m : ℂ) + 1 + a)))).congr
      fun θ _ ↦ by dsimp [H]; ring)
  have hmom (k : ℤ) :
      ∫ θ in (0 : ℝ)..2 * π, (g θ : ℂ) * e θ ^ k = (2 * π : ℂ) * singleZeroMoment a k := by
    rw [singleZeroMoment_def, Real.circleAverage_def, Complex.real_smul,
      show ∫ θ in (0 : ℝ)..2 * π, (g θ : ℂ) * e θ ^ k = ∫ θ in (0 : ℝ)..2 * π,
        ((‖1 - circleMap 0 1 θ‖ ^ (2 * a) : ℝ) : ℂ) * (circleMap 0 1 θ) ^ k from
        intervalIntegral.integral_congr fun θ _ ↦ by
          have hsq : ‖1 - circleMap 0 1 θ‖ ^ 2 = 2 - 2 * Real.cos θ := by
            rw [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.normSq_eq_norm_sq,
              Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
              Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
            have := Real.sin_sq_add_cos_sq θ; nlinarith
          dsimp only [g, e]
          rw [show (2 : ℝ) * a = ((2 : ℕ) : ℝ) * a by norm_num, Real.rpow_mul (norm_nonneg _),
            Real.rpow_natCast, hsq]]
    push_cast; field_simp [show (2 * π : ℂ) ≠ 0 by exact_mod_cast Real.two_pi_pos.ne']
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, H] at hftc
  simp_rw [mul_assoc Complex.I, mul_sub (g _ : ℂ), mul_left_comm (g _ : ℂ)] at hftc
  rw [← mul_sub (g (2 * π) : ℂ), ← mul_sub (g 0 : ℂ),
    show (g (2 * π) : ℂ) * (e (2 * π) ^ m - e (2 * π) ^ (m + 1)) = 0 by
      dsimp only [g]; rw [Real.cos_two_pi, mul_one, sub_self, Real.zero_rpow ha.ne']; simp,
    show (g 0 : ℂ) * (e 0 ^ m - e 0 ^ (m + 1)) = 0 by simp [g, Real.zero_rpow ha.ne'], sub_zero,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hint m).const_mul _) ((hint (m + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hmom m, hmom (m + 1)] at hftc
  have h0 : Complex.I * (2 * π : ℂ) * (((m : ℂ) - a) * singleZeroMoment a m -
      ((m : ℂ) + 1 + a) * singleZeroMoment a (m + 1)) = 0 := by linear_combination hftc
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
    (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.two_pi_pos.ne')))).symm

private lemma singleZeroMoment_nat_mul_prod {a : ℝ} (ha : 0 < a) (d : ℕ) :
    (∏ r ∈ range d, ((a : ℂ) + r + 1)) * singleZeroMoment a d =
      (∏ r ∈ range d, ((r : ℂ) - a)) * singleZeroMoment a 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prod_range_succ, prod_range_succ, Nat.cast_add, Nat.cast_one]
    have hrec := singleZeroMoment_succ ha d
    rw [show (((d : ℤ) : ℂ) + 1 + a) = (a : ℂ) + d + 1 by push_cast; ring,
      show (((d : ℤ) : ℂ) - a) = (d : ℂ) - a by push_cast; ring] at hrec
    rw [mul_assoc, hrec]
    calc (∏ r ∈ range d, ((a : ℂ) + r + 1)) * (((d : ℂ) - a) * singleZeroMoment a d)
      _ = ((∏ r ∈ range d, ((a : ℂ) + r + 1)) * singleZeroMoment a d) * ((d : ℂ) - a) := by ring
      _ = _ := by rw [ih]; ring

private lemma singleZeroMoment_int_mul_prod {a : ℝ} (ha : 0 < a) (m : ℤ) :
    (∏ r ∈ range m.natAbs, ((a : ℂ) + r + 1)) * singleZeroMoment a m =
      (∏ r ∈ range m.natAbs, ((r : ℂ) - a)) * singleZeroMoment a 0 := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hm; simpa using singleZeroMoment_nat_mul_prod ha d
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    rw [show m = -(d : ℤ) by omega, singleZeroMoment_neg, Int.natAbs_neg, Int.natAbs_natCast]
    exact singleZeroMoment_nat_mul_prod ha d

/-! ### Section 3.1.2: Hardy Symbol `(1 - z)^a` and Theorem 3.1(a) -/

private lemma continuousAt_one_sub_cpow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContinuousAt (fun w : ℂ ↦ (1 - w) ^ (a : ℂ)) z :=
  (Complex.continuousAt_cpow_const_of_re_pos (z := 1 - z) (w := (a : ℂ))
    (Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]))
    (by simpa using ha)).comp (continuousAt_const.sub continuousAt_id)

/-- Continuity of `t ↦ (1 - toCircle t)^a` on `UnitAddCircle` for `a > 0`. -/
theorem continuous_one_sub_circle_cpow {a : ℝ} (ha : 0 < a) :
    Continuous fun t : AddCircle (1 : ℝ) ↦ (1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (continuousAt_one_sub_cpow ha (by simp)).comp
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).continuousAt

/-- The bounded symbol `t ↦ (1 - toCircle t)^a` in `L∞(UnitAddCircle)`. -/
def singleZeroSymbol (a : ℝ) (ha : 0 < a) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp (∞ : ℝ≥0∞) AddCircle.haarAddCircle ℂ
    ⟨fun t ↦ (1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ), continuous_one_sub_circle_cpow ha⟩

/-- Definitional unfolding of `singleZeroSymbol`. -/
theorem singleZeroSymbol_def (a : ℝ) (ha : 0 < a) : singleZeroSymbol a ha =
    ContinuousMap.toLp (∞ : ℝ≥0∞) AddCircle.haarAddCircle ℂ
      ⟨fun t ↦ (1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ),
        continuous_one_sub_circle_cpow ha⟩ := (rfl)

/-- Almost everywhere evaluation of `singleZeroSymbol a ha`. -/
theorem coeFn_singleZeroSymbol (a : ℝ) (ha : 0 < a) :
    (singleZeroSymbol a ha : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ (1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ) :=
  ContinuousMap.coeFn_toLp (p := (∞ : ℝ≥0∞)) AddCircle.haarAddCircle _

private lemma circleAverage_pow_mul_one_sub_cpow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.circleAverage (fun z : ℂ ↦ z ^ n * (1 - z) ^ (a : ℂ)) 0 1 = if n = 0 then 1 else 0 := by
  let f : ℂ → ℂ := fun z ↦ z ^ n * (1 - z) ^ (a : ℂ)
  let rSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_bnds (k : ℕ) : 0 < rSeq k ∧ rSeq k < 1 := by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by dsimp [rSeq]; linarith [one_div_le_one_div_of_le two_pos hk],
      by dsimp [rSeq]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 2)]⟩
  have hf_diff {r : ℝ} (hr1 : r < 1) : DifferentiableOn ℂ f (Metric.closedBall 0 r) :=
    fun z hz ↦ by
      have hz_norm : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hre : 0 < (1 - z).re := by
        rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]
      exact ((differentiableAt_id.pow n).mul ((differentiableAt_const (1 : ℂ)).sub
        differentiableAt_id |>.cpow_const (Or.inl hre))).differentiableWithinAt
  have hr_eq (k : ℕ) : Real.circleAverage f 0 (rSeq k) = if n = 0 then 1 else 0 := by
    rw [Real.circleAverage_eq_circleIntegral (hr_bnds k).1.ne']
    have hci := (((hf_diff (hr_bnds k).2).mono Metric.closure_ball_subset_closedBall).diffContOnCl
      ).two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self (hr_bnds k).1)
    simp only [sub_zero] at hci ⊢; rw [hci]; cases n <;> simp [f]
  have hr_lim : Filter.Tendsto rSeq Filter.atTop (𝓝 1) := by
    simpa [rSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hint_lim : Filter.Tendsto
      (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 (rSeq k) θ)) Filter.atTop
      (𝓝 (∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 1 θ))) := by
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ) ^ a) ?_
      continuous_const.integrableOn_Ioc ?_ ?_
    · exact fun k ↦ ((continuous_circleMap 0 (rSeq k) |>.pow n).mul
        (continuous_iff_continuousAt.mpr fun _ ↦ (continuousAt_one_sub_cpow ha (by
          rw [norm_circleMap_zero, abs_of_pos (hr_bnds k).1]; exact (hr_bnds k).2.le)).comp
          (continuous_circleMap 0 (rSeq k)).continuousAt)).aestronglyMeasurable
    · refine fun k ↦ Filter.Eventually.of_forall fun θ ↦ ?_
      have hz_norm : ‖circleMap 0 (rSeq k) θ‖ ≤ 1 := by
        rw [norm_circleMap_zero, abs_of_pos (hr_bnds k).1]; exact (hr_bnds k).2.le
      have h1z : ‖1 - circleMap 0 (rSeq k) θ‖ ≤ 2 := by
        linarith [norm_sub_le (1 : ℂ) (circleMap 0 (rSeq k) θ), norm_one (α := ℂ)]
      dsimp only [f]; rw [norm_mul, norm_pow, Complex.norm_cpow_real]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_norm n)
        (Real.rpow_le_rpow (norm_nonneg _) h1z ha.le) (by positivity) (by positivity)).trans_eq
        (by simp)
    · refine Filter.Eventually.of_forall fun θ ↦ ?_
      have hmap : Filter.Tendsto (fun k : ℕ ↦ circleMap 0 (rSeq k) θ) Filter.atTop
          (𝓝 (circleMap 0 1 θ)) := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim).mul_const _
      exact ((continuousAt_id.pow n).mul
        (continuousAt_one_sub_cpow ha (by simp))).tendsto.comp hmap
  refine tendsto_nhds_unique
    (by simpa only [Real.circleAverage_def] using tendsto_const_nhds.smul hint_lim)
    (tendsto_const_nhds.congr fun k ↦ (hr_eq k).symm)

private lemma hardyBasis_zero_eq :
    (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      fourierLp (T := 1) 2 0 := by
  rw [TauCeti.coe_hardyBasis 0, coe_fourierBasis, Nat.cast_zero]

/-- The symbol `(1 - z)^a` lies in `TauCeti.hardySubmodule` when multiplied by `hardyBasis 0`. -/
theorem singleZeroSymbol_mem_hardySubmodule (a : ℝ) (ha : 0 < a) :
    (singleZeroSymbol a ha • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∈
      TauCeti.hardySubmodule := by
  rw [TauCeti.mem_hardySubmodule_iff]; intro n hn
  rw [TauCeti.coe_hardyBasis, TauCeti.fourierCoeff_smul_fourierBasis, Nat.cast_zero, sub_zero,
    fourierCoeff_congr_ae (coeFn_singleZeroSymbol a ha), fourierCoeff]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n); have hm_pos : m ≠ 0 := by omega
  rw [show (∫ t : AddCircle (1 : ℝ),
        fourier (-n) t • (1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ) ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle (1 : ℝ), (AddCircle.toCircle t : ℂ) ^ m *
        (1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ) ∂AddCircle.haarAddCircle from
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        have hfour : (fourier (-n) t : ℂ) = ((AddCircle.toCircle t ^ m : Circle) : ℂ) := by
          rw [hm, fourier_apply, ← AddCircle.toCircle_nsmul]
          exact congrArg (fun x : Circle ↦ (x : ℂ))
            (congrArg AddCircle.toCircle (Nat.cast_smul_eq_nsmul ℤ m t))
        simp only [smul_eq_mul, hfour, Circle.coe_pow])]
  exact (integral_haarAddCircle_toCircle (fun z : ℂ ↦ z ^ m * (1 - z) ^ (a : ℂ))).trans
    (by rw [circleAverage_pow_mul_one_sub_cpow ha m, ite_eq_right hm_pos])

/-- Multiplication by `(1 - z)^a` as a `ℂ`-linear map `ℂ[X] →ₗ[ℂ] TauCeti.HardySpace`. -/
def singleZeroMul (a : ℝ) (ha : 0 < a) : ℂ[X] →ₗ[ℂ] TauCeti.HardySpace :=
  hardySymbolMul (singleZeroSymbol a ha) (singleZeroSymbol_mem_hardySubmodule a ha)

/-- Definitional unfolding of `singleZeroMul`. -/
theorem singleZeroMul_def (a : ℝ) (ha : 0 < a) : singleZeroMul a ha =
    hardySymbolMul (singleZeroSymbol a ha) (singleZeroSymbol_mem_hardySubmodule a ha) := (rfl)

private lemma singleZeroMul_coe_ae (a : ℝ) (ha : 0 < a) (p : ℂ[X]) :
    (singleZeroMul a ha p : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ p.eval (AddCircle.toCircle t : ℂ) * (1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, TauCeti.hardySubmodule.coe_add]
    filter_upwards [Lp.coeFn_add (singleZeroMul a ha p : Lp ℂ 2 _)
      (singleZeroMul a ha q : Lp ℂ 2 _), ihp, ihq] with t ht hp hq
    rw [ht, Pi.add_apply, hp, hq, eval_add]; ring
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, TauCeti.hardySubmodule.coe_smul]
    have hx : (singleZeroMul a ha (X ^ k) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
        fourierLp (T := 1) ∞ (k : ℤ) • (singleZeroSymbol a ha •
          (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
      rw [singleZeroMul_def, hardySymbolMul_X_pow]
    filter_upwards [Lp.coeFn_smul c (singleZeroMul a ha (X ^ k) : Lp ℂ 2 _),
      TauCeti.coeFn_fourierLp_smul (T := 1) (k : ℤ) (singleZeroSymbol a ha •
        (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))),
      Lp.coeFn_lpSMul (r := 2) (singleZeroSymbol a ha)
        (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      coeFn_fourierLp (T := 1) 2 0, coeFn_singleZeroSymbol a ha] with t ht1 ht2 ht3 ht5 ht6
    rw [ht1, Pi.smul_apply, smul_eq_mul, hx, ht2, ht3, Pi.smul_apply', smul_eq_mul,
      hardyBasis_zero_eq, ht5, ht6, fourier_zero]
    simp only [mul_one, fourier_apply, AddCircle.toCircle_zsmul, zpow_natCast, Circle.coe_pow,
      eval_smul, eval_pow, eval_X, smul_eq_mul]; ring

/-- Isometric identification of `singleZeroMul a ha` inner products with
`circlePolyInner (singleZeroMeasure a)`. -/
theorem inner_singleZeroMul_eq (a : ℝ) (ha : 0 < a) (p q : ℂ[X]) :
    inner ℂ (singleZeroMul a ha p) (singleZeroMul a ha q) =
      circlePolyInner (singleZeroMeasure a) q p := by
  change inner ℂ (singleZeroMul a ha p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    (singleZeroMul a ha q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = _
  rw [L2.inner_def, show (∫ t : AddCircle (1 : ℝ),
      inner ℂ ((singleZeroMul a ha p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
        ((singleZeroMul a ha q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
        ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle (1 : ℝ), ((‖1 - (AddCircle.toCircle t : ℂ)‖ ^ (2 * a) : ℝ) : ℂ) *
        (q.eval (AddCircle.toCircle t : ℂ) *
          starRingEnd ℂ (p.eval (AddCircle.toCircle t : ℂ))) ∂AddCircle.haarAddCircle from
    integral_congr_ae (by
      filter_upwards [singleZeroMul_coe_ae a ha p, singleZeroMul_coe_ae a ha q] with t hp hq
      rw [hp, hq, RCLike.inner_apply', map_mul]
      have hnormSq : starRingEnd ℂ ((1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ)) *
          (1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ) =
          ((‖1 - (AddCircle.toCircle t : ℂ)‖ ^ (2 * a) : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.norm_cpow_real, ← Complex.ofReal_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_comm]
      linear_combination (q.eval (AddCircle.toCircle t : ℂ) *
        starRingEnd ℂ (p.eval (AddCircle.toCircle t : ℂ))) * hnormSq),
    integral_haarAddCircle_toCircle (fun ζ : ℂ ↦
      ((‖1 - ζ‖ ^ (2 * a) : ℝ) : ℂ) * (q.eval ζ * starRingEnd ℂ (p.eval ζ))),
    ← circlePolyInner_singleZeroMeasure_eq ha]

/-- Inner product of `TauCeti.hardyBasis 0` with `singleZeroMul a ha (X ^ j)`. -/
theorem inner_hardyBasis_zero_singleZeroMul_X_pow (a : ℝ) (ha : 0 < a) (j : ℕ) :
    inner ℂ (TauCeti.hardyBasis 0) (singleZeroMul a ha (X ^ j)) = if j = 0 then 1 else 0 := by
  change inner ℂ (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    (singleZeroMul a ha (X ^ j) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = _
  rw [L2.inner_def, show (∫ t : AddCircle (1 : ℝ),
      inner ℂ ((TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
        ((singleZeroMul a ha (X ^ j) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
        ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle (1 : ℝ),
        (AddCircle.toCircle t : ℂ) ^ j * (1 - (AddCircle.toCircle t : ℂ)) ^ (a : ℂ)
        ∂AddCircle.haarAddCircle from integral_congr_ae (by
      filter_upwards [coeFn_fourierLp (T := 1) 2 0, singleZeroMul_coe_ae a ha (X ^ j)] with
        t ht5 hxj
      rw [hardyBasis_zero_eq, ht5, hxj, RCLike.inner_apply', fourier_zero]; simp),
    integral_haarAddCircle_toCircle (fun z : ℂ ↦ z ^ j * (1 - z) ^ (a : ℂ)),
    circleAverage_pow_mul_one_sub_cpow ha j]

/-- Multiplication by `(1 - z)^a` is injective on `ℂ[X]`. -/
theorem singleZeroMul_injective (a : ℝ) (ha : 0 < a) :
    Function.Injective (singleZeroMul a ha) := by
  have : IsFiniteMeasure (singleZeroMeasure a) := isFiniteMeasure_singleZeroMeasure ha
  intro p q hpq; have hinner : circlePolyInner (singleZeroMeasure a) (p - q) (p - q) = 0 := by
    rw [← inner_singleZeroMul_eq a ha (p - q) (p - q), map_sub, hpq, sub_self, inner_zero_left]
  exact sub_eq_zero.mp ((circlePolyInner_self_eq_zero_iff
    (infinite_support_singleZeroMeasure ha) (p - q)).mp hinner)

/-- Simplified form of `opaPoly (singleZeroMeasure a) 1 n`. -/
theorem opaPoly_singleZeroMeasure_one (a : ℝ) (n : ℕ) : opaPoly (singleZeroMeasure a) 1 n =
    C ((opucNormSq (singleZeroMeasure a) n : ℂ)⁻¹) * opucPhiStar (singleZeroMeasure a) n := by
  rw [opaPoly_def, map_one, one_div]

/-- Theorem 3.1(a): `p` is the unique `n`-th Optimal Polynomial Approximant to `(1 - z)^(-a)`
in `TauCeti.HardySpace` iff `p = opaPoly (singleZeroMeasure a) 1 n`. -/
theorem isOPA_singleZeroMul_iff {a : ℝ} (ha : 0 < a) (n : ℕ) (p : ℂ[X]) :
    IsOPA (singleZeroMul a ha) n p ↔ p = opaPoly (singleZeroMeasure a) 1 n := by
  have : IsFiniteMeasure (singleZeroMeasure a) := isFiniteMeasure_singleZeroMeasure ha
  have hopa := isOPA_opaPoly (singleZeroMul a ha) (infinite_support_singleZeroMeasure ha) 1
    (inner_singleZeroMul_eq a ha) (inner_hardyBasis_zero_singleZeroMul_X_pow a ha) n
  exact ⟨fun hp ↦ isOPA_unique _ (singleZeroMul_injective a ha) hp hopa, fun h ↦ h ▸ hopa⟩

/-! ### Section 3.1.3: Non-Classical Jacobi OPUC, ODE `\eqref{ODEIsmail}`, and Simple Zeros -/

/-- Shifted non-classical Jacobi polynomial `P_n^{(2a, -n - a)}(2 X - 1)`. -/
def singleZeroJacobiPoly (a : ℝ) (n : ℕ) : ℂ[X] :=
  (jacobiPoly ℂ (2 * a) (-(n : ℂ) - a) n).comp (C 2 * X - 1)

/-- Definitional unfolding of `singleZeroJacobiPoly`. -/
theorem singleZeroJacobiPoly_def (a : ℝ) (n : ℕ) :
    singleZeroJacobiPoly a n = (jacobiPoly ℂ (2 * a) (-(n : ℂ) - a) n).comp (C 2 * X - 1) := (rfl)

private lemma singleZeroJacobiPoly_eq_shifted (a : ℝ) (n : ℕ) :
    singleZeroJacobiPoly a n = shiftedJacobiPoly ℂ (1 - (n : ℂ) - a) (2 * (a : ℂ) + 1) n := by
  rw [singleZeroJacobiPoly_def, shiftedJacobiPoly_def]; congr 1; congr 1 <;> ring

private lemma singleZeroJacobiPoly_eq_sum_pow_X (a : ℝ) (n : ℕ) : singleZeroJacobiPoly a n =
    ∑ j ∈ range (n + 1), C ((-1 : ℂ) ^ (n - j) * Ring.choose (-(a : ℂ)) (n - j) *
      Ring.choose ((a : ℂ) + j) j) * X ^ j := by
  rw [singleZeroJacobiPoly_eq_shifted, shiftedJacobiPoly_eq_sum_pow_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
  rw [show (1 - (n : ℂ) - a) + n - 1 = -(a : ℂ) by ring,
    show (1 - (n : ℂ) - a) + (2 * (a : ℂ) + 1) + n + j - 2 = (a : ℂ) + j by ring]

/-- Leading `X^n` coefficient of `singleZeroJacobiPoly a n` is `Ring.choose ((a : ℂ) + n) n`. -/
theorem coeff_singleZeroJacobiPoly_self (a : ℝ) (n : ℕ) :
    (singleZeroJacobiPoly a n).coeff n = Ring.choose ((a : ℂ) + n) n := by
  rw [singleZeroJacobiPoly_eq_shifted, coeff_shiftedJacobiPoly_self]; congr 1; ring

/-- Degree upper bound `(singleZeroJacobiPoly a n).degree ≤ n`. -/
theorem degree_singleZeroJacobiPoly_le (a : ℝ) (n : ℕ) :
    (singleZeroJacobiPoly a n).degree ≤ (n : WithBot ℕ) := by
  rw [singleZeroJacobiPoly_eq_sum_pow_X]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ (degree_mul_le _ _).trans ?_)
  exact (add_le_add degree_C_le (degree_X_pow_le j)).trans
    (by simpa using WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

private lemma choose_succ_mul (r : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * Ring.choose r (k + 1) = Ring.choose r k * (r - k) := by
  have h := Ring.choose_smul_choose r (k := k) (n := k + 1) (Nat.le_succ k)
  rw [show (k + 1).choose k = k + 1 by
      rw [← Nat.choose_symm (Nat.le_succ k), show k + 1 - k = 1 by omega, Nat.choose_one_right],
    nsmul_eq_mul, Nat.add_sub_cancel_left, Ring.choose_one_right, Nat.cast_add, Nat.cast_one] at h
  exact h

private lemma factorial_mul_choose_eq_prod (r : ℂ) (n : ℕ) :
    (n ! : ℂ) * Ring.choose r n = ∏ k ∈ range n, (r - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm ((n : ℂ) + 1), mul_assoc, choose_succ_mul, ← mul_assoc, ih, prod_range_succ]

/-- For `a > 0`, `Ring.choose ((a : ℂ) + n) n ≠ 0`. -/
theorem choose_add_nat_ne_zero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Ring.choose ((a : ℂ) + n) n ≠ 0 := by
  intro h0; have h := factorial_mul_choose_eq_prod ((a : ℂ) + n) n; rw [h0, mul_zero] at h
  refine Finset.prod_ne_zero_iff.mpr (fun k hk ↦ ?_) h.symm
  have hk_lt : (k : ℝ) < n := by exact_mod_cast Finset.mem_range.mp hk
  exact_mod_cast (by linarith : (0 : ℝ) < a + n - k).ne'

private lemma choose_neg_real_ne_zero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Ring.choose (-(a : ℂ)) n ≠ 0 := by
  intro h0; have h := factorial_mul_choose_eq_prod (-(a : ℂ)) n; rw [h0, mul_zero] at h
  refine Finset.prod_ne_zero_iff.mpr (fun k _ ↦ ?_) h.symm
  exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) k] : -(a : ℝ) - k < 0).ne

private lemma iteratedDeriv_zpow_int (m : ℤ) :
    ∀ (k : ℕ) {z : ℂ}, z ≠ 0 →
      iteratedDeriv k (fun w : ℂ ↦ w ^ m) z = (∏ j ∈ range k, ((m : ℂ) - j)) * z ^ (m - k) := by
  intro k; induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz; have hev : iteratedDeriv k (fun w : ℂ ↦ w ^ m) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (∏ j ∈ range k, ((m : ℂ) - j)) * w ^ (m - k) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun _ hw ↦ ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((hasDerivAt_zpow (m - k) z (Or.inl hz)).const_mul _).deriv, prod_range_succ,
      show m - ((k + 1 : ℕ) : ℤ) = m - k - 1 by push_cast; ring]; push_cast; ring

private lemma iteratedDeriv_one_sub_pow (m j : ℕ) (z : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ (1 - w) ^ m) z =
      (-1 : ℂ) ^ j * (j ! : ℂ) * Ring.choose (m : ℂ) j * (1 - z) ^ (m - j) := by
  have h1 := congrFun (iteratedDeriv_comp_const_sub j (fun u : ℂ ↦ u ^ m) 1) z
  simp only [smul_eq_mul, iteratedDeriv_pow] at h1
  rw [h1, show (m.descFactorial j : ℂ) = (j ! : ℂ) * Ring.choose (m : ℂ) j by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Ring.choose_natCast]; push_cast; ring]; ring

private lemma contDiffAt_zpow_int (m : ℤ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℂ n (fun w : ℂ ↦ w ^ m) z :=
  (DifferentiableOn.contDiffOn (fun _ hw ↦ (differentiableAt_zpow.mpr
    (Or.inl hw)).differentiableWithinAt) isOpen_compl_singleton).contDiffAt
    (isOpen_compl_singleton.mem_nhds hz) |>.of_le le_top

private lemma rodrigues_singleZeroJacobiPoly (N n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (-1 : ℂ) ^ n * z ^ (N + 1 + n) *
        iteratedDeriv n (fun w : ℂ ↦ w ^ (-((N + 1 : ℕ) : ℤ)) * (1 - w) ^ (2 * (N + 1) + n)) z =
      (n ! : ℂ) * (1 - z) ^ (2 * (N + 1)) * (singleZeroJacobiPoly (N + 1 : ℝ) n).eval z := by
  let f₁ : ℂ → ℂ := fun w ↦ (1 - w) ^ (2 * (N + 1) + n)
  let f₂ : ℂ → ℂ := fun w ↦ w ^ (-((N + 1 : ℕ) : ℤ))
  have hf₁ : ContDiffAt ℂ n f₁ z := ((contDiffAt_const.sub contDiffAt_id).pow _).of_le le_top
  rw [show (fun w : ℂ ↦ w ^ (-((N + 1 : ℕ) : ℤ)) * (1 - w) ^ (2 * (N + 1) + n)) = f₁ * f₂ from
      funext fun _ ↦ mul_comm _ _,
    iteratedDeriv_mul hf₁ (contDiffAt_zpow_int (-((N + 1 : ℕ) : ℤ)) n hz),
    singleZeroJacobiPoly_def, jacobiPoly_def]
  simp only [eval_comp, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_finsetSum,
    eval_pow]; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDeriv_one_sub_pow (2 * (N + 1) + n) j z,
    iteratedDeriv_zpow_int (-((N + 1 : ℕ) : ℤ)) (n - j) hz]
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [← factorial_mul_choose_eq_prod (-((N + 1 : ℕ) : ℂ)) (n - j),
    show (2 : ℂ)⁻¹ * (2 * z - 1 - 1) = -(1 - z) by ring,
    show (2 : ℂ)⁻¹ * (2 * z - 1 + 1) = z by ring, neg_pow (1 - z),
    show (1 - z) ^ (2 * (N + 1) + n - j) = (1 - z) ^ (2 * (N + 1)) * (1 - z) ^ (n - j) by
      rw [show 2 * (N + 1) + n - j = 2 * (N + 1) + (n - j) by omega, pow_add],
    show (2 * ((N + 1 : ℝ)) : ℂ) = 2 * ((N + 1 : ℕ) : ℂ) by push_cast; ring,
    show (-(n : ℂ) - ((N + 1 : ℝ)) + n : ℂ) = -((N + 1 : ℕ) : ℂ) by push_cast; ring,
    show (((2 * (N + 1) + n : ℕ) : ℂ)) = 2 * ((N + 1 : ℕ) : ℂ) + n by push_cast; ring,
    ← (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn :
      (n.choose j : ℂ) * (j ! : ℂ) * ((n - j)! : ℂ) = (n ! : ℂ)),
    ← (by rw [← pow_add, show n + j = (n - j) + 2 * j by omega, pow_add, pow_mul]; simp :
      (-1 : ℂ) ^ n * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (n - j)),
    ← (by rw [← zpow_natCast z (N + 1 + n), ← zpow_add₀ hz,
        show (((N + 1 + n : ℕ) : ℤ) + (-((N + 1 : ℕ) : ℤ) - ((n - j : ℕ) : ℤ))) = (j : ℤ) by
          omega, zpow_natCast] :
      z ^ (N + 1 + n) * z ^ (-((N + 1 : ℕ) : ℤ) - ((n - j : ℕ) : ℤ)) = z ^ j)]; ring

private lemma circlePolyInner_singleZeroJacobiPoly_nat_eq_zero (N n k : ℕ) (hk : k < n) :
    circlePolyInner (singleZeroMeasure (N + 1 : ℝ)) (singleZeroJacobiPoly (N + 1 : ℝ) n)
      (X ^ k) = 0 := by
  have ha : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let M : ℕ := 2 * (N + 1) + n; let g : ℂ → ℂ := fun w ↦ w ^ (-((N + 1 : ℕ) : ℤ)) * (1 - w) ^ M
  let g_sum : ℂ → ℂ := fun w ↦ ∑ r ∈ range (M + 1),
    ((-1 : ℂ) ^ r * (M.choose r : ℂ)) * w ^ ((r : ℤ) - ((N + 1 : ℕ) : ℤ))
  have hg_eq {w : ℂ} (hw : w ≠ 0) : g w = g_sum w := by
    dsimp only [g, g_sum]; rw [sub_eq_add_neg, add_comm 1 (-w), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [one_pow, mul_one, neg_pow w, ← zpow_natCast w r]
    rw [← mul_assoc, mul_left_comm (w ^ _), ← zpow_add₀ hw,
      show -((N + 1 : ℕ) : ℤ) + r = (r : ℤ) - ((N + 1 : ℕ) : ℤ) by ring]; ring
  have hg_avg : Real.circleAverage (fun ζ : ℂ ↦ ζ ^ (n - k) * iteratedDeriv n g ζ) 0 1 = 0 := by
    let F : ℕ → ℂ → ℂ := fun r ζ ↦ (((-1 : ℂ) ^ r * (M.choose r : ℂ)) *
        ∏ j ∈ range n, (((r : ℤ) - ((N + 1 : ℕ) : ℤ) : ℂ) - j)) *
      ζ ^ ((r : ℤ) - ((N + 1 : ℕ) : ℤ) - k)
    have hsph : Set.EqOn (fun ζ : ℂ ↦ ζ ^ (n - k) * iteratedDeriv n g ζ)
        (∑ r ∈ range (M + 1), F r) (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
      rw [abs_one, Metric.mem_sphere, dist_zero_right] at hζ
      have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
      have hev : g =ᶠ[𝓝 ζ] g_sum :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hζ0) fun _ hw ↦ hg_eq hw
      dsimp only; rw [hev.iteratedDeriv_eq n]; dsimp only [g_sum]
      rw [← Finset.sum_fn, iteratedDeriv_sum (fun r _ ↦ contDiffAt_const.mul
        (contDiffAt_zpow_int _ n hζ0)), Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [iteratedDeriv_const_mul _ (contDiffAt_zpow_int _ n hζ0),
        iteratedDeriv_zpow_int _ n hζ0, ← zpow_natCast ζ (n - k)]
      simp only [Int.cast_sub, Int.cast_natCast]; dsimp only [F]
      calc ζ ^ ((n - k : ℕ) : ℤ) * (((-1 : ℂ) ^ r * (M.choose r : ℂ)) *
            ((∏ j ∈ range n, (((r : ℤ) - ((N + 1 : ℕ) : ℤ) : ℂ) - j)) *
              ζ ^ ((r : ℤ) - ((N + 1 : ℕ) : ℤ) - n)))
        _ = (((-1 : ℂ) ^ r * (M.choose r : ℂ)) *
              ∏ j ∈ range n, (((r : ℤ) - ((N + 1 : ℕ) : ℤ) : ℂ) - j)) *
            (ζ ^ ((n - k : ℕ) : ℤ) * ζ ^ ((r : ℤ) - ((N + 1 : ℕ) : ℤ) - n)) := by ring
        _ = _ := by rw [← zpow_add₀ hζ0]; congr 2; omega
    have hint_F : ∀ r ∈ range (M + 1), CircleIntegrable (F r) 0 1 := fun r _ ↦
      ContinuousOn.circleIntegrable zero_le_one (continuousOn_const.mul
        (continuousOn_id.zpow₀ _ fun ζ hζ ↦ Or.inl (by
          rw [Metric.mem_sphere, dist_zero_right] at hζ; dsimp only [id_eq]
          exact norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero))))
    rw [Real.circleAverage_congr_sphere hsph, Real.circleAverage_sum hint_F]
    refine Finset.sum_eq_zero fun r _ ↦ ?_; let m : ℤ := (r : ℤ) - ((N + 1 : ℕ) : ℤ)
    by_cases hm : 0 ≤ m ∧ m < n
    · have hprod0 : (∏ j ∈ range n, ((r : ℂ) - ((N : ℂ) + 1) - j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m.toNat < n))
          (by rw [show (m.toNat : ℂ) = (r : ℂ) - ((N : ℂ) + 1) by
            have hmt : (m.toNat : ℤ) = (r : ℤ) - ((N + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hm.1
            exact_mod_cast hmt, sub_self])
      simp [F, hprod0, Real.circleAverage_const]
    · have hFr : F r = (((-1 : ℂ) ^ r * (M.choose r : ℂ)) *
          ∏ j ∈ range n, (((r : ℤ) - ((N + 1 : ℕ) : ℤ) : ℂ) - j)) •
          fun ζ : ℂ ↦ ζ ^ (m - k) := rfl
      rw [hFr, Real.circleAverage_smul, Real.circleAverage_eq_circleIntegral one_ne_zero,
        show (∮ z in C(0, 1), (z - 0)⁻¹ • z ^ (m - k)) =
          ∮ z in C(0, 1), (z - 0) ^ (m - k - 1) from
          circleIntegral.integral_congr zero_le_one fun z hz ↦ by
            rw [Metric.mem_sphere, dist_zero_right] at hz
            have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
            rw [sub_zero, smul_eq_mul, zpow_sub_one₀ hz0, mul_comm],
        circleIntegral.integral_sub_zpow_of_ne (by omega : m - k - 1 ≠ -1), smul_zero, smul_zero]
  rw [circlePolyInner_singleZeroMeasure_eq ha]
  have hsph : Set.EqOn
      (fun ζ ↦ ((‖1 - ζ‖ ^ (2 * ((N : ℝ) + 1)) : ℝ) : ℂ) *
        ((singleZeroJacobiPoly (N + 1 : ℝ) n).eval ζ * starRingEnd ℂ ((X ^ k).eval ζ)))
      (fun ζ ↦ (-1 : ℂ) ^ (N + 1) * ((n ! : ℂ)⁻¹ * (-1 : ℂ) ^ n) *
        (ζ ^ (n - k : ℕ) * iteratedDeriv n g ζ)) (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
    rw [abs_one, Metric.mem_sphere, dist_zero_right] at hζ
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
    have hconj := starRingEnd_eq_inv_of_norm_one hζ
    have hnorm2 : (‖1 - ζ‖ ^ 2 : ℂ) = -(1 - ζ) ^ 2 * ζ⁻¹ := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one,
        hconj]; field_simp [hζ_ne]; ring
    have hdens : ((‖1 - ζ‖ ^ (2 * ((N : ℝ) + 1)) : ℝ) : ℂ) =
        (-1 : ℂ) ^ (N + 1) * ζ ^ (-((N + 1 : ℕ) : ℤ)) * (1 - ζ) ^ (2 * (N + 1)) := by
      rw [show 2 * ((N : ℝ) + 1) = ((2 * (N + 1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, hnorm2, mul_pow, neg_pow, ← pow_mul,
        inv_pow, ← zpow_natCast ζ (N + 1), ← zpow_neg]; ring
    have hrod' : (singleZeroJacobiPoly ((N : ℝ) + 1) n).eval ζ * (1 - ζ) ^ (2 * (N + 1)) =
        (n ! : ℂ)⁻¹ * (-1 : ℂ) ^ n * ζ ^ (N + 1 + n) * iteratedDeriv n g ζ := by
      have hrod := rodrigues_singleZeroJacobiPoly N n hζ_ne
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hn_ne]; linear_combination -hrod
    have hz_exp : ζ ^ (-((N + 1 : ℕ) : ℤ)) * ζ⁻¹ ^ k * ζ ^ (N + 1 + n) = ζ ^ (n - k : ℕ) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_add₀ hζ_ne,
        ← zpow_add₀ hζ_ne, ← zpow_natCast]; congr 1; omega
    simp only [eval_pow, eval_X, map_pow, hconj, hdens]; rw [← hz_exp]
    linear_combination (-1 : ℂ) ^ (N + 1) * ζ ^ (-((N + 1 : ℕ) : ℤ)) * ζ⁻¹ ^ k * hrod'
  rw [Real.circleAverage_congr_sphere hsph, show (fun ζ : ℂ ↦ (-1 : ℂ) ^ (N + 1) *
      ((n ! : ℂ)⁻¹ * (-1 : ℂ) ^ n) * (ζ ^ (n - k) * iteratedDeriv n g ζ)) =
      ((-1 : ℂ) ^ (N + 1) * ((n ! : ℂ)⁻¹ * (-1 : ℂ) ^ n)) •
        fun ζ ↦ ζ ^ (n - k) * iteratedDeriv n g ζ from rfl,
    Real.circleAverage_smul, hg_avg, smul_zero]

private def choosePoly (L : ℂ[X]) : ℕ → ℂ[X]
  | 0 => 1
  | m + 1 => C ((m + 1 : ℂ)⁻¹) * (L - C (m : ℂ)) * choosePoly L m

private lemma eval_choosePoly (L : ℂ[X]) (m : ℕ) (z : ℂ) :
    (choosePoly L m).eval z = Ring.choose (L.eval z) m := by
  induction m with
  | zero => simp [choosePoly]
  | succ m ih =>
    rw [choosePoly, eval_mul, eval_mul, eval_C, eval_sub, eval_C, ih]
    have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp [hm]; linear_combination (choose_succ_mul (L.eval z) m).symm

private def orthogInterpPoly (n k : ℕ) : ℂ[X] := ∑ j ∈ range (n + 1),
  C ((-1 : ℂ) ^ (n - j)) * choosePoly (-X) (n - j) * choosePoly (X + C (j : ℂ)) j *
    ((∏ r ∈ range ((j : ℤ) - k).natAbs, (C (r : ℂ) - X)) *
      ∏ r ∈ Ico ((j : ℤ) - k).natAbs (n + 1), (X + C ((r : ℂ) + 1)))

private lemma orthogInterpPoly_eval {a : ℝ} (ha : 0 < a) (n k : ℕ) (hk : k < n) :
    (∏ r ∈ range (n + 1), ((a : ℂ) + r + 1)) *
        circlePolyInner (singleZeroMeasure a) (singleZeroJacobiPoly a n) (X ^ k) =
      singleZeroMoment a 0 * (orthogInterpPoly n k).eval (a : ℂ) := by
  have : IsFiniteMeasure (singleZeroMeasure a) := isFiniteMeasure_singleZeroMeasure ha
  rw [singleZeroJacobiPoly_eq_sum_pow_X, circlePolyInner_sum_left, Finset.mul_sum,
    orthogInterpPoly, eval_finsetSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [circlePolyInner_C_mul_left, circlePolyInner_singleZeroMeasure_X_pow ha j k,
    ← Finset.prod_range_mul_prod_Ico (fun r ↦ (a : ℂ) + r + 1)
      (by omega : ((j : ℤ) - k).natAbs ≤ n + 1), mul_comm (∏ r ∈ range _, _)]
  simp only [eval_mul, eval_C, eval_neg, eval_X, eval_add, eval_prod, eval_sub, eval_choosePoly]
  calc ((∏ r ∈ Ico ((j : ℤ) - k).natAbs (n + 1), ((a : ℂ) + r + 1)) *
          ∏ r ∈ range ((j : ℤ) - k).natAbs, ((a : ℂ) + r + 1)) *
        ((-1 : ℂ) ^ (n - j) * Ring.choose (-(a : ℂ)) (n - j) * Ring.choose ((a : ℂ) + j) j *
          singleZeroMoment a ((j : ℤ) - k))
    _ = (∏ r ∈ Ico ((j : ℤ) - k).natAbs (n + 1), ((a : ℂ) + r + 1)) *
          ((-1 : ℂ) ^ (n - j) * Ring.choose (-(a : ℂ)) (n - j) * Ring.choose ((a : ℂ) + j) j) *
          ((∏ r ∈ range ((j : ℤ) - k).natAbs, ((a : ℂ) + r + 1)) *
            singleZeroMoment a ((j : ℤ) - k)) := by ring
    _ = _ := by rw [singleZeroMoment_int_mul_prod ha ((j : ℤ) - k)]; ring

/-- Orthogonality of `singleZeroJacobiPoly a n` to `X ^ k` (`k < n`) for all `a > 0`. -/
theorem circlePolyInner_singleZeroJacobiPoly_X_pow_eq_zero {a : ℝ} (ha : 0 < a) (n : ℕ)
    {k : ℕ} (hk : k < n) :
    circlePolyInner (singleZeroMeasure a) (singleZeroJacobiPoly a n) (X ^ k) = 0 := by
  have hQ_zero : orthogInterpPoly n k = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine (Set.infinite_range_of_injective fun (N₁ N₂ : ℕ) (h : ((N₁ : ℂ) + 1) = (N₂ : ℂ) + 1) ↦
      Nat.cast_injective (R := ℂ) (add_right_cancel h)).mono ?_
    rintro _ ⟨N : ℕ, rfl⟩; have haN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hprod := orthogInterpPoly_eval haN n k hk
    have horth := circlePolyInner_singleZeroJacobiPoly_nat_eq_zero N n k hk
    push_cast at hprod horth; rw [horth, mul_zero] at hprod
    exact (mul_eq_zero.mp hprod.symm).resolve_left (singleZeroMoment_zero_ne_zero haN)
  have heq := orthogInterpPoly_eval ha n k hk; rw [hQ_zero, eval_zero, mul_zero] at heq
  refine (mul_eq_zero.mp heq).resolve_left (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
  exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) r] : (0 : ℝ) < a + r + 1).ne'

/-- Theorem 3.1(b): for `a > 0`, `opucPhi (singleZeroMeasure a) n` is the normalized shifted
non-classical Jacobi polynomial `P_n^{(2a, -n - a)}(2 X - 1)`. -/
theorem opucPhi_singleZeroMeasure {a : ℝ} (ha : 0 < a) (n : ℕ) : opucPhi (singleZeroMeasure a) n =
    C ((Ring.choose ((a : ℂ) + n) n)⁻¹) * singleZeroJacobiPoly a n := by
  have : IsFiniteMeasure (singleZeroMeasure a) := isFiniteMeasure_singleZeroMeasure ha
  let q : ℂ[X] := C ((Ring.choose ((a : ℂ) + n) n)⁻¹) * singleZeroJacobiPoly a n
  have hcoeff_n : q.coeff n = 1 := by
    dsimp [q]; rw [coeff_C_mul, coeff_singleZeroJacobiPoly_self,
      inv_mul_cancel₀ (choose_add_nat_ne_zero ha n)]
  have hndeg : q.natDegree = n := le_antisymm
    (natDegree_le_of_degree_le ((degree_mul_le _ _).trans
      (by simpa using add_le_add degree_C_le (degree_singleZeroJacobiPoly_le a n))))
    (le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact one_ne_zero))
  have hq_monic : q.Monic := by rw [Monic, leadingCoeff, hndeg, hcoeff_n]
  refine (opucPhi_unique (infinite_support_singleZeroMeasure ha) hq_monic
    (by rw [degree_eq_natDegree hq_monic.ne_zero, hndeg]) fun k hk ↦ ?_).symm
  dsimp [q]; rw [circlePolyInner_C_mul_left,
    circlePolyInner_singleZeroJacobiPoly_X_pow_eq_zero ha n hk, mul_zero]

/-- Second-order ODE `\eqref{ODEIsmail}` for `singleZeroJacobiPoly a n`:
`X * (1 - X) * y'' + (C (1 - n - a) * (1 - X) - C (2a + 1) * X) * y' + C (n * (a + 1)) * y = 0`.
-/
theorem singleZeroJacobiPoly_ode (a : ℝ) (n : ℕ) :
    X * (1 - X) * (singleZeroJacobiPoly a n).derivative.derivative +
      (C (1 - (n : ℂ) - a) * (1 - X) - C (2 * (a : ℂ) + 1) * X) *
        (singleZeroJacobiPoly a n).derivative +
      C ((n : ℂ) * ((a : ℂ) + 1)) * singleZeroJacobiPoly a n = 0 := by
  let p := jacobiPoly ℂ (2 * a) (-(n : ℂ) - a) n
  have hp_ode := congrArg (·.comp (C 2 * X - 1)) (jacobiPoly_ode ℂ (2 * a) (-(n : ℂ) - a) n)
  rw [zero_comp] at hp_ode
  simp only [add_comp, mul_comp, sub_comp, one_comp, pow_comp, C_comp, X_comp] at hp_ode
  have hd1 : (singleZeroJacobiPoly a n).derivative = C 2 * p.derivative.comp (C 2 * X - 1) := by
    rw [singleZeroJacobiPoly_def, derivative_comp,
      show (C 2 * X - 1 : ℂ[X]).derivative = C 2 by simp, mul_comm]
  have hd2 : (singleZeroJacobiPoly a n).derivative.derivative =
      C 4 * p.derivative.derivative.comp (C 2 * X - 1) := by
    rw [hd1, derivative_C_mul, derivative_comp,
      show (C 2 * X - 1 : ℂ[X]).derivative = C 2 by simp, ← mul_assoc,
      show C (2 : ℂ) * C 2 = C 4 by rw [← map_mul]; norm_num]
  rw [show 1 - (C 2 * X - 1 : ℂ[X]) ^ 2 = C 4 * X * (1 - X) by
      rw [show (C (4 : ℂ) : ℂ[X]) = 4 from C_ofNat 4,
        show (C (2 : ℂ) : ℂ[X]) = 2 from C_ofNat 2]; ring,
    show C (-(n : ℂ) - a - 2 * a) - C (2 * a + (-(n : ℂ) - a) + 2) * (C 2 * X - 1) =
      C 2 * (C (1 - (n : ℂ) - a) * (1 - X) - C (2 * (a : ℂ) + 1) * X) by
      simp only [map_sub, map_add, map_neg, map_mul, map_ofNat, map_one]; ring,
    show C ((n : ℂ) * ((n : ℂ) + 2 * a + (-(n : ℂ) - a) + 1)) =
      C ((n : ℂ) * ((a : ℂ) + 1)) by congr 1; ring] at hp_ode
  rw [hd2, hd1, singleZeroJacobiPoly_def]; linear_combination hp_ode

/-- The monic OPUC `opucPhi (singleZeroMeasure a) n` satisfies ODE `\eqref{ODEIsmail}`. -/
theorem opucPhi_singleZeroMeasure_ode {a : ℝ} (ha : 0 < a) (n : ℕ) :
    let y := opucPhi (singleZeroMeasure a) n
    X * (1 - X) * y.derivative.derivative +
      (C (1 - (n : ℂ) - a) * (1 - X) - C (2 * (a : ℂ) + 1) * X) * y.derivative +
      C ((n : ℂ) * ((a : ℂ) + 1)) * y = 0 := by
  intro y; have hy := opucPhi_singleZeroMeasure ha n
  have hode := congrArg (C ((Ring.choose ((a : ℂ) + n) n)⁻¹) * ·) (singleZeroJacobiPoly_ode a n)
  rw [mul_zero] at hode; dsimp only [y]; rw [hy, derivative_C_mul, derivative_C_mul]
  linear_combination hode

/-- For `a > 0`, `opucPhi (singleZeroMeasure a) n` does not vanish at `0`. -/
theorem opucPhi_singleZeroMeasure_eval_zero_ne_zero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (opucPhi (singleZeroMeasure a) n).eval 0 ≠ 0 := by
  rw [opucPhi_singleZeroMeasure ha n, singleZeroJacobiPoly_def, eval_mul, eval_C, eval_comp,
    eval_sub, eval_mul, eval_C, eval_X, eval_one, mul_zero, zero_sub, eval_neg_one_jacobiPoly,
    show -(n : ℂ) - a + n = -(a : ℂ) by ring]
  exact mul_ne_zero (inv_ne_zero (choose_add_nat_ne_zero ha n))
    (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) (choose_neg_real_ne_zero ha n))

/-- For `a > 0`, `opucPhi (singleZeroMeasure a) n` does not vanish at `1`. -/
theorem opucPhi_singleZeroMeasure_eval_one_ne_zero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (opucPhi (singleZeroMeasure a) n).eval 1 ≠ 0 := by
  rw [opucPhi_singleZeroMeasure ha n, singleZeroJacobiPoly_def, eval_mul, eval_C, eval_comp,
    eval_sub, eval_mul, eval_C, eval_X, eval_one, mul_one,
    show (2 : ℂ) - 1 = 1 by norm_num, eval_one_jacobiPoly]
  exact mul_ne_zero (inv_ne_zero (choose_add_nat_ne_zero ha n))
    (by simpa using choose_add_nat_ne_zero (by linarith : (0 : ℝ) < 2 * a) n)

private lemma root_ne_zero_of_split {a : ℝ} (ha : 0 < a) {n : ℕ} {z : Fin n → ℂ}
    (hsplit : opucPhi (singleZeroMeasure a) n = ∏ k : Fin n, (X - C (z k))) (k : Fin n) :
    z k ≠ 0 := fun h ↦ opucPhi_singleZeroMeasure_eval_zero_ne_zero ha n
  (by conv_lhs => rw [← h, hsplit]; simp [eval_prod, Finset.prod_eq_zero (Finset.mem_univ k)])

private lemma root_ne_one_of_split {a : ℝ} (ha : 0 < a) {n : ℕ} {z : Fin n → ℂ}
    (hsplit : opucPhi (singleZeroMeasure a) n = ∏ k : Fin n, (X - C (z k))) (k : Fin n) :
    z k ≠ 1 := fun h ↦ opucPhi_singleZeroMeasure_eval_one_ne_zero ha n
  (by conv_lhs => rw [← h, hsplit]; simp [eval_prod, Finset.prod_eq_zero (Finset.mem_univ k)])

/-- Every root of `opucPhi (singleZeroMeasure a) n` (`a > 0`) is simple. -/
theorem opucPhi_singleZeroMeasure_root_simple {a : ℝ} (ha : 0 < a) (n : ℕ) {z₀ : ℂ}
    (hz₀ : (opucPhi (singleZeroMeasure a) n).eval z₀ = 0) :
    (opucPhi (singleZeroMeasure a) n).derivative.eval z₀ ≠ 0 := by
  set y := opucPhi (singleZeroMeasure a) n
  have hz0_ne : z₀ ≠ 0 := fun h ↦ opucPhi_singleZeroMeasure_eval_zero_ne_zero ha n (h ▸ hz₀)
  have hz1_ne : z₀ ≠ 1 := fun h ↦ opucPhi_singleZeroMeasure_eval_one_ne_zero ha n (h ▸ hz₀)
  intro hderiv; have hdvd : ∀ k : ℕ, 2 ≤ k → (X - C z₀) ^ k ∣ y := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr hz₀
      obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.mpr (show q₁.eval z₀ = 0 by
        have hd := congrArg (eval z₀) (congrArg derivative hq₁)
        rw [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub,
          eval_X, eval_C, sub_self, zero_mul, add_zero] at hd; exact hderiv ▸ hd.symm)
      exact ⟨q₂, by rw [hq₁, hq₂]; ring⟩
    | succ k hk ih =>
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; obtain ⟨q, hq⟩ := ih
      let L : ℂ[X] := C (1 - (n : ℂ) - a) * (1 - X) - C (2 * (a : ℂ) + 1) * X
      have hd_p (r : ℕ) : ((X - C z₀) ^ (r + 1)).derivative =
          C ((r : ℂ) + 1) * (X - C z₀) ^ r := by
        rw [derivative_pow, derivative_X_sub_C, mul_one]; push_cast; ring
      have hy1 : y.derivative =
          (X - C z₀) ^ (m + 1) * (C ((m : ℂ) + 2) * q + (X - C z₀) * q.derivative) := by
        rw [hq, derivative_mul, hd_p (m + 1), pow_succ]; push_cast; ring
      have hy2 : y.derivative.derivative = (X - C z₀) ^ m *
          (C (((m : ℂ) + 2) * ((m : ℂ) + 1)) * q + (X - C z₀) *
            (C (2 * ((m : ℂ) + 2)) * q.derivative + (X - C z₀) * q.derivative.derivative)) := by
        rw [hy1, derivative_mul, hd_p m, derivative_add, derivative_C_mul, derivative_mul,
          derivative_X_sub_C, one_mul, pow_succ]
        simp only [map_mul, map_add, map_one, map_ofNat]; ring
      have hfac : (X - C z₀) ^ m *
          (X * (1 - X) * (C (((m : ℂ) + 2) * ((m : ℂ) + 1)) * q + (X - C z₀) *
              (C (2 * ((m : ℂ) + 2)) * q.derivative + (X - C z₀) * q.derivative.derivative)) +
            L * (X - C z₀) * (C ((m : ℂ) + 2) * q + (X - C z₀) * q.derivative) +
            C ((n : ℂ) * ((a : ℂ) + 1)) * (X - C z₀) ^ 2 * q) = 0 := by
        have hode : X * (1 - X) * y.derivative.derivative + L * y.derivative +
            C ((n : ℂ) * ((a : ℂ) + 1)) * y = 0 := opucPhi_singleZeroMeasure_ode ha n
        rw [hy2, hy1, hq] at hode; linear_combination hode
      have hev := congrArg (eval z₀)
        ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero m (X_sub_C_ne_zero z₀)))
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_one, sub_self,
        zero_mul, mul_zero, add_zero, zero_pow two_ne_zero, eval_zero] at hev
      have hcoeff_ne : z₀ * (1 - z₀) * (((m : ℂ) + 2) * ((m : ℂ) + 1)) ≠ 0 := mul_ne_zero
        (mul_ne_zero hz0_ne (sub_ne_zero.mpr hz1_ne.symm)) (mul_ne_zero
          (by exact_mod_cast (by positivity : (m : ℝ) + 2 ≠ 0))
          (by exact_mod_cast (by positivity : (m : ℝ) + 1 ≠ 0)))
      obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp
        (show (z₀ * (1 - z₀) * (((m : ℂ) + 2) * ((m : ℂ) + 1))) * q.eval z₀ = 0 by
          linear_combination hev)).resolve_left hcoeff_ne)
      exact ⟨q', by rw [hq, hq']; ring⟩
  have hle := Polynomial.natDegree_le_of_dvd (hdvd (y.natDegree + 2) (by omega))
    (opucPhi_ne_zero (singleZeroMeasure a) n)
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hle; omega

/-- Every `opucPhi (singleZeroMeasure a) n` (`a > 0`) splits into `n` distinct linear factors
whose roots lie strictly inside the open unit disk and avoid `0` and `1`. -/
theorem exists_split_opucPhi_singleZeroMeasure {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      opucPhi (singleZeroMeasure a) n = ∏ k : Fin n, (X - C (z k)) ∧
      ∀ k : Fin n, z k ≠ 0 ∧ z k ≠ 1 ∧ ‖z k‖ < 1 := by
  have : IsFiniteMeasure (singleZeroMeasure a) := isFiniteMeasure_singleZeroMeasure ha
  have hsupp := infinite_support_singleZeroMeasure ha; set y := opucPhi (singleZeroMeasure a) n
  have hsplits := IsAlgClosed.splits y
  have hcard : y.roots.card = n :=
    (natDegree_eq_of_degree_eq_some (degree_opucPhi (singleZeroMeasure a) n)) ▸
      hsplits.natDegree_eq_card_roots.symm
  have hnodup : y.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro r; by_contra hlt
    have hle : ({r, r} : Multiset ℂ) ≤ y.roots := Multiset.le_iff_count.mpr fun x ↦ by
      by_cases hxr : x = r
      · subst hxr; simpa using (by omega : 2 ≤ y.roots.count x)
      · simp [hxr]
    obtain ⟨q, hq⟩ := (IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero 2 (X_sub_C_ne_zero r))
      (opucPhi_ne_zero (singleZeroMeasure a) n)).mpr ((show ((X - C r) ^ 2).roots = {r, r} by
        rw [sq, roots_mul (mul_ne_zero (X_sub_C_ne_zero r) (X_sub_C_ne_zero r)),
          roots_X_sub_C]; rfl) ▸ hle)
    exact opucPhi_singleZeroMeasure_root_simple ha n (z₀ := r) (by rw [hq]; simp)
      (by rw [hq, derivative_mul, derivative_pow, derivative_X_sub_C]; simp)
  let S : Finset ℂ := ⟨y.roots, hnodup⟩; let e : S ≃ Fin n := S.equivFinOfCardEq hcard
  let z : Fin n → ℂ := fun k ↦ (e.symm k : ℂ)
  have hprod : y = ∏ k : Fin n, (X - C (z k)) := by
    rw [hsplits.eq_prod_roots_of_monic (opucPhi_monic (singleZeroMeasure a) n)]
    change (S.val.map (fun r ↦ X - C r)).prod = _
    rw [← Finset.prod_eq_multiset_prod, ← Finset.prod_coe_sort S (fun r ↦ X - C r)]
    exact (Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl).symm
  refine ⟨z, Subtype.coe_injective.comp e.symm.injective, hprod, fun k ↦ ?_⟩
  have hzk : y.eval (z k) = 0 := by
    rw [hprod, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  exact ⟨root_ne_zero_of_split ha hprod k, root_ne_one_of_split ha hprod k,
    opucPhi_eval_root_norm_lt_one hsupp n hzk⟩

/-! ### Section 3.1.4: Electrostatic Equilibrium for OPUC and OPA (Theorem 3.1(c)–(d)) -/

/-- Theorem 3.1(c): for any injective root enumeration `z : Fin n → ℂ` of
`opucPhi (singleZeroMeasure a) n` (`a > 0`), `z` is in electrostatic equilibrium under a fixed
repellent `a + 1 / 2` at `1` and an attractor `-(n + a - 1) / 2` at `0`. -/
theorem opucPhi_singleZeroMeasure_equilibrium {a : ℝ} (ha : 0 < a) {n : ℕ} {z : Fin n → ℂ}
    (hz : Function.Injective z)
    (hsplit : opucPhi (singleZeroMeasure a) n = ∏ k : Fin n, (X - C (z k))) :
    IsElectrostaticEquilibrium z ![1, 0] ![a + 1 / 2, -((n : ℝ) + a - 1) / 2] := by
  let A : ℂ[X] := X * (X - 1); let V : ℂ[X] := -C ((n : ℂ) * ((a : ℂ) + 1))
  let B : ℂ[X] := C (2 * (a : ℂ) + 1) * X - C (1 - (n : ℂ) - a) * (1 - X) - A.derivative
  have hode_y : A * 1 * (opucPhi (singleZeroMeasure a) n).derivative.derivative +
      ((A.derivative + B) * 1 - A * (1 : ℂ[X]).derivative) *
        (opucPhi (singleZeroMeasure a) n).derivative +
      V * opucPhi (singleZeroMeasure a) n = 0 := by
    have h0 := opucPhi_singleZeroMeasure_ode ha n; dsimp only at h0
    rw [show (A.derivative + B) * 1 - A * (1 : ℂ[X]).derivative =
        -(C (1 - (n : ℂ) - a) * (1 - X) - C (2 * (a : ℂ) + 1) * X) by
        dsimp only [B]; rw [derivative_one, mul_zero, sub_zero, mul_one]; ring,
      show A = -(X * (1 - X)) by dsimp only [A]; ring]
    dsimp only [V]; linear_combination -h0
  rw [isElectrostaticEquilibrium_def]; refine ⟨hz, fun k l ↦ ?_, fun k ↦ ?_⟩
  · fin_cases l
    · exact root_ne_one_of_split ha hsplit k
    · exact root_ne_zero_of_split ha hsplit k
  · have hA_ne : A.eval (z k) ≠ 0 := by
      dsimp only [A]
      simp [root_ne_zero_of_split ha hsplit k, sub_ne_zero.mpr (root_ne_one_of_split ha hsplit k)]
    have hbal := electrostatic_of_partner_ode one_ne_zero hz
      (show opucPhi (singleZeroMeasure a) n = C (1 : ℂ) * ∏ j : Fin n, (X - C (z j)) by
        rw [map_one, one_mul, hsplit]) hode_y k hA_ne (by simp)
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    rw [derivative_one, eval_zero, zero_div, sub_zero,
      show A.derivative.eval (z k) + B.eval (z k) = (A.derivative + B).eval (z k) by simp] at hbal
    have hzk0 : z k ≠ 0 := root_ne_zero_of_split ha hsplit k
    have hzk1 : z k - 1 ≠ 0 := sub_ne_zero.mpr (root_ne_one_of_split ha hsplit k)
    have hterm : (A.derivative + B).eval (z k) / (2 * A.eval (z k)) =
        ((a + 1 / 2 : ℝ) : ℂ) / (z k - 1) + (((-((n : ℝ) + a - 1) / 2 : ℝ) : ℂ)) / z k := by
      rw [show (A.derivative + B).eval (z k) =
          (2 * (a : ℂ) + 1) * z k - (1 - (n : ℂ) - a) * (1 - z k) by
          rw [show A.derivative + B = C (2 * (a : ℂ) + 1) * X - C (1 - (n : ℂ) - a) * (1 - X) by
            dsimp only [B]; ring]; simp,
        show A.eval (z k) = z k * (z k - 1) by dsimp only [A]; simp]
      push_cast; field_simp [hzk0, hzk1]; ring
    rwa [← hterm]

/-- Theorem 3.1(d), splitting & exterior localization: `opaPoly (singleZeroMeasure a) 1 n`
splits over the reflected roots `starPoint (z k)` (`1 < ‖starPoint (z k)‖`). -/
theorem opaPoly_singleZeroMeasure_split {a : ℝ} (ha : 0 < a) {n : ℕ} {z : Fin n → ℂ}
    (hsplit : opucPhi (singleZeroMeasure a) n = ∏ k : Fin n, (X - C (z k))) :
    opaPoly (singleZeroMeasure a) 1 n =
      C ((opucNormSq (singleZeroMeasure a) n : ℂ)⁻¹ * ∏ j : Fin n, (-starRingEnd ℂ (z j))) *
        ∏ k : Fin n, (X - C (starPoint (z k))) ∧ ∀ k : Fin n, 1 < ‖starPoint (z k)‖ := by
  have : IsFiniteMeasure (singleZeroMeasure a) := isFiniteMeasure_singleZeroMeasure ha
  have hstar : opucPhiStar (singleZeroMeasure a) n =
      C (∏ j : Fin n, (-starRingEnd ℂ (z j))) * ∏ k : Fin n, (X - C (starPoint (z k))) := by
    rw [opucPhiStar_def,
      circleStar_split_poly (root_ne_zero_of_split ha hsplit) (by rw [map_one, one_mul, hsplit]),
      map_one, one_mul]
  refine ⟨by rw [opaPoly_singleZeroMeasure_one, hstar, ← mul_assoc, ← map_mul], fun k ↦ ?_⟩
  refine opucPhiStar_eval_root_one_lt_norm (infinite_support_singleZeroMeasure ha) n ?_
  rw [hstar, eval_mul, eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (by simp))

/-- Theorem 3.1(d), electrostatic equilibrium for OPA zeros: for any injective root
enumeration `z : Fin n → ℂ` of `opucPhi (singleZeroMeasure a) n`, the reflected roots
`starPoint (z k)` are in electrostatic equilibrium under a repellent `a + 1 / 2` at `1` and an
attractor `-(n + a) / 2` at `0`. -/
theorem opaPoly_singleZeroMeasure_equilibrium {a : ℝ} (ha : 0 < a) {n : ℕ} {z : Fin n → ℂ}
    (hz : Function.Injective z)
    (hsplit : opucPhi (singleZeroMeasure a) n = ∏ k : Fin n, (X - C (z k))) :
    IsElectrostaticEquilibrium (fun k ↦ starPoint (z k)) ![1, 0]
      ![a + 1 / 2, -((n : ℝ) + a) / 2] := by
  have heq := eqGen_of_zero_at (root_ne_zero_of_split ha hsplit) (a := ![1, 0]) (1 : Fin 2) rfl
    (fun l hl ↦ by
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · exact one_ne_zero
      · exact absurd rfl hl)
    ![a + 1 / 2, -((n : ℝ) + a - 1) / 2] (opucPhi_singleZeroMeasure_equilibrium ha hz hsplit)
  rwa [show (fun l : Fin 2 ↦ if l = 1 then (0 : ℂ) else starPoint (![1, 0] l)) = ![1, 0] by
      ext l; rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp,
    show (fun l : Fin 2 ↦
      if l = 1 then (-(n : ℝ) + 1 - ∑ m : Fin 2, ![a + 1 / 2, -((n : ℝ) + a - 1) / 2] m)
      else ![a + 1 / 2, -((n : ℝ) + a - 1) / 2] l) = ![a + 1 / 2, -((n : ℝ) + a) / 2] by
      ext l; rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;>
        simp [Fin.sum_univ_two]; ring] at heq

/-- Theorem 3.1(d), closed-form Jacobi formula for the `n`-th OPA to `(1 - z)^(-a)`:
`opaPoly (singleZeroMeasure a) 1 n =`
`C ((opucNormSq (singleZeroMeasure a) n * choose (a + n) n)⁻¹) * P_n^{(2a, -n - a - 1)}(2X - 1)`.
-/
theorem opaPoly_singleZeroMeasure_eq_jacobi {a : ℝ} (ha : 0 < a) (n : ℕ) :
    opaPoly (singleZeroMeasure a) 1 n =
      C (((opucNormSq (singleZeroMeasure a) n : ℂ) * Ring.choose ((a : ℂ) + n) n)⁻¹) *
        (jacobiPoly ℂ (2 * a) (-(n : ℂ) - a - 1) n).comp (C 2 * X - 1) := by
  have hconj_real (x : ℝ) (m : ℕ) :
      starRingEnd ℂ (Ring.choose (x : ℂ) m) = Ring.choose (x : ℂ) m := by
    rw [← Complex.coe_algebraMap, ← Ring.map_choose, Complex.coe_algebraMap, Complex.conj_ofReal]
  have hstar_jacobi : circleStar n (singleZeroJacobiPoly a n) =
      (jacobiPoly ℂ (2 * a) (-(n : ℂ) - a - 1) n).comp (C 2 * X - 1) := by
    rw [show (jacobiPoly ℂ (2 * a) (-(n : ℂ) - a - 1) n).comp (C 2 * X - 1) =
        shiftedJacobiPoly ℂ (-(n : ℂ) - a) (2 * (a : ℂ) + 1) n by
      rw [shiftedJacobiPoly_def]; congr 1; congr 1; ring, shiftedJacobiPoly_eq_sum_pow_X]
    ext k; rw [coeff_circleStar, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hk
    · have hcoeff_jac : (singleZeroJacobiPoly a n).coeff (n - k) =
          (-1 : ℂ) ^ k * Ring.choose (-(a : ℂ)) k *
            Ring.choose ((a : ℂ) + ((n - k : ℕ) : ℂ)) (n - k) := by
        rw [singleZeroJacobiPoly_eq_sum_pow_X, finsetSum_coeff]
        simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_range, Nat.lt_succ_iff, Nat.sub_le n k, ↓reduceIte, Nat.sub_sub_self hk]
      rw [hcoeff_jac, map_mul, map_mul, map_pow, map_neg, map_one,
        show starRingEnd ℂ (Ring.choose (-(a : ℂ)) k) = Ring.choose (-(a : ℂ)) k by
          simpa using hconj_real (-a) k,
        show starRingEnd ℂ (Ring.choose ((a : ℂ) + ((n - k : ℕ) : ℂ)) (n - k)) =
          Ring.choose ((a : ℂ) + ((n - k : ℕ) : ℂ)) (n - k) by
          simpa using hconj_real (a + ((n - k : ℕ) : ℝ)) (n - k),
        show (-1 : ℂ) ^ k * Ring.choose (-(a : ℂ)) k = Ring.choose ((a : ℂ) + k - 1) k by
          rw [Ring.choose_neg (a : ℂ) k, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
            ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul],
        show -(n : ℂ) - a + (2 * (a : ℂ) + 1) + n + k - 2 = (a : ℂ) + k - 1 by ring,
        show (-1 : ℂ) ^ (n - k) * Ring.choose (-(n : ℂ) - a + n - 1) (n - k) =
          Ring.choose ((a : ℂ) + ((n - k : ℕ) : ℂ)) (n - k) by
          rw [show -(n : ℂ) - a + n - 1 = -((a : ℂ) + 1) by ring,
            Ring.choose_neg ((a : ℂ) + 1) (n - k), Units.smul_def, zsmul_eq_mul,
            Int.cast_negOnePow_natCast, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
            one_pow, one_mul]; congr 1; ring]; ring
    · rfl
  rw [opaPoly_singleZeroMeasure_one, opucPhiStar_def, opucPhi_singleZeroMeasure ha n,
    circleStar_C_mul, map_inv₀ (starRingEnd ℂ),
    show starRingEnd ℂ (Ring.choose ((a : ℂ) + n) n) = Ring.choose ((a : ℂ) + n) n by
      simpa using hconj_real (a + n) n,
    hstar_jacobi, ← mul_assoc, ← map_mul,
    mul_comm ((opucNormSq (singleZeroMeasure a) n : ℂ)⁻¹), ← mul_inv_rev]

end Papers.arxiv_2507_15488
