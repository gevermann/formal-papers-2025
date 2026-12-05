module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "Approximation of the
   number of nonunimodular zeros of a self-reciprocal polynomial", arXiv:2509.01015,
   https://arxiv.org/abs/2509.01015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_01015.BivariatePoly
public import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
public import TauCeti.Analysis.Contour.Argument.Cycle

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Numerical and Analytic Approximation Methods (BM, MBM, and CAP)

Formalization of Sections 2.2–2.4 of Dragan Stankov's *Approximation of the number of
nonunimodular zeros of a self-reciprocal polynomial* (`arXiv:2509.01015`):

* **Section 2.2 (BM method, lines 336–343)**: `unitCircleParam`, `externalRootCountAt` (`ν(x)`),
  `bmDelta` (`δ(P)`), `bmIntegral` (`\eqref{APP2}`), and `bmIntegral_eq_two_mul_bmDelta`.
* **Section 2.3 (MBM method, lines 368–374)**: `intervalIntegral_eq_sum_step` and
  `bmIntegral_eq_mbmSum` (`\eqref{APP3}`).
* **Section 2.4 (CAP method, lines 376–405)**: `cauchyArgumentPrinciple`,
  `cauchyArgumentPrinciple_windingNumber`, `cauchyArgumentPrinciple_simple` (bridged to
  `TauCeti.Contour.argumentPrinciple_nullHomologous` and
  `TauCeti.argumentPrinciple_windingNumber`); `circleLogDerivIntegral`,
  `circleLogDerivIntegral_eq_card_roots_lt`, `exists_radius_lt_one_separating_roots`,
  `nonunimodularRatio_eq_capIntegral` (`\eqref{CPappr}`),
  `natDegree_specializePow_eventually` (`\eqref{eq:degree1}`), `deriv_specializePow_eq`,
  `circleLogDerivIntegral_specializePow_eq_add`, `tendsto_capXIntegral_zero`, and
  `tendsto_two_mul_div_add_mul`.

## Formalization Notes

* Section 2.4, line 385 (`arXiv:2509.01015`): the display equation for the zero count `Z` inside
  `|z| = r` includes an extraneous factor `1 / d` in front of the integral. The exact identity
  `circleLogDerivIntegral_eq_card_roots_lt` has no `1 / d` factor, while `\eqref{CPappr}` on
  line 391 (`nonunimodularRatio_eq_capIntegral`) has the correct prefactor `2 / d`. See
  `cap_line385_extra_inv_deg_counterexample` (`P(x) = x^2`, `r = 1 / 2`).
-/

public section

namespace Papers.arxiv_2509_01015

open Filter MeasureTheory Polynomial Topology

section BMMethod

/-- Unit-circle parametrization `t ↦ exp(2πit)`. -/
noncomputable def unitCircleParam (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- Unfolding identity for `unitCircleParam`. -/
theorem unitCircleParam_def (t : ℝ) :
    unitCircleParam t = Complex.exp (2 * Real.pi * Complex.I * t) := by rfl

/-- Every point `unitCircleParam t` lies on the unit circle. -/
@[simp] theorem norm_unitCircleParam (t : ℝ) : ‖unitCircleParam t‖ = 1 := by
  rw [unitCircleParam_def, show (2 : ℂ) * Real.pi * Complex.I * t =
    ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- `unitCircleParam t` is never zero. -/
@[simp] theorem unitCircleParam_ne_zero (t : ℝ) : unitCircleParam t ≠ 0 :=
  Complex.exp_ne_zero _

/-- Value of `unitCircleParam` at `0`. -/
@[simp] theorem unitCircleParam_zero : unitCircleParam 0 = 1 := by simp [unitCircleParam_def]

/-- `1`-periodicity of `unitCircleParam`. -/
@[simp] theorem unitCircleParam_add_one (t : ℝ) :
    unitCircleParam (t + 1) = unitCircleParam t := by
  rw [unitCircleParam_def, unitCircleParam_def]; push_cast
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Complex conjugation sends `unitCircleParam t` to `unitCircleParam (-t)`. -/
@[simp] theorem starRingEnd_unitCircleParam (t : ℝ) :
    starRingEnd ℂ (unitCircleParam t) = unitCircleParam (-t) := by
  rw [unitCircleParam_def, unitCircleParam_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- Star sends `unitCircleParam t` to `unitCircleParam (-t)`. -/
theorem star_unitCircleParam (t : ℝ) : star (unitCircleParam t) = unitCircleParam (-t) :=
  starRingEnd_unitCircleParam t

/-- Inversion sends `unitCircleParam t` to `unitCircleParam (-t)`. -/
@[simp] theorem inv_unitCircleParam (t : ℝ) : (unitCircleParam t)⁻¹ = unitCircleParam (-t) := by
  rw [unitCircleParam_def, unitCircleParam_def, ← Complex.exp_neg]; congr 1; push_cast; ring

/-- Powers of `unitCircleParam t` scale the parameter linearly. -/
theorem unitCircleParam_pow (t : ℝ) (n : ℕ) :
    unitCircleParam t ^ n = unitCircleParam ((n : ℝ) * t) := by
  rw [unitCircleParam_def, unitCircleParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Continuity of `unitCircleParam`. -/
theorem continuous_unitCircleParam : Continuous unitCircleParam := by
  rw [show unitCircleParam = fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t) from
    funext unitCircleParam_def]
  fun_prop

/-- The external root count `ν(x) = O(P(x, ·))` of `y ↦ P(x, y)` (Section 2.2, line 338). -/
noncomputable def externalRootCountAt (P : MvPolynomial (Fin 2) ℂ) (x : ℂ) : ℕ :=
  externalRootCount (evalX P x)

/-- Unfolding identity for `externalRootCountAt`. -/
theorem externalRootCountAt_def (P : MvPolynomial (Fin 2) ℂ) (x : ℂ) :
    externalRootCountAt P x = externalRootCount (evalX P x) := by rfl

/-- The Boyd–Mossinghoff integral `δ(P) = (1 / g) ∫_0^1 ν(exp(2πit)) dt` (line 339). -/
noncomputable def bmDelta (P : MvPolynomial (Fin 2) ℂ) : ℝ :=
  (1 / ((toPolyY P).natDegree : ℝ)) *
    ∫ t in (0 : ℝ)..1, (externalRootCountAt P (unitCircleParam t) : ℝ)

/-- Unfolding identity for `bmDelta`. -/
theorem bmDelta_def (P : MvPolynomial (Fin 2) ℂ) :
    bmDelta P = (1 / ((toPolyY P).natDegree : ℝ)) *
      ∫ t in (0 : ℝ)..1, (externalRootCountAt P (unitCircleParam t) : ℝ) := by rfl

/-- The Boyd–Mossinghoff limit-ratio integral `(2 / g) ∫_0^1 ν(exp(2πit)) dt` (`\eqref{APP2}`). -/
noncomputable def bmIntegral (P : MvPolynomial (Fin 2) ℂ) : ℝ :=
  (2 / ((toPolyY P).natDegree : ℝ)) *
    ∫ t in (0 : ℝ)..1, (externalRootCountAt P (unitCircleParam t) : ℝ)

/-- Unfolding identity for `bmIntegral`. -/
theorem bmIntegral_def (P : MvPolynomial (Fin 2) ℂ) :
    bmIntegral P = (2 / ((toPolyY P).natDegree : ℝ)) *
      ∫ t in (0 : ℝ)..1, (externalRootCountAt P (unitCircleParam t) : ℝ) := by rfl

/-- Relation `bmIntegral P = 2 * bmDelta P` (Section 2.2, line 339). -/
theorem bmIntegral_eq_two_mul_bmDelta (P : MvPolynomial (Fin 2) ℂ) :
    bmIntegral P = 2 * bmDelta P := by rw [bmIntegral_def, bmDelta_def]; ring

end BMMethod

section MBMMethod

/-- Integration of a function on `[0, 1]` constant on each open subinterval `(t_i, t_{i+1})` of a
strictly increasing partition `0 = t_0 < t_1 < ⋯ < t_m = 1` (underlying `\eqref{APP3}`). -/
theorem intervalIntegral_eq_sum_step {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht_mono : StrictMono t) (ht0 : t 0 = 0) (htm : t (Fin.last m) = 1) {f : ℝ → ℝ}
    (hconst : ∀ i : Fin m, ∀ x ∈ Set.Ioo (t i.castSucc) (t i.succ),
      f x = f ((t i.castSucc + t i.succ) / 2)) :
    ∫ x in (0 : ℝ)..1, f x =
      ∑ i : Fin m, (t i.succ - t i.castSucc) * f ((t i.castSucc + t i.succ) / 2) := by
  let a : ℕ → ℝ := fun k ↦ t ⟨min k m, Nat.lt_succ_of_le (Nat.min_le_right k m)⟩
  have ha0 : a 0 = 0 := (congr_arg t (Fin.ext (Nat.zero_min m))).trans ht0
  have ham : a m = 1 := (congr_arg t (Fin.ext (Nat.min_self m))).trans htm
  have ha_cast : ∀ i : Fin m, a i = t i.castSucc := fun i ↦
    congr_arg t (Fin.ext (Nat.min_eq_left i.isLt.le))
  have ha_succ : ∀ i : Fin m, a (i + 1) = t i.succ := fun i ↦
    congr_arg t (Fin.ext (Nat.min_eq_left i.isLt))
  have hsub : ∀ i : Fin m, IntervalIntegrable f volume (t i.castSucc) (t i.succ) ∧
      ∫ x in t i.castSucc..t i.succ, f x =
        (t i.succ - t i.castSucc) * f ((t i.castSucc + t i.succ) / 2) := fun i ↦ by
    set c := f ((t i.castSucc + t i.succ) / 2)
    have hlt : t i.castSucc < t i.succ := ht_mono Fin.castSucc_lt_succ
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (t i.castSucc) (t i.succ) → f x = c := by
      filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ t i.succ} = 0)] with x hx hmem
      rw [Set.uIoc_of_le hlt.le] at hmem
      exact hconst i x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
    refine ⟨(intervalIntegrable_const (c := c)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (by
        filter_upwards [hae] with x hx hmem using (hx hmem).symm)), ?_⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (a := a)
    (n := m) fun k hk ↦ by rw [ha_cast ⟨k, hk⟩, ha_succ ⟨k, hk⟩]; exact (hsub ⟨k, hk⟩).1
  rw [ha0, ham] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ha_cast i, ha_succ i]; exact (hsub i).2

/-- Modified Boyd–Mossinghoff quadrature formula `\eqref{APP3}` (Section 2.3, line 372). -/
theorem bmIntegral_eq_mbmSum (P : MvPolynomial (Fin 2) ℂ) {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht_mono : StrictMono t) (ht0 : t 0 = 0) (htm : t (Fin.last m) = 1)
    (hconst : ∀ i : Fin m, ∀ x ∈ Set.Ioo (t i.castSucc) (t i.succ),
      externalRootCountAt P (unitCircleParam x) =
        externalRootCountAt P (unitCircleParam ((t i.castSucc + t i.succ) / 2))) :
    bmIntegral P =
      (2 / ((toPolyY P).natDegree : ℝ)) *
        ∑ i : Fin m, (t i.succ - t i.castSucc) *
          (externalRootCountAt P (unitCircleParam ((t i.castSucc + t i.succ) / 2)) : ℝ) := by
  rw [bmIntegral_def]
  exact congr_arg _ (intervalIntegral_eq_sum_step ht_mono ht0 htm fun i x hx ↦
    congr_arg Nat.cast (hconst i x hx))

end MBMMethod

section CAPMethod

section ArgumentPrinciple

variable {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {ord : ℂ → ℤ} {γ : ℝ → ℂ} {a b : ℝ}

/-- **Cauchy's argument principle** (`Theorem 2`, `ApproxMahlerCR.tex:L379-383`), bridged to
`TauCeti.Contour.argumentPrinciple_nullHomologous`. -/
theorem cauchyArgumentPrinciple (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hγoff : ∀ t ∈ Set.uIcc a b, γ t ∉ (↑S : Set ℂ))
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, deriv γ t • logDeriv f (γ t) =
      ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (ord z : ℂ) := by
  rw [TauCeti.Contour.argumentPrinciple_nullHomologous hU hoff hmero hord hγ hγU hclosed hγoff
    hnull]
  exact inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) _

/-- Geometric winding-number form of Cauchy's argument principle, bridged to
`TauCeti.argumentPrinciple_windingNumber`. -/
theorem cauchyArgumentPrinciple_windingNumber (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hγoff : ∀ t ∈ Set.uIcc a b, γ t ∉ (↑S : Set ℂ))
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U) :
    TauCeti.Contour.windingNumber (f ∘ γ) a b 0 =
      ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (ord z : ℂ) :=
  TauCeti.argumentPrinciple_windingNumber hU hoff hmero hord hγ hγU hclosed hγoff hnull

/-- Specialization of Cauchy's argument principle to a positively-oriented contour with winding
number `1` on `S`: `(2πi)⁻¹ ∮_γ (f'/f) = Z - Π` (Section 2.4, line 381). -/
theorem cauchyArgumentPrinciple_simple (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hγoff : ∀ t ∈ Set.uIcc a b, γ t ∉ (↑S : Set ℂ))
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    (hwind : ∀ z ∈ S, TauCeti.Contour.windingNumber γ a b z = 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, deriv γ t • logDeriv f (γ t) =
      ((∑ z ∈ S with 0 < ord z, (ord z).toNat : ℕ) : ℂ) -
        ((∑ z ∈ S with ord z < 0, (-ord z).toNat : ℕ) : ℂ) := by
  rw [cauchyArgumentPrinciple hU hoff hmero hord hγ hγU hclosed hγoff hnull,
    Nat.cast_sum, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [hwind z hz, one_mul]
  rcases lt_trichotomy (ord z) 0 with hneg | hzero | hpos
  · have h2 : ((-ord z).toNat : ℤ) = -ord z := Int.toNat_of_nonneg (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ (h hneg).elim),
      zero_sub]
    exact_mod_cast (by omega : ord z = -((-ord z).toNat : ℤ))
  · simp [hzero]
  · have h1 : ((ord z).toNat : ℤ) = ord z := Int.toNat_of_nonneg hpos.le
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim), ite_eq_right_iff.mpr (fun h ↦ by omega),
      sub_zero]
    exact_mod_cast h1.symm

end ArgumentPrinciple

/-- The circle logarithmic-derivative integral
`∫_0^1 (P'(r e^{2πit}) r e^{2πit}) / P(r e^{2πit}) dt` (Section 2.4, lines 385, 391). -/
noncomputable def circleLogDerivIntegral (P : ℂ[X]) (r : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    (P.derivative.eval (r * unitCircleParam t) * (r * unitCircleParam t)) /
      P.eval (r * unitCircleParam t)

/-- Unfolding identity for `circleLogDerivIntegral`. -/
theorem circleLogDerivIntegral_def (P : ℂ[X]) (r : ℝ) :
    circleLogDerivIntegral P r =
      ∫ t in (0 : ℝ)..1,
        (P.derivative.eval (r * unitCircleParam t) * (r * unitCircleParam t)) /
          P.eval (r * unitCircleParam t) := by rfl

/-- Logarithmic derivative of a nonzero complex polynomial expressed as a sum over its roots. -/
private lemma eval_derivative_mul_div_eval_eq_sum_roots {P : ℂ[X]} (hP : P ≠ 0) {z : ℂ}
    (hz : P.eval z ≠ 0) :
    (P.derivative.eval z * z) / P.eval z = (P.roots.map fun α ↦ z * (z - α)⁻¹).sum := by
  have hlin : ∀ s : Multiset ℂ,
      (s.map fun α ↦ Polynomial.X - Polynomial.C α).prod.eval z ≠ 0 →
      ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod.derivative.eval z * z) /
          (s.map fun α ↦ Polynomial.X - Polynomial.C α).prod.eval z =
        (s.map fun α ↦ z * (z - α)⁻¹).sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons α t ih =>
      intro hne
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at hne ⊢
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hne
      have hα : z - α ≠ 0 := left_ne_zero_of_mul hne
      have ht : (t.map fun β ↦ Polynomial.X - Polynomial.C β).prod.eval z ≠ 0 :=
        right_ne_zero_of_mul hne
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← ih ht]
      field_simp [hα, ht]
  have hsplit := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm).symm
  have hprod : (P.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod.eval z ≠ 0 := fun h0 ↦
    hz (by conv_lhs => rw [hsplit]; rw [Polynomial.eval_mul, h0, mul_zero])
  conv_lhs => rw [hsplit]
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    mul_assoc, mul_div_mul_left _ _ (Polynomial.leadingCoeff_ne_zero.mpr hP)]
  exact hlin P.roots hprod

/-- Evaluation of the single-pole circle integral `∫_0^1 (r e^{2πit}) / (r e^{2πit} - α) dt`. -/
private lemma intervalIntegral_circle_pole {r : ℝ} (hr : 0 < r) {α : ℂ} (hα : ‖α‖ ≠ r)
    [Decidable (‖α‖ < r)] :
    ∫ t in (0 : ℝ)..1, (r * unitCircleParam t) * (r * unitCircleParam t - α)⁻¹ =
      if ‖α‖ < r then (1 : ℂ) else 0 := by
  have hcirc : ∀ t : ℝ, (r : ℂ) * unitCircleParam t = circleMap 0 r (2 * Real.pi * t) :=
    fun t ↦ by simp only [circleMap, zero_add, unitCircleParam_def]; congr 2; push_cast; ring
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hstep :
      (∫ t in (0 : ℝ)..1, (r * unitCircleParam t) * (r * unitCircleParam t - α)⁻¹) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, r), (z - α)⁻¹) := by
    have h1 : (∫ t in (0 : ℝ)..1, (r * unitCircleParam t) * (r * unitCircleParam t - α)⁻¹) =
        ∫ t in (0 : ℝ)..1,
          circleMap 0 r (2 * Real.pi * t) * (circleMap 0 r (2 * Real.pi * t) - α)⁻¹ :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [hcirc t]
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [h1, intervalIntegral.integral_comp_mul_left
      (f := fun θ ↦ circleMap 0 r θ * (circleMap 0 r θ - α)⁻¹) h2pi_ne,
      mul_zero, mul_one, Complex.real_smul]
    have hci : (∮ z in C(0, r), (z - α)⁻¹) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          circleMap 0 r θ * (circleMap 0 r θ - α)⁻¹ := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [deriv_circleMap, smul_eq_mul]; ring
    rw [hci]; push_cast; field_simp [h2piI_ne, Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hstep]
  split_ifs with hlt
  · have hmem : α ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hlt
    rw [circleIntegral.integral_sub_inv_of_mem_ball hmem, inv_mul_cancel₀ h2piI_ne]
  · have hgt : r < ‖α‖ := lt_of_le_of_ne (not_lt.mp hlt) hα.symm
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, z - α ≠ 0 := fun z hz h0 ↦ by
      have hle : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      linarith [sub_eq_zero.mp h0 ▸ hle]
    have hzero : (∮ z in C(0, r), (z - α)⁻¹) = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
        (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hne) fun z hz ↦
          (differentiableAt_id.sub_const α).inv (hne z (Metric.ball_subset_closedBall hz.1))
    rw [hzero, mul_zero]

/-- Exact root-counting identity for `circleLogDerivIntegral`: for `P ≠ 0` with no roots on
`|z| = r` (`0 < r`), `circleLogDerivIntegral P r` equals the number of roots of `P` in `|z| < r`,
counted with multiplicity. -/
theorem circleLogDerivIntegral_eq_card_roots_lt {P : ℂ[X]} (hP : P ≠ 0) {r : ℝ} (hr : 0 < r)
    (hno : ∀ z, P.IsRoot z → ‖z‖ ≠ r) [DecidablePred (fun z : ℂ ↦ ‖z‖ < r)] :
    circleLogDerivIntegral P r = ((P.roots.countP (fun z ↦ ‖z‖ < r) : ℕ) : ℂ) := by
  rw [circleLogDerivIntegral_def]
  have hcongr :
      (∫ t in (0 : ℝ)..1, (P.derivative.eval (r * unitCircleParam t) * (r * unitCircleParam t)) /
          P.eval (r * unitCircleParam t)) =
        ∫ t in (0 : ℝ)..1,
          (P.roots.map fun α ↦ (r * unitCircleParam t) * (r * unitCircleParam t - α)⁻¹).sum := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    set z := (r : ℂ) * unitCircleParam t
    have hz_ne : P.eval z ≠ 0 := fun h0 ↦ hno z h0 (by
      simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])
    exact eval_derivative_mul_div_eval_eq_sum_roots hP hz_ne
  rw [hcongr]
  have hcont_pole : ∀ α : ℂ, ‖α‖ ≠ r →
      Continuous fun t : ℝ ↦ (r * unitCircleParam t) * (r * unitCircleParam t - α)⁻¹ :=
    fun α hα ↦ (continuous_const.mul continuous_unitCircleParam).mul
      (Continuous.inv₀ ((continuous_const.mul continuous_unitCircleParam).sub continuous_const)
        fun t h0 ↦ hα (by rw [← sub_eq_zero.mp h0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr, norm_unitCircleParam, mul_one]))
  suffices hgen : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≠ r) →
      Continuous (fun t : ℝ ↦
        (s.map fun α ↦ (r * unitCircleParam t) * (r * unitCircleParam t - α)⁻¹).sum) ∧
      (∫ t in (0 : ℝ)..1,
          (s.map fun α ↦ (r * unitCircleParam t) * (r * unitCircleParam t - α)⁻¹).sum) =
        ((s.countP (fun z ↦ ‖z‖ < r) : ℕ) : ℂ) from
    (hgen P.roots fun α hα ↦ hno α ((Polynomial.mem_roots hP).mp hα)).2
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; exact ⟨continuous_const, by simp⟩
  | cons α t ih =>
    intro hs
    have hα : ‖α‖ ≠ r := hs α (Multiset.mem_cons_self α t)
    obtain ⟨hcont_t, hint_t⟩ := ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)
    have hcont_α := hcont_pole α hα
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hcont_α.add hcont_t, ?_⟩
    rw [intervalIntegral.integral_add (hcont_α.intervalIntegrable 0 1)
      (hcont_t.intervalIntegrable 0 1), intervalIntegral_circle_pole hr hα, hint_t,
      Multiset.countP_cons]
    split_ifs <;> simp [add_comm]

/-- For every complex polynomial `P`, there exists `r ∈ (0, 1)` strictly exceeding the modulus of
every internal root of `P` (Section 2.4, line 386). -/
theorem exists_radius_lt_one_separating_roots (P : ℂ[X]) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (∀ z ∈ P.roots, ‖z‖ < 1 → ‖z‖ < r) := by
  classical
  let S : Finset ℝ := insert 0 ((P.roots.toFinset.filter (fun z ↦ ‖z‖ < 1)).image norm)
  have hSne : S.Nonempty := Finset.insert_nonempty 0 _
  let M : ℝ := S.max' hSne
  have hM0 : 0 ≤ M := Finset.le_max' S 0 (Finset.mem_insert_self 0 _)
  have hM1 : M < 1 := (Finset.max'_lt_iff S hSne).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'; exact (Finset.mem_filter.mp hz).2
  refine ⟨(M + 1) / 2, by linarith, by linarith, fun z hz hlt ↦ ?_⟩
  have hmem : ‖z‖ ∈ S := Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz, hlt⟩, rfl⟩)
  linarith [Finset.le_max' S ‖z‖ hmem]

/-- A separating radius `r < 1` automatically avoids the modulus of every root of `P`. -/
theorem norm_ne_of_separating_radius {P : ℂ[X]} {r : ℝ} (hr1 : r < 1)
    (hsep : ∀ z ∈ P.roots, ‖z‖ < 1 → ‖z‖ < r) {z : ℂ} (hz : z ∈ P.roots) : ‖z‖ ≠ r :=
  fun heq ↦ lt_irrefl r (heq ▸ hsep z hz (heq.symm ▸ hr1))

/-- Equation `\eqref{CPappr}` (Section 2.4, line 391): for a nonzero self-reciprocal polynomial
`P : ℂ[X]` and a separating radius `r ∈ (0, 1)`,
`C(P) = (2 / deg(P)) * circleLogDerivIntegral P r`. -/
theorem nonunimodularRatio_eq_capIntegral {P : ℂ[X]} (hP0 : P ≠ 0) (hP : P.IsSelfReciprocal)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hsep : ∀ z ∈ P.roots, ‖z‖ < 1 → ‖z‖ < r) :
    (nonunimodularRatio P : ℂ) = (2 / (P.natDegree : ℂ)) * circleLogDerivIntegral P r := by
  classical
  have hno : ∀ z, P.IsRoot z → ‖z‖ ≠ r := fun z hz ↦
    norm_ne_of_separating_radius hr1 hsep ((Polynomial.mem_roots hP0).mpr hz)
  have hcount : P.roots.countP (fun z ↦ ‖z‖ < r) = internalRootCount P := by
    rw [internalRootCount_def]
    exact Multiset.countP_congr rfl fun z hz ↦ propext ⟨fun h ↦ lt_trans h hr1, hsep z hz⟩
  rw [circleLogDerivIntegral_eq_card_roots_lt hP0 hr0 hno, hcount,
    nonunimodularRatio_eq_two_mul_internalRootCount hP hP0]
  push_cast; ring

/-- Counterexample showing that the extra `1 / d` factor in the display equation for `Z` on
line 385 of `arXiv:2509.01015` fails for `P(x) = x^2` and `r = 1 / 2`: the root count inside
`|z| < 1 / 2` is `2`, whereas `(1 / deg(P)) * circleLogDerivIntegral P r = 1 ≠ 2`. -/
theorem cap_line385_extra_inv_deg_counterexample :
    let P : ℂ[X] := Polynomial.X ^ 2
    let r : ℝ := 1 / 2
    ((@Multiset.countP ℂ (fun z ↦ ‖z‖ < r) (Classical.decPred _) P.roots : ℕ) : ℂ) = 2 ∧
      (1 / (P.natDegree : ℂ)) * circleLogDerivIntegral P r = 1 ∧
      (1 / (P.natDegree : ℂ)) * circleLogDerivIntegral P r ≠
        ((@Multiset.countP ℂ (fun z ↦ ‖z‖ < r) (Classical.decPred _) P.roots : ℕ) : ℂ) := by
  classical
  intro P r
  have hP0 : P ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hr : (0 : ℝ) < r := by norm_num [r]
  have hno : ∀ z, P.IsRoot z → ‖z‖ ≠ r := fun z hz ↦ by
    have hz0 : z = 0 := by simpa [P, Polynomial.IsRoot] using hz
    rw [hz0, norm_zero]; norm_num [r]
  have hcard : @Multiset.countP ℂ (fun z ↦ ‖z‖ < r) (Classical.decPred _) P.roots = 2 := by
    rw [Polynomial.roots_X_pow 2, Multiset.countP_nsmul]
    have h0 : @Multiset.countP ℂ (fun z ↦ ‖z‖ < r) (Classical.decPred _) (0 ::ₘ 0) = 1 := by
      rw [Multiset.countP_cons_of_pos _ (by simpa using hr), Multiset.countP_zero]
    exact congr_arg (2 * ·) h0
  have hint : circleLogDerivIntegral P r = 2 := by
    rw [circleLogDerivIntegral_eq_card_roots_lt hP0 hr hno,
      Multiset.countP_congr (p' := fun z ↦ ‖z‖ < r) rfl (fun _ _ ↦ rfl), hcard]
    norm_num
  have hdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow 2
  refine ⟨by rw [hcard]; norm_num, by rw [hdeg, hint]; norm_num,
    by rw [hdeg, hint, hcard]; norm_num⟩

/-- Asymptotic degree formula `\eqref{eq:degree1}` (Section 2.4, line 396): for nonzero
`P(x, y) = a_g(x) y^g + ⋯ + a_0(x)`, eventually `deg(P(x, x^n)) = deg(a_g(x)) + n * g`. -/
theorem natDegree_specializePow_eventually {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      (specializePow n P).natDegree =
        (toPolyY P).leadingCoeff.natDegree + n * (toPolyY P).natDegree := by
  have heval : ∀ n : ℕ, specializePow n P = (toPolyY P).eval (Polynomial.X ^ n) := fun n ↦ by
    rw [specializePow_def, toPolyY_def]
    have h : (MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ n] :
        MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X]).toRingHom =
        (Polynomial.evalRingHom (Polynomial.X ^ n : ℂ[X])).comp
          (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
            ![Polynomial.C Polynomial.X, Polynomial.X]) :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ by fin_cases i <;> simp
    exact RingHom.congr_fun h P
  have hQ0 : toPolyY P ≠ 0 := fun h0 ↦ hP <| by
    let inv : ℂ[X][X] →+* MvPolynomial (Fin 2) ℂ :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
        (MvPolynomial.X 1)
    have h : inv.comp (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C Polynomial.X, Polynomial.X] : MvPolynomial (Fin 2) ℂ →+* ℂ[X][X]) =
        RingHom.id (MvPolynomial (Fin 2) ℂ) :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp [inv]) fun i ↦ by fin_cases i <;> simp [inv]
    have hid : inv (toPolyY P) = P := by rw [toPolyY_def]; exact RingHom.congr_fun h P
    rw [← hid, h0, map_zero]
  set Q := toPolyY P; set g := Q.natDegree; set ag := Q.leadingCoeff
  have hag0 : ag ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  by_cases hg : g = 0
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [heval n]
    have hQC : Q = Polynomial.C ag := by
      have h0 := Polynomial.eq_C_of_natDegree_eq_zero hg
      have hc : Q.coeff 0 = ag := by rw [← hg]; rfl
      rwa [hc] at h0
    rw [hQC, Polynomial.eval_C, hg, mul_zero, add_zero]
  · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg
    let M : ℕ := (Finset.range g).sup fun j ↦ (Q.coeff j).natDegree
    refine ⟨M + 1, fun n hn ↦ ?_⟩
    rw [heval n]
    have htop_eq : Q.coeff g * (Polynomial.X ^ n) ^ g = ag * Polynomial.X ^ (n * g) := by
      rw [← pow_mul]; rfl
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, htop_eq]
    have htop_deg : (ag * Polynomial.X ^ (n * g)).natDegree = ag.natDegree + n * g := by
      rw [Polynomial.natDegree_mul hag0 (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]
    have hlow_le : (∑ j ∈ Finset.range g, Q.coeff j * (Polynomial.X ^ n) ^ j).natDegree ≤
        M + n * (g - 1) :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ calc
        (Q.coeff j * (Polynomial.X ^ n) ^ j).natDegree
            ≤ (Q.coeff j).natDegree + ((Polynomial.X ^ n) ^ j).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ M + n * j := by
              rw [← pow_mul, Polynomial.natDegree_X_pow]
              exact Nat.add_le_add_right (Finset.le_sup (f := fun k ↦ (Q.coeff k).natDegree) hj) _
        _ ≤ M + n * (g - 1) := Nat.add_le_add_left
              (Nat.mul_le_mul_left n (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))) M
    have hlt : (∑ j ∈ Finset.range g, Q.coeff j * (Polynomial.X ^ n) ^ j).natDegree <
        (ag * Polynomial.X ^ (n * g)).natDegree := by
      rw [htop_deg]
      have hmul_sub : n + n * (g - 1) = n * g := by rw [← mul_one_add]; congr 1; omega
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, htop_deg]

/-- Polynomial-level chain-rule identity for the derivative of `P(x, x^n)` multiplied by `x`. -/
theorem derivative_specializePow_mul_X {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R)
    (n : ℕ) :
    (specializePow n P).derivative * Polynomial.X =
      specializePow n (MvPolynomial.pderiv 0 P) * Polynomial.X +
        Polynomial.C (n : R) * specializePow n (MvPolynomial.pderiv 1 P) * Polynomial.X ^ n := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq =>
    simp only [specializePow_add, map_add, add_mul, mul_add]
    rw [ihp, ihq]; ring
  | mul_X p i ihp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [specializePow_mul, specializePow_X_zero, Polynomial.derivative_mul,
        Polynomial.derivative_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        specializePow_add, mul_one, mul_zero, add_zero]
      rw [add_mul, ihp]; ring
    · have hderiv_pow : (Polynomial.X ^ n : R[X]).derivative * Polynomial.X =
          Polynomial.C (n : R) * Polynomial.X ^ n := by
        cases n with
        | zero => simp
        | succ k => rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, mul_assoc, ← pow_succ]
      simp only [specializePow_mul, specializePow_X_one, Polynomial.derivative_mul,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        specializePow_add, mul_one, mul_zero, add_zero]
      rw [add_mul, mul_right_comm _ (Polynomial.X ^ n), ihp, mul_assoc (specializePow n p),
        hderiv_pow]; ring

/-- Chain-rule derivative identity (Section 2.4, line 399):
`z * (d/dz)(P(z, z^n)) = z * P_x(z, z^n) + n * z^n * P_y(z, z^n)`. -/
theorem deriv_specializePow_eq (P : MvPolynomial (Fin 2) ℂ) (n : ℕ) (z : ℂ) :
    (specializePow n P).derivative.eval z * z =
      MvPolynomial.eval ![z, z ^ n] (MvPolynomial.pderiv 0 P) * z +
        (n : ℂ) * MvPolynomial.eval ![z, z ^ n] (MvPolynomial.pderiv 1 P) * z ^ n := by
  have h := congr_arg (Polynomial.eval z) (derivative_specializePow_mul_X P n)
  simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, eval_specializePow] using h

/-- Integral representation of `circleLogDerivIntegral (specializePow n P) r` in terms of the
partial derivatives of `P` (Section 2.4, line 399). -/
theorem circleLogDerivIntegral_specializePow (P : MvPolynomial (Fin 2) ℂ) (n : ℕ) (r : ℝ) :
    circleLogDerivIntegral (specializePow n P) r =
      ∫ t in (0 : ℝ)..1,
        (MvPolynomial.eval ![r * unitCircleParam t,
            (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)] (MvPolynomial.pderiv 0 P) *
              (r * unitCircleParam t) +
          (n : ℂ) * MvPolynomial.eval ![r * unitCircleParam t,
            (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)] (MvPolynomial.pderiv 1 P) *
              ((r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t))) /
        MvPolynomial.eval ![r * unitCircleParam t,
          (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)] P := by
  rw [circleLogDerivIntegral_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [deriv_specializePow_eq, eval_specializePow, mul_pow, unitCircleParam_pow]

/-- Degree-ratio limit `(2 * n) / (d₀ + n * g) → 2 / g` as `n → ∞` for `0 < g`
(Section 2.4, line 404). -/
theorem tendsto_two_mul_div_add_mul (d₀ g : ℕ) (hg : 0 < g) :
    Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) / ((d₀ : ℝ) + (n : ℝ) * (g : ℝ)))
      atTop (𝓝 (2 / (g : ℝ))) := by
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  have hden : Tendsto (fun n : ℕ ↦ (d₀ : ℝ) / (n : ℝ) + (g : ℝ)) atTop (𝓝 (0 + (g : ℝ))) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rw [zero_add] at hden
  refine (tendsto_const_nhds.div hden hg_ne).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]; field_simp [hn_ne]

private lemma continuous_eval_bivar {X : Type*} [TopologicalSpace X] (P : MvPolynomial (Fin 2) ℂ)
    {u v : X → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ MvPolynomial.eval ![u x, v x] P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q ihp ihq =>
    simp only [map_add]
    exact Continuous.add ihp ihq
  | mul_X p i ihp =>
    fin_cases i
    · simp only [map_mul, MvPolynomial.eval_X]
      exact Continuous.mul ihp hu
    · simp only [map_mul, MvPolynomial.eval_X]
      exact Continuous.mul ihp hv

/-- Decomposition of `circleLogDerivIntegral (specializePow n P) r` into `x`-derivative and
`y`-derivative circle integrals when `P(r e(t), r^n e(nt)) ≠ 0` on `[0, 1]`
(Section 2.4, line 400). -/
theorem circleLogDerivIntegral_specializePow_eq_add (P : MvPolynomial (Fin 2) ℂ) (n : ℕ) (r : ℝ)
    (hno : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      MvPolynomial.eval
        ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)] P ≠ 0) :
    circleLogDerivIntegral (specializePow n P) r =
      (∫ t in (0 : ℝ)..1,
        (MvPolynomial.eval
            ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)]
            (MvPolynomial.pderiv 0 P) * (r * unitCircleParam t)) /
          MvPolynomial.eval
            ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)] P) +
      (n : ℂ) * ∫ t in (0 : ℝ)..1,
        (MvPolynomial.eval
            ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)]
            (MvPolynomial.pderiv 1 P) * ((r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t))) /
          MvPolynomial.eval
            ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)] P := by
  let u : ℝ → ℂ := fun t ↦ (r : ℂ) * unitCircleParam t
  let v : ℝ → ℂ := fun t ↦ (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)
  have hu : Continuous u := continuous_const.mul continuous_unitCircleParam
  have hv : Continuous v :=
    continuous_const.mul (continuous_unitCircleParam.comp (continuous_const.mul continuous_id))
  have hden : Continuous (fun t ↦ MvPolynomial.eval ![u t, v t] P) :=
    continuous_eval_bivar P hu hv
  have hnum0 : Continuous (fun t ↦ MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 0 P) * u t) :=
    (continuous_eval_bivar (MvPolynomial.pderiv 0 P) hu hv).mul hu
  have hnum1 : Continuous (fun t ↦ MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 1 P) * v t) :=
    (continuous_eval_bivar (MvPolynomial.pderiv 1 P) hu hv).mul hv
  have hno' : ∀ t ∈ Set.uIcc (0 : ℝ) 1, MvPolynomial.eval ![u t, v t] P ≠ 0 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hno
  have hint0 : IntervalIntegrable
      (fun t ↦ (MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 0 P) * u t) /
        MvPolynomial.eval ![u t, v t] P) volume 0 1 :=
    (hnum0.continuousOn.div hden.continuousOn hno').intervalIntegrable
  have hint1 : IntervalIntegrable
      (fun t ↦ (n : ℂ) * ((MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 1 P) * v t) /
        MvPolynomial.eval ![u t, v t] P)) volume 0 1 :=
    (continuousOn_const.mul (hnum1.continuousOn.div hden.continuousOn hno')).intervalIntegrable
  rw [circleLogDerivIntegral_specializePow]
  have hcongr : (∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 0 P) * u t +
        (n : ℂ) * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 1 P) * v t) /
        MvPolynomial.eval ![u t, v t] P) =
      ∫ t in (0 : ℝ)..1,
        ((MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 0 P) * u t) /
          MvPolynomial.eval ![u t, v t] P +
        (n : ℂ) * ((MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 1 P) * v t) /
          MvPolynomial.eval ![u t, v t] P)) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  change (∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 0 P) * u t +
        (n : ℂ) * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 1 P) * v t) /
        MvPolynomial.eval ![u t, v t] P) = _
  rw [hcongr, intervalIntegral.integral_add hint0 hint1, intervalIntegral.integral_const_mul]

/-- Asymptotic vanishing of the `P_x` CAP integral addend (Section 2.4, line 401): for
`r ∈ [0, 1)`, `0 < g`, and `P(r e(t), 0) ≠ 0` on `[0, 1]`, the first addend
`(2 / (d₀ + n * g)) * ∫_0^1 (P_x(r e(t), r^n e(nt)) r e(t)) / P(r e(t), r^n e(nt)) dt`
converges to `0` as `n → ∞`. -/
theorem tendsto_capXIntegral_zero (P : MvPolynomial (Fin 2) ℂ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (d₀ : ℕ) {g : ℕ} (hg : 0 < g)
    (hP0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval ![r * unitCircleParam t, 0] P ≠ 0) :
    Tendsto (fun n : ℕ ↦
      ((2 / ((d₀ : ℝ) + (n : ℝ) * (g : ℝ)) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1,
          (MvPolynomial.eval
              ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)]
              (MvPolynomial.pderiv 0 P) * (r * unitCircleParam t)) /
            MvPolynomial.eval
              ![r * unitCircleParam t, (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)] P)
      atTop (𝓝 0) := by
  let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)
  let Φ : ℝ × ℂ → ℂ := fun p ↦ MvPolynomial.eval ![r * unitCircleParam p.1, p.2] P
  have hΦ : Continuous Φ := continuous_eval_bivar P
    (continuous_const.mul (continuous_unitCircleParam.comp continuous_fst)) continuous_snd
  have hΦ0_cont : Continuous (fun t : ℝ ↦ ‖Φ (t, 0)‖) :=
    (hΦ.comp (continuous_id.prodMk continuous_const)).norm
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hΦ0_cont.continuousOn
  set m₀ : ℝ := ‖Φ (t₀, 0)‖
  have hm₀_pos : 0 < m₀ := norm_pos_iff.mpr (hP0 t₀ ht₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hΦ.continuousOn) (m₀ / 2) (half_pos hm₀_pos)
  let Ψ : ℝ × ℂ → ℝ := fun p ↦
    ‖MvPolynomial.eval ![r * unitCircleParam p.1, p.2] (MvPolynomial.pderiv 0 P) *
      (r * unitCircleParam p.1)‖
  have hΨ : Continuous Ψ :=
    ((continuous_eval_bivar (MvPolynomial.pderiv 0 P)
      (continuous_const.mul (continuous_unitCircleParam.comp continuous_fst)) continuous_snd).mul
        (continuous_const.mul (continuous_unitCircleParam.comp continuous_fst))).norm
  obtain ⟨p₁, hp₁, hmax⟩ := hK.exists_isMaxOn
    ⟨(0, 0), ⟨Set.left_mem_Icc.mpr zero_le_one, Metric.mem_closedBall_self zero_le_one⟩⟩
    hΨ.continuousOn
  set M : ℝ := Ψ p₁
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hr_pow : ∀ᶠ n : ℕ in atTop, r ^ n < min 1 δ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).eventually
      (gt_mem_nhds (lt_min zero_lt_one hδ_pos))
  have hpre : Tendsto (fun n : ℕ ↦
      |(2 : ℝ) / ((d₀ : ℝ) + (n : ℝ) * (g : ℝ))| * ((M / (m₀ / 2)) * |(1 : ℝ) - 0|))
      atTop (𝓝 0) := by
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
    have hden_top : Tendsto (fun n : ℕ ↦ (d₀ : ℝ) + (n : ℝ) * (g : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop (d₀ : ℝ)
        (tendsto_natCast_atTop_atTop.atTop_mul_const hg_pos)
    have hdiv0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((d₀ : ℝ) + (n : ℝ) * (g : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    simpa only [abs_zero, zero_mul] using
      hdiv0.abs.mul_const ((M / (m₀ / 2)) * |(1 : ℝ) - 0|)
  refine squeeze_zero_norm' ?_ hpre
  filter_upwards [hr_pow] with n hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  set w : ℂ := (r : ℂ) ^ n * unitCircleParam ((n : ℝ) * t)
  have hw_norm : ‖w‖ = r ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      norm_unitCircleParam, mul_one]
  have hw_lt1 : ‖w‖ < 1 := hw_norm.trans_lt (lt_of_lt_of_le hn (min_le_left _ _))
  have hw_ltδ : ‖w‖ < δ := hw_norm.trans_lt (lt_of_lt_of_le hn (min_le_right _ _))
  have htw_K : (t, w) ∈ K := ⟨ht_Icc, Metric.mem_closedBall.mpr (by simpa using hw_lt1.le)⟩
  have ht0_K : (t, (0 : ℂ)) ∈ K := ⟨ht_Icc, Metric.mem_closedBall_self zero_le_one⟩
  have hdist_lt : dist (t, w) (t, (0 : ℂ)) < δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg w)]
    exact hw_ltδ
  have hΦ_close : ‖Φ (t, w) - Φ (t, 0)‖ < m₀ / 2 := by
    simpa [dist_eq_norm] using hδ (t, w) htw_K (t, 0) ht0_K hdist_lt
  have hΦ_min : m₀ ≤ ‖Φ (t, 0)‖ := hmin ht_Icc
  have hΦ_ge : m₀ / 2 ≤ ‖Φ (t, w)‖ := by
    have htri : ‖Φ (t, 0)‖ - ‖Φ (t, w)‖ ≤ ‖Φ (t, w) - Φ (t, 0)‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    linarith
  have hΨ_le : Ψ (t, w) ≤ M := hmax htw_K
  rw [norm_div]
  exact div_le_div₀ hM_nn hΨ_le (half_pos hm₀_pos) hΦ_ge

end CAPMethod

end Papers.arxiv_2509_01015
