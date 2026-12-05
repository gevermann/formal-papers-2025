module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Beals, Jacek Szmigielski, "A
   generalization of the beam problem: Connection to multi-component Camassa-Holm dynamics",
   arXiv:2509.14639 (v1), https://arxiv.org/abs/2509.14639. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14639.GreenPotentials

import Mathlib.Order.Interval.Set.Basic

/-!
# Gauge Transformation `Ω` and Spectral Lax Pair `(S, J_+)` (`α = 1`)

This module formalizes Section 4 of Beals and Szmigielski (`arXiv:2509.14639v1`) for the
generalized `α = 1` Clifford matrix string equation `Φ_xx = (1 + λ M) Φ` on `ℝ`:

1. **Gauge transformation `Ω` (Lemma 4.1, `\eqref{eq:t-DOmega}`–`\eqref{eq:Domegadef}`)**:
   `gauge_deformFlow_eq`, `gauge_deform_eq`, and `gauge_omega_eq` establish
   `Ω_t Ω⁻¹ = (1 / 2) e₁ P_V M_total + λ⁻¹ e₁`.
2. **Asymptotic evolution and spectral Lax pair (Proposition 4.2,
   `\eqref{eq:ABevol}`–`\eqref{eq:LaxS}`)**:
   `laxJPlus`, `laxJMinus`, `asymptotic_AB_evol`, `spectral_lax_pair`, and
   `spectral_lax_pair_pow` establish `A_t = J_+ A + A J_-` and `S_t = [J_+, S]` for
   `S(t) = A(t) e₁`.

## Main declarations

* `gauge_deformFlow_eq`, `gauge_deform_eq`, `gauge_omega_eq`
* `laxJPlus`, `laxJMinus`, `asymptotic_AB_evol`, `spectral_lax_pair`, `spectral_lax_pair_pow`

## Source correspondence

* Section 4, Lemma 4.1 (`\eqref{eq:t-DOmega}`–`\eqref{eq:Domegadef}`): `gauge_deformFlow_eq`,
  `gauge_deform_eq`, `gauge_omega_eq`.
* Section 4, Proposition 4.2 (`\label{prop:AB}`, `\eqref{eq:ABevol}`–`\eqref{eq:LaxS}`):
  `laxJPlus`, `laxJMinus`, `asymptotic_AB_evol`, `spectral_lax_pair`, `spectral_lax_pair_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter MeasureTheory Set Topology

/-! ### Gauge Transformation `Ω` and Spectral Lax Pair `(S, J_+)` (Section 4) -/

/-- Gauge-transformed deformation flow: if `Ψ(x, t) = Φ(x, t) * Ω(t)` solves
`Ψ_t = deformFlow a b Ψ` and `Ω(t)` has right inverse `Ω_inv`, then
`Φ_t + Φ * (Ω_t * Ω_inv) = ((1 / 2) • (a - b_x)) * Φ + b * Φ_x`. -/
theorem gauge_deformFlow_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {Φ : ℝ → ℝ → A} {Ω : ℝ → A} {Ω_inv : A} {a b : ℝ → ℝ → A}
    {x t : ℝ} {Φ_x Φ_t Ω_t : A}
    (hΩ_inv : Ω t * Ω_inv = 1)
    (hΦ_x : HasDerivAt (fun y ↦ Φ y t) Φ_x x)
    (hΦ_t : HasDerivAt (fun s ↦ Φ x s) Φ_t t)
    (hΩ_t : HasDerivAt Ω Ω_t t)
    (hΨ : HasDerivAt (fun s ↦ Φ x s * Ω s)
      (deformFlow (fun y ↦ a y t) (fun y ↦ b y t) (fun y ↦ Φ y t * Ω t) x) t) :
    Φ_t + Φ x t * (Ω_t * Ω_inv) =
      ((1 / 2 : ℝ) • (a x t - deriv (fun y ↦ b y t) x)) * Φ x t + b x t * Φ_x := by
  have hΨ_t := hΦ_t.mul hΩ_t
  have hΨ_x := hΦ_x.mul_const (Ω t)
  have heq := hΨ_t.unique hΨ
  simp only [deformFlow_def, hΨ_x.deriv] at heq
  have hmul := congrArg (· * Ω_inv) heq
  simp only [add_mul, mul_assoc, hΩ_inv, mul_one] at hmul
  exact hmul

/-- Specialization of `gauge_deformFlow_eq` to the `α = 1` Clifford string deformation
`a(x, t) = e₁ * v(x, t)`, `b(x, t) = u(x, t) • 1 + λ⁻¹ • e₁`. -/
theorem gauge_deform_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {Φ : ℝ → ℝ → A} {Ω : ℝ → A} {Ω_inv : A}
    {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ → A} {e₁ : A} {lam x t u_x : ℝ} {Φ_x Φ_t Ω_t : A}
    (hΩ_inv : Ω t * Ω_inv = 1)
    (hu_x : HasDerivAt (fun y ↦ u y t) u_x x)
    (hΦ_x : HasDerivAt (fun y ↦ Φ y t) Φ_x x)
    (hΦ_t : HasDerivAt (fun s ↦ Φ x s) Φ_t t)
    (hΩ_t : HasDerivAt Ω Ω_t t)
    (hΨ : HasDerivAt (fun s ↦ Φ x s * Ω s)
      (deformFlow (fun y ↦ e₁ * v y t)
        (fun y ↦ u y t • (1 : A) + lam⁻¹ • e₁)
        (fun y ↦ Φ y t * Ω t) x) t) :
    Φ_t + Φ x t * (Ω_t * Ω_inv) =
      ((1 / 2 : ℝ) • (e₁ * v x t - u_x • (1 : A))) * Φ x t +
        (u x t • (1 : A) + lam⁻¹ • e₁) * Φ_x := by
  have hb_deriv : HasDerivAt (fun y ↦ u y t • (1 : A) + lam⁻¹ • e₁) (u_x • (1 : A)) x := by
    simpa using (hu_x.smul_const (1 : A)).add_const (lam⁻¹ • e₁)
  have h := gauge_deformFlow_eq (a := fun y s ↦ e₁ * v y s)
    (b := fun y s ↦ u y s • (1 : A) + lam⁻¹ • e₁) hΩ_inv hΦ_x hΦ_t hΩ_t hΨ
  rwa [hb_deriv.deriv] at h

/-- Left-tail gauge equation: when `Φ(x, t) = exp x • 1`, `u(x, t) = u_-(t) exp(2 x)`, and
`v(x, t) = v_-(t)` on an open left-tail ray `(-∞, -R)`, the gauge factor `Ω` satisfies
`Ω_t * Ω⁻¹ = (1 / 2) • (e₁ * v_-(t)) + λ⁻¹ • e₁`. -/
theorem gauge_omega_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {Φ : ℝ → ℝ → A} {Ω : ℝ → A} {Ω_inv : A}
    {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ → A} {e₁ : A} {R lam t : ℝ}
    {u_minus : ℝ → ℝ} {v_minus : ℝ → A} {Ω_t : A}
    (hΩ_inv : Ω t * Ω_inv = 1)
    (hΩ_t : HasDerivAt Ω Ω_t t)
    (hΦ_left : ∀ y ∈ Iio (-R), ∀ s, Φ y s = Real.exp y • (1 : A))
    (hu_left : ∀ y ∈ Iio (-R), ∀ s, u y s = u_minus s * Real.exp (2 * y))
    (hv_left : ∀ y ∈ Iio (-R), ∀ s, v y s = v_minus s)
    (hΨ : ∀ y ∈ Iio (-R), HasDerivAt (fun s ↦ Φ y s * Ω s)
      (deformFlow (fun z ↦ e₁ * v z t)
        (fun z ↦ u z t • (1 : A) + lam⁻¹ • e₁)
        (fun z ↦ Φ z t * Ω t) y) t) :
    Ω_t * Ω_inv = (1 / 2 : ℝ) • (e₁ * v_minus t) + lam⁻¹ • e₁ := by
  set x₀ : ℝ := -R - 1
  have hx₀ : x₀ ∈ Iio (-R) := by simp [x₀]
  have hnhds : Iio (-R) ∈ 𝓝 x₀ := isOpen_Iio.mem_nhds hx₀
  have hu_x : HasDerivAt (fun y ↦ u y t) (2 * u_minus t * Real.exp (2 * x₀)) x₀ :=
    (((hasDerivAt_id x₀).const_mul (2 : ℝ)).exp.const_mul (u_minus t)).congr_of_eventuallyEq
      (eventually_of_mem hnhds fun y hy ↦ hu_left y hy t) |>.congr_deriv
      (by simp; ring)
  have hΦ_x : HasDerivAt (fun y ↦ Φ y t) (Real.exp x₀ • (1 : A)) x₀ := by
    simpa using ((Real.hasDerivAt_exp x₀).smul_const (1 : A)).congr_of_eventuallyEq
      (eventually_of_mem hnhds fun y hy ↦ hΦ_left y hy t)
  have hΦ_t : HasDerivAt (fun s ↦ Φ x₀ s) 0 t :=
    (hasDerivAt_const t (Real.exp x₀ • (1 : A))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hΦ_left x₀ hx₀ s)
  have hg := gauge_deform_eq hΩ_inv hu_x hΦ_x hΦ_t hΩ_t (hΨ x₀ hx₀)
  rw [hΦ_left x₀ hx₀ t, hu_left x₀ hx₀ t, hv_left x₀ hx₀ t] at hg
  have hsim : Real.exp x₀ • (Ω_t * Ω_inv) =
      Real.exp x₀ • ((1 / 2 : ℝ) • (e₁ * v_minus t) + lam⁻¹ • e₁) := by
    calc
      Real.exp x₀ • (Ω_t * Ω_inv)
        = 0 + (Real.exp x₀ • (1 : A)) * (Ω_t * Ω_inv) := by simp
      _ = ((1 / 2 : ℝ) • (e₁ * v_minus t - (2 * u_minus t * Real.exp (2 * x₀)) • (1 : A))) *
            (Real.exp x₀ • (1 : A)) +
          ((u_minus t * Real.exp (2 * x₀)) • (1 : A) + lam⁻¹ • e₁) *
            (Real.exp x₀ • (1 : A)) := hg
      _ = Real.exp x₀ • ((1 / 2 : ℝ) • (e₁ * v_minus t) + lam⁻¹ • e₁) := by
          simp only [mul_smul_comm, mul_one, smul_sub, smul_add, smul_smul]; module
  exact (smul_right_inj (Real.exp_ne_zero x₀)).mp hsim

private lemma projOrthCompl_integral_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) {M : ℝ → W} {R : ℝ}
    (hM_cont : Continuous M) (hsupp : ∀ y ∉ Ioo (-R) R, M y = 0) :
    ∫ y, projOrthCompl F i₁ (M y) = projOrthCompl F i₁ (∫ y, M y) := by
  have hM_int : Integrable M := by
    have hcoord_cont : ∀ ν : Fin d, Continuous (fun y ↦ F.basis.repr (M y) ν) := fun ν ↦
      (F.basis.coord ν).continuous_of_finiteDimensional.comp hM_cont
    have hcoord_supp : ∀ ν : Fin d, ∀ y ∉ Ioo (-R) R, F.basis.repr (M y) ν = 0 :=
      fun ν y hy ↦ by rw [hsupp y hy, map_zero]; rfl
    have heq : M = fun y ↦ ∑ ν : Fin d, (F.basis.repr (M y) ν) • F.basis ν :=
      funext fun y ↦ (F.basis.sum_repr (M y)).symm
    rw [heq]
    have hint : ∀ s : Finset (Fin d),
        Integrable (fun y ↦ ∑ ν ∈ s, (F.basis.repr (M y) ν) • F.basis ν) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((integrable_of_continuous_supp_Ioo (hcoord_cont a) (hcoord_supp a)).smul_const
          (F.basis a)).add ih
    exact hint Finset.univ
  let P_lin : W →ₗ[ℝ] W :=
    LinearMap.id - (F.basis.coord i₁).smulRight (F.basis i₁)
  let P_cont : W →L[ℝ] W := ⟨P_lin, P_lin.continuous_of_finiteDimensional⟩
  have hP_apply : ∀ w : W, P_cont w = projOrthCompl F i₁ w := fun w ↦ by
    simp [P_cont, P_lin, projOrthCompl_def, sub_eq_add_neg]
  simpa only [hP_apply] using P_cont.integral_comp_comm hM_int

/-- Clifford-algebra gauge equation for compactly supported densities `M(x, t)`:
with `u = greenPotentialU (fun y ↦ B (M y s) (F.basis i₁))`,
`v = greenFieldV F i₁ (fun y ↦ M y s)`, and `M_total(t) = ∫ y, M y t`, the left-normalized
solution `Φ(x, s) = exp x • 1` on `(-∞, -R)` determines
`Ω_t * Ω⁻¹ = (1 / 2) • (e₁ * ι(P_V M_total(t))) + λ⁻¹ • e₁`. -/
theorem clifford_gauge_omega_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d)
    {M : ℝ → ℝ → W} {R lam t : ℝ} (hR : 0 < R)
    (hM_cont : ∀ s, Continuous (fun y ↦ M y s))
    (hsupp : ∀ s, ∀ y ∉ Ioo (-R) R, M y s = 0)
    {Φ : ℝ → ℝ → CliffordAlgebra B.toQuadraticMap}
    {Ω : ℝ → CliffordAlgebra B.toQuadraticMap} {Ω_inv Ω_t : CliffordAlgebra B.toQuadraticMap}
    (hΩ_inv : Ω t * Ω_inv = 1)
    (hΩ_t : HasDerivAt Ω Ω_t t)
    (hΦ_left : ∀ y ∈ Iio (-R), ∀ s, Φ y s = Real.exp y • (1 : CliffordAlgebra B.toQuadraticMap))
    (hΨ : ∀ y ∈ Iio (-R), HasDerivAt (fun s ↦ Φ y s * Ω s)
      (deformFlow
        (fun z ↦ CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁) *
          CliffordAlgebra.ι B.toQuadraticMap (greenFieldV F i₁ (fun w ↦ M w t) z))
        (fun z ↦ greenPotentialU (fun w ↦ B (M w t) (F.basis i₁)) z •
            (1 : CliffordAlgebra B.toQuadraticMap) +
          lam⁻¹ • CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁))
        (fun z ↦ Φ z t * Ω t) y) t) :
    let e₁ : CliffordAlgebra B.toQuadraticMap := CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁)
    let M_total : W := ∫ y, M y t
    Ω_t * Ω_inv =
      (1 / 2 : ℝ) • (e₁ * CliffordAlgebra.ι B.toQuadraticMap (projOrthCompl F i₁ M_total)) +
        lam⁻¹ • e₁ := by
  intro e₁ M_total
  let m₁ : ℝ → ℝ → ℝ := fun y s ↦ B (M y s) (F.basis i₁)
  let u : ℝ → ℝ → ℝ := fun y s ↦ greenPotentialU (fun w ↦ m₁ w s) y
  let v : ℝ → ℝ → CliffordAlgebra B.toQuadraticMap := fun y s ↦
    CliffordAlgebra.ι B.toQuadraticMap (greenFieldV F i₁ (fun w ↦ M w s) y)
  let u_minus : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * ∫ y, Real.exp (-2 * y) * m₁ y s
  let v_minus : ℝ → CliffordAlgebra B.toQuadraticMap := fun s ↦
    CliffordAlgebra.ι B.toQuadraticMap (∫ y, projOrthCompl F i₁ (M y s))
  have hm₁_supp : ∀ s, ∀ y ∉ Ioo (-R) R, m₁ y s = 0 := fun s y hy ↦ by
    simp only [m₁, hsupp s y hy, map_zero, LinearMap.zero_apply]
  have hu_left : ∀ y ∈ Iio (-R), ∀ s, u y s = u_minus s * Real.exp (2 * y) := fun y hy s ↦
    greenPotentialU_tail_left (hm₁_supp s) (le_of_lt hy)
  have hv_left : ∀ y ∈ Iio (-R), ∀ s, v y s = v_minus s := fun y hy s ↦
    congrArg (CliffordAlgebra.ι B.toQuadraticMap)
      (greenFieldV_tail_left F i₁ hR (hM_cont s) (hsupp s) (le_of_lt hy))
  have hproj_int : ∫ y, projOrthCompl F i₁ (M y t) = projOrthCompl F i₁ M_total :=
    projOrthCompl_integral_eq F i₁ (hM_cont t) (hsupp t)
  have hg := gauge_omega_eq hΩ_inv hΩ_t hΦ_left hu_left hv_left hΨ
  dsimp only [v_minus, e₁] at hg ⊢
  rwa [hproj_int] at hg

/-- Spectral Lax matrix `J_+(t) = (1/2) e₁ v_+(t) + λ⁻¹ e₁`. -/
noncomputable def laxJPlus {A : Type*} [Ring A] [Algebra ℝ A] (e₁ v_plus : A) (lam : ℝ) : A :=
  (1 / 2 : ℝ) • (e₁ * v_plus) + lam⁻¹ • e₁

lemma laxJPlus_def {A : Type*} [Ring A] [Algebra ℝ A] (e₁ v_plus : A) (lam : ℝ) :
    laxJPlus e₁ v_plus lam = (1 / 2 : ℝ) • (e₁ * v_plus) + lam⁻¹ • e₁ :=
  rfl

/-- Companion asymptotic matrix `J_-(t) = (1/2) e₁ v_+(t) - λ⁻¹ e₁`. -/
noncomputable def laxJMinus {A : Type*} [Ring A] [Algebra ℝ A] (e₁ v_plus : A) (lam : ℝ) : A :=
  (1 / 2 : ℝ) • (e₁ * v_plus) - lam⁻¹ • e₁

lemma laxJMinus_def {A : Type*} [Ring A] [Algebra ℝ A] (e₁ v_plus : A) (lam : ℝ) :
    laxJMinus e₁ v_plus lam = (1 / 2 : ℝ) • (e₁ * v_plus) - lam⁻¹ • e₁ :=
  rfl

/-- Asymptotic evolution of `A(t)` and `B(t)` derived from left- and right-tail asymptotics
together with `v_-(t) = -v_+(t)`:
`A_t = J_+ A + A J_-` and `B_t = J_- B + B J_- + 2 u_+(t) A`. -/
theorem asymptotic_AB_evol {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {Φ : ℝ → ℝ → A} {Ω : ℝ → A} {Ω_inv : A}
    {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ → A} {e₁ : A} {R lam t : ℝ}
    {A_fun B_fun : ℝ → A} {u_minus u_plus : ℝ → ℝ} {v_minus v_plus : ℝ → A}
    {A_t B_t Ω_t : A}
    (hΩ_inv : Ω t * Ω_inv = 1)
    (hΩ_t : HasDerivAt Ω Ω_t t)
    (hv_rel : v_minus t = -v_plus t)
    (hA : HasDerivAt A_fun A_t t)
    (hB : HasDerivAt B_fun B_t t)
    (hΦ_left : ∀ y ∈ Iio (-R), ∀ s, Φ y s = Real.exp y • (1 : A))
    (hu_left : ∀ y ∈ Iio (-R), ∀ s, u y s = u_minus s * Real.exp (2 * y))
    (hv_left : ∀ y ∈ Iio (-R), ∀ s, v y s = v_minus s)
    (hΨ_left : ∀ y ∈ Iio (-R), HasDerivAt (fun s ↦ Φ y s * Ω s)
      (deformFlow (fun z ↦ e₁ * v z t)
        (fun z ↦ u z t • (1 : A) + lam⁻¹ • e₁)
        (fun z ↦ Φ z t * Ω t) y) t)
    (hΦ_right : ∀ y ∈ Ioi R, ∀ s,
      Φ y s = Real.exp y • A_fun s + Real.exp (-y) • B_fun s)
    (hu_right : ∀ y ∈ Ioi R, ∀ s, u y s = u_plus s * Real.exp (-2 * y))
    (hv_right : ∀ y ∈ Ioi R, ∀ s, v y s = v_plus s)
    (hΨ_right : ∀ y ∈ Ioi R, HasDerivAt (fun s ↦ Φ y s * Ω s)
      (deformFlow (fun z ↦ e₁ * v z t)
        (fun z ↦ u z t • (1 : A) + lam⁻¹ • e₁)
        (fun z ↦ Φ z t * Ω t) y) t) :
    A_t = laxJPlus e₁ (v_plus t) lam * A_fun t + A_fun t * laxJMinus e₁ (v_plus t) lam ∧
    B_t = laxJMinus e₁ (v_plus t) lam * B_fun t + B_fun t * laxJMinus e₁ (v_plus t) lam +
      (2 * u_plus t) • A_fun t := by
  have hOmega_eq : Ω_t * Ω_inv = -laxJMinus e₁ (v_plus t) lam := by
    rw [gauge_omega_eq hΩ_inv hΩ_t hΦ_left hu_left hv_left hΨ_left, hv_rel, laxJMinus]
    simp only [mul_neg, smul_neg, neg_sub]
    abel
  set Jp := laxJPlus e₁ (v_plus t) lam
  set Jm := laxJMinus e₁ (v_plus t) lam
  set C₁ : A := A_t - (Jp * A_fun t + A_fun t * Jm)
  set C₂ : A := B_t - (Jm * B_fun t + B_fun t * Jm + (2 * u_plus t) • A_fun t)
  have hcomb_zero : ∀ y ∈ Ioi R, Real.exp y • C₁ + Real.exp (-y) • C₂ = 0 := by
    intro y hy
    have hnhds : Ioi R ∈ 𝓝 y := isOpen_Ioi.mem_nhds hy
    have hu_x : HasDerivAt (fun z ↦ u z t) (-2 * u_plus t * Real.exp (-2 * y)) y :=
      (((hasDerivAt_id y).const_mul (-2 : ℝ)).exp.const_mul (u_plus t)).congr_of_eventuallyEq
        (eventually_of_mem hnhds fun z hz ↦ hu_right z hz t) |>.congr_deriv
        (by simp; ring)
    have hΦ_x : HasDerivAt (fun z ↦ Φ z t)
        (Real.exp y • A_fun t - Real.exp (-y) • B_fun t) y := by
      refine ((Real.hasDerivAt_exp y).smul_const (A_fun t) |>.add
        ((hasDerivAt_id y).neg.exp.smul_const (B_fun t))).congr_of_eventuallyEq
        (eventually_of_mem hnhds fun z hz ↦ hΦ_right z hz t) |>.congr_deriv ?_
      simp [sub_eq_add_neg]
    have hΦ_t : HasDerivAt (fun s ↦ Φ y s) (Real.exp y • A_t + Real.exp (-y) • B_t) t :=
      ((hA.const_smul (Real.exp y)).add (hB.const_smul (Real.exp (-y)))).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ hΦ_right y hy s)
    have hg := gauge_deform_eq hΩ_inv hu_x hΦ_x hΦ_t hΩ_t (hΨ_right y hy)
    rw [hΦ_right y hy t, hu_right y hy t, hv_right y hy t, hOmega_eq] at hg
    have hexp1 : Real.exp y * Real.exp (-2 * y) = Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    have hexp2 : Real.exp (-y) * Real.exp (-2 * y) = Real.exp (-3 * y) := by
      rw [← Real.exp_add]; ring_nf
    have hlhs : (Real.exp y • A_t + Real.exp (-y) • B_t) +
        (Real.exp y • A_fun t + Real.exp (-y) • B_fun t) * (-Jm) =
        Real.exp y • (A_t - A_fun t * Jm) + Real.exp (-y) • (B_t - B_fun t * Jm) := by
      simp only [add_mul, mul_neg, smul_mul_assoc, smul_sub]; abel
    have hrhs : ((1 / 2 : ℝ) • (e₁ * v_plus t - (-2 * u_plus t * Real.exp (-2 * y)) • (1 : A))) *
          (Real.exp y • A_fun t + Real.exp (-y) • B_fun t) +
        ((u_plus t * Real.exp (-2 * y)) • (1 : A) + lam⁻¹ • e₁) *
          (Real.exp y • A_fun t - Real.exp (-y) • B_fun t) =
        Real.exp y • (Jp * A_fun t) +
          Real.exp (-y) • (Jm * B_fun t + (2 * u_plus t) • A_fun t) := by
      simp only [Jp, Jm, laxJPlus, laxJMinus, sub_mul, add_mul, mul_sub, mul_add,
        smul_mul_assoc, mul_smul_comm, one_mul, smul_sub, smul_add, smul_smul]
      have hc1 : Real.exp y * (1 / 2 * (-2 * u_plus t * Real.exp (-2 * y))) =
          -(u_plus t * Real.exp (-y)) := by
        calc Real.exp y * (1 / 2 * (-2 * u_plus t * Real.exp (-2 * y)))
            = -(u_plus t * (Real.exp y * Real.exp (-2 * y))) := by ring
          _ = -(u_plus t * Real.exp (-y)) := by rw [hexp1]
      have hc2 : Real.exp (-y) * (1 / 2 * (-2 * u_plus t * Real.exp (-2 * y))) =
          -(u_plus t * Real.exp (-3 * y)) := by
        calc Real.exp (-y) * (1 / 2 * (-2 * u_plus t * Real.exp (-2 * y)))
            = -(u_plus t * (Real.exp (-y) * Real.exp (-2 * y))) := by ring
          _ = -(u_plus t * Real.exp (-3 * y)) := by rw [hexp2]
      have hc3 : Real.exp y * (u_plus t * Real.exp (-2 * y)) = u_plus t * Real.exp (-y) := by
        rw [← mul_assoc, mul_comm (Real.exp y), mul_assoc, hexp1]
      have hc4 : Real.exp (-y) * (u_plus t * Real.exp (-2 * y)) = u_plus t * Real.exp (-3 * y) := by
        rw [← mul_assoc, mul_comm (Real.exp (-y)), mul_assoc, hexp2]
      rw [hc1, hc2, hc3, hc4]
      module
    have heq' : Real.exp y • (A_t - A_fun t * Jm) + Real.exp (-y) • (B_t - B_fun t * Jm) =
        Real.exp y • (Jp * A_fun t) +
          Real.exp (-y) • (Jm * B_fun t + (2 * u_plus t) • A_fun t) := by
      rw [← hlhs, ← hrhs, hg]
    calc
      Real.exp y • C₁ + Real.exp (-y) • C₂
        = (Real.exp y • (A_t - A_fun t * Jm) + Real.exp (-y) • (B_t - B_fun t * Jm)) -
          (Real.exp y • (Jp * A_fun t) +
            Real.exp (-y) • (Jm * B_fun t + (2 * u_plus t) • A_fun t)) := by
          simp only [C₁, C₂, smul_sub, smul_add]; abel
      _ = 0 := sub_eq_zero.mpr heq'
  have hscaled : ∀ y ∈ Ioi R, C₁ + Real.exp (-2 * y) • C₂ = 0 := fun y hy ↦ by
    have h0 := congrArg (Real.exp (-y) • ·) (hcomb_zero y hy)
    rw [smul_zero, smul_add, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add] at h0
    have h1 : -y + y = 0 := by ring
    have h2 : -y + -y = -2 * y := by ring
    rw [h1, h2, Real.exp_zero] at h0
    simpa using h0
  have hlim : Tendsto (fun y : ℝ ↦ C₁ + Real.exp (-2 * y) • C₂) atTop (𝓝 C₁) := by
    simpa using tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).smul_const C₂)
  have hconst0 : Tendsto (fun y : ℝ ↦ C₁ + Real.exp (-2 * y) • C₂) atTop (𝓝 (0 : A)) :=
    tendsto_const_nhds.congr' (eventually_of_mem (Ioi_mem_atTop R) fun y hy ↦ (hscaled y hy).symm)
  have hC1 : C₁ = 0 := tendsto_nhds_unique hlim hconst0
  have hC2_smul : Real.exp (-(R + 1)) • C₂ = 0 := by
    have h0 := hcomb_zero (R + 1) (by simp); rwa [hC1, smul_zero, zero_add] at h0
  have hC2 : C₂ = 0 := (smul_eq_zero.mp hC2_smul).resolve_left (Real.exp_ne_zero _)
  exact ⟨sub_eq_zero.mp hC1, sub_eq_zero.mp hC2⟩

/-- Spectral Lax pair identity: if `A_t = J_+ A + A J_-` and `e₁` anticommutes with `v_+`,
then `S(t) = A(t) * e₁` satisfies `S_t = J_+ * S - S * J_+`. -/
theorem spectral_lax_pair {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {A_fun : ℝ → A} {e₁ v_plus A_t : A} {lam t : ℝ}
    (hanti : e₁ * v_plus = -(v_plus * e₁))
    (hA : HasDerivAt A_fun A_t t)
    (hA_eq : A_t = laxJPlus e₁ v_plus lam * A_fun t + A_fun t * laxJMinus e₁ v_plus lam) :
    let S : ℝ → A := fun s ↦ A_fun s * e₁
    let Jp : A := laxJPlus e₁ v_plus lam
    HasDerivAt S (Jp * S t - S t * Jp) t := by
  intro S Jp
  have hanti' : v_plus * e₁ = -(e₁ * v_plus) := by rw [← neg_inj, neg_neg, hanti]
  have hJm_e1 : laxJMinus e₁ v_plus lam * e₁ = -e₁ * Jp := by
    simp only [laxJMinus, laxJPlus, Jp, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, neg_mul]
    rw [mul_assoc e₁ v_plus e₁, hanti', mul_neg, smul_neg]
    module
  refine (hA.mul_const e₁).congr_deriv ?_
  change A_t * e₁ = Jp * (A_fun t * e₁) - (A_fun t * e₁) * Jp
  rw [hA_eq, add_mul, mul_assoc (A_fun t) (laxJMinus e₁ v_plus lam) e₁, hJm_e1]
  dsimp only [Jp]
  simp only [neg_mul, mul_neg, sub_eq_add_neg, mul_assoc]

/-- End-to-end Clifford algebra asymptotic evolution and spectral Lax pair `(S, J_+)` for
compactly supported densities `M(x, t)` with `u = greenPotentialU`, `v = greenFieldV`, and
`v_+ = -ι(∫ P_V M(y, t) dy)`: proves `A_t = J_+ A + A J_-`, `B_t = J_- B + B J_- + 2 u_+ A`,
and `(A e₁)_t = [J_+, A e₁]` without any auxiliary bridge hypotheses. -/
theorem clifford_spectral_lax_pair {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d)
    {M : ℝ → ℝ → W} {R lam t : ℝ} (hR : 0 < R)
    (hM_cont : ∀ s, Continuous (fun y ↦ M y s))
    (hsupp : ∀ s, ∀ y ∉ Ioo (-R) R, M y s = 0)
    {Φ : ℝ → ℝ → CliffordAlgebra B.toQuadraticMap}
    {Ω A_fun B_fun : ℝ → CliffordAlgebra B.toQuadraticMap}
    {Ω_inv Ω_t A_t B_t : CliffordAlgebra B.toQuadraticMap}
    (hΩ_inv : Ω t * Ω_inv = 1)
    (hΩ_t : HasDerivAt Ω Ω_t t)
    (hA : HasDerivAt A_fun A_t t)
    (hB : HasDerivAt B_fun B_t t)
    (hΦ_left : ∀ y ∈ Iio (-R), ∀ s, Φ y s = Real.exp y • (1 : CliffordAlgebra B.toQuadraticMap))
    (hΦ_right : ∀ y ∈ Ioi R, ∀ s,
      Φ y s = Real.exp y • A_fun s + Real.exp (-y) • B_fun s)
    (hΨ : ∀ y ∈ Iio (-R) ∪ Ioi R, HasDerivAt (fun s ↦ Φ y s * Ω s)
      (deformFlow
        (fun z ↦ CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁) *
          CliffordAlgebra.ι B.toQuadraticMap (greenFieldV F i₁ (fun w ↦ M w t) z))
        (fun z ↦ greenPotentialU (fun w ↦ B (M w t) (F.basis i₁)) z •
            (1 : CliffordAlgebra B.toQuadraticMap) +
          lam⁻¹ • CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁))
        (fun z ↦ Φ z t * Ω t) y) t) :
    let e₁ : CliffordAlgebra B.toQuadraticMap := CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁)
    let u_plus : ℝ := -(1 / 2 : ℝ) * ∫ y, Real.exp (2 * y) * B (M y t) (F.basis i₁)
    let v_plus : CliffordAlgebra B.toQuadraticMap :=
      CliffordAlgebra.ι B.toQuadraticMap (-∫ y, projOrthCompl F i₁ (M y t))
    let S : ℝ → CliffordAlgebra B.toQuadraticMap := fun s ↦ A_fun s * e₁
    let Jp : CliffordAlgebra B.toQuadraticMap := laxJPlus e₁ v_plus lam
    A_t = Jp * A_fun t + A_fun t * laxJMinus e₁ v_plus lam ∧
    B_t = laxJMinus e₁ v_plus lam * B_fun t + B_fun t * laxJMinus e₁ v_plus lam +
      (2 * u_plus) • A_fun t ∧
    HasDerivAt S (Jp * S t - S t * Jp) t := by
  intro e₁ u_plus v_plus S Jp
  let m₁ : ℝ → ℝ → ℝ := fun y s ↦ B (M y s) (F.basis i₁)
  let u : ℝ → ℝ → ℝ := fun y s ↦ greenPotentialU (fun w ↦ m₁ w s) y
  let v : ℝ → ℝ → CliffordAlgebra B.toQuadraticMap := fun y s ↦
    CliffordAlgebra.ι B.toQuadraticMap (greenFieldV F i₁ (fun w ↦ M w s) y)
  let u_minus_fn : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * ∫ y, Real.exp (-2 * y) * m₁ y s
  let u_plus_fn : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * ∫ y, Real.exp (2 * y) * m₁ y s
  let v_minus_fn : ℝ → CliffordAlgebra B.toQuadraticMap := fun s ↦
    CliffordAlgebra.ι B.toQuadraticMap (∫ y, projOrthCompl F i₁ (M y s))
  let v_plus_fn : ℝ → CliffordAlgebra B.toQuadraticMap := fun s ↦
    CliffordAlgebra.ι B.toQuadraticMap (-∫ y, projOrthCompl F i₁ (M y s))
  have hm₁_supp : ∀ s, ∀ y ∉ Ioo (-R) R, m₁ y s = 0 := fun s y hy ↦ by
    simp only [m₁, hsupp s y hy, map_zero, LinearMap.zero_apply]
  have hv_rel : v_minus_fn t = -v_plus_fn t := by
    dsimp only [v_minus_fn, v_plus_fn]
    rw [map_neg, neg_neg]
  obtain ⟨hA_eq, hB_eq⟩ := asymptotic_AB_evol (A := CliffordAlgebra B.toQuadraticMap)
    hΩ_inv hΩ_t hv_rel hA hB hΦ_left
    (u := u) (v := v) (u_minus := u_minus_fn) (u_plus := u_plus_fn)
    (fun y hy s ↦ greenPotentialU_tail_left (hm₁_supp s) (le_of_lt hy))
    (fun y hy s ↦ congrArg (CliffordAlgebra.ι B.toQuadraticMap)
      (greenFieldV_tail_left F i₁ hR (hM_cont s) (hsupp s) (le_of_lt hy)))
    (fun y hy ↦ hΨ y (Or.inl hy))
    hΦ_right
    (fun y hy s ↦ greenPotentialU_tail_right (hm₁_supp s) (le_of_lt hy))
    (fun y hy s ↦ congrArg (CliffordAlgebra.ι B.toQuadraticMap)
      (greenFieldV_tail_right F i₁ hR (hM_cont s) (hsupp s) (le_of_lt hy)))
    (fun y hy ↦ hΨ y (Or.inr hy))
  have hproj_int : ∫ y, projOrthCompl F i₁ (M y t) = projOrthCompl F i₁ (∫ y, M y t) :=
    projOrthCompl_integral_eq F i₁ (hM_cont t) (hsupp t)
  have hanti : e₁ * v_plus = -(v_plus * e₁) := by
    dsimp only [e₁, v_plus]
    rw [hproj_int, map_neg, mul_neg, neg_mul, clifford_ι_e1_mul_projOrthCompl F i₁ (∫ y, M y t)]
  exact ⟨hA_eq, hB_eq, spectral_lax_pair hanti hA hA_eq⟩

/-- Power Lax invariance `(S^k)_t = [J_+, S^k]` for all `k : ℕ`, showing isospectrality of
all powers (and hence traces/invariants) of `S(t) = A(t) e₁`. -/
theorem spectral_lax_pair_pow {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {S : ℝ → A} {Jp S_t : A} {t : ℝ}
    (hS : HasDerivAt S S_t t) (hLax : S_t = Jp * S t - S t * Jp) :
    ∀ k : ℕ, HasDerivAt (fun s ↦ S s ^ k) (Jp * S t ^ k - S t ^ k * Jp) t := by
  intro k
  induction k with
  | zero => simpa using hasDerivAt_const t (1 : A)
  | succ k ih =>
    have hpow : (fun s ↦ S s ^ (k + 1)) = fun s ↦ S s ^ k * S s := funext fun s ↦ pow_succ (S s) k
    rw [hpow]
    refine (ih.mul hS).congr_deriv ?_
    rw [hLax, pow_succ]
    noncomm_ring

end Papers.arxiv_2509_14639
