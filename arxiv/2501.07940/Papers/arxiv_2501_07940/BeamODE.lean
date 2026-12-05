module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Formánková Levá, Gabriela Holubová,
   "Notes on number of one-troughed travelling waves in asymmetrically supported bending beam",
   arXiv:2501.07940, https://arxiv.org/abs/2501.07940v1, DOI:
   https://doi.org/10.21136/AM.2025.0035-25. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Travelling-Wave Reduction, ODE Classification, and Gluing for the Beam Equation

This module formalizes the analytical setup of the asymmetrically supported bending-beam PDE and
its even one-troughed travelling-wave reduction from Hana Formánková Levá and Gabriela Holubová,
*Notes on number of one-troughed travelling waves in asymmetrically supported bending beam*
(`arXiv:2501.07940v1`).

## Main declarations

* `IsBeamPDESolution`, `travellingWaveProfileToPDE`, `IsTravellingWaveProfile`,
  `IsEvenOneTroughedWave`: classical travelling-wave formulation of
  $u_{\tau\tau} + u_{xxxx} + a u^+ - b u^- = 1$ and its reduced profile ODE.
* `isBeamPDESolution_travellingWave_iff`, `travellingWaveProfileToPDE_injective`,
  `not_exists_shift_of_even_one_troughed`, `evenOneTroughed_crossing_structure`: PDE/ODE bridge,
  shift rigidity for even decaying waves, and the two-crossing structure $\{t_1, -t_1\}$.
* `lam`, `om`, `kappa1`, `kappa2`: characteristic roots for the outer ($z \ge -1$) and inner
  ($z \le -1$) linear regimes.
* `eqOn_of_fourthOrder_ode`: interval Cauchy uniqueness on convex sets for constant-coefficient
  fourth-order linear ODEs.
* `z1Profile`, `eq_z1Profile_of_ode_decay`, `eq_zero_of_ode_decay_both`: exact classification of
  decaying solutions of $z^{(4)} + c^2 z'' + z = 0$.
* `z2Profile`, `eq_z2Profile_of_even_ode`: exact classification of even solutions of
  $z^{(4)} + c^2 z'' + \xi z = 1 - \xi$ on $[t_1, -t_1]$.
* `gluedWave`, `isEvenOneTroughedWave_gluedWave`: $C^4$ gluing of $z_1$ and $z_2$ into a global
  even one-troughed travelling wave.

## Source correspondence

* Section 1 and Section 2 of `arXiv:2501.07940v1`: PDE boundary value problem, travelling-wave
  ansatz, piecewise linear ODEs, characteristic parameters $\lambda, \omega, \kappa_1, \kappa_2$,
  parametrized outer solution $z_1$, even inner solution $z_2$, and $C^4$ matching at $t_1 < 0$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2501_07940

/-! ### 1. PDE and Travelling-Wave ODE -/

/-- Classical solution of the asymmetrically supported bending-beam PDE
$u_{\tau\tau} + u_{xxxx} + a u^+ - b u^- = 1$ on $\mathbb{R} \times (0, \infty)$ with far-field
boundary conditions $u(x, \tau) \to 1/a$ and $u_x(x, \tau) \to 0$ as $|x| \to +\infty$. -/
def IsBeamPDESolution (a b : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ∀ τ > 0, ContDiffAt ℝ 2 (fun s ↦ u (x, s)) τ) ∧
  (∀ τ > 0, ContDiff ℝ 4 (fun y ↦ u (y, τ))) ∧
  (∀ x : ℝ, ∀ τ > 0,
    iteratedDeriv 2 (fun s ↦ u (x, s)) τ + iteratedDeriv 4 (fun y ↦ u (y, τ)) x +
      a * max (u (x, τ)) 0 - b * max (-(u (x, τ))) 0 = 1) ∧
  (∀ τ > 0,
    Tendsto (fun x ↦ u (x, τ)) (cocompact ℝ) (nhds (1 / a)) ∧
    Tendsto (fun x ↦ deriv (fun y ↦ u (y, τ)) x) (cocompact ℝ) (nhds 0))

/-- Defining formula for `IsBeamPDESolution`. -/
theorem isBeamPDESolution_def (a b : ℝ) (u : ℝ × ℝ → ℝ) :
    IsBeamPDESolution a b u ↔
      (∀ x : ℝ, ∀ τ > 0, ContDiffAt ℝ 2 (fun s ↦ u (x, s)) τ) ∧
      (∀ τ > 0, ContDiff ℝ 4 (fun y ↦ u (y, τ))) ∧
      (∀ x : ℝ, ∀ τ > 0,
        iteratedDeriv 2 (fun s ↦ u (x, s)) τ + iteratedDeriv 4 (fun y ↦ u (y, τ)) x +
          a * max (u (x, τ)) 0 - b * max (-(u (x, τ))) 0 = 1) ∧
      (∀ τ > 0,
        Tendsto (fun x ↦ u (x, τ)) (cocompact ℝ) (nhds (1 / a)) ∧
        Tendsto (fun x ↦ deriv (fun y ↦ u (y, τ)) x) (cocompact ℝ) (nhds 0)) :=
  Iff.rfl

/-- Lift of a travelling-wave profile $z$ to a space-time function
$u(x, \tau) = (1 + z(a^{1/4} x - c \sqrt{a}\, \tau)) / a$. -/
noncomputable def travellingWaveProfileToPDE (a c : ℝ) (z : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + z (a ^ ((1 : ℝ) / 4) * p.1 - c * Real.sqrt a * p.2)) / a

/-- Evaluation formula for `travellingWaveProfileToPDE`. -/
@[simp, grind =]
theorem travellingWaveProfileToPDE_apply (a c : ℝ) (z : ℝ → ℝ) (p : ℝ × ℝ) :
    travellingWaveProfileToPDE a c z p =
      (1 + z (a ^ ((1 : ℝ) / 4) * p.1 - c * Real.sqrt a * p.2)) / a :=
  rfl

/-- A $C^4$ homoclinic travelling-wave profile $z : \mathbb{R} \to \mathbb{R}$ solving
$z^{(4)} + c^2 z'' + (z + 1)^+ - \xi (z + 1)^- - 1 = 0$ with $z, z' \to 0$ as $|t| \to +\infty$. -/
def IsTravellingWaveProfile (c ξ : ℝ) (z : ℝ → ℝ) : Prop :=
  ContDiff ℝ 4 z ∧
  (∀ t : ℝ, iteratedDeriv 4 z t + c ^ 2 * iteratedDeriv 2 z t +
    max (z t + 1) 0 - ξ * max (-(z t + 1)) 0 - 1 = 0) ∧
  Tendsto z (cocompact ℝ) (nhds 0) ∧
  Tendsto (deriv z) (cocompact ℝ) (nhds 0)

/-- Defining formula for `IsTravellingWaveProfile`. -/
theorem isTravellingWaveProfile_def (c ξ : ℝ) (z : ℝ → ℝ) :
    IsTravellingWaveProfile c ξ z ↔
      ContDiff ℝ 4 z ∧
      (∀ t : ℝ, iteratedDeriv 4 z t + c ^ 2 * iteratedDeriv 2 z t +
        max (z t + 1) 0 - ξ * max (-(z t + 1)) 0 - 1 = 0) ∧
      Tendsto z (cocompact ℝ) (nhds 0) ∧
      Tendsto (deriv z) (cocompact ℝ) (nhds 0) :=
  Iff.rfl

/-- An even one-troughed travelling-wave profile: an even `IsTravellingWaveProfile` crossing the
level $-1$ at exactly two points. -/
def IsEvenOneTroughedWave (c ξ : ℝ) (z : ℝ → ℝ) : Prop :=
  IsTravellingWaveProfile c ξ z ∧ (∀ t : ℝ, z (-t) = z t) ∧ ({t : ℝ | z t = -1}).ncard = 2

/-- Defining formula for `IsEvenOneTroughedWave`. -/
theorem isEvenOneTroughedWave_def (c ξ : ℝ) (z : ℝ → ℝ) :
    IsEvenOneTroughedWave c ξ z ↔
      IsTravellingWaveProfile c ξ z ∧ (∀ t : ℝ, z (-t) = z t) ∧
        ({t : ℝ | z t = -1}).ncard = 2 :=
  Iff.rfl

private lemma iteratedDeriv_comp_affine {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (α β x : ℝ) :
    iteratedDeriv n (fun t ↦ f (α * t + β)) x = α ^ n * iteratedDeriv n f (α * x + β) := by
  have hshift : ContDiff ℝ n (fun u ↦ f (u + β)) := by fun_prop
  have h1 := congrFun (iteratedDeriv_comp_const_mul hshift α) x
  simpa only [iteratedDeriv_comp_add_const] using h1

private lemma tendsto_affine_cocompact {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    Tendsto (fun x : ℝ ↦ α * x + β) (cocompact ℝ) (cocompact ℝ) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · constructor
    · exact (tendsto_atTop_add_const_right _ β
        (tendsto_id.const_mul_atBot_of_neg hneg)).mono_right le_sup_right
    · exact (tendsto_atBot_add_const_right _ β
        (tendsto_id.const_mul_atTop_of_neg hneg)).mono_right le_sup_left
  · constructor
    · exact (tendsto_atBot_add_const_right _ β
        (tendsto_id.const_mul_atBot hpos)).mono_right le_sup_left
    · exact (tendsto_atTop_add_const_right _ β
        (tendsto_id.const_mul_atTop hpos)).mono_right le_sup_right

private lemma tendsto_comp_affine_cocompact_iff {f : ℝ → ℝ} {α β L : ℝ} (hα : α ≠ 0) :
    Tendsto (fun x : ℝ ↦ f (α * x + β)) (cocompact ℝ) (nhds L) ↔
      Tendsto f (cocompact ℝ) (nhds L) := by
  constructor
  · intro h
    refine (h.comp (tendsto_affine_cocompact (inv_ne_zero hα) (-(α⁻¹ * β)))).congr fun t ↦ ?_
    have harg : α * (α⁻¹ * t + -(α⁻¹ * β)) + β = t := by
      field_simp [hα]
      ring
    rw [Function.comp_apply, harg]
  · exact fun h ↦ h.comp (tendsto_affine_cocompact hα β)

private lemma rpow_quarter_pos {a : ℝ} (ha : 0 < a) : 0 < a ^ ((1 : ℝ) / 4) :=
  Real.rpow_pos_of_pos ha _

private lemma rpow_quarter_pow_four {a : ℝ} (ha : 0 < a) :
    (a ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num

/-- Equivalence between the bending-beam PDE on `travellingWaveProfileToPDE a c z` and the
reduced fourth-order travelling-wave ODE for $z$ with ratio $\xi = b / a$. -/
theorem isBeamPDESolution_travellingWave_iff {a b c : ℝ} (ha : 0 < a) {z : ℝ → ℝ}
    (hz : ContDiff ℝ 4 z) :
    IsBeamPDESolution a b (travellingWaveProfileToPDE a c z) ↔
      IsTravellingWaveProfile c (b / a) z := by
  let α : ℝ := a ^ ((1 : ℝ) / 4)
  have hα_pos : 0 < α := rpow_quarter_pos ha
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα4 : α ^ 4 = a := rpow_quarter_pow_four ha
  have ha_ne : a ≠ 0 := ha.ne'
  have h_time_deriv : ∀ x τ : ℝ,
      iteratedDeriv 2 (fun s ↦ travellingWaveProfileToPDE a c z (x, s)) τ =
        c ^ 2 * iteratedDeriv 2 z (α * x - c * Real.sqrt a * τ) := fun x τ ↦ by
    have hfun : (fun s ↦ travellingWaveProfileToPDE a c z (x, s)) =
        fun s ↦ (1 + z ((-(c * Real.sqrt a)) * s + α * x)) / a := by
      ext s; simp only [travellingWaveProfileToPDE_apply, α]; ring_nf
    rw [hfun, iteratedDeriv_div_const, iteratedDeriv_const_add (by norm_num),
      iteratedDeriv_comp_affine (hz.of_le (by norm_num)) (-(c * Real.sqrt a)) (α * x) τ]
    rw [show (-(c * Real.sqrt a)) ^ 2 = c ^ 2 * a by rw [neg_sq, mul_pow, Real.sq_sqrt ha.le],
      show -(c * Real.sqrt a) * τ + α * x = α * x - c * Real.sqrt a * τ by ring]
    field_simp [ha_ne]
  have hslice_y : ∀ τ : ℝ, (fun y ↦ travellingWaveProfileToPDE a c z (y, τ)) =
      fun y ↦ (1 + z (α * y + -(c * Real.sqrt a * τ))) / a := fun τ ↦ by
    ext y; simp only [travellingWaveProfileToPDE_apply, sub_eq_add_neg, α]
  have h_space_deriv : ∀ x τ : ℝ,
      iteratedDeriv 4 (fun y ↦ travellingWaveProfileToPDE a c z (y, τ)) x =
        iteratedDeriv 4 z (α * x - c * Real.sqrt a * τ) := fun x τ ↦ by
    rw [hslice_y, iteratedDeriv_div_const, iteratedDeriv_const_add (by norm_num),
      iteratedDeriv_comp_affine hz α (-(c * Real.sqrt a * τ)) x, hα4, ← sub_eq_add_neg,
      mul_div_cancel_left₀ _ ha_ne]
  have h_space_deriv1 : ∀ x τ : ℝ,
      deriv (fun y ↦ travellingWaveProfileToPDE a c z (y, τ)) x =
        (α / a) * deriv z (α * x - c * Real.sqrt a * τ) := fun x τ ↦ by
    rw [← iteratedDeriv_one, hslice_y, iteratedDeriv_div_const,
      iteratedDeriv_const_add (by norm_num),
      iteratedDeriv_comp_affine (hz.of_le (by norm_num)) α (-(c * Real.sqrt a * τ)) x,
      iteratedDeriv_one, pow_one, ← sub_eq_add_neg]
    ring
  have h_jump : ∀ t : ℝ,
      a * max ((1 + z t) / a) 0 - b * max (-((1 + z t) / a)) 0 - 1 =
        max (z t + 1) 0 - (b / a) * max (-(z t + 1)) 0 - 1 := fun t ↦ by
    have h1 : a * max ((1 + z t) / a) 0 = max (z t + 1) 0 := by
      rw [mul_max_of_nonneg _ _ ha.le, mul_zero, mul_div_cancel₀ _ ha_ne, add_comm]
    have hmax : a⁻¹ * max (-(z t + 1)) 0 = max (a⁻¹ * -(z t + 1)) 0 := by
      rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le), mul_zero]
    have h2 : b * max (-((1 + z t) / a)) 0 = (b / a) * max (-(z t + 1)) 0 := by
      rw [show -((1 + z t) / a) = a⁻¹ * -(z t + 1) by ring, ← hmax]
      ring
    rw [h1, h2]
  constructor
  · rintro ⟨_, _, hpde, hbc⟩
    refine ⟨hz, ?_, ?_⟩
    · intro t
      have hp := hpde ((t + c * Real.sqrt a) / α) 1 zero_lt_one
      have harg : α * ((t + c * Real.sqrt a) / α) - c * Real.sqrt a * 1 = t := by
        rw [mul_div_cancel₀ _ hα_ne, mul_one, add_sub_cancel_right]
      rw [h_time_deriv, h_space_deriv, travellingWaveProfileToPDE_apply] at hp
      change c ^ 2 * iteratedDeriv 2 z (α * ((t + c * Real.sqrt a) / α) - c * Real.sqrt a * 1) +
          iteratedDeriv 4 z (α * ((t + c * Real.sqrt a) / α) - c * Real.sqrt a * 1) +
          a * max ((1 + z (α * ((t + c * Real.sqrt a) / α) - c * Real.sqrt a * 1)) / a) 0 -
          b * max (-((1 + z (α * ((t + c * Real.sqrt a) / α) - c * Real.sqrt a * 1)) / a)) 0 = 1
        at hp
      rw [harg] at hp
      linarith [h_jump t]
    · obtain ⟨hbc0, hbc1⟩ := hbc 1 zero_lt_one
      constructor
      · have h0 : Tendsto (fun x ↦ a * ((1 + z (α * x + -(c * Real.sqrt a))) / a) - 1)
            (cocompact ℝ) (nhds (a * (1 / a) - 1)) := by
          have hbc0' : Tendsto (fun x ↦ (1 + z (α * x + -(c * Real.sqrt a))) / a)
              (cocompact ℝ) (nhds (1 / a)) := by
            simpa only [travellingWaveProfileToPDE_apply, mul_one, sub_eq_add_neg] using hbc0
          exact (hbc0'.const_mul a).sub tendsto_const_nhds
        rw [show a * (1 / a) - 1 = 0 by field_simp [ha_ne]; ring] at h0
        exact (tendsto_comp_affine_cocompact_iff hα_ne).mp <| h0.congr fun x ↦ by
          rw [mul_div_cancel₀ _ ha_ne, add_sub_cancel_left]
      · have h1 : Tendsto (fun x ↦ (a / α) * ((α / a) * deriv z (α * x + -(c * Real.sqrt a))))
            (cocompact ℝ) (nhds ((a / α) * 0)) := by
          refine (hbc1.congr fun x ↦ ?_).const_mul (a / α)
          rw [h_space_deriv1 x 1, mul_one, sub_eq_add_neg]
        rw [mul_zero] at h1
        exact (tendsto_comp_affine_cocompact_iff hα_ne).mp <| h1.congr fun x ↦ by
          rw [← mul_assoc, show (a / α) * (α / a) = 1 by field_simp [ha_ne, hα_ne], one_mul]
  · rintro ⟨_, hode, hlim0, hlim1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x τ _
      have hcd2 : ContDiff ℝ 2 z := hz.of_le (by norm_num)
      exact (show ContDiff ℝ 2 (fun s ↦ travellingWaveProfileToPDE a c z (x, s)) by
        unfold travellingWaveProfileToPDE; fun_prop).contDiffAt
    · intro τ _
      unfold travellingWaveProfileToPDE; fun_prop
    · intro x τ _
      rw [h_time_deriv, h_space_deriv, travellingWaveProfileToPDE_apply]
      linarith [hode (α * x - c * Real.sqrt a * τ), h_jump (α * x - c * Real.sqrt a * τ)]
    · intro τ _
      refine ⟨?_, ?_⟩
      · have haff := (tendsto_comp_affine_cocompact_iff
          (β := -(c * Real.sqrt a * τ)) hα_ne).mpr hlim0
        have hscale := ((tendsto_const_nhds (x := (1 : ℝ))).add haff).div_const a
        rw [add_zero] at hscale
        exact hscale.congr fun x ↦ by
          simp only [travellingWaveProfileToPDE_apply, sub_eq_add_neg, α]
      · have haff := (tendsto_comp_affine_cocompact_iff
          (β := -(c * Real.sqrt a * τ)) hα_ne).mpr hlim1
        have hscale := haff.const_mul (α / a)
        rw [mul_zero] at hscale
        exact hscale.congr fun x ↦ by rw [h_space_deriv1 x τ, sub_eq_add_neg]

/-- Injectivity of `travellingWaveProfileToPDE a c` in the profile $z$ when $a > 0$. -/
theorem travellingWaveProfileToPDE_injective {a c : ℝ} (ha : 0 < a) :
    Function.Injective (travellingWaveProfileToPDE a c) := by
  intro z₁ z₂ h
  ext t
  have hpt := congrFun h (t / a ^ ((1 : ℝ) / 4), 0)
  simp only [travellingWaveProfileToPDE_apply, mul_zero, sub_zero] at hpt
  rw [mul_div_cancel₀ _ (rpow_quarter_pos ha).ne'] at hpt
  have h1 := congrArg (· * a) hpt
  simp only [div_mul_cancel₀ _ ha.ne'] at h1
  linarith

/-- Two even functions that are translates of each other, tend to $0$ at infinity, and attain
$-1$ must coincide with zero shift. -/
theorem not_exists_shift_of_even_one_troughed {z₁ z₂ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hz₁_even : ∀ t, z₁ (-t) = z₁ t) (hz₂_even : ∀ t, z₂ (-t) = z₂ t)
    (hz₁_lim : Tendsto z₁ (cocompact ℝ) (nhds 0)) (ht₁ : z₁ t₁ = -1)
    (hshift : ∀ t, z₂ t = z₁ (t - t₀)) :
    t₀ = 0 ∧ z₁ = z₂ := by
  have hper : ∀ t : ℝ, z₁ (t + 2 * t₀) = z₁ t := fun t ↦ by
    calc
      z₁ (t + 2 * t₀) = z₁ (-(t + 2 * t₀)) := (hz₁_even _).symm
      _ = z₁ (-(t + t₀) - t₀) := by ring_nf
      _ = z₂ (-(t + t₀)) := (hshift _).symm
      _ = z₂ (t + t₀) := hz₂_even _
      _ = z₁ (t + t₀ - t₀) := hshift _
      _ = z₁ t := by ring_nf
  have hseq : ∀ n : ℕ, z₁ (t₁ + (n : ℝ) * (2 * t₀)) = -1 := fun n ↦ by
    induction n with
    | zero => simpa using ht₁
    | succ n ih =>
      have : t₁ + ((n + 1 : ℕ) : ℝ) * (2 * t₀) = (t₁ + (n : ℝ) * (2 * t₀)) + 2 * t₀ := by
        push_cast; ring
      rw [this, hper, ih]
  have ht0 : t₀ = 0 := by
    by_contra hne
    have h2ne : 2 * t₀ ≠ 0 := mul_ne_zero two_ne_zero hne
    have htend : Tendsto (fun n : ℕ ↦ t₁ + (n : ℝ) * (2 * t₀)) atTop (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      rcases lt_or_gt_of_ne h2ne with hneg | hpos
      · exact (tendsto_atBot_add_const_left _ t₁
          (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg)).mono_right le_sup_left
      · exact (tendsto_atTop_add_const_left _ t₁
          (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)).mono_right le_sup_right
    have hlim1 : Tendsto (fun n : ℕ ↦ z₁ (t₁ + (n : ℝ) * (2 * t₀))) atTop (nhds (-1)) := by
      simp_rw [hseq]; exact tendsto_const_nhds
    have : (0 : ℝ) = -1 := tendsto_nhds_unique (hz₁_lim.comp htend) hlim1
    norm_num at this
  refine ⟨ht0, ?_⟩
  ext t
  rw [hshift t, ht0, sub_zero]

/-! ### 2. Characteristic Parameters and Algebraic Identities -/

/-- Real part $\lambda = \frac{1}{2}\sqrt{2 - c^2}$ of the characteristic roots of
$z^{(4)} + c^2 z'' + z = 0$. -/
noncomputable def lam (c : ℝ) : ℝ := Real.sqrt (2 - c ^ 2) / 2

/-- Defining formula for `lam`. -/
theorem lam_def (c : ℝ) : lam c = Real.sqrt (2 - c ^ 2) / 2 := rfl

/-- Imaginary part $\omega = \frac{1}{2}\sqrt{2 + c^2}$ of the characteristic roots of
$z^{(4)} + c^2 z'' + z = 0$. -/
noncomputable def om (c : ℝ) : ℝ := Real.sqrt (2 + c ^ 2) / 2

/-- Defining formula for `om`. -/
theorem om_def (c : ℝ) : om c = Real.sqrt (2 + c ^ 2) / 2 := rfl

/-- Smaller frequency $\kappa_1 = \sqrt{(c^2 - \sqrt{c^4 - 4\xi})/2}$ for
$z^{(4)} + c^2 z'' + \xi z = 1 - \xi$. -/
noncomputable def kappa1 (c ξ : ℝ) : ℝ :=
  Real.sqrt ((c ^ 2 - Real.sqrt (c ^ 4 - 4 * ξ)) / 2)

/-- Defining formula for `kappa1`. -/
theorem kappa1_def (c ξ : ℝ) :
    kappa1 c ξ = Real.sqrt ((c ^ 2 - Real.sqrt (c ^ 4 - 4 * ξ)) / 2) := rfl

/-- Larger frequency $\kappa_2 = \sqrt{(c^2 + \sqrt{c^4 - 4\xi})/2}$ for
$z^{(4)} + c^2 z'' + \xi z = 1 - \xi$. -/
noncomputable def kappa2 (c ξ : ℝ) : ℝ :=
  Real.sqrt ((c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ)) / 2)

/-- Defining formula for `kappa2`. -/
theorem kappa2_def (c ξ : ℝ) :
    kappa2 c ξ = Real.sqrt ((c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ)) / 2) := rfl

/-- Positivity of $\lambda(c)$ for $c^2 < 2$. -/
theorem lam_pos {c : ℝ} (hc : c ^ 2 < 2) : 0 < lam c :=
  div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos

/-- Positivity of $\omega(c)$ for all $c \in \mathbb{R}$. -/
theorem om_pos (c : ℝ) : 0 < om c :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos

private lemma two_mul_lam (c : ℝ) : 2 * lam c = Real.sqrt (2 - c ^ 2) := by
  rw [lam_def]; ring

private lemma lam_sq {c : ℝ} (hc : c ^ 2 ≤ 2) : lam c ^ 2 = (2 - c ^ 2) / 4 := by
  rw [lam_def, div_pow, Real.sq_sqrt (by linarith)]; norm_num

private lemma om_sq (c : ℝ) : om c ^ 2 = (2 + c ^ 2) / 4 := by
  rw [om_def, div_pow, Real.sq_sqrt (by positivity)]; norm_num

/-- Identity $\lambda(c)^2 + \omega(c)^2 = 1$ for $c^2 \le 2$. -/
theorem lam_sq_add_om_sq {c : ℝ} (hc : c ^ 2 ≤ 2) : lam c ^ 2 + om c ^ 2 = 1 := by
  rw [lam_sq hc, om_sq]; ring

/-- Identity $\lambda(c)^2 - \omega(c)^2 = -c^2 / 2$ for $c^2 \le 2$. -/
theorem lam_sq_sub_om_sq {c : ℝ} (hc : c ^ 2 ≤ 2) : lam c ^ 2 - om c ^ 2 = -c ^ 2 / 2 := by
  rw [lam_sq hc, om_sq]; ring

/-- Product identity $2 \lambda(c) \omega(c) = \frac{1}{2}\sqrt{4 - c^4}$ for $c^2 \le 2$. -/
theorem two_mul_lam_mul_om {c : ℝ} (hc : c ^ 2 ≤ 2) :
    2 * lam c * om c = Real.sqrt (4 - c ^ 4) / 2 := by
  rw [lam_def, om_def]
  have hmul : Real.sqrt (2 - c ^ 2) * Real.sqrt (2 + c ^ 2) = Real.sqrt (4 - c ^ 4) := by
    rw [← Real.sqrt_mul (by linarith)]
    ring_nf
  calc
    2 * (Real.sqrt (2 - c ^ 2) / 2) * (Real.sqrt (2 + c ^ 2) / 2)
        = Real.sqrt (2 - c ^ 2) * Real.sqrt (2 + c ^ 2) / 2 := by ring
    _ = Real.sqrt (4 - c ^ 4) / 2 := by rw [hmul]

/-- Positivity of $\kappa_1(c, \xi)$ for $0 < \xi \le c^4 / 4$. -/
theorem kappa1_pos {c ξ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ ≤ c ^ 4 / 4) : 0 < kappa1 c ξ := by
  rw [kappa1_def]
  have hc4 : 0 < c ^ 4 := by linarith
  have hc2 : 0 < c ^ 2 := by nlinarith [sq_nonneg c]
  have hsqrt : Real.sqrt (c ^ 4 - 4 * ξ) < c ^ 2 := by
    rw [Real.sqrt_lt' hc2]
    nlinarith
  exact Real.sqrt_pos.mpr (by linarith)

/-- Positivity of $\kappa_2(c, \xi)$ for $c \ne 0$. -/
theorem kappa2_pos {c ξ : ℝ} (hc : c ≠ 0) : 0 < kappa2 c ξ := by
  rw [kappa2_def]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hnonneg : 0 ≤ Real.sqrt (c ^ 4 - 4 * ξ) := Real.sqrt_nonneg _
  exact Real.sqrt_pos.mpr (by linarith)

/-- Strict ordering $\kappa_1(c, \xi) < \kappa_2(c, \xi)$ for $\xi < c^4 / 4$. -/
theorem kappa1_lt_kappa2 {c ξ : ℝ} (hξ : ξ < c ^ 4 / 4) : kappa1 c ξ < kappa2 c ξ := by
  rw [kappa1_def, kappa2_def]
  have hdisc : 0 < Real.sqrt (c ^ 4 - 4 * ξ) := Real.sqrt_pos.mpr (by linarith)
  have hpos : 0 < (c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ)) / 2 := by
    have : 0 ≤ c ^ 2 := sq_nonneg c
    linarith
  rcases le_or_gt 0 ((c ^ 2 - Real.sqrt (c ^ 4 - 4 * ξ)) / 2) with hnonneg | hneg
  · exact Real.sqrt_lt_sqrt hnonneg (by linarith)
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]
    exact Real.sqrt_pos.mpr hpos

private lemma kappa1_sq {c ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    kappa1 c ξ ^ 2 = (c ^ 2 - Real.sqrt (c ^ 4 - 4 * ξ)) / 2 := by
  rw [kappa1_def, Real.sq_sqrt]
  have hsqrt : Real.sqrt (c ^ 4 - 4 * ξ) ≤ c ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg c)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

private lemma kappa2_sq {c ξ : ℝ} :
    kappa2 c ξ ^ 2 = (c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ)) / 2 := by
  rw [kappa2_def, Real.sq_sqrt]
  have : 0 ≤ c ^ 2 := sq_nonneg c
  have : 0 ≤ Real.sqrt (c ^ 4 - 4 * ξ) := Real.sqrt_nonneg _
  linarith

/-- Sum identity $\kappa_1(c, \xi)^2 + \kappa_2(c, \xi)^2 = c^2$ for $0 \le \xi$. -/
theorem kappa1_sq_add_kappa2_sq {c ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    kappa1 c ξ ^ 2 + kappa2 c ξ ^ 2 = c ^ 2 := by
  rw [kappa1_sq hξ0, kappa2_sq]; ring

/-- Product identity $\kappa_1(c, \xi)^2 \kappa_2(c, \xi)^2 = \xi$ for $0 \le \xi \le c^4 / 4$. -/
theorem kappa1_sq_mul_kappa2_sq {c ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ c ^ 4 / 4) :
    kappa1 c ξ ^ 2 * kappa2 c ξ ^ 2 = ξ := by
  rw [kappa1_sq hξ0, kappa2_sq]
  have hsq : Real.sqrt (c ^ 4 - 4 * ξ) ^ 2 = c ^ 4 - 4 * ξ := Real.sq_sqrt (by linarith)
  calc
    ((c ^ 2 - Real.sqrt (c ^ 4 - 4 * ξ)) / 2) * ((c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ)) / 2)
        = (c ^ 4 - Real.sqrt (c ^ 4 - 4 * ξ) ^ 2) / 4 := by ring
    _ = (c ^ 4 - (c ^ 4 - 4 * ξ)) / 4 := by rw [hsq]
    _ = ξ := by ring

/-- Difference identity $\kappa_2(c, \xi)^2 - \kappa_1(c, \xi)^2 = \sqrt{c^4 - 4\xi}$ for
$0 \le \xi$. -/
theorem kappa2_sq_sub_kappa1_sq {c ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2 = Real.sqrt (c ^ 4 - 4 * ξ) := by
  rw [kappa1_sq hξ0, kappa2_sq]; ring

/-- Bound $\kappa_1(c, \xi)^2 < 1$ for $c^2 < 2$ and $0 \le \xi$. -/
theorem kappa1_sq_lt_one {c ξ : ℝ} (hc2 : c ^ 2 < 2) (hξ0 : 0 ≤ ξ) :
    kappa1 c ξ ^ 2 < 1 := by
  rw [kappa1_sq hξ0]
  have hnonneg : 0 ≤ Real.sqrt (c ^ 4 - 4 * ξ) := Real.sqrt_nonneg _
  linarith

private lemma kappa1_char {c ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ c ^ 4 / 4) :
    kappa1 c ξ ^ 4 - c ^ 2 * kappa1 c ξ ^ 2 + ξ = 0 := by
  nlinarith [kappa1_sq_add_kappa2_sq hξ0 (c := c), kappa1_sq_mul_kappa2_sq hξ0 hξ]

private lemma kappa2_char {c ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ c ^ 4 / 4) :
    kappa2 c ξ ^ 4 - c ^ 2 * kappa2 c ξ ^ 2 + ξ = 0 := by
  nlinarith [kappa1_sq_add_kappa2_sq hξ0 (c := c), kappa1_sq_mul_kappa2_sq hξ0 hξ]

/-! ### 3. Interval Cauchy Uniqueness for Fourth-Order Linear ODEs -/

private noncomputable def jet4 (f : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (f t, deriv f t, iteratedDeriv 2 f t, iteratedDeriv 3 f t)

private def vecField4 (a₂ a₀ b₀ : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x.2.1, x.2.2.1, x.2.2.2, b₀ - a₂ * x.2.2.1 - a₀ * x.1)

private lemma lipschitzWith_vecField4 (a₂ a₀ b₀ : ℝ) :
    LipschitzWith (max 1 (‖a₂‖₊ + ‖a₀‖₊)) (vecField4 a₂ a₀ b₀) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  let K : NNReal := max 1 (‖a₂‖₊ + ‖a₀‖₊)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left (1 : NNReal) (‖a₂‖₊ + ‖a₀‖₊)
  have hK2 : |a₂| + |a₀| ≤ (K : ℝ) := by
    change ‖a₂‖ + ‖a₀‖ ≤ (K : ℝ)
    exact_mod_cast le_max_right (1 : NNReal) (‖a₂‖₊ + ‖a₀‖₊)
  have hd0 : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have hd1 : dist x.2.1 y.2.1 ≤ dist x y := (le_max_left _ _).trans (le_max_right _ _)
  have hd2 : dist x.2.2.1 y.2.2.1 ≤ dist x y :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hd3 : dist x.2.2.2 y.2.2.2 ≤ dist x y :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hd_last :
      dist (b₀ - a₂ * x.2.2.1 - a₀ * x.1) (b₀ - a₂ * y.2.2.1 - a₀ * y.1) ≤ (K : ℝ) * dist x y := by
    rw [Real.dist_eq]
    have hdiff : (b₀ - a₂ * x.2.2.1 - a₀ * x.1) - (b₀ - a₂ * y.2.2.1 - a₀ * y.1) =
        a₂ * (y.2.2.1 - x.2.2.1) + a₀ * (y.1 - x.1) := by ring
    rw [hdiff]
    calc
      |a₂ * (y.2.2.1 - x.2.2.1) + a₀ * (y.1 - x.1)|
          ≤ |a₂ * (y.2.2.1 - x.2.2.1)| + |a₀ * (y.1 - x.1)| := abs_add_le _ _
      _ = |a₂| * dist x.2.2.1 y.2.2.1 + |a₀| * dist x.1 y.1 := by
          rw [abs_mul, abs_mul, dist_comm x.2.2.1, dist_comm x.1, Real.dist_eq, Real.dist_eq]
      _ ≤ |a₂| * dist x y + |a₀| * dist x y := by gcongr
      _ = (|a₂| + |a₀|) * dist x y := by ring
      _ ≤ (K : ℝ) * dist x y := by gcongr
  change max (dist x.2.1 y.2.1)
      (max (dist x.2.2.1 y.2.2.1)
        (max (dist x.2.2.2 y.2.2.2)
          (dist (b₀ - a₂ * x.2.2.1 - a₀ * x.1) (b₀ - a₂ * y.2.2.1 - a₀ * y.1)))) ≤
    (K : ℝ) * dist x y
  refine max_le (hd1.trans (le_mul_of_one_le_left dist_nonneg hK1)) ?_
  refine max_le (hd2.trans (le_mul_of_one_le_left dist_nonneg hK1)) ?_
  exact max_le (hd3.trans (le_mul_of_one_le_left dist_nonneg hK1)) hd_last

private lemma hasDerivAt_jet4 {a₂ a₀ b₀ : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {t : ℝ}
    (hf_ode : iteratedDeriv 4 f t + a₂ * iteratedDeriv 2 f t + a₀ * f t = b₀) :
    HasDerivAt (jet4 f) (vecField4 a₂ a₀ b₀ (jet4 f t)) t := by
  have hd0 : HasDerivAt f (deriv f t) t :=
    (hf.differentiable_iteratedDeriv 0 (by norm_num) t).hasDerivAt
  have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
    have h := (hf.differentiable_iteratedDeriv 1 (by norm_num) t).hasDerivAt
    rw [iteratedDeriv_one] at h
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h
  have hd2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f t) t := by
    have h := (hf.differentiable_iteratedDeriv 2 (by norm_num) t).hasDerivAt
    rw [iteratedDeriv_succ (n := 2)]
    exact h
  have hd3 : HasDerivAt (iteratedDeriv 3 f) (b₀ - a₂ * iteratedDeriv 2 f t - a₀ * f t) t := by
    have hd := (hf.differentiable_iteratedDeriv 3 (by norm_num) t).hasDerivAt
    rw [← iteratedDeriv_succ] at hd
    rwa [show iteratedDeriv 4 f t = b₀ - a₂ * iteratedDeriv 2 f t - a₀ * f t by linarith] at hd
  exact hd0.prodMk (hd1.prodMk (hd2.prodMk hd3))

private lemma continuous_jet4 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) : Continuous (jet4 f) := by
  have h0 : Continuous f := hf.continuous_iteratedDeriv 0 (by norm_num)
  have h1 : Continuous (deriv f) := by
    simpa [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have h2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 (by norm_num)
  have h3 : Continuous (iteratedDeriv 3 f) := hf.continuous_iteratedDeriv 3 (by norm_num)
  exact h0.prodMk (h1.prodMk (h2.prodMk h3))

/-- Interval Cauchy uniqueness on any convex set $s \subseteq \mathbb{R}$ for the fourth-order
constant-coefficient linear ODE $f^{(4)} + a_2 f'' + a_0 f = b_0$. -/
theorem eqOn_of_fourthOrder_ode {a₂ a₀ b₀ : ℝ} {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) {f g : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    (hf_ode : ∀ t ∈ s,
      iteratedDeriv 4 f t + a₂ * iteratedDeriv 2 f t + a₀ * f t = b₀)
    (hg_ode : ∀ t ∈ s,
      iteratedDeriv 4 g t + a₂ * iteratedDeriv 2 g t + a₀ * g t = b₀)
    (h0 : f t₀ = g t₀) (h1 : deriv f t₀ = deriv g t₀)
    (h2 : iteratedDeriv 2 f t₀ = iteratedDeriv 2 g t₀)
    (h3 : iteratedDeriv 3 f t₀ = iteratedDeriv 3 g t₀) :
    Set.EqOn f g s := by
  intro t ht
  have hv := fun _ : ℝ ↦ lipschitzWith_vecField4 a₂ a₀ b₀
  have hinit : jet4 f t₀ = jet4 g t₀ := by simp [jet4, h0, h1, h2, h3]
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsub : Set.Icc t t₀ ⊆ s := hs.ordConnected.out ht ht₀
    have heq := ODE_solution_unique_of_mem_Icc_left (fun r _ ↦ (hv r).lipschitzOnWith)
      (continuous_jet4 hf).continuousOn
      (fun r hr ↦ (hasDerivAt_jet4 hf (hf_ode r (hsub ⟨hr.1.le, hr.2⟩))).hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _)
      (continuous_jet4 hg).continuousOn
      (fun r hr ↦ (hasDerivAt_jet4 hg (hg_ode r (hsub ⟨hr.1.le, hr.2⟩))).hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _) hinit
    exact congrArg Prod.fst (heq ⟨le_rfl, hlt.le⟩)
  · exact h0
  · have hsub : Set.Icc t₀ t ⊆ s := hs.ordConnected.out ht₀ ht
    have heq := ODE_solution_unique hv
      (continuous_jet4 hf).continuousOn
      (fun r hr ↦ (hasDerivAt_jet4 hf (hf_ode r (hsub ⟨hr.1, hr.2.le⟩))).hasDerivWithinAt)
      (continuous_jet4 hg).continuousOn
      (fun r hr ↦ (hasDerivAt_jet4 hg (hg_ode r (hsub ⟨hr.1, hr.2.le⟩))).hasDerivWithinAt)
      hinit
    exact congrArg Prod.fst (heq ⟨hgt.le, le_rfl⟩)

/-! ### 4. Classification of the Outer Decaying Profile `z₁` -/

private noncomputable def dampedMode (l w t₁ A B t : ℝ) : ℝ :=
  Real.exp (l * (t - t₁)) * (A * Real.cos (w * (t - t₁)) + B * Real.sin (w * (t - t₁)))

private lemma contDiff_dampedMode (l w t₁ A B : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (dampedMode l w t₁ A B) := by
  unfold dampedMode; fun_prop

private lemma hasDerivAt_dampedMode (l w t₁ A B t : ℝ) :
    HasDerivAt (dampedMode l w t₁ A B)
      (dampedMode l w t₁ (l * A + w * B) (l * B - w * A) t) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (l * (s - t₁)))
      (l * Real.exp (l * (t - t₁))) t := by
    simpa only [mul_one, mul_comm (Real.exp _)] using
      (((hasDerivAt_id' t).sub_const t₁).const_mul l).exp
  have hcos : HasDerivAt (fun s ↦ Real.cos (w * (s - t₁))) (-Real.sin (w * (t - t₁)) * w) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const t₁).const_mul w).cos
  have hsin : HasDerivAt (fun s ↦ Real.sin (w * (s - t₁))) (Real.cos (w * (t - t₁)) * w) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const t₁).const_mul w).sin
  refine (hexp.mul ((hcos.const_mul A).fun_add (hsin.const_mul B))).congr_deriv ?_
  dsimp only [dampedMode]
  ring

private lemma deriv_dampedMode (l w t₁ A B : ℝ) :
    deriv (dampedMode l w t₁ A B) = dampedMode l w t₁ (l * A + w * B) (l * B - w * A) :=
  funext fun t ↦ (hasDerivAt_dampedMode l w t₁ A B t).deriv

private lemma iteratedDeriv_two_dampedMode (l w t₁ A B : ℝ) :
    iteratedDeriv 2 (dampedMode l w t₁ A B) =
      dampedMode l w t₁ ((l ^ 2 - w ^ 2) * A + 2 * l * w * B)
        ((l ^ 2 - w ^ 2) * B - 2 * l * w * A) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_dampedMode, deriv_dampedMode]
  ext t; dsimp only [dampedMode]; ring

private lemma iteratedDeriv_three_dampedMode (l w t₁ A B : ℝ) :
    iteratedDeriv 3 (dampedMode l w t₁ A B) =
      dampedMode l w t₁ ((l ^ 3 - 3 * l * w ^ 2) * A + (3 * l ^ 2 * w - w ^ 3) * B)
        ((l ^ 3 - 3 * l * w ^ 2) * B - (3 * l ^ 2 * w - w ^ 3) * A) := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_dampedMode, deriv_dampedMode]
  ext t; dsimp only [dampedMode]; ring

private lemma iteratedDeriv_four_dampedMode (l w t₁ A B : ℝ) :
    iteratedDeriv 4 (dampedMode l w t₁ A B) =
      dampedMode l w t₁ ((l ^ 4 - 6 * l ^ 2 * w ^ 2 + w ^ 4) * A +
          (4 * l ^ 3 * w - 4 * l * w ^ 3) * B)
        ((l ^ 4 - 6 * l ^ 2 * w ^ 2 + w ^ 4) * B -
          (4 * l ^ 3 * w - 4 * l * w ^ 3) * A) := by
  rw [iteratedDeriv_succ, iteratedDeriv_three_dampedMode, deriv_dampedMode]
  ext t; dsimp only [dampedMode]; ring

private lemma dampedMode_self (l w t₁ A B : ℝ) : dampedMode l w t₁ A B t₁ = A := by
  simp [dampedMode]

private lemma dampedMode_ode {c l w : ℝ} (h1 : l ^ 2 + w ^ 2 = 1)
    (h2 : l ^ 2 - w ^ 2 = -c ^ 2 / 2) (t₁ A B t : ℝ) :
    iteratedDeriv 4 (dampedMode l w t₁ A B) t +
      c ^ 2 * iteratedDeriv 2 (dampedMode l w t₁ A B) t +
      dampedMode l w t₁ A B t = 0 := by
  rw [iteratedDeriv_four_dampedMode, iteratedDeriv_two_dampedMode]
  have hc2 : c ^ 2 = 2 * (w ^ 2 - l ^ 2) := by linarith
  have h1sq : (l ^ 2 + w ^ 2) ^ 2 = 1 := by rw [h1]; norm_num
  have hcos : l ^ 4 - 6 * l ^ 2 * w ^ 2 + w ^ 4 + c ^ 2 * (l ^ 2 - w ^ 2) + 1 = 0 := by
    rw [hc2, ← h1sq]; ring
  have hsin : 4 * l ^ 3 * w - 4 * l * w ^ 3 + c ^ 2 * (2 * l * w) = 0 := by
    rw [hc2]; ring
  dsimp only [dampedMode]
  linear_combination
    (Real.exp (l * (t - t₁)) * (A * Real.cos (w * (t - t₁)) + B * Real.sin (w * (t - t₁)))) * hcos +
    (Real.exp (l * (t - t₁)) * (B * Real.cos (w * (t - t₁)) - A * Real.sin (w * (t - t₁)))) * hsin

private lemma abs_trig_combo_le (A B x : ℝ) :
    |A * Real.cos x + B * Real.sin x| ≤ |A| + |B| := by
  calc
    |A * Real.cos x + B * Real.sin x|
        ≤ |A * Real.cos x| + |B * Real.sin x| := abs_add_le _ _
    _ = |A| * |Real.cos x| + |B| * |Real.sin x| := by rw [abs_mul, abs_mul]
    _ ≤ |A| * 1 + |B| * 1 := by
        gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
    _ = |A| + |B| := by ring

private lemma tendsto_dampedMode_atBot {l w t₁ A B : ℝ} (hl : 0 < l) :
    Tendsto (dampedMode l w t₁ A B) atBot (nhds 0) := by
  have hexp : Tendsto (fun t ↦ Real.exp (l * (t - t₁))) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp <|
      (tendsto_atBot_add_const_right _ (-t₁) tendsto_id).const_mul_atBot hl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (by simpa using hexp.mul_const (|A| + |B|))
  rw [Real.norm_eq_abs, dampedMode, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_trig_combo_le A B _) (Real.exp_pos _).le

/-- Parametrized decaying solution of $z^{(4)} + c^2 z'' + z = 0$ satisfying $z(t_1) = -1$ and
$z'(t_1) = \theta$. -/
noncomputable def z1Profile (c t₁ θ t : ℝ) : ℝ :=
  Real.exp (lam c * (t - t₁)) *
    (-Real.cos (om c * (t - t₁)) + ((θ + lam c) / om c) * Real.sin (om c * (t - t₁)))

/-- Evaluation formula for `z1Profile`. -/
@[simp, grind =]
theorem z1Profile_apply (c t₁ θ t : ℝ) :
    z1Profile c t₁ θ t =
      Real.exp (lam c * (t - t₁)) *
        (-Real.cos (om c * (t - t₁)) + ((θ + lam c) / om c) * Real.sin (om c * (t - t₁))) :=
  rfl

private lemma z1Profile_eq_dampedMode (c t₁ θ : ℝ) :
    z1Profile c t₁ θ = dampedMode (lam c) (om c) t₁ (-1) ((θ + lam c) / om c) := by
  ext t; simp [z1Profile, dampedMode]

/-- Smoothness of `z1Profile` to arbitrary order. -/
theorem contDiff_z1Profile (c t₁ θ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (z1Profile c t₁ θ) := by
  rw [z1Profile_eq_dampedMode]
  exact contDiff_dampedMode _ _ _ _ _

/-- `z1Profile` solves $z^{(4)} + c^2 z'' + z = 0$ everywhere on $\mathbb{R}$ when $c^2 \le 2$. -/
theorem z1Profile_ode {c : ℝ} (hc2 : c ^ 2 ≤ 2) (t₁ θ t : ℝ) :
    iteratedDeriv 4 (z1Profile c t₁ θ) t + c ^ 2 * iteratedDeriv 2 (z1Profile c t₁ θ) t +
      z1Profile c t₁ θ t = 0 := by
  rw [z1Profile_eq_dampedMode]
  exact dampedMode_ode (lam_sq_add_om_sq hc2) (lam_sq_sub_om_sq hc2) t₁ _ _ t

/-- Decay of `z1Profile` to $0$ as $t \to -\infty$ for $c^2 < 2$. -/
theorem tendsto_z1Profile_atBot {c : ℝ} (hc2 : c ^ 2 < 2) (t₁ θ : ℝ) :
    Tendsto (z1Profile c t₁ θ) atBot (nhds 0) := by
  rw [z1Profile_eq_dampedMode]
  exact tendsto_dampedMode_atBot (lam_pos hc2)

/-- Decay of `deriv (z1Profile c t₁ θ)` to $0$ as $t \to -\infty$ for $c^2 < 2$. -/
theorem tendsto_deriv_z1Profile_atBot {c : ℝ} (hc2 : c ^ 2 < 2) (t₁ θ : ℝ) :
    Tendsto (deriv (z1Profile c t₁ θ)) atBot (nhds 0) := by
  rw [z1Profile_eq_dampedMode, deriv_dampedMode]
  exact tendsto_dampedMode_atBot (lam_pos hc2)

/-- Value of `z1Profile c t₁ θ` at $t_1$ is $-1$. -/
theorem z1Profile_self (c t₁ θ : ℝ) : z1Profile c t₁ θ t₁ = -1 := by
  simp [z1Profile]

/-- Derivative of `z1Profile c t₁ θ` at $t_1$ is $\theta$. -/
@[simp]
theorem deriv_z1Profile_self (c t₁ θ : ℝ) : deriv (z1Profile c t₁ θ) t₁ = θ := by
  rw [z1Profile_eq_dampedMode, deriv_dampedMode, dampedMode_self]
  have hom : om c ≠ 0 := (om_pos c).ne'
  field_simp [hom]
  ring

/-- Second derivative of `z1Profile c t₁ θ` at $t_1$ is $1 + \theta \sqrt{2 - c^2}$ for
$c^2 \le 2$. -/
theorem iteratedDeriv_two_z1Profile_self {c : ℝ} (hc2 : c ^ 2 ≤ 2) (t₁ θ : ℝ) :
    iteratedDeriv 2 (z1Profile c t₁ θ) t₁ = 1 + θ * Real.sqrt (2 - c ^ 2) := by
  rw [z1Profile_eq_dampedMode, iteratedDeriv_two_dampedMode, dampedMode_self]
  have hom : om c ≠ 0 := (om_pos c).ne'
  have hsum : lam c ^ 2 + om c ^ 2 = 1 := lam_sq_add_om_sq hc2
  have h2lam : 2 * lam c = Real.sqrt (2 - c ^ 2) := two_mul_lam c
  calc
    (lam c ^ 2 - om c ^ 2) * (-1) + 2 * lam c * om c * ((θ + lam c) / om c)
        = (lam c ^ 2 + om c ^ 2) + θ * (2 * lam c) := by field_simp [hom]; ring
    _ = 1 + θ * Real.sqrt (2 - c ^ 2) := by rw [hsum, h2lam]

/-- Third derivative of `z1Profile c t₁ θ` at $t_1$ is $\sqrt{2 - c^2} + \theta(1 - c^2)$ for
$c^2 \le 2$. -/
theorem iteratedDeriv_three_z1Profile_self {c : ℝ} (hc2 : c ^ 2 ≤ 2) (t₁ θ : ℝ) :
    iteratedDeriv 3 (z1Profile c t₁ θ) t₁ = Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2) := by
  rw [z1Profile_eq_dampedMode, iteratedDeriv_three_dampedMode, dampedMode_self]
  have hom : om c ≠ 0 := (om_pos c).ne'
  have hsum : lam c ^ 2 + om c ^ 2 = 1 := lam_sq_add_om_sq hc2
  have hsub : lam c ^ 2 - om c ^ 2 = -c ^ 2 / 2 := lam_sq_sub_om_sq hc2
  have h31 : 3 * lam c ^ 2 - om c ^ 2 = 1 - c ^ 2 := by linarith
  calc
    (lam c ^ 3 - 3 * lam c * om c ^ 2) * (-1) +
        (3 * lam c ^ 2 * om c - om c ^ 3) * ((θ + lam c) / om c)
        = (2 * lam c) * (lam c ^ 2 + om c ^ 2) + θ * (3 * lam c ^ 2 - om c ^ 2) := by
          field_simp [hom]; ring
    _ = Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2) := by rw [two_mul_lam, hsum, h31, mul_one]

private lemma four_mode_decomposition {c t₁ : ℝ} (hc2 : c ^ 2 < 2) {s : Set ℝ}
    (hs : Convex ℝ s) (ht₁ : t₁ ∈ s) {z : ℝ → ℝ} (hz : ContDiff ℝ 4 z)
    (hode : ∀ t ∈ s, iteratedDeriv 4 z t + c ^ 2 * iteratedDeriv 2 z t + z t = 0) :
    ∃ A₁ A₂ A₃ A₄ : ℝ, ∀ t ∈ s,
      z t = dampedMode (lam c) (om c) t₁ A₁ A₂ t +
        dampedMode (-lam c) (om c) t₁ A₃ A₄ t := by
  let l : ℝ := lam c
  let w : ℝ := om c
  have hl : l ≠ 0 := (lam_pos hc2).ne'
  have hw : w ≠ 0 := (om_pos c).ne'
  have hsum : l ^ 2 + w ^ 2 = 1 := lam_sq_add_om_sq hc2.le
  let y0 : ℝ := z t₁
  let y1 : ℝ := deriv z t₁
  let y2 : ℝ := iteratedDeriv 2 z t₁
  let y3 : ℝ := iteratedDeriv 3 z t₁
  let Splus : ℝ := y0
  let Tminus : ℝ := (y2 - (l ^ 2 - w ^ 2) * y0) / (2 * l * w)
  let Sminus : ℝ := ((3 * l ^ 2 - w ^ 2) * y1 - y3) / (2 * l)
  let Tplus : ℝ := (l * y3 - (l ^ 3 - 3 * l * w ^ 2) * y1) / (2 * l * w)
  let A₁ : ℝ := (Splus + Sminus) / 2
  let A₃ : ℝ := (Splus - Sminus) / 2
  let A₂ : ℝ := (Tplus + Tminus) / 2
  let A₄ : ℝ := (Tplus - Tminus) / 2
  let f₁ := dampedMode l w t₁ A₁ A₂
  let f₂ := dampedMode (-l) w t₁ A₃ A₄
  let W : ℝ → ℝ := fun t ↦ f₁ t + f₂ t
  have hf1_cd : ContDiff ℝ 4 f₁ := contDiff_dampedMode _ _ _ _ _
  have hf2_cd : ContDiff ℝ 4 f₂ := contDiff_dampedMode _ _ _ _ _
  have hW_cd : ContDiff ℝ 4 W := hf1_cd.add hf2_cd
  have hW_ode : ∀ t ∈ s, iteratedDeriv 4 W t + c ^ 2 * iteratedDeriv 2 W t + W t = 0 := by
    intro t _
    have h4 : iteratedDeriv 4 W t = iteratedDeriv 4 f₁ t + iteratedDeriv 4 f₂ t :=
      iteratedDeriv_fun_add (hf1_cd.contDiffAt.of_le le_rfl) (hf2_cd.contDiffAt.of_le le_rfl)
    have h2 : iteratedDeriv 2 W t = iteratedDeriv 2 f₁ t + iteratedDeriv 2 f₂ t :=
      iteratedDeriv_fun_add ((hf1_cd.of_le (by norm_num)).contDiffAt)
        ((hf2_cd.of_le (by norm_num)).contDiffAt)
    have h1ode := dampedMode_ode hsum (lam_sq_sub_om_sq hc2.le) t₁ A₁ A₂ t
    have h2ode := dampedMode_ode (l := -l) (by simpa [neg_sq] using hsum)
      (by simpa [neg_sq] using lam_sq_sub_om_sq hc2.le) t₁ A₃ A₄ t
    change iteratedDeriv 4 W t + c ^ 2 * iteratedDeriv 2 W t + (f₁ t + f₂ t) = 0
    rw [h4, h2]
    linarith
  have h0 : z t₁ = W t₁ := by
    dsimp only [W, f₁, f₂]
    rw [dampedMode_self, dampedMode_self]
    dsimp only [A₁, A₃, Splus, y0]; ring
  have h1 : deriv z t₁ = deriv W t₁ := by
    have hd : deriv W t₁ = deriv f₁ t₁ + deriv f₂ t₁ := by
      simpa only [← iteratedDeriv_one] using
        iteratedDeriv_fun_add ((hf1_cd.of_le (by norm_num)).contDiffAt)
          ((hf2_cd.of_le (by norm_num)).contDiffAt)
    rw [hd]
    dsimp only [f₁, f₂]
    rw [deriv_dampedMode, deriv_dampedMode, dampedMode_self, dampedMode_self]
    have hcalc : (l * A₁ + w * A₂) + ((-l) * A₃ + w * A₄) = l * Sminus + w * Tplus := by
      dsimp only [A₁, A₂, A₃, A₄]; ring
    rw [hcalc]
    change y1 = _
    calc
      y1 = (l ^ 2 + w ^ 2) * y1 := by rw [hsum, one_mul]
      _ = l * Sminus + w * Tplus := by dsimp only [Sminus, Tplus]; field_simp [hl, hw]; ring
  have h2 : iteratedDeriv 2 z t₁ = iteratedDeriv 2 W t₁ := by
    have hd : iteratedDeriv 2 W t₁ = iteratedDeriv 2 f₁ t₁ + iteratedDeriv 2 f₂ t₁ :=
      iteratedDeriv_fun_add ((hf1_cd.of_le (by norm_num)).contDiffAt)
        ((hf2_cd.of_le (by norm_num)).contDiffAt)
    rw [hd]; dsimp only [f₁, f₂]
    rw [iteratedDeriv_two_dampedMode, iteratedDeriv_two_dampedMode,
      dampedMode_self, dampedMode_self]
    dsimp only [A₁, A₂, A₃, A₄, Splus, Tminus, y2]
    field_simp [hl, hw]; ring
  have h3 : iteratedDeriv 3 z t₁ = iteratedDeriv 3 W t₁ := by
    have hd : iteratedDeriv 3 W t₁ = iteratedDeriv 3 f₁ t₁ + iteratedDeriv 3 f₂ t₁ :=
      iteratedDeriv_fun_add ((hf1_cd.of_le (by norm_num)).contDiffAt)
        ((hf2_cd.of_le (by norm_num)).contDiffAt)
    rw [hd]; dsimp only [f₁, f₂]
    rw [iteratedDeriv_three_dampedMode, iteratedDeriv_three_dampedMode,
      dampedMode_self, dampedMode_self]
    have hcalc : ((l ^ 3 - 3 * l * w ^ 2) * A₁ + (3 * l ^ 2 * w - w ^ 3) * A₂) +
        (((-l) ^ 3 - 3 * (-l) * w ^ 2) * A₃ + (3 * (-l) ^ 2 * w - w ^ 3) * A₄) =
        (l ^ 3 - 3 * l * w ^ 2) * Sminus + (3 * l ^ 2 * w - w ^ 3) * Tplus := by
      dsimp only [A₁, A₂, A₃, A₄]; ring
    rw [hcalc]
    change y3 = _
    calc
      y3 = (l ^ 2 + w ^ 2) * y3 := by rw [hsum, one_mul]
      _ = (l ^ 3 - 3 * l * w ^ 2) * Sminus + (3 * l ^ 2 * w - w ^ 3) * Tplus := by
          dsimp only [Sminus, Tplus]; field_simp [hl, hw]; ring
  exact ⟨A₁, A₂, A₃, A₄, eqOn_of_fourthOrder_ode (a₂ := c ^ 2) (a₀ := 1) (b₀ := 0)
    hs ht₁ hz hW_cd (fun t ht ↦ by simpa using hode t ht) (fun t ht ↦ by simpa using hW_ode t ht)
    h0 h1 h2 h3⟩

private lemma sin_nat_mul_two_pi_eq (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
  rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]

private lemma eq_zero_of_le_abs_dampedMode {l w t₁ A₃ A₄ C : ℝ}
    (hlim : Tendsto (dampedMode (-l) w t₁ A₃ A₄) atBot (nhds 0))
    {s : ℕ → ℝ} (hs : Tendsto s atTop atBot)
    (hbd : ∀ n : ℕ, |C| ≤ |dampedMode (-l) w t₁ A₃ A₄ (s n)|) : C = 0 :=
  abs_nonpos_iff.mp <| le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (hlim.comp hs).abs) (Eventually.of_forall hbd)

private lemma kill_growing_atBot {l w t₁ A₃ A₄ : ℝ} (hl : 0 < l) (hw : 0 < w)
    (hlim : Tendsto (dampedMode (-l) w t₁ A₃ A₄) atBot (nhds 0)) :
    A₃ = 0 ∧ A₄ = 0 := by
  have hA3 : A₃ = 0 := by
    let u : ℕ → ℝ := fun n ↦ t₁ + -((n : ℝ) * (2 * Real.pi / w))
    refine eq_zero_of_le_abs_dampedMode hlim (s := u)
      (tendsto_atBot_add_const_left _ t₁ <| tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))) fun n ↦ ?_
    have harg : w * (u n - t₁) = -((n : ℝ) * (2 * Real.pi)) := by
      dsimp only [u]; field_simp [hw.ne']; ring
    have hexp : 1 ≤ Real.exp ((-l) * (u n - t₁)) := Real.one_le_exp_iff.mpr <| by
      have : 0 ≤ (n : ℝ) * (2 * Real.pi / w) := by positivity
      dsimp only [u]; nlinarith
    rw [dampedMode, harg, Real.cos_neg, Real.cos_nat_mul_two_pi, Real.sin_neg,
      sin_nat_mul_two_pi_eq, neg_zero, mul_one, mul_zero, add_zero, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (abs_nonneg _) hexp
  have hA4 : A₄ = 0 := by
    let v : ℕ → ℝ := fun n ↦ t₁ + -((Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) / w)
    refine eq_zero_of_le_abs_dampedMode hlim (s := v)
      (tendsto_atBot_add_const_left _ t₁ <| tendsto_neg_atTop_atBot.comp <|
        (tendsto_atTop_add_const_left _ (Real.pi / 2)
          (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))).atTop_div_const hw)
      fun n ↦ ?_
    have harg : w * (v n - t₁) = -(Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) := by
      dsimp only [v]; field_simp [hw.ne']; ring
    have hexp : 1 ≤ Real.exp ((-l) * (v n - t₁)) := Real.one_le_exp_iff.mpr <| by
      have : 0 ≤ (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) / w := by positivity
      dsimp only [v]; nlinarith
    simp only [dampedMode, harg, Real.cos_neg, Real.cos_add, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_add, Real.sin_pi_div_two, Real.cos_nat_mul_two_pi, sin_nat_mul_two_pi_eq,
      mul_zero, sub_zero, add_zero, zero_add, abs_mul, abs_neg, abs_one, mul_one,
      abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (abs_nonneg _) hexp
  exact ⟨hA3, hA4⟩

private lemma kill_decaying_atTop {l w t₁ A₁ A₂ : ℝ} (hl : 0 < l) (hw : 0 < w)
    (hlim : Tendsto (dampedMode l w t₁ A₁ A₂) atTop (nhds 0)) :
    A₁ = 0 ∧ A₂ = 0 := by
  have hbot : Tendsto (dampedMode (-l) w (-t₁) A₁ (-A₂)) atBot (nhds 0) := by
    have heq : dampedMode (-l) w (-t₁) A₁ (-A₂) = fun t ↦ dampedMode l w t₁ A₁ A₂ (-t) := by
      ext t; dsimp only [dampedMode]
      rw [show (-l) * (t - -t₁) = l * (-t - t₁) by ring,
        show w * (t - -t₁) = -(w * (-t - t₁)) by ring, Real.cos_neg, Real.sin_neg]
      ring
    rw [heq]; exact hlim.comp tendsto_neg_atBot_atTop
  obtain ⟨rfl, hA2⟩ := kill_growing_atBot hl hw hbot
  exact ⟨rfl, neg_eq_zero.mp hA2⟩

/-- Classification of decaying solutions of $z^{(4)} + c^2 z'' + z = 0$ on $(-\infty, t_1]$: any
$C^4$ solution on $(-\infty, t_1]$ with $z(t) \to 0$ as $t \to -\infty$ and $z(t_1) = -1$ equals
`z1Profile c t₁ (deriv z t₁)` on $(-\infty, t_1]$. -/
theorem eq_z1Profile_of_ode_decay {c t₁ : ℝ} (hc2 : c ^ 2 < 2) {z : ℝ → ℝ}
    (hz : ContDiff ℝ 4 z)
    (hode : ∀ t ≤ t₁, iteratedDeriv 4 z t + c ^ 2 * iteratedDeriv 2 z t + z t = 0)
    (hlim : Tendsto z atBot (nhds 0)) (ht₁ : z t₁ = -1) :
    ∀ t ≤ t₁, z t = z1Profile c t₁ (deriv z t₁) t := by
  obtain ⟨A₁, A₂, A₃, A₄, hdecomp⟩ :=
    four_mode_decomposition hc2 (convex_Iic t₁) (Set.mem_Iic.mpr le_rfl) hz hode
  have hdiff : Tendsto (dampedMode (-lam c) (om c) t₁ A₃ A₄) atBot (nhds 0) := by
    have hev : (fun t ↦ z t - dampedMode (lam c) (om c) t₁ A₁ A₂ t) =ᶠ[atBot]
        dampedMode (-lam c) (om c) t₁ A₃ A₄ := by
      refine Filter.eventually_atBot.mpr ⟨t₁, fun t ht ↦ ?_⟩
      dsimp only; rw [hdecomp t ht]; ring
    have h0 : Tendsto (fun t ↦ z t - dampedMode (lam c) (om c) t₁ A₁ A₂ t) atBot (nhds 0) := by
      simpa using hlim.sub (tendsto_dampedMode_atBot (lam_pos hc2))
    exact h0.congr' hev
  obtain ⟨rfl, rfl⟩ := kill_growing_atBot (lam_pos hc2) (om_pos c) hdiff
  have h_eq : ∀ t ≤ t₁, z t = dampedMode (lam c) (om c) t₁ A₁ A₂ t := fun t ht ↦ by
    simpa [dampedMode] using hdecomp t ht
  have hA1 : A₁ = -1 := by
    have := h_eq t₁ le_rfl; rw [ht₁, dampedMode_self] at this; exact this.symm
  have hderiv : deriv z t₁ = deriv (dampedMode (lam c) (om c) t₁ A₁ A₂) t₁ := by
    have hwithin : derivWithin z (Set.Iic t₁) t₁ =
        derivWithin (dampedMode (lam c) (om c) t₁ A₁ A₂) (Set.Iic t₁) t₁ :=
      derivWithin_congr h_eq (h_eq t₁ le_rfl)
    have hdiffz : derivWithin z (Set.Iic t₁) t₁ = deriv z t₁ :=
      (hz.differentiable (by norm_num) t₁).derivWithin (uniqueDiffWithinAt_Iic t₁)
    have hdiffd : derivWithin (dampedMode (lam c) (om c) t₁ A₁ A₂) (Set.Iic t₁) t₁ =
        deriv (dampedMode (lam c) (om c) t₁ A₁ A₂) t₁ :=
      ((contDiff_dampedMode _ _ _ _ _ (n := 4)).differentiable (by norm_num) t₁).derivWithin
        (uniqueDiffWithinAt_Iic t₁)
    rwa [hdiffz, hdiffd] at hwithin
  have hA2 : A₂ = (deriv z t₁ + lam c) / om c := by
    rw [hderiv, deriv_dampedMode, dampedMode_self, hA1]
    have hom : om c ≠ 0 := (om_pos c).ne'
    field_simp [hom]
    ring
  intro t ht
  rw [h_eq t ht, z1Profile_eq_dampedMode, hA1, hA2]

/-- Any global $C^4$ solution of $z^{(4)} + c^2 z'' + z = 0$ on $\mathbb{R}$ decaying at both
ends (`cocompact ℝ`) vanishes identically when $c^2 < 2$. -/
theorem eq_zero_of_ode_decay_both {c : ℝ} (hc2 : c ^ 2 < 2) {z : ℝ → ℝ}
    (hz : ContDiff ℝ 4 z)
    (hode : ∀ t : ℝ, iteratedDeriv 4 z t + c ^ 2 * iteratedDeriv 2 z t + z t = 0)
    (hlim : Tendsto z (cocompact ℝ) (nhds 0)) :
    z = 0 := by
  obtain ⟨A₁, A₂, A₃, A₄, hdecomp⟩ :=
    four_mode_decomposition hc2 convex_univ (Set.mem_univ (0 : ℝ)) hz (fun t _ ↦ hode t)
  have hbot : Tendsto z atBot (nhds 0) := hlim.mono_left atBot_le_cocompact
  have htop : Tendsto z atTop (nhds 0) := hlim.mono_left atTop_le_cocompact
  have hdiff_bot : Tendsto (dampedMode (-lam c) (om c) 0 A₃ A₄) atBot (nhds 0) := by
    have heq : (fun t ↦ z t - dampedMode (lam c) (om c) 0 A₁ A₂ t) =
        dampedMode (-lam c) (om c) 0 A₃ A₄ := by
      ext t; rw [hdecomp t (Set.mem_univ t)]; ring
    rw [← heq]
    simpa using hbot.sub (tendsto_dampedMode_atBot (lam_pos hc2))
  obtain ⟨rfl, rfl⟩ := kill_growing_atBot (lam_pos hc2) (om_pos c) hdiff_bot
  have hdiff_top : Tendsto (dampedMode (lam c) (om c) 0 A₁ A₂) atTop (nhds 0) := by
    have heq : z = dampedMode (lam c) (om c) 0 A₁ A₂ := by
      ext t; simpa [dampedMode] using hdecomp t (Set.mem_univ t)
    rwa [← heq]
  obtain ⟨rfl, rfl⟩ := kill_decaying_atTop (lam_pos hc2) (om_pos c) hdiff_top
  ext t
  simpa [dampedMode] using hdecomp t (Set.mem_univ t)

/-- Crossing-point structure for any even one-troughed travelling wave with $c^2 < 2$: there is
a unique $t_1 < 0$ such that $\{t \mid z(t) = -1\} = \{t_1, -t_1\}$, with $z > -1$ outside
$[t_1, -t_1]$ and $z < -1$ on $(t_1, -t_1)$. -/
theorem evenOneTroughed_crossing_structure {c ξ : ℝ} {z : ℝ → ℝ}
    (hz : IsEvenOneTroughedWave c ξ z) (hc2 : c ^ 2 < 2) :
    ∃! t₁ : ℝ, t₁ < 0 ∧ {t : ℝ | z t = -1} = {t₁, -t₁} ∧
      (∀ t < t₁, -1 < z t) ∧ (∀ t ∈ Set.Ioo t₁ (-t₁), z t < -1) ∧
      (∀ t > -t₁, -1 < z t) := by
  obtain ⟨⟨hz_cd, hz_ode, hz_lim, _⟩, hz_even, hncard⟩ := hz
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp hncard
  have ha_mem : a ∈ {t : ℝ | z t = -1} := by rw [hset]; simp
  have hb_mem : b ∈ {t : ℝ | z t = -1} := by rw [hset]; simp
  have hneg_mem : ∀ {x : ℝ}, x ∈ {t : ℝ | z t = -1} → -x ∈ {t : ℝ | z t = -1} :=
    fun {x} hx ↦ by change z (-x) = -1; rw [hz_even]; exact hx
  have ha_ne_zero : a ≠ 0 := by
    rintro rfl
    have hnb : -b ∈ ({0, b} : Set ℝ) := by rw [← hset]; exact hneg_mem hb_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnb
    rcases hnb with h0 | hbb
    · exact hab (by linarith)
    · exact hab (by linarith)
  have hna_mem : -a ∈ ({a, b} : Set ℝ) := by rw [← hset]; exact hneg_mem ha_mem
  have hb_eq : b = -a := by
    rcases hna_mem with haa | hab'
    · exact False.elim (ha_ne_zero (by linarith))
    · exact hab'.symm
  let t₁ : ℝ := if a < 0 then a else -a
  have ht₁_neg : t₁ < 0 := by
    dsimp only [t₁]; split_ifs with h
    · exact h
    · exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp h) ha_ne_zero.symm)
  have hset_t1 : {t : ℝ | z t = -1} = {t₁, -t₁} := by
    rw [hset, hb_eq]; dsimp only [t₁]; split_ifs
    · rfl
    · ext x; simp [or_comm]
  have hzt1 : z t₁ = -1 := by
    have : t₁ ∈ {t : ℝ | z t = -1} := by rw [hset_t1]; simp
    exact this
  have hznt1 : z (-t₁) = -1 := by rw [hz_even, hzt1]
  have hne_cross : ∀ t, t ≠ t₁ → t ≠ -t₁ → z t ≠ -1 := fun t h1 h2 hmem ↦ by
    have : t ∈ ({t₁, -t₁} : Set ℝ) := by rw [← hset_t1]; exact hmem
    rcases this with rfl | rfl <;> contradiction
  have hz_cont : Continuous z := hz_cd.continuous_iteratedDeriv 0 (by norm_num)
  have hlt_t1 : ∀ t < t₁, -1 < z t := fun t ht ↦ by
    by_contra hle
    have hlt : z t < -1 := lt_of_le_of_ne (not_lt.mp hle) (hne_cross t ht.ne (by linarith))
    have hbot : Tendsto z atBot (nhds 0) := hz_lim.mono_left atBot_le_cocompact
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp
      (hbot.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    let r : ℝ := min M (t - 1)
    have hrt : r ≤ t := (min_le_right _ _).trans (by linarith)
    obtain ⟨u, hu, hzu⟩ := intermediate_value_Ioo' hrt hz_cont.continuousOn
      ⟨hlt, hM r (min_le_left _ _)⟩
    exact hne_cross u (by linarith [hu.2]) (by linarith [hu.2]) hzu
  have hgt_neg_t1 : ∀ t > -t₁, -1 < z t := fun t ht ↦ by
    rw [← hz_even t]; exact hlt_t1 (-t) (by linarith)
  have h_in_Ioo : ∀ t ∈ Set.Ioo t₁ (-t₁), z t < -1 := by
    by_contra hnot_all
    push Not at hnot_all
    obtain ⟨s₀, hs₀, hzs₀_le⟩ := hnot_all
    have hzs₀ : -1 < z s₀ := lt_of_le_of_ne hzs₀_le (hne_cross s₀ hs₀.1.ne' hs₀.2.ne).symm
    have hall_Ioo : ∀ t ∈ Set.Ioo t₁ (-t₁), -1 < z t := fun t ht ↦ by
      by_contra hle
      have hzt : z t < -1 := lt_of_le_of_ne (not_lt.mp hle) (hne_cross t ht.1.ne' ht.2.ne)
      rcases lt_trichotomy t s₀ with hts | rfl | hst
      · obtain ⟨u, hu, hzu⟩ := intermediate_value_Ioo hts.le hz_cont.continuousOn ⟨hzt, hzs₀⟩
        exact hne_cross u (by linarith [ht.1, hu.1]) (by linarith [hs₀.2, hu.2]) hzu
      · linarith
      · obtain ⟨u, hu, hzu⟩ := intermediate_value_Ioo' hst.le hz_cont.continuousOn ⟨hzt, hzs₀⟩
        exact hne_cross u (by linarith [hs₀.1, hu.1]) (by linarith [ht.2, hu.2]) hzu
    have hge_all : ∀ t : ℝ, -1 ≤ z t := fun t ↦ by
      rcases lt_trichotomy t t₁ with ht1 | rfl | ht1
      · exact (hlt_t1 t ht1).le
      · exact hzt1.ge
      · rcases lt_trichotomy t (-t₁) with ht2 | rfl | ht2
        · exact (hall_Ioo t ⟨ht1, ht2⟩).le
        · exact hznt1.ge
        · exact (hgt_neg_t1 t ht2).le
    have hlin : ∀ t : ℝ, iteratedDeriv 4 z t + c ^ 2 * iteratedDeriv 2 z t + z t = 0 := fun t ↦ by
      have h := hz_ode t
      rw [max_eq_left (by linarith [hge_all t]), max_eq_right (by linarith [hge_all t]),
        mul_zero, sub_zero] at h
      linarith
    have hz_zero : z = 0 := eq_zero_of_ode_decay_both hc2 hz_cd hlin hz_lim
    simp [hz_zero] at hzt1
  refine ⟨t₁, ⟨ht₁_neg, hset_t1, hlt_t1, h_in_Ioo, hgt_neg_t1⟩, ?_⟩
  rintro s ⟨hs_neg, hs_set, _⟩
  have hs_mem : s ∈ ({t₁, -t₁} : Set ℝ) := by rw [← hset_t1, hs_set]; simp
  rcases hs_mem with rfl | rfl <;> [rfl; linarith]

/-! ### 5. Exact Classification of the Inner Even Profile `z₂` -/

/-- Even general solution $z_2(t) = \gamma \cos(\kappa_1 t) + \delta \cos(\kappa_2 t) +
\frac{1 - \xi}{\xi}$ of $z^{(4)} + c^2 z'' + \xi z = 1 - \xi$. -/
noncomputable def z2Profile (c ξ γ δ t : ℝ) : ℝ :=
  γ * Real.cos (kappa1 c ξ * t) + δ * Real.cos (kappa2 c ξ * t) + (1 - ξ) / ξ

/-- Evaluation formula for `z2Profile`. -/
@[simp, grind =]
theorem z2Profile_apply (c ξ γ δ t : ℝ) :
    z2Profile c ξ γ δ t =
      γ * Real.cos (kappa1 c ξ * t) + δ * Real.cos (kappa2 c ξ * t) + (1 - ξ) / ξ :=
  rfl

/-- Smoothness of `z2Profile` to arbitrary order. -/
theorem contDiff_z2Profile (c ξ γ δ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (z2Profile c ξ γ δ) := by
  unfold z2Profile; fun_prop

/-- Evenness of `z2Profile`. -/
theorem z2Profile_even (c ξ γ δ t : ℝ) : z2Profile c ξ γ δ (-t) = z2Profile c ξ γ δ t := by
  simp [z2Profile, mul_neg, Real.cos_neg]

private lemma cos_mul_eq_dampedMode (k : ℝ) :
    (fun t ↦ Real.cos (k * t)) = dampedMode 0 k 0 1 0 := by
  ext t; simp [dampedMode]

private lemma iteratedDeriv_z2Profile_pos {c ξ γ δ : ℝ} {n : ℕ} (hn : 0 < n) (t : ℝ) :
    iteratedDeriv n (z2Profile c ξ γ δ) t =
      γ * iteratedDeriv n (fun s ↦ Real.cos (kappa1 c ξ * s)) t +
      δ * iteratedDeriv n (fun s ↦ Real.cos (kappa2 c ξ * s)) t := by
  have h1 : ContDiffAt ℝ n (fun s ↦ γ * Real.cos (kappa1 c ξ * s)) t := by fun_prop
  have h2 : ContDiffAt ℝ n (fun s ↦ δ * Real.cos (kappa2 c ξ * s)) t := by fun_prop
  have hadd : z2Profile c ξ γ δ =
      fun s ↦ (1 - ξ) / ξ + (γ * Real.cos (kappa1 c ξ * s) + δ * Real.cos (kappa2 c ξ * s)) := by
    ext s; simp only [z2Profile]; ring
  rw [hadd, iteratedDeriv_const_add hn, iteratedDeriv_fun_add h1 h2,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

/-- First derivative of `z2Profile`. -/
theorem deriv_z2Profile (c ξ γ δ t : ℝ) :
    deriv (z2Profile c ξ γ δ) t =
      -γ * kappa1 c ξ * Real.sin (kappa1 c ξ * t) -
        δ * kappa2 c ξ * Real.sin (kappa2 c ξ * t) := by
  rw [← iteratedDeriv_one, iteratedDeriv_z2Profile_pos (by norm_num), cos_mul_eq_dampedMode,
    cos_mul_eq_dampedMode, iteratedDeriv_one, iteratedDeriv_one, deriv_dampedMode, deriv_dampedMode]
  simp only [dampedMode, zero_mul, Real.exp_zero, one_mul, sub_zero, zero_sub]
  ring

/-- Second derivative of `z2Profile`. -/
theorem iteratedDeriv_two_z2Profile (c ξ γ δ t : ℝ) :
    iteratedDeriv 2 (z2Profile c ξ γ δ) t =
      -γ * kappa1 c ξ ^ 2 * Real.cos (kappa1 c ξ * t) -
        δ * kappa2 c ξ ^ 2 * Real.cos (kappa2 c ξ * t) := by
  rw [iteratedDeriv_z2Profile_pos (by norm_num), cos_mul_eq_dampedMode, cos_mul_eq_dampedMode,
    iteratedDeriv_two_dampedMode, iteratedDeriv_two_dampedMode]
  simp only [dampedMode, zero_mul, Real.exp_zero, one_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_sub, mul_zero, add_zero, mul_one]
  ring

/-- Third derivative of `z2Profile`. -/
theorem iteratedDeriv_three_z2Profile (c ξ γ δ t : ℝ) :
    iteratedDeriv 3 (z2Profile c ξ γ δ) t =
      γ * kappa1 c ξ ^ 3 * Real.sin (kappa1 c ξ * t) +
        δ * kappa2 c ξ ^ 3 * Real.sin (kappa2 c ξ * t) := by
  rw [iteratedDeriv_z2Profile_pos (by norm_num), cos_mul_eq_dampedMode, cos_mul_eq_dampedMode,
    iteratedDeriv_three_dampedMode, iteratedDeriv_three_dampedMode]
  simp only [dampedMode, zero_mul, Real.exp_zero, one_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_sub, mul_zero, mul_one, zero_add]
  ring

/-- Fourth derivative of `z2Profile`. -/
theorem iteratedDeriv_four_z2Profile (c ξ γ δ t : ℝ) :
    iteratedDeriv 4 (z2Profile c ξ γ δ) t =
      γ * kappa1 c ξ ^ 4 * Real.cos (kappa1 c ξ * t) +
        δ * kappa2 c ξ ^ 4 * Real.cos (kappa2 c ξ * t) := by
  rw [iteratedDeriv_z2Profile_pos (by norm_num), cos_mul_eq_dampedMode, cos_mul_eq_dampedMode,
    iteratedDeriv_four_dampedMode, iteratedDeriv_four_dampedMode]
  simp only [dampedMode, zero_mul, Real.exp_zero, one_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, mul_one, add_zero]
  ring

/-- `z2Profile` solves $z^{(4)} + c^2 z'' + \xi z = 1 - \xi$ everywhere on $\mathbb{R}$ for
$0 < \xi \le c^4 / 4$. -/
theorem z2Profile_ode {c ξ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ ≤ c ^ 4 / 4) (γ δ t : ℝ) :
    iteratedDeriv 4 (z2Profile c ξ γ δ) t + c ^ 2 * iteratedDeriv 2 (z2Profile c ξ γ δ) t +
      ξ * z2Profile c ξ γ δ t = 1 - ξ := by
  rw [iteratedDeriv_four_z2Profile, iteratedDeriv_two_z2Profile, z2Profile_apply]
  have h1 : γ * (kappa1 c ξ ^ 4 - c ^ 2 * kappa1 c ξ ^ 2 + ξ) * Real.cos (kappa1 c ξ * t) = 0 := by
    rw [kappa1_char hξ0.le hξ]; ring
  have h2 : δ * (kappa2 c ξ ^ 4 - c ^ 2 * kappa2 c ξ ^ 2 + ξ) * Real.cos (kappa2 c ξ * t) = 0 := by
    rw [kappa2_char hξ0.le hξ]; ring
  have h3 : ξ * ((1 - ξ) / ξ) = 1 - ξ := mul_div_cancel₀ _ hξ0.ne'
  linarith

/-- Exact classification of even $C^4$ solutions of $z^{(4)} + c^2 z'' + \xi z = 1 - \xi$ on
$[t_1, -t_1]$ for $t_1 < 0$ and $0 < \xi < c^4 / 4$. -/
theorem eq_z2Profile_of_even_ode {c ξ t₁ : ℝ} (ht₁ : t₁ < 0) (hξ0 : 0 < ξ)
    (hξ : ξ < c ^ 4 / 4) {z : ℝ → ℝ} (hz : ContDiff ℝ 4 z) (heven : ∀ t, z (-t) = z t)
    (hode : ∀ t ∈ Set.Icc t₁ (-t₁),
      iteratedDeriv 4 z t + c ^ 2 * iteratedDeriv 2 z t + ξ * z t = 1 - ξ) :
    ∃ γ δ : ℝ, ∀ t ∈ Set.Icc t₁ (-t₁), z t = z2Profile c ξ γ δ t := by
  have hfun : (fun t ↦ z (-t)) = z := funext heven
  have hz1 : deriv z 0 = 0 := by
    have h := iteratedDeriv_comp_neg 1 z 0
    rw [hfun, neg_zero, pow_one, neg_smul, one_smul, iteratedDeriv_one] at h
    linarith
  have hz3 : iteratedDeriv 3 z 0 = 0 := by
    have h := iteratedDeriv_comp_neg 3 z 0
    rw [hfun, neg_zero, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_smul, one_smul] at h
    linarith
  have hdisc : 0 < kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2 := by
    rw [kappa2_sq_sub_kappa1_sq hξ0.le]
    exact Real.sqrt_pos.mpr (by linarith)
  have hdisc_ne : kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2 ≠ 0 := hdisc.ne'
  let w0 : ℝ := z 0 - (1 - ξ) / ξ
  let w2 : ℝ := iteratedDeriv 2 z 0
  let γ : ℝ := (kappa2 c ξ ^ 2 * w0 + w2) / (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)
  let δ : ℝ := (-kappa1 c ξ ^ 2 * w0 - w2) / (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)
  refine ⟨γ, δ, eqOn_of_fourthOrder_ode (convex_Icc t₁ (-t₁)) ⟨ht₁.le, (neg_pos.mpr ht₁).le⟩
    hz (contDiff_z2Profile c ξ γ δ) hode (fun t _ ↦ z2Profile_ode hξ0 hξ.le γ δ t)
    ?_ ?_ ?_ ?_⟩
  · rw [z2Profile_apply, mul_zero, mul_zero, Real.cos_zero]
    dsimp only [γ, δ, w0]; field_simp [hdisc_ne]; ring
  · rw [deriv_z2Profile, mul_zero, mul_zero, Real.sin_zero, hz1]; ring
  · rw [iteratedDeriv_two_z2Profile, mul_zero, mul_zero, Real.cos_zero]
    dsimp only [γ, δ, w2]; field_simp [hdisc_ne]; ring
  · rw [iteratedDeriv_three_z2Profile, mul_zero, mul_zero, Real.sin_zero, hz3]; ring

/-! ### 6. $C^4$ Gluing of `z₁` and `z₂` -/

/-- Piecewise wave obtained by gluing `z1Profile c t₁ θ` on $(-\infty, t_1]$, `z2Profile c ξ γ δ`
on $[t_1, -t_1]$, and the reflection $t \mapsto \mathrm{z1Profile}\, c\, t_1\, \theta\, (-t)$ on
$[-t_1, +\infty)$. -/
noncomputable def gluedWave (c ξ t₁ θ γ δ t : ℝ) : ℝ :=
  if t ≤ t₁ then z1Profile c t₁ θ t
  else if t ≤ -t₁ then z2Profile c ξ γ δ t
  else z1Profile c t₁ θ (-t)

/-- Evaluation formula for `gluedWave`. -/
theorem gluedWave_def (c ξ t₁ θ γ δ t : ℝ) :
    gluedWave c ξ t₁ θ γ δ t =
      if t ≤ t₁ then z1Profile c t₁ θ t
      else if t ≤ -t₁ then z2Profile c ξ γ δ t
      else z1Profile c t₁ θ (-t) :=
  rfl

private lemma gluedWave_of_le {c ξ t₁ θ γ δ t : ℝ} (ht : t ≤ t₁) :
    gluedWave c ξ t₁ θ γ δ t = z1Profile c t₁ θ t := by
  simp [gluedWave, ht]

private lemma gluedWave_of_mem {c ξ t₁ θ γ δ t : ℝ} (ht1 : t₁ < t) (ht2 : t ≤ -t₁) :
    gluedWave c ξ t₁ θ γ δ t = z2Profile c ξ γ δ t := by
  simp [gluedWave, not_le.mpr ht1, ht2]

private lemma gluedWave_of_gt {c ξ t₁ θ γ δ t : ℝ} (ht₁ : t₁ < 0) (ht2 : -t₁ < t) :
    gluedWave c ξ t₁ θ γ δ t = z1Profile c t₁ θ (-t) := by
  simp [gluedWave, show ¬ t ≤ t₁ by linarith, not_le.mpr ht2]

private lemma hasDerivAt_ite_le {a : ℝ} {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a) (h0 : f a = g a) (h1 : deriv f a = deriv g a) :
    HasDerivAt (fun t ↦ if t ≤ a then f t else g t) (deriv f a) a := by
  have hL : HasDerivWithinAt (fun t ↦ if t ≤ a then f t else g t) (deriv f a) (Set.Iic a) a :=
    hf.hasDerivAt.hasDerivWithinAt.congr (fun t (ht : t ≤ a) ↦ by simp [ht]) (by simp)
  have hR : HasDerivWithinAt (fun t ↦ if t ≤ a then f t else g t) (deriv f a) (Set.Ici a) a := by
    refine (hg.hasDerivAt.hasDerivWithinAt.congr_deriv h1.symm).congr
      (fun t (ht : a ≤ t) ↦ ?_) (by simp [h0])
    rcases eq_or_lt_of_le ht with rfl | hgt
    · simp [h0]
    · simp [not_le.mpr hgt]
  have hu := hL.union hR
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu

private lemma contDiff_ite_le :
    ∀ {n : ℕ} {a : ℝ} {f g : ℝ → ℝ},
      ContDiff ℝ n f → ContDiff ℝ n g →
      (∀ k ≤ n, iteratedDeriv k f a = iteratedDeriv k g a) →
      ContDiff ℝ n (fun t ↦ if t ≤ a then f t else g t)
  | 0, a, f, g, hf, hg, hmatch => by
    rw [Nat.cast_zero, contDiff_zero]
    exact hf.continuous.if_le hg.continuous continuous_id continuous_const fun _ hx ↦ by
      rw [hx]; exact hmatch 0 le_rfl
  | n + 1, a, f, g, hf, hg, hmatch => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    have h0 : f a = g a := by simpa using hmatch 0 (Nat.zero_le _)
    have h1 : deriv f a = deriv g a := by simpa using hmatch 1 (by lia)
    have hdiff : ∀ t : ℝ, HasDerivAt (fun s ↦ if s ≤ a then f s else g s)
        (if t ≤ a then deriv f t else deriv g t) t := fun t ↦ by
      rcases lt_trichotomy t a with hlt | hEq | hgt
      · have hev : (fun s ↦ if s ≤ a then f s else g s) =ᶠ[𝓝 t] f := by
          filter_upwards [Iio_mem_nhds hlt] with s hs
          simp [le_of_lt hs]
        simpa [hlt.le] using
          ((hf.differentiable_iteratedDeriv 0 (by norm_num) t).hasDerivAt).congr_of_eventuallyEq hev
      · rw [hEq]
        simpa using hasDerivAt_ite_le (hf.differentiable_iteratedDeriv 0 (by norm_num) a)
          (hg.differentiable_iteratedDeriv 0 (by norm_num) a) h0 h1
      · have hev : (fun s ↦ if s ≤ a then f s else g s) =ᶠ[𝓝 t] g := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          simp [not_le.mpr hs]
        simpa [not_le.mpr hgt] using
          ((hg.differentiable_iteratedDeriv 0 (by norm_num) t).hasDerivAt).congr_of_eventuallyEq hev
    refine ⟨fun t ↦ (hdiff t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun s ↦ if s ≤ a then f s else g s) =
        fun t ↦ if t ≤ a then deriv f t else deriv g t from funext fun t ↦ (hdiff t).deriv]
    have hf_d := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((n : ℕ∞ω) + 1) f from hf)).2.2
    have hg_d := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((n : ℕ∞ω) + 1) g from hg)).2.2
    refine contDiff_ite_le hf_d hg_d fun k hk ↦ ?_
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
    exact hmatch (k + 1) (Nat.succ_le_succ hk)

/-- Evenness of `gluedWave` when $t_1 < 0$ and $z_2(t_1) = -1$. -/
theorem gluedWave_even {c ξ t₁ θ γ δ : ℝ} (ht₁ : t₁ < 0)
    (hz2_0 : z2Profile c ξ γ δ t₁ = -1) (t : ℝ) :
    gluedWave c ξ t₁ θ γ δ (-t) = gluedWave c ξ t₁ θ γ δ t := by
  rcases lt_trichotomy t t₁ with ht | hEq | ht
  · rw [gluedWave_of_le ht.le, gluedWave_of_gt ht₁ (by linarith), neg_neg]
  · rw [hEq, gluedWave_of_le le_rfl, gluedWave_of_mem (by linarith) le_rfl, z2Profile_even,
      hz2_0, z1Profile_self]
  · rcases lt_trichotomy t (-t₁) with ht2 | hEq2 | ht2
    · rw [gluedWave_of_mem ht ht2.le, gluedWave_of_mem (by linarith) (by linarith), z2Profile_even]
    · rw [hEq2, neg_neg, gluedWave_of_le le_rfl, gluedWave_of_mem (by linarith) le_rfl,
        z2Profile_even, hz2_0, z1Profile_self]
    · rw [gluedWave_of_gt ht₁ ht2, gluedWave_of_le (by linarith)]

/-- $C^4$ regularity of `gluedWave` under the matching conditions at $t_1$. -/
theorem contDiff_gluedWave {c ξ t₁ θ γ δ : ℝ} (hc2 : c ^ 2 ≤ 2) (hξ0 : 0 < ξ)
    (hξ : ξ ≤ c ^ 4 / 4) (ht₁ : t₁ < 0)
    (hz2_0 : z2Profile c ξ γ δ t₁ = -1)
    (hz2_1 : deriv (z2Profile c ξ γ δ) t₁ = θ)
    (hz2_2 : iteratedDeriv 2 (z2Profile c ξ γ δ) t₁ = 1 + θ * Real.sqrt (2 - c ^ 2))
    (hz2_3 : iteratedDeriv 3 (z2Profile c ξ γ δ) t₁ = Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)) :
    ContDiff ℝ 4 (gluedWave c ξ t₁ θ γ δ) := by
  let z1 := z1Profile c t₁ θ
  let z2 := z2Profile c ξ γ δ
  let z1_ref : ℝ → ℝ := fun t ↦ z1 (-t)
  have hz1_cd : ContDiff ℝ 4 z1 := contDiff_z1Profile c t₁ θ
  have hz2_cd : ContDiff ℝ 4 z2 := contDiff_z2Profile c ξ γ δ
  have hz1_ref_cd : ContDiff ℝ 4 z1_ref := by dsimp only [z1_ref]; fun_prop
  have hz_match : ∀ k ≤ 4, iteratedDeriv k z1 t₁ = iteratedDeriv k z2 t₁ := fun k hk ↦ by
    have h4_z1 : iteratedDeriv 4 z1 t₁ = 1 - c ^ 2 * (1 + θ * Real.sqrt (2 - c ^ 2)) := by
      have hode := z1Profile_ode hc2 t₁ θ t₁
      rw [z1Profile_self, iteratedDeriv_two_z1Profile_self hc2] at hode; linarith
    have h4_z2 : iteratedDeriv 4 z2 t₁ = 1 - c ^ 2 * (1 + θ * Real.sqrt (2 - c ^ 2)) := by
      have hode := z2Profile_ode hξ0 hξ γ δ t₁
      rw [hz2_0, hz2_2] at hode; linarith
    interval_cases k
    · simp only [iteratedDeriv_zero]; dsimp only [z1, z2]; rw [z1Profile_self, hz2_0]
    · rw [iteratedDeriv_one, iteratedDeriv_one, hz2_1]; exact deriv_z1Profile_self c t₁ θ
    · rw [hz2_2]; exact iteratedDeriv_two_z1Profile_self hc2 t₁ θ
    · rw [hz2_3]; exact iteratedDeriv_three_z1Profile_self hc2 t₁ θ
    · rw [h4_z1, h4_z2]
  have hright_match : ∀ k ≤ 4, iteratedDeriv k z2 (-t₁) = iteratedDeriv k z1_ref (-t₁) := by
    intro k hk
    have hz2_k := iteratedDeriv_comp_neg k z2 (-t₁)
    rw [show (fun t ↦ z2 (-t)) = z2 from funext (z2Profile_even c ξ γ δ), neg_neg] at hz2_k
    have hz1_k := iteratedDeriv_comp_neg k z1 (-t₁)
    rw [neg_neg] at hz1_k
    change iteratedDeriv k z2 (-t₁) = iteratedDeriv k (fun t ↦ z1 (-t)) (-t₁)
    rw [hz2_k, hz1_k, hz_match k hk]
  let g_right : ℝ → ℝ := fun t ↦ if t ≤ -t₁ then z2 t else z1_ref t
  have hg_right_cd : ContDiff ℝ 4 g_right := contDiff_ite_le hz2_cd hz1_ref_cd hright_match
  have hleft_match : ∀ k ≤ 4, iteratedDeriv k z1 t₁ = iteratedDeriv k g_right t₁ := fun k hk ↦ by
    have hev : g_right =ᶠ[𝓝 t₁] z2 := by
      filter_upwards [Iio_mem_nhds (by linarith : t₁ < -t₁)] with t ht
      simp [g_right, ht.le]
    rw [hz_match k hk, hev.iteratedDeriv_eq k]
  exact contDiff_ite_le hz1_cd hg_right_cd hleft_match

/-- Sufficient matching and sign conditions ensuring that `gluedWave c ξ t₁ θ γ δ` is an
`IsEvenOneTroughedWave`. -/
theorem isEvenOneTroughedWave_gluedWave {c ξ t₁ θ γ δ : ℝ} (hc2 : c ^ 2 < 2) (hξ0 : 0 < ξ)
    (hξ : ξ < c ^ 4 / 4) (ht₁ : t₁ < 0)
    (hz2_0 : z2Profile c ξ γ δ t₁ = -1)
    (hz2_1 : deriv (z2Profile c ξ γ δ) t₁ = θ)
    (hz2_2 : iteratedDeriv 2 (z2Profile c ξ γ δ) t₁ = 1 + θ * Real.sqrt (2 - c ^ 2))
    (hz2_3 : iteratedDeriv 3 (z2Profile c ξ γ δ) t₁ = Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2))
    (hz1_gt : ∀ t < t₁, -1 < z1Profile c t₁ θ t)
    (hz2_lt : ∀ t ∈ Set.Icc t₁ 0, t ≠ t₁ → z2Profile c ξ γ δ t < -1) :
    IsEvenOneTroughedWave c ξ (gluedWave c ξ t₁ θ γ δ) := by
  let w := gluedWave c ξ t₁ θ γ δ
  have hcd : ContDiff ℝ 4 w :=
    contDiff_gluedWave hc2.le hξ0 hξ.le ht₁ hz2_0 hz2_1 hz2_2 hz2_3
  have heven : ∀ t, w (-t) = w t := gluedWave_even ht₁ hz2_0
  have hz2_Ioo : ∀ t ∈ Set.Ioo t₁ (-t₁), z2Profile c ξ γ δ t < -1 := fun t ht ↦ by
    rcases le_or_gt t 0 with hle | hgt
    · exact hz2_lt t ⟨ht.1.le, hle⟩ ht.1.ne'
    · rw [← z2Profile_even]
      exact hz2_lt (-t) ⟨by linarith [ht.2], by linarith⟩ (by linarith [ht.2])
  have hw_gt_left : ∀ t < t₁, -1 < w t := fun t ht ↦ by
    rw [show w t = z1Profile c t₁ θ t from gluedWave_of_le ht.le]; exact hz1_gt t ht
  have hw_gt_right : ∀ t > -t₁, -1 < w t := fun t ht ↦ by
    rw [← heven t]; exact hw_gt_left (-t) (by linarith)
  have hw_lt_mid : ∀ t ∈ Set.Ioo t₁ (-t₁), w t < -1 := fun t ht ↦ by
    rw [show w t = z2Profile c ξ γ δ t from gluedWave_of_mem ht.1 ht.2.le]; exact hz2_Ioo t ht
  let Φ : ℝ → ℝ := fun t ↦
    iteratedDeriv 4 w t + c ^ 2 * iteratedDeriv 2 w t +
      max (w t + 1) 0 - ξ * max (-(w t + 1)) 0 - 1
  have hΦ_cont : Continuous Φ := by
    have h4 : Continuous (iteratedDeriv 4 w) := hcd.continuous_iteratedDeriv 4 le_rfl
    have h2 : Continuous (iteratedDeriv 2 w) := hcd.continuous_iteratedDeriv 2 (by norm_num)
    have h0 : Continuous w := hcd.continuous_iteratedDeriv 0 (by norm_num)
    fun_prop
  have hΦ_Iio : ∀ t < t₁, Φ t = 0 := fun t ht ↦ by
    have hev : w =ᶠ[𝓝 t] z1Profile c t₁ θ := by
      filter_upwards [Iio_mem_nhds ht] with s (hs : s < t₁); exact gluedWave_of_le hs.le
    have hpos : 0 ≤ w t + 1 := by linarith [hw_gt_left t ht]
    have hneg : -(w t + 1) ≤ 0 := by linarith
    dsimp only [Φ]
    rw [max_eq_left hpos, max_eq_right hneg, hev.iteratedDeriv_eq 4, hev.iteratedDeriv_eq 2,
      hev.eq_of_nhds]
    linarith [z1Profile_ode hc2.le t₁ θ t]
  have hΦ_Ioo : ∀ t ∈ Set.Ioo t₁ (-t₁), Φ t = 0 := fun t ht ↦ by
    have hev : w =ᶠ[𝓝 t] z2Profile c ξ γ δ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s (hs : s ∈ Set.Ioo t₁ (-t₁))
      exact gluedWave_of_mem hs.1 hs.2.le
    have hpos : w t + 1 ≤ 0 := by linarith [hw_lt_mid t ht]
    have hneg : 0 ≤ -(w t + 1) := by linarith
    dsimp only [Φ]
    rw [max_eq_right hpos, max_eq_left hneg, hev.iteratedDeriv_eq 4, hev.iteratedDeriv_eq 2,
      hev.eq_of_nhds]
    linarith [z2Profile_ode hξ0 hξ.le γ δ t]
  have hΦ_Ioi : ∀ t > -t₁, Φ t = 0 := fun t ht ↦ by
    have hev : w =ᶠ[𝓝 t] (fun s ↦ z1Profile c t₁ θ (-s)) := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : -t₁ < s); exact gluedWave_of_gt ht₁ hs
    have hpos : 0 ≤ w t + 1 := by linarith [hw_gt_right t ht]
    have hneg : -(w t + 1) ≤ 0 := by linarith
    have h4 : iteratedDeriv 4 (fun s ↦ z1Profile c t₁ θ (-s)) t =
        iteratedDeriv 4 (z1Profile c t₁ θ) (-t) := by rw [iteratedDeriv_comp_neg]; norm_num
    have h2 : iteratedDeriv 2 (fun s ↦ z1Profile c t₁ θ (-s)) t =
        iteratedDeriv 2 (z1Profile c t₁ θ) (-t) := by rw [iteratedDeriv_comp_neg]; norm_num
    dsimp only [Φ]
    rw [max_eq_left hpos, max_eq_right hneg, hev.iteratedDeriv_eq 4, hev.iteratedDeriv_eq 2,
      hev.eq_of_nhds, h4, h2]
    linarith [z1Profile_ode hc2.le t₁ θ (-t)]
  have hode : ∀ t : ℝ, Φ t = 0 := fun t ↦ by
    rcases lt_trichotomy t t₁ with ht | hEq | ht
    · exact hΦ_Iio t ht
    · rw [hEq]
      exact tendsto_nhds_unique (l := 𝓝[Set.Iio t₁] t₁)
        (hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun s hs ↦
          (hΦ_Iio s hs).symm))
    · rcases lt_trichotomy t (-t₁) with ht2 | hEq2 | ht2
      · exact hΦ_Ioo t ⟨ht, ht2⟩
      · rw [hEq2]
        exact tendsto_nhds_unique (l := 𝓝[Set.Ioi (-t₁)] (-t₁))
          (hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun s hs ↦
            (hΦ_Ioi s hs).symm))
      · exact hΦ_Ioi t ht2
  have hbot : Tendsto w atBot (nhds 0) :=
    (tendsto_z1Profile_atBot hc2 t₁ θ).congr' <|
      (eventually_le_atBot t₁).mono fun t ht ↦ (gluedWave_of_le ht).symm
  have htop : Tendsto w atTop (nhds 0) :=
    ((hbot.comp tendsto_neg_atTop_atBot).congr fun _ ↦ rfl).congr fun t ↦ heven t
  have hlim : Tendsto w (cocompact ℝ) (nhds 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]; exact ⟨hbot, htop⟩
  have hd_bot : Tendsto (deriv w) atBot (nhds 0) := by
    refine (tendsto_deriv_z1Profile_atBot hc2 t₁ θ).congr' ?_
    filter_upwards [eventually_lt_atBot t₁] with t ht
    have hev : z1Profile c t₁ θ =ᶠ[𝓝 t] w := by
      filter_upwards [Iio_mem_nhds ht] with s (hs : s < t₁)
      exact (gluedWave_of_le hs.le).symm
    exact hev.deriv_eq
  have hd_top : Tendsto (deriv w) atTop (nhds 0) := by
    have hderiv_even : ∀ t : ℝ, deriv w (-t) = -deriv w t := fun t ↦ by
      have h := iteratedDeriv_comp_neg 1 w t
      rw [show (fun s ↦ w (-s)) = w from funext heven, pow_one, neg_smul, one_smul,
        iteratedDeriv_one] at h
      linarith
    have hneg : Tendsto (fun t ↦ -deriv w (-t)) atTop (nhds 0) := by
      simpa using (hd_bot.comp tendsto_neg_atTop_atBot).neg
    exact hneg.congr fun t ↦ by rw [hderiv_even t, neg_neg]
  have hd_lim : Tendsto (deriv w) (cocompact ℝ) (nhds 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]; exact ⟨hd_bot, hd_top⟩
  have hset : {t : ℝ | w t = -1} = {t₁, -t₁} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hwt
      rcases lt_trichotomy t t₁ with ht | rfl | ht
      · exact False.elim ((hw_gt_left t ht).ne' hwt)
      · exact Or.inl rfl
      · rcases lt_trichotomy t (-t₁) with ht2 | rfl | ht2
        · exact False.elim ((hw_lt_mid t ⟨ht, ht2⟩).ne hwt)
        · exact Or.inr rfl
        · exact False.elim ((hw_gt_right t ht2).ne' hwt)
    · rintro (h | h) <;> rw [h]
      · dsimp only [w]; rw [gluedWave_of_le le_rfl, z1Profile_self]
      · rw [← heven (-t₁), neg_neg]; dsimp only [w]; rw [gluedWave_of_le le_rfl, z1Profile_self]
  refine ⟨⟨hcd, hode, hlim, hd_lim⟩, heven, ?_⟩
  rw [hset]
  exact Set.ncard_pair (by linarith)

end Papers.arxiv_2501_07940
