module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Some Novel
   Aspects of the Plane Pendulum in Classical Mechanics", arXiv:2512.12169 (v1),
   https://arxiv.org/abs/2512.12169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2512_12169.Equations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Tangent-Quarter-Angle Solutions of the Plane Pendulum Equation

Formalizes Section IIc (`Eqs. (32)–(47)`) of Avinash Khare and Avadh Saxena,
*Some Novel Aspects of the Plane Pendulum in Classical Mechanics* (`arXiv:2512.12169v1`).

## Main declarations

* `sin_four_mul_arctan`, `sin_eq_of_tan_quarter` — trigonometric identities for `θ = 4 arctan w`
  (`Eq. (32)`)
* `isPlanePendulumSol_four_mul_arctan`, `isQuarterAngleSol_tan_quarter` — equivalence between the
  plane pendulum ODE (`Eq. (1)`) and the tangent-quarter-angle ODE (`Eq. (33)`)
* `isQuarterAngleSol_neg`, `isQuarterAngleSol_arg_neg` — discrete reflection symmetries of
  `Eq. (33)` under `w ↦ -w` and `t ↦ -t`
* `isQuarterAngleSol_sol1`, `isPlanePendulumSol_sol1`, `isQuarterAngleSol_sol1_hyp`,
  `isPlanePendulumSol_sol1_hyp` — Solution I (`Eqs. (34)–(37)`)
* `isComplexQuarterAngleSol_sol2` — imaginary periodic Solution II (`Eqs. (38)–(39)`)
* `isComplexQuarterAngleSol_sol3` — PT-invariant Solution III (`Eqs. (40)–(41)`)
* `isComplexQuarterAngleSol_sol4` — PT-invariant Solution IV (`Eqs. (42)–(43)`)
* `isComplexQuarterAngleSol_sol5`, `isComplexQuarterAngleSol_sol5_hyp` — PT-invariant Solution V
  and its hyperbolic limit (`Eqs. (44)–(47)`)

## Source correspondence

Compiled source `pendulum4.tex` (`arXiv:2512.12169v1`),
Section IIc (`Eqs. (32)–(47)`).

## Formalization Notes

None for Section IIc; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_12169

open Real Filter Set
open scoped Topology

/-! ### Tangent-quarter-angle transformation (`Eqs. (32)–(33)`) -/

private theorem sin_four_mul (α : ℝ) :
    Real.sin (4 * α) = 4 * Real.sin α * Real.cos α * (Real.cos α ^ 2 - Real.sin α ^ 2) := by
  have h4 : 4 * α = 2 * (2 * α) := by ring
  rw [h4, Real.sin_two_mul (2 * α), Real.sin_two_mul α, Real.cos_two_mul α]
  linear_combination 4 * Real.sin α * Real.cos α * Real.cos_sq_add_sin_sq α

/-- Trigonometric identity `sin(4 arctan w) = 4 w (1 - w^2) / (1 + w^2)^2` (`Eq. (32)`). -/
theorem sin_four_mul_arctan (w : ℝ) :
    Real.sin (4 * Real.arctan w) = 4 * w * (1 - w ^ 2) / (1 + w ^ 2) ^ 2 := by
  rw [sin_four_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + w ^ 2 := by positivity
  have hsq : √(1 + w ^ 2) ^ 2 = 1 + w ^ 2 := Real.sq_sqrt hpos.le
  calc 4 * (w / √(1 + w ^ 2)) * (1 / √(1 + w ^ 2)) *
        ((1 / √(1 + w ^ 2)) ^ 2 - (w / √(1 + w ^ 2)) ^ 2)
      = 4 * w * (1 - w ^ 2) / (√(1 + w ^ 2) ^ 2) ^ 2 := by field_simp
    _ = 4 * w * (1 - w ^ 2) / (1 + w ^ 2) ^ 2 := by rw [hsq]

/-- Expresses `sin(θ)` in terms of `w = tan(θ / 4)` whenever `cos(θ / 4) ≠ 0` (`Eq. (32)`). -/
theorem sin_eq_of_tan_quarter {θ : ℝ} (hcos : Real.cos (θ / 4) ≠ 0) :
    Real.sin θ =
      4 * Real.tan (θ / 4) * (1 - Real.tan (θ / 4) ^ 2) / (1 + Real.tan (θ / 4) ^ 2) ^ 2 := by
  have hθ : θ = 4 * (θ / 4) := by ring
  have hid : Real.cos (θ / 4) ^ 2 + Real.sin (θ / 4) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 4)
  conv_lhs => rw [hθ, sin_four_mul]
  rw [Real.tan_eq_sin_div_cos]
  have h1 : 1 + (Real.sin (θ / 4) / Real.cos (θ / 4)) ^ 2 = 1 / Real.cos (θ / 4) ^ 2 := by
    calc 1 + (Real.sin (θ / 4) / Real.cos (θ / 4)) ^ 2
        = (Real.cos (θ / 4) ^ 2 + Real.sin (θ / 4) ^ 2) / Real.cos (θ / 4) ^ 2 := by
            field_simp [hcos]
      _ = 1 / Real.cos (θ / 4) ^ 2 := by rw [hid]
  rw [h1]
  field_simp [hcos]

/-- Inverse tangent-quarter-angle transformation (`Eqs. (32)–(33)`): if `w` solves
`(1 + w^2) w_{tt} - 2 w (w_t)^2 = -a w (1 - w^2)`, then `θ(t) = 4 arctan(w(t))` solves the plane
pendulum equation `θ_{tt} = -a sin(θ)` (`Eq. (1)`). -/
theorem isPlanePendulumSol_four_mul_arctan {a : ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hw : IsQuarterAngleSol a w S) :
    IsPlanePendulumSol a (fun t ↦ 4 * Real.arctan (w t)) S := by
  obtain ⟨w', w'', hw⟩ := hw
  refine ⟨fun t ↦ 4 * w' t / (1 + w t ^ 2), fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, hode⟩ := hw t ht
  have hden : 1 + w t ^ 2 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun s ↦ 4 * Real.arctan (w s)) (4 * w' t / (1 + w t ^ 2)) t := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((Real.hasDerivAt_arctan (w t)).comp t h1).const_mul 4
  have hd_den : HasDerivAt (fun s ↦ 1 + w s ^ 2) (2 * w t * w' t) t := by
    convert (h1.pow 2).const_add 1 using 1
    ring
  have hd2 : HasDerivAt (fun s ↦ 4 * w' s / (1 + w s ^ 2))
      (-a * Real.sin (4 * Real.arctan (w t))) t := by
    have hq : HasDerivAt (fun s ↦ 4 * w' s / (1 + w s ^ 2))
        ((4 * w'' t * (1 + w t ^ 2) - 4 * w' t * (2 * w t * w' t)) / (1 + w t ^ 2) ^ 2) t :=
      (h2.const_mul 4).div hd_den hden
    convert hq using 1
    rw [sin_four_mul_arctan]
    have hnum : -a * (4 * w t * (1 - w t ^ 2)) =
        4 * w'' t * (1 + w t ^ 2) - 4 * w' t * (2 * w t * w' t) := by
      linear_combination -4 * hode
    calc -a * (4 * w t * (1 - w t ^ 2) / (1 + w t ^ 2) ^ 2)
        = (-a * (4 * w t * (1 - w t ^ 2))) / (1 + w t ^ 2) ^ 2 := by ring
      _ = (4 * w'' t * (1 + w t ^ 2) - 4 * w' t * (2 * w t * w' t)) / (1 + w t ^ 2) ^ 2 := by
            rw [hnum]
  exact ⟨hd1, hd2⟩

/-- Forward tangent-quarter-angle transformation (`Eqs. (32)–(33)`): if `θ` solves the plane
pendulum equation `θ_{tt} = -a sin(θ)` (`Eq. (1)`) and `cos(θ(t) / 4) ≠ 0` on `S`, then
`w(t) = tan(θ(t) / 4)` solves `(1 + w^2) w_{tt} - 2 w (w_t)^2 = -a w (1 - w^2)`. -/
theorem isQuarterAngleSol_tan_quarter {a : ℝ} {θ : ℝ → ℝ} {S : Set ℝ}
    (hθ : IsPlanePendulumSol a θ S) (hcos : ∀ t ∈ S, Real.cos (θ t / 4) ≠ 0) :
    IsQuarterAngleSol a (fun t ↦ Real.tan (θ t / 4)) S := by
  obtain ⟨θ', hθ⟩ := hθ
  refine ⟨fun t ↦ θ' t / (4 * Real.cos (θ t / 4) ^ 2),
    fun t ↦ (-2 * a * Real.sin (θ t) * Real.cos (θ t / 4) +
      Real.sin (θ t / 4) * θ' t ^ 2) / (8 * Real.cos (θ t / 4) ^ 3), fun t ht ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hθ t ht
  have hc : Real.cos (θ t / 4) ≠ 0 := hcos t ht
  have hc4 : 4 * Real.cos (θ t / 4) ^ 2 ≠ 0 := by positivity
  have hquarter : HasDerivAt (fun s ↦ θ s / 4) (θ' t / 4) t := h1.div_const 4
  have hd1 : HasDerivAt (fun s ↦ Real.tan (θ s / 4))
      (θ' t / (4 * Real.cos (θ t / 4) ^ 2)) t := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_tan hc).comp t hquarter
  have hd_cos : HasDerivAt (fun s ↦ 4 * Real.cos (θ s / 4) ^ 2)
      (-2 * Real.sin (θ t / 4) * Real.cos (θ t / 4) * θ' t) t := by
    have hc1 := (((Real.hasDerivAt_cos (θ t / 4)).comp t hquarter).pow 2).const_mul 4
    convert hc1 using 1
    · ext s; simp [Function.comp_def]
    · dsimp [Function.comp_def]; norm_num; ring
  have hd2 : HasDerivAt (fun s ↦ θ' s / (4 * Real.cos (θ s / 4) ^ 2))
      ((-2 * a * Real.sin (θ t) * Real.cos (θ t / 4) +
        Real.sin (θ t / 4) * θ' t ^ 2) / (8 * Real.cos (θ t / 4) ^ 3)) t := by
    have hq : HasDerivAt (fun s ↦ θ' s / (4 * Real.cos (θ s / 4) ^ 2))
        ((-a * Real.sin (θ t) * (4 * Real.cos (θ t / 4) ^ 2) -
          θ' t * (-2 * Real.sin (θ t / 4) * Real.cos (θ t / 4) * θ' t)) /
          (4 * Real.cos (θ t / 4) ^ 2) ^ 2) t := h2.div hd_cos hc4
    convert hq using 1
    field_simp [hc]
    ring
  refine ⟨hd1, hd2, ?_⟩
  dsimp only
  set s4 := Real.sin (θ t / 4)
  set c4 := Real.cos (θ t / 4)
  have hsin4 : Real.sin (θ t) = 4 * s4 * c4 * (c4 ^ 2 - s4 ^ 2) := by
    have hθ4 : θ t = 4 * (θ t / 4) := by ring
    conv_lhs => rw [hθ4, sin_four_mul]
  have hid : c4 ^ 2 + s4 ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t / 4)
  have hw_eq : Real.tan (θ t / 4) = s4 / c4 := Real.tan_eq_sin_div_cos (θ t / 4)
  rw [hw_eq, hsin4]
  have h1w : 1 + (s4 / c4) ^ 2 = 1 / c4 ^ 2 := by
    calc 1 + (s4 / c4) ^ 2 = (c4 ^ 2 + s4 ^ 2) / c4 ^ 2 := by field_simp [hc]
      _ = 1 / c4 ^ 2 := by rw [hid]
  rw [h1w]
  field_simp [hc]
  ring

/-! ### Discrete symmetries of the tangent-quarter-angle ODE (`Eq. (33)`) -/

/-- Symmetry of `Eq. (33)` under `w ↦ -w`. -/
theorem isQuarterAngleSol_neg {a : ℝ} {w : ℝ → ℝ} (hw : IsQuarterAngleSol a w) :
    IsQuarterAngleSol a (fun t ↦ -w t) := by
  obtain ⟨w', w'', hw⟩ := hw
  refine ⟨fun t ↦ -w' t, fun t ↦ -w'' t, fun t _ ↦ ?_⟩
  obtain ⟨h1, h2, hode⟩ := hw t trivial
  exact ⟨h1.neg, h2.neg, by linear_combination -hode⟩

/-- Symmetry of `Eq. (33)` under time reversal `t ↦ -t`. -/
theorem isQuarterAngleSol_arg_neg {a : ℝ} {w : ℝ → ℝ} (hw : IsQuarterAngleSol a w) :
    IsQuarterAngleSol a (fun t ↦ w (-t)) := by
  obtain ⟨w', w'', hw⟩ := hw
  refine ⟨fun t ↦ -w' (-t), fun t ↦ w'' (-t), fun t _ ↦ ?_⟩
  obtain ⟨h1, h2, hode⟩ := hw (-t) trivial
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
  have hd1 : HasDerivAt (fun s ↦ w (-s)) (-w' (-t)) t := by
    simpa [Function.comp_def] using h1.comp t hneg
  have hd2 : HasDerivAt (fun s ↦ -w' (-s)) (w'' (-t)) t := by
    have h2' : HasDerivAt (fun s ↦ -(w' (-s))) (-(w'' (-t) * -1)) t :=
      (h2.comp t hneg).neg
    convert h2' using 1
    ring
  exact ⟨hd1, hd2, by convert hode using 1; ring⟩

/-- Scaling symmetry `w ↦ c * w` (`c^2 = 1`) of the complex tangent-quarter-angle ODE
(`Eq. (33)`). -/
theorem isComplexQuarterAngleSol_const_mul {a : ℝ} {c : ℂ} (hc : c ^ 2 = 1) {w : ℝ → ℂ}
    (hw : IsComplexQuarterAngleSol a w) :
    IsComplexQuarterAngleSol a (fun t ↦ c * w t) := by
  obtain ⟨w', w'', hw⟩ := hw
  refine ⟨fun t ↦ c * w' t, fun t ↦ c * w'' t, fun t _ ↦ ?_⟩
  obtain ⟨h1, h2, hode⟩ := hw t trivial
  refine ⟨h1.const_mul c, h2.const_mul c, ?_⟩
  calc (1 + (c * w t) ^ 2) * (c * w'' t) - 2 * (c * w t) * (c * w' t) ^ 2
      = c * ((1 + w t ^ 2) * w'' t - 2 * w t * w' t ^ 2) +
          c * (w t ^ 2 * w'' t - 2 * w t * w' t ^ 2) * (c ^ 2 - 1) := by ring
    _ = c * (-(a : ℂ) * w t * (1 - w t ^ 2)) := by rw [hode, hc]; ring
    _ = -(a : ℂ) * (c * w t) * (1 - (c * w t) ^ 2) := by
          linear_combination (-(a : ℂ) * c * w t ^ 3) * hc

/-! ### Derivative helpers for Jacobi elliptic and hyperbolic functions -/

private theorem hasDerivAt_mul_const_left (β t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ β * s) β t := by
  simpa using (hasDerivAt_id t).const_mul β

private theorem hasDerivAt_const_mul_mul {f g : ℝ → ℝ} {c f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ c * f s * g s) (c * (f' * g t + f t * g')) t := by
  have h : HasDerivAt (fun s ↦ c * (f s * g s)) (c * (f' * g t + f t * g')) t :=
    (hf.mul hg).const_mul c
  convert h using 1
  ext s; ring

private theorem hasDerivAt_jacSn_mul {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacSn (β * s) n) (β * jacCn (β * t) n * jacDn (β * t) n) t := by
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
    (hasDerivAt_jacSn hn0 hn1 (β * t)).comp t (hasDerivAt_mul_const_left β t)

private theorem hasDerivAt_jacCn_mul {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacCn (β * s) n) (-β * jacSn (β * t) n * jacDn (β * t) n) t := by
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
    (hasDerivAt_jacCn hn0 hn1 (β * t)).comp t (hasDerivAt_mul_const_left β t)

private theorem hasDerivAt_jacDn_mul {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacDn (β * s) n) (-n * β * jacSn (β * t) n * jacCn (β * t) n) t := by
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
    (hasDerivAt_jacDn hn0 hn1 (β * t)).comp t (hasDerivAt_mul_const_left β t)

private theorem hasDerivAt_jacSn_deriv {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ β * jacCn (β * s) n * jacDn (β * s) n)
      (-β ^ 2 * jacSn (β * t) n * (jacDn (β * t) n ^ 2 + n * jacCn (β * t) n ^ 2)) t := by
  convert hasDerivAt_const_mul_mul (c := β)
    (hasDerivAt_jacCn_mul hn0 hn1 β t) (hasDerivAt_jacDn_mul hn0 hn1 β t) using 1
  ring

private theorem hasDerivAt_jacCn_deriv {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ -β * jacSn (β * s) n * jacDn (β * s) n)
      (-β ^ 2 * jacCn (β * t) n * (jacDn (β * t) n ^ 2 - n * jacSn (β * t) n ^ 2)) t := by
  convert hasDerivAt_const_mul_mul (c := -β)
    (hasDerivAt_jacSn_mul hn0 hn1 β t) (hasDerivAt_jacDn_mul hn0 hn1 β t) using 1
  ring

private theorem hasDerivAt_jacDn_deriv {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ -n * β * jacSn (β * s) n * jacCn (β * s) n)
      (-n * β ^ 2 * jacDn (β * t) n * (jacCn (β * t) n ^ 2 - jacSn (β * t) n ^ 2)) t := by
  convert hasDerivAt_const_mul_mul (c := -n * β)
    (hasDerivAt_jacSn_mul hn0 hn1 β t) (hasDerivAt_jacCn_mul hn0 hn1 β t) using 1
  ring

private theorem hasDerivAt_tanh_mul (β t : ℝ) :
    HasDerivAt (fun s ↦ Real.tanh (β * s)) (β * sechR (β * t) ^ 2) t := by
  simpa [Function.comp_def, sechR_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    (Real.hasDerivAt_tanh (β * t)).comp t (hasDerivAt_mul_const_left β t)

private theorem hasDerivAt_sechR_mul (β t : ℝ) :
    HasDerivAt (fun s ↦ sechR (β * s)) (-β * Real.tanh (β * t) * sechR (β * t)) t := by
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
    (hasDerivAt_sechR (β * t)).comp t (hasDerivAt_mul_const_left β t)

private theorem hasDerivAt_tanh_deriv (β t : ℝ) :
    HasDerivAt (fun s ↦ β * sechR (β * s) ^ 2)
      (-2 * β ^ 2 * Real.tanh (β * t) * sechR (β * t) ^ 2) t := by
  convert ((hasDerivAt_sechR_mul β t).pow 2).const_mul β using 1
  ring

private theorem hasDerivAt_sechR_deriv (β t : ℝ) :
    HasDerivAt (fun s ↦ -β * Real.tanh (β * s) * sechR (β * s))
      (-β ^ 2 * sechR (β * t) * (sechR (β * t) ^ 2 - Real.tanh (β * t) ^ 2)) t := by
  convert hasDerivAt_const_mul_mul (c := -β)
    (hasDerivAt_tanh_mul β t) (hasDerivAt_sechR_mul β t) using 1
  ring

private theorem sechC_mul_ofReal (β t : ℝ) :
    sechC ((β : ℂ) * (t : ℂ)) = (sechR (β * t) : ℂ) := by
  have h : (β : ℂ) * (t : ℂ) = ((β * t : ℝ) : ℂ) := by push_cast; rfl
  rw [h, sechC_apply, sechR_apply, ← Complex.ofReal_cosh, Complex.ofReal_inv]

private theorem sq_eq_sqrt_of_pow_four {A n : ℝ} (hn0 : 0 ≤ n) (hA : A ^ 4 = n) :
    A ^ 2 = √n := by
  have h1 : (A ^ 2) ^ 2 = (√n) ^ 2 := by
    calc (A ^ 2) ^ 2 = A ^ 4 := by ring
      _ = n := hA
      _ = (√n) ^ 2 := (Real.sq_sqrt hn0).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact h
  · have hpos : 0 ≤ A ^ 2 := sq_nonneg A
    have hsqrt : 0 ≤ √n := Real.sqrt_nonneg n
    linarith

private theorem complexQuarterAngleSol_of_re_im {a s : ℝ} {u v u' v' u'' v'' : ℝ → ℝ}
    (hu1 : ∀ t, HasDerivAt u (u' t) t) (hu2 : ∀ t, HasDerivAt u' (u'' t) t)
    (hv1 : ∀ t, HasDerivAt v (v' t) t) (hv2 : ∀ t, HasDerivAt v' (v'' t) t)
    (hode : ∀ t,
      let z : ℂ := (u t : ℂ) + (s : ℂ) * Complex.I * (v t : ℂ)
      let z' : ℂ := (u' t : ℂ) + (s : ℂ) * Complex.I * (v' t : ℂ)
      let z'' : ℂ := (u'' t : ℂ) + (s : ℂ) * Complex.I * (v'' t : ℂ)
      (1 + z ^ 2) * z'' - 2 * z * z' ^ 2 = -(a : ℂ) * z * (1 - z ^ 2)) :
    IsComplexQuarterAngleSol a (fun t ↦ (u t : ℂ) + (s : ℂ) * Complex.I * (v t : ℂ)) := by
  refine ⟨fun t ↦ (u' t : ℂ) + (s : ℂ) * Complex.I * (v' t : ℂ),
    fun t ↦ (u'' t : ℂ) + (s : ℂ) * Complex.I * (v'' t : ℂ), fun t _ ↦ ?_⟩
  exact ⟨(hu1 t).ofReal_comp.add ((hv1 t).ofReal_comp.const_mul ((s : ℂ) * Complex.I)),
    (hu2 t).ofReal_comp.add ((hv2 t).ofReal_comp.const_mul ((s : ℂ) * Complex.I)),
    hode t⟩

/-! ### Solution I (`Eqs. (34)–(37)`) -/

/-- Solution I (`Eqs. (34)–(35)`): `w(t) = A sn(β t, n)` solves `Eq. (33)` when `0 < n < 1`,
`A^4 = n`, and `a = (1 + √n)^2 β^2`. -/
theorem isQuarterAngleSol_sol1 {a A β n : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hA : A ^ 4 = n) (ha : a = (1 + √n) ^ 2 * β ^ 2) :
    IsQuarterAngleSol a (fun t ↦ A * jacSn (β * t) n) := by
  have hA2 : A ^ 2 = √n := sq_eq_sqrt_of_pow_four hn0.le hA
  have hsn_sq : (√n) ^ 2 = n := Real.sq_sqrt hn0.le
  refine ⟨fun t ↦ A * (β * jacCn (β * t) n * jacDn (β * t) n),
    fun t ↦ A * (-β ^ 2 * jacSn (β * t) n * (jacDn (β * t) n ^ 2 + n * jacCn (β * t) n ^ 2)),
    fun t _ ↦ ?_⟩
  refine ⟨(hasDerivAt_jacSn_mul hn0.le hn1 β t).const_mul A,
    (hasDerivAt_jacSn_deriv hn0.le hn1 β t).const_mul A, ?_⟩
  dsimp only
  set sn := jacSn (β * t) n
  set cn := jacCn (β * t) n
  set dn := jacDn (β * t) n
  have hsc : sn ^ 2 + cn ^ 2 = 1 := jacSn_sq_add_jacCn_sq (β * t) n
  have hdn2 : dn ^ 2 = 1 - n * sn ^ 2 := jacDn_sq hn0.le hn1.le (β * t)
  have hcn2 : cn ^ 2 = 1 - sn ^ 2 := by linarith
  rw [ha]
  linear_combination
    (A * (1 + A ^ 2 * sn ^ 2) * (-β ^ 2 * sn) - 2 * A ^ 3 * β ^ 2 * sn * cn ^ 2) * hdn2 +
    (A * (1 + A ^ 2 * sn ^ 2) * (-β ^ 2 * sn * n) -
      2 * A ^ 3 * β ^ 2 * sn * (1 - n * sn ^ 2)) * hcn2 +
    (A * β ^ 2 * sn * (1 - A ^ 2 * sn ^ 2 - 2 * sn ^ 2)) * hsn_sq +
    (A * β ^ 2 * sn * (-2 - 2 * √n * sn ^ 2)) * hA2

/-- Periodic plane pendulum solution corresponding to Solution I (`Eqs. (34)–(35)`):
`θ(t) = 4 arctan(A sn(β t, n))` solves `Eq. (1)` for `a = (1 + √n)^2 β^2`. -/
theorem isPlanePendulumSol_sol1 {a A β n : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hA : A ^ 4 = n) (ha : a = (1 + √n) ^ 2 * β ^ 2) :
    IsPlanePendulumSol a (fun t ↦ 4 * Real.arctan (A * jacSn (β * t) n)) :=
  isPlanePendulumSol_four_mul_arctan (isQuarterAngleSol_sol1 hn0 hn1 hA ha)

/-- Hyperbolic limit `n = 1` of Solution I (`Eqs. (36)–(37)`): `w(t) = A tanh(β t)` solves
`Eq. (33)` when `A^2 = 1` (in particular `A = 1`) and `a = 4 β^2`. -/
theorem isQuarterAngleSol_sol1_hyp {a A β : ℝ} (hA : A ^ 2 = 1) (ha : a = 4 * β ^ 2) :
    IsQuarterAngleSol a (fun t ↦ A * Real.tanh (β * t)) := by
  refine ⟨fun t ↦ A * (β * sechR (β * t) ^ 2),
    fun t ↦ A * (-2 * β ^ 2 * Real.tanh (β * t) * sechR (β * t) ^ 2), fun t _ ↦ ?_⟩
  refine ⟨(hasDerivAt_tanh_mul β t).const_mul A, (hasDerivAt_tanh_deriv β t).const_mul A, ?_⟩
  dsimp only
  set th := Real.tanh (β * t)
  set sh := sechR (β * t)
  have hts : th ^ 2 + sh ^ 2 = 1 := tanh_sq_add_sechR_sq (β * t)
  have hsh2 : sh ^ 2 = 1 - th ^ 2 := by linarith
  rw [ha]
  linear_combination
    (-2 * A * β ^ 2 * th * (1 + A ^ 2 * th ^ 2) -
      2 * A ^ 3 * β ^ 2 * th * (sh ^ 2 + (1 - th ^ 2))) * hsh2 +
    (-2 * A * β ^ 2 * th * (1 + th ^ 2)) * hA

/-- Plane pendulum kink solution corresponding to the `n = 1` limit of Solution I
(`Eqs. (36)–(37)`): `θ(t) = 4 arctan(A tanh(β t))` solves `Eq. (1)` for `a = 4 β^2`. -/
theorem isPlanePendulumSol_sol1_hyp {a A β : ℝ} (hA : A ^ 2 = 1) (ha : a = 4 * β ^ 2) :
    IsPlanePendulumSol a (fun t ↦ 4 * Real.arctan (A * Real.tanh (β * t))) :=
  isPlanePendulumSol_four_mul_arctan (isQuarterAngleSol_sol1_hyp hA ha)

/-! ### Solution II (`Eqs. (38)–(39)`) -/

/-- Solution II (`Eqs. (38)–(39)`): imaginary periodic solution `w(t) = i A sn(β t, n)` of
`Eq. (33)` when `0 < n < 1`, `A^4 = n`, and `a = (1 - √n)^2 β^2`. -/
theorem isComplexQuarterAngleSol_sol2 {a A β n : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hA : A ^ 4 = n) (ha : a = (1 - √n) ^ 2 * β ^ 2) :
    IsComplexQuarterAngleSol a (fun t ↦ Complex.I * (A : ℂ) * (jacSn (β * t) n : ℂ)) := by
  have hA2 : A ^ 2 = √n := sq_eq_sqrt_of_pow_four hn0.le hA
  have hsn_sq : (√n) ^ 2 = n := Real.sq_sqrt hn0.le
  refine ⟨fun t ↦ Complex.I * ((A * (β * jacCn (β * t) n * jacDn (β * t) n) : ℝ) : ℂ),
    fun t ↦ Complex.I *
      ((A * (-β ^ 2 * jacSn (β * t) n * (jacDn (β * t) n ^ 2 + n * jacCn (β * t) n ^ 2)) : ℝ) : ℂ),
    fun t _ ↦ ?_⟩
  have hd1 : HasDerivAt (fun s ↦ Complex.I * (A : ℂ) * (jacSn (β * s) n : ℂ))
      (Complex.I * ((A * (β * jacCn (β * t) n * jacDn (β * t) n) : ℝ) : ℂ)) t := by
    convert ((hasDerivAt_jacSn_mul hn0.le hn1 β t).const_mul A).ofReal_comp.const_mul Complex.I
      using 1
    ext s; push_cast; ring
  have hd2 : HasDerivAt
      (fun s ↦ Complex.I * ((A * (β * jacCn (β * s) n * jacDn (β * s) n) : ℝ) : ℂ))
      (Complex.I * ((A * (-β ^ 2 * jacSn (β * t) n *
        (jacDn (β * t) n ^ 2 + n * jacCn (β * t) n ^ 2)) : ℝ) : ℂ)) t :=
    ((hasDerivAt_jacSn_deriv hn0.le hn1 β t).const_mul A).ofReal_comp.const_mul Complex.I
  refine ⟨hd1, hd2, ?_⟩
  dsimp only
  set sn := jacSn (β * t) n
  set cn := jacCn (β * t) n
  set dn := jacDn (β * t) n
  have hsc : sn ^ 2 + cn ^ 2 = 1 := jacSn_sq_add_jacCn_sq (β * t) n
  have hdn2 : dn ^ 2 = 1 - n * sn ^ 2 := jacDn_sq hn0.le hn1.le (β * t)
  have hcn2 : cn ^ 2 = 1 - sn ^ 2 := by linarith
  have hreal : (1 - (A * sn) ^ 2) * (A * (-β ^ 2 * sn * (dn ^ 2 + n * cn ^ 2))) +
      2 * (A * sn) * (A * (β * cn * dn)) ^ 2 = -a * (A * sn) * (1 + (A * sn) ^ 2) := by
    rw [ha]
    linear_combination
      (A * (1 - A ^ 2 * sn ^ 2) * (-β ^ 2 * sn) + 2 * A ^ 3 * β ^ 2 * sn * cn ^ 2) * hdn2 +
      (A * (1 - A ^ 2 * sn ^ 2) * (-β ^ 2 * sn * n) +
        2 * A ^ 3 * β ^ 2 * sn * (1 - n * sn ^ 2)) * hcn2 +
      (A * β ^ 2 * sn * (1 + A ^ 2 * sn ^ 2 - 2 * sn ^ 2)) * hsn_sq +
      (A * β ^ 2 * sn * (2 - 2 * √n * sn ^ 2)) * hA2
  have hcomplex := congrArg (fun r : ℝ ↦ Complex.I * (r : ℂ)) hreal
  push_cast at hcomplex ⊢
  calc (1 + (Complex.I * (A : ℂ) * (sn : ℂ)) ^ 2) *
          (Complex.I * ((A : ℂ) * (-(β : ℂ) ^ 2 * (sn : ℂ) *
            ((dn : ℂ) ^ 2 + (n : ℂ) * (cn : ℂ) ^ 2)))) -
        2 * (Complex.I * (A : ℂ) * (sn : ℂ)) *
          (Complex.I * ((A : ℂ) * ((β : ℂ) * (cn : ℂ) * (dn : ℂ)))) ^ 2
      = Complex.I * ((1 - ((A : ℂ) * (sn : ℂ)) ^ 2) *
          ((A : ℂ) * (-(β : ℂ) ^ 2 * (sn : ℂ) * ((dn : ℂ) ^ 2 + (n : ℂ) * (cn : ℂ) ^ 2))) +
          2 * ((A : ℂ) * (sn : ℂ)) * ((A : ℂ) * ((β : ℂ) * (cn : ℂ) * (dn : ℂ))) ^ 2) := by
          linear_combination
            (Complex.I * (((A : ℂ) * (sn : ℂ)) ^ 2 *
              ((A : ℂ) * (-(β : ℂ) ^ 2 * (sn : ℂ) * ((dn : ℂ) ^ 2 + (n : ℂ) * (cn : ℂ) ^ 2))) -
              2 * ((A : ℂ) * (sn : ℂ)) * ((A : ℂ) * ((β : ℂ) * (cn : ℂ) * (dn : ℂ))) ^ 2)) *
              Complex.I_sq
    _ = -(a : ℂ) * (Complex.I * (A : ℂ) * (sn : ℂ)) *
          (1 - (Complex.I * (A : ℂ) * (sn : ℂ)) ^ 2) := by
          rw [hcomplex]
          linear_combination (Complex.I * (-(a : ℂ) * ((A : ℂ) * (sn : ℂ)) ^ 3)) * Complex.I_sq

/-! ### Solutions III, IV, and V (`Eqs. (40)–(47)`) -/

private theorem sol3_poly_identity {sn cn dn b sc nc : ℂ}
    (hsc0 : sn ^ 2 + cn ^ 2 = 1) (hdn0 : dn ^ 2 = 1 - nc * sn ^ 2) (hsc_pow : sc ^ 2 = 1) :
    let z := sn + sc * Complex.I * cn
    let z' := b * cn * dn + sc * Complex.I * (-b * sn * dn)
    let z'' := -b ^ 2 * sn * (dn ^ 2 + nc * cn ^ 2) +
      sc * Complex.I * (-b ^ 2 * cn * (dn ^ 2 - nc * sn ^ 2))
    (1 + z ^ 2) * z'' - 2 * z * z' ^ 2 = -b ^ 2 * z * (1 - z ^ 2) := by
  dsimp only
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  set z := sn + sc * Complex.I * cn
  have hz_first : b * cn * dn + sc * Complex.I * (-b * sn * dn) =
      -sc * Complex.I * b * dn * z := by
    calc b * cn * dn + sc * Complex.I * (-b * sn * dn)
        = -sc * Complex.I * b * dn * (sn + sc * Complex.I * cn) +
            (sc ^ 2 * Complex.I ^ 2 + 1) * (b * cn * dn) := by ring
      _ = -sc * Complex.I * b * dn * z := by rw [hsc_pow, hi2]; dsimp [z]; ring
  have hz_second : -b ^ 2 * sn * (dn ^ 2 + nc * cn ^ 2) +
      sc * Complex.I * (-b ^ 2 * cn * (dn ^ 2 - nc * sn ^ 2)) =
      b ^ 2 * (sc * Complex.I * nc * sn * cn - dn ^ 2) * z := by
    calc -b ^ 2 * sn * (dn ^ 2 + nc * cn ^ 2) +
          sc * Complex.I * (-b ^ 2 * cn * (dn ^ 2 - nc * sn ^ 2))
        = b ^ 2 * (sc * Complex.I * nc * sn * cn - dn ^ 2) * (sn + sc * Complex.I * cn) -
            (sc ^ 2 * Complex.I ^ 2 + 1) * (b ^ 2 * sn * nc * cn ^ 2) := by ring
      _ = b ^ 2 * (sc * Complex.I * nc * sn * cn - dn ^ 2) * z := by
            rw [hsc_pow, hi2]; dsimp [z]; ring
  have hz2 : z ^ 2 = sn ^ 2 - cn ^ 2 + 2 * sc * Complex.I * sn * cn := by
    calc z ^ 2 = sn ^ 2 + sc ^ 2 * Complex.I ^ 2 * cn ^ 2 + 2 * sc * Complex.I * sn * cn := by
            dsimp [z]; ring
      _ = sn ^ 2 - cn ^ 2 + 2 * sc * Complex.I * sn * cn := by rw [hsc_pow, hi2]; ring
  have hterm2 : (-sc * Complex.I * dn * z) ^ 2 = -dn ^ 2 * z ^ 2 := by
    calc (-sc * Complex.I * dn * z) ^ 2 = sc ^ 2 * Complex.I ^ 2 * dn ^ 2 * z ^ 2 := by ring
      _ = -dn ^ 2 * z ^ 2 := by rw [hsc_pow, hi2]; ring
  have hpoly : (1 + z ^ 2) * (sc * Complex.I * nc * sn * cn - dn ^ 2) -
      2 * (-sc * Complex.I * dn * z) ^ 2 = -(1 - z ^ 2) := by
    rw [hterm2, hz2]
    linear_combination
      (2 * nc * sn ^ 2 * cn ^ 2 * Complex.I ^ 2) * hsc_pow +
      (2 * nc * sn ^ 2 * cn ^ 2) * hi2 +
      (dn ^ 2 - 1 - nc * sc * Complex.I * sn * cn) * hsc0 +
      (2 * sc * Complex.I * sn * cn - 2 * cn ^ 2) * hdn0
  rw [hz_first, hz_second]
  linear_combination (b ^ 2 * z) * hpoly

/-- Solution III (`Eqs. (40)–(41)`): complex PT-invariant superposed solution with PT-eigenvalue
`-1`, `w(t) = A [sn(β t, n) ± i cn(β t, n)]`, solving `Eq. (33)` when `0 < n < 1`, `A^2 = 1`,
`s^2 = 1`, and `a = β^2`. -/
theorem isComplexQuarterAngleSol_sol3 {a A s β n : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hA : A ^ 2 = 1) (hs : s ^ 2 = 1) (ha : a = β ^ 2) :
    IsComplexQuarterAngleSol a (fun t ↦
      (A : ℂ) * ((jacSn (β * t) n : ℂ) + (s : ℂ) * Complex.I * (jacCn (β * t) n : ℂ))) := by
  have hAc : (A : ℂ) ^ 2 = 1 := by exact_mod_cast hA
  have hsc_pow : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  refine isComplexQuarterAngleSol_const_mul hAc ?_
  refine complexQuarterAngleSol_of_re_im
    (hasDerivAt_jacSn_mul hn0.le hn1 β) (hasDerivAt_jacSn_deriv hn0.le hn1 β)
    (hasDerivAt_jacCn_mul hn0.le hn1 β) (hasDerivAt_jacCn_deriv hn0.le hn1 β) (fun t ↦ ?_)
  dsimp only
  have hsc0 : (jacSn (β * t) n : ℂ) ^ 2 + (jacCn (β * t) n : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacSn_sq_add_jacCn_sq (β * t) n
  have hdn0 : (jacDn (β * t) n : ℂ) ^ 2 = 1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2 := by
    exact_mod_cast jacDn_sq hn0.le hn1.le (β * t)
  have haC : (a : ℂ) = (β : ℂ) ^ 2 := by exact_mod_cast ha
  rw [haC]
  push_cast
  exact sol3_poly_identity hsc0 hdn0 hsc_pow

private theorem sol4_poly_identity {sn cn dn b sc nc : ℂ}
    (hsc0 : sn ^ 2 + cn ^ 2 = 1) (hdn0 : dn ^ 2 = 1 - nc * sn ^ 2) (hsc_pow : sc ^ 2 = 1) :
    let z := cn + sc * Complex.I * sn
    let z' := -b * sn * dn + sc * Complex.I * (b * cn * dn)
    let z'' := -b ^ 2 * cn * (dn ^ 2 - nc * sn ^ 2) +
      sc * Complex.I * (-b ^ 2 * sn * (dn ^ 2 + nc * cn ^ 2))
    (1 + z ^ 2) * z'' - 2 * z * z' ^ 2 = -((1 - nc) * b ^ 2) * z * (1 - z ^ 2) := by
  dsimp only
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  set z := cn + sc * Complex.I * sn
  have hz_first : -b * sn * dn + sc * Complex.I * (b * cn * dn) =
      sc * Complex.I * b * dn * z := by
    calc -b * sn * dn + sc * Complex.I * (b * cn * dn)
        = sc * Complex.I * b * dn * (cn + sc * Complex.I * sn) -
            (sc ^ 2 * Complex.I ^ 2 + 1) * (b * sn * dn) := by ring
      _ = sc * Complex.I * b * dn * z := by rw [hsc_pow, hi2]; dsimp [z]; ring
  have hz_second : -b ^ 2 * cn * (dn ^ 2 - nc * sn ^ 2) +
      sc * Complex.I * (-b ^ 2 * sn * (dn ^ 2 + nc * cn ^ 2)) =
      b ^ 2 * (-sc * Complex.I * nc * sn * cn - dn ^ 2) * z := by
    calc -b ^ 2 * cn * (dn ^ 2 - nc * sn ^ 2) +
          sc * Complex.I * (-b ^ 2 * sn * (dn ^ 2 + nc * cn ^ 2))
        = b ^ 2 * (-sc * Complex.I * nc * sn * cn - dn ^ 2) * (cn + sc * Complex.I * sn) +
            (sc ^ 2 * Complex.I ^ 2 + 1) * (b ^ 2 * cn * nc * sn ^ 2) := by ring
      _ = b ^ 2 * (-sc * Complex.I * nc * sn * cn - dn ^ 2) * z := by
            rw [hsc_pow, hi2]; dsimp [z]; ring
  have hz2 : z ^ 2 = cn ^ 2 - sn ^ 2 + 2 * sc * Complex.I * sn * cn := by
    calc z ^ 2 = cn ^ 2 + sc ^ 2 * Complex.I ^ 2 * sn ^ 2 + 2 * sc * Complex.I * sn * cn := by
            dsimp [z]; ring
      _ = cn ^ 2 - sn ^ 2 + 2 * sc * Complex.I * sn * cn := by rw [hsc_pow, hi2]; ring
  have hterm2 : (sc * Complex.I * dn * z) ^ 2 = -dn ^ 2 * z ^ 2 := by
    calc (sc * Complex.I * dn * z) ^ 2 = sc ^ 2 * Complex.I ^ 2 * dn ^ 2 * z ^ 2 := by ring
      _ = -dn ^ 2 * z ^ 2 := by rw [hsc_pow, hi2]; ring
  have hpoly : (1 + z ^ 2) * (-sc * Complex.I * nc * sn * cn - dn ^ 2) -
      2 * (sc * Complex.I * dn * z) ^ 2 = -(1 - nc) * (1 - z ^ 2) := by
    rw [hterm2, hz2]
    linear_combination
      (-2 * nc * sn ^ 2 * cn ^ 2 * Complex.I ^ 2) * hsc_pow +
      (-2 * nc * sn ^ 2 * cn ^ 2) * hi2 +
      (dn ^ 2 - 1 + nc - nc * sc * Complex.I * sn * cn + 2 * nc * sn ^ 2) * hsc0 +
      (2 * sc * Complex.I * sn * cn - 2 * sn ^ 2) * hdn0
  rw [hz_first, hz_second]
  linear_combination (b ^ 2 * z) * hpoly

/-- Solution IV (`Eqs. (42)–(43)`): complex PT-invariant superposed solution with PT-eigenvalue
`+1`, `w(t) = A [cn(β t, n) ± i sn(β t, n)]`, solving `Eq. (33)` when `0 < n < 1`, `A^2 = 1`,
`s^2 = 1`, and `a = (1 - n) β^2`. -/
theorem isComplexQuarterAngleSol_sol4 {a A s β n : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hA : A ^ 2 = 1) (hs : s ^ 2 = 1) (ha : a = (1 - n) * β ^ 2) :
    IsComplexQuarterAngleSol a (fun t ↦
      (A : ℂ) * ((jacCn (β * t) n : ℂ) + (s : ℂ) * Complex.I * (jacSn (β * t) n : ℂ))) := by
  have hAc : (A : ℂ) ^ 2 = 1 := by exact_mod_cast hA
  have hsc_pow : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  refine isComplexQuarterAngleSol_const_mul hAc ?_
  refine complexQuarterAngleSol_of_re_im
    (hasDerivAt_jacCn_mul hn0.le hn1 β) (hasDerivAt_jacCn_deriv hn0.le hn1 β)
    (hasDerivAt_jacSn_mul hn0.le hn1 β) (hasDerivAt_jacSn_deriv hn0.le hn1 β) (fun t ↦ ?_)
  dsimp only
  have hsc0 : (jacSn (β * t) n : ℂ) ^ 2 + (jacCn (β * t) n : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacSn_sq_add_jacCn_sq (β * t) n
  have hdn0 : (jacDn (β * t) n : ℂ) ^ 2 = 1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2 := by
    exact_mod_cast jacDn_sq hn0.le hn1.le (β * t)
  have haC : (a : ℂ) = (1 - (n : ℂ)) * (β : ℂ) ^ 2 := by exact_mod_cast ha
  rw [haC]
  push_cast
  exact sol4_poly_identity hsc0 hdn0 hsc_pow

private theorem sol5_poly_identity {sn cn dn b sc rn nc : ℂ}
    (hsc0 : sn ^ 2 + cn ^ 2 = 1) (hdn0 : dn ^ 2 = 1 - nc * sn ^ 2)
    (hrn_sq : rn ^ 2 = nc) (hsc_pow : sc ^ 2 = 1) :
    let z := rn * sn + sc * Complex.I * dn
    let z' := rn * (b * cn * dn) + sc * Complex.I * (-nc * b * sn * cn)
    let z'' := rn * (-b ^ 2 * sn * (dn ^ 2 + nc * cn ^ 2)) +
      sc * Complex.I * (-nc * b ^ 2 * dn * (cn ^ 2 - sn ^ 2))
    (1 + z ^ 2) * z'' - 2 * z * z' ^ 2 = -(nc * b ^ 2) * z * (1 - z ^ 2) := by
  dsimp only
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  set z := rn * sn + sc * Complex.I * dn
  have hz_first : rn * (b * cn * dn) + sc * Complex.I * (-nc * b * sn * cn) =
      -sc * Complex.I * rn * b * cn * z := by
    calc rn * (b * cn * dn) + sc * Complex.I * (-nc * b * sn * cn)
        = rn * b * cn * dn - nc * (sc * Complex.I * b * sn * cn) := by ring
      _ = rn * b * cn * dn - rn ^ 2 * (sc * Complex.I * b * sn * cn) := by rw [hrn_sq]
      _ = -sc * Complex.I * rn * b * cn * (rn * sn + sc * Complex.I * dn) +
            (sc ^ 2 * Complex.I ^ 2 + 1) * (rn * b * cn * dn) := by ring
      _ = -sc * Complex.I * rn * b * cn * z := by rw [hsc_pow, hi2]; dsimp [z]; ring
  have hz_second : rn * (-b ^ 2 * sn * (dn ^ 2 + nc * cn ^ 2)) +
      sc * Complex.I * (-nc * b ^ 2 * dn * (cn ^ 2 - sn ^ 2)) =
      b ^ 2 * (sc * Complex.I * rn * sn * dn - nc * cn ^ 2) * z := by
    calc rn * (-b ^ 2 * sn * (dn ^ 2 + nc * cn ^ 2)) +
          sc * Complex.I * (-nc * b ^ 2 * dn * (cn ^ 2 - sn ^ 2))
        = -rn * b ^ 2 * (sn * (dn ^ 2 + rn ^ 2 * cn ^ 2)) -
            sc * Complex.I * (rn ^ 2 * b ^ 2 * dn * (cn ^ 2 - sn ^ 2)) := by
              rw [hrn_sq]; ring
      _ = b ^ 2 * (sc * Complex.I * rn * sn * dn - rn ^ 2 * cn ^ 2) *
              (rn * sn + sc * Complex.I * dn) -
            (sc ^ 2 * Complex.I ^ 2 + 1) * (rn * b ^ 2 * sn * dn ^ 2) := by ring
      _ = b ^ 2 * (sc * Complex.I * rn * sn * dn - nc * cn ^ 2) * z := by
            rw [hsc_pow, hi2, hrn_sq]; dsimp [z]; ring
  have hz2 : z ^ 2 = nc * sn ^ 2 - dn ^ 2 + 2 * sc * Complex.I * rn * sn * dn := by
    calc z ^ 2 = rn ^ 2 * sn ^ 2 + sc ^ 2 * Complex.I ^ 2 * dn ^ 2 +
            2 * sc * Complex.I * rn * sn * dn := by dsimp [z]; ring
      _ = nc * sn ^ 2 - dn ^ 2 + 2 * sc * Complex.I * rn * sn * dn := by
            rw [hrn_sq, hsc_pow, hi2]; ring
  have hterm2 : (-sc * Complex.I * rn * cn * z) ^ 2 = -nc * cn ^ 2 * z ^ 2 := by
    calc (-sc * Complex.I * rn * cn * z) ^ 2
        = sc ^ 2 * Complex.I ^ 2 * rn ^ 2 * cn ^ 2 * z ^ 2 := by ring
      _ = -nc * cn ^ 2 * z ^ 2 := by rw [hsc_pow, hi2, hrn_sq]; ring
  have hcross : (sc * Complex.I * rn * sn * dn) ^ 2 = -nc * sn ^ 2 * dn ^ 2 := by
    calc (sc * Complex.I * rn * sn * dn) ^ 2
        = sc ^ 2 * Complex.I ^ 2 * rn ^ 2 * sn ^ 2 * dn ^ 2 := by ring
      _ = -nc * sn ^ 2 * dn ^ 2 := by rw [hsc_pow, hi2, hrn_sq]; ring
  have hpoly : (1 + z ^ 2) * (sc * Complex.I * rn * sn * dn - nc * cn ^ 2) -
      2 * (-sc * Complex.I * rn * cn * z) ^ 2 = -nc * (1 - z ^ 2) := by
    rw [hterm2, hz2]
    calc (1 + (nc * sn ^ 2 - dn ^ 2 + 2 * sc * Complex.I * rn * sn * dn)) *
            (sc * Complex.I * rn * sn * dn - nc * cn ^ 2) -
          2 * (-nc * cn ^ 2 * (nc * sn ^ 2 - dn ^ 2 + 2 * sc * Complex.I * rn * sn * dn))
        = 2 * (sc * Complex.I * rn * sn * dn) ^ 2 +
            (1 + nc * sn ^ 2 - dn ^ 2 + 2 * nc * cn ^ 2) *
              (sc * Complex.I * rn * sn * dn) -
            nc * cn ^ 2 * (1 + nc * sn ^ 2 - dn ^ 2) +
            2 * nc * cn ^ 2 * (nc * sn ^ 2 - dn ^ 2) := by ring
      _ = -nc * (1 - (nc * sn ^ 2 - dn ^ 2 + 2 * sc * Complex.I * rn * sn * dn)) := by
            rw [hcross]
            linear_combination
              (2 * nc * sc * Complex.I * rn * sn * dn - 2 * nc * dn ^ 2) * hsc0 +
              (-sc * Complex.I * rn * sn * dn + nc * cn ^ 2 - nc) * hdn0
  rw [hz_first, hz_second]
  linear_combination (b ^ 2 * z) * hpoly

/-- Solution V (`Eqs. (44)–(45)`): complex PT-invariant periodic superposed solution with
PT-eigenvalue `-1`, `w(t) = A [√n sn(β t, n) ± i dn(β t, n)]`, solving `Eq. (33)` when
`0 < n < 1`, `A^2 = 1`, `s^2 = 1`, and `a = n β^2`. -/
theorem isComplexQuarterAngleSol_sol5 {a A s β n : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hA : A ^ 2 = 1) (hs : s ^ 2 = 1) (ha : a = n * β ^ 2) :
    IsComplexQuarterAngleSol a (fun t ↦
      (A : ℂ) * ((√n : ℂ) * (jacSn (β * t) n : ℂ) +
        (s : ℂ) * Complex.I * (jacDn (β * t) n : ℂ))) := by
  have hAc : (A : ℂ) ^ 2 = 1 := by exact_mod_cast hA
  have hsc_pow : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hrn_sq : (√n : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt hn0.le
  refine isComplexQuarterAngleSol_const_mul hAc ?_
  have heq :
      (fun t ↦ (√n : ℂ) * (jacSn (β * t) n : ℂ) + (s : ℂ) * Complex.I * (jacDn (β * t) n : ℂ)) =
      (fun t ↦ ((√n * jacSn (β * t) n : ℝ) : ℂ) + (s : ℂ) * Complex.I * (jacDn (β * t) n : ℂ)) := by
    ext t; push_cast; rfl
  rw [heq]
  refine complexQuarterAngleSol_of_re_im
    (fun t ↦ (hasDerivAt_jacSn_mul hn0.le hn1 β t).const_mul (√n))
    (fun t ↦ (hasDerivAt_jacSn_deriv hn0.le hn1 β t).const_mul (√n))
    (hasDerivAt_jacDn_mul hn0.le hn1 β) (hasDerivAt_jacDn_deriv hn0.le hn1 β) (fun t ↦ ?_)
  dsimp only
  have hsc0 : (jacSn (β * t) n : ℂ) ^ 2 + (jacCn (β * t) n : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacSn_sq_add_jacCn_sq (β * t) n
  have hdn0 : (jacDn (β * t) n : ℂ) ^ 2 = 1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2 := by
    exact_mod_cast jacDn_sq hn0.le hn1.le (β * t)
  have haC : (a : ℂ) = (n : ℂ) * (β : ℂ) ^ 2 := by exact_mod_cast ha
  rw [haC]
  push_cast
  exact sol5_poly_identity hsc0 hdn0 hrn_sq hsc_pow

/-- Hyperbolic `n = 1` limit of Solutions III and V (`Eqs. (46)–(47)`): complex PT-invariant
kink solution with PT-eigenvalue `-1`, `w(t) = A [tanh(β t) ± i sech(β t)]`, solving `Eq. (33)`
when `A^2 = 1`, `s^2 = 1`, and `a = β^2`. -/
theorem isComplexQuarterAngleSol_sol5_hyp {a A s β : ℝ} (hA : A ^ 2 = 1) (hs : s ^ 2 = 1)
    (ha : a = β ^ 2) :
    IsComplexQuarterAngleSol a (fun t ↦
      (A : ℂ) * ((Real.tanh (β * t) : ℂ) + (s : ℂ) * Complex.I * sechC (β * t))) := by
  have hAc : (A : ℂ) ^ 2 = 1 := by exact_mod_cast hA
  have hsc_pow : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  refine isComplexQuarterAngleSol_const_mul hAc ?_
  have heq :
      (fun t : ℝ ↦ (Real.tanh (β * t) : ℂ) + (s : ℂ) * Complex.I * sechC ((β : ℂ) * (t : ℂ))) =
      (fun t : ℝ ↦ (Real.tanh (β * t) : ℂ) + (s : ℂ) * Complex.I * (sechR (β * t) : ℂ)) := by
    ext t; rw [sechC_mul_ofReal]
  rw [heq]
  refine complexQuarterAngleSol_of_re_im
    (hasDerivAt_tanh_mul β) (hasDerivAt_tanh_deriv β)
    (hasDerivAt_sechR_mul β) (hasDerivAt_sechR_deriv β) (fun t ↦ ?_)
  dsimp only
  have hts0 : (Real.tanh (β * t) : ℂ) ^ 2 + (sechR (β * t) : ℂ) ^ 2 = 1 := by
    exact_mod_cast tanh_sq_add_sechR_sq (β * t)
  have haC : (a : ℂ) = (β : ℂ) ^ 2 := by exact_mod_cast ha
  rw [haC]
  push_cast only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  generalize (Real.tanh (β * t) : ℂ) = th at hts0 ⊢
  generalize (sechR (β * t) : ℂ) = sh at hts0 ⊢
  generalize (β : ℂ) = b
  generalize (s : ℂ) = sc at hsc_pow ⊢
  set z := th + sc * Complex.I * sh
  have hz_first : b * sh ^ 2 + sc * Complex.I * (-b * th * sh) =
      -sc * Complex.I * b * sh * z := by
    calc b * sh ^ 2 + sc * Complex.I * (-b * th * sh)
        = -sc * Complex.I * b * sh * (th + sc * Complex.I * sh) +
            (sc ^ 2 * Complex.I ^ 2 + 1) * (b * sh ^ 2) := by ring
      _ = -sc * Complex.I * b * sh * z := by rw [hsc_pow, hi2]; dsimp [z]; ring
  have hz_second : -2 * b ^ 2 * th * sh ^ 2 + sc * Complex.I * (-b ^ 2 * sh * (sh ^ 2 - th ^ 2)) =
      b ^ 2 * (sc * Complex.I * th * sh - sh ^ 2) * z := by
    calc -2 * b ^ 2 * th * sh ^ 2 + sc * Complex.I * (-b ^ 2 * sh * (sh ^ 2 - th ^ 2))
        = b ^ 2 * (sc * Complex.I * th * sh - sh ^ 2) * (th + sc * Complex.I * sh) -
            (sc ^ 2 * Complex.I ^ 2 + 1) * (b ^ 2 * th * sh ^ 2) := by ring
      _ = b ^ 2 * (sc * Complex.I * th * sh - sh ^ 2) * z := by rw [hsc_pow, hi2]; dsimp [z]; ring
  have hz2 : z ^ 2 = th ^ 2 - sh ^ 2 + 2 * sc * Complex.I * th * sh := by
    calc z ^ 2 = th ^ 2 + sc ^ 2 * Complex.I ^ 2 * sh ^ 2 + 2 * sc * Complex.I * th * sh := by
            dsimp [z]; ring
      _ = th ^ 2 - sh ^ 2 + 2 * sc * Complex.I * th * sh := by rw [hsc_pow, hi2]; ring
  have hterm2 : (-sc * Complex.I * sh * z) ^ 2 = -sh ^ 2 * z ^ 2 := by
    calc (-sc * Complex.I * sh * z) ^ 2 = sc ^ 2 * Complex.I ^ 2 * sh ^ 2 * z ^ 2 := by ring
      _ = -sh ^ 2 * z ^ 2 := by rw [hsc_pow, hi2]; ring
  have hcross : (sc * Complex.I * th * sh) ^ 2 = -th ^ 2 * sh ^ 2 := by
    calc (sc * Complex.I * th * sh) ^ 2 = sc ^ 2 * Complex.I ^ 2 * th ^ 2 * sh ^ 2 := by ring
      _ = -th ^ 2 * sh ^ 2 := by rw [hsc_pow, hi2]; ring
  have hpoly : (1 + z ^ 2) * (sc * Complex.I * th * sh - sh ^ 2) -
      2 * (-sc * Complex.I * sh * z) ^ 2 = -(1 - z ^ 2) := by
    rw [hterm2, hz2]
    calc (1 + (th ^ 2 - sh ^ 2 + 2 * sc * Complex.I * th * sh)) *
            (sc * Complex.I * th * sh - sh ^ 2) -
          2 * (-sh ^ 2 * (th ^ 2 - sh ^ 2 + 2 * sc * Complex.I * th * sh))
        = 2 * (sc * Complex.I * th * sh) ^ 2 +
            (1 + th ^ 2 + sh ^ 2) * (sc * Complex.I * th * sh) -
            sh ^ 2 * (1 + th ^ 2 - sh ^ 2) + 2 * sh ^ 2 * (th ^ 2 - sh ^ 2) := by ring
      _ = -2 * th ^ 2 * sh ^ 2 +
            (1 + th ^ 2 + sh ^ 2) * (sc * Complex.I * th * sh) -
            sh ^ 2 * (1 + th ^ 2 - sh ^ 2) + 2 * sh ^ 2 * (th ^ 2 - sh ^ 2) := by rw [hcross]; ring
      _ = -(1 - (th ^ 2 - sh ^ 2 + 2 * sc * Complex.I * th * sh)) := by
            linear_combination -(1 + sh ^ 2 - sc * Complex.I * th * sh) * hts0
  rw [hz_first, hz_second]
  linear_combination (b ^ 2 * z) * hpoly

end Papers.arxiv_2512_12169
