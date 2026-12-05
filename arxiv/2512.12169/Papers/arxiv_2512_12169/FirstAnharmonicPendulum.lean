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

public import Papers.arxiv_2512_12169.Equations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Periodic and Hyperbolic Solutions in the First Anharmonic Approximation

Formalizes Section III (`Eqs. (1.1)–(1.51)`) of Avinash Khare and Avadh Saxena,
*Some Novel Aspects of the Plane Pendulum in Classical Mechanics* (`arXiv:2512.12169v1`),
covering the harmonic approximation (`Eqs. (1.1)–(1.2)`) and twelve exact periodic and hyperbolic
solutions of the focusing cubic Duffing equation `θ_{tt} = -a θ + b θ^3` (`Eq. (1.5)`) together
with their plane pendulum specialization `b = a / 6` (`Eq. (1.3)`), amplitude-period relations,
asymptotic limits, two-kink superposition identities, and counterexamples with sharp repairs for
discrepancies in Section III.

## Main declarations

* `harmonicPendulumSol` — harmonic pendulum solution `A sin(√a t)` (`Eqs. (1.1)–(1.2)`)
* `solutionI` — Jacobi `sn` periodic kink solution (`Eqs. (1.5a)–(1.8a)`)
* `solutionII` — hyperbolic `tanh` kink solution (`Eqs. (1.9)–(1.10)`)
* `solutionIII`, `solutionIII_pendulum_amplitude` — complex PT-invariant `sn + i cn` kink
  (`Eqs. (1.11)–(1.14)`)
* `solutionIV`, `solutionIV_pendulum_amplitude` — complex PT-invariant `sn + i dn` kink
  (`Eqs. (1.15)–(1.18)`)
* `solutionV` — complex hyperbolic `tanh + i sech` kink (`Eqs. (1.19)–(1.20)`)
* `solutionVI`, `jacCn_mul_jacDn_div_one_add_mul_jacCn_sq`, `solutionVI_two_kink`,
  `solutionVI_no_real_shift`, `solutionVI_two_kink_coeff` — rational `dn cn / (1 + B cn^2)`
  solution, addition identity, and two-kink representation (`Eqs. (1.21)–(1.26)`)
* `solutionVII` — real `sn / (1 + dn)` periodic pulse (`Eqs. (1.28)–(1.31)`)
* `solutionVIII` — real `cn / (D + dn)` periodic pulse (`Eqs. (1.32)–(1.35)`)
* `solutionIX` — complex PT-invariant `(cn + i sn) / (D + dn)` pulse (`Eqs. (1.36)–(1.39)`)
* `solutionX` — complex PT-invariant `(sn + i cn) / (D + dn)` kink (`Eqs. (1.40)–(1.43)`)
* `solutionXI` — real mixed-parity `(A sn + B cn) / (D + dn)` solution (`Eqs. (1.44)–(1.47)`)
* `solutionXII` — complex PT-invariant `(A √n sn + i B dn) / (D + cn)` solution
  (`Eqs. (1.48)–(1.51)`)

## Source correspondence

Compiled source `pendulum4.tex` (`arXiv:2512.12169v1`), Section III
(`Eqs. (1.1)–(1.51)`).

## Formalization Notes

Discrepancies in the source equations (`Eq. (1.24)` `48m` vs `48√n`, `Eq. (1.26)` `|b|` vs `√b`
and non-real shift `Δ` for `0 < n < 1`, `Eqs. (1.29)–(1.31)` and `(1.33)–(1.35)` missing `n` in
`2 b A^2 = n β^2`, `Eqs. (1.36)–(1.39)` defocusing signs copied from Appendix B, and
`Eqs. (1.41)–(1.42)` extra `n`) are documented in `README.md#formalization-notes` and proved
alongside explicit counterexamples below.
-/

public section

namespace Papers.arxiv_2512_12169

open Real Filter Set
open scoped Topology

/-! ### Private calculus, algebraic, periodicity, and amplitude helpers -/

private theorem hasDerivAt_mul_const_left (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private theorem hasDerivAt_jacSn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacSn (β * s) n) (β * jacCn (β * t) n * jacDn (β * t) n) t := by
  convert (hasDerivAt_jacSn hn0 hn1 (β * t)).comp t (hasDerivAt_mul_const_left β t) using 1 <;>
    [rfl; ring]

private theorem hasDerivAt_jacCn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacCn (β * s) n) (-β * jacSn (β * t) n * jacDn (β * t) n) t := by
  convert (hasDerivAt_jacCn hn0 hn1 (β * t)).comp t (hasDerivAt_mul_const_left β t) using 1 <;>
    [rfl; ring]

private theorem hasDerivAt_jacDn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacDn (β * s) n) (-n * β * jacSn (β * t) n * jacCn (β * t) n) t := by
  convert (hasDerivAt_jacDn hn0 hn1 (β * t)).comp t (hasDerivAt_mul_const_left β t) using 1 <;>
    [rfl; ring]

private theorem hasSecondDerivAt_jacSn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacSn (β * s) n) (β * jacCn (β * t) n * jacDn (β * t) n) t ∧
      HasDerivAt (fun s ↦ β * jacCn (β * s) n * jacDn (β * s) n)
        (β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)) t := by
  refine ⟨hasDerivAt_jacSn_scaled hn0 hn1 β t, ?_⟩
  convert ((hasDerivAt_jacCn_scaled hn0 hn1 β t).const_mul β).mul
    (hasDerivAt_jacDn_scaled hn0 hn1 β t) using 1
  have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
    linarith [jacSn_sq_add_jacCn_sq (β * t) n]
  linear_combination (β ^ 2 * jacSn (β * t) n) * jacDn_sq hn0 hn1.le (β * t) +
    (β ^ 2 * n * jacSn (β * t) n) * hcn2

private theorem hasSecondDerivAt_jacCn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacCn (β * s) n) (-β * jacSn (β * t) n * jacDn (β * t) n) t ∧
      HasDerivAt (fun s ↦ -β * jacSn (β * s) n * jacDn (β * s) n)
        (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)) t := by
  refine ⟨hasDerivAt_jacCn_scaled hn0 hn1 β t, ?_⟩
  convert ((hasDerivAt_jacSn_scaled hn0 hn1 β t).const_mul (-β)).mul
    (hasDerivAt_jacDn_scaled hn0 hn1 β t) using 1
  have hsn2 : jacSn (β * t) n ^ 2 = 1 - jacCn (β * t) n ^ 2 := by
    linarith [jacSn_sq_add_jacCn_sq (β * t) n]
  linear_combination (β ^ 2 * jacCn (β * t) n) * jacDn_sq hn0 hn1.le (β * t) +
    (-2 * β ^ 2 * n * jacCn (β * t) n) * hsn2

private theorem hasSecondDerivAt_jacDn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacDn (β * s) n) (-n * β * jacSn (β * t) n * jacCn (β * t) n) t ∧
      HasDerivAt (fun s ↦ -n * β * jacSn (β * s) n * jacCn (β * s) n)
        (β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3)) t := by
  refine ⟨hasDerivAt_jacDn_scaled hn0 hn1 β t, ?_⟩
  convert ((hasDerivAt_jacSn_scaled hn0 hn1 β t).const_mul (-n * β)).mul
    (hasDerivAt_jacCn_scaled hn0 hn1 β t) using 1
  have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
    linarith [jacSn_sq_add_jacCn_sq (β * t) n]
  linear_combination (-2 * β ^ 2 * jacDn (β * t) n) * jacDn_sq hn0 hn1.le (β * t) +
    (β ^ 2 * n * jacDn (β * t) n) * hcn2

private theorem hasDerivAt_sechR_scaled (β t : ℝ) :
    HasDerivAt (fun s ↦ sechR (β * s)) (-β * Real.tanh (β * t) * sechR (β * t)) t := by
  convert (hasDerivAt_sechR (β * t)).comp t (hasDerivAt_mul_const_left β t) using 1 <;> [rfl; ring]

private theorem hasSecondDerivAt_tanh_scaled (β t : ℝ) :
    HasDerivAt (fun s ↦ Real.tanh (β * s)) (β * sechR (β * t) ^ 2) t ∧
      HasDerivAt (fun s ↦ β * sechR (β * s) ^ 2)
        (-2 * β ^ 2 * Real.tanh (β * t) * sechR (β * t) ^ 2) t := by
  have h1 : HasDerivAt (fun s ↦ Real.tanh (β * s)) (β * sechR (β * t) ^ 2) t := by
    convert (Real.hasDerivAt_tanh (β * t)).comp t (hasDerivAt_mul_const_left β t) using 1 <;>
      [rfl; (simp only [sechR_apply, inv_pow]; ring)]
  exact ⟨h1, by convert ((hasDerivAt_sechR_scaled β t).pow 2).const_mul β using 1; ring⟩

private theorem hasSecondDerivAt_sechR_scaled (β t : ℝ) :
    HasDerivAt (fun s ↦ sechR (β * s)) (-β * Real.tanh (β * t) * sechR (β * t)) t ∧
      HasDerivAt (fun s ↦ -β * Real.tanh (β * s) * sechR (β * s))
        (β ^ 2 * (sechR (β * t) - 2 * sechR (β * t) ^ 3)) t := by
  refine ⟨hasDerivAt_sechR_scaled β t, ?_⟩
  convert ((hasSecondDerivAt_tanh_scaled β t).1.const_mul (-β)).mul
    (hasDerivAt_sechR_scaled β t) using 1
  have ht2 : Real.tanh (β * t) ^ 2 = 1 - sechR (β * t) ^ 2 := by
    linarith [tanh_sq_add_sechR_sq (β * t)]
  linear_combination (-β ^ 2 * sechR (β * t)) * ht2

private theorem hasDerivAt_div_field {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (P P' P'' Q Q' Q'' : ℝ → 𝕜) {t : ℝ}
    (hP1 : HasDerivAt P (P' t) t) (hP2 : HasDerivAt P' (P'' t) t)
    (hQ1 : HasDerivAt Q (Q' t) t) (hQ2 : HasDerivAt Q' (Q'' t) t)
    (hQ0 : Q t ≠ 0) :
    HasDerivAt (fun s ↦ P s / Q s) ((P' t * Q t - P t * Q' t) / Q t ^ 2) t ∧
      HasDerivAt (fun s ↦ (P' s * Q s - P s * Q' s) / Q s ^ 2)
        (((P'' t * Q t - P t * Q'' t) * Q t - 2 * (P' t * Q t - P t * Q' t) * Q' t) /
          Q t ^ 3) t := by
  refine ⟨hP1.div hQ1 hQ0, ?_⟩
  have hnum : HasDerivAt (fun s ↦ P' s * Q s - P s * Q' s)
      ((P'' t * Q t + P' t * Q' t) - (P' t * Q' t + P t * Q'' t)) t :=
    (hP2.mul hQ1).sub (hP1.mul hQ2)
  have hden : HasDerivAt (fun s ↦ Q s ^ 2) (2 * Q t * Q' t) t := by
    convert hQ1.mul hQ1 using 1
    · funext s; exact sq (Q s)
    · ring
  convert hnum.div hden (pow_ne_zero 2 hQ0) using 1
  field_simp [hQ0]; ring

private theorem hasSecondDerivOn_div (P P' P'' Q Q' Q'' rhs : ℝ → ℝ)
    (hP : ∀ t, HasDerivAt P (P' t) t ∧ HasDerivAt P' (P'' t) t)
    (hQ : ∀ t, HasDerivAt Q (Q' t) t ∧ HasDerivAt Q' (Q'' t) t)
    (hQ0 : ∀ t, Q t ≠ 0)
    (hid : ∀ t, (P'' t * Q t - P t * Q'' t) * Q t - 2 * (P' t * Q t - P t * Q' t) * Q' t =
      rhs t * Q t ^ 3) :
    HasSecondDerivOn (fun t ↦ P t / Q t) rhs univ := by
  refine ⟨fun t ↦ (P' t * Q t - P t * Q' t) / Q t ^ 2, fun t _ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasDerivAt_div_field P P' P'' Q Q' Q''
    (hP t).1 (hP t).2 (hQ t).1 (hQ t).2 (hQ0 t)
  refine ⟨h1, ?_⟩
  convert h2 using 1
  rw [hid t, mul_div_cancel_right₀ _ (pow_ne_zero 3 (hQ0 t))]

private theorem hasComplexSecondDerivOn_lin_comb (c₁ c₂ : ℂ)
    (f f' f'' g g' g'' : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t)
    (hid : ∀ t, 2 * (c₁ * (f'' t : ℂ) + Complex.I * c₂ * (g'' t : ℂ)) =
      -2 * (a : ℂ) * (c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)) +
        2 * (b : ℂ) * (c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)) ^ 3) :
    HasComplexSecondDerivOn (fun t ↦ c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ))
      (fun t ↦ -(a : ℂ) * (c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)) +
        (b : ℂ) * (c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)) ^ 3) univ := by
  refine ⟨fun t ↦ c₁ * (f' t : ℂ) + Complex.I * c₂ * (g' t : ℂ), fun t _ ↦ ?_⟩
  obtain ⟨hf1, hf2⟩ := hf t
  obtain ⟨hg1, hg2⟩ := hg t
  refine ⟨(hf1.ofReal_comp.const_mul c₁).add (hg1.ofReal_comp.const_mul (Complex.I * c₂)), ?_⟩
  convert (hf2.ofReal_comp.const_mul c₁).add (hg2.ofReal_comp.const_mul (Complex.I * c₂)) using 1
  linear_combination -(1 / 2 : ℂ) * hid t

private theorem hasFieldSecondDerivOn_rat_lin_comb {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [CharZero 𝕜] (c₁ c₂ : 𝕜) (f f' f'' g g' g'' h h' h'' : ℝ → ℝ)
    (D a b : ℝ) (f_sol : ℝ → 𝕜)
    (hsol : ∀ t, f_sol t = (c₁ * algebraMap ℝ 𝕜 (f t) + c₂ * algebraMap ℝ 𝕜 (g t)) /
      (algebraMap ℝ 𝕜 D + algebraMap ℝ 𝕜 (h t)))
    (hf : ∀ t, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t)
    (hh : ∀ t, HasDerivAt h (h' t) t ∧ HasDerivAt h' (h'' t) t)
    (hQ0 : ∀ t, D + h t ≠ 0)
    (hid : ∀ t,
      let P : 𝕜 := c₁ * algebraMap ℝ 𝕜 (f t) + c₂ * algebraMap ℝ 𝕜 (g t)
      let P' : 𝕜 := c₁ * algebraMap ℝ 𝕜 (f' t) + c₂ * algebraMap ℝ 𝕜 (g' t)
      let P'' : 𝕜 := c₁ * algebraMap ℝ 𝕜 (f'' t) + c₂ * algebraMap ℝ 𝕜 (g'' t)
      let Q : 𝕜 := algebraMap ℝ 𝕜 D + algebraMap ℝ 𝕜 (h t)
      let Q' : 𝕜 := algebraMap ℝ 𝕜 (h' t)
      let Q'' : 𝕜 := algebraMap ℝ 𝕜 (h'' t)
      2 * ((P'' * Q - P * Q'') * Q - 2 * (P' * Q - P * Q') * Q') =
        -2 * algebraMap ℝ 𝕜 a * P * Q ^ 2 + 2 * algebraMap ℝ 𝕜 b * P ^ 3) :
    ∃ u' : ℝ → 𝕜, ∀ t ∈ (univ : Set ℝ), HasDerivAt f_sol (u' t) t ∧
      HasDerivAt u' (-(algebraMap ℝ 𝕜 a) * f_sol t + algebraMap ℝ 𝕜 b * f_sol t ^ 3) t := by
  let P : ℝ → 𝕜 := fun t ↦ c₁ * algebraMap ℝ 𝕜 (f t) + c₂ * algebraMap ℝ 𝕜 (g t)
  let P' : ℝ → 𝕜 := fun t ↦ c₁ * algebraMap ℝ 𝕜 (f' t) + c₂ * algebraMap ℝ 𝕜 (g' t)
  let P'' : ℝ → 𝕜 := fun t ↦ c₁ * algebraMap ℝ 𝕜 (f'' t) + c₂ * algebraMap ℝ 𝕜 (g'' t)
  let Q : ℝ → 𝕜 := fun t ↦ algebraMap ℝ 𝕜 D + algebraMap ℝ 𝕜 (h t)
  let Q' : ℝ → 𝕜 := fun t ↦ algebraMap ℝ 𝕜 (h' t)
  let Q'' : ℝ → 𝕜 := fun t ↦ algebraMap ℝ 𝕜 (h'' t)
  let φ : ℝ →L[ℝ] 𝕜 := (Algebra.linearMap ℝ 𝕜).toContinuousLinearMap
  have hmap : ∀ {u : ℝ → ℝ} {u' : ℝ} {s : ℝ}, HasDerivAt u u' s →
      HasDerivAt (fun x ↦ algebraMap ℝ 𝕜 (u x)) (algebraMap ℝ 𝕜 u') s := fun hu ↦ by
    convert φ.hasFDerivAt.comp_hasDerivAt _ hu using 1 <;> rfl
  refine ⟨fun t ↦ (P' t * Q t - P t * Q' t) / Q t ^ 2, fun t _ ↦ ?_⟩
  have hQt : Q t ≠ 0 := by
    dsimp [Q]; rw [← map_add]; exact (map_ne_zero (algebraMap ℝ 𝕜)).mpr (hQ0 t)
  obtain ⟨hd1, hd2⟩ := hasDerivAt_div_field P P' P'' Q Q' Q''
    ((hmap (hf t).1 |>.const_mul c₁).add (hmap (hg t).1 |>.const_mul c₂))
    ((hmap (hf t).2 |>.const_mul c₁).add (hmap (hg t).2 |>.const_mul c₂))
    ((hmap (hh t).1).const_add (algebraMap ℝ 𝕜 D)) (hmap (hh t).2) hQt
  refine ⟨by convert hd1 using 1; ext s; exact hsol s, ?_⟩
  convert hd2 using 1
  rw [hsol t]
  change -(algebraMap ℝ 𝕜 a) * (P t / Q t) + algebraMap ℝ 𝕜 b * (P t / Q t) ^ 3 = _
  have hrhs : -(algebraMap ℝ 𝕜 a) * (P t / Q t) + algebraMap ℝ 𝕜 b * (P t / Q t) ^ 3 =
      (-(algebraMap ℝ 𝕜 a) * P t * Q t ^ 2 + algebraMap ℝ 𝕜 b * P t ^ 3) / Q t ^ 3 := by
    field_simp [hQt]
  rw [hrhs]
  apply congrArg (· / Q t ^ 3)
  have hidt := hid t; dsimp only [P, P', P'', Q, Q', Q''] at hidt ⊢
  linear_combination -(1 / 2 : 𝕜) * hidt

private theorem complex_two_mul_lin_comb_cube (b A B X Y : ℂ) :
    2 * b * (A * X + Complex.I * B * Y) ^ 3 =
      (2 * b * A ^ 2) * (A * X ^ 3 + 3 * Complex.I * B * X ^ 2 * Y) -
        (2 * b * B ^ 2) * (3 * A * X * Y ^ 2 + Complex.I * B * Y ^ 3) := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  ring_nf; rw [Complex.I_sq, hI3]; ring

private theorem complex_two_mul_b_sqrt_mul_sq {n b : ℝ} (hn0 : 0 ≤ n) (z : ℂ) :
    2 * (b : ℂ) * ((√n : ℂ) * z) ^ 2 = (n : ℂ) * (2 * (b : ℂ) * z ^ 2) := by
  have h : (√n : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt hn0
  linear_combination (2 * (b : ℂ) * z ^ 2) * h

private theorem rat_sn_cn_dn_alg {R : Type*} [CommRing R] {c₁ c₂ D β n S C Dn : R}
    (hsc : S ^ 2 + C ^ 2 = 1) (hdn : Dn ^ 2 = 1 - n * S ^ 2) :
    let P := c₁ * S + c₂ * C
    let P₁ := c₁ * (β * C * Dn) + c₂ * (-β * S * Dn)
    let P₂ := c₁ * (β ^ 2 * (-(1 + n) * S + 2 * n * S ^ 3)) +
      c₂ * (β ^ 2 * ((2 * n - 1) * C - 2 * n * C ^ 3))
    let Q := D + Dn
    let D₁ := -n * β * S * C
    let D₂ := β ^ 2 * ((2 - n) * Dn - 2 * Dn ^ 3)
    2 * ((P₂ * Q - P * D₂) * Q - 2 * (P₁ * Q - P * D₁) * D₁) =
      -(2 - n) * β ^ 2 * P * Q ^ 2 +
        n * (D ^ 2 - 1 + n) * β ^ 2 * (c₁ * S ^ 3 + 3 * c₂ * S ^ 2 * C) +
        n * (1 - D ^ 2) * β ^ 2 * (3 * c₁ * S * C ^ 2 + c₂ * C ^ 3) := by
  have hC2 : S ^ 2 + C ^ 2 - 1 = 0 := by linear_combination hsc
  have hDn2 : Dn ^ 2 - (1 - n * S ^ 2) = 0 := by linear_combination hdn
  linear_combination
    (-3 * C * D ^ 2 * β ^ 2 * c₂ * n - 8 * C * D * Dn * β ^ 2 * c₂ * n -
      4 * C * Dn ^ 2 * β ^ 2 * c₂ * n + 4 * C * S ^ 2 * β ^ 2 * c₂ * n ^ 2 -
      C * β ^ 2 * c₂ * n + 3 * D ^ 2 * S * β ^ 2 * c₁ * n +
      4 * D * Dn * S * β ^ 2 * c₁ * n + 4 * Dn ^ 2 * S * β ^ 2 * c₁ * n +
      4 * S ^ 3 * β ^ 2 * c₁ * n ^ 2 - 3 * S * β ^ 2 * c₁ * n) * hC2 +
    (4 * C * D * Dn * β ^ 2 * c₂ + 4 * C * Dn ^ 2 * β ^ 2 * c₂ -
      4 * C * S ^ 2 * β ^ 2 * c₂ * n + C * β ^ 2 * c₂ * n +
      4 * D * Dn * S * β ^ 2 * c₁ + 4 * Dn ^ 2 * S * β ^ 2 * c₁ -
      4 * S ^ 3 * β ^ 2 * c₁ * n + 3 * S * β ^ 2 * c₁ * n) * hDn2

private theorem rat_sn_dn_cn_alg {R : Type*} [CommRing R] {c₁ c₂ D β n S C Dn : R}
    (hsc : S ^ 2 + C ^ 2 = 1) (hdn : Dn ^ 2 = 1 - n * S ^ 2) :
    let P := c₁ * S + c₂ * Dn
    let P₁ := c₁ * (β * C * Dn) + c₂ * (-n * β * S * C)
    let P₂ := c₁ * (β ^ 2 * (-(1 + n) * S + 2 * n * S ^ 3)) +
      c₂ * (β ^ 2 * ((2 - n) * Dn - 2 * Dn ^ 3))
    let Q := D + C
    let C₁ := -β * S * Dn
    let C₂ := β ^ 2 * ((2 * n - 1) * C - 2 * n * C ^ 3)
    2 * ((P₂ * Q - P * C₂) * Q - 2 * (P₁ * Q - P * C₁) * C₁) =
      -(2 * n - 1) * β ^ 2 * P * Q ^ 2 +
        (1 - n + n * D ^ 2) * β ^ 2 * (c₁ * S ^ 3 + 3 * c₂ * S ^ 2 * Dn) +
        (1 - D ^ 2) * β ^ 2 * (3 * c₁ * S * Dn ^ 2 + c₂ * Dn ^ 3) := by
  have hDn2 : Dn ^ 2 - (1 - n * S ^ 2) = 0 := by linear_combination hdn
  have hS2 : S ^ 2 + C ^ 2 - 1 = 0 := by linear_combination hsc
  linear_combination
    (-4 * C ^ 2 * Dn * β ^ 2 * c₂ + 4 * C ^ 2 * S * β ^ 2 * c₁ -
      8 * C * D * Dn * β ^ 2 * c₂ + 4 * C * D * S * β ^ 2 * c₁ -
      3 * D ^ 2 * Dn * β ^ 2 * c₂ + 3 * D ^ 2 * S * β ^ 2 * c₁ +
      4 * Dn * S ^ 2 * β ^ 2 * c₂ - Dn * β ^ 2 * c₂ +
      4 * S ^ 3 * β ^ 2 * c₁ - 3 * S * β ^ 2 * c₁) * hDn2 +
    (4 * C ^ 2 * Dn * β ^ 2 * c₂ * n + 4 * C ^ 2 * S * β ^ 2 * c₁ * n +
      4 * C * D * Dn * β ^ 2 * c₂ * n + 4 * C * D * S * β ^ 2 * c₁ * n -
      4 * Dn * S ^ 2 * β ^ 2 * c₂ * n + Dn * β ^ 2 * c₂ -
      4 * S ^ 3 * β ^ 2 * c₁ * n + 3 * S * β ^ 2 * c₁) * hS2

private theorem rat_dn_cn_alg {R : Type*} [CommRing R] {A rn β S C Dn : R}
    (hsc : S ^ 2 + C ^ 2 = 1) (hdn : Dn ^ 2 = 1 - rn ^ 2 * S ^ 2) :
    let n := rn ^ 2
    let C₁ := -β * S * Dn
    let C₂ := β ^ 2 * ((2 * n - 1) * C - 2 * n * C ^ 3)
    let D₁ := -n * β * S * C
    let D₂ := β ^ 2 * ((2 - n) * Dn - 2 * Dn ^ 3)
    let P := A * Dn * C
    let P₁ := A * (D₁ * C + Dn * C₁)
    let P₂ := A * (D₂ * C + 2 * D₁ * C₁ + Dn * C₂)
    let Q := (1 - rn) + rn * C ^ 2
    let Q₁ := 2 * rn * C * C₁
    let Q₂ := 2 * rn * (C₁ ^ 2 + C * C₂)
    (P₂ * Q - P * Q₂) * Q - 2 * (P₁ * Q - P * Q₁) * Q₁ =
      -(1 + n + 6 * rn) * β ^ 2 * P * Q ^ 2 + 8 * rn * β ^ 2 * A * (Dn * C) ^ 3 := by
  have hDn2 : Dn ^ 2 - (1 - rn ^ 2 * S ^ 2) = 0 := by linear_combination hdn
  have hS2 : S ^ 2 + C ^ 2 - 1 = 0 := by linear_combination hsc
  linear_combination
    (-2 * A * C ^ 5 * Dn * β ^ 2 * rn ^ 2 + 2 * A * C ^ 3 * Dn * S ^ 2 * β ^ 2 * rn ^ 2 -
      12 * A * C ^ 3 * Dn * β ^ 2 * rn + 4 * A * C ^ 3 * Dn * β ^ 2 * rn ^ 2 -
      6 * A * C * Dn * S ^ 2 * β ^ 2 * rn + 6 * A * C * Dn * S ^ 2 * β ^ 2 * rn ^ 2 -
      2 * A * C * Dn * β ^ 2 + 4 * A * C * Dn * β ^ 2 * rn -
      2 * A * C * Dn * β ^ 2 * rn ^ 2) * hDn2 +
    (2 * A * C ^ 5 * Dn * β ^ 2 * rn ^ 4 - 2 * A * C ^ 3 * Dn * S ^ 2 * β ^ 2 * rn ^ 4 +
      2 * A * C ^ 3 * Dn * β ^ 2 * rn ^ 2 + 6 * A * C ^ 3 * Dn * β ^ 2 * rn ^ 3 +
      6 * A * C * Dn * S ^ 2 * β ^ 2 * rn ^ 3 - 6 * A * C * Dn * S ^ 2 * β ^ 2 * rn ^ 4 -
      6 * A * C * Dn * β ^ 2 * rn + 10 * A * C * Dn * β ^ 2 * rn ^ 2 -
      2 * A * C * Dn * β ^ 2 * rn ^ 3 - 2 * A * C * Dn * β ^ 2 * rn ^ 4) * hS2

private theorem add_jacDn_ne_zero {D n u : ℝ} (hD0 : 0 < D) (hn0 : 0 ≤ n) (hn1 : n < 1) :
    D + jacDn u n ≠ 0 := by linarith [jacDn_pos hn0 hn1 u]

private theorem add_jacCn_ne_zero {D u n : ℝ} (hD : 1 < D) : D + jacCn u n ≠ 0 := by
  have h1 : jacCn u n ^ 2 ≤ 1 := by
    have := sq_nonneg (jacSn u n); linarith [jacSn_sq_add_jacCn_sq u n]
  nlinarith

private theorem one_add_B_jacCn_sq_ne_zero {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (u : ℝ) :
    1 + (√n / (1 - √n)) * jacCn u n ^ 2 ≠ 0 := by
  have hr0 : 0 < √n := Real.sqrt_pos.mpr hn0
  have hr1 : √n < 1 := Real.sqrt_lt' one_pos |>.mpr (by norm_num; exact hn1)
  have hB : 0 < √n / (1 - √n) := div_pos hr0 (sub_pos.mpr hr1)
  have := sq_nonneg (jacCn u n); positivity

private theorem rat_sn_cn_dn_ode {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [CharZero 𝕜] (c₁ c₂ : 𝕜) {D β n a b : ℝ} (f_sol : ℝ → 𝕜)
    (hsol : ∀ t, f_sol t = (c₁ * algebraMap ℝ 𝕜 (jacSn (β * t) n) +
      c₂ * algebraMap ℝ 𝕜 (jacCn (β * t) n)) /
      (algebraMap ℝ 𝕜 D + algebraMap ℝ 𝕜 (jacDn (β * t) n)))
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hD0 : 0 < D)
    (hc1 : 2 * algebraMap ℝ 𝕜 b * c₁ ^ 2 =
      algebraMap ℝ 𝕜 n * (algebraMap ℝ 𝕜 D ^ 2 - 1 + algebraMap ℝ 𝕜 n) * algebraMap ℝ 𝕜 β ^ 2)
    (hc2 : 2 * algebraMap ℝ 𝕜 b * c₂ ^ 2 =
      algebraMap ℝ 𝕜 n * (1 - algebraMap ℝ 𝕜 D ^ 2) * algebraMap ℝ 𝕜 β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    ∃ u' : ℝ → 𝕜, ∀ t ∈ (univ : Set ℝ), HasDerivAt f_sol (u' t) t ∧
      HasDerivAt u' (-(algebraMap ℝ 𝕜 a) * f_sol t + algebraMap ℝ 𝕜 b * f_sol t ^ 3) t := by
  refine hasFieldSecondDerivOn_rat_lin_comb c₁ c₂
    (fun t ↦ jacSn (β * t) n) (fun t ↦ β * jacCn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3))
    (fun t ↦ jacCn (β * t) n) (fun t ↦ -β * jacSn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3))
    (fun t ↦ jacDn (β * t) n) (fun t ↦ -n * β * jacSn (β * t) n * jacCn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3)) D a b f_sol hsol
    (hasSecondDerivAt_jacSn_scaled hn0 hn1 β) (hasSecondDerivAt_jacCn_scaled hn0 hn1 β)
    (hasSecondDerivAt_jacDn_scaled hn0 hn1 β) (fun _ ↦ add_jacDn_ne_zero hD0 hn0 hn1) fun t ↦ ?_
  have hsc : algebraMap ℝ 𝕜 (jacSn (β * t) n) ^ 2 + algebraMap ℝ 𝕜 (jacCn (β * t) n) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, jacSn_sq_add_jacCn_sq, map_one]
  have hdn2 : algebraMap ℝ 𝕜 (jacDn (β * t) n) ^ 2 =
      1 - algebraMap ℝ 𝕜 n * algebraMap ℝ 𝕜 (jacSn (β * t) n) ^ 2 := by
    rw [← map_pow, jacDn_sq hn0 hn1.le (β * t), map_sub, map_one, map_mul, map_pow]
  have h2a : 2 * algebraMap ℝ 𝕜 a = (2 - algebraMap ℝ 𝕜 n) * algebraMap ℝ 𝕜 β ^ 2 := by
    have h : 2 * a = (2 - n) * β ^ 2 := by linarith
    simpa [map_mul, map_sub, map_pow, map_ofNat] using congrArg (algebraMap ℝ 𝕜) h
  have halg := rat_sn_cn_dn_alg (c₁ := c₁) (c₂ := c₂) (D := algebraMap ℝ 𝕜 D)
    (β := algebraMap ℝ 𝕜 β) (n := algebraMap ℝ 𝕜 n) hsc hdn2
  dsimp only at halg ⊢
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_one] at halg ⊢
  set S := algebraMap ℝ 𝕜 (jacSn (β * t) n)
  set C := algebraMap ℝ 𝕜 (jacCn (β * t) n)
  set Q := algebraMap ℝ 𝕜 D + algebraMap ℝ 𝕜 (jacDn (β * t) n)
  linear_combination halg + ((c₁ * S + c₂ * C) * Q ^ 2) * h2a -
    (c₁ * S ^ 3 + 3 * c₂ * S ^ 2 * C) * hc1 - (3 * c₁ * S * C ^ 2 + c₂ * C ^ 3) * hc2

private theorem rat_sn_cn_dn_secondDeriv_val {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] (c₁ c₂ : 𝕜) (D β n : ℝ) (hn0 : 0 ≤ n) (hn1 : n < 1) (hD0 : 0 < D)
    (f rhs : ℝ → 𝕜)
    (hf : ∀ t, f t = (c₁ * algebraMap ℝ 𝕜 (jacSn (β * t) n) +
        c₂ * algebraMap ℝ 𝕜 (jacCn (β * t) n)) /
      (algebraMap ℝ 𝕜 D + algebraMap ℝ 𝕜 (jacDn (β * t) n)))
    (hode : ∃ f' : ℝ → 𝕜, ∀ t ∈ (univ : Set ℝ),
      HasDerivAt f (f' t) t ∧ HasDerivAt f' (rhs t) t) (t : ℝ) :
    let m := algebraMap ℝ 𝕜
    let P := c₁ * m (jacSn (β * t) n) + c₂ * m (jacCn (β * t) n)
    let P₁ := c₁ * m (β * jacCn (β * t) n * jacDn (β * t) n) +
      c₂ * m (-β * jacSn (β * t) n * jacDn (β * t) n)
    let P₂ := c₁ * m (β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)) +
      c₂ * m (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3))
    let Q := m D + m (jacDn (β * t) n)
    let D₁ := m (-n * β * jacSn (β * t) n * jacCn (β * t) n)
    let D₂ := m (β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3))
    ((P₂ * Q - P * D₂) * Q - 2 * (P₁ * Q - P * D₁) * D₁) / Q ^ 3 = rhs t := by
  let m := algebraMap ℝ 𝕜
  let P : ℝ → 𝕜 := fun s ↦ c₁ * m (jacSn (β * s) n) + c₂ * m (jacCn (β * s) n)
  let P' : ℝ → 𝕜 := fun s ↦
    c₁ * m (β * jacCn (β * s) n * jacDn (β * s) n) + c₂ * m (-β * jacSn (β * s) n * jacDn (β * s) n)
  let P'' : ℝ → 𝕜 := fun s ↦
    c₁ * m (β ^ 2 * (-(1 + n) * jacSn (β * s) n + 2 * n * jacSn (β * s) n ^ 3)) +
      c₂ * m (β ^ 2 * ((2 * n - 1) * jacCn (β * s) n - 2 * n * jacCn (β * s) n ^ 3))
  let Q : ℝ → 𝕜 := fun s ↦ m D + m (jacDn (β * s) n)
  let Q' : ℝ → 𝕜 := fun s ↦ m (-n * β * jacSn (β * s) n * jacCn (β * s) n)
  let Q'' : ℝ → 𝕜 := fun s ↦ m (β ^ 2 * ((2 - n) * jacDn (β * s) n - 2 * jacDn (β * s) n ^ 3))
  let φ : ℝ →L[ℝ] 𝕜 := (Algebra.linearMap ℝ 𝕜).toContinuousLinearMap
  have hmap : ∀ {u : ℝ → ℝ} {u' : ℝ} {s : ℝ}, HasDerivAt u u' s →
      HasDerivAt (fun x ↦ m (u x)) (m u') s := fun hu ↦ by
    convert φ.hasFDerivAt.comp_hasDerivAt _ hu using 1 <;> rfl
  have hd : ∀ s, HasDerivAt f ((P' s * Q s - P s * Q' s) / Q s ^ 2) s ∧
      HasDerivAt (fun x ↦ (P' x * Q x - P x * Q' x) / Q x ^ 2)
        (((P'' s * Q s - P s * Q'' s) * Q s - 2 * (P' s * Q s - P s * Q' s) * Q' s) / Q s ^ 3)
        s := fun s ↦ by
    rw [show f = fun x ↦ P x / Q x from funext hf]
    have hQ0 : Q s ≠ 0 := by
      dsimp [Q, m]; rw [← map_add]
      exact (map_ne_zero (algebraMap ℝ 𝕜)).mpr (add_jacDn_ne_zero hD0 hn0 hn1)
    exact hasDerivAt_div_field P P' P'' Q Q' Q''
      ((hmap (hasSecondDerivAt_jacSn_scaled hn0 hn1 β s).1 |>.const_mul c₁).add
        (hmap (hasSecondDerivAt_jacCn_scaled hn0 hn1 β s).1 |>.const_mul c₂))
      ((hmap (hasSecondDerivAt_jacSn_scaled hn0 hn1 β s).2 |>.const_mul c₁).add
        (hmap (hasSecondDerivAt_jacCn_scaled hn0 hn1 β s).2 |>.const_mul c₂))
      ((hmap (hasSecondDerivAt_jacDn_scaled hn0 hn1 β s).1).const_add (m D))
      (hmap (hasSecondDerivAt_jacDn_scaled hn0 hn1 β s).2) hQ0
  obtain ⟨g', hg'⟩ := hode
  have hfg : g' = fun s ↦ (P' s * Q s - P s * Q' s) / Q s ^ 2 :=
    funext fun s ↦ (hg' s trivial).1.unique (hd s).1
  rw [hfg] at hg'
  exact (hd t).2.unique (hg' t trivial).2

private theorem periodic_of_jac_triple {α : Type*} (F : ℝ → ℝ → ℝ → α) {n β T : ℝ}
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hβT : β * T = 4 * ellipticKM n) :
    Function.Periodic (fun t ↦ F (jacSn (β * t) n) (jacCn (β * t) n) (jacDn (β * t) n)) T := by
  intro t
  have harg : β * (t + T) = β * t + 4 * ellipticKM n := by rw [mul_add, hβT]
  have hsn : jacSn (β * (t + T)) n = jacSn (β * t) n := harg ▸ jacSn_periodic hn0 hn1 (β * t)
  have hcn : jacCn (β * (t + T)) n = jacCn (β * t) n := harg ▸ jacCn_periodic hn0 hn1 (β * t)
  have hdn : jacDn (β * (t + T)) n = jacDn (β * t) n := by
    have hper := jacDn_periodic hn0 hn1
    have h2 := hper (β * t); have h4 := hper (β * t + 2 * ellipticKM n)
    dsimp only at h2 h4
    rw [harg, show 4 * ellipticKM n = 2 * ellipticKM n + 2 * ellipticKM n by ring,
      ← add_assoc, h4, h2]
  dsimp only; rw [hsn, hcn, hdn]

private theorem elliptic_period_of_rel {a b d β A2 K : ℝ} (hβ0 : 0 < β)
    (hd0 : 0 < d) (hba : b = a / 6) (hb : 2 * b * A2 = d * β ^ 2) :
    β * (4 * K * √(3 * d / (a * A2))) = 4 * K := by
  have h1 : 3 * d / (a * A2) = (1 / β) ^ 2 := by
    rw [hba] at hb
    have h3 : a * A2 = 3 * d * β ^ 2 := by linarith
    rw [h3]; field_simp [hβ0.ne', hd0.ne']
  rw [h1, Real.sqrt_sq (by positivity)]; field_simp [hβ0.ne']

private theorem pendulum_amplitude_general {a b c d A2 β2 : ℝ} (ha0 : a ≠ 0) (hd0 : d ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A2 = c * β2) (ha : a = d * β2 / 2) :
    A2 = 6 * c / d := by
  have hβ0 : β2 ≠ 0 := by intro h0; apply ha0; rw [ha, h0]; ring
  have h1 : a * A2 = 3 * c * β2 := by rw [hba] at hb; linarith
  calc A2 = (a * A2) / a := by field_simp [ha0]
    _ = (3 * c * β2) / (d * β2 / 2) := by rw [h1, ha]
    _ = 6 * c / d := by field_simp [hd0, hβ0]; ring

private theorem sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem sqrt_nine_twentyfifths : √(9 / 25 : ℝ) = 3 / 5 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem jac_nine_twentyfifths_K :
    jacSn (ellipticKM (9 / 25)) (9 / 25) = 1 ∧
      jacCn (ellipticKM (9 / 25)) (9 / 25) = 0 ∧
      jacDn (ellipticKM (9 / 25)) (9 / 25) = 4 / 5 := by
  have hn0 : (0 : ℝ) ≤ 9 / 25 := by norm_num
  have hk2 : (√(9 / 25 : ℝ)) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [jacSn_apply, ellipticKM_apply, TauCeti.Real.jacobiSn_legendreK hk2]
  · rw [jacCn_apply, ellipticKM_apply, TauCeti.Real.jacobiCn_legendreK hk2]
  · rw [jacDn_apply, ellipticKM_apply, TauCeti.Real.jacobiDn_legendreK hk2, Real.sq_sqrt hn0]
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)

/-! ### 1. Harmonic approximation (`Eqs. (1.1)–(1.2)`) -/

/-- Harmonic plane pendulum trajectory `θ(t) = A sin(√a t)` (`Eq. (1.2)`). -/
@[expose] noncomputable def harmonicPendulumSol (A a t : ℝ) : ℝ := A * Real.sin (√a * t)

@[simp] theorem harmonicPendulumSol_apply (A a t : ℝ) :
    harmonicPendulumSol A a t = A * Real.sin (√a * t) := rfl

/-- `θ(t) = A sin(√a t)` solves the harmonic oscillator `θ_{tt} = -a θ` (`Eqs. (1.1)–(1.2)`). -/
theorem harmonicPendulumSol_ode {A a : ℝ} (ha : 0 ≤ a) :
    HasSecondDerivOn (harmonicPendulumSol A a) (fun t ↦ -a * harmonicPendulumSol A a t) univ := by
  rw [hasSecondDerivOn_iff]
  refine ⟨fun t ↦ A * √a * Real.cos (√a * t), fun t _ ↦ ?_⟩
  have hlin := hasDerivAt_mul_const_left (√a) t
  refine ⟨by convert ((Real.hasDerivAt_sin (√a * t)).comp t hlin).const_mul A using 1 <;>
    [rfl; ring], ?_⟩
  convert ((Real.hasDerivAt_cos (√a * t)).comp t hlin).const_mul (A * √a) using 1
  · rfl
  · rw [harmonicPendulumSol_apply]
    linear_combination (A * Real.sin (√a * t)) * Real.sq_sqrt ha

/-- In the harmonic approximation (`0 < a`), `θ(t) = A sin(√a t)` is periodic with
amplitude-independent period `T = 2π / √a` (`Eq. (1.2)`, isochronism). -/
theorem harmonicPendulumSol_periodic (A : ℝ) {a : ℝ} (ha : 0 < a) :
    Function.Periodic (harmonicPendulumSol A a) (2 * Real.pi / √a) := fun t ↦ by
  have hsq : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  simp only [harmonicPendulumSol_apply]
  rw [show √a * (t + 2 * Real.pi / √a) = √a * t + 2 * Real.pi by field_simp [hsq],
    Real.sin_add_two_pi]

/-! ### 2. Solution I: Jacobi `sn` periodic kink (`Eqs. (1.5a)–(1.8a)`) -/

/-- Solution I: periodic kink `θ(t) = A √n sn(β t, n)` (`Eq. (1.5a)`). -/
@[expose] noncomputable def solutionI (A β n t : ℝ) : ℝ := A * √n * jacSn (β * t) n

@[simp] theorem solutionI_apply (A β n t : ℝ) : solutionI A β n t = A * √n * jacSn (β * t) n := rfl

/-- Solution I satisfies `θ_{tt} = -a θ + b θ^3` when `b A^2 = 2 β^2` and `a = (1 + n) β^2`
(`Eqs. (1.5a)–(1.6)`). -/
theorem solutionI_ode {A β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hb : b * A ^ 2 = 2 * β ^ 2) (ha : a = (1 + n) * β ^ 2) :
    HasSecondDerivOn (solutionI A β n) (fun t ↦ -a * solutionI A β n t + b * solutionI A β n t ^ 3)
      univ := by
  rw [hasSecondDerivOn_iff]
  refine ⟨fun t ↦ A * √n * (β * jacCn (β * t) n * jacDn (β * t) n), fun t _ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_jacSn_scaled hn0 hn1 β t
  refine ⟨h1.const_mul (A * √n), ?_⟩
  convert h2.const_mul (A * √n) using 1
  have hsqrt : √n ^ 3 = n * √n := by rw [show √n ^ 3 = √n ^ 2 * √n by ring, Real.sq_sqrt hn0]
  simp only [solutionI_apply]
  linear_combination (-A * √n * jacSn (β * t) n) * ha +
    (A * √n ^ 3 * jacSn (β * t) n ^ 3) * hb + (2 * β ^ 2 * A * jacSn (β * t) n ^ 3) * hsqrt

/-- Plane pendulum specialization `b = a / 6` for Solution I: `A^2 = 12 / (1 + n)` (`Eq. (1.7)`). -/
theorem solutionI_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (hn0 : 0 ≤ n)
    (hba : b = a / 6) (hb : b * A ^ 2 = 2 * β ^ 2) (ha : a = (1 + n) * β ^ 2) :
    A ^ 2 = 12 / (1 + n) := by
  have hn1 : 1 + n ≠ 0 := by linarith
  rw [pendulum_amplitude_general (c := 4) (d := 2 * (1 + n)) (A2 := A ^ 2) (β2 := β ^ 2)
    ha0 (by linarith) hba (by linarith) (by linarith)]
  field_simp [hn1]; ring

/-- Time period `T(n) = 4 K(n) √(12 / (a A^2))` of Solution I (`Eq. (1.8a)`). -/
theorem solutionI_periodic {A β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hba : b = a / 6) (hb : b * A ^ 2 = 2 * β ^ 2) :
    Function.Periodic (solutionI A β n) (4 * ellipticKM n * √(12 / (a * A ^ 2))) :=
  periodic_of_jac_triple (fun s _ _ ↦ A * √n * s) hn0 hn1 (by
    have h := elliptic_period_of_rel (d := 4) (A2 := A ^ 2) (K := ellipticKM n) hβ0
      (by norm_num) hba (by linarith)
    convert h using 3; norm_num)

/-- Non-isochronism of Solution I: for `0 < a` and `0 < A`, the period `T(n)` is inversely
proportional to the amplitude `A` (`T ∝ A⁻¹`, `Eq. (1.8a)`). -/
theorem solutionI_period_proportional_inv_amplitude {A n a : ℝ} (ha0 : 0 < a) (hA0 : 0 < A) :
    4 * ellipticKM n * √(12 / (a * A ^ 2)) = (4 * ellipticKM n * √(12 / a)) * A⁻¹ := by
  rw [show 12 / (a * A ^ 2) = (12 / a) * (A⁻¹) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring

/-! ### 3. Solution II: hyperbolic `tanh` kink (`Eqs. (1.9)–(1.10)`) -/

/-- Solution II: hyperbolic kink `θ(t) = A tanh(β t)` (`Eq. (1.9)`). -/
@[expose] noncomputable def solutionII (A β t : ℝ) : ℝ := A * Real.tanh (β * t)

@[simp] theorem solutionII_apply (A β t : ℝ) : solutionII A β t = A * Real.tanh (β * t) := rfl

/-- Solution II satisfies `θ_{tt} = -a θ + b θ^3` when `b A^2 = 2 β^2` and `a = 2 β^2`
(`Eqs. (1.9)–(1.10)`). -/
theorem solutionII_ode {A β a b : ℝ} (hb : b * A ^ 2 = 2 * β ^ 2) (ha : a = 2 * β ^ 2) :
    HasSecondDerivOn (solutionII A β) (fun t ↦ -a * solutionII A β t + b * solutionII A β t ^ 3)
      univ := by
  rw [hasSecondDerivOn_iff]
  refine ⟨fun t ↦ A * (β * sechR (β * t) ^ 2), fun t _ ↦ ?_⟩
  obtain ⟨hth1, hth2⟩ := hasSecondDerivAt_tanh_scaled β t
  refine ⟨hth1.const_mul A, ?_⟩
  convert hth2.const_mul A using 1
  have hsech2 : sechR (β * t) ^ 2 = 1 - Real.tanh (β * t) ^ 2 := by
    linarith [tanh_sq_add_sechR_sq (β * t)]
  rw [solutionII_apply]
  linear_combination (-A * Real.tanh (β * t)) * ha +
    (A * Real.tanh (β * t) ^ 3) * hb + (2 * A * β ^ 2 * Real.tanh (β * t)) * hsech2

/-- Plane pendulum specialization `b = a / 6` for Solution II: `A^2 = 6` (`Eq. (1.10)`). -/
theorem solutionII_pendulum_amplitude {A β a b : ℝ} (ha0 : a ≠ 0)
    (hba : b = a / 6) (hb : b * A ^ 2 = 2 * β ^ 2) (ha : a = 2 * β ^ 2) : A ^ 2 = 6 := by
  linarith [pendulum_amplitude_general (c := 4) (d := 4) (A2 := A ^ 2) (β2 := β ^ 2)
    ha0 (by norm_num) hba (by linarith) (by linarith)]

/-- Asymptotic limit of Solution II as `t → +∞` (`0 < β`): `θ(t) → A` (`Eq. (1.10)`). -/
theorem solutionII_tendsto_atTop (A : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (solutionII A β) atTop (𝓝 A) := by
  rw [show solutionII A β = fun t ↦ A * Real.tanh (β * t) from rfl]
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hβ)).const_mul A

/-- Asymptotic limit of Solution II as `t → -∞` (`0 < β`): `θ(t) → -A` (`Eq. (1.10)`). -/
theorem solutionII_tendsto_atBot (A : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (solutionII A β) atBot (𝓝 (-A)) := by
  rw [show solutionII A β = fun t ↦ A * Real.tanh (β * t) from rfl]
  simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
    (Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hβ)).const_mul A

/-! ### 4. Solution III: complex PT-invariant `sn + i cn` kink (`Eqs. (1.11)–(1.14)`) -/

/-- Solution III: complex PT-invariant kink `θ(t) = √n (A sn(β t, n) + i B cn(β t, n))`
(`Eq. (1.11)`). -/
@[expose] noncomputable def solutionIII (A B β n t : ℝ) : ℂ :=
  (√n : ℂ) * ((A : ℂ) * (jacSn (β * t) n : ℂ) + Complex.I * (B : ℂ) * (jacCn (β * t) n : ℂ))

@[simp] theorem solutionIII_apply (A B β n t : ℝ) :
    solutionIII A B β n t =
      (√n : ℂ) * ((A : ℂ) * (jacSn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (jacCn (β * t) n : ℂ)) := rfl

/-- Solution III satisfies `θ_{tt} = -a θ + b θ^3` when `B^2 = A^2`, `2 b A^2 = β^2`, and
`a = (2 - n) β^2 / 2` (`Eqs. (1.11)–(1.12)`). -/
theorem solutionIII_ode {A B β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hAB : B ^ 2 = A ^ 2) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (2 - n) * β ^ 2 / 2) :
    HasComplexSecondDerivOn (solutionIII A B β n)
      (fun t ↦ -(a : ℂ) * solutionIII A B β n t + (b : ℂ) * solutionIII A B β n t ^ 3) univ := by
  have hsol := hasComplexSecondDerivOn_lin_comb ((√n : ℂ) * (A : ℂ)) ((√n : ℂ) * (B : ℂ))
    (fun t ↦ jacSn (β * t) n) (fun t ↦ β * jacCn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3))
    (fun t ↦ jacCn (β * t) n) (fun t ↦ -β * jacSn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)) a b
    (hasSecondDerivAt_jacSn_scaled hn0 hn1 β) (hasSecondDerivAt_jacCn_scaled hn0 hn1 β) fun t ↦ by
      have hsc : (jacSn (β * t) n : ℂ) ^ 2 + (jacCn (β * t) n : ℂ) ^ 2 - 1 = 0 := by
        exact_mod_cast show jacSn (β * t) n ^ 2 + jacCn (β * t) n ^ 2 - 1 = 0 by
          linarith [jacSn_sq_add_jacCn_sq (β * t) n]
      have h2a : 2 * (a : ℂ) = (2 - (n : ℂ)) * (β : ℂ) ^ 2 := by
        exact_mod_cast show 2 * a = (2 - n) * β ^ 2 by linarith
      have hbAc : 2 * (b : ℂ) * ((√n : ℂ) * (A : ℂ)) ^ 2 = (n : ℂ) * (β : ℂ) ^ 2 := by
        rw [complex_two_mul_b_sqrt_mul_sq hn0]; exact_mod_cast congrArg (n * ·) hb
      have hbBc : 2 * (b : ℂ) * ((√n : ℂ) * (B : ℂ)) ^ 2 = (n : ℂ) * (β : ℂ) ^ 2 := by
        rw [complex_two_mul_b_sqrt_mul_sq hn0]
        exact_mod_cast congrArg (n * ·) (show 2 * b * B ^ 2 = β ^ 2 by rw [hAB, hb])
      push_cast
      rw [complex_two_mul_lin_comb_cube, hbAc, hbBc,
        show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]
      linear_combination
        (-3 * (jacCn (β * t) n : ℂ) * Complex.I * (β : ℂ) ^ 2 * ((√n : ℂ) * (B : ℂ)) * (n : ℂ) +
          3 * (jacSn (β * t) n : ℂ) * (β : ℂ) ^ 2 * ((√n : ℂ) * (A : ℂ)) * (n : ℂ)) * hsc
  convert hsol using 2 with t <;> simp only [solutionIII_apply] <;> ring

/-- Plane pendulum specialization `b = a / 6` for Solution III: `A^2 = 6 / (2 - n)`
(`Eq. (1.13)`). -/
theorem solutionIII_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (hn2 : 2 - n ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (2 - n) * β ^ 2 / 2) :
    A ^ 2 = 6 / (2 - n) := by
  simpa using pendulum_amplitude_general (c := 1) ha0 hn2 hba (by linarith) ha

/-- Time period `T(n) = 4 K(n) √(3 / (a A^2))` of Solution III (`Eq. (1.14)`). -/
theorem solutionIII_periodic {A B β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) :
    Function.Periodic (solutionIII A B β n) (4 * ellipticKM n * √(3 / (a * A ^ 2))) :=
  periodic_of_jac_triple
    (fun s c _ ↦ (√n : ℂ) * ((A : ℂ) * (s : ℂ) + Complex.I * (B : ℂ) * (c : ℂ))) hn0 hn1
    (by simpa using (elliptic_period_of_rel (d := 1) (A2 := A ^ 2) (K := ellipticKM n)
      hβ0 zero_lt_one hba (by linarith)))

/-! ### 5. Solution IV: complex PT-invariant `sn + i dn` periodic kink (`Eqs. (1.15)–(1.18)`) -/

/-- Solution IV: complex PT-invariant periodic kink
`θ(t) = A √n sn(β t, n) + i B dn(β t, n)` (`Eq. (1.15)`). -/
@[expose] noncomputable def solutionIV (A B β n t : ℝ) : ℂ :=
  (A : ℂ) * (√n : ℂ) * (jacSn (β * t) n : ℂ) + Complex.I * (B : ℂ) * (jacDn (β * t) n : ℂ)

@[simp] theorem solutionIV_apply (A B β n t : ℝ) :
    solutionIV A B β n t =
      (A : ℂ) * (√n : ℂ) * (jacSn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (jacDn (β * t) n : ℂ) := rfl

/-- Solution IV satisfies `θ_{tt} = -a θ + b θ^3` when `B^2 = A^2`, `2 b A^2 = β^2`, and
`a = (2 n - 1) β^2 / 2` (`Eqs. (1.15)–(1.16)`). -/
theorem solutionIV_ode {A B β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hAB : B ^ 2 = A ^ 2) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (2 * n - 1) * β ^ 2 / 2) :
    HasComplexSecondDerivOn (solutionIV A B β n)
      (fun t ↦ -(a : ℂ) * solutionIV A B β n t + (b : ℂ) * solutionIV A B β n t ^ 3) univ := by
  have hsol := hasComplexSecondDerivOn_lin_comb ((A : ℂ) * (√n : ℂ)) (B : ℂ)
    (fun t ↦ jacSn (β * t) n) (fun t ↦ β * jacCn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3))
    (fun t ↦ jacDn (β * t) n) (fun t ↦ -n * β * jacSn (β * t) n * jacCn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3)) a b
    (hasSecondDerivAt_jacSn_scaled hn0 hn1 β) (hasSecondDerivAt_jacDn_scaled hn0 hn1 β) fun t ↦ by
      have hdn2z : (jacDn (β * t) n : ℂ) ^ 2 + (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2 - 1 = 0 := by
        exact_mod_cast show jacDn (β * t) n ^ 2 + n * jacSn (β * t) n ^ 2 - 1 = 0 by
          linarith [jacDn_sq hn0 hn1.le (β * t)]
      have h2a : 2 * (a : ℂ) = (2 * (n : ℂ) - 1) * (β : ℂ) ^ 2 := by
        exact_mod_cast show 2 * a = (2 * n - 1) * β ^ 2 by linarith
      have hbAc : 2 * (b : ℂ) * ((A : ℂ) * (√n : ℂ)) ^ 2 = (n : ℂ) * (β : ℂ) ^ 2 := by
        have h : 2 * (b : ℂ) * ((√n : ℂ) * (A : ℂ)) ^ 2 = (n : ℂ) * (β : ℂ) ^ 2 := by
          rw [complex_two_mul_b_sqrt_mul_sq hn0]; exact_mod_cast congrArg (n * ·) hb
        convert h using 1; ring
      have hbBc : 2 * (b : ℂ) * (B : ℂ) ^ 2 = (β : ℂ) ^ 2 := by
        exact_mod_cast show 2 * b * B ^ 2 = β ^ 2 by rw [hAB, hb]
      push_cast
      rw [complex_two_mul_lin_comb_cube, hbAc, hbBc,
        show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]
      linear_combination
        (-3 * (jacDn (β * t) n : ℂ) * Complex.I * (β : ℂ) ^ 2 * (B : ℂ) +
          3 * (jacSn (β * t) n : ℂ) * (β : ℂ) ^ 2 * ((A : ℂ) * (√n : ℂ))) * hdn2z
  convert hsol using 2 with t <;> simp only [solutionIV_apply]

/-- Plane pendulum specialization `b = a / 6` for Solution IV (`1 / 2 < n < 1`):
`A^2 = 6 / (2 n - 1)` (`Eq. (1.17)`). -/
theorem solutionIV_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (hn : 2 * n - 1 ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = (2 * n - 1) * β ^ 2 / 2) :
    A ^ 2 = 6 / (2 * n - 1) := by
  simpa using pendulum_amplitude_general (c := 1) ha0 hn hba (by linarith) ha

/-- Time period `T(n) = 4 K(n) √(3 / (a A^2))` of Solution IV (`Eq. (1.18)`). -/
theorem solutionIV_periodic {A B β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) :
    Function.Periodic (solutionIV A B β n) (4 * ellipticKM n * √(3 / (a * A ^ 2))) :=
  periodic_of_jac_triple
    (fun s _ d ↦ (A : ℂ) * (√n : ℂ) * (s : ℂ) + Complex.I * (B : ℂ) * (d : ℂ)) hn0 hn1
    (by simpa using (elliptic_period_of_rel (d := 1) (A2 := A ^ 2) (K := ellipticKM n)
      hβ0 zero_lt_one hba (by linarith)))

/-! ### 6. Solution V: complex hyperbolic `tanh + i sech` kink (`Eqs. (1.19)–(1.20)`) -/

/-- Solution V: complex hyperbolic kink `θ(t) = A tanh(β t) + i B sech(β t)` (`Eq. (1.19)`). -/
@[expose] noncomputable def solutionV (A B β t : ℝ) : ℂ :=
  (A : ℂ) * (Real.tanh (β * t) : ℂ) + Complex.I * (B : ℂ) * sechC (β * t)

@[simp] theorem solutionV_apply (A B β t : ℝ) :
    solutionV A B β t =
      (A : ℂ) * (Real.tanh (β * t) : ℂ) + Complex.I * (B : ℂ) * sechC (β * t) := rfl

/-- Solution V satisfies `θ_{tt} = -a θ + b θ^3` when `B^2 = A^2`, `2 b A^2 = β^2`, and
`a = β^2 / 2` (`Eqs. (1.19)–(1.20)`). -/
theorem solutionV_ode {A B β a b : ℝ}
    (hAB : B ^ 2 = A ^ 2) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = β ^ 2 / 2) :
    HasComplexSecondDerivOn (solutionV A B β)
      (fun t ↦ -(a : ℂ) * solutionV A B β t + (b : ℂ) * solutionV A B β t ^ 3) univ := by
  have hsechC : ∀ x : ℝ, sechC x = (sechR x : ℂ) := fun x ↦ by
    simp only [sechC_apply, sechR_apply, Complex.ofReal_inv, Complex.ofReal_cosh]
  have hsol := hasComplexSecondDerivOn_lin_comb (A : ℂ) (B : ℂ)
    (fun t ↦ Real.tanh (β * t)) (fun t ↦ β * sechR (β * t) ^ 2)
    (fun t ↦ -2 * β ^ 2 * Real.tanh (β * t) * sechR (β * t) ^ 2)
    (fun t ↦ sechR (β * t)) (fun t ↦ -β * Real.tanh (β * t) * sechR (β * t))
    (fun t ↦ β ^ 2 * (sechR (β * t) - 2 * sechR (β * t) ^ 3)) a b
    (hasSecondDerivAt_tanh_scaled β) (hasSecondDerivAt_sechR_scaled β) fun t ↦ by
      have htsc' : (Real.tanh (β * t) : ℂ) ^ 2 + (sechR (β * t) : ℂ) ^ 2 - 1 = 0 := by
        exact_mod_cast show Real.tanh (β * t) ^ 2 + sechR (β * t) ^ 2 - 1 = 0 by
          linarith [tanh_sq_add_sechR_sq (β * t)]
      have h2a : 2 * (a : ℂ) = (β : ℂ) ^ 2 := by exact_mod_cast show 2 * a = β ^ 2 by linarith
      have hbAc : 2 * (b : ℂ) * (A : ℂ) ^ 2 = (β : ℂ) ^ 2 := by exact_mod_cast hb
      have hbBc : 2 * (b : ℂ) * (B : ℂ) ^ 2 = (β : ℂ) ^ 2 := by
        exact_mod_cast show 2 * b * B ^ 2 = β ^ 2 by rw [hAB, hb]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_pow,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
        complex_two_mul_lin_comb_cube, hbAc, hbBc,
        show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]
      linear_combination
        (-3 * Complex.I * (sechR (β * t) : ℂ) * (β : ℂ) ^ 2 * (B : ℂ) -
          (Real.tanh (β * t) : ℂ) * (β : ℂ) ^ 2 * (A : ℂ)) * htsc'
  convert hsol using 2 with t <;> simp only [solutionV_apply, ← Complex.ofReal_mul, hsechC]

/-- Plane pendulum specialization `b = a / 6` for Solution V: `A^2 = 6` (`Eq. (1.20)`). -/
theorem solutionV_pendulum_amplitude {A β a b : ℝ} (ha0 : a ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A ^ 2 = β ^ 2) (ha : a = β ^ 2 / 2) : A ^ 2 = 6 := by
  simpa using pendulum_amplitude_general (c := 1) (d := 1) (A2 := A ^ 2) (β2 := β ^ 2)
    ha0 one_ne_zero hba (by linarith) (by linarith)

/-! ### 7. Solution VI: `dn cn / (1 + B cn^2)` and two-kink superposition (`Eqs. (1.21)–(1.26)`) -/

/-- Solution VI: periodic solution `θ(t) = A dn(β t, n) cn(β t, n) / (1 + B cn^2(β t, n))`
(`Eq. (1.21)`). -/
@[expose] noncomputable def solutionVI (A B β n t : ℝ) : ℝ :=
  A * jacDn (β * t) n * jacCn (β * t) n / (1 + B * jacCn (β * t) n ^ 2)

@[simp] theorem solutionVI_apply (A B β n t : ℝ) :
    solutionVI A B β n t =
      A * jacDn (β * t) n * jacCn (β * t) n / (1 + B * jacCn (β * t) n ^ 2) := rfl

/-- Solution VI satisfies `θ_{tt} = -a θ + b θ^3` when `0 < n < 1`, `B = √n / (1 - √n)`,
`a = (1 + n + 6 √n) β^2`, and `b A^2 = 8 √n β^2 / (1 - √n)^2` (`Eqs. (1.21)–(1.22)`). -/
theorem solutionVI_ode {A B β n a b : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hB : B = √n / (1 - √n)) (ha : a = (1 + n + 6 * √n) * β ^ 2)
    (hb : b * A ^ 2 = 8 * √n * β ^ 2 / (1 - √n) ^ 2) :
    HasSecondDerivOn (solutionVI A B β n)
      (fun t ↦ -a * solutionVI A B β n t + b * solutionVI A B β n t ^ 3) univ := by
  let P : ℝ → ℝ := fun t ↦ A * jacDn (β * t) n * jacCn (β * t) n
  let P' : ℝ → ℝ := fun t ↦
    A * ((-n * β * jacSn (β * t) n * jacCn (β * t) n) * jacCn (β * t) n +
      jacDn (β * t) n * (-β * jacSn (β * t) n * jacDn (β * t) n))
  let P'' : ℝ → ℝ := fun t ↦
    A * ((β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3)) * jacCn (β * t) n +
      2 * (-n * β * jacSn (β * t) n * jacCn (β * t) n) * (-β * jacSn (β * t) n * jacDn (β * t) n) +
      jacDn (β * t) n * (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)))
  let Q : ℝ → ℝ := fun t ↦ 1 + B * jacCn (β * t) n ^ 2
  let Q' : ℝ → ℝ := fun t ↦ 2 * B * jacCn (β * t) n * (-β * jacSn (β * t) n * jacDn (β * t) n)
  let Q'' : ℝ → ℝ := fun t ↦
    2 * B * ((-β * jacSn (β * t) n * jacDn (β * t) n) ^ 2 +
      jacCn (β * t) n * (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)))
  refine hasSecondDerivOn_div P P' P'' Q Q' Q''
    (fun t ↦ -a * solutionVI A B β n t + b * solutionVI A B β n t ^ 3)
    (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · obtain ⟨hcn1, hcn2⟩ := hasSecondDerivAt_jacCn_scaled hn0.le hn1 β t
    obtain ⟨hdn1, hdn2⟩ := hasSecondDerivAt_jacDn_scaled hn0.le hn1 β t
    refine ⟨?_, ?_⟩
    · convert (hdn1.mul hcn1).const_mul A using 1; ext s; simp [P]; ring
    · convert ((hdn2.mul hcn1).add (hdn1.mul hcn2)).const_mul A using 1; ring
  · obtain ⟨hcn1, hcn2⟩ := hasSecondDerivAt_jacCn_scaled hn0.le hn1 β t
    refine ⟨?_, ?_⟩
    · convert ((hcn1.pow 2).const_mul B).const_add 1 using 1; ring
    · convert (hcn1.const_mul (2 * B)).mul hcn2 using 1; ring
  · dsimp [Q]; rw [hB]; exact one_add_B_jacCn_sq_ne_zero hn0 hn1 (β * t)
  · have hr1 : 1 - √n ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.sqrt_lt' one_pos |>.mpr (by norm_num; exact hn1)))
    have hQ0 : Q t ≠ 0 := by dsimp [Q]; rw [hB]; exact one_add_B_jacCn_sq_ne_zero hn0 hn1 (β * t)
    have hnr : n = √n ^ 2 := (Real.sq_sqrt hn0.le).symm
    have hdn2 : jacDn (β * t) n ^ 2 = 1 - √n ^ 2 * jacSn (β * t) n ^ 2 := by
      rw [← hnr]; exact jacDn_sq hn0.le hn1.le (β * t)
    have halg := rat_dn_cn_alg (A := A) (rn := √n) (β := β)
      (jacSn_sq_add_jacCn_sq (β * t) n) hdn2
    have hb' : b * A ^ 2 * (1 - √n) ^ 2 = 8 * √n * β ^ 2 := by rw [hb]; field_simp [hr1]
    have hsol_eq : solutionVI A B β n t = P t / Q t := rfl
    rw [hsol_eq, ha]
    have hrhs : (-((1 + n + 6 * √n) * β ^ 2) * (P t / Q t) + b * (P t / Q t) ^ 3) * Q t ^ 3 =
        (-((1 + √n ^ 2 + 6 * √n) * β ^ 2) * P t * Q t ^ 2 + b * P t ^ 3) := by
      rw [← hnr]; field_simp [hQ0]
    rw [hrhs]
    apply mul_right_cancel₀ (pow_ne_zero 2 hr1)
    dsimp only [P, P', P'', Q, Q', Q'']
    dsimp only at halg
    rw [hB, ← hnr]
    field_simp [hr1]
    simp only [Real.sq_sqrt hn0.le] at halg
    linear_combination halg - A * (jacDn (β * t) n * jacCn (β * t) n) ^ 3 * hb'

/-- Plane pendulum specialization `b = a / 6` for Solution VI:
`A^2 = 48 √n / ((1 - √n)^2 (1 + n + 6 √n))` (`Eq. (1.23)`). -/
theorem solutionVI_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (hn0 : 0 < n) (hn1 : n < 1)
    (hba : b = a / 6) (ha : a = (1 + n + 6 * √n) * β ^ 2)
    (hb : b * A ^ 2 = 8 * √n * β ^ 2 / (1 - √n) ^ 2) :
    A ^ 2 = 48 * √n / ((1 - √n) ^ 2 * (1 + n + 6 * √n)) := by
  have hr1 : 1 - √n ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.sqrt_lt' one_pos |>.mpr (by norm_num; exact hn1)))
  have hd : 1 + n + 6 * √n ≠ 0 := by positivity
  have hβ : β ≠ 0 := by intro h0; apply ha0; rw [ha, h0]; ring
  have h1 : a * A ^ 2 = 48 * √n * β ^ 2 / (1 - √n) ^ 2 := by
    rw [hba] at hb; linear_combination 6 * hb
  calc A ^ 2 = (a * A ^ 2) / a := by field_simp [ha0]
    _ = (48 * √n * β ^ 2 / (1 - √n) ^ 2) / ((1 + n + 6 * √n) * β ^ 2) := by rw [h1, ha]
    _ = 48 * √n / ((1 - √n) ^ 2 * (1 + n + 6 * √n)) := by field_simp [hr1, hd, hβ]

/-- Repaired time period `T(n) = 4 K(n) √(48 √n / ((1 - √n)^2 a A^2))` of Solution VI
(correcting `48 m` to `48 √n` in `Eq. (1.24)`). -/
theorem solutionVI_periodic {A B β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 < n) (hn1 : n < 1) (hba : b = a / 6)
    (hb : b * A ^ 2 = 8 * √n * β ^ 2 / (1 - √n) ^ 2) :
    Function.Periodic (solutionVI A B β n)
      (4 * ellipticKM n * √(48 * √n / ((1 - √n) ^ 2 * a * A ^ 2))) :=
  periodic_of_jac_triple (fun _ c d ↦ A * d * c / (1 + B * c ^ 2)) hn0.le hn1 (by
    have hr1 : 1 - √n ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.sqrt_lt' one_pos |>.mpr (by norm_num; exact hn1)))
    have hb2 : 2 * b * A ^ 2 = 16 * √n / (1 - √n) ^ 2 * β ^ 2 := by
      have h2 := congrArg (2 * ·) hb
      linarith [show 2 * (8 * √n * β ^ 2 / (1 - √n) ^ 2) = 16 * √n / (1 - √n) ^ 2 * β ^ 2 by ring]
    have h := elliptic_period_of_rel (d := 16 * √n / (1 - √n) ^ 2) (A2 := A ^ 2)
      (K := ellipticKM n) hβ0 (by positivity) hba hb2
    convert h using 3; field_simp [hr1]; congr 1; ring)

/-- Counterexample refuting verbatim `Eq. (1.24)` (`48 n` instead of `48 √n` inside the square
root) for Solution VI: at `n = 1 / 4`, `β = 1`, `B = 1`, `a = 17 / 4`, `b = 17 / 24`,
`A = √(384 / 17)`, the verbatim period `2 √2 K(1 / 4)` gives `solutionVI(T) < 0 < solutionVI(0)`. -/
theorem solutionVI_eq124_counterexample :
    ∃ A B β n a b : ℝ, 0 < n ∧ n < 1 ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      B = √n / (1 - √n) ∧ a = (1 + n + 6 * √n) * β ^ 2 ∧
      b * A ^ 2 = 8 * √n * β ^ 2 / (1 - √n) ^ 2 ∧
      HasSecondDerivOn (solutionVI A B β n)
        (fun t ↦ -a * solutionVI A B β n t + b * solutionVI A B β n t ^ 3) univ ∧
      ¬ Function.Periodic (solutionVI A B β n)
          (4 * ellipticKM n * √(48 * n / ((1 - √n) ^ 2 * a * A ^ 2))) := by
  refine ⟨√(384 / 17), 1, 1, 1 / 4, 17 / 4, 17 / 24, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqrt_quarter]; norm_num
  · rw [sqrt_quarter]; norm_num
  · rw [sqrt_quarter, Real.sq_sqrt (by norm_num)]; norm_num
  · exact solutionVI_ode (by norm_num) (by norm_num) (by rw [sqrt_quarter]; norm_num)
      (by rw [sqrt_quarter]; norm_num) (by rw [sqrt_quarter, Real.sq_sqrt (by norm_num)]; norm_num)
  · intro hper
    have h0 := hper 0
    have hhalf_sq : √(1 / 2 : ℝ) = √2 / 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
        div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)]
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hT : 1 * (0 + 4 * ellipticKM (1 / 4) *
        √(48 * (1 / 4) / ((1 - √(1 / 4)) ^ 2 * (17 / 4) * √(384 / 17) ^ 2))) =
        2 * √2 * ellipticKM (1 / 4) := by
      rw [sqrt_quarter, Real.sq_sqrt (by norm_num),
        show 48 * (1 / 4 : ℝ) / ((1 - 1 / 2) ^ 2 * (17 / 4) * (384 / 17)) = 1 / 2 by norm_num,
        hhalf_sq]; ring
    simp only [solutionVI_apply, mul_zero, jacDn_apply, jacCn_apply,
      TauCeti.Real.jacobiDn_zero, TauCeti.Real.jacobiCn_zero] at h0
    rw [hT] at h0
    have hk2 : (√(1 / 4 : ℝ)) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico (by norm_num) (by norm_num)
    have hK : 0 < ellipticKM (1 / 4) := TauCeti.Real.legendreK_pos hk2
    have hlo : 2 < 2 * √2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hhi : 2 * √2 < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hmono := TauCeti.Real.strictMono_jacobiAm (√(1 / 4))
    have ham2 : TauCeti.Real.jacobiAm (√(1 / 4)) (2 * ellipticKM (1 / 4)) = Real.pi := by
      have h := TauCeti.Real.jacobiAm_add_two_mul_int_mul_legendreK hk2 0 1
      rw [TauCeti.Real.jacobiAm_zero, ← ellipticKM_apply, Int.cast_one] at h
      convert h using 2 <;> ring
    have ham3 : TauCeti.Real.jacobiAm (√(1 / 4)) (3 * ellipticKM (1 / 4)) = 3 * Real.pi / 2 := by
      have h := TauCeti.Real.jacobiAm_add_two_mul_int_mul_legendreK hk2
        (TauCeti.Real.legendreK (√(1 / 4))) 1
      rw [TauCeti.Real.jacobiAm_legendreK hk2, ← ellipticKM_apply, Int.cast_one] at h
      convert h using 2 <;> ring
    have h1 := hmono (by nlinarith : 2 * ellipticKM (1 / 4) < 2 * √2 * ellipticKM (1 / 4))
    have h2 := hmono (by nlinarith : 2 * √2 * ellipticKM (1 / 4) < 3 * ellipticKM (1 / 4))
    rw [ham2] at h1; rw [ham3] at h2
    have hcn_neg : jacCn (2 * √2 * ellipticKM (1 / 4)) (1 / 4) < 0 := by
      rw [jacCn_apply, TauCeti.Real.jacobiCn_def]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)
    have hdn_pos : 0 < jacDn (2 * √2 * ellipticKM (1 / 4)) (1 / 4) :=
      jacDn_pos (by norm_num) (by norm_num) _
    have hA_pos : 0 < √(384 / 17 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hden_pos : 0 < 1 + 1 * jacCn (2 * √2 * ellipticKM (1 / 4)) (1 / 4) ^ 2 := by positivity
    have hlhs_neg : √(384 / 17) * jacDn (2 * √2 * ellipticKM (1 / 4)) (1 / 4) *
        jacCn (2 * √2 * ellipticKM (1 / 4)) (1 / 4) /
        (1 + 1 * jacCn (2 * √2 * ellipticKM (1 / 4)) (1 / 4) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hA_pos hdn_pos) hcn_neg) hden_pos
    simp only [jacDn_apply, jacCn_apply] at hlhs_neg
    have hrhs_pos : 0 < √(384 / 17) * 1 * 1 / (1 + 1 * 1 ^ 2) := by positivity
    linarith

/-- Jacobi elliptic addition identity (`Eq. (1.25)`):
`cn(y, n) dn(y, n) / (1 + B cn^2(y, n)) = dn^2(Δ, n) / (2 sn(Δ, n)) (sn(y + Δ, n) - sn(y - Δ, n))`
where `B = n sn^2(Δ, n) / dn^2(Δ, n)`. -/
theorem jacCn_mul_jacDn_div_one_add_mul_jacCn_sq {n B y Δ : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hB : B = n * jacSn Δ n ^ 2 / jacDn Δ n ^ 2) (hsn : jacSn Δ n ≠ 0) :
    jacCn y n * jacDn y n / (1 + B * jacCn y n ^ 2) =
      jacDn Δ n ^ 2 / (2 * jacSn Δ n) * (jacSn (y + Δ) n - jacSn (y - Δ) n) := by
  have hk2 : (√n) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0 hn1
  have hden_pos : 0 < 1 - (√n) ^ 2 * jacSn y n ^ 2 * jacSn Δ n ^ 2 :=
    TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk2 y Δ
  rw [Real.sq_sqrt hn0] at hden_pos
  have hden : 1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2 ≠ 0 := hden_pos.ne'
  have hadd : jacSn (y + Δ) n =
      (jacSn y n * jacCn Δ n * jacDn Δ n + jacSn Δ n * jacCn y n * jacDn y n) /
        (1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2) := by
    simpa only [jacSn_apply, jacCn_apply, jacDn_apply, Real.sq_sqrt hn0] using
      TauCeti.Real.jacobiSn_add hk2 y Δ
  have hsub : jacSn (y - Δ) n =
      (jacSn y n * jacCn Δ n * jacDn Δ n - jacSn Δ n * jacCn y n * jacDn y n) /
        (1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2) := by
    have h := TauCeti.Real.jacobiSn_add hk2 y (-Δ)
    rw [← sub_eq_add_neg, Real.sq_sqrt hn0, TauCeti.Real.jacobiSn_neg,
      TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg] at h
    simpa only [jacSn_apply, jacCn_apply, jacDn_apply, neg_sq, mul_neg, neg_mul,
      ← sub_eq_add_neg] using h
  have hsc : jacSn y n ^ 2 + jacCn y n ^ 2 = 1 := jacSn_sq_add_jacCn_sq y n
  have hdn2 : jacDn Δ n ^ 2 = 1 - n * jacSn Δ n ^ 2 := jacDn_sq hn0 hn1.le Δ
  have hdnΔ' : 1 - n * jacSn Δ n ^ 2 ≠ 0 := by
    rw [← hdn2]; exact pow_ne_zero 2 (jacDn_pos hn0 hn1 Δ).ne'
  have hden_eq : 1 - n * jacSn Δ n ^ 2 + n * jacSn Δ n ^ 2 * jacCn y n ^ 2 =
      1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2 := by
    linear_combination (n * jacSn Δ n ^ 2) * hsc
  have hden3 : 1 + (n * jacSn Δ n ^ 2 / (1 - n * jacSn Δ n ^ 2)) * jacCn y n ^ 2 =
      (1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2) / (1 - n * jacSn Δ n ^ 2) := by
    rw [← hden_eq]; field_simp [hdnΔ']
  rw [hadd, hsub, hB, hdn2, hden3]
  field_simp [hdnΔ', hsn, hden]; ring

/-- Real two-kink difference form of `solutionVI` for any real shift `Δ` with `jacSn Δ n ≠ 0`
and `B = n sn^2(Δ, n) / dn^2(Δ, n)` (`Eqs. (1.21), (1.25)`). -/
theorem solutionVI_two_kink {A B β n Δ t : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hB : B = n * jacSn Δ n ^ 2 / jacDn Δ n ^ 2) (hΔ : jacSn Δ n ≠ 0) :
    solutionVI A B β n t =
      A * jacDn Δ n ^ 2 / (2 * jacSn Δ n) * (jacSn (β * t + Δ) n - jacSn (β * t - Δ) n) := by
  have hid := jacCn_mul_jacDn_div_one_add_mul_jacCn_sq hn0 hn1 hB hΔ (y := β * t)
  simp only [solutionVI_apply]
  calc A * jacDn (β * t) n * jacCn (β * t) n / (1 + B * jacCn (β * t) n ^ 2)
      = A * (jacCn (β * t) n * jacDn (β * t) n / (1 + B * jacCn (β * t) n ^ 2)) := by ring
    _ = A * jacDn Δ n ^ 2 / (2 * jacSn Δ n) * (jacSn (β * t + Δ) n - jacSn (β * t - Δ) n) := by
          rw [hid]; ring

/-- For `0 < n < 1`, no real `Δ : ℝ` can achieve `jacSn Δ n ^ 2 = (√n)⁻¹` or
`√n / (1 - √n) = n sn^2(Δ, n) / dn^2(Δ, n)` (`Eq. (1.26)` requires a complex half-period shift). -/
theorem solutionVI_no_real_shift {n Δ : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    jacSn Δ n ^ 2 ≠ (√n)⁻¹ ∧
      √n / (1 - √n) ≠ n * jacSn Δ n ^ 2 / jacDn Δ n ^ 2 := by
  have hsn2_le : jacSn Δ n ^ 2 ≤ 1 := by
    have := sq_nonneg (jacCn Δ n); linarith [jacSn_sq_add_jacCn_sq Δ n]
  have hr0 : 0 < √n := Real.sqrt_pos.mpr hn0
  have hr1 : √n < 1 := Real.sqrt_lt' one_pos |>.mpr (by norm_num; exact hn1)
  have hne1 : jacSn Δ n ^ 2 ≠ (√n)⁻¹ := ne_of_lt (hsn2_le.trans_lt ((one_lt_inv₀ hr0).mpr hr1))
  refine ⟨hne1, fun hB ↦ ?_⟩
  have hdn2 : jacDn Δ n ^ 2 = 1 - n * jacSn Δ n ^ 2 := jacDn_sq hn0.le hn1.le Δ
  have hdn_pos : 0 < 1 - n * jacSn Δ n ^ 2 := hdn2 ▸ pow_pos (jacDn_pos hn0.le hn1 Δ) 2
  have hr1_ne : 1 - √n ≠ 0 := (sub_pos.mpr hr1).ne'
  rw [hdn2] at hB
  have h1 : √n * (1 - n * jacSn Δ n ^ 2) = n * jacSn Δ n ^ 2 * (1 - √n) := by
    have h := congrArg (· * (1 - √n) * (1 - n * jacSn Δ n ^ 2)) hB
    field_simp [hr1_ne, hdn_pos.ne'] at h; linarith
  have hnr : n = √n ^ 2 := (Real.sq_sqrt hn0.le).symm
  have h3 : √n * (1 - √n * jacSn Δ n ^ 2) = 0 := by
    calc √n * (1 - √n * jacSn Δ n ^ 2)
        = √n * (1 - √n ^ 2 * jacSn Δ n ^ 2) - √n ^ 2 * jacSn Δ n ^ 2 * (1 - √n) := by ring
      _ = 0 := by rw [← hnr]; linarith
  have h4 : 1 - √n * jacSn Δ n ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left hr0.ne'
  exact hne1 (by field_simp [hr0.ne']; linarith)

/-- Algebraic two-kink prefactor identity (`Eq. (1.26)` with `√b` replacing the source typo `|b|`):
when `b A^2 = 8 √n β^2 / (1 - √n)^2`, `s^2 = (√n)⁻¹` (`0 < s`), and `d2 = 1 - n s^2`, the
prefactor `A d2 / (2 s)` equals `√(2 n) β / √b` (note `/ |b|` fails whenever `b ≠ 1`). -/
theorem solutionVI_two_kink_coeff {A β n b s d2 : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hb0 : 0 < b) (hβ0 : 0 ≤ β) (hA0 : 0 ≤ A)
    (hb : b * A ^ 2 = 8 * √n * β ^ 2 / (1 - √n) ^ 2)
    (hs0 : 0 < s) (hs : s ^ 2 = (√n)⁻¹) (hd2 : d2 = 1 - n * s ^ 2) :
    A * (d2 / (2 * s)) = √(2 * n) * β / √b := by
  have hr0 : 0 < √n := Real.sqrt_pos.mpr hn0
  have hr1_pos : 0 < 1 - √n := sub_pos.mpr (Real.sqrt_lt' one_pos |>.mpr (by norm_num; exact hn1))
  have hd2' : d2 = 1 - √n := by
    calc d2 = 1 - √n ^ 2 * (√n)⁻¹ := by rw [hd2, hs, Real.sq_sqrt hn0.le]
      _ = 1 - √n * (√n * (√n)⁻¹) := by ring
      _ = 1 - √n := by rw [mul_inv_cancel₀ hr0.ne', mul_one]
  have hsq : (A * (d2 / (2 * s))) ^ 2 = (√(2 * n) * β / √b) ^ 2 := by
    have hA2 : A ^ 2 = 8 * √n * β ^ 2 / (b * (1 - √n) ^ 2) := by
      rw [eq_div_iff (mul_ne_zero hb0.ne' (pow_ne_zero 2 hr1_pos.ne'))]
      calc A ^ 2 * (b * (1 - √n) ^ 2) = (b * A ^ 2) * (1 - √n) ^ 2 := by ring
        _ = 8 * √n * β ^ 2 := by rw [hb]; field_simp [hr1_pos.ne']
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hb0.le,
      div_pow, mul_pow, hA2, hd2', hs]
    field_simp [hb0.ne', hr1_pos.ne', hr0.ne']
    rw [Real.sq_sqrt hn0.le]; ring
  exact (sq_eq_sq₀ (by rw [hd2']; positivity) (by positivity)).mp hsq

/-! ### 8. Solution VII: real `sn / (1 + dn)` periodic pulse (`Eqs. (1.28)–(1.31)`) -/

/-- Solution VII: periodic pulse `θ(t) = A √n sn(β t, n) / (1 + dn(β t, n))` (`Eq. (1.28)`). -/
@[expose] noncomputable def solutionVII (A β n t : ℝ) : ℝ :=
  A * √n * jacSn (β * t) n / (1 + jacDn (β * t) n)

@[simp] theorem solutionVII_apply (A β n t : ℝ) :
    solutionVII A β n t = A * √n * jacSn (β * t) n / (1 + jacDn (β * t) n) := rfl

/-- Solution VII satisfies `θ_{tt} = -a θ + b θ^3` when `2 b A^2 = n β^2` and
`a = (2 - n) β^2 / 2` (repairing missing `n` in `Eq. (1.29)`). -/
theorem solutionVII_ode {A β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hb : 2 * b * A ^ 2 = n * β ^ 2) (ha : a = (2 - n) * β ^ 2 / 2) :
    HasSecondDerivOn (solutionVII A β n)
      (fun t ↦ -a * solutionVII A β n t + b * solutionVII A β n t ^ 3) univ := by
  have hb1 : 2 * b * (A * √n) ^ 2 = n * (1 ^ 2 - 1 + n) * β ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn0]; linear_combination n * hb
  rw [hasSecondDerivOn_iff]
  exact rat_sn_cn_dn_ode (𝕜 := ℝ) (A * √n) 0 (solutionVII A β n)
    (fun t ↦ by
      simp only [solutionVII_apply, Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
      ring)
    hn0 hn1 zero_lt_one hb1 (by simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring) ha

/-- Plane pendulum specialization `b = a / 6` for Solution VII: `A^2 = 6 n / (2 - n)`
(repairing `Eq. (1.30)`). -/
theorem solutionVII_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (hn2 : 2 - n ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A ^ 2 = n * β ^ 2) (ha : a = (2 - n) * β ^ 2 / 2) :
    A ^ 2 = 6 * n / (2 - n) :=
  pendulum_amplitude_general ha0 hn2 hba hb ha

/-- Time period `T(n) = 4 K(n) √(3 n / (a A^2))` of Solution VII (repairing `Eq. (1.31)`). -/
theorem solutionVII_periodic {A β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 < n) (hn1 : n < 1) (hba : b = a / 6) (hb : 2 * b * A ^ 2 = n * β ^ 2) :
    Function.Periodic (solutionVII A β n) (4 * ellipticKM n * √(3 * n / (a * A ^ 2))) :=
  periodic_of_jac_triple (fun s _ d ↦ A * √n * s / (1 + d)) hn0.le hn1
    (elliptic_period_of_rel hβ0 hn0 hba hb)

/-- Counterexample refuting verbatim `Eq. (1.29)` (`2 b A^2 = β^2` instead of `2 b A^2 = n β^2`):
at `n = 9 / 25`, `β = 1`, `a = 41 / 50`, `b = 1 / 2`, `A = 1`, evaluating at `t = K(9 / 25)` gives
`-4 / 15 ≠ -172 / 675`. -/
theorem solutionVII_eq129_counterexample :
    ∃ A β n a b : ℝ, 0 < n ∧ n < 1 ∧ 0 < a ∧ 0 < b ∧
      2 * b * A ^ 2 = β ^ 2 ∧ a = (2 - n) * β ^ 2 / 2 ∧
      ¬ HasSecondDerivOn (solutionVII A β n)
          (fun t ↦ -a * solutionVII A β n t + b * solutionVII A β n t ^ 3) univ := by
  refine ⟨1, 1, 9 / 25, 41 / 50, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun hode ↦ ?_⟩
  have heq := rat_sn_cn_dn_secondDeriv_val (𝕜 := ℝ) (1 * √(9 / 25)) 0 1 1 (9 / 25)
    (by norm_num) (by norm_num) zero_lt_one (solutionVII 1 1 (9 / 25)) _
    (fun t ↦ by
      simp only [solutionVII_apply, Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
      ring)
    hode (ellipticKM (9 / 25))
  obtain ⟨hsnK, hcnK, hdnK⟩ := jac_nine_twentyfifths_K
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_mul, hsnK, hcnK, hdnK,
    solutionVII_apply, sqrt_nine_twentyfifths] at heq
  norm_num at heq

/-! ### 9. Solution VIII: real `cn / (D + dn)` periodic pulse (`Eqs. (1.32)–(1.35)`) -/

/-- Solution VIII: periodic pulse `θ(t) = A √n cn(β t, n) / (D + dn(β t, n))` (`Eq. (1.32)`). -/
@[expose] noncomputable def solutionVIII (A D β n t : ℝ) : ℝ :=
  A * √n * jacCn (β * t) n / (D + jacDn (β * t) n)

@[simp] theorem solutionVIII_apply (A D β n t : ℝ) :
    solutionVIII A D β n t = A * √n * jacCn (β * t) n / (D + jacDn (β * t) n) := rfl

/-- Solution VIII satisfies `θ_{tt} = -a θ + b θ^3` when `0 ≤ n < 1`, `0 < D`, `D^2 = 1 - n`,
`2 b A^2 = n β^2`, and `a = (2 - n) β^2 / 2` (repairing missing `n` in `Eq. (1.33)`). -/
theorem solutionVIII_ode {A D β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (hD0 : 0 < D)
    (hD : D ^ 2 = 1 - n) (hb : 2 * b * A ^ 2 = n * β ^ 2) (ha : a = (2 - n) * β ^ 2 / 2) :
    HasSecondDerivOn (solutionVIII A D β n)
      (fun t ↦ -a * solutionVIII A D β n t + b * solutionVIII A D β n t ^ 3) univ := by
  have hb2 : 2 * b * (A * √n) ^ 2 = n * (1 - D ^ 2) * β ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn0]; linear_combination n * hb + (n * β ^ 2) * hD
  have hc1 : 2 * b * (0 : ℝ) ^ 2 = n * (D ^ 2 - 1 + n) * β ^ 2 := by rw [hD]; ring
  rw [hasSecondDerivOn_iff]
  exact rat_sn_cn_dn_ode (𝕜 := ℝ) 0 (A * √n) (solutionVIII A D β n)
    (fun t ↦ by
      simp only [solutionVIII_apply, Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
      ring)
    hn0 hn1 hD0 hc1 hb2 ha

/-- Plane pendulum specialization `b = a / 6` for Solution VIII: `A^2 = 6 n / (2 - n)`
(repairing `Eq. (1.34)`). -/
theorem solutionVIII_pendulum_amplitude {A β n a b : ℝ} (ha0 : a ≠ 0) (hn2 : 2 - n ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A ^ 2 = n * β ^ 2) (ha : a = (2 - n) * β ^ 2 / 2) :
    A ^ 2 = 6 * n / (2 - n) :=
  pendulum_amplitude_general ha0 hn2 hba hb ha

/-- Time period `T(n) = 4 K(n) √(3 n / (a A^2))` of Solution VIII (repairing `Eq. (1.35)`). -/
theorem solutionVIII_periodic {A D β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 < n) (hn1 : n < 1) (hba : b = a / 6) (hb : 2 * b * A ^ 2 = n * β ^ 2) :
    Function.Periodic (solutionVIII A D β n) (4 * ellipticKM n * √(3 * n / (a * A ^ 2))) :=
  periodic_of_jac_triple (fun _ c d ↦ A * √n * c / (D + d)) hn0.le hn1
    (elliptic_period_of_rel hβ0 hn0 hba hb)

/-- Counterexample refuting verbatim `Eq. (1.33)` (`2 b A^2 = β^2` instead of `2 b A^2 = n β^2`):
at `n = 9 / 25`, `D = 4 / 5`, `β = 1`, `a = 41 / 50`, `b = 1 / 2`, `A = 1`, evaluating at `t = 0`
gives `-4 / 15 ≠ -172 / 675`. -/
theorem solutionVIII_eq133_counterexample :
    ∃ A D β n a b : ℝ, 0 < n ∧ n < 1 ∧ 0 < D ∧ D ^ 2 = 1 - n ∧ 0 < a ∧ 0 < b ∧
      2 * b * A ^ 2 = β ^ 2 ∧ a = (2 - n) * β ^ 2 / 2 ∧
      ¬ HasSecondDerivOn (solutionVIII A D β n)
          (fun t ↦ -a * solutionVIII A D β n t + b * solutionVIII A D β n t ^ 3) univ := by
  refine ⟨1, 4 / 5, 1, 9 / 25, 41 / 50, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun hode ↦ ?_⟩
  have heq := rat_sn_cn_dn_secondDeriv_val (𝕜 := ℝ) 0 (1 * √(9 / 25)) (4 / 5) 1 (9 / 25)
    (by norm_num) (by norm_num) (by norm_num) (solutionVIII 1 (4 / 5) 1 (9 / 25)) _
    (fun t ↦ by
      simp only [solutionVIII_apply, Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
      ring) hode 0
  simp only [Algebra.algebraMap_self, RingHom.id_apply, solutionVIII_apply, mul_zero, jacSn_apply,
    jacCn_apply, jacDn_apply, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiCn_zero,
    TauCeti.Real.jacobiDn_zero, sqrt_nine_twentyfifths] at heq
  norm_num at heq

/-! ### 10. Solution IX: complex PT-invariant `(cn + i sn) / (D + dn)` (`Eqs. (1.36)–(1.39)`) -/

/-- Solution IX: complex PT-invariant pulse
`θ(t) = √n (A cn(β t, n) + i B sn(β t, n)) / (D + dn(β t, n))` (`Eq. (1.36)`). -/
@[expose] noncomputable def solutionIX (A B D β n t : ℝ) : ℂ :=
  (√n : ℂ) * ((A : ℂ) * (jacCn (β * t) n : ℂ) + Complex.I * (B : ℂ) * (jacSn (β * t) n : ℂ)) /
    ((D : ℂ) + (jacDn (β * t) n : ℂ))

@[simp] theorem solutionIX_apply (A B D β n t : ℝ) :
    solutionIX A B D β n t =
      (√n : ℂ) * ((A : ℂ) * (jacCn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (jacSn (β * t) n : ℂ)) /
        ((D : ℂ) + (jacDn (β * t) n : ℂ)) := rfl

/-- Solution IX satisfies `θ_{tt} = -a θ + b θ^3` (`Eq. (1.5)`) when `0 ≤ n < 1`, `0 < D`,
`2 b A^2 = (1 - D^2) β^2`, `2 b B^2 = (1 - D^2 - n) β^2`, and `a = (2 - n) β^2 / 2`
(real positive parameters for `0 < D^2 < 1 - n`, repairing defocusing signs in `Eq. (1.37)`). -/
theorem solutionIX_ode {A B D β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (hD0 : 0 < D)
    (hbA : 2 * b * A ^ 2 = (1 - D ^ 2) * β ^ 2)
    (hbB : 2 * b * B ^ 2 = (1 - D ^ 2 - n) * β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    HasComplexSecondDerivOn (solutionIX A B D β n)
      (fun t ↦ -(a : ℂ) * solutionIX A B D β n t + (b : ℂ) * solutionIX A B D β n t ^ 3) univ := by
  have hB' : 2 * (b : ℂ) * (B : ℂ) ^ 2 = (1 - (D : ℂ) ^ 2 - (n : ℂ)) * (β : ℂ) ^ 2 := by
    exact_mod_cast hbB
  have hc1 : 2 * (b : ℂ) * (Complex.I * (√n : ℂ) * (B : ℂ)) ^ 2 =
      (n : ℂ) * ((D : ℂ) ^ 2 - 1 + (n : ℂ)) * (β : ℂ) ^ 2 := by
    have h1 := complex_two_mul_b_sqrt_mul_sq (b := b) hn0 (B : ℂ)
    linear_combination (2 * (b : ℂ) * ((√n : ℂ) * (B : ℂ)) ^ 2) * Complex.I_sq - h1 -
      (n : ℂ) * hB'
  have hA' : 2 * (b : ℂ) * (A : ℂ) ^ 2 = (1 - (D : ℂ) ^ 2) * (β : ℂ) ^ 2 := by exact_mod_cast hbA
  have hc2 : 2 * (b : ℂ) * ((√n : ℂ) * (A : ℂ)) ^ 2 =
      (n : ℂ) * (1 - (D : ℂ) ^ 2) * (β : ℂ) ^ 2 := by
    rw [complex_two_mul_b_sqrt_mul_sq hn0, hA']; ring
  rw [hasComplexSecondDerivOn_iff]
  exact rat_sn_cn_dn_ode (𝕜 := ℂ) (Complex.I * (√n : ℂ) * (B : ℂ)) ((√n : ℂ) * (A : ℂ))
    (solutionIX A B D β n) (fun t ↦ by simp only [solutionIX_apply, Complex.coe_algebraMap]; ring)
    hn0 hn1 hD0 hc1 hc2 ha

/-- Plane pendulum specialization `b = a / 6` for Solution IX:
`A^2 = 6 (1 - D^2) / (2 - n)` (repairing `Eq. (1.38)`). -/
theorem solutionIX_pendulum_amplitude {A D β n a b : ℝ} (ha0 : a ≠ 0) (hn2 : 2 - n ≠ 0)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (1 - D ^ 2) * β ^ 2) (ha : a = (2 - n) * β ^ 2 / 2) :
    A ^ 2 = 6 * (1 - D ^ 2) / (2 - n) :=
  pendulum_amplitude_general ha0 hn2 hba hbA ha

/-- Time period `T(n) = 4 K(n) √(3 (1 - D^2) / (a A^2))` of Solution IX (repairing `Eq. (1.39)`). -/
theorem solutionIX_periodic {A B D β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hD : D ^ 2 < 1)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (1 - D ^ 2) * β ^ 2) :
    Function.Periodic (solutionIX A B D β n)
      (4 * ellipticKM n * √(3 * (1 - D ^ 2) / (a * A ^ 2))) :=
  periodic_of_jac_triple
    (fun s c d ↦ (√n : ℂ) * ((A : ℂ) * (c : ℂ) + Complex.I * (B : ℂ) * (s : ℂ)) /
      ((D : ℂ) + (d : ℂ))) hn0 hn1 (elliptic_period_of_rel hβ0 (sub_pos.mpr hD) hba hbA)

/-- Counterexample refuting verbatim `Eq. (1.37)` (`D > 1`, `2 b A^2 = (D^2 - 1) β^2`,
`2 b B^2 = (D^2 - 1 + n) β^2`, `a = (1 - 2 n) β^2 / 2`): at `n = 1 / 4`, `D = 2`, `β = 2`,
`a = 1`, `b = 1 / 6`, `A = 6`, `B = √39`, evaluating `Re(θ_{tt}(0))` gives `-11 / 3 ≠ -5 / 6`. -/
theorem solutionIX_eq137_counterexample :
    ∃ A B D β n a b : ℝ, 0 < n ∧ n < 1 / 2 ∧ 1 < D ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2 ∧ 2 * b * B ^ 2 = (D ^ 2 - 1 + n) * β ^ 2 ∧
      a = (1 - 2 * n) * β ^ 2 / 2 ∧
      ¬ HasComplexSecondDerivOn (solutionIX A B D β n)
          (fun t ↦ -(a : ℂ) * solutionIX A B D β n t + (b : ℂ) * solutionIX A B D β n t ^ 3)
          univ := by
  refine ⟨6, √39, 2, 2, 1 / 4, 1, 1 / 6, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, by norm_num, fun hode ↦ ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · have heq := congrArg Complex.re
      (rat_sn_cn_dn_secondDeriv_val (𝕜 := ℂ) (Complex.I * (√(1 / 4) : ℂ) * (√39 : ℂ))
        ((√(1 / 4) : ℂ) * (6 : ℂ)) 2 2 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (solutionIX 6 √39 2 2 (1 / 4)) _
        (fun t ↦ by
          simp only [solutionIX_apply, Complex.coe_algebraMap, Complex.ofReal_ofNat]; ring)
        hode 0)
    simp only [solutionIX_apply, mul_zero, jacSn_apply, jacCn_apply, jacDn_apply,
      TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiDn_zero,
      sqrt_quarter] at heq
    norm_num at heq

/-! ### 11. Solution X: complex PT-invariant `(sn + i cn) / (D + dn)` kink (`Eqs. (1.40)–(1.43)`) -/

/-- Solution X: complex PT-invariant kink
`θ(t) = √n (A sn(β t, n) + i B cn(β t, n)) / (D + dn(β t, n))` (`Eq. (1.40)`). -/
@[expose] noncomputable def solutionX (A B D β n t : ℝ) : ℂ :=
  (√n : ℂ) * ((A : ℂ) * (jacSn (β * t) n : ℂ) + Complex.I * (B : ℂ) * (jacCn (β * t) n : ℂ)) /
    ((D : ℂ) + (jacDn (β * t) n : ℂ))

@[simp] theorem solutionX_apply (A B D β n t : ℝ) :
    solutionX A B D β n t =
      (√n : ℂ) * ((A : ℂ) * (jacSn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (jacCn (β * t) n : ℂ)) /
        ((D : ℂ) + (jacDn (β * t) n : ℂ)) := rfl

/-- Solution X satisfies `θ_{tt} = -a θ + b θ^3` (`Eq. (1.5)`) when `0 ≤ n < 1`, `1 < D`,
`2 b A^2 = (D^2 - 1 + n) β^2`, `2 b B^2 = (D^2 - 1) β^2`, and `a = (2 - n) β^2 / 2`
(repairing extra `n` in `Eq. (1.41)`). -/
theorem solutionX_ode {A B D β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (hD : 1 < D)
    (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1 + n) * β ^ 2)
    (hbB : 2 * b * B ^ 2 = (D ^ 2 - 1) * β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    HasComplexSecondDerivOn (solutionX A B D β n)
      (fun t ↦ -(a : ℂ) * solutionX A B D β n t + (b : ℂ) * solutionX A B D β n t ^ 3) univ := by
  have hA' : 2 * (b : ℂ) * (A : ℂ) ^ 2 = ((D : ℂ) ^ 2 - 1 + (n : ℂ)) * (β : ℂ) ^ 2 := by
    exact_mod_cast hbA
  have hc1 : 2 * (b : ℂ) * ((√n : ℂ) * (A : ℂ)) ^ 2 =
      (n : ℂ) * ((D : ℂ) ^ 2 - 1 + (n : ℂ)) * (β : ℂ) ^ 2 := by
    rw [complex_two_mul_b_sqrt_mul_sq hn0, hA']; ring
  have hB' : 2 * (b : ℂ) * (B : ℂ) ^ 2 = ((D : ℂ) ^ 2 - 1) * (β : ℂ) ^ 2 := by exact_mod_cast hbB
  have hc2 : 2 * (b : ℂ) * (Complex.I * (√n : ℂ) * (B : ℂ)) ^ 2 =
      (n : ℂ) * (1 - (D : ℂ) ^ 2) * (β : ℂ) ^ 2 := by
    have h1 := complex_two_mul_b_sqrt_mul_sq (b := b) hn0 (B : ℂ)
    linear_combination (2 * (b : ℂ) * ((√n : ℂ) * (B : ℂ)) ^ 2) * Complex.I_sq - h1 -
      (n : ℂ) * hB'
  rw [hasComplexSecondDerivOn_iff]
  exact rat_sn_cn_dn_ode (𝕜 := ℂ) ((√n : ℂ) * (A : ℂ)) (Complex.I * (√n : ℂ) * (B : ℂ))
    (solutionX A B D β n) (fun t ↦ by simp only [solutionX_apply, Complex.coe_algebraMap]; ring)
    hn0 hn1 (zero_lt_one.trans hD) hc1 hc2 ha

/-- Plane pendulum specialization `b = a / 6` for Solution X:
`A^2 = 6 (D^2 - 1 + n) / (2 - n)` (repairing `Eq. (1.42)`). -/
theorem solutionX_pendulum_amplitude {A D β n a b : ℝ} (ha0 : a ≠ 0) (hn2 : 2 - n ≠ 0)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1 + n) * β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    A ^ 2 = 6 * (D ^ 2 - 1 + n) / (2 - n) :=
  pendulum_amplitude_general ha0 hn2 hba hbA ha

/-- Time period `T(n) = 4 K(n) √(3 (D^2 - 1 + n) / (a A^2))` of Solution X (`Eq. (1.43)`). -/
theorem solutionX_periodic {A B D β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hD : 1 < D)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1 + n) * β ^ 2) :
    Function.Periodic (solutionX A B D β n)
      (4 * ellipticKM n * √(3 * (D ^ 2 - 1 + n) / (a * A ^ 2))) :=
  periodic_of_jac_triple
    (fun s c d ↦ (√n : ℂ) * ((A : ℂ) * (s : ℂ) + Complex.I * (B : ℂ) * (c : ℂ)) /
      ((D : ℂ) + (d : ℂ))) hn0 hn1 (elliptic_period_of_rel hβ0 (by nlinarith) hba hbA)

/-- Counterexample refuting verbatim `Eq. (1.41)` (`2 b n A^2 = (D^2 - 1 + n) β^2` instead of
`2 b A^2 = (D^2 - 1 + n) β^2`): at `n = 9 / 25`, `D = 2`, `β = 5`, `a = 41 / 2`, `b = 7 / 6`,
`A = 10`, `B = √(225 / 7)`, evaluating `Re(θ_{tt}(K / 5))` gives `-450 / 7 ≠ -375 / 49`. -/
theorem solutionX_eq141_counterexample :
    ∃ A B D β n a b : ℝ, 0 < n ∧ n < 1 ∧ 1 < D ∧ 0 < a ∧ 0 < b ∧
      2 * b * n * A ^ 2 = (D ^ 2 - 1 + n) * β ^ 2 ∧ 2 * b * B ^ 2 = (D ^ 2 - 1) * β ^ 2 ∧
      a = (2 - n) * β ^ 2 / 2 ∧
      ¬ HasComplexSecondDerivOn (solutionX A B D β n)
          (fun t ↦ -(a : ℂ) * solutionX A B D β n t + (b : ℂ) * solutionX A B D β n t ^ 3)
          univ := by
  refine ⟨10, √(225 / 7), 2, 5, 9 / 25, 41 / 2, 7 / 6, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, by norm_num, fun hode ↦ ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · have heq := congrArg Complex.re
      (rat_sn_cn_dn_secondDeriv_val (𝕜 := ℂ) ((√(9 / 25) : ℂ) * ((10 : ℝ) : ℂ))
        (Complex.I * (√(9 / 25) : ℂ) * (√(225 / 7) : ℂ)) 2 5 (9 / 25) (by norm_num) (by norm_num)
        (by norm_num) (solutionX 10 (√(225 / 7)) 2 5 (9 / 25)) _
        (fun t ↦ by simp only [solutionX_apply, Complex.coe_algebraMap]; ring)
        hode (ellipticKM (9 / 25) / 5))
    obtain ⟨hsnK, hcnK, hdnK⟩ := jac_nine_twentyfifths_K
    have hmul : 5 * (ellipticKM (9 / 25) / 5) = ellipticKM (9 / 25) := by ring
    simp only [Complex.coe_algebraMap, hmul, hsnK, hcnK, hdnK, solutionX_apply,
      sqrt_nine_twentyfifths] at heq
    norm_num at heq

/-! ### 12. Solution XI: real mixed-parity `(A sn + B cn) / (D + dn)` (`Eqs. (1.44)–(1.47)`) -/

/-- Solution XI: real mixed-parity superposition
`θ(t) = √n (A sn(β t, n) + B cn(β t, n)) / (D + dn(β t, n))` (`Eq. (1.44)`). -/
@[expose] noncomputable def solutionXI (A B D β n t : ℝ) : ℝ :=
  √n * (A * jacSn (β * t) n + B * jacCn (β * t) n) / (D + jacDn (β * t) n)

@[simp] theorem solutionXI_apply (A B D β n t : ℝ) :
    solutionXI A B D β n t =
      √n * (A * jacSn (β * t) n + B * jacCn (β * t) n) / (D + jacDn (β * t) n) := rfl

/-- Solution XI satisfies `θ_{tt} = -a θ + b θ^3` when `0 ≤ n < 1`, `0 < D`,
`2 b A^2 = (D^2 - 1 + n) β^2`, `2 b B^2 = (1 - D^2) β^2`, and `a = (2 - n) β^2 / 2`
(`Eqs. (1.44)–(1.45)`). -/
theorem solutionXI_ode {A B D β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (hD0 : 0 < D)
    (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1 + n) * β ^ 2)
    (hbB : 2 * b * B ^ 2 = (1 - D ^ 2) * β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    HasSecondDerivOn (solutionXI A B D β n)
      (fun t ↦ -a * solutionXI A B D β n t + b * solutionXI A B D β n t ^ 3) univ := by
  have hbA' : 2 * b * (√n * A) ^ 2 = n * (D ^ 2 - 1 + n) * β ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn0]; linear_combination n * hbA
  have hbB' : 2 * b * (√n * B) ^ 2 = n * (1 - D ^ 2) * β ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn0]; linear_combination n * hbB
  rw [hasSecondDerivOn_iff]
  exact rat_sn_cn_dn_ode (𝕜 := ℝ) (√n * A) (√n * B) (solutionXI A B D β n)
    (fun t ↦ by
      simp only [solutionXI_apply, Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
      ring)
    hn0 hn1 hD0 hbA' hbB' ha

/-- Plane pendulum specialization `b = a / 6` for Solution XI:
`A^2 = 6 (D^2 - 1 + n) / (2 - n)` (`Eq. (1.46)`). -/
theorem solutionXI_pendulum_amplitude {A D β n a b : ℝ} (ha0 : a ≠ 0) (hn2 : 2 - n ≠ 0)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1 + n) * β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    A ^ 2 = 6 * (D ^ 2 - 1 + n) / (2 - n) :=
  pendulum_amplitude_general ha0 hn2 hba hbA ha

/-- Time period `T(n) = 4 K(n) √(3 (D^2 - 1 + n) / (a A^2))` of Solution XI (`Eq. (1.47)`). -/
theorem solutionXI_periodic {A B D β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 ≤ n) (hn1 : n < 1) (hD : 1 - n < D ^ 2)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1 + n) * β ^ 2) :
    Function.Periodic (solutionXI A B D β n)
      (4 * ellipticKM n * √(3 * (D ^ 2 - 1 + n) / (a * A ^ 2))) :=
  periodic_of_jac_triple (fun s c d ↦ √n * (A * s + B * c) / (D + d)) hn0 hn1
    (elliptic_period_of_rel hβ0 (by linarith) hba hbA)

/-! ### 13. Solution XII: complex `(A √n sn + i B dn) / (D + cn)` (`Eqs. (1.48)–(1.51)`) -/

/-- Solution XII: complex PT-invariant periodic solution
`θ(t) = (A √n sn(β t, n) + i B dn(β t, n)) / (D + cn(β t, n))` (`Eq. (1.48)`). -/
@[expose] noncomputable def solutionXII (A B D β n t : ℝ) : ℂ :=
  ((A : ℂ) * (√n : ℂ) * (jacSn (β * t) n : ℂ) + Complex.I * (B : ℂ) * (jacDn (β * t) n : ℂ)) /
    ((D : ℂ) + (jacCn (β * t) n : ℂ))

@[simp] theorem solutionXII_apply (A B D β n t : ℝ) :
    solutionXII A B D β n t =
      ((A : ℂ) * (√n : ℂ) * (jacSn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (jacDn (β * t) n : ℂ)) /
        ((D : ℂ) + (jacCn (β * t) n : ℂ)) := rfl

/-- Solution XII satisfies `θ_{tt} = -a θ + b θ^3` (`Eq. (1.5)`) when `0 ≤ n < 1`, `1 < D`,
`2 n b A^2 = (1 - n + n D^2) β^2`, `2 b B^2 = (D^2 - 1) β^2`, and `a = (2 n - 1) β^2 / 2`
(`Eqs. (1.48)–(1.49)`). -/
theorem solutionXII_ode {A B D β n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (hD : 1 < D)
    (hbA : 2 * n * b * A ^ 2 = (1 - n + n * D ^ 2) * β ^ 2)
    (hbB : 2 * b * B ^ 2 = (D ^ 2 - 1) * β ^ 2)
    (ha : a = (2 * n - 1) * β ^ 2 / 2) :
    HasComplexSecondDerivOn (solutionXII A B D β n)
      (fun t ↦ -(a : ℂ) * solutionXII A B D β n t + (b : ℂ) * solutionXII A B D β n t ^ 3)
      univ := by
  rw [hasComplexSecondDerivOn_iff]
  refine hasFieldSecondDerivOn_rat_lin_comb (𝕜 := ℂ)
    ((A : ℂ) * (√n : ℂ)) (Complex.I * (B : ℂ))
    (fun t ↦ jacSn (β * t) n) (fun t ↦ β * jacCn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3))
    (fun t ↦ jacDn (β * t) n) (fun t ↦ -n * β * jacSn (β * t) n * jacCn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3))
    (fun t ↦ jacCn (β * t) n) (fun t ↦ -β * jacSn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)) D a b
    (solutionXII A B D β n) (fun t ↦ rfl)
    (hasSecondDerivAt_jacSn_scaled hn0 hn1 β) (hasSecondDerivAt_jacDn_scaled hn0 hn1 β)
    (hasSecondDerivAt_jacCn_scaled hn0 hn1 β) (fun _ ↦ add_jacCn_ne_zero hD) fun t ↦ ?_
  have hsc : (jacSn (β * t) n : ℂ) ^ 2 + (jacCn (β * t) n : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacSn_sq_add_jacCn_sq (β * t) n
  have hdn2 : (jacDn (β * t) n : ℂ) ^ 2 = 1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2 := by
    exact_mod_cast jacDn_sq hn0 hn1.le (β * t)
  have h2a : 2 * (a : ℂ) = (2 * (n : ℂ) - 1) * (β : ℂ) ^ 2 := by
    exact_mod_cast show 2 * a = (2 * n - 1) * β ^ 2 by linarith
  have hbAc : 2 * (b : ℂ) * ((A : ℂ) * (√n : ℂ)) ^ 2 =
      (1 - (n : ℂ) + (n : ℂ) * (D : ℂ) ^ 2) * (β : ℂ) ^ 2 := by
    have h1 := complex_two_mul_b_sqrt_mul_sq (b := b) hn0 (A : ℂ)
    have h2 : (n : ℂ) * (2 * (b : ℂ) * (A : ℂ) ^ 2) =
        (1 - (n : ℂ) + (n : ℂ) * (D : ℂ) ^ 2) * (β : ℂ) ^ 2 := by
      exact_mod_cast show n * (2 * b * A ^ 2) = (1 - n + n * D ^ 2) * β ^ 2 by linarith
    linear_combination h1 + h2
  have hbBc : 2 * (b : ℂ) * (Complex.I * (B : ℂ)) ^ 2 = (1 - (D : ℂ) ^ 2) * (β : ℂ) ^ 2 := by
    have h : 2 * (b : ℂ) * (B : ℂ) ^ 2 = ((D : ℂ) ^ 2 - 1) * (β : ℂ) ^ 2 := by exact_mod_cast hbB
    linear_combination (2 * (b : ℂ) * (B : ℂ) ^ 2) * Complex.I_sq - h
  have halg := rat_sn_dn_cn_alg (c₁ := (A : ℂ) * (√n : ℂ)) (c₂ := Complex.I * (B : ℂ))
    (D := (D : ℂ)) (β := (β : ℂ)) (n := (n : ℂ)) hsc hdn2
  dsimp only at halg ⊢
  push_cast
  set S := (jacSn (β * t) n : ℂ)
  set Dn := (jacDn (β * t) n : ℂ)
  set Q := (D : ℂ) + (jacCn (β * t) n : ℂ)
  linear_combination halg + (((A : ℂ) * (√n : ℂ) * S + Complex.I * (B : ℂ) * Dn) * Q ^ 2) * h2a -
    ((A : ℂ) * (√n : ℂ) * S ^ 3 + 3 * (Complex.I * (B : ℂ)) * S ^ 2 * Dn) * hbAc -
    (3 * ((A : ℂ) * (√n : ℂ)) * S * Dn ^ 2 + Complex.I * (B : ℂ) * Dn ^ 3) * hbBc

/-- Plane pendulum specialization `b = a / 6` for Solution XII (`1 / 2 < n < 1`):
`A^2 = 6 (n D^2 + 1 - n) / (n (2 n - 1))` (`Eq. (1.50)`). -/
theorem solutionXII_pendulum_amplitude {A D β n a b : ℝ} (ha0 : a ≠ 0) (hn0 : n ≠ 0)
    (hn : 2 * n - 1 ≠ 0) (hba : b = a / 6)
    (hbA : 2 * n * b * A ^ 2 = (1 - n + n * D ^ 2) * β ^ 2)
    (ha : a = (2 * n - 1) * β ^ 2 / 2) :
    A ^ 2 = 6 * (n * D ^ 2 + 1 - n) / (n * (2 * n - 1)) := by
  have hbA' : 2 * b * (n * A ^ 2) = (1 - n + n * D ^ 2) * β ^ 2 := by linear_combination hbA
  have h := pendulum_amplitude_general (A2 := n * A ^ 2) (β2 := β ^ 2) ha0 hn hba hbA' ha
  rw [eq_div_iff (mul_ne_zero hn0 hn)]
  linear_combination (eq_div_iff hn).mp h

/-- Time period `T(n) = 4 K(n) √(3 (1 - n + n D^2) / (a n A^2))` of Solution XII (`Eq. (1.51)`). -/
theorem solutionXII_periodic {A B D β n a b : ℝ} (hβ0 : 0 < β)
    (hn0 : 0 < n) (hn1 : n < 1)
    (hba : b = a / 6) (hbA : 2 * n * b * A ^ 2 = (1 - n + n * D ^ 2) * β ^ 2) :
    Function.Periodic (solutionXII A B D β n)
      (4 * ellipticKM n * √(3 * (1 - n + n * D ^ 2) / (a * n * A ^ 2))) :=
  periodic_of_jac_triple
    (fun s c d ↦ ((A : ℂ) * (√n : ℂ) * (s : ℂ) + Complex.I * (B : ℂ) * (d : ℂ)) /
      ((D : ℂ) + (c : ℂ))) hn0.le hn1 (by
    have hbA' : 2 * b * (n * A ^ 2) = (1 - n + n * D ^ 2) * β ^ 2 := by linear_combination hbA
    simpa only [mul_assoc] using elliptic_period_of_rel (d := 1 - n + n * D ^ 2)
      (A2 := n * A ^ 2) (K := ellipticKM n) hβ0 (by nlinarith [sq_nonneg D]) hba hbA')

end Papers.arxiv_2512_12169
