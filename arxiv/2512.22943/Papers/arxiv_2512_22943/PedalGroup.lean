module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2512_22943.PedalTransform

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Cyclic Pedal Group, Polar Contact Coordinates, and Sophus Lie's Continuous Contact Flow

Formalization of the concluding part of Section 3 of Alexey Remizov, *A Note on the Legendre
Transformation* (`arXiv:2512.22943v3`, `Legendre.tex`, lines 602–645), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2512_22943.polarToJet`,
  `Papers.arxiv_2512_22943.pedalTransformFun_polarToJet_coords`,
  `Papers.arxiv_2512_22943.pedalTransformFun_polarToJet_slope`.
- `Papers.arxiv_2512_22943.errata_pedal_polar_sign_flip`,
  `Papers.arxiv_2512_22943.errata_pedal_polar_opposite_psi`.
- `Papers.arxiv_2512_22943.polarPedalPow`, `Papers.arxiv_2512_22943.polarPedalSignedPow`,
  `Papers.arxiv_2512_22943.pedalTransformFun_iter_injective`,
  `Papers.arxiv_2512_22943.polarPedalPow_injective_int`.
- `Papers.arxiv_2512_22943.polarSector`, `Papers.arxiv_2512_22943.polarContactForm`,
  `Papers.arxiv_2512_22943.liePedalFlow`,
  `Papers.arxiv_2512_22943.isContactomorphism_liePedalFlow`.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 3, lines 602–645):
  - Eq. `\eqref{APP5-4}` (lines 612–624): `polarToJet`, `pedalTransformFun_polarToJet_coords`,
    `pedalTransformFun_polarToJet_norm_of_nonneg`, `pedalTransformFun_polarToJet_slope`.
  - Eq. `\eqref{APP5-5}` & infinitude of `{𝒫^n}` (lines 604–608, 625–633):
    `pedalTransformFun_polarToJet_neg_sin`, `pedalTransformFun_polarToJet_pos_sin`,
    `polarPedalPow`, `polarPedalSignedPow`, `pedalTransformFun_iter_polarToJet`,
    `pedalTransformInvFun_iter_polarToJet`, `polarPedalPow_injective_int`,
    `pedalTransformFun_iter_injective`.
  - Continuous contact group (lines 635–638): `polarSector`, `polarContactForm`,
    `isContactForm_polarContactForm`, `mpullback_polarChartToJet_jetContactForm`, `liePedalFlow`,
    `liePedalFlow_add`, `liePedalFlow_injective`, `isContactomorphism_liePedalFlow`.

## Formalization notes

- `Legendre.tex:616–631` (`arXiv:2512.22943v3`, `\eqref{APP5-4}` and `\eqref{APP5-5}`):
  (1) when `sin ψ > 0`, `(X̄, Ȳ) = (-r sin ψ) • (cos(φ - (ψ + π/2)), sin(φ - (ψ + π/2)))` differs
  by a half-turn (`-1`) from `(R cos Φ, R sin Φ)` with `R = r |sin ψ|` and `Φ = φ - (ψ + π/2)`
  (`errata_pedal_polar_sign_flip`); and (2) the opposite-order difference `Ψ = arctan P̄ - Φ` in
  `\eqref{APP5-4}` satisfies `tan Ψ = -tan ψ` rather than `Ψ = ψ`, whereas the same-order
  difference `Φ - arctan P̄` preserves `tan ψ` (`errata_pedal_polar_opposite_psi`, repaired by
  `pedalTransformFun_polarToJet_neg_sin`, `pedalTransformFun_polarToJet_pos_sin`, and
  `polarToJet_polarPedalSignedPow_succ`).
-/

public section

noncomputable section

open Filter TopologicalSpace
open scoped ContDiff Manifold Real Topology

namespace Papers.arxiv_2512_22943

/-! ### Section 1: Polar-Angle Contact Coordinates and Exact One-Step Identities -/

/-- Polar-angle map `(r, φ, ψ) ↦ (r cos φ, r sin φ, tan (φ - ψ))` into `J¹ = ℝ × ℝ × ℝ`. -/
def polarToJet (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.1 * Real.cos u.2.1, u.1 * Real.sin u.2.1, Real.tan (u.2.1 - u.2.2))

/-- Unapplied definition of `polarToJet`. -/
theorem polarToJet_def : polarToJet = fun u : ℝ × ℝ × ℝ ↦
    (u.1 * Real.cos u.2.1, u.1 * Real.sin u.2.1, Real.tan (u.2.1 - u.2.2)) := by rfl

/-- Evaluation of `polarToJet` at `u = (r, φ, ψ)`. -/
theorem polarToJet_apply (u : ℝ × ℝ × ℝ) : polarToJet u =
    (u.1 * Real.cos u.2.1, u.1 * Real.sin u.2.1, Real.tan (u.2.1 - u.2.2)) := by rfl

/-- First (`x`) coordinate of `polarToJet`. -/
@[simp, grind =] theorem polarToJet_fst (u : ℝ × ℝ × ℝ) :
    (polarToJet u).1 = u.1 * Real.cos u.2.1 := by rfl

/-- Second (`y`) coordinate of `polarToJet`. -/
@[simp, grind =] theorem polarToJet_snd_fst (u : ℝ × ℝ × ℝ) :
    (polarToJet u).2.1 = u.1 * Real.sin u.2.1 := by rfl

/-- Third (`p`) coordinate of `polarToJet`. -/
@[simp, grind =] theorem polarToJet_snd_snd (u : ℝ × ℝ × ℝ) :
    (polarToJet u).2.2 = Real.tan (u.2.1 - u.2.2) := by rfl

/-- On `-(π / 2) < φ - ψ < π / 2`, `ψ` is recovered via `φ - arctan p = ψ`. -/
theorem polarToJet_sub_arctan_eq (r φ ψ : ℝ)
    (hlo : -(Real.pi / 2) < φ - ψ) (hhi : φ - ψ < Real.pi / 2) :
    φ - Real.arctan (polarToJet (r, φ, ψ)).2.2 = ψ := by
  rw [polarToJet_snd_snd, Real.arctan_tan hlo hhi]; ring

private lemma polarToJet_one_add_tan_sq {φ ψ : ℝ} (hcos : Real.cos (φ - ψ) ≠ 0) :
    1 + Real.tan (φ - ψ) ^ 2 = 1 / Real.cos (φ - ψ) ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]
  linear_combination Real.sin_sq_add_cos_sq (φ - ψ)

private lemma polarToJet_xp_sub_y (r : ℝ) {φ ψ : ℝ} (hcos : Real.cos (φ - ψ) ≠ 0) :
    (polarToJet (r, φ, ψ)).1 * (polarToJet (r, φ, ψ)).2.2 - (polarToJet (r, φ, ψ)).2.1 =
      -r * Real.sin ψ / Real.cos (φ - ψ) := by
  rw [polarToJet_fst, polarToJet_snd_fst, polarToJet_snd_snd, Real.tan_eq_sin_div_cos]
  have hsin : Real.sin ψ = Real.sin φ * Real.cos (φ - ψ) - Real.cos φ * Real.sin (φ - ψ) := by
    rw [← Real.sin_sub]; ring_nf
  field_simp [hcos]; rw [hsin]; ring

private lemma polarToJet_slope_denom (r : ℝ) {φ ψ : ℝ} (hcos : Real.cos (φ - ψ) ≠ 0) :
    2 * (polarToJet (r, φ, ψ)).1 * (polarToJet (r, φ, ψ)).2.2 +
        (polarToJet (r, φ, ψ)).2.1 * ((polarToJet (r, φ, ψ)).2.2 ^ 2 - 1) =
      r * Real.sin (φ - 2 * ψ) / Real.cos (φ - ψ) ^ 2 := by
  set θ := φ - ψ
  rw [polarToJet_fst, polarToJet_snd_fst, polarToJet_snd_snd, show φ - ψ = θ from rfl,
    Real.tan_eq_sin_div_cos]
  have harg : Real.sin (φ - 2 * ψ) = 2 * Real.sin θ * Real.cos θ * Real.cos φ -
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.sin φ := by
    rw [show φ - 2 * ψ = 2 * θ - φ by dsimp [θ]; ring, Real.sin_sub, Real.sin_two_mul,
      Real.cos_two_mul']
  dsimp only; rw [harg]; field_simp [hcos]; ring

private lemma polarToJet_slope_numer (r : ℝ) {φ ψ : ℝ} (hcos : Real.cos (φ - ψ) ≠ 0) :
    (polarToJet (r, φ, ψ)).1 * ((polarToJet (r, φ, ψ)).2.2 ^ 2 - 1) -
        2 * (polarToJet (r, φ, ψ)).2.2 * (polarToJet (r, φ, ψ)).2.1 =
      -r * Real.cos (φ - 2 * ψ) / Real.cos (φ - ψ) ^ 2 := by
  set θ := φ - ψ
  rw [polarToJet_fst, polarToJet_snd_fst, polarToJet_snd_snd, show φ - ψ = θ from rfl,
    Real.tan_eq_sin_div_cos]
  have harg : Real.cos (φ - 2 * ψ) = (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.cos φ +
      2 * Real.sin θ * Real.cos θ * Real.sin φ := by
    rw [show φ - 2 * ψ = 2 * θ - φ by dsimp [θ]; ring, Real.cos_sub, Real.sin_two_mul,
      Real.cos_two_mul']
  dsimp only; rw [harg]; field_simp [hcos]; ring

/-- Exact Cartesian planar formula for `pedalTransformFun (polarToJet (r, φ, ψ))` when
`cos (φ - ψ) ≠ 0`: signed radius `-r sin ψ` at angle `φ - (ψ + π / 2)`. -/
theorem pedalTransformFun_polarToJet_coords (r : ℝ) {φ ψ : ℝ} (hcos : Real.cos (φ - ψ) ≠ 0) :
    ((pedalTransformFun (polarToJet (r, φ, ψ))).1,
        (pedalTransformFun (polarToJet (r, φ, ψ))).2.1) =
      (-r * Real.sin ψ * Real.cos (φ - (ψ + Real.pi / 2)),
        -r * Real.sin ψ * Real.sin (φ - (ψ + Real.pi / 2))) := by
  have hY := polarToJet_xp_sub_y r hcos
  have hS := polarToJet_one_add_tan_sq hcos
  have harg : φ - (ψ + Real.pi / 2) = (φ - ψ) - Real.pi / 2 := by ring
  ext <;> dsimp only
  · rw [pedalTransformFun_fst, hY, polarToJet_snd_snd, hS, harg, Real.cos_sub_pi_div_two,
      Real.tan_eq_sin_div_cos]
    field_simp [hcos]
  · rw [pedalTransformFun_snd_fst, hY, polarToJet_snd_snd, hS, harg, Real.sin_sub_pi_div_two]
    field_simp [hcos]

/-- Exact Euclidean norm of `(X̄, Ȳ)` for `polarToJet (r, φ, ψ)` when `cos (φ - ψ) ≠ 0`. -/
theorem pedalTransformFun_polarToJet_norm (r : ℝ) {φ ψ : ℝ} (hcos : Real.cos (φ - ψ) ≠ 0) :
    Real.sqrt ((pedalTransformFun (polarToJet (r, φ, ψ))).1 ^ 2 +
        (pedalTransformFun (polarToJet (r, φ, ψ))).2.1 ^ 2) = |r| * |Real.sin ψ| := by
  have hc := pedalTransformFun_polarToJet_coords r hcos
  have hx := congrArg Prod.fst hc; have hy := congrArg Prod.snd hc; dsimp only at hx hy
  have hsq : (pedalTransformFun (polarToJet (r, φ, ψ))).1 ^ 2 +
      (pedalTransformFun (polarToJet (r, φ, ψ))).2.1 ^ 2 = (r * Real.sin ψ) ^ 2 := by
    rw [hx, hy]
    linear_combination (r * Real.sin ψ) ^ 2 * Real.sin_sq_add_cos_sq (φ - (ψ + Real.pi / 2))
  rw [hsq, Real.sqrt_sq_eq_abs, abs_mul]

/-- For `0 ≤ r` and `cos (φ - ψ) ≠ 0`, the pedal distance from the pole equals `r * |sin ψ|`. -/
theorem pedalTransformFun_polarToJet_norm_of_nonneg {r φ ψ : ℝ}
    (hr : 0 ≤ r) (hcos : Real.cos (φ - ψ) ≠ 0) :
    Real.sqrt ((pedalTransformFun (polarToJet (r, φ, ψ))).1 ^ 2 +
        (pedalTransformFun (polarToJet (r, φ, ψ))).2.1 ^ 2) = r * |Real.sin ψ| := by
  rw [pedalTransformFun_polarToJet_norm r hcos, abs_of_nonneg hr]

/-- Polar characterization of membership in `pedalDomain` when `cos (φ - ψ) ≠ 0`. -/
theorem polarToJet_mem_pedalDomain_iff {r φ ψ : ℝ} (hcos : Real.cos (φ - ψ) ≠ 0) :
    polarToJet (r, φ, ψ) ∈ pedalDomain ↔
      r ≠ 0 ∧ Real.sin ψ ≠ 0 ∧ Real.sin (φ - 2 * ψ) ≠ 0 := by
  rw [mem_pedalDomain, polarToJet_xp_sub_y r hcos, polarToJet_slope_denom r hcos,
    div_ne_zero_iff, div_ne_zero_iff]
  have hc2 : Real.cos (φ - ψ) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  simp only [mul_ne_zero_iff, neg_ne_zero]; tauto

/-- Exact slope identity for `pedalTransformFun (polarToJet (r, φ, ψ))` when `r ≠ 0`,
`cos (φ - ψ) ≠ 0`, and `sin (φ - 2 * ψ) ≠ 0`. -/
theorem pedalTransformFun_polarToJet_slope {r φ ψ : ℝ}
    (hr : r ≠ 0) (hcos : Real.cos (φ - ψ) ≠ 0) (hsin2 : Real.sin (φ - 2 * ψ) ≠ 0) :
    (pedalTransformFun (polarToJet (r, φ, ψ))).2.2 = Real.tan (φ - 2 * ψ - Real.pi / 2) := by
  rw [pedalTransformFun_snd_snd, polarToJet_slope_numer r hcos, polarToJet_slope_denom r hcos,
    Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two,
    div_eq_div_iff (div_ne_zero (mul_ne_zero hr hsin2) (pow_ne_zero 2 hcos)) hsin2]
  ring

/-! ### Section 2: Discrepancy Counterexamples to the Literal Polar Formulas -/

/-- Counterexample for `sin ψ > 0`: at `(r, φ, ψ) = (1, π / 2, π / 2)` (`q = (0, 1, 0)` on
`y = x² + 1`), `pedalTransformFun q = (0, 1, 0)`, whereas `R = r |sin ψ| = 1` and
`Φ = φ - (ψ + π / 2) = -π / 2` give `(R cos Φ, R sin Φ) = (0, -1) ≠ (0, 1)`. -/
theorem errata_pedal_polar_sign_flip :
    legendrianLift (fun x : ℝ ↦ x) (fun x : ℝ ↦ x ^ 2 + 1) 0 = (0, 1, 0) ∧
      polarToJet (1, Real.pi / 2, Real.pi / 2) = (0, 1, 0) ∧
      ((0, 1, 0) : ℝ × ℝ × ℝ) ∈ pedalDomain ∧
      Real.pi / 2 - Real.arctan (0 : ℝ) = Real.pi / 2 ∧
      pedalTransformFun (0, 1, 0) = (0, 1, 0) ∧
      let R := (1 : ℝ) * |Real.sin (Real.pi / 2)|
      let Φ := Real.pi / 2 - (Real.pi / 2 + Real.pi / 2)
      (R * Real.cos Φ, R * Real.sin Φ) = (0, -1) ∧
        (R * Real.cos Φ, R * Real.sin Φ) ≠
          ((pedalTransformFun (0, 1, 0)).1, (pedalTransformFun (0, 1, 0)).2.1) := by
  have hd : deriv (fun x : ℝ ↦ x ^ 2 + 1) 0 = 0 := by
    have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).add_const (1 : ℝ)
    simp [h.deriv]
  have hΦ : Real.pi / 2 - (Real.pi / 2 + Real.pi / 2) = -(Real.pi / 2) := by ring
  refine ⟨by rw [legendrianLift_apply, hd, deriv_id'']; norm_num,
    by rw [polarToJet_apply, sub_self]; simp, by rw [mem_pedalDomain]; norm_num, by simp,
    by rw [pedalTransformFun_apply]; norm_num, by rw [hΦ]; simp, ?_⟩
  rw [hΦ, pedalTransformFun_apply]
  intro h; have h2 := congrArg Prod.snd h; simp at h2; norm_num at h2

/-- Counterexample for `sin ψ < 0`: at `(r, φ, ψ) = (1, 0, -π / 4)` (`q = (1, 0, 1)` on
`y = (x² - 1) / 2`), `(R cos Φ, R sin Φ) = (1 / 2, -1 / 2)` matches `(X̄, Ȳ)`, yet
`Ψ = arctan P̄ - Φ = π / 4` satisfies `Ψ = -ψ ≠ ψ` (and `tan Ψ ≠ tan ψ`), while
`Φ - arctan P̄ = -π / 4 = ψ` holds. -/
theorem errata_pedal_polar_opposite_psi :
    legendrianLift (fun x : ℝ ↦ x) (fun x : ℝ ↦ (x ^ 2 - 1) / 2) 1 = (1, 0, 1) ∧
      polarToJet (1, 0, -Real.pi / 4) = (1, 0, 1) ∧
      ((1, 0, 1) : ℝ × ℝ × ℝ) ∈ pedalDomain ∧
      Real.sin (-Real.pi / 4) < 0 ∧
      0 - Real.arctan (1 : ℝ) = -Real.pi / 4 ∧
      pedalTransformFun (1, 0, 1) = (1 / 2, -1 / 2, 0) ∧
      let R := (1 : ℝ) * |Real.sin (-Real.pi / 4)|
      let Φ := (0 : ℝ) - (-Real.pi / 4 + Real.pi / 2)
      let Pbar := (pedalTransformFun (1, 0, 1)).2.2
      (R * Real.cos Φ, R * Real.sin Φ) = (1 / 2, -1 / 2) ∧
        Real.arctan Pbar - Φ = Real.pi / 4 ∧
        Real.arctan Pbar - Φ ≠ -Real.pi / 4 ∧
        Real.tan (Real.arctan Pbar - Φ) ≠ Real.tan (-Real.pi / 4) ∧
        Φ - Real.arctan Pbar = -Real.pi / 4 := by
  have hd : deriv (fun x : ℝ ↦ (x ^ 2 - 1) / 2) 1 = 1 := by
    have h : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) / 2) ((2 * (1 : ℝ)) / 2) 1 := by
      simpa using (((hasDerivAt_id' (1 : ℝ)).pow 2).sub_const (1 : ℝ)).div_const (2 : ℝ)
    simp [h.deriv]
  have hs4 : Real.sin (-Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_four]
  have hc4 : Real.cos (-Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_four]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  refine ⟨by rw [legendrianLift_apply, hd, deriv_id'']; norm_num, ?_,
    by rw [mem_pedalDomain]; norm_num, by linarith, by rw [Real.arctan_one]; ring,
    by rw [pedalTransformFun_apply]; norm_num, ?_⟩
  · rw [polarToJet_apply, show (0 : ℝ) - -Real.pi / 4 = Real.pi / 4 by ring]
    simp [Real.tan_pi_div_four]
  · dsimp only
    have hΦ : (0 : ℝ) - (-Real.pi / 4 + Real.pi / 2) = -Real.pi / 4 := by ring
    have hP : (pedalTransformFun (1, 0, 1)).2.2 = 0 := by rw [pedalTransformFun_snd_snd]; norm_num
    rw [hΦ, hP, Real.arctan_zero, hs4, hc4, abs_neg, abs_of_pos hpos, one_mul]
    refine ⟨?_, by ring, fun h ↦ by linarith [Real.pi_pos], ?_, by ring⟩
    · ext <;> dsimp only
      · linear_combination hsq2 / 4
      · linear_combination -hsq2 / 4
    · rw [show (0 : ℝ) - -Real.pi / 4 = Real.pi / 4 by ring, neg_div, Real.tan_neg,
        Real.tan_pi_div_four]
      norm_num

/-! ### Section 3: Repaired Polar Law, Integer Pedal Iterates, and Infinitude -/

private lemma tan_sub_arctan_eq (Φ P : ℝ) :
    Real.tan (Φ - Real.arctan P) =
      (Real.sin Φ - P * Real.cos Φ) / (Real.cos Φ + P * Real.sin Φ) := by
  set β := Real.arctan P
  have hc : Real.cos β ≠ 0 := ne_of_gt (Real.cos_arctan_pos P)
  have hs : Real.sin β = P * Real.cos β :=
    (div_eq_iff hc).mp (by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan])
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, hs,
    show Real.sin Φ * Real.cos β - Real.cos Φ * (P * Real.cos β) =
      Real.cos β * (Real.sin Φ - P * Real.cos Φ) by ring,
    show Real.cos Φ * Real.cos β + Real.sin Φ * (P * Real.cos β) =
      Real.cos β * (Real.cos Φ + P * Real.sin Φ) by ring,
    mul_div_mul_left _ _ hc]

private lemma tan_sub_arctan_tan_sub_pi_div_two {Φ α : ℝ} (hsin : Real.sin α ≠ 0) :
    Real.tan (Φ - Real.arctan (Real.tan (α - Real.pi / 2))) =
      Real.cos (Φ - α) / (-Real.sin (Φ - α)) := by
  rw [tan_sub_arctan_eq, Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two,
    Real.cos_sub_pi_div_two, ← mul_div_mul_left _ _ hsin,
    show Real.sin α * (Real.sin Φ - (-Real.cos α / Real.sin α) * Real.cos Φ) =
      Real.cos (Φ - α) by rw [Real.cos_sub]; field_simp [hsin]; ring,
    show Real.sin α * (Real.cos Φ + (-Real.cos α / Real.sin α) * Real.sin Φ) =
      -Real.sin (Φ - α) by rw [Real.sin_sub]; field_simp [hsin]; ring]

/-- Repaired one-step polar pedal law on `0 < r`, `sin ψ < 0`, `cos (φ - ψ) ≠ 0`. -/
theorem pedalTransformFun_polarToJet_neg_sin {r φ ψ : ℝ}
    (hr : 0 < r) (hcos : Real.cos (φ - ψ) ≠ 0) (hsin : Real.sin ψ < 0) :
    let qbar := pedalTransformFun (polarToJet (r, φ, ψ))
    let R := r * |Real.sin ψ|
    let Φ := φ - (ψ + Real.pi / 2)
    (qbar.1, qbar.2.1) = (R * Real.cos Φ, R * Real.sin Φ) ∧
      (Real.sin (φ - 2 * ψ) ≠ 0 →
        Real.tan (Φ - Real.arctan qbar.2.2) = Real.tan ψ ∧
          Real.tan (Real.arctan qbar.2.2 - Φ) = -Real.tan ψ) := by
  dsimp only; refine ⟨?_, fun hsin2 ↦ ?_⟩
  · rw [pedalTransformFun_polarToJet_coords r hcos, abs_of_neg hsin]; ext <;> dsimp only <;> ring
  · rw [pedalTransformFun_polarToJet_slope (ne_of_gt hr) hcos hsin2]
    have htan : Real.tan (φ - (ψ + Real.pi / 2) -
        Real.arctan (Real.tan (φ - 2 * ψ - Real.pi / 2))) = Real.tan ψ := by
      rw [tan_sub_arctan_tan_sub_pi_div_two hsin2,
        show φ - (ψ + Real.pi / 2) - (φ - 2 * ψ) = ψ - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, neg_neg, Real.tan_eq_sin_div_cos]
    exact ⟨htan, by rw [show Real.arctan (Real.tan (φ - 2 * ψ - Real.pi / 2)) -
      (φ - (ψ + Real.pi / 2)) = -(φ - (ψ + Real.pi / 2) -
        Real.arctan (Real.tan (φ - 2 * ψ - Real.pi / 2))) by ring, Real.tan_neg, htan]⟩

/-- Repaired one-step polar pedal law on `0 < r`, `0 < sin ψ`, `cos (φ - ψ) ≠ 0` with shifted
polar angle `Φ = φ - (ψ - π / 2)`. -/
theorem pedalTransformFun_polarToJet_pos_sin {r φ ψ : ℝ}
    (hr : 0 < r) (hcos : Real.cos (φ - ψ) ≠ 0) (hsin : 0 < Real.sin ψ) :
    let qbar := pedalTransformFun (polarToJet (r, φ, ψ))
    let R := r * |Real.sin ψ|
    let Φ := φ - (ψ - Real.pi / 2)
    (qbar.1, qbar.2.1) = (R * Real.cos Φ, R * Real.sin Φ) ∧
      (Real.sin (φ - 2 * ψ) ≠ 0 → Real.tan (Φ - Real.arctan qbar.2.2) = Real.tan ψ) := by
  dsimp only
  have hshift : φ - (ψ - Real.pi / 2) = (φ - (ψ + Real.pi / 2)) + Real.pi := by ring
  refine ⟨?_, fun hsin2 ↦ ?_⟩
  · rw [pedalTransformFun_polarToJet_coords r hcos, abs_of_pos hsin, hshift, Real.cos_add_pi,
      Real.sin_add_pi]
    ext <;> dsimp only <;> ring
  · rw [pedalTransformFun_polarToJet_slope (ne_of_gt hr) hcos hsin2,
      tan_sub_arctan_tan_sub_pi_div_two hsin2,
      show φ - (ψ - Real.pi / 2) - (φ - 2 * ψ) = ψ + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_div_neg_eq, Real.tan_eq_sin_div_cos]

/-- Polar iterate map `(r, φ, ψ) ↦ (r |sin ψ|^n, φ - n (ψ + π / 2), ψ)` for `n : ℤ`. -/
def polarPedalPow (n : ℤ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.1 * |Real.sin u.2.2| ^ n, u.2.1 - (n : ℝ) * (u.2.2 + Real.pi / 2), u.2.2)

/-- Unapplied definition of `polarPedalPow`. -/
theorem polarPedalPow_def (n : ℤ) : polarPedalPow n = fun u : ℝ × ℝ × ℝ ↦
    (u.1 * |Real.sin u.2.2| ^ n, u.2.1 - (n : ℝ) * (u.2.2 + Real.pi / 2), u.2.2) := by rfl

/-- Evaluation of `polarPedalPow n` at `u = (r, φ, ψ)`. -/
theorem polarPedalPow_apply (n : ℤ) (u : ℝ × ℝ × ℝ) : polarPedalPow n u =
    (u.1 * |Real.sin u.2.2| ^ n, u.2.1 - (n : ℝ) * (u.2.2 + Real.pi / 2), u.2.2) := by rfl

/-- First (`R`) coordinate of `polarPedalPow`. -/
@[simp, grind =] theorem polarPedalPow_fst (n : ℤ) (u : ℝ × ℝ × ℝ) :
    (polarPedalPow n u).1 = u.1 * |Real.sin u.2.2| ^ n := by rfl

/-- Second (`Φ`) coordinate of `polarPedalPow`. -/
@[simp, grind =] theorem polarPedalPow_snd_fst (n : ℤ) (u : ℝ × ℝ × ℝ) :
    (polarPedalPow n u).2.1 = u.2.1 - (n : ℝ) * (u.2.2 + Real.pi / 2) := by rfl

/-- Third (`ψ`) coordinate of `polarPedalPow`. -/
@[simp, grind =] theorem polarPedalPow_snd_snd (n : ℤ) (u : ℝ × ℝ × ℝ) :
    (polarPedalPow n u).2.2 = u.2.2 := by rfl

/-- Identity law for `polarPedalPow` at `n = 0`. -/
@[simp] theorem polarPedalPow_zero (u : ℝ × ℝ × ℝ) : polarPedalPow 0 u = u := by
  rcases u with ⟨r, φ, ψ⟩; ext <;> simp

/-- Group composition law for `polarPedalPow` whenever `sin ψ ≠ 0`. -/
theorem polarPedalPow_add (m n : ℤ) {u : ℝ × ℝ × ℝ} (hsin : Real.sin u.2.2 ≠ 0) :
    polarPedalPow m (polarPedalPow n u) = polarPedalPow (m + n) u := by
  have habs : |Real.sin u.2.2| ≠ 0 := abs_ne_zero.mpr hsin
  ext
  · simp only [polarPedalPow_fst, polarPedalPow_snd_snd, mul_assoc, ← zpow_add₀ habs,
      add_comm m n]
  · simp only [polarPedalPow_snd_fst, polarPedalPow_snd_snd, Int.cast_add]; ring
  · rfl

/-- Signed-radius polar iterate `(r, φ, ψ) ↦ (r (-sin ψ)^n, φ - n (ψ + π / 2), ψ)` intertwining
`pedalTransformFun` across both signs of `sin ψ`. -/
def polarPedalSignedPow (n : ℤ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.1 * (-Real.sin u.2.2) ^ n, u.2.1 - (n : ℝ) * (u.2.2 + Real.pi / 2), u.2.2)

/-- Unapplied definition of `polarPedalSignedPow`. -/
theorem polarPedalSignedPow_def (n : ℤ) : polarPedalSignedPow n = fun u : ℝ × ℝ × ℝ ↦
    (u.1 * (-Real.sin u.2.2) ^ n, u.2.1 - (n : ℝ) * (u.2.2 + Real.pi / 2), u.2.2) := by rfl

/-- Evaluation of `polarPedalSignedPow n` at `u = (r, φ, ψ)`. -/
theorem polarPedalSignedPow_apply (n : ℤ) (u : ℝ × ℝ × ℝ) : polarPedalSignedPow n u =
    (u.1 * (-Real.sin u.2.2) ^ n, u.2.1 - (n : ℝ) * (u.2.2 + Real.pi / 2), u.2.2) := by rfl

/-- First coordinate of `polarPedalSignedPow`. -/
@[simp, grind =] theorem polarPedalSignedPow_fst (n : ℤ) (u : ℝ × ℝ × ℝ) :
    (polarPedalSignedPow n u).1 = u.1 * (-Real.sin u.2.2) ^ n := by rfl

/-- Second coordinate of `polarPedalSignedPow`. -/
@[simp, grind =] theorem polarPedalSignedPow_snd_fst (n : ℤ) (u : ℝ × ℝ × ℝ) :
    (polarPedalSignedPow n u).2.1 = u.2.1 - (n : ℝ) * (u.2.2 + Real.pi / 2) := by rfl

/-- Third coordinate of `polarPedalSignedPow`. -/
@[simp, grind =] theorem polarPedalSignedPow_snd_snd (n : ℤ) (u : ℝ × ℝ × ℝ) :
    (polarPedalSignedPow n u).2.2 = u.2.2 := by rfl

/-- Identity law for `polarPedalSignedPow` at `n = 0`. -/
@[simp] theorem polarPedalSignedPow_zero (u : ℝ × ℝ × ℝ) : polarPedalSignedPow 0 u = u := by
  rcases u with ⟨r, φ, ψ⟩; ext <;> simp

/-- Group composition law for `polarPedalSignedPow` whenever `sin ψ ≠ 0`. -/
theorem polarPedalSignedPow_add (m n : ℤ) {u : ℝ × ℝ × ℝ} (hsin : Real.sin u.2.2 ≠ 0) :
    polarPedalSignedPow m (polarPedalSignedPow n u) = polarPedalSignedPow (m + n) u := by
  have hneg : -Real.sin u.2.2 ≠ 0 := neg_ne_zero.mpr hsin
  ext
  · simp only [polarPedalSignedPow_fst, polarPedalSignedPow_snd_snd, mul_assoc,
      ← zpow_add₀ hneg, add_comm m n]
  · simp only [polarPedalSignedPow_snd_fst, polarPedalSignedPow_snd_snd, Int.cast_add]; ring
  · rfl

/-- Whenever `sin ψ ≤ 0`, `polarPedalPow n` coincides with `polarPedalSignedPow n`. -/
theorem polarPedalPow_eq_signedPow_of_sin_nonpos (n : ℤ) {u : ℝ × ℝ × ℝ}
    (hsin : Real.sin u.2.2 ≤ 0) : polarPedalPow n u = polarPedalSignedPow n u := by
  rw [polarPedalPow_apply, polarPedalSignedPow_apply, abs_of_nonpos hsin]

/-- One-step intertwining between `polarPedalSignedPow` and `pedalTransformFun` (`n : ℤ`). -/
theorem polarToJet_polarPedalSignedPow_succ (n : ℤ) {r φ ψ : ℝ}
    (hr : r ≠ 0) (hsin : Real.sin ψ ≠ 0)
    (hcos : Real.cos ((polarPedalSignedPow n (r, φ, ψ)).2.1 - ψ) ≠ 0)
    (hsin2 : Real.sin ((polarPedalSignedPow n (r, φ, ψ)).2.1 - 2 * ψ) ≠ 0) :
    polarToJet (polarPedalSignedPow (n + 1) (r, φ, ψ)) =
      pedalTransformFun (polarToJet (polarPedalSignedPow n (r, φ, ψ))) := by
  set un := polarPedalSignedPow n (r, φ, ψ)
  have hneg : -Real.sin ψ ≠ 0 := neg_ne_zero.mpr hsin
  have hrn : un.1 ≠ 0 := mul_ne_zero hr (zpow_ne_zero n hneg)
  have hun_eta : (un.1, un.2.1, ψ) = un := by ext <;> rfl
  have hcoords := pedalTransformFun_polarToJet_coords un.1 hcos
  have hslope := pedalTransformFun_polarToJet_slope hrn hcos hsin2
  rw [hun_eta] at hcoords hslope
  have hx := congrArg Prod.fst hcoords; have hy := congrArg Prod.snd hcoords; dsimp only at hx hy
  have hr_step : r * (-Real.sin ψ) ^ (n + 1) = -un.1 * Real.sin ψ := by
    rw [zpow_add_one₀ hneg]; dsimp only [un]; rw [polarPedalSignedPow_fst]; ring
  have hφ_step : φ - ((n + 1 : ℤ) : ℝ) * (ψ + Real.pi / 2) = un.2.1 - (ψ + Real.pi / 2) := by
    push_cast; dsimp only [un]; rw [polarPedalSignedPow_snd_fst]; ring
  ext
  · rw [polarToJet_fst, polarPedalSignedPow_fst, polarPedalSignedPow_snd_fst, hr_step,
      hφ_step, hx]
  · rw [polarToJet_snd_fst, polarPedalSignedPow_fst, polarPedalSignedPow_snd_fst, hr_step,
      hφ_step, hy]
  · rw [polarToJet_snd_snd, polarPedalSignedPow_snd_fst, polarPedalSignedPow_snd_snd, hφ_step,
      hslope, show un.2.1 - (ψ + Real.pi / 2) - ψ = un.2.1 - 2 * ψ - Real.pi / 2 by ring]

/-- On `0 < r` and `sin ψ < 0`, `polarPedalPow (n + 1)` intertwines with `pedalTransformFun`. -/
theorem polarToJet_polarPedalPow_succ (n : ℤ) {r φ ψ : ℝ}
    (hr : 0 < r) (hsin : Real.sin ψ < 0)
    (hcos : Real.cos ((polarPedalPow n (r, φ, ψ)).2.1 - ψ) ≠ 0)
    (hsin2 : Real.sin ((polarPedalPow n (r, φ, ψ)).2.1 - 2 * ψ) ≠ 0) :
    polarToJet (polarPedalPow (n + 1) (r, φ, ψ)) =
      pedalTransformFun (polarToJet (polarPedalPow n (r, φ, ψ))) := by
  have h0 : polarPedalPow n (r, φ, ψ) = polarPedalSignedPow n (r, φ, ψ) :=
    polarPedalPow_eq_signedPow_of_sin_nonpos n (u := (r, φ, ψ)) (le_of_lt hsin)
  have h1 : polarPedalPow (n + 1) (r, φ, ψ) = polarPedalSignedPow (n + 1) (r, φ, ψ) :=
    polarPedalPow_eq_signedPow_of_sin_nonpos (n + 1) (u := (r, φ, ψ)) (le_of_lt hsin)
  rw [h0] at hcos hsin2 ⊢
  rw [h1]
  exact polarToJet_polarPedalSignedPow_succ n (ne_of_gt hr) (ne_of_lt hsin) hcos hsin2

/-- Inverse step on `0 < r`, `sin ψ < 0`: `pedalTransformInvFun` shifts `polarPedalPow n` to
`polarPedalPow (n - 1)` when `cos (Φ_{n-1} - ψ) ≠ 0` and `sin (Φ_{n-1} - 2 ψ) ≠ 0`. -/
theorem pedalTransformInvFun_polarToJet_polarPedalPow (n : ℤ) {r φ ψ : ℝ}
    (hr : 0 < r) (hsin : Real.sin ψ < 0)
    (hcos : Real.cos ((polarPedalPow (n - 1) (r, φ, ψ)).2.1 - ψ) ≠ 0)
    (hsin2 : Real.sin ((polarPedalPow (n - 1) (r, φ, ψ)).2.1 - 2 * ψ) ≠ 0) :
    pedalTransformInvFun (polarToJet (polarPedalPow n (r, φ, ψ))) =
      polarToJet (polarPedalPow (n - 1) (r, φ, ψ)) := by
  have hstep : polarToJet (polarPedalPow n (r, φ, ψ)) =
      pedalTransformFun (polarToJet (polarPedalPow (n - 1) (r, φ, ψ))) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact polarToJet_polarPedalPow_succ (n - 1) hr hsin hcos hsin2
  set u := polarPedalPow (n - 1) (r, φ, ψ)
  have hmem : polarToJet u ∈ pedalDomain := by
    rw [show u = (u.1, u.2.1, ψ) by ext <;> rfl, polarToJet_mem_pedalDomain_iff hcos]
    exact ⟨mul_ne_zero (ne_of_gt hr) (zpow_ne_zero _ (abs_ne_zero.mpr (ne_of_lt hsin))),
      ne_of_lt hsin, hsin2⟩
  rw [hstep, pedalTransformInvFun_pedalTransformFun hmem]

/-- Forward `k`-fold iterate formula `pedalTransformFun^[k] (polarToJet (r, φ, ψ)) =
polarToJet (polarPedalPow k (r, φ, ψ))` on the negative-sine chart. -/
theorem pedalTransformFun_iter_polarToJet (k : ℕ) {r φ ψ : ℝ}
    (hr : 0 < r) (hsin : Real.sin ψ < 0)
    (hcos : ∀ j : ℕ, j < k → Real.cos ((polarPedalPow (j : ℤ) (r, φ, ψ)).2.1 - ψ) ≠ 0)
    (hsin2 : ∀ j : ℕ, j < k → Real.sin ((polarPedalPow (j : ℤ) (r, φ, ψ)).2.1 - 2 * ψ) ≠ 0) :
    pedalTransformFun^[k] (polarToJet (r, φ, ψ)) =
      polarToJet (polarPedalPow (k : ℤ) (r, φ, ψ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      ih (fun j hj ↦ hcos j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hsin2 j (Nat.lt_succ_of_lt hj)),
      Nat.cast_succ, polarToJet_polarPedalPow_succ (k : ℤ) hr hsin
        (hcos k (Nat.lt_succ_self k)) (hsin2 k (Nat.lt_succ_self k))]

/-- Backward `k`-fold iterate formula `pedalTransformInvFun^[k] (polarToJet (r, φ, ψ)) =
polarToJet (polarPedalPow (-k : ℤ) (r, φ, ψ))` on the negative-sine chart. -/
theorem pedalTransformInvFun_iter_polarToJet (k : ℕ) {r φ ψ : ℝ}
    (hr : 0 < r) (hsin : Real.sin ψ < 0)
    (hcos : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Real.cos ((polarPedalPow (-(j : ℤ)) (r, φ, ψ)).2.1 - ψ) ≠ 0)
    (hsin2 : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Real.sin ((polarPedalPow (-(j : ℤ)) (r, φ, ψ)).2.1 - 2 * ψ) ≠ 0) :
    pedalTransformInvFun^[k] (polarToJet (r, φ, ψ)) =
      polarToJet (polarPedalPow (-(k : ℤ)) (r, φ, ψ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      ih (fun j hj1 hjk ↦ hcos j hj1 (Nat.le_succ_of_le hjk))
        (fun j hj1 hjk ↦ hsin2 j hj1 (Nat.le_succ_of_le hjk))]
    have hid : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; omega
    simpa [hid] using pedalTransformInvFun_polarToJet_polarPedalPow (-(k : ℤ)) hr hsin
      (by simpa [hid] using hcos (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) le_rfl)
      (by simpa [hid] using hsin2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) le_rfl)

/-- When `0 < r` and `|sin ψ| ∉ {0, 1}`, `n ↦ polarPedalPow n (r, φ, ψ)` is injective on `ℤ`. -/
theorem polarPedalPow_injective_of_abs_sin {r φ ψ : ℝ}
    (hr : 0 < r) (hsin : |Real.sin ψ| ∉ ({0, 1} : Set ℝ)) :
    Function.Injective (fun n : ℤ ↦ polarPedalPow n (r, φ, ψ)) := by
  intro m n hmn
  have h0 : |Real.sin ψ| ≠ 0 := fun h ↦ hsin (Set.mem_insert_iff.mpr (Or.inl h))
  have h1 : |Real.sin ψ| ≠ 1 :=
    fun h ↦ hsin (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h)))
  have hfst := congrArg Prod.fst hmn; simp only [polarPedalPow_fst] at hfst
  exact zpow_right_injective₀ (lt_of_le_of_ne (abs_nonneg _) h0.symm) h1
    (mul_left_cancel₀ (ne_of_gt hr) hfst)

/-- Infinitude of the integer polar pedal iterates at `(1, 0, -π / 4)`. -/
theorem polarPedalPow_injective_int {m n : ℤ} (hmn : m ≠ n) :
    polarPedalPow m (1, 0, -Real.pi / 4) ≠ polarPedalPow n (1, 0, -Real.pi / 4) := by
  refine fun heq ↦ hmn (polarPedalPow_injective_of_abs_sin one_pos ?_ heq)
  rw [neg_div, Real.sin_neg, Real.sin_pi_div_four, abs_neg, abs_of_pos (by positivity)]
  rintro (h0 | h1) <;>
    (have hsq := congrArg (· ^ 2) ‹_›
     rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq)

private lemma pythagorean_angle_mul_mod_five (m : ℕ) {α : ℝ}
    (hc : Real.cos α = 3 / 5) (hs : Real.sin α = 4 / 5) :
    ∃ a b : ℤ, a % 5 = 3 ∧ b % 5 = 4 ∧
      Real.cos (((m + 1 : ℕ) : ℝ) * α) = (a : ℝ) / (5 : ℝ) ^ (m + 1) ∧
      Real.sin (((m + 1 : ℕ) : ℝ) * α) = (b : ℝ) / (5 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => exact ⟨3, 4, by omega, by omega, by simpa using hc, by simpa using hs⟩
  | succ m ih =>
    obtain ⟨a, b, ha, hb, hcm, hsm⟩ := ih
    have hadd : ((m + 1 + 1 : ℕ) : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
    refine ⟨3 * a - 4 * b, 3 * b + 4 * a, by omega, by omega, ?_, ?_⟩
    · rw [hadd, Real.cos_add, hcm, hsm, hc, hs, pow_succ]; push_cast; ring
    · rw [hadd, Real.sin_add, hcm, hsm, hc, hs, pow_succ]; push_cast; ring

private lemma pythagorean_sin_mul_ne_zero (m : ℕ) {α : ℝ}
    (hc : Real.cos α = 3 / 5) (hs : Real.sin α = 4 / 5) :
    Real.sin (((m + 1 : ℕ) : ℝ) * α) ≠ 0 := by
  obtain ⟨_, b, _, hb, _, hsm⟩ := pythagorean_angle_mul_mod_five m hc hs
  rw [hsm]; exact div_ne_zero (Int.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (by norm_num))

private lemma pythagorean_jet_orbit_props :
    let ψ₀ := -Real.arctan (3 / 4)
    polarToJet (1, 0, ψ₀) = (1, 0, 3 / 4) ∧ Real.sin ψ₀ = -3 / 5 ∧ Real.cos ψ₀ = 4 / 5 ∧
      ∀ k : ℕ, Real.cos ((polarPedalPow (k : ℤ) (1, 0, ψ₀)).2.1 - ψ₀) ≠ 0 ∧
        Real.sin ((polarPedalPow (k : ℤ) (1, 0, ψ₀)).2.1 - 2 * ψ₀) ≠ 0 := by
  set ψ₀ := -Real.arctan (3 / 4)
  have hsqrt : Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show (1 : ℝ) + (3 / 4) ^ 2 = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsin : Real.sin ψ₀ = -3 / 5 := by
    dsimp [ψ₀]; rw [Real.sin_neg, Real.sin_arctan, hsqrt]; norm_num
  have hcos : Real.cos ψ₀ = 4 / 5 := by
    dsimp [ψ₀]; rw [Real.cos_neg, Real.cos_arctan, hsqrt]; norm_num
  set α := ψ₀ + Real.pi / 2
  have hcα : Real.cos α = 3 / 5 := by dsimp [α]; rw [Real.cos_add_pi_div_two, hsin]; norm_num
  have hsα : Real.sin α = 4 / 5 := by dsimp [α]; rw [Real.sin_add_pi_div_two, hcos]
  refine ⟨by rw [polarToJet_apply]; simp [ψ₀, Real.tan_arctan], hsin, hcos, fun k ↦ ⟨?_, ?_⟩⟩
  · simp only [polarPedalPow_snd_fst, Int.cast_natCast]
    rw [show (0 : ℝ) - (k : ℝ) * (ψ₀ + Real.pi / 2) - ψ₀ =
      Real.pi / 2 - ((k + 1 : ℕ) : ℝ) * α by dsimp [α]; push_cast; ring, Real.cos_pi_div_two_sub]
    exact pythagorean_sin_mul_ne_zero k hcα hsα
  · simp only [polarPedalPow_snd_fst, Int.cast_natCast]
    rw [show (0 : ℝ) - (k : ℝ) * (ψ₀ + Real.pi / 2) - 2 * ψ₀ =
      Real.pi - ((k + 1 + 1 : ℕ) : ℝ) * α by dsimp [α]; push_cast; ring, Real.sin_pi_sub]
    exact pythagorean_sin_mul_ne_zero (k + 1) hcα hsα

/-- Every forward pedal iterate `pedalTransformFun^[k] (1, 0, 3 / 4)` lies in `pedalDomain`. -/
theorem pedalTransformFun_iter_mem_pedalDomain (k : ℕ) :
    pedalTransformFun^[k] (1, 0, 3 / 4) ∈ pedalDomain := by
  obtain ⟨hpj, hsin, _, hden⟩ := pythagorean_jet_orbit_props
  set ψ₀ := -Real.arctan (3 / 4)
  have hsin_lt : Real.sin ψ₀ < 0 := by linarith
  rw [← hpj, pedalTransformFun_iter_polarToJet k one_pos hsin_lt
    (fun j _ ↦ (hden j).1) (fun j _ ↦ (hden j).2)]
  set uk := polarPedalPow (k : ℤ) (1, 0, ψ₀)
  rw [show uk = (uk.1, uk.2.1, ψ₀) by ext <;> rfl, polarToJet_mem_pedalDomain_iff (hden k).1]
  exact ⟨mul_ne_zero one_ne_zero (zpow_ne_zero _ (abs_ne_zero.mpr (ne_of_lt hsin_lt))),
    ne_of_lt hsin_lt, (hden k).2⟩

/-- The Euclidean planar radius of `pedalTransformFun^[k] (1, 0, 3 / 4)` equals `(3 / 5)^k`. -/
theorem pedalTransformFun_iter_radius (k : ℕ) :
    Real.sqrt ((pedalTransformFun^[k] (1, 0, 3 / 4)).1 ^ 2 +
        (pedalTransformFun^[k] (1, 0, 3 / 4)).2.1 ^ 2) = (3 / 5 : ℝ) ^ k := by
  obtain ⟨hpj, hsin, _, hden⟩ := pythagorean_jet_orbit_props
  set ψ₀ := -Real.arctan (3 / 4)
  rw [← hpj, pedalTransformFun_iter_polarToJet k one_pos (by linarith)
    (fun j _ ↦ (hden j).1) (fun j _ ↦ (hden j).2),
    polarToJet_fst, polarToJet_snd_fst]
  set uk := polarPedalPow (k : ℤ) (1, 0, ψ₀)
  have hsq : (uk.1 * Real.cos uk.2.1) ^ 2 + (uk.1 * Real.sin uk.2.1) ^ 2 = uk.1 ^ 2 := by
    linear_combination uk.1 ^ 2 * Real.sin_sq_add_cos_sq uk.2.1
  have huk1 : uk.1 = (3 / 5 : ℝ) ^ k := by
    dsimp [uk]; rw [polarPedalPow_fst, hsin, one_mul, zpow_natCast]; congr 1; norm_num
  rw [hsq, huk1, Real.sqrt_sq (by positivity)]

/-- Direct Cartesian proof that the cyclic group of pedal transformations is infinite: all forward
iterates `pedalTransformFun^[k] (1, 0, 3 / 4)` (`k : ℕ`) are pairwise distinct. -/
theorem pedalTransformFun_iter_injective {j k : ℕ} (hjk : j ≠ k) :
    pedalTransformFun^[j] (1, 0, 3 / 4) ≠ pedalTransformFun^[k] (1, 0, 3 / 4) := by
  intro heq
  have hrad : (3 / 5 : ℝ) ^ j = (3 / 5 : ℝ) ^ k := by
    rw [← pedalTransformFun_iter_radius j, ← pedalTransformFun_iter_radius k, heq]
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact absurd hrad (ne_of_gt (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt))
  · exact hjk rfl
  · exact absurd hrad (ne_of_lt (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt))

/-! ### Section 4: Sophus Lie's Continuous 1-Parameter Group of Contact Transformations -/

/-- Open polar contact manifold `{u = (r, φ, ψ) | 0 < r ∧ sin ψ ≠ 0} ⊆ ℝ × ℝ × ℝ`. -/
def polarSector : Opens (ℝ × ℝ × ℝ) :=
  ⟨{u | 0 < u.1 ∧ Real.sin u.2.2 ≠ 0},
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_ne.preimage (Real.continuous_sin.comp continuous_snd.snd))⟩

/-- Underlying set of `polarSector`. -/
theorem polarSector_def :
    (polarSector : Set (ℝ × ℝ × ℝ)) = {u | 0 < u.1 ∧ Real.sin u.2.2 ≠ 0} := by rfl

/-- Membership criterion for `polarSector`. -/
@[simp, grind =] theorem mem_polarSector (u : ℝ × ℝ × ℝ) :
    u ∈ polarSector ↔ 0 < u.1 ∧ Real.sin u.2.2 ≠ 0 := by rfl

/-- Non-vacuity witness: `polarSector` is nonempty. -/
theorem nonempty_polarSector : Nonempty polarSector := ⟨⟨(1, 0, Real.pi / 2), by simp⟩⟩

private abbrev clmR : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private abbrev clmPhi : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private abbrev clmPsi : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] private lemma clmR_apply (w : ℝ × ℝ × ℝ) : clmR w = w.1 := rfl
@[simp] private lemma clmPhi_apply (w : ℝ × ℝ × ℝ) : clmPhi w = w.2.1 := rfl
@[simp] private lemma clmPsi_apply (w : ℝ × ℝ × ℝ) : clmPsi w = w.2.2 := rfl

private lemma fin1_eta {α : Type*} (w : Fin 1 → α) : w = ![w 0] := by ext i; fin_cases i; rfl
private lemma fin1_map {α β : Type*} (f : α → β) (x : α) :
    (fun i : Fin 1 ↦ f (![x] i)) = ![f x] := by ext i; fin_cases i; rfl

private lemma mfderiv_comp_subtype_eq_fderiv {U : Opens (ℝ × ℝ × ℝ)}
    {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {u : U} (hg : DifferentiableAt ℝ g u.1)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) u) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : U ↦ g x.1) u v : ℝ × ℝ × ℝ) =
      fderiv ℝ g u.1 (jetTangentEquiv u v) := by
  rw [← mvfderiv_apply_eq_mfderiv_apply]
  change mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (g ∘ (Subtype.val : U → ℝ × ℝ × ℝ)) u v = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hg
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe]
  exact congrArg (fderiv ℝ g u.1)
    (by rw [jetTangentEquiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply])

private def polarSinPsiSmooth : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ; ℝ⟯ :=
  ⟨fun u ↦ Real.sin u.2.2, (Real.contDiff_sin.comp contDiff_snd.snd).contMDiff⟩

private def polarRCosPsiSmooth : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ; ℝ⟯ :=
  ⟨fun u ↦ u.1 * Real.cos u.2.2,
    (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd.snd)).contMDiff⟩

private def polarAmbientForm : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  TauCeti.SmoothForm.funSMulₗ polarSinPsiSmooth
      (TauCeti.SmoothForm.const
        (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1) clmR)) +
    TauCeti.SmoothForm.funSMulₗ polarRCosPsiSmooth
      (TauCeti.SmoothForm.const
        (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1) clmPhi))

private lemma polarAmbientForm_apply (u : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) u) :
    polarAmbientForm.1 u ![v] = Real.sin u.2.2 * v.1 + u.1 * Real.cos u.2.2 * v.2.1 := by
  unfold polarAmbientForm
  rw [TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    TauCeti.SmoothForm.coe_funSMulₗ, TauCeti.SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.smul_apply, TauCeti.SmoothForm.const_toRoughForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Function.comp_apply,
    Matrix.cons_val_zero, ContinuousLinearEquiv.coe_coe, clmR_apply, clmPhi_apply,
    polarSinPsiSmooth, polarRCosPsiSmooth, ContMDiffMap.coeFn_mk, smul_eq_mul]
  rw [NormedSpace.fromTangentSpace_apply]

/-- Polar contact 1-form `sin ψ dr + r cos ψ dφ` on `polarSector`. -/
def polarContactForm : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) polarSector ℝ 1 :=
  TauCeti.SmoothForm.mpullback (Subtype.val : polarSector → ℝ × ℝ × ℝ)
    contMDiff_subtype_val polarAmbientForm

/-- Pointwise evaluation of `polarContactForm` on `v = (dr, dφ, dψ)` at `u ∈ polarSector`. -/
@[simp] theorem polarContactForm_apply (u : polarSector)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) u) :
    polarContactForm.1 u ![v] =
      Real.sin u.1.2.2 * v.1 + u.1.1 * Real.cos u.1.2.2 * v.2.1 := by
  change (TauCeti.SmoothForm.mpullback (Subtype.val : polarSector → ℝ × ℝ × ℝ)
    contMDiff_subtype_val polarAmbientForm).1 u ![v] = _
  rw [TauCeti.SmoothForm.mpullback_apply, fin1_map, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, polarAmbientForm_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]

/-- Kernel membership for `polarContactForm` at `u ∈ polarSector`. -/
theorem mem_kerDistribution_polarContactForm {u : polarSector}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) u} :
    v ∈ polarContactForm.kerDistribution u ↔
      Real.sin u.1.2.2 * v.1 + u.1.1 * Real.cos u.1.2.2 * v.2.1 = 0 := by
  rw [TauCeti.SmoothForm.mem_kerDistribution, polarContactForm_apply]

private def polarDarbouxFun (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-q.1 * Real.cos q.2.2 / Real.sin q.2.2, q.2.1, q.1)

private lemma contDiffAt_polarDarbouxFun {q : ℝ × ℝ × ℝ} (hsin : Real.sin q.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ polarDarbouxFun q :=
  (((contDiffAt_fst.neg.mul (Real.contDiff_cos.contDiffAt.comp q contDiffAt_snd.snd)).div
    (Real.contDiff_sin.contDiffAt.comp q contDiffAt_snd.snd) hsin).prodMk
      (contDiffAt_snd.fst.prodMk contDiffAt_fst))

private lemma hasFDerivAt_polarDarbouxFun {q : ℝ × ℝ × ℝ} (hsin : Real.sin q.2.2 ≠ 0) :
    HasFDerivAt polarDarbouxFun
      ((((-Real.cos q.2.2 / Real.sin q.2.2) • clmR) +
          ((q.1 / Real.sin q.2.2 ^ 2) • clmPsi)).prod (clmPhi.prod clmR)) q := by
  have hneg : HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin q.2.2) q.2.2 :=
    ((Real.hasDerivAt_cos q.2.2).neg).congr_deriv (neg_neg _)
  have hd_cot : HasDerivAt (fun s : ℝ ↦ -Real.cos s / Real.sin s)
      (1 / Real.sin q.2.2 ^ 2) q.2.2 :=
    (hneg.div (Real.hasDerivAt_sin q.2.2) hsin).congr_deriv
      (by field_simp [hsin]; linear_combination Real.sin_sq_add_cos_sq q.2.2)
  have hψ_fd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.2.2) clmPsi q := hasFDerivAt_snd.snd
  have hcot_raw := hd_cot.hasFDerivAt.comp q hψ_fd
  have hcot_f : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ -Real.cos s.2.2 / Real.sin s.2.2)
      ((1 / Real.sin q.2.2 ^ 2) • clmPsi) q :=
    hcot_raw.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
  have h1 : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ -s.1 * Real.cos s.2.2 / Real.sin s.2.2)
      (((-Real.cos q.2.2 / Real.sin q.2.2) • clmR) +
        ((q.1 / Real.sin q.2.2 ^ 2) • clmPsi)) q := by
    rw [show (fun s : ℝ × ℝ × ℝ ↦ -s.1 * Real.cos s.2.2 / Real.sin s.2.2) =
        fun s ↦ s.1 * (-Real.cos s.2.2 / Real.sin s.2.2) from funext fun _ ↦ by ring]
    exact (hasFDerivAt_fst.mul hcot_f).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
  exact h1.prodMk (hasFDerivAt_snd.fst.prodMk hasFDerivAt_fst)

/-- `polarContactForm` (`sin ψ dr + r cos ψ dφ`) is a genuine contact 1-form on `polarSector`. -/
theorem isContactForm_polarContactForm : polarContactForm.IsContactForm := by
  let F : polarSector → ℝ × ℝ × ℝ := fun u ↦ polarDarbouxFun u.1
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F := fun u ↦
    (contDiffAt_polarDarbouxFun u.2.2).contMDiffAt.comp u (contMDiff_subtype_val u)
  have hDF_val : ∀ (u : polarSector) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) u),
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) F u v : ℝ × ℝ × ℝ) =
        (-Real.cos u.1.2.2 / Real.sin u.1.2.2 * v.1 +
          u.1.1 / Real.sin u.1.2.2 ^ 2 * v.2.2, v.2.1, v.1) := fun u v ↦ by
    rw [mfderiv_comp_subtype_eq_fderiv (hasFDerivAt_polarDarbouxFun u.2.2).differentiableAt v,
      (hasFDerivAt_polarDarbouxFun u.2.2).fderiv]
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, clmR_apply, clmPhi_apply,
      clmPsi_apply, smul_eq_mul]
    rw [jetTangentEquiv_apply]
  have hbij : ∀ u : polarSector,
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) F u) := fun u ↦ by
    set a := -Real.cos u.1.2.2 / Real.sin u.1.2.2
    set c := u.1.1 / Real.sin u.1.2.2 ^ 2
    have hc : c ≠ 0 := div_ne_zero (ne_of_gt u.2.1) (pow_ne_zero 2 u.2.2)
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun y ↦ ⟨(jetTangentEquiv u).symm (y.2.2, y.2.1,
      (y.1 - a * y.2.2) / c), (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F u)).injective ?_⟩⟩
    · have hv' : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) F u v₁ : ℝ × ℝ × ℝ) =
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) F u v₂ : ℝ × ℝ × ℝ) := by
        have h := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F u)) hv
        rwa [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply] at h
      rw [hDF_val u v₁, hDF_val u v₂] at hv'
      obtain ⟨h3, h21⟩ := Prod.ext_iff.mp hv'; obtain ⟨h2, h1⟩ := Prod.ext_iff.mp h21
      dsimp only at h1 h2 h3
      have h3' : a * v₁.1 + c * v₁.2.2 = a * v₂.1 + c * v₂.2.2 := h3
      rw [h1, add_right_inj] at h3'
      exact (jetTangentEquiv u).injective (by
        rw [jetTangentEquiv_apply, jetTangentEquiv_apply]
        exact Prod.ext h1 (Prod.ext h2 (mul_left_cancel₀ hc h3')))
    · rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply, hDF_val]
      simp only [jetTangentEquiv_symm_fst, jetTangentEquiv_symm_snd_fst,
        jetTangentEquiv_symm_snd_snd]
      refine Prod.ext ?_ (Prod.ext rfl rfl)
      have hr_ne : u.1.1 ≠ 0 := ne_of_gt u.2.1
      dsimp only [a, c]; field_simp [hr_ne, u.2.2]; ring
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) 1 (fun u : polarSector ↦ Real.sin u.1.2.2) :=
    (((Real.contDiff_sin.comp contDiff_snd.snd).contMDiff).comp contMDiff_subtype_val).of_le
      le_top
  refine (TauCeti.SmoothForm.isContactForm_iff_of_eq_smul hf (fun u ↦ u.2.2) ?_).mpr
    (TauCeti.isContactForm_standardContactForm.mpullback F hF hbij)
  intro u; ext w
  rw [fin1_eta w, ContinuousAlternatingMap.smul_apply, polarContactForm_apply,
    TauCeti.SmoothForm.mpullback_apply, fin1_map, TauCeti.standardContactForm_apply,
    congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (hDF_val u (w 0)),
    congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (hDF_val u (w 0))]
  dsimp only [F, polarDarbouxFun, smul_eq_mul]
  have hsin : Real.sin u.1.2.2 ≠ 0 := u.2.2; field_simp [hsin]; ring

/-- Open polar chart sector `{u = (r, φ, ψ) | 0 < r ∧ sin ψ ≠ 0 ∧ cos (φ - ψ) ≠ 0}`. -/
def polarChartSector : Opens (ℝ × ℝ × ℝ) :=
  ⟨{u | 0 < u.1 ∧ Real.sin u.2.2 ≠ 0 ∧ Real.cos (u.2.1 - u.2.2) ≠ 0},
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_ne.preimage (Real.continuous_sin.comp continuous_snd.snd)).inter
        (isOpen_ne.preimage (Real.continuous_cos.comp (continuous_snd.fst.sub
          continuous_snd.snd))))⟩

/-- Underlying set of `polarChartSector`. -/
theorem polarChartSector_def : (polarChartSector : Set (ℝ × ℝ × ℝ)) =
    {u | 0 < u.1 ∧ Real.sin u.2.2 ≠ 0 ∧ Real.cos (u.2.1 - u.2.2) ≠ 0} := by rfl

/-- Membership criterion for `polarChartSector`. -/
@[simp, grind =] theorem mem_polarChartSector (u : ℝ × ℝ × ℝ) :
    u ∈ polarChartSector ↔
      0 < u.1 ∧ Real.sin u.2.2 ≠ 0 ∧ Real.cos (u.2.1 - u.2.2) ≠ 0 := by rfl

/-- Non-vacuity witness: `polarChartSector` is nonempty. -/
theorem nonempty_polarChartSector : Nonempty polarChartSector :=
  ⟨⟨(1, Real.pi / 2, Real.pi / 2), by simp⟩⟩

/-- Smooth inclusion of `polarChartSector` into `polarSector`. -/
def polarChartInclusion (u : polarChartSector) : polarSector := ⟨u.1, u.2.1, u.2.2.1⟩

/-- Smoothness of `polarChartInclusion`. -/
theorem contMDiff_polarChartInclusion :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ polarChartInclusion :=
  (ContMDiff.subtypeVal_comp_iff polarSector polarChartInclusion).mp contMDiff_subtype_val

/-- Smooth restriction of `polarToJet` to `polarChartSector`. -/
def polarChartToJet (u : polarChartSector) : ℝ × ℝ × ℝ := polarToJet u.1

private lemma contDiffAt_polarToJet {q : ℝ × ℝ × ℝ} (hcos : Real.cos (q.2.1 - q.2.2) ≠ 0) :
    ContDiffAt ℝ ∞ polarToJet q := by
  have hθ : ContDiffAt ℝ ∞ (fun s : ℝ × ℝ × ℝ ↦ s.2.1 - s.2.2) q :=
    contDiffAt_snd.fst.sub contDiffAt_snd.snd
  rw [polarToJet_def]
  exact (contDiffAt_fst.mul (Real.contDiff_cos.contDiffAt.comp q contDiffAt_snd.fst)).prodMk
    ((contDiffAt_fst.mul (Real.contDiff_sin.contDiffAt.comp q contDiffAt_snd.fst)).prodMk <|
      (show ContDiffAt ℝ ∞ (fun s : ℝ × ℝ × ℝ ↦
          Real.sin (s.2.1 - s.2.2) / Real.cos (s.2.1 - s.2.2)) q from
        (Real.contDiff_sin.contDiffAt.comp q hθ).div
          (Real.contDiff_cos.contDiffAt.comp q hθ) hcos).congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun _ ↦ Real.tan_eq_sin_div_cos _)

/-- Smoothness of `polarChartToJet` on `polarChartSector`. -/
theorem contMDiff_polarChartToJet :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ polarChartToJet := fun u ↦
  (contDiffAt_polarToJet u.2.2.2).contMDiffAt.comp u (contMDiff_subtype_val u)

/-- On `polarChartSector`, pulling back `jetContactForm` along `polarToJet` yields
`(1 / cos (φ - ψ)) • polarContactForm`. -/
theorem mpullback_polarChartToJet_jetContactForm (u : polarChartSector) :
    (TauCeti.SmoothForm.mpullback polarChartToJet contMDiff_polarChartToJet
        jetContactForm).1 u =
      (1 / Real.cos (u.1.2.1 - u.1.2.2)) •
        (TauCeti.SmoothForm.mpullback polarChartInclusion contMDiff_polarChartInclusion
          polarContactForm).1 u := by
  have hcos : Real.cos (u.1.2.1 - u.1.2.2) ≠ 0 := u.2.2.2
  let q := u.1
  have hφ_fd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.2.1) clmPhi q := hasFDerivAt_snd.fst
  have hc_raw := (Real.hasDerivAt_cos q.2.1).hasFDerivAt.comp q hφ_fd
  have hc_fd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ Real.cos s.2.1) _ q := hc_raw
  have hfd_x : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.1 * Real.cos s.2.1)
      (Real.cos q.2.1 • clmR - (q.1 * Real.sin q.2.1) • clmPhi) q :=
    (hasFDerivAt_fst.mul hc_fd).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
  have hs_raw := (Real.hasDerivAt_sin q.2.1).hasFDerivAt.comp q hφ_fd
  have hs_fd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ Real.sin s.2.1) _ q := hs_raw
  have hfd_y : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.1 * Real.sin s.2.1)
      (Real.sin q.2.1 • clmR + (q.1 * Real.cos q.2.1) • clmPhi) q :=
    (hasFDerivAt_fst.mul hs_fd).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
  have hfd_p : DifferentiableAt ℝ (fun s : ℝ × ℝ × ℝ ↦ Real.tan (s.2.1 - s.2.2)) q :=
    clmPsi.differentiableAt.comp q ((contDiffAt_polarToJet hcos).differentiableAt (by simp))
  have hfd : HasFDerivAt polarToJet
      ((Real.cos q.2.1 • clmR - (q.1 * Real.sin q.2.1) • clmPhi).prod
        ((Real.sin q.2.1 • clmR + (q.1 * Real.cos q.2.1) • clmPhi).prod
          (fderiv ℝ (fun s : ℝ × ℝ × ℝ ↦ Real.tan (s.2.1 - s.2.2)) q))) q :=
    hfd_x.prodMk (hfd_y.prodMk hfd_p.hasFDerivAt)
  ext w
  rw [fin1_eta w, ContinuousAlternatingMap.smul_apply, TauCeti.SmoothForm.mpullback_apply,
    TauCeti.SmoothForm.mpullback_apply, fin1_map, fin1_map, jetContactForm_apply,
    polarContactForm_apply]
  have hmfd1 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) polarChartToJet u (w 0) :
      ℝ × ℝ × ℝ) = fderiv ℝ polarToJet q (jetTangentEquiv u (w 0)) :=
    mfderiv_comp_subtype_eq_fderiv hfd.differentiableAt (w 0)
  have hmfd2 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) polarChartInclusion u (w 0) :
      ℝ × ℝ × ℝ) = (w 0 : ℝ × ℝ × ℝ) := by
    have hval := (TauCeti.Manifold.mfderiv_subtype_val_comp_apply
      (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ × ℝ)) (U := polarSector)
      (f := polarChartInclusion) (w 0)).symm
    rwa [show (Subtype.val ∘ polarChartInclusion : polarChartSector → ℝ × ℝ × ℝ) = Subtype.val
        from rfl, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hval
  rw [congrArg Prod.fst hmfd1, congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) hmfd1, hfd.fderiv,
    congrArg Prod.fst hmfd2, congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) hmfd2]
  simp only [polarChartToJet, polarToJet_snd_snd, polarChartInclusion,
    ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply, clmR_apply, clmPhi_apply,
    smul_eq_mul, Real.tan_eq_sin_div_cos]
  rw [jetTangentEquiv_apply]
  have hsin_eq : Real.sin u.1.2.1 * Real.cos (u.1.2.1 - u.1.2.2) -
      Real.cos u.1.2.1 * Real.sin (u.1.2.1 - u.1.2.2) = Real.sin u.1.2.2 := by
    rw [← Real.sin_sub]; ring_nf
  have hcos_eq : Real.cos u.1.2.1 * Real.cos (u.1.2.1 - u.1.2.2) +
      Real.sin u.1.2.1 * Real.sin (u.1.2.1 - u.1.2.2) = Real.cos u.1.2.2 := by
    rw [← Real.cos_sub]; ring_nf
  field_simp [hcos]; linear_combination (w 0).1 * hsin_eq + u.1.1 * (w 0).2.1 * hcos_eq

/-- On `polarChartSector`, `polarToJet^* jetContactForm` and `polarContactForm` define the exact
same contact hyperplane distribution. -/
theorem kerDistribution_mpullback_polarChartToJet :
    (TauCeti.SmoothForm.mpullback polarChartToJet contMDiff_polarChartToJet
        jetContactForm).kerDistribution =
      (TauCeti.SmoothForm.mpullback polarChartInclusion contMDiff_polarChartInclusion
        polarContactForm).kerDistribution :=
  TauCeti.SmoothForm.kerDistribution_of_eq_smul
    (fun u ↦ one_div_ne_zero u.2.2.2) mpullback_polarChartToJet_jetContactForm

/-- Coordinate formula `(r, φ, ψ) ↦ (r |sin ψ|^t, φ - t (ψ + π / 2), ψ)` for Lie's flow. -/
def liePedalFlowFun (t : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.1 * |Real.sin u.2.2| ^ t, u.2.1 - t * (u.2.2 + Real.pi / 2), u.2.2)

/-- Unapplied definition of `liePedalFlowFun`. -/
theorem liePedalFlowFun_def (t : ℝ) : liePedalFlowFun t = fun u : ℝ × ℝ × ℝ ↦
    (u.1 * |Real.sin u.2.2| ^ t, u.2.1 - t * (u.2.2 + Real.pi / 2), u.2.2) := by rfl

/-- Evaluation of `liePedalFlowFun t` at `u`. -/
@[simp, grind =] theorem liePedalFlowFun_apply (t : ℝ) (u : ℝ × ℝ × ℝ) : liePedalFlowFun t u =
    (u.1 * |Real.sin u.2.2| ^ t, u.2.1 - t * (u.2.2 + Real.pi / 2), u.2.2) := by rfl

private lemma abs_rpow_eq_sq_rpow_half (x t : ℝ) : |x| ^ t = (x ^ 2) ^ (t / 2) := by
  rw [show x ^ 2 = |x| ^ (2 : ℝ) by rw [← sq_abs, ← Real.rpow_two],
    ← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ t two_ne_zero]

/-- `liePedalFlowFun t` preserves `polarSector` for every `t : ℝ`. -/
theorem liePedalFlowFun_mem_polarSector (t : ℝ) {u : ℝ × ℝ × ℝ} (hu : u ∈ polarSector) :
    liePedalFlowFun t u ∈ polarSector := by
  obtain ⟨hr, hsin⟩ := (mem_polarSector u).mp hu
  rw [mem_polarSector, liePedalFlowFun_apply]
  exact ⟨mul_pos hr (Real.rpow_pos_of_pos (abs_pos.mpr hsin) t), hsin⟩

private lemma liePedalFlowFun_zero (u : ℝ × ℝ × ℝ) : liePedalFlowFun 0 u = u := by
  rcases u with ⟨r, φ, ψ⟩; ext <;> simp

private lemma liePedalFlowFun_add (s t : ℝ) {u : ℝ × ℝ × ℝ} (hsin : Real.sin u.2.2 ≠ 0) :
    liePedalFlowFun t (liePedalFlowFun s u) = liePedalFlowFun (s + t) u := by
  ext
  · simp only [liePedalFlowFun_apply, mul_assoc, ← Real.rpow_add (abs_pos.mpr hsin)]
  · simp only [liePedalFlowFun_apply]; ring
  · rfl

private lemma contDiffAt_liePedalFlowFun (t : ℝ) {q : ℝ × ℝ × ℝ} (hsin : Real.sin q.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (liePedalFlowFun t) q := by
  have hψ : ContDiffAt ℝ ∞ (fun s : ℝ × ℝ × ℝ ↦ s.2.2) q := contDiffAt_snd.snd
  have hrpow_comp := (Real.contDiffAt_rpow_const_of_ne (n := ∞) (p := t / 2)
    (pow_ne_zero 2 hsin)).comp q ((Real.contDiff_sin.contDiffAt.comp q hψ).pow 2)
  have hrpow : ContDiffAt ℝ ∞ (fun s : ℝ × ℝ × ℝ ↦ |Real.sin s.2.2| ^ t) q :=
    hrpow_comp.congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun s ↦ abs_rpow_eq_sq_rpow_half (Real.sin s.2.2) t
  rw [liePedalFlowFun_def]
  exact (contDiffAt_fst.mul hrpow).prodMk
    ((contDiffAt_snd.fst.sub (contDiffAt_const.mul (hψ.add contDiffAt_const))).prodMk hψ)

private def liePedalFlowEquiv (t : ℝ) : polarSector ≃ polarSector where
  toFun u := ⟨liePedalFlowFun t u.1, liePedalFlowFun_mem_polarSector t u.2⟩
  invFun u := ⟨liePedalFlowFun (-t) u.1, liePedalFlowFun_mem_polarSector (-t) u.2⟩
  left_inv u := Subtype.ext <| by
    dsimp only; rw [liePedalFlowFun_add t (-t) u.2.2, add_neg_cancel, liePedalFlowFun_zero]
  right_inv u := Subtype.ext <| by
    dsimp only; rw [liePedalFlowFun_add (-t) t u.2.2, neg_add_cancel, liePedalFlowFun_zero]

/-- Sophus Lie's smooth diffeomorphism `𝒫^t : polarSector ≃ₘ polarSector` (`t : ℝ`). -/
def liePedalFlow (t : ℝ) :
    polarSector ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ polarSector where
  toEquiv := liePedalFlowEquiv t
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff polarSector (liePedalFlowEquiv t)).mp
    fun u ↦ contMDiffAt_subtype_iff.mpr (contDiffAt_liePedalFlowFun t u.2.2).contMDiffAt
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff polarSector (liePedalFlowEquiv t).symm).mp
    fun u ↦ contMDiffAt_subtype_iff.mpr (contDiffAt_liePedalFlowFun (-t) u.2.2).contMDiffAt

/-- Evaluation of `liePedalFlow t` as a subtype element of `polarSector`. -/
theorem liePedalFlow_apply (t : ℝ) (u : polarSector) :
    liePedalFlow t u = ⟨liePedalFlowFun t u.1, liePedalFlowFun_mem_polarSector t u.2⟩ := by rfl

/-- Underlying coordinates of `liePedalFlow t u`. -/
@[simp, grind =] theorem liePedalFlow_coe_apply (t : ℝ) (u : polarSector) :
    (liePedalFlow t u : ℝ × ℝ × ℝ) = liePedalFlowFun t u.1 := by rfl

/-- The inverse diffeomorphism of `liePedalFlow t` is `liePedalFlow (-t)`. -/
@[simp, grind =] theorem liePedalFlow_symm (t : ℝ) :
    (liePedalFlow t).symm = liePedalFlow (-t) := Diffeomorph.ext fun _ ↦ by rfl

/-- At `t = 0`, `liePedalFlow 0` is the identity diffeomorphism on `polarSector`. -/
@[simp] theorem liePedalFlow_zero :
    liePedalFlow 0 = Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) polarSector ∞ :=
  Diffeomorph.ext fun u ↦ Subtype.ext (liePedalFlowFun_zero u.1)

/-- Continuous 1-parameter group law `(liePedalFlow s).trans (liePedalFlow t) =
liePedalFlow (s + t)`. -/
theorem liePedalFlow_add (s t : ℝ) :
    (liePedalFlow s).trans (liePedalFlow t) = liePedalFlow (s + t) :=
  Diffeomorph.ext fun u ↦ Subtype.ext (liePedalFlowFun_add s t u.2.2)

/-- For every integer `n : ℤ`, `liePedalFlow (n : ℝ)` restricts to `polarPedalPow n`. -/
theorem liePedalFlow_int (n : ℤ) (u : polarSector) :
    (liePedalFlow (n : ℝ) u).1 = polarPedalPow n u.1 := by
  rw [liePedalFlow_coe_apply, liePedalFlowFun_apply, polarPedalPow_apply, Real.rpow_intCast]

/-- Faithfulness of Lie's 1-parameter group: `t ↦ liePedalFlow t` is injective on `ℝ`. -/
theorem liePedalFlow_injective : Function.Injective liePedalFlow := fun t₁ t₂ h ↦ by
  let u₀ : polarSector := ⟨(1, 0, Real.pi / 2), by simp⟩
  have hu := congrArg (fun e : polarSector ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ polarSector ↦
    (e u₀).1.2.1) h
  simp only [u₀, liePedalFlow_coe_apply, liePedalFlowFun_apply] at hu
  exact mul_right_cancel₀ Real.pi_ne_zero (by linear_combination -hu)

private lemma hasFDerivAt_liePedalFlowFun (t : ℝ) {q : ℝ × ℝ × ℝ} (hsin : Real.sin q.2.2 ≠ 0) :
    HasFDerivAt (liePedalFlowFun t)
      ((((|Real.sin q.2.2| ^ t) • clmR) +
          ((q.1 * ((t / 2) * (Real.sin q.2.2 ^ 2) ^ (t / 2 - 1) *
              (2 * Real.sin q.2.2 * Real.cos q.2.2))) • clmPsi)).prod
        ((clmPhi - t • clmPsi).prod clmPsi)) q := by
  have hd_sin2 : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2)
      (2 * Real.sin q.2.2 * Real.cos q.2.2) q.2.2 :=
    ((Real.hasDerivAt_sin q.2.2).pow 2).congr_deriv (by ring)
  have hd_rpow : HasDerivAt (fun s : ℝ ↦ |Real.sin s| ^ t)
      ((t / 2) * (Real.sin q.2.2 ^ 2) ^ (t / 2 - 1) *
        (2 * Real.sin q.2.2 * Real.cos q.2.2)) q.2.2 := by
    have hc := (Real.hasDerivAt_rpow_const (p := t / 2)
      (Or.inl (ne_of_gt (sq_pos_of_ne_zero hsin)))).comp q.2.2 hd_sin2
    exact hc.congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun s ↦ abs_rpow_eq_sq_rpow_half (Real.sin s) t
  have hr_fd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.1) clmR q := hasFDerivAt_fst
  have hφ_fd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.2.1) clmPhi q := hasFDerivAt_snd.fst
  have hψ_fd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.2.2) clmPsi q := hasFDerivAt_snd.snd
  have hf_rpow_raw := hd_rpow.hasFDerivAt.comp q hψ_fd
  have hf_rpow : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ |Real.sin s.2.2| ^ t)
      (((t / 2) * (Real.sin q.2.2 ^ 2) ^ (t / 2 - 1) *
        (2 * Real.sin q.2.2 * Real.cos q.2.2)) • clmPsi) q :=
    hf_rpow_raw.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
  have hf_R : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.1 * |Real.sin s.2.2| ^ t)
      (((|Real.sin q.2.2| ^ t) • clmR) +
        ((q.1 * ((t / 2) * (Real.sin q.2.2 ^ 2) ^ (t / 2 - 1) *
            (2 * Real.sin q.2.2 * Real.cos q.2.2))) • clmPsi)) q :=
    (hr_fd.mul hf_rpow).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
  have hf_Φ : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.2.1 - t * (s.2.2 + Real.pi / 2))
      (clmPhi - t • clmPsi) q :=
    (hφ_fd.sub ((hψ_fd.add (hasFDerivAt_const (Real.pi / 2) q)).const_mul t)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul])
  rw [liePedalFlowFun_def]; exact hf_R.prodMk (hf_Φ.prodMk hψ_fd)

/-- Pullback of `polarContactForm` along `liePedalFlow t` scales the form by `|sin ψ|^t`. -/
theorem mpullback_liePedalFlow_polarContactForm (t : ℝ) (u : polarSector) :
    (TauCeti.SmoothForm.mpullback (liePedalFlow t) (liePedalFlow t).contMDiff
        polarContactForm).1 u =
      (|Real.sin u.1.2.2| ^ t) • polarContactForm.1 u := by
  have hsin : Real.sin u.1.2.2 ≠ 0 := u.2.2
  have hrpow_id : (Real.sin u.1.2.2 ^ 2) ^ (t / 2 - 1) * Real.sin u.1.2.2 ^ 2 =
      |Real.sin u.1.2.2| ^ t := by
    calc (Real.sin u.1.2.2 ^ 2) ^ (t / 2 - 1) * Real.sin u.1.2.2 ^ 2
        = (Real.sin u.1.2.2 ^ 2) ^ (t / 2 - 1) * (Real.sin u.1.2.2 ^ 2) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (Real.sin u.1.2.2 ^ 2) ^ (t / 2 - 1 + 1) :=
          (Real.rpow_add (sq_pos_of_ne_zero hsin) _ _).symm
      _ = (Real.sin u.1.2.2 ^ 2) ^ (t / 2) := by ring_nf
      _ = |Real.sin u.1.2.2| ^ t := (abs_rpow_eq_sq_rpow_half _ _).symm
  ext w
  rw [fin1_eta w, ContinuousAlternatingMap.smul_apply, TauCeti.SmoothForm.mpullback_apply,
    fin1_map, polarContactForm_apply, polarContactForm_apply]
  have hfd := hasFDerivAt_liePedalFlowFun t hsin
  have hmfd : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (liePedalFlow t) u (w 0) :
      ℝ × ℝ × ℝ) = fderiv ℝ (liePedalFlowFun t) u.1 (jetTangentEquiv u (w 0)) := by
    have hval := (TauCeti.Manifold.mfderiv_subtype_val_comp_apply
      (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ × ℝ)) (U := polarSector)
      (f := liePedalFlow t) (w 0)).symm
    rwa [show (Subtype.val ∘ liePedalFlow t : polarSector → ℝ × ℝ × ℝ) =
        fun x : polarSector ↦ liePedalFlowFun t x.1 from rfl,
      mfderiv_comp_subtype_eq_fderiv hfd.differentiableAt (w 0)] at hval
  rw [congrArg Prod.fst hmfd, congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) hmfd, hfd.fderiv]
  simp only [liePedalFlow_coe_apply, liePedalFlowFun_apply, ContinuousLinearMap.prod_apply,
    add_apply, sub_apply, smul_apply, clmR_apply, clmPhi_apply, clmPsi_apply, smul_eq_mul]
  rw [jetTangentEquiv_apply]
  linear_combination (u.1.1 * t * Real.cos u.1.2.2 * (w 0).2.2) * hrpow_id

/-- Every `liePedalFlow t` (`t : ℝ`) preserves the coorientation of `polarContactForm`. -/
theorem preservesCoorientation_liePedalFlow (t : ℝ) :
    (liePedalFlow t).PreservesCoorientation polarContactForm polarContactForm :=
  Diffeomorph.preservesCoorientation_def.mpr fun u ↦
    ⟨|Real.sin u.1.2.2| ^ t, Real.rpow_pos_of_pos (abs_pos.mpr u.2.2) t,
      mpullback_liePedalFlow_polarContactForm t u⟩

/-- Every diffeomorphism `liePedalFlow t` (`t : ℝ`) in Sophus Lie's continuous 1-parameter group
is a contactomorphism of `(polarSector, polarContactForm)`. -/
theorem isContactomorphism_liePedalFlow (t : ℝ) :
    (liePedalFlow t).IsContactomorphism polarContactForm polarContactForm :=
  (preservesCoorientation_liePedalFlow t).isContactomorphism

end Papers.arxiv_2512_22943

end
