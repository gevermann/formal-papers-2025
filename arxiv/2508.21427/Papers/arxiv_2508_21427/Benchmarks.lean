module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.FluxAndEntropy
public import Papers.arxiv_2508_21427.RankineHugoniot
public import Papers.arxiv_2508_21427.SelfSimilarSolution

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Numerical Benchmarks for the Ultra-Relativistic Euler Equations

Formalization of the smooth manufactured convergence test (`lines 1136–1155`, including the source
erratum at `line 1145`) and the five benchmark initial-value problems (Examples 1–5,
`lines 1244–1669`) in Section 5 of Ferdinand Thein and Hendrik Ranocha,
*Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

This module re-exports `Papers.arxiv_2508_21427.SelfSimilarSolution` (Rankine–Hugoniot 3-shock
conditions `\eqref{pplus}`, `\eqref{ungl}`, `\eqref{shockvalues}` and the self-similar ODE
`\eqref{GL_ODE_sys}`, `\eqref{vvalue}`) and instantiates the shock and rarefaction theorems on the
Example 1 and Example 2 benchmark parameters.

## Main declarations

* **Manufactured convergence test solution**: `manufacturedWaveSpeed`,
  `manufacturedPressure`, `manufacturedVelocity`,
  `manufacturedConsState`, `manufacturedSource`,
  `manufacturedConsState_mem_consAdmissibleSet`,
  `manufacturedConsState_pde_residual`,
  `not_energyResidual_zero_of_literal_alpha2`.
* **Benchmark initial data (Examples 1–5) and admissibility**:
  `ex1Pressure0`, `ex1VelV0`,
  `ex1U0`, `ex1Cons0`,
  `ex1ECVelV0`, `ex1ECU0`,
  `ex1ECCons0`, `ex2Pressure0`,
  `ex2VelV0`, `ex2U0`,
  `ex2Cons0`, `ex3Pressure0`,
  `ex3Cons0`, `ex4Pressure0`,
  `ex4Cons0`, `ex5Pressure0`,
  `ex5U0`, `ex5Cons0`,
  `benchmarks_mem_consAdmissibleSet`,
  `benchmarks_validSpaceDim_admissible`,
  `existsUnique_selfSimilarSolution_and_shockRoot_one`,
  `existsUnique_ex1_selfSimilarShock`,
  `existsUnique_ex1EC_selfSimilarShock`,
  `exists_ex2_selfSimilarRarefaction_local`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 5:
  - `lines 1136–1155`: `manufacturedWaveSpeed`, `manufacturedPressure`, `manufacturedVelocity`,
    `manufacturedConsState`, `manufacturedSource`, `manufacturedConsState_pde_residual`,
    `not_energyResidual_zero_of_literal_alpha2`.
  - `lines 1196–1243`, `1349–1360`: re-exported from `SelfSimilarSolution` and instantiated at
    Example 1 (`existsUnique_ex1_selfSimilarShock`, `existsUnique_ex1EC_selfSimilarShock`) and
    Example 2 (`exists_ex2_selfSimilarRarefaction_local`).
  - `lines 1244–1669`: Examples 1–5 initial states and admissibility theorems (`ex5U0` uses
    `‖x‖ < 1` and complement `1 ≤ ‖x‖`, matching `line 1651` and `line 1663` for `\mathbf{x} \geq 1`
    on `line 1664`).

## Formalization Notes

* `line 1145` (`arXiv:2508.21427`, `manuscript_thein_ranocha_rev1.tex`): the manufactured wave
  speeds are written `\alpha_2 = \sqrt{10}{4}` and `\alpha_3 = \sqrt{15}{4}` without `\frac`,
  evaluating literally to `4 \sqrt{10}` and `4 \sqrt{15}` rather than `\sqrt{10}/4` and
  `\sqrt{15}/4`. Theorem `not_energyResidual_zero_of_literal_alpha2` verifies that using
  `4 * Real.sqrt 10` makes the energy equation residual at `(t = 0, x = 0)` equal
  `-15 * Real.sqrt 10 ≠ 0`.
-/


@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators

/-! ### 1. Manufactured Convergence Test Solution (`lines 1136–1155`) -/

section ManufacturedSolution

/-- Wave speed `α_d = √(5 d) / 4` of the smooth manufactured convergence test solution. -/
noncomputable def manufacturedWaveSpeed (d : ℕ) : ℝ := Real.sqrt (5 * d) / 4
theorem manufacturedWaveSpeed_def :
    manufacturedWaveSpeed = fun d : ℕ ↦ Real.sqrt (5 * d) / 4 := rfl
@[simp, grind =] theorem manufacturedWaveSpeed_apply (d : ℕ) :
    manufacturedWaveSpeed d = Real.sqrt (5 * d) / 4 := rfl

/-- Explicit 2D manufactured wave speed `α_2 = √10 / 4`. -/
theorem manufacturedWaveSpeed_two : manufacturedWaveSpeed 2 = Real.sqrt 10 / 4 := by
  rw [manufacturedWaveSpeed_apply]; norm_num

/-- Explicit 3D manufactured wave speed `α_3 = √15 / 4`. -/
theorem manufacturedWaveSpeed_three : manufacturedWaveSpeed 3 = Real.sqrt 15 / 4 := by
  rw [manufacturedWaveSpeed_apply]; norm_num

/-- Strict positivity of `manufacturedWaveSpeed d` for `0 < d`. -/
theorem manufacturedWaveSpeed_pos {d : ℕ} (hd : 0 < d) : 0 < manufacturedWaveSpeed d := by
  have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; rw [manufacturedWaveSpeed_apply]; positivity

/-- Manufactured pressure `p(t, x) = 2 + sin((∑ j, x_j) - α_d t)`. -/
noncomputable def manufacturedPressure (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 + Real.sin ((∑ j : Fin d, x j) - manufacturedWaveSpeed d * t)
theorem manufacturedPressure_def (d : ℕ) : manufacturedPressure d =
    fun t x ↦ 2 + Real.sin ((∑ j : Fin d, x j) - manufacturedWaveSpeed d * t) := rfl
@[simp, grind =] theorem manufacturedPressure_apply (d : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : manufacturedPressure d t x =
      2 + Real.sin ((∑ j : Fin d, x j) - manufacturedWaveSpeed d * t) := rfl

/-- Uniform positive lower bound `1 ≤ manufacturedPressure d t x`. -/
theorem one_le_manufacturedPressure (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    1 ≤ manufacturedPressure d t x := by
  rw [manufacturedPressure_apply]
  linarith [Real.neg_one_le_sin ((∑ j : Fin d, x j) - manufacturedWaveSpeed d * t)]

/-- Strict positivity `0 < manufacturedPressure d t x`. -/
theorem manufacturedPressure_pos (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < manufacturedPressure d t x :=
  lt_of_lt_of_le zero_lt_one (one_le_manufacturedPressure d t x)

/-- Manufactured constant dimensionless velocity `u_j = 1 / (2 √d)`. -/
noncomputable def manufacturedVelocity (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ ↦ 1 / (2 * Real.sqrt d)
theorem manufacturedVelocity_def (d : ℕ) :
    manufacturedVelocity d = WithLp.toLp 2 fun _ ↦ 1 / (2 * Real.sqrt d) := rfl
@[simp, grind =] theorem manufacturedVelocity_apply (d : ℕ) (j : Fin d) :
    manufacturedVelocity d j = 1 / (2 * Real.sqrt d) := rfl

/-- Squared norm `‖manufacturedVelocity d‖² = 1 / 4` for `0 < d`. -/
theorem norm_sq_manufacturedVelocity {d : ℕ} (hd : 0 < d) :
    ‖manufacturedVelocity d‖ ^ 2 = 1 / 4 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [manufacturedVelocity_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']; ring

/-- Lorentz factor `Γ(manufacturedVelocity d) = √5 / 2` for `0 < d`. -/
theorem lorentzFactor_manufacturedVelocity {d : ℕ} (hd : 0 < d) :
    lorentzFactor (manufacturedVelocity d) = Real.sqrt 5 / 2 := by
  rw [lorentzFactor_apply, norm_sq_manufacturedVelocity hd,
    show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Manufactured conserved state `w(t, x) = primToCons p(t, x) u`. -/
noncomputable def manufacturedConsState (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1) → ℝ :=
  primToCons (manufacturedPressure d t x) (manufacturedVelocity d)
theorem manufacturedConsState_def (d : ℕ) : manufacturedConsState d =
    fun t x ↦ primToCons (manufacturedPressure d t x) (manufacturedVelocity d) := rfl
theorem manufacturedConsState_apply (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) : manufacturedConsState d t x i =
      primToCons (manufacturedPressure d t x) (manufacturedVelocity d) i := rfl

/-- The manufactured conserved state lies in `consAdmissibleSet d` everywhere. -/
theorem manufacturedConsState_mem_consAdmissibleSet (d : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : manufacturedConsState d t x ∈ consAdmissibleSet d :=
  primToCons_mem_consAdmissibleSet (manufacturedPressure_pos d t x) (manufacturedVelocity d)

/-- Manufactured source vector `(3/4 cos(...), ..., 3/4 cos(...), 0)` (`lines 1146–1150`). -/
noncomputable def manufacturedSource (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1) → ℝ :=
  Fin.lastCases 0
    (fun _ ↦ (3 / 4 : ℝ) * Real.cos ((∑ j : Fin d, x j) - manufacturedWaveSpeed d * t))
theorem manufacturedSource_def (d : ℕ) : manufacturedSource d = fun t x ↦ Fin.lastCases 0
    (fun _ ↦ (3 / 4 : ℝ) * Real.cos ((∑ j : Fin d, x j) - manufacturedWaveSpeed d * t)) := rfl
theorem manufacturedSource_apply (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) : manufacturedSource d t x i = Fin.lastCases 0
      (fun _ ↦ (3 / 4 : ℝ) * Real.cos ((∑ j : Fin d, x j) - manufacturedWaveSpeed d * t)) i := rfl

/-- Spatial momentum source component `s_j = 3 / 4 * cos(...)`. -/
@[simp, grind =] theorem manufacturedSource_castSucc (d : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : manufacturedSource d t x j.castSucc =
      (3 / 4 : ℝ) * Real.cos ((∑ m : Fin d, x m) - manufacturedWaveSpeed d * t) := by
  simp [manufacturedSource_apply]

/-- Energy source component vanishes (`s_{d+1} = 0`). -/
@[simp, grind =] theorem manufacturedSource_last (d : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : manufacturedSource d t x (Fin.last d) = 0 := by
  simp [manufacturedSource_apply]

private lemma sum_add_smul_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (s : ℝ) :
    ∑ j : Fin d, (x + s • EuclideanSpace.single k (1 : ℝ)) j = (∑ j : Fin d, x j) + s := by
  have hterm : ∀ j : Fin d,
      (x + s • EuclideanSpace.single k (1 : ℝ)) j = x j + (if j = k then s else 0) := fun j ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp

private lemma hasDerivAt_sinusoidal_time {d : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ 2 + Real.sin ((∑ j : Fin d, x j) - α * τ))
      (-α * Real.cos ((∑ j : Fin d, x j) - α * t)) t := by
  have harg : HasDerivAt (fun τ : ℝ ↦ (∑ j : Fin d, x j) - α * τ) (-α) t := by
    simpa using (hasDerivAt_const t (∑ j : Fin d, x j)).fun_sub ((hasDerivAt_id' t).const_mul α)
  exact ((hasDerivAt_const t (2 : ℝ)).fun_add ((Real.hasDerivAt_sin _).comp t harg)).congr_deriv
    (by ring)

private lemma hasDerivAt_sinusoidal_space {d : ℕ} (α t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : HasDerivAt (fun s : ℝ ↦
      2 + Real.sin ((∑ j : Fin d, (x + s • EuclideanSpace.single k (1 : ℝ)) j) - α * t))
      (Real.cos ((∑ j : Fin d, x j) - α * t)) (0 : ℝ) := by
  have hfn : (fun s : ℝ ↦
      2 + Real.sin ((∑ j : Fin d, (x + s • EuclideanSpace.single k (1 : ℝ)) j) - α * t)) =
      fun s : ℝ ↦ 2 + Real.sin ((∑ j : Fin d, x j) + s - α * t) := by
    funext s; rw [sum_add_smul_single]
  rw [hfn]
  have harg : HasDerivAt (fun s : ℝ ↦ (∑ j : Fin d, x j) + s - α * t) 1 (0 : ℝ) := by
    simpa using (((hasDerivAt_const (0 : ℝ) (∑ j : Fin d, x j)).fun_add
      (hasDerivAt_id' (0 : ℝ))).sub_const (α * t))
  exact ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_add
    ((Real.hasDerivAt_sin _).comp (0 : ℝ) harg)).congr_deriv (by simp)

private lemma sinusoidal_wave_residual {d : ℕ} (hd : 0 < d) (α t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    let p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun τ y ↦ 2 + Real.sin ((∑ j : Fin d, y j) - α * τ)
    let w : ℝ → EuclideanSpace ℝ (Fin d) → Fin (d + 1) → ℝ :=
      fun τ y ↦ primToCons (p τ y) (manufacturedVelocity d)
    deriv (fun τ : ℝ ↦ w τ x i) t + ∑ k : Fin d, deriv (fun s : ℝ ↦
      consFlux k (w t (x + s • EuclideanSpace.single k (1 : ℝ))) i) (0 : ℝ) =
      Fin.lastCases
        ((Real.sqrt (5 * d) - 4 * α) * Real.cos ((∑ j : Fin d, x j) - α * t))
        (fun _ ↦ (2 - α * Real.sqrt (5 / d)) * Real.cos ((∑ j : Fin d, x j) - α * t)) i := by
  intro p w; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hp_pos : ∀ τ y, 0 < p τ y := fun τ y ↦ by
    dsimp only [p]; linarith [Real.neg_one_le_sin ((∑ j : Fin d, y j) - α * τ)]
  have hnorm : ‖manufacturedVelocity d‖ ^ 2 = 1 / 4 := norm_sq_manufacturedVelocity hd
  have hΓ : lorentzFactor (manufacturedVelocity d) = Real.sqrt 5 / 2 :=
    lorentzFactor_manufacturedVelocity hd
  have hcoeff : ∀ j : Fin d,
      4 * manufacturedVelocity d j * lorentzFactor (manufacturedVelocity d) =
        Real.sqrt (5 / d) := fun j ↦ by
    rw [manufacturedVelocity_apply, hΓ, Real.sqrt_div (by norm_num)]; field_simp [hsd]; ring
  have hsum_coeff : (d : ℝ) * Real.sqrt (5 / d) = Real.sqrt (5 * d) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
    calc (d : ℝ) * (Real.sqrt 5 / Real.sqrt d) = Real.sqrt d ^ 2 * (Real.sqrt 5 / Real.sqrt d) :=
          by rw [Real.sq_sqrt hd_pos.le]
      _ = Real.sqrt 5 * Real.sqrt d := by field_simp [hsd]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have ht_fn : (fun τ : ℝ ↦ w τ x (Fin.last d)) = fun τ : ℝ ↦ 4 * p τ x := by
      funext τ; dsimp only [w]; rw [primToCons_last, hnorm]; ring
    have hx_fn : ∀ k : Fin d,
        (fun s : ℝ ↦ consFlux k (w t (x + s • EuclideanSpace.single k (1 : ℝ))) (Fin.last d)) =
          fun s : ℝ ↦ Real.sqrt (5 / d) * p t (x + s • EuclideanSpace.single k (1 : ℝ)) :=
      fun k ↦ by funext s; dsimp only [w]
                 rw [consFlux_primToCons k (hp_pos t _), primFlux_last, ← hcoeff k]; ring
    have hdt : HasDerivAt (fun τ : ℝ ↦ w τ x (Fin.last d))
        (-4 * α * Real.cos ((∑ j : Fin d, x j) - α * t)) t := by
      rw [ht_fn]; exact ((hasDerivAt_sinusoidal_time α x t).const_mul 4).congr_deriv (by ring)
    have hdx : ∀ k : Fin d, HasDerivAt
        (fun s : ℝ ↦ consFlux k (w t (x + s • EuclideanSpace.single k (1 : ℝ))) (Fin.last d))
        (Real.sqrt (5 / d) * Real.cos ((∑ j : Fin d, x j) - α * t)) (0 : ℝ) := fun k ↦ by
      rw [hx_fn k]; exact (hasDerivAt_sinusoidal_space α t x k).const_mul _
    rw [hdt.deriv]; simp_rw [fun k ↦ (hdx k).deriv]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Fin.lastCases_last]
    linear_combination Real.cos ((∑ j : Fin d, x j) - α * t) * hsum_coeff
  · have ht_fn : (fun τ : ℝ ↦ w τ x j.castSucc) = fun τ : ℝ ↦ Real.sqrt (5 / d) * p τ x := by
      funext τ; dsimp only [w]; rw [primToCons_castSucc, ← hcoeff j]; ring
    have hx_fn : ∀ k : Fin d,
        (fun s : ℝ ↦ consFlux k (w t (x + s • EuclideanSpace.single k (1 : ℝ))) j.castSucc) =
          fun s : ℝ ↦ ((if j = k then (1 : ℝ) else 0) + 1 / d) *
            p t (x + s • EuclideanSpace.single k (1 : ℝ)) := fun k ↦ by
      funext s; dsimp only [w]
      rw [consFlux_primToCons k (hp_pos t _), primFlux_castSucc, manufacturedVelocity_apply,
        manufacturedVelocity_apply]
      have hsq : 4 * (1 / (2 * Real.sqrt d)) * (1 / (2 * Real.sqrt d)) = 1 / (d : ℝ) := by
        field_simp [hsd]; rw [Real.sq_sqrt hd_pos.le]; ring
      split_ifs <;> linear_combination p t (x + s • EuclideanSpace.single k (1 : ℝ)) * hsq
    have hdt : HasDerivAt (fun τ : ℝ ↦ w τ x j.castSucc)
        (-(α * Real.sqrt (5 / d)) * Real.cos ((∑ m : Fin d, x m) - α * t)) t := by
      rw [ht_fn]; exact ((hasDerivAt_sinusoidal_time α x t).const_mul _).congr_deriv (by ring)
    have hdx : ∀ k : Fin d, HasDerivAt
        (fun s : ℝ ↦ consFlux k (w t (x + s • EuclideanSpace.single k (1 : ℝ))) j.castSucc)
        (((if j = k then (1 : ℝ) else 0) + 1 / (d : ℝ)) *
          Real.cos ((∑ m : Fin d, x m) - α * t)) (0 : ℝ) := fun k ↦ by
      rw [hx_fn k]; exact (hasDerivAt_sinusoidal_space α t x k).const_mul _
    rw [hdt.deriv]
    simp_rw [fun k ↦ (hdx k).deriv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Fin.lastCases_castSucc]
    have hd_cancel : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd_pos.ne']
    rw [hd_cancel]; ring

/-- The manufactured state `manufacturedConsState d` satisfies the forced ultra-relativistic Euler
equations `\partial_t w + \sum_k \partial_{x_k} F_k(w) = manufacturedSource` for `0 < d`. -/
theorem manufacturedConsState_pde_residual {d : ℕ} (hd : 0 < d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    deriv (fun τ : ℝ ↦ manufacturedConsState d τ x i) t + ∑ k : Fin d, deriv (fun s : ℝ ↦
      consFlux k (manufacturedConsState d t (x + s • EuclideanSpace.single k (1 : ℝ))) i) 0 =
      manufacturedSource d t x i := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hres := sinusoidal_wave_residual hd (manufacturedWaveSpeed d) t x i
  have hα : manufacturedWaveSpeed d = Real.sqrt (5 * d) / 4 := manufacturedWaveSpeed_apply d
  have h1 : Real.sqrt (5 * d) - 4 * manufacturedWaveSpeed d = 0 := by rw [hα]; ring
  have h2 : 2 - manufacturedWaveSpeed d * Real.sqrt (5 / d) = 3 / 4 := by
    rw [hα, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [hsd]; rw [h5]; ring
  simpa only [manufacturedConsState_def, manufacturedPressure_def, manufacturedSource_apply,
    h1, zero_mul, h2] using hres

/-- Erratum counterexample for `line 1145` (`\alpha_2 = \sqrt{10}{4}` missing `\frac`):
replacing `manufacturedWaveSpeed 2` by `4 * Real.sqrt 10` yields energy residual
`-15 * Real.sqrt 10 ≠ 0` at `(t = 0, x = 0)`. -/
theorem not_energyResidual_zero_of_literal_alpha2 :
    let wLit : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ := fun t x ↦
      primToCons (2 + Real.sin ((∑ j : Fin 2, x j) - 4 * Real.sqrt 10 * t))
        (manufacturedVelocity 2)
    let res : ℝ := deriv (fun τ : ℝ ↦ wLit τ 0 (Fin.last 2)) 0 + ∑ k : Fin 2, deriv
      (fun s : ℝ ↦ consFlux k (wLit 0 (0 + s • EuclideanSpace.single k (1 : ℝ))) (Fin.last 2)) 0
    res = -15 * Real.sqrt 10 ∧ res ≠ 0 := by
  intro wLit res
  have hres := sinusoidal_wave_residual (d := 2) (by norm_num) (4 * Real.sqrt 10) 0 0 (Fin.last 2)
  have h10 : Real.sqrt (5 * (2 : ℕ)) = Real.sqrt 10 := by norm_num
  have hcos : Real.cos ((∑ j : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) j) -
      4 * Real.sqrt 10 * 0) = 1 := by simp
  rw [Fin.lastCases_last, h10, hcos, mul_one] at hres
  have hval : res = -15 * Real.sqrt 10 := by
    change res = Real.sqrt 10 - 4 * (4 * Real.sqrt 10) at hres; linarith
  exact ⟨hval, hval ▸ mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne'⟩

end ManufacturedSolution

/-! ### 2. Benchmark Initial Data (Examples 1–5) and Admissibility (`lines 1244–1669`) -/

section BenchmarkInitialData

private lemma uFromRelVelocity_radial_of_sq {d : ℕ} {v uVal s : ℝ}
    (hs_pos : 0 < s) (hs_sq : 1 - v ^ 2 = s ^ 2) (hdiv : v / s = uVal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    uFromRelVelocity (v • ((‖x‖⁻¹) • x)) = (uVal / ‖x‖) • x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdir : ‖(‖x‖⁻¹) • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnx]
  have hnorm_sq : ‖v • ((‖x‖⁻¹) • x)‖ ^ 2 = v ^ 2 := by
    rw [norm_smul, hdir, mul_one, Real.norm_eq_abs, sq_abs]
  rw [uFromRelVelocity_apply, hnorm_sq, hs_sq, Real.sqrt_sq hs_pos.le, smul_smul, smul_smul]
  congr 1; rw [← hdiv]; field_simp [hs_pos.ne', hnx]

private lemma neg_inv_sqrt_mem_Ioo {n : ℝ} (hn : 1 < n) :
    -1 / Real.sqrt n ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hsn : 1 < Real.sqrt n := by rw [Real.lt_sqrt (by norm_num)]; linarith
  refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  rw [neg_div, neg_lt_neg_iff, div_lt_one (by positivity)]; exact hsn

/-- Constant initial pressure `p₀ = 1` for Example 1 (`lines 1244–1249`). -/
def ex1Pressure0 : ℝ := 1
theorem ex1Pressure0_def : ex1Pressure0 = 1 := rfl

/-- Constant initial radial speed `v₀ = -1 / √2` for the Example 1 shock (`line 1244`). -/
noncomputable def ex1VelV0 : ℝ := -1 / Real.sqrt 2
theorem ex1VelV0_def : ex1VelV0 = -1 / Real.sqrt 2 := rfl

/-- Subluminal inward velocity bound `ex1VelV0 ∈ (-1, 0)`. -/
theorem ex1VelV0_mem_Ioo : ex1VelV0 ∈ Set.Ioo (-1 : ℝ) 0 := neg_inv_sqrt_mem_Ioo (by norm_num)

/-- Multi-dimensional initial velocity `u(0, x) = -x / ‖x‖` (`x ≠ 0`), `0` at `x = 0` (`line 1248`).
-/
noncomputable def ex1U0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if x = 0 then 0 else (-1 / ‖x‖) • x
theorem ex1U0_def {d : ℕ} : (ex1U0 (d := d)) = fun x ↦ if x = 0 then 0 else (-1 / ‖x‖) • x := rfl
@[simp, grind =] theorem ex1U0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex1U0 x = if x = 0 then 0 else (-1 / ‖x‖) • x := rfl

/-- Velocity transformation check for Example 1 shock: `u(v₀ x / ‖x‖) = ex1U0 x` (`x ≠ 0`). -/
theorem uFromRelVelocity_ex1VelV0 {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    uFromRelVelocity (ex1VelV0 • ((‖x‖⁻¹) • x)) = ex1U0 x := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : 1 - ex1VelV0 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [ex1VelV0_def, div_pow, neg_sq, one_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdiv : ex1VelV0 / (1 / Real.sqrt 2) = -1 := by rw [ex1VelV0_def]; field_simp [hs2]
  rw [uFromRelVelocity_radial_of_sq (by positivity) hsq hdiv hx, ex1U0_apply]
  simp only [hx, ↓reduceIte]

/-- Conserved initial state for Example 1 (`line 1248`). -/
noncomputable def ex1Cons0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  primToCons ex1Pressure0 (ex1U0 x)
theorem ex1Cons0_def {d : ℕ} :
    (ex1Cons0 (d := d)) = fun x ↦ primToCons ex1Pressure0 (ex1U0 x) := rfl
@[simp, grind =] theorem ex1Cons0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex1Cons0 x = primToCons ex1Pressure0 (ex1U0 x) := rfl

/-- Constant initial radial speed `v₀ = -1 / √26` for the Example 1 entropy-rate test (`line 1316`).
-/
noncomputable def ex1ECVelV0 : ℝ := -1 / Real.sqrt 26
theorem ex1ECVelV0_def : ex1ECVelV0 = -1 / Real.sqrt 26 := rfl

/-- Subluminal inward velocity bound `ex1ECVelV0 ∈ (-1, 0)`. -/
theorem ex1ECVelV0_mem_Ioo : ex1ECVelV0 ∈ Set.Ioo (-1 : ℝ) 0 := neg_inv_sqrt_mem_Ioo (by norm_num)

/-- Multi-dimensional initial velocity `u(0, x) = -(1/5) x / ‖x‖` (`x ≠ 0`), `0` at `x = 0`. -/
noncomputable def ex1ECU0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if x = 0 then 0 else (-(1 / 5 : ℝ) / ‖x‖) • x
theorem ex1ECU0_def {d : ℕ} :
    (ex1ECU0 (d := d)) = fun x ↦ if x = 0 then 0 else (-(1 / 5 : ℝ) / ‖x‖) • x := rfl
@[simp, grind =] theorem ex1ECU0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex1ECU0 x = if x = 0 then 0 else (-(1 / 5 : ℝ) / ‖x‖) • x := rfl

/-- Velocity transformation check for the Example 1 entropy-rate test (`lines 1316–1320`). -/
theorem uFromRelVelocity_ex1ECVelV0 {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    uFromRelVelocity (ex1ECVelV0 • ((‖x‖⁻¹) • x)) = ex1ECU0 x := by
  have hs26 : Real.sqrt 26 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : 1 - ex1ECVelV0 ^ 2 = (5 / Real.sqrt 26) ^ 2 := by
    rw [ex1ECVelV0_def, div_pow, neg_sq, one_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdiv : ex1ECVelV0 / (5 / Real.sqrt 26) = -(1 / 5 : ℝ) := by
    rw [ex1ECVelV0_def]; field_simp [hs26]
  rw [uFromRelVelocity_radial_of_sq (by positivity) hsq hdiv hx, ex1ECU0_apply]
  simp only [hx, ↓reduceIte]

/-- Conserved initial state for the Example 1 entropy-rate test (`line 1320`). -/
noncomputable def ex1ECCons0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  primToCons ex1Pressure0 (ex1ECU0 x)
theorem ex1ECCons0_def {d : ℕ} :
    (ex1ECCons0 (d := d)) = fun x ↦ primToCons ex1Pressure0 (ex1ECU0 x) := rfl
@[simp, grind =] theorem ex1ECCons0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex1ECCons0 x = primToCons ex1Pressure0 (ex1ECU0 x) := rfl

/-- Constant initial pressure `p₀ = 1` for Example 2 (`line 1353`). -/
def ex2Pressure0 : ℝ := 1
theorem ex2Pressure0_def : ex2Pressure0 = 1 := rfl

/-- Constant initial radial speed `v₀ = 1 / √5` for Example 2 (`line 1353`). -/
noncomputable def ex2VelV0 : ℝ := 1 / Real.sqrt 5
theorem ex2VelV0_def : ex2VelV0 = 1 / Real.sqrt 5 := rfl

/-- Subluminal outward velocity bound `ex2VelV0 ∈ (0, 1)`. -/
theorem ex2VelV0_mem_Ioo : ex2VelV0 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ex2VelV0_def]
  have hs5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨div_pos one_pos (by positivity), (div_lt_one (by positivity)).mpr hs5⟩

/-- Multi-dimensional initial velocity `u(0, x) = (1/2) x / ‖x‖` (`x ≠ 0`), `0` at `x = 0`. -/
noncomputable def ex2U0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if x = 0 then 0 else ((1 / 2 : ℝ) / ‖x‖) • x
theorem ex2U0_def {d : ℕ} :
    (ex2U0 (d := d)) = fun x ↦ if x = 0 then 0 else ((1 / 2 : ℝ) / ‖x‖) • x := rfl
@[simp, grind =] theorem ex2U0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex2U0 x = if x = 0 then 0 else ((1 / 2 : ℝ) / ‖x‖) • x := rfl

/-- Velocity transformation check for Example 2 (`lines 1353–1357`). -/
theorem uFromRelVelocity_ex2VelV0 {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    uFromRelVelocity (ex2VelV0 • ((‖x‖⁻¹) • x)) = ex2U0 x := by
  have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : 1 - ex2VelV0 ^ 2 = (2 / Real.sqrt 5) ^ 2 := by
    rw [ex2VelV0_def, div_pow, one_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdiv : ex2VelV0 / (2 / Real.sqrt 5) = (1 / 2 : ℝ) := by rw [ex2VelV0_def]; field_simp [hs5]
  rw [uFromRelVelocity_radial_of_sq (by positivity) hsq hdiv hx, ex2U0_apply]
  simp only [hx, ↓reduceIte]

/-- Conserved initial state for Example 2 (`line 1357`). -/
noncomputable def ex2Cons0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  primToCons ex2Pressure0 (ex2U0 x)
theorem ex2Cons0_def {d : ℕ} :
    (ex2Cons0 (d := d)) = fun x ↦ primToCons ex2Pressure0 (ex2U0 x) := rfl
@[simp, grind =] theorem ex2Cons0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex2Cons0 x = primToCons ex2Pressure0 (ex2U0 x) := rfl

/-- Initial pressure for Example 3 (expansion of a spherical bubble, `lines 1418–1423`). -/
noncomputable def ex3Pressure0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖x‖ ≤ 1 then 1 else 0.1
theorem ex3Pressure0_def {d : ℕ} :
    (ex3Pressure0 (d := d)) = fun x ↦ if ‖x‖ ≤ 1 then 1 else 0.1 := rfl
@[simp, grind =] theorem ex3Pressure0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex3Pressure0 x = if ‖x‖ ≤ 1 then 1 else 0.1 := rfl

/-- Conserved initial state for Example 3 (`u₀ = 0`, `lines 1418–1423`). -/
noncomputable def ex3Cons0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  primToCons (ex3Pressure0 x) 0
theorem ex3Cons0_def {d : ℕ} :
    (ex3Cons0 (d := d)) = fun x ↦ primToCons (ex3Pressure0 x) 0 := rfl
@[simp, grind =] theorem ex3Cons0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex3Cons0 x = primToCons (ex3Pressure0 x) 0 := rfl

/-- Initial pressure for Example 4 (collapse of a spherical bubble, `lines 1553–1558`). -/
noncomputable def ex4Pressure0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖x‖ ≤ 1 then 0.1 else 1
theorem ex4Pressure0_def {d : ℕ} :
    (ex4Pressure0 (d := d)) = fun x ↦ if ‖x‖ ≤ 1 then 0.1 else 1 := rfl
@[simp, grind =] theorem ex4Pressure0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex4Pressure0 x = if ‖x‖ ≤ 1 then 0.1 else 1 := rfl

/-- Conserved initial state for Example 4 (`u₀ = 0`, `lines 1553–1558`). -/
noncomputable def ex4Cons0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  primToCons (ex4Pressure0 x) 0
theorem ex4Cons0_def {d : ℕ} :
    (ex4Cons0 (d := d)) = fun x ↦ primToCons (ex4Pressure0 x) 0 := rfl
@[simp, grind =] theorem ex4Cons0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex4Cons0 x = primToCons (ex4Pressure0 x) 0 := rfl

/-- Constant initial pressure `p₀ = 1` for Example 5 (`line 1661`). -/
def ex5Pressure0 : ℝ := 1
theorem ex5Pressure0_def : ex5Pressure0 = 1 := rfl

/-- Multi-dimensional initial sine-shaped radial velocity for Example 5 (`lines 1661–1667`),
explicitly guarded at `x = 0`. -/
noncomputable def ex5U0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if x = 0 then 0 else if ‖x‖ < 1 then (Real.sin (2 * Real.pi * ‖x‖) / ‖x‖) • x else 0
theorem ex5U0_def {d : ℕ} : (ex5U0 (d := d)) =
    fun x ↦ if x = 0 then 0 else if ‖x‖ < 1 then (Real.sin (2 * Real.pi * ‖x‖) / ‖x‖) • x else 0 :=
  rfl
@[simp, grind =] theorem ex5U0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ex5U0 x =
    if x = 0 then 0 else if ‖x‖ < 1 then (Real.sin (2 * Real.pi * ‖x‖) / ‖x‖) • x else 0 := rfl

/-- Equivalence of `ex5U0` with the unguarded piecewise expression on `‖x‖ < 1`. -/
theorem ex5U0_eq_ite_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex5U0 x = if ‖x‖ < 1 then (Real.sin (2 * Real.pi * ‖x‖) / ‖x‖) • x else 0 := by
  rw [ex5U0_apply]; by_cases hx : x = 0 <;> simp [hx]

/-- Conserved initial state for Example 5 (`lines 1661–1667`). -/
noncomputable def ex5Cons0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  primToCons ex5Pressure0 (ex5U0 x)
theorem ex5Cons0_def {d : ℕ} :
    (ex5Cons0 (d := d)) = fun x ↦ primToCons ex5Pressure0 (ex5U0 x) := rfl
@[simp, grind =] theorem ex5Cons0_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ex5Cons0 x = primToCons ex5Pressure0 (ex5U0 x) := rfl

/-- Universal admissibility of all five benchmark initial states at every point
`x : EuclideanSpace ℝ (Fin d)` (for every dimension `d`, including `ValidSpaceDim d`). -/
theorem benchmarks_mem_consAdmissibleSet (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ex1Cons0 x ∈ consAdmissibleSet d ∧ ex1ECCons0 x ∈ consAdmissibleSet d ∧
      ex2Cons0 x ∈ consAdmissibleSet d ∧ ex3Cons0 x ∈ consAdmissibleSet d ∧
      ex4Cons0 x ∈ consAdmissibleSet d ∧ ex5Cons0 x ∈ consAdmissibleSet d := by
  have hp3 : 0 < ex3Pressure0 x := by rw [ex3Pressure0_apply]; split_ifs <;> norm_num
  have hp4 : 0 < ex4Pressure0 x := by rw [ex4Pressure0_apply]; split_ifs <;> norm_num
  exact ⟨primToCons_mem_consAdmissibleSet one_pos (ex1U0 x),
    primToCons_mem_consAdmissibleSet one_pos (ex1ECU0 x),
    primToCons_mem_consAdmissibleSet one_pos (ex2U0 x),
    primToCons_mem_consAdmissibleSet hp3 0, primToCons_mem_consAdmissibleSet hp4 0,
    primToCons_mem_consAdmissibleSet one_pos (ex5U0 x)⟩

/-- Admissibility of all five benchmark initial states under `ValidSpaceDim d` (`d ∈ {2, 3}`). -/
theorem benchmarks_validSpaceDim_admissible {d : ℕ} (hd : ValidSpaceDim d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ValidSpaceDim d ∧ ex1Cons0 x ∈ consAdmissibleSet d ∧ ex1ECCons0 x ∈ consAdmissibleSet d ∧
      ex2Cons0 x ∈ consAdmissibleSet d ∧ ex3Cons0 x ∈ consAdmissibleSet d ∧
      ex4Cons0 x ∈ consAdmissibleSet d ∧ ex5Cons0 x ∈ consAdmissibleSet d :=
  ⟨hd, benchmarks_mem_consAdmissibleSet d x⟩

/-- Specialization of `existsUnique_selfSimilarSolution_and_shockRoot` to `p₀ = 1`
(`\eqref{GL_ODE_sys}`, `line 1222`, Example 1). -/
theorem existsUnique_selfSimilarSolution_and_shockRoot_one {d : ℕ} (hd : ValidSpaceDim d)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0) :
    ∃ (a θ_max : ℝ) (V P : ℝ → ℝ), a < 0 ∧ Real.sqrt 3 < θ_max ∧ V 0 = v₀ ∧ P 0 = 1 ∧
      (∀ θ ∈ Set.Ioo a θ_max, V θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P θ ∧ 0 < selfSimilarDenom θ (V θ) ∧
        HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ ∧
        HasDerivAt P (selfSimilarOdeP d θ (V θ) (P θ)) θ) ∧
      (∀ θ ∈ Set.Ico 0 θ_max, V θ ∈ Set.Ioo (-1 : ℝ) 0 ∧ 0 < P θ ∧ 0 < selfSimilarDenom θ (V θ)) ∧
      (∀ (T : ℝ) (V₁ P₁ : ℝ → ℝ), 0 < T → V₁ 0 = v₀ → P₁ 0 = 1 →
        (∀ θ ∈ Set.Ico 0 T, V₁ θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P₁ θ ∧
          0 < selfSimilarDenom θ (V₁ θ) ∧
          HasDerivWithinAt V₁ (selfSimilarOdeV d θ (V₁ θ)) (Set.Ici 0) θ ∧
          HasDerivWithinAt P₁ (selfSimilarOdeP d θ (V₁ θ) (P₁ θ)) (Set.Ici 0) θ) →
        T ≤ θ_max ∧ Set.EqOn V₁ V (Set.Ico 0 T) ∧ Set.EqOn P₁ P (Set.Ico 0 T)) ∧
      Real.sqrt (v₀ ^ 2 + 3) - v₀ < 3 ∧
      (∃! θ_tilde : ℝ, Real.sqrt 3 < θ_tilde ∧ θ_tilde < Real.sqrt (v₀ ^ 2 + 3) - v₀ ∧
        θ_tilde < θ_max ∧ V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2) ∧
      (∀ θ_tilde : ℝ, Real.sqrt 3 < θ_tilde → θ_tilde < Real.sqrt (v₀ ^ 2 + 3) - v₀ →
        θ_tilde < θ_max → V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2 →
        let s_tilde := 1 / θ_tilde; let vPlus := V θ_tilde; let pPlus := P θ_tilde
        let pMinus := pPlus * (3 * (1 - s_tilde ^ 2)) / (9 * s_tilde ^ 2 - 1)
        1 / 3 < s_tilde ∧ s_tilde < 1 / Real.sqrt 3 ∧ 0 < pPlus ∧ pPlus < pMinus ∧
        vPlus ∈ Set.Ioo (-1 : ℝ) 0 ∧
        pPlus / pMinus = (9 * s_tilde ^ 2 - 1) / (3 * (1 - s_tilde ^ 2)) ∧
        vPlus = (3 / 2 : ℝ) * s_tilde - 1 / (2 * s_tilde) ∧
        IsRankineHugoniotJump s_tilde pMinus 0 pPlus vPlus) :=
  existsUnique_selfSimilarSolution_and_shockRoot hd hv₀ one_pos

/-- Concrete instantiation of `existsUnique_selfSimilarSolution_and_shockRoot` for the Example 1
expanding shock wave (`v₀ = ex1VelV0 = -1 / √2`, `p₀ = ex1Pressure0 = 1`, `lines 1244–1255`). -/
theorem existsUnique_ex1_selfSimilarShock {d : ℕ} (hd : ValidSpaceDim d) :
    ∃ (a θ_max : ℝ) (V P : ℝ → ℝ),
      a < 0 ∧ Real.sqrt 3 < θ_max ∧ V 0 = ex1VelV0 ∧ P 0 = ex1Pressure0 ∧
      (∀ θ ∈ Set.Ioo a θ_max,
        V θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P θ ∧ 0 < selfSimilarDenom θ (V θ) ∧
        HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ ∧
        HasDerivAt P (selfSimilarOdeP d θ (V θ) (P θ)) θ) ∧
      (∃! θ_tilde : ℝ, Real.sqrt 3 < θ_tilde ∧
        θ_tilde < Real.sqrt (ex1VelV0 ^ 2 + 3) - ex1VelV0 ∧
        θ_tilde < θ_max ∧ V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2) ∧
      (∀ θ_tilde : ℝ, Real.sqrt 3 < θ_tilde →
        θ_tilde < Real.sqrt (ex1VelV0 ^ 2 + 3) - ex1VelV0 →
        θ_tilde < θ_max → V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2 →
        let s_tilde := 1 / θ_tilde; let vPlus := V θ_tilde; let pPlus := P θ_tilde
        let pMinus := pPlus * (3 * (1 - s_tilde ^ 2)) / (9 * s_tilde ^ 2 - 1)
        1 / 3 < s_tilde ∧ s_tilde < 1 / Real.sqrt 3 ∧ 0 < pPlus ∧ pPlus < pMinus ∧
        IsRankineHugoniotJump s_tilde pMinus 0 pPlus vPlus) := by
  have hp0 : 0 < ex1Pressure0 := by rw [ex1Pressure0_def]; exact one_pos
  obtain ⟨a, θ_max, V, P, ha, h3, hV0, hP0, hsol, -, -, -, hroot, hjump⟩ :=
    existsUnique_selfSimilarSolution_and_shockRoot hd ex1VelV0_mem_Ioo hp0
  exact ⟨a, θ_max, V, P, ha, h3, hV0, hP0, hsol, hroot, fun θ_tilde h1 h2 h3' h4 ↦ by
    have hj := hjump θ_tilde h1 h2 h3' h4
    exact ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.2.2.2⟩⟩

/-- Concrete instantiation of `existsUnique_selfSimilarSolution_and_shockRoot` for the Example 1
entropy-rate test (`v₀ = ex1ECVelV0 = -1 / √26`, `p₀ = ex1Pressure0 = 1`, `lines 1316–1325`). -/
theorem existsUnique_ex1EC_selfSimilarShock {d : ℕ} (hd : ValidSpaceDim d) :
    ∃ (a θ_max : ℝ) (V P : ℝ → ℝ),
      a < 0 ∧ Real.sqrt 3 < θ_max ∧ V 0 = ex1ECVelV0 ∧ P 0 = ex1Pressure0 ∧
      (∀ θ ∈ Set.Ioo a θ_max,
        V θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P θ ∧ 0 < selfSimilarDenom θ (V θ) ∧
        HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ ∧
        HasDerivAt P (selfSimilarOdeP d θ (V θ) (P θ)) θ) ∧
      (∃! θ_tilde : ℝ, Real.sqrt 3 < θ_tilde ∧
        θ_tilde < Real.sqrt (ex1ECVelV0 ^ 2 + 3) - ex1ECVelV0 ∧
        θ_tilde < θ_max ∧ V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2) ∧
      (∀ θ_tilde : ℝ, Real.sqrt 3 < θ_tilde →
        θ_tilde < Real.sqrt (ex1ECVelV0 ^ 2 + 3) - ex1ECVelV0 →
        θ_tilde < θ_max → V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2 →
        let s_tilde := 1 / θ_tilde; let vPlus := V θ_tilde; let pPlus := P θ_tilde
        let pMinus := pPlus * (3 * (1 - s_tilde ^ 2)) / (9 * s_tilde ^ 2 - 1)
        1 / 3 < s_tilde ∧ s_tilde < 1 / Real.sqrt 3 ∧ 0 < pPlus ∧ pPlus < pMinus ∧
        IsRankineHugoniotJump s_tilde pMinus 0 pPlus vPlus) := by
  have hp0 : 0 < ex1Pressure0 := by rw [ex1Pressure0_def]; exact one_pos
  obtain ⟨a, θ_max, V, P, ha, h3, hV0, hP0, hsol, -, -, -, hroot, hjump⟩ :=
    existsUnique_selfSimilarSolution_and_shockRoot hd ex1ECVelV0_mem_Ioo hp0
  exact ⟨a, θ_max, V, P, ha, h3, hV0, hP0, hsol, hroot, fun θ_tilde h1 h2 h3' h4 ↦ by
    have hj := hjump θ_tilde h1 h2 h3' h4
    exact ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.2.2.2⟩⟩

/-- Concrete instantiation of `exists_selfSimilarRarefaction_local` for the Example 2 smooth
self-similar expansion (`v₀ = ex2VelV0 = 1 / √5`, `p₀ = ex2Pressure0 = 1`, `lines 1349–1360`). -/
theorem exists_ex2_selfSimilarRarefaction_local {d : ℕ} :
    ∃ (a b : ℝ) (V P : ℝ → ℝ),
      a < 0 ∧ 0 < b ∧ V 0 = ex2VelV0 ∧ P 0 = ex2Pressure0 ∧
      (∀ θ ∈ Set.Ioo a b, V θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P θ ∧ 0 < selfSimilarDenom θ (V θ) ∧
        HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ ∧
        HasDerivAt P (selfSimilarOdeP d θ (V θ) (P θ)) θ) ∧
      (∀ θ ∈ Set.Ico 0 b, V θ ∈ Set.Ioo 0 1) := by
  have hp0 : 0 < ex2Pressure0 := by rw [ex2Pressure0_def]; exact one_pos
  obtain ⟨a, b, V, P, ha, hb, hV0, hP0, hsol, hpos, -⟩ :=
    exists_selfSimilarRarefaction_local (d := d) ex2VelV0_mem_Ioo hp0
  exact ⟨a, b, V, P, ha, hb, hV0, hP0, hsol, hpos⟩

end BenchmarkInitialData

end Papers.arxiv_2508_21427
