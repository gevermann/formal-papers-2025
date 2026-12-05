module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Flame-Front Orthonormal Frame, Traveling Kinematics, and Length Formula

Formalizes the planar orthonormal tangent-normal frame, horizontal and vertical traveling-wave
velocity decompositions, arclength-element time evolution, tangential velocity compatibility,
and period-length integral formula from Sections 1 and 2 (`\label{formulationSection}`) of
Sultan Aitzhan, Benjamin F. Akers, and David M. Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Orthonormal frame in `ℝ × ℝ`**: `unitTangent`, `unitNormal`, `unitTangent_sq_norm`,
  `unitNormal_sq_norm`, `unitTangent_dot_unitNormal`, `unitNormal_dot_unitTangent`,
  `unitTangent_periodic`, `unitNormal_periodic`, `hasDerivAt_unitTangent`,
  `hasDerivAt_unitNormal`, `hasDerivAt_unitTangent_comp`, `hasDerivAt_unitNormal_comp`.
- **Traveling velocity decompositions**: `frame_decomposition_iff`,
  `horizontallyTraveling_velocity_iff`, `verticallyTraveling_velocity_iff`.
- **Arclength element evolution and tangential velocity compatibility**:
  `hasDerivAt_arclength_time`, `arclength_time_deriv_eq`,
  `tangentialVelocity_deriv_eq_of_arclength_time_eq_zero`,
  `tangentialVelocity_deriv_eq_of_length_deriv`,
  `hasDerivAt_arclength_time_of_contDiff`, `hasDerivAt_travelingTangentialVelocity`.
- **Periodicity and curve length formula**: `arclengthElem_eq_two_pi_div`,
  `length_eq_four_pi_sq_div`, `intervalIntegral_cos_id_two_pi_eq_zero`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 1: `\eqref{firstTravelingWaveAnsatz}` and `\eqref{genericEvolution}`
    (`horizontallyTraveling_velocity_iff`).
  - Section 2 (`\label{formulationSection}`): `\eqref{UTravelingEquation}` and
    `\eqref{VTravelingEquation}` (`verticallyTraveling_velocity_iff`),
    `s_{\sigma t} = V_\sigma - \theta_\sigma U` (`hasDerivAt_arclength_time`,
    `arclength_time_deriv_eq`, `hasDerivAt_arclength_time_of_contDiff`),
    `V_\sigma = \theta_\sigma U + L_t / (2\pi)` (`tangentialVelocity_deriv_eq_of_length_deriv`,
    `tangentialVelocity_deriv_eq_of_arclength_time_eq_zero`,
    `hasDerivAt_travelingTangentialVelocity`), and `\eqref{lengthFormula}`
    (`arclengthElem_eq_two_pi_div`, `length_eq_four_pi_sq_div`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2507_20918

/-! ### 1. Orthonormal Tangent and Normal Frame in `ℝ × ℝ` -/

/-- Unit tangent vector `(cos θ, sin θ)` in `ℝ × ℝ` at tangent angle `θ`. -/
@[expose]
noncomputable def unitTangent (θ : ℝ) : ℝ × ℝ :=
  (Real.cos θ, Real.sin θ)

/-- Unit normal vector `(-sin θ, cos θ)` in `ℝ × ℝ` at tangent angle `θ`. -/
@[expose]
noncomputable def unitNormal (θ : ℝ) : ℝ × ℝ :=
  (-Real.sin θ, Real.cos θ)

/-- Definitional unfolding of `unitTangent`. -/
theorem unitTangent_def (θ : ℝ) : unitTangent θ = (Real.cos θ, Real.sin θ) := rfl

/-- Definitional unfolding of `unitNormal`. -/
theorem unitNormal_def (θ : ℝ) : unitNormal θ = (-Real.sin θ, Real.cos θ) := rfl

@[simp, grind =]
theorem unitTangent_fst (θ : ℝ) : (unitTangent θ).1 = Real.cos θ := rfl

@[simp, grind =]
theorem unitTangent_snd (θ : ℝ) : (unitTangent θ).2 = Real.sin θ := rfl

@[simp, grind =]
theorem unitNormal_fst (θ : ℝ) : (unitNormal θ).1 = -Real.sin θ := rfl

@[simp, grind =]
theorem unitNormal_snd (θ : ℝ) : (unitNormal θ).2 = Real.cos θ := rfl

@[simp, grind =]
theorem unitTangent_zero : unitTangent 0 = (1, 0) := by
  simp [unitTangent_def]

@[simp, grind =]
theorem unitNormal_zero : unitNormal 0 = (0, 1) := by
  simp [unitNormal_def]

/-- Squared Euclidean norm of `unitTangent θ` equals `1`. -/
@[grind =]
theorem unitTangent_sq_norm (θ : ℝ) :
    (unitTangent θ).1 ^ 2 + (unitTangent θ).2 ^ 2 = 1 := by
  simp [Real.cos_sq_add_sin_sq]

/-- Squared Euclidean norm of `unitNormal θ` equals `1`. -/
@[grind =]
theorem unitNormal_sq_norm (θ : ℝ) :
    (unitNormal θ).1 ^ 2 + (unitNormal θ).2 ^ 2 = 1 := by
  simp [Real.sin_sq_add_cos_sq]

/-- `unitTangent θ` and `unitNormal θ` are orthogonal in `ℝ × ℝ`. -/
@[grind =]
theorem unitTangent_dot_unitNormal (θ : ℝ) :
    (unitTangent θ).1 * (unitNormal θ).1 + (unitTangent θ).2 * (unitNormal θ).2 = 0 := by
  simp only [unitTangent_fst, unitNormal_fst, unitTangent_snd, unitNormal_snd]
  ring

/-- `unitNormal θ` and `unitTangent θ` are orthogonal in `ℝ × ℝ`. -/
@[grind =]
theorem unitNormal_dot_unitTangent (θ : ℝ) :
    (unitNormal θ).1 * (unitTangent θ).1 + (unitNormal θ).2 * (unitTangent θ).2 = 0 := by
  simp only [unitNormal_fst, unitTangent_fst, unitNormal_snd, unitTangent_snd]
  ring

/-- `unitTangent` is `2 * π`-periodic. -/
theorem unitTangent_periodic : Function.Periodic unitTangent (2 * Real.pi) := fun θ ↦ by
  simp [unitTangent_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `unitNormal` is `2 * π`-periodic. -/
theorem unitNormal_periodic : Function.Periodic unitNormal (2 * Real.pi) := fun θ ↦ by
  simp [unitNormal_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Derivative of `unitTangent` with respect to `θ` is `unitNormal θ`. -/
theorem hasDerivAt_unitTangent (θ : ℝ) : HasDerivAt unitTangent (unitNormal θ) θ :=
  (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)

/-- Derivative of `unitNormal` with respect to `θ` is `-unitTangent θ`. -/
theorem hasDerivAt_unitNormal (θ : ℝ) : HasDerivAt unitNormal (-unitTangent θ) θ :=
  (Real.hasDerivAt_sin θ).neg.prodMk (Real.hasDerivAt_cos θ)

@[fun_prop]
theorem differentiableAt_unitTangent (θ : ℝ) : DifferentiableAt ℝ unitTangent θ :=
  (hasDerivAt_unitTangent θ).differentiableAt

@[fun_prop]
theorem differentiable_unitTangent : Differentiable ℝ unitTangent :=
  fun θ ↦ differentiableAt_unitTangent θ

@[fun_prop]
theorem differentiableAt_unitNormal (θ : ℝ) : DifferentiableAt ℝ unitNormal θ :=
  (hasDerivAt_unitNormal θ).differentiableAt

@[fun_prop]
theorem differentiable_unitNormal : Differentiable ℝ unitNormal :=
  fun θ ↦ differentiableAt_unitNormal θ

@[simp]
theorem deriv_unitTangent : deriv unitTangent = unitNormal :=
  funext fun θ ↦ (hasDerivAt_unitTangent θ).deriv

@[simp]
theorem deriv_unitNormal : deriv unitNormal = fun θ ↦ -unitTangent θ :=
  funext fun θ ↦ (hasDerivAt_unitNormal θ).deriv

/-- Chain rule for `unitTangent ∘ θ`. -/
theorem hasDerivAt_unitTangent_comp {θ : ℝ → ℝ} {θ' s : ℝ} (h : HasDerivAt θ θ' s) :
    HasDerivAt (fun τ ↦ unitTangent (θ τ)) (θ' • unitNormal (θ s)) s :=
  (hasDerivAt_unitTangent (θ s)).scomp s h

/-- Chain rule for `unitNormal ∘ θ`. -/
theorem hasDerivAt_unitNormal_comp {θ : ℝ → ℝ} {θ' s : ℝ} (h : HasDerivAt θ θ' s) :
    HasDerivAt (fun τ ↦ unitNormal (θ τ)) (-(θ' • unitTangent (θ s))) s :=
  ((hasDerivAt_unitNormal (θ s)).scomp s h).congr_deriv (smul_neg _ _)

/-! ### 2. Traveling Wave Velocity Decomposition -/

/-- General orthonormal frame inversion: `U • unitNormal θ + V • unitTangent θ = (a, b)` if and
only if `U = -a * sin θ + b * cos θ` and `V = a * cos θ + b * sin θ`. -/
theorem frame_decomposition_iff (θ a b U V : ℝ) :
    U • unitNormal θ + V • unitTangent θ = (a, b) ↔
      U = -a * Real.sin θ + b * Real.cos θ ∧ V = a * Real.cos θ + b * Real.sin θ := by
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    unitNormal_fst, unitNormal_snd, unitTangent_fst, unitTangent_snd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · linear_combination -Real.sin θ * h1 + Real.cos θ * h2 - U * Real.sin_sq_add_cos_sq θ
    · linear_combination Real.cos θ * h1 + Real.sin θ * h2 - V * Real.sin_sq_add_cos_sq θ
  · rintro ⟨rfl, rfl⟩
    constructor
    · linear_combination a * Real.sin_sq_add_cos_sq θ
    · linear_combination b * Real.sin_sq_add_cos_sq θ

/-- Horizontal traveling wave velocity decomposition (`(c, 0) = U n + V t` gives `U = -c sin θ`
and `V = c cos θ`). -/
theorem horizontallyTraveling_velocity_iff (θ c U V : ℝ) :
    U • unitNormal θ + V • unitTangent θ = (c, 0) ↔
      U = -c * Real.sin θ ∧ V = c * Real.cos θ := by
  simpa using frame_decomposition_iff θ c 0 U V

/-- Vertically traveling wave velocity decomposition:
`U • unitNormal θ + V • unitTangent θ = (0, -β) ↔ U = -β * cos θ ∧ V = -β * sin θ`. -/
theorem verticallyTraveling_velocity_iff (θ β U V : ℝ) :
    U • unitNormal θ + V • unitTangent θ = (0, -β) ↔
      U = -β * Real.cos θ ∧ V = -β * Real.sin θ := by
  simpa using frame_decomposition_iff θ 0 (-β) U V

/-! ### 3. Arclength Element Evolution and Tangential Velocity Compatibility -/

private lemma hasDerivAt_fst_of_prod {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {x : ℝ}
    (h : HasDerivAt f v x) : HasDerivAt (fun t ↦ (f t).1) v.1 x :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h

private lemma hasDerivAt_snd_of_prod {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {x : ℝ}
    (h : HasDerivAt f v x) : HasDerivAt (fun t ↦ (f t).2) v.2 x :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_velocity_space
    {θ U V : ℝ → ℝ → ℝ} {σ t θσ Uσ Vσ : ℝ}
    (hθ : HasDerivAt (fun s ↦ θ s t) θσ σ)
    (hU : HasDerivAt (fun s ↦ U s t) Uσ σ)
    (hV : HasDerivAt (fun s ↦ V s t) Vσ σ) :
    HasDerivAt (fun s ↦ U s t • unitNormal (θ s t) + V s t • unitTangent (θ s t))
      ((Uσ + V σ t * θσ) • unitNormal (θ σ t) + (Vσ - θσ * U σ t) • unitTangent (θ σ t)) σ := by
  have hn := hU.fun_smul (hasDerivAt_unitNormal_comp hθ)
  have ht := hV.fun_smul (hasDerivAt_unitTangent_comp hθ)
  refine (hn.fun_add ht).congr_deriv ?_
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
    Prod.snd_neg, smul_eq_mul, unitNormal_fst, unitNormal_snd, unitTangent_fst, unitTangent_snd] <;>
    ring

/-- **Arclength element evolution (`s_{\sigma t} = V_\sigma - \theta_\sigma U`)**: if a
time-dependent planar curve `(x, y)` has spatial tangent
`(x_\sigma, y_\sigma) = s_\sigma (cos \theta, sin \theta)`, velocity `(x_t, y_t) = U n + V t`,
mixed-partial symmetry at `(σ, t)`, and nonvanishing arclength element `sσ σ t ≠ 0`, then
`sσ σ ·` has time derivative `Vσ - θσ * U σ t` at `t`. -/
theorem hasDerivAt_arclength_time
    {x y θ sσ U V : ℝ → ℝ → ℝ} {σ t θσ sσt Uσ Vσ : ℝ}
    (hxσ : ∀ τ, HasDerivAt (fun s ↦ x s τ) (sσ σ τ * Real.cos (θ σ τ)) σ)
    (hyσ : ∀ τ, HasDerivAt (fun s ↦ y s τ) (sσ σ τ * Real.sin (θ σ τ)) σ)
    (hxt : ∀ s, HasDerivAt (fun τ ↦ (x s τ, y s τ))
      (U s t • unitNormal (θ s t) + V s t • unitTangent (θ s t)) t)
    (hθ : HasDerivAt (fun s ↦ θ s t) θσ σ)
    (hU : HasDerivAt (fun s ↦ U s t) Uσ σ)
    (hV : HasDerivAt (fun s ↦ V s t) Vσ σ)
    (hsσt : HasDerivAt (fun τ ↦ sσ σ τ) sσt t)
    (hsσ_ne : sσ σ t ≠ 0)
    (hclairaut_x : HasDerivAt (fun τ ↦ deriv (fun s ↦ x s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ x s τ) t) σ) t)
    (hclairaut_y : HasDerivAt (fun τ ↦ deriv (fun s ↦ y s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ y s τ) t) σ) t) :
    HasDerivAt (fun τ ↦ sσ σ τ) (Vσ - θσ * U σ t) t := by
  have hvel := hasDerivAt_velocity_space hθ hU hV
  have hxt_deriv : ∀ s, deriv (fun τ ↦ x s τ) t =
      (U s t • unitNormal (θ s t) + V s t • unitTangent (θ s t)).1 :=
    fun s ↦ (hasDerivAt_fst_of_prod (hxt s)).deriv
  have hyt_deriv : ∀ s, deriv (fun τ ↦ y s τ) t =
      (U s t • unitNormal (θ s t) + V s t • unitTangent (θ s t)).2 :=
    fun s ↦ (hasDerivAt_snd_of_prod (hxt s)).deriv
  have hx_tσ : deriv (fun s ↦ deriv (fun τ ↦ x s τ) t) σ =
      ((Uσ + V σ t * θσ) • unitNormal (θ σ t) + (Vσ - θσ * U σ t) • unitTangent (θ σ t)).1 := by
    simp_rw [hxt_deriv]
    exact (hasDerivAt_fst_of_prod hvel).deriv
  have hy_tσ : deriv (fun s ↦ deriv (fun τ ↦ y s τ) t) σ =
      ((Uσ + V σ t * θσ) • unitNormal (θ σ t) + (Vσ - θσ * U σ t) • unitTangent (θ σ t)).2 := by
    simp_rw [hyt_deriv]
    exact (hasDerivAt_snd_of_prod hvel).deriv
  have hxσ_eq : ∀ τ, deriv (fun s ↦ x s τ) σ = sσ σ τ * Real.cos (θ σ τ) :=
    fun τ ↦ (hxσ τ).deriv
  have hyσ_eq : ∀ τ, deriv (fun s ↦ y s τ) σ = sσ σ τ * Real.sin (θ σ τ) :=
    fun τ ↦ (hyσ τ).deriv
  have hsq_eq : (fun τ ↦ sσ σ τ ^ 2) =
      fun τ ↦ deriv (fun s ↦ x s τ) σ ^ 2 + deriv (fun s ↦ y s τ) σ ^ 2 := by
    ext τ
    rw [hxσ_eq τ, hyσ_eq τ]
    linear_combination -(sσ σ τ ^ 2) * Real.cos_sq_add_sin_sq (θ σ τ)
  have hsq_deriv1 : HasDerivAt (fun τ ↦ sσ σ τ ^ 2) (2 * sσ σ t * sσt) t := by
    simpa [pow_one] using hsσt.fun_pow 2
  have hsq_deriv2 : HasDerivAt (fun τ ↦ sσ σ τ ^ 2)
      (2 * deriv (fun s ↦ x s t) σ * deriv (fun s ↦ deriv (fun τ ↦ x s τ) t) σ +
       2 * deriv (fun s ↦ y s t) σ * deriv (fun s ↦ deriv (fun τ ↦ y s τ) t) σ) t := by
    rw [hsq_eq]
    simpa [pow_one] using (hclairaut_x.fun_pow 2).fun_add (hclairaut_y.fun_pow 2)
  have huniq := hsq_deriv1.unique hsq_deriv2
  rw [hxσ_eq t, hyσ_eq t, hx_tσ, hy_tσ] at huniq
  have hcomb : 2 * sσ σ t * sσt = 2 * sσ σ t * (Vσ - θσ * U σ t) := by
    calc 2 * sσ σ t * sσt
        = 2 * (sσ σ t * Real.cos (θ σ t)) *
            ((Uσ + V σ t * θσ) • unitNormal (θ σ t) +
              (Vσ - θσ * U σ t) • unitTangent (θ σ t)).1 +
          2 * (sσ σ t * Real.sin (θ σ t)) *
            ((Uσ + V σ t * θσ) • unitNormal (θ σ t) +
              (Vσ - θσ * U σ t) • unitTangent (θ σ t)).2 :=
          huniq
      _ = 2 * sσ σ t * (Vσ - θσ * U σ t) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            unitNormal_fst, unitNormal_snd, unitTangent_fst, unitTangent_snd]
          linear_combination
            2 * sσ σ t * (Vσ - θσ * U σ t) * Real.cos_sq_add_sin_sq (θ σ t)
  have hsσt_eq : sσt = Vσ - θσ * U σ t := mul_left_cancel₀ (mul_ne_zero two_ne_zero hsσ_ne) hcomb
  exact hsσt_eq ▸ hsσt

/-- Pointwise derivative equality `s_{\sigma t} = V_\sigma - \theta_\sigma U` accompanying
`hasDerivAt_arclength_time`. -/
theorem arclength_time_deriv_eq
    {x y θ sσ U V : ℝ → ℝ → ℝ} {σ t θσ sσt Uσ Vσ : ℝ}
    (hxσ : ∀ τ, HasDerivAt (fun s ↦ x s τ) (sσ σ τ * Real.cos (θ σ τ)) σ)
    (hyσ : ∀ τ, HasDerivAt (fun s ↦ y s τ) (sσ σ τ * Real.sin (θ σ τ)) σ)
    (hxt : ∀ s, HasDerivAt (fun τ ↦ (x s τ, y s τ))
      (U s t • unitNormal (θ s t) + V s t • unitTangent (θ s t)) t)
    (hθ : HasDerivAt (fun s ↦ θ s t) θσ σ)
    (hU : HasDerivAt (fun s ↦ U s t) Uσ σ)
    (hV : HasDerivAt (fun s ↦ V s t) Vσ σ)
    (hsσt : HasDerivAt (fun τ ↦ sσ σ τ) sσt t)
    (hsσ_ne : sσ σ t ≠ 0)
    (hclairaut_x : HasDerivAt (fun τ ↦ deriv (fun s ↦ x s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ x s τ) t) σ) t)
    (hclairaut_y : HasDerivAt (fun τ ↦ deriv (fun s ↦ y s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ y s τ) t) σ) t) :
    sσt = Vσ - θσ * U σ t :=
  hsσt.unique (hasDerivAt_arclength_time hxσ hyσ hxt hθ hU hV hsσt hsσ_ne hclairaut_x hclairaut_y)

/-- When the arclength element has zero time derivative (`s_{\sigma t} = 0`), the tangential
velocity satisfies `V_\sigma = \theta_\sigma U`. -/
theorem tangentialVelocity_deriv_eq_of_arclength_time_eq_zero
    {x y θ sσ U V : ℝ → ℝ → ℝ} {σ t θσ Uσ Vσ : ℝ}
    (hxσ : ∀ τ, HasDerivAt (fun s ↦ x s τ) (sσ σ τ * Real.cos (θ σ τ)) σ)
    (hyσ : ∀ τ, HasDerivAt (fun s ↦ y s τ) (sσ σ τ * Real.sin (θ σ τ)) σ)
    (hxt : ∀ s, HasDerivAt (fun τ ↦ (x s τ, y s τ))
      (U s t • unitNormal (θ s t) + V s t • unitTangent (θ s t)) t)
    (hθ : HasDerivAt (fun s ↦ θ s t) θσ σ)
    (hU : HasDerivAt (fun s ↦ U s t) Uσ σ)
    (hV : HasDerivAt (fun s ↦ V s t) Vσ σ)
    (hsσt0 : HasDerivAt (fun τ ↦ sσ σ τ) 0 t)
    (hsσ_ne : sσ σ t ≠ 0)
    (hclairaut_x : HasDerivAt (fun τ ↦ deriv (fun s ↦ x s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ x s τ) t) σ) t)
    (hclairaut_y : HasDerivAt (fun τ ↦ deriv (fun s ↦ y s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ y s τ) t) σ) t) :
    Vσ = θσ * U σ t := by
  have h := arclength_time_deriv_eq hxσ hyσ hxt hθ hU hV hsσt0 hsσ_ne hclairaut_x hclairaut_y
  linarith

/-- Normalized arclength parameterization `s_\sigma(s, \tau) = L(\tau) / (2\pi)` yields
`V_\sigma = \theta_\sigma U + L_t / (2\pi)` (and `V_\sigma = \theta_\sigma U` when `L_t = 0`). -/
theorem tangentialVelocity_deriv_eq_of_length_deriv
    {x y θ L U V : ℝ → ℝ → ℝ} {Lfn : ℝ → ℝ} {σ t θσ L' Uσ Vσ : ℝ}
    (hsσ_eq : ∀ s τ, L s τ = Lfn τ / (2 * Real.pi))
    (hxσ : ∀ τ, HasDerivAt (fun s ↦ x s τ) (L σ τ * Real.cos (θ σ τ)) σ)
    (hyσ : ∀ τ, HasDerivAt (fun s ↦ y s τ) (L σ τ * Real.sin (θ σ τ)) σ)
    (hxt : ∀ s, HasDerivAt (fun τ ↦ (x s τ, y s τ))
      (U s t • unitNormal (θ s t) + V s t • unitTangent (θ s t)) t)
    (hθ : HasDerivAt (fun s ↦ θ s t) θσ σ)
    (hU : HasDerivAt (fun s ↦ U s t) Uσ σ)
    (hV : HasDerivAt (fun s ↦ V s t) Vσ σ)
    (hL : HasDerivAt Lfn L' t)
    (hL_ne : Lfn t ≠ 0)
    (hclairaut_x : HasDerivAt (fun τ ↦ deriv (fun s ↦ x s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ x s τ) t) σ) t)
    (hclairaut_y : HasDerivAt (fun τ ↦ deriv (fun s ↦ y s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ y s τ) t) σ) t) :
    Vσ = θσ * U σ t + L' / (2 * Real.pi) := by
  have hsσt : HasDerivAt (fun τ ↦ L σ τ) (L' / (2 * Real.pi)) t := by
    simpa only [hsσ_eq] using hL.div_const (2 * Real.pi)
  have hsσ_ne : L σ t ≠ 0 := by
    rw [hsσ_eq]
    exact div_ne_zero hL_ne Real.two_pi_pos.ne'
  have h := arclength_time_deriv_eq hxσ hyσ hxt hθ hU hV hsσt hsσ_ne hclairaut_x hclairaut_y
  linarith

/-- `C²` version of `hasDerivAt_arclength_time` in which mixed-partial symmetry is proved from
`ContDiffAt ℝ 2` via Schwarz–Clairaut symmetry. -/
theorem hasDerivAt_arclength_time_of_contDiff
    {x y θ sσ U V : ℝ → ℝ → ℝ} {σ t θσ sσt Uσ Vσ : ℝ}
    (hC2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (x p.1 p.2, y p.1 p.2)) (σ, t))
    (hxσ : ∀ τ, HasDerivAt (fun s ↦ x s τ) (sσ σ τ * Real.cos (θ σ τ)) σ)
    (hyσ : ∀ τ, HasDerivAt (fun s ↦ y s τ) (sσ σ τ * Real.sin (θ σ τ)) σ)
    (hxt : ∀ s, HasDerivAt (fun τ ↦ (x s τ, y s τ))
      (U s t • unitNormal (θ s t) + V s t • unitTangent (θ s t)) t)
    (hθ : HasDerivAt (fun s ↦ θ s t) θσ σ)
    (hU : HasDerivAt (fun s ↦ U s t) Uσ σ)
    (hV : HasDerivAt (fun s ↦ V s t) Vσ σ)
    (hsσt : HasDerivAt (fun τ ↦ sσ σ τ) sσt t)
    (hsσ_ne : sσ σ t ≠ 0) :
    HasDerivAt (fun τ ↦ sσ σ τ) (Vσ - θσ * U σ t) t := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (x p.1 p.2, y p.1 p.2)
  have hF_ev : ∀ᶠ q in 𝓝 (σ, t), DifferentiableAt ℝ F q := by
    have hcd1 : ContDiffAt ℝ 1 F (σ, t) := hC2.of_le (by norm_num)
    exact (hcd1.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero
  have hdf : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (σ, t)) (σ, t) := by
    have hcd_fd : ContDiffAt ℝ 1 (fderiv ℝ F) (σ, t) := hC2.fderiv_right (by norm_num)
    exact (hcd_fd.differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ F (σ, t) := hC2.isSymmSndFDerivAt (by simp)
  have h_fst_eq : ∀ᶠ τ in 𝓝 t,
      (deriv (fun s ↦ x s τ) σ, deriv (fun s ↦ y s τ) σ) = fderiv ℝ F (σ, τ) (1, 0) := by
    have hcont_t : ContinuousAt (fun τ : ℝ ↦ (σ, τ)) t :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont_t.preimage_mem_nhds hF_ev] with τ hτ
    have hslice : HasDerivAt (fun s ↦ F (s, τ)) (fderiv ℝ F (σ, τ) (1, 0)) σ := by
      have hline : HasDerivAt (fun s : ℝ ↦ (s, τ)) (1, 0) σ :=
        (hasDerivAt_id σ).prodMk (hasDerivAt_const σ τ)
      exact hτ.hasFDerivAt.comp_hasDerivAt σ hline
    exact Prod.ext (hasDerivAt_fst_of_prod hslice).deriv (hasDerivAt_snd_of_prod hslice).deriv
  have h_snd_eq : ∀ᶠ s in 𝓝 σ,
      (deriv (fun τ ↦ x s τ) t, deriv (fun τ ↦ y s τ) t) = fderiv ℝ F (s, t) (0, 1) := by
    have hcont_s : ContinuousAt (fun s : ℝ ↦ (s, t)) σ :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont_s.preimage_mem_nhds hF_ev] with s hs
    have hslice : HasDerivAt (fun τ ↦ F (s, τ)) (fderiv ℝ F (s, t) (0, 1)) t := by
      have hline : HasDerivAt (fun τ : ℝ ↦ (s, τ)) (0, 1) t :=
        (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
      exact hs.hasFDerivAt.comp_hasDerivAt t hline
    exact Prod.ext (hasDerivAt_fst_of_prod hslice).deriv (hasDerivAt_snd_of_prod hslice).deriv
  have hd_t := (hdf.comp_hasDerivAt t ((hasDerivAt_const t σ).prodMk (hasDerivAt_id t))).clm_apply
    (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
  have hd_s := (hdf.comp_hasDerivAt σ ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ t))).clm_apply
    (hasDerivAt_const σ ((0 : ℝ), (1 : ℝ)))
  have hd_t_fst :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd_t).congr_of_eventuallyEq
      (h_fst_eq.mono fun _ h ↦ congrArg Prod.fst h)
  have hd_t_snd :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd_t).congr_of_eventuallyEq
      (h_fst_eq.mono fun _ h ↦ congrArg Prod.snd h)
  have hd_s_fst :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hd_s).congr_of_eventuallyEq
      (h_snd_eq.mono fun _ h ↦ congrArg Prod.fst h)
  have hd_s_snd :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hd_s).congr_of_eventuallyEq
      (h_snd_eq.mono fun _ h ↦ congrArg Prod.snd h)
  rw [map_zero, add_zero] at hd_t_fst hd_t_snd hd_s_fst hd_s_snd
  have hmixed : fderiv ℝ (fderiv ℝ F) (σ, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ F) (σ, t) (1, 0) (0, 1) :=
    hsymm.eq (0, 1) (1, 0)
  have hclairaut_x : HasDerivAt (fun τ ↦ deriv (fun s ↦ x s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ x s τ) t) σ) t := by
    rw [hd_s_fst.deriv, ← congrArg (ContinuousLinearMap.fst ℝ ℝ ℝ) hmixed]
    exact hd_t_fst
  have hclairaut_y : HasDerivAt (fun τ ↦ deriv (fun s ↦ y s τ) σ)
      (deriv (fun s ↦ deriv (fun τ ↦ y s τ) t) σ) t := by
    rw [hd_s_snd.deriv, ← congrArg (ContinuousLinearMap.snd ℝ ℝ ℝ) hmixed]
    exact hd_t_snd
  exact hasDerivAt_arclength_time hxσ hyσ hxt hθ hU hV hsσt hsσ_ne hclairaut_x hclairaut_y

/-- Direct tangential velocity compatibility for vertically traveling waves: if
`V(σ) = -β sin(θ(σ))` and `U(σ) = -β cos(θ(σ))`, then `V_σ = θ_σ U` whenever `θ` is
differentiable at `σ`. -/
theorem hasDerivAt_travelingTangentialVelocity {θ : ℝ → ℝ} {β σ θ' : ℝ}
    (hθ : HasDerivAt θ θ' σ) :
    HasDerivAt (fun s ↦ -β * Real.sin (θ s)) (θ' * (-β * Real.cos (θ σ))) σ := by
  have hsin := (Real.hasDerivAt_sin (θ σ)).comp σ hθ
  exact (hsin.const_mul (-β)).congr_deriv (by ring)

/-! ### 4. Periodicity and Curve Length Formula -/

/-- Normalized arclength element formula (`L / (2π) = 2π / ∫₀^{2π} cos(θ(σ)) dσ`) from
horizontal quasi-periodicity `x(2π) - x(0) = 2π` and `x_σ = (L / (2π)) cos(θ(σ))`. -/
theorem arclengthElem_eq_two_pi_div {x θ : ℝ → ℝ} {L : ℝ}
    (hx : ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt x ((L / (2 * Real.pi)) * Real.cos (θ σ)) σ)
    (hper : x (2 * Real.pi) - x 0 = 2 * Real.pi)
    (hcos : ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ σ) ≠ 0) :
    L / (2 * Real.pi) = 2 * Real.pi / ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ σ) := by
  have hint_cos : IntervalIntegrable (fun σ ↦ Real.cos (θ σ)) volume 0 (2 * Real.pi) :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero hcos
  have hint_x : IntervalIntegrable (fun σ ↦ (L / (2 * Real.pi)) * Real.cos (θ σ))
      volume 0 (2 * Real.pi) :=
    hint_cos.const_mul (L / (2 * Real.pi))
  have hftc : ∫ σ in (0 : ℝ)..(2 * Real.pi), (L / (2 * Real.pi)) * Real.cos (θ σ) =
      x (2 * Real.pi) - x 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hint_x
    rwa [Set.uIcc_of_le Real.two_pi_pos.le]
  rw [intervalIntegral.integral_const_mul, hper] at hftc
  exact eq_div_of_mul_eq hcos hftc

/-- Period length formula `L = 4π² / ∫₀^{2π} cos(θ(σ)) dσ` from horizontal quasi-periodicity
`x(2π) - x(0) = 2π`. -/
theorem length_eq_four_pi_sq_div {x θ : ℝ → ℝ} {L : ℝ}
    (hx : ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt x ((L / (2 * Real.pi)) * Real.cos (θ σ)) σ)
    (hper : x (2 * Real.pi) - x 0 = 2 * Real.pi)
    (hcos : ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ σ) ≠ 0) :
    L = 4 * Real.pi ^ 2 / ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ σ) := by
  have helem := arclengthElem_eq_two_pi_div hx hper hcos
  have hL : L = 2 * Real.pi * (L / (2 * Real.pi)) := by
    field_simp [Real.two_pi_pos.ne']
  rw [hL, helem]
  ring

/-- Discrepancy witness for the intermediate display on line 227 of
`Traveling_Flames-arxiv.tex`: `\int_0^{2\pi} \cos(\sigma)\,d\sigma = 0`, so for every `L : ℝ`,
`(L / (2 * π)) * \int_0^{2\pi} \cos(\sigma)\,d\sigma = 0 ≠ 2 * π`. -/
theorem intervalIntegral_cos_id_two_pi_eq_zero (L : ℝ) :
    (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos σ) = 0 ∧
      (L / (2 * Real.pi)) * (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos σ) ≠ 2 * Real.pi := by
  have hint : ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos σ = Real.sin (2 * Real.pi) - Real.sin 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ Real.hasDerivAt_sin σ)
      (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))
  rw [Real.sin_two_pi, Real.sin_zero, sub_self] at hint
  refine ⟨hint, ?_⟩
  rw [hint, mul_zero]
  exact Real.two_pi_pos.ne

end Papers.arxiv_2507_20918
