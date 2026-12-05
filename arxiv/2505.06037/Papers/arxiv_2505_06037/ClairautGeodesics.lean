module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Pedrini, Epifanio G. Virga, "Surface
   Nematic Uniformity", arXiv:2505.06037 (v1), https://arxiv.org/abs/2505.06037v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06037.Pseudosphere
public import Papers.arxiv_2505_06037.SurfaceUniformity
public import Papers.arxiv_2505_06037.UniformGeodesics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clairaut Geodesics, Self-Conjugate Meridians, and Loxodromes on Beltrami's Pseudosphere

This module formalizes the second part of Section 5 (`\label{sec:pseudosphere}`, lines 630–695)
and the curve velocity identity from Appendix B (`\label{sec:ancillary}`, lines 947–956) of
Pedrini and Virga, *Surface Nematic Uniformity* (`arXiv:2505.06037v1`):

1. **Unit-speed meridians and self-conjugacy**: `meridianUnitSpeed`, its Darboux frame
   (`κ_g = 0`, `κ_n = -1 / √(v² - 1)`, `τ_g = 0`), and self-conjugacy (`meridian_self_conjugate`)
   showing that meridians form a uniform geodesic congruence under both orientations `±e_v`.
2. **Meridian-conveyed uniform director field and loxodromes**: `psMeridianField` and
   `psMeridianFieldPerp`, constant splay `S = -cos α` and normal curl `-b_⊥ = sin α`, Levi-Civita
   parallel transport along meridians (`isParallelTransported_psMeridianField_meridian`),
   loxodromes (`IsLoxodrome`, `isLoxodrome_linear_trajectory`, `isLoxodrome_parallel_circle`),
   and the global ambient shell extension `psAmbientMeridian` satisfying `IsUniformNematicFieldWith`
   on `psShell`.
3. **Clairaut geodesics and classification**: semicircular geodesics centered on the `u`-axis
   (`clairautSemicircle`, `IsClairautAdmissible`, `isClairautAdmissible_iff_arcsin`), Clairaut's
   integral (`clairaut_integral_semicircle`), vanishing geodesic curvature
   (`geodesic_semicircle_tangProj_accel_zero`), and full Clairaut classification of `C²`
   unit-speed geodesics (`clairaut_geodesic_classification`).

## Main declarations

* `Papers.arxiv_2505_06037.meridianUnitSpeed`,
  `Papers.arxiv_2505_06037.deriv_meridianUnitSpeed`,
  `Papers.arxiv_2505_06037.isDarbouxFrame_meridianUnitSpeed`,
  `Papers.arxiv_2505_06037.meridian_self_conjugate`.
* `Papers.arxiv_2505_06037.psMeridianField`,
  `Papers.arxiv_2505_06037.psMeridianFieldPerp`,
  `Papers.arxiv_2505_06037.isOrientedSurfaceFrame_psMeridianField`,
  `Papers.arxiv_2505_06037.psMeridianField_uniform_distortions`,
  `Papers.arxiv_2505_06037.isParallelTransported_psMeridianField_meridian`,
  `Papers.arxiv_2505_06037.psAmbientMeridian`,
  `Papers.arxiv_2505_06037.psAmbientMeridianPerp`,
  `Papers.arxiv_2505_06037.contDiffAt_psAmbientMeridian`,
  `Papers.arxiv_2505_06037.differentiableAt_psAmbientMeridianPerp`,
  `Papers.arxiv_2505_06037.isOrientedSurfaceFrame_psAmbientMeridian`,
  `Papers.arxiv_2505_06037.hasGlidingLaws_psAmbientMeridian`,
  `Papers.arxiv_2505_06037.isUniformNematicFieldWith_psAmbientMeridian`,
  `Papers.arxiv_2505_06037.isUniformNematicField_psAmbientMeridian`.
* `Papers.arxiv_2505_06037.IsLoxodrome`,
  `Papers.arxiv_2505_06037.isLoxodrome_iff`,
  `Papers.arxiv_2505_06037.isLoxodrome_linear_trajectory`,
  `Papers.arxiv_2505_06037.isLoxodrome_parallel_circle`.
* `Papers.arxiv_2505_06037.IsClairautAdmissible`,
  `Papers.arxiv_2505_06037.isClairautAdmissible_iff_arcsin`,
  `Papers.arxiv_2505_06037.clairautSemicircle`,
  `Papers.arxiv_2505_06037.psGeodesicTangent`,
  `Papers.arxiv_2505_06037.psGeodesicNormal`,
  `Papers.arxiv_2505_06037.isOrientedSurfaceFrame_psGeodesicFrame`,
  `Papers.arxiv_2505_06037.deriv_clairautSemicircle`,
  `Papers.arxiv_2505_06037.clairaut_integral_semicircle`,
  `Papers.arxiv_2505_06037.secondDeriv_comp_pseudosphereR`,
  `Papers.arxiv_2505_06037.geodesic_semicircle_tangProj_accel_zero`,
  `Papers.arxiv_2505_06037.clairaut_geodesic_classification`,
  `Papers.arxiv_2505_06037.exists_pseudosphere_nonvacuity`.

## Source correspondence

* `Surface_uniformity.tex` `\label{sec:pseudosphere}` (lines 630–695) and `\label{sec:ancillary}`
  (lines 947–956):
  - `\label{eq:pseudosphere_geodesic_coordinates}`, `\label{eq:pseudosphere_admissible_interval}`:
    `IsClairautAdmissible`, `isClairautAdmissible_iff_arcsin`, `clairautSemicircle`,
    `clairaut_integral_semicircle`, `clairaut_geodesic_classification`.
  - `\label{eq:pseudosphere_t}`, `\label{eq:pseudosphere_tperp}`:
    `psGeodesicTangent`, `psGeodesicNormal`, `isOrientedSurfaceFrame_psGeodesicFrame`,
    `geodesic_semicircle_tangProj_accel_zero`.
  - Meridians and loxodromes (lines 660–695): `meridianUnitSpeed`,
    `deriv_meridianUnitSpeed`, `isDarbouxFrame_meridianUnitSpeed`, `meridian_self_conjugate`,
    `psMeridianField`, `psMeridianFieldPerp`, `isOrientedSurfaceFrame_psMeridianField`,
    `psMeridianField_uniform_distortions`, `isParallelTransported_psMeridianField_meridian`,
    `psAmbientMeridian`, `psAmbientMeridianPerp`, `hasGlidingLaws_psAmbientMeridian`,
    `isUniformNematicFieldWith_psAmbientMeridian`, `isUniformNematicField_psAmbientMeridian`,
    `IsLoxodrome`, `isLoxodrome_iff`, `isLoxodrome_linear_trajectory`,
    `isLoxodrome_parallel_circle`.
  - `\label{eq:curve_dot}`: `deriv_clairautSemicircle`.

## Formalization notes

None.
-/

public section

open Matrix TangentialCalculus
open scoped Matrix

noncomputable section

namespace Papers.arxiv_2505_06037

/-! ### Private derivative helpers -/

section Helpers

private lemma hasDerivAt_pi3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun t ↦ ![f₀ t, f₁ t, f₂ t]) ![d₀, d₁, d₂] x := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

private lemma hasDerivAt_comp_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {u v : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (u t, v t))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun τ ↦ g (u τ, v τ))
      (deriv u t • deriv (fun s ↦ g (s, v t)) (u t) +
        deriv v t • deriv (fun s ↦ g (u t, s)) (v t)) t := by
  have hpair : HasDerivAt (fun τ ↦ (u τ, v τ)) (deriv u t, deriv v t) t :=
    hu.hasDerivAt.prodMk hv.hasDerivAt
  have hcomp : HasDerivAt (fun τ ↦ g (u τ, v τ))
      (fderiv ℝ g (u t, v t) (deriv u t, deriv v t)) t :=
    hg.hasFDerivAt.comp_hasDerivAt t hpair
  have hu_par : deriv (fun s ↦ g (s, v t)) (u t) = fderiv ℝ g (u t, v t) (1, 0) := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s, v t)) ((1 : ℝ), (0 : ℝ)) (u t) :=
      (hasDerivAt_id' (u t)).prodMk (hasDerivAt_const (u t) (v t))
    exact (hg.hasFDerivAt.comp_hasDerivAt (u t) hp).deriv
  have hv_par : deriv (fun s ↦ g (u t, s)) (v t) = fderiv ℝ g (u t, v t) (0, 1) := by
    have hp : HasDerivAt (fun s : ℝ ↦ (u t, s)) ((0 : ℝ), (1 : ℝ)) (v t) :=
      (hasDerivAt_const (v t) (u t)).prodMk (hasDerivAt_id' (v t))
    exact (hg.hasFDerivAt.comp_hasDerivAt (v t) hp).deriv
  have hlin : fderiv ℝ g (u t, v t) (deriv u t, deriv v t) =
      deriv u t • fderiv ℝ g (u t, v t) (1, 0) +
        deriv v t • fderiv ℝ g (u t, v t) (0, 1) := by
    have hvec : (deriv u t, deriv v t) =
        deriv u t • ((1 : ℝ), (0 : ℝ)) + deriv v t • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hvec, map_add, map_smul, map_smul]
  rw [hlin, ← hu_par, ← hv_par] at hcomp
  exact hcomp

private lemma differentiableAt_psEu (u : ℝ) : DifferentiableAt ℝ psEu u := by
  rw [show psEu = fun t ↦ ![-Real.sin t, Real.cos t, 0] from funext psEu_def]
  exact (hasDerivAt_pi3
    (by convert (Real.hasDerivAt_sin u).neg using 1)
    (Real.hasDerivAt_cos u) (hasDerivAt_const u _)).differentiableAt

private lemma differentiableAt_psEv_pair {u v : ℝ} (hv : 1 < v) :
    DifferentiableAt ℝ (Function.uncurry psEv) (u, v) := by
  have hv_pos : (fun p : ℝ × ℝ ↦ p.2) (u, v) ≠ 0 := by change v ≠ 0; linarith
  have hvsq : 0 < v ^ 2 - 1 := by nlinarith
  have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (u, v) := differentiableAt_fst
  have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (u, v) := differentiableAt_snd
  have hsqrt : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 ^ 2 - 1)) (u, v) :=
    ((hsnd.pow 2).sub (differentiableAt_const 1)).sqrt hvsq.ne'
  rw [show Function.uncurry psEv =
      fun p : ℝ × ℝ ↦ ![-(Real.cos p.1 / p.2), -(Real.sin p.1 / p.2),
        Real.sqrt (p.2 ^ 2 - 1) / p.2] from funext fun p ↦ psEv_def p.1 p.2]
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · convert (hfst.cos.fun_mul (hsnd.fun_inv hv_pos)).fun_neg using 1
    funext x; simp [div_eq_mul_inv]
  · convert (hfst.sin.fun_mul (hsnd.fun_inv hv_pos)).fun_neg using 1
    funext x; simp [div_eq_mul_inv]
  · convert hsqrt.fun_mul (hsnd.fun_inv hv_pos) using 1
    funext x; simp [div_eq_mul_inv]

private lemma deriv_v_psEv_eq (u : ℝ) {v : ℝ} (hv : 1 < v) :
    deriv (fun r ↦ psEv u r) v = (1 / (v * Real.sqrt (v ^ 2 - 1))) • psNormal u v := by
  have hv_pos : 0 < v := by linarith
  have hs_pos : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hf := isOrientedSurfaceFrame_psFrame u hv
  have h1 := psGrad_psEv u hv
  have h2 := congrArg (· *ᵥ psEv u v) h1
  rw [psGrad_mulVec_psEv u hv, add_mulVec, neg_mulVec, smul_mulVec,
    vecMulVec_mulVec_real, vecMulVec_mulVec_real, hf.orth_e₁_e₂,
    hf.unit_e₂.dotProduct_self, zero_smul, neg_zero, one_smul, zero_add] at h2
  calc deriv (fun r ↦ psEv u r) v
      = (1 / v) • (v • deriv (fun r ↦ psEv u r) v) := by
          rw [smul_smul, one_div_mul_cancel hv_pos.ne', one_smul]
    _ = (1 / (v * Real.sqrt (v ^ 2 - 1))) • psNormal u v := by
          rw [h2, smul_smul]; congr 1; field_simp [hv_pos.ne', hs_pos.ne']

private lemma deriv_v_psNormal_eq (u : ℝ) {v : ℝ} (hv : 1 < v) :
    deriv (fun r ↦ psNormal u r) v = -(1 / (v * Real.sqrt (v ^ 2 - 1))) • psEv u v := by
  have hv_pos : 0 < v := by linarith
  have hs_pos : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hf := isOrientedSurfaceFrame_psFrame u hv
  have h1 := psGrad_psNormal u hv
  have h2 := congrArg (· *ᵥ psEv u v) h1
  rw [psGrad_mulVec_psEv u hv, sub_mulVec, smul_mulVec, smul_mulVec,
    vecMulVec_mulVec_real, vecMulVec_mulVec_real, hf.orth_e₁_e₂,
    hf.unit_e₂.dotProduct_self, zero_smul, smul_zero, one_smul, zero_sub] at h2
  calc deriv (fun r ↦ psNormal u r) v
      = (1 / v) • (v • deriv (fun r ↦ psNormal u r) v) := by
          rw [smul_smul, one_div_mul_cancel hv_pos.ne', one_smul]
    _ = -(1 / (v * Real.sqrt (v ^ 2 - 1))) • psEv u v := by
          rw [h2, smul_neg, smul_smul, neg_smul]; congr 2; field_simp [hv_pos.ne', hs_pos.ne']

private lemma differentiableAt_v_psEv (u : ℝ) {v : ℝ} (hv : 1 < v) :
    DifferentiableAt ℝ (fun r ↦ psEv u r) v := by
  have hpair := differentiableAt_psEv_pair (u := u) hv
  have hp : DifferentiableAt ℝ (fun r : ℝ ↦ (u, r)) v :=
    (differentiableAt_const u).prodMk differentiableAt_id
  exact hpair.comp v hp

private lemma differentiableAt_v_psNormal (u : ℝ) {v : ℝ} (hv : 1 < v) :
    DifferentiableAt ℝ (fun r ↦ psNormal u r) v := by
  have hv_pos : v ≠ 0 := by linarith
  have hvsq : 0 < v ^ 2 - 1 := by nlinarith
  have hid : DifferentiableAt ℝ (fun r : ℝ ↦ r) v := differentiableAt_id
  have hsqrt : DifferentiableAt ℝ (fun r : ℝ ↦ Real.sqrt (r ^ 2 - 1)) v :=
    ((hid.pow 2).sub (differentiableAt_const 1)).sqrt hvsq.ne'
  have hq : DifferentiableAt ℝ (fun r : ℝ ↦ Real.sqrt (r ^ 2 - 1) / r) v :=
    hsqrt.fun_div hid hv_pos
  rw [show (fun r ↦ psNormal u r) =
      fun r ↦ ![(Real.sqrt (r ^ 2 - 1) / r) * Real.cos u,
        (Real.sqrt (r ^ 2 - 1) / r) * Real.sin u, 1 / r] from funext fun r ↦ psNormal_def u r]
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · exact hq.mul_const (Real.cos u)
  · exact hq.mul_const (Real.sin u)
  · exact (differentiableAt_const (1 : ℝ)).fun_div hid hv_pos

end Helpers

/-! ### 1. Unit-speed meridians, self-conjugacy, meridian-conveyed fields, and loxodromes -/

section MeridiansAndLoxodromes

/-- Unit-speed meridian curve `s ↦ pseudosphereR u₀ (v₀ * exp(sgn * s))` (`u₀ = const`,
`1 < v₀`, `sgn ∈ {1, -1}`). -/
def meridianUnitSpeed (u₀ v₀ sgn s : ℝ) : Fin 3 → ℝ :=
  pseudosphereR u₀ (v₀ * Real.exp (sgn * s))

theorem meridianUnitSpeed_def (u₀ v₀ sgn s : ℝ) :
    meridianUnitSpeed u₀ v₀ sgn s = pseudosphereR u₀ (v₀ * Real.exp (sgn * s)) := by rfl

/-- Velocity along `meridianUnitSpeed` equals `sgn • psEv u₀ (v₀ * exp(sgn * s))` whenever
`1 < v₀ * exp(sgn * s)`. -/
theorem deriv_meridianUnitSpeed {u₀ v₀ sgn s : ℝ}
    (hv : 1 < v₀ * Real.exp (sgn * s)) :
    deriv (meridianUnitSpeed u₀ v₀ sgn) s = sgn • psEv u₀ (v₀ * Real.exp (sgn * s)) := by
  have hv_ne : v₀ * Real.exp (sgn * s) ≠ 0 := by linarith
  have hexp : HasDerivAt (fun τ ↦ v₀ * Real.exp (sgn * τ)) (v₀ * (Real.exp (sgn * s) * sgn)) s := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((Real.hasDerivAt_exp (sgn * s)).comp s
        ((hasDerivAt_id' s).const_mul sgn)).const_mul v₀
  have hcomp : HasDerivAt (meridianUnitSpeed u₀ v₀ sgn)
      ((v₀ * (Real.exp (sgn * s) * sgn)) •
        ![-(Real.cos u₀ / (v₀ * Real.exp (sgn * s)) ^ 2),
          -(Real.sin u₀ / (v₀ * Real.exp (sgn * s)) ^ 2),
          Real.sqrt ((v₀ * Real.exp (sgn * s)) ^ 2 - 1) / (v₀ * Real.exp (sgn * s)) ^ 2]) s :=
    (hasDerivAt_v_pseudosphereR u₀ hv).scomp s hexp
  rw [hcomp.deriv]
  ext i
  fin_cases i <;> simp [psEv_apply] <;> field_simp [hv_ne]

/-- Every meridian `s ↦ meridianUnitSpeed u₀ v₀ sgn s` (`sgn ∈ {1, -1}`) has unit speed and
satisfies the Darboux frame equations (Eq. 14) with zero geodesic curvature `κ_g = 0`, normal
curvature `κ_n = 1 / √(v² - 1)`, and zero geodesic torsion `τ_g = 0`. -/
theorem isDarbouxFrame_meridianUnitSpeed {u₀ v₀ sgn s : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hv : ∀ᶠ τ in nhds s, 1 < v₀ * Real.exp (sgn * τ)) :
    let v : ℝ → ℝ := fun τ ↦ v₀ * Real.exp (sgn * τ)
    let t : ℝ → Fin 3 → ℝ := fun τ ↦ sgn • psEv u₀ (v τ)
    let t_perp : ℝ → Fin 3 → ℝ := fun _ ↦ (-sgn) • psEu u₀
    let ν : ℝ → Fin 3 → ℝ := fun τ ↦ psNormal u₀ (v τ)
    let κ_n : ℝ → ℝ := fun τ ↦ 1 / Real.sqrt (v τ ^ 2 - 1)
    IsDarbouxFrame t t_perp ν (fun _ ↦ 0) κ_n (fun _ ↦ 0) s := by
  intro v t t_perp ν κ_n
  have hvs : 1 < v s := hv.self_of_nhds
  have hv_pos : 0 < v s := by linarith
  have hs_pos : 0 < Real.sqrt (v s ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hfr0 := isOrientedSurfaceFrame_psFrame u₀ hvs
  have hfr : IsOrientedSurfaceFrame (t s) (t_perp s) (ν s) :=
    { unit_e₁ := by
        rw [isUnitNormal_def]
        simp only [t, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hfr0.unit_e₂.dotProduct_self, mul_one]
        linear_combination hsgn_sq
      unit_e₂ := by
        rw [isUnitNormal_def]
        simp only [t_perp, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hfr0.unit_e₁.dotProduct_self, mul_one]
        linear_combination hsgn_sq
      unit_ν := hfr0.unit_ν
      orth_e₁_e₂ := by
        simp only [t, t_perp, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hfr0.orth_e₂_e₁, mul_zero]
      cross_e₁_e₂ := by
        have hc : crossProduct (psEv u₀ (v s)) (psEu u₀) = -psNormal u₀ (v s) := by
          rw [← cross_anticomm, hfr0.cross_e₁_e₂]
        simp only [t, t_perp, map_smul, LinearMap.smul_apply, hc, smul_neg, smul_smul]
        have h1 : -(-sgn * sgn) = (1 : ℝ) := by linear_combination hsgn_sq
        rw [← neg_smul, h1, one_smul] }
  have hv_der : HasDerivAt v (sgn * v s) s := by
    have h1 := ((Real.hasDerivAt_exp (sgn * s)).comp s
      ((hasDerivAt_id' s).const_mul sgn)).const_mul v₀
    convert h1 using 1
    · rfl
    · dsimp [v]; ring
  have h_ev : HasDerivAt (fun τ ↦ psEv u₀ (v τ))
      ((sgn * v s) • deriv (fun r ↦ psEv u₀ r) (v s)) s :=
    (differentiableAt_v_psEv u₀ hvs).hasDerivAt.scomp s hv_der
  have h_nu : HasDerivAt (fun τ ↦ psNormal u₀ (v τ))
      ((sgn * v s) • deriv (fun r ↦ psNormal u₀ r) (v s)) s :=
    (differentiableAt_v_psNormal u₀ hvs).hasDerivAt.scomp s hv_der
  refine ⟨hfr, ?_, ?_, ?_, (h_ev.const_smul sgn).differentiableAt,
    differentiableAt_const _, h_nu.differentiableAt⟩
  · have ht_der : deriv t s = sgn • ((sgn * v s) • deriv (fun r ↦ psEv u₀ r) (v s)) :=
      (h_ev.const_smul sgn).deriv
    rw [ht_der, deriv_v_psEv_eq u₀ hvs, smul_smul, smul_smul]
    have hcoeff : sgn * (sgn * v s) * (1 / (v s * Real.sqrt (v s ^ 2 - 1))) = κ_n s := by
      dsimp only [κ_n]
      field_simp [hv_pos.ne', hs_pos.ne']
      rw [hsgn_sq]
    rw [hcoeff]
    dsimp only [ν]
    module
  · have htp_der : deriv t_perp s = 0 := deriv_const s ((-sgn) • psEu u₀)
    rw [htp_der]
    simp
  · have hnu_der : deriv ν s = (sgn * v s) • deriv (fun r ↦ psNormal u₀ r) (v s) := h_nu.deriv
    rw [hnu_der, deriv_v_psNormal_eq u₀ hvs, smul_smul]
    have hcoeff : sgn * v s * -(1 / (v s * Real.sqrt (v s ^ 2 - 1))) = -(κ_n s * sgn) := by
      dsimp only [κ_n]
      field_simp [hv_pos.ne', hs_pos.ne']
    rw [hcoeff]
    dsimp only [t]
    module

/-- **Self-conjugacy of meridians on Beltrami's pseudosphere** (`Surface_uniformity.tex`,
line 660): for both orientations `sgn ∈ {1, -1}`, the meridian frame
`(sgn • e_v, -sgn • e_u, ν)` is an oriented surface frame with spin connector
`ĉ = e_u = (-sgn) • t_⊥`, zero geodesic curvature `t_⊥ · (∇_s t) t = 0`, and unit-magnitude
normal-conormal gradient `t_⊥ · (∇_s t) t_⊥ = -sgn` (`(t_⊥ · (∇_s t) t_⊥)² = 1`). -/
theorem meridian_self_conjugate (u : ℝ) {v : ℝ} (hv : 1 < v)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    let t : ℝ → ℝ → Fin 3 → ℝ := fun a b ↦ sgn • psEv a b
    let t_perp : ℝ → ℝ → Fin 3 → ℝ := fun a _ ↦ (-sgn) • psEu a
    IsOrientedSurfaceFrame (t u v) (t_perp u v) (psNormal u v) ∧
      psGrad u v t =
        Matrix.vecMulVec (t_perp u v) (psEu u) +
          Matrix.vecMulVec (psNormal u v) ((sgn / Real.sqrt (v ^ 2 - 1)) • psEv u v) ∧
      dotProduct (t_perp u v) (psGrad u v t *ᵥ t u v) = 0 ∧
      dotProduct (t_perp u v) (psGrad u v t *ᵥ t_perp u v) = -sgn ∧
      (dotProduct (t_perp u v) (psGrad u v t *ᵥ t_perp u v)) ^ 2 = 1 := by
  intro t t_perp
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hfr0 := isOrientedSurfaceFrame_psFrame u hv
  have hfr : IsOrientedSurfaceFrame (t u v) (t_perp u v) (psNormal u v) :=
    { unit_e₁ := by
        rw [isUnitNormal_def]
        simp only [t, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hfr0.unit_e₂.dotProduct_self, mul_one]
        linear_combination hsgn_sq
      unit_e₂ := by
        rw [isUnitNormal_def]
        simp only [t_perp, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hfr0.unit_e₁.dotProduct_self, mul_one]
        linear_combination hsgn_sq
      unit_ν := hfr0.unit_ν
      orth_e₁_e₂ := by
        simp only [t, t_perp, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hfr0.orth_e₂_e₁, mul_zero]
      cross_e₁_e₂ := by
        have hc : crossProduct (psEv u v) (psEu u) = -psNormal u v := by
          rw [← cross_anticomm, hfr0.cross_e₁_e₂]
        simp only [t, t_perp, map_smul, LinearMap.smul_apply, hc, smul_neg, smul_smul]
        have h1 : -(-sgn * sgn) = (1 : ℝ) := by linear_combination hsgn_sq
        rw [← neg_smul, h1, one_smul] }
  have hgrad : psGrad u v t =
      Matrix.vecMulVec (t_perp u v) (psEu u) +
        Matrix.vecMulVec (psNormal u v) ((sgn / Real.sqrt (v ^ 2 - 1)) • psEv u v) := by
    have hdu_diff : DifferentiableAt ℝ (fun a ↦ psEv a v) u := by
      change DifferentiableAt ℝ ((Function.uncurry psEv) ∘ fun a : ℝ ↦ (a, v)) u
      exact (differentiableAt_psEv_pair (u := u) hv).comp u
        (differentiableAt_id.prodMk (differentiableAt_const v))
    have hdu : deriv (fun a ↦ t a v) u = sgn • deriv (fun a ↦ psEv a v) u :=
      deriv_const_smul sgn hdu_diff
    have hdv : deriv (fun b ↦ t u b) v = sgn • deriv (fun b ↦ psEv u b) v :=
      deriv_const_smul sgn (differentiableAt_v_psEv u hv)
    have hsmul : psGrad u v t = sgn • psGrad u v psEv := by
      ext i j
      simp only [psGrad_apply, hdu, hdv, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsmul, psGrad_psEv u hv]
    ext i j
    simp only [t_perp, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have horth_nu_eu : dotProduct (psNormal u v) (psEu u) = 0 := hfr0.orth_ν_e₁
  have hgeo : dotProduct (t_perp u v) (psGrad u v t *ᵥ t u v) = 0 := by
    rw [hgrad, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real]
    simp only [t, t_perp, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hfr0.orth_e₁_e₂, hfr0.unit_e₂.dotProduct_self, dotProduct_comm (psEu u) (psNormal u v),
      horth_nu_eu, zero_mul, mul_zero, mul_one, add_zero]
  have hunif : dotProduct (t_perp u v) (psGrad u v t *ᵥ t_perp u v) = -sgn := by
    rw [hgrad, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real]
    simp only [t_perp, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hfr0.unit_e₁.dotProduct_self, hfr0.orth_e₂_e₁, mul_one, mul_zero]
    linear_combination -sgn * hsgn_sq
  refine ⟨hfr, hgrad, hgeo, hunif, ?_⟩
  rw [hunif]
  linear_combination hsgn_sq

/-- Meridian-conveyed uniform nematic director field `n(u, v) = sin α e_u + cos α e_v` on
Beltrami's pseudosphere at constant angle `α` to the meridians (Section 5, Fig. 3). -/
def psMeridianField (α u v : ℝ) : Fin 3 → ℝ :=
  Real.sin α • psEu u + Real.cos α • psEv u v

/-- Orthogonal co-director `n_⊥(u, v) = -cos α e_u + sin α e_v = ν × n` of the meridian-conveyed
uniform field on Beltrami's pseudosphere. -/
def psMeridianFieldPerp (α u v : ℝ) : Fin 3 → ℝ :=
  -Real.cos α • psEu u + Real.sin α • psEv u v

theorem psMeridianField_def (α u v : ℝ) :
    psMeridianField α u v = Real.sin α • psEu u + Real.cos α • psEv u v := by rfl

theorem psMeridianFieldPerp_def (α u v : ℝ) :
    psMeridianFieldPerp α u v = -Real.cos α • psEu u + Real.sin α • psEv u v := by rfl

/-- `(psMeridianField α u v, psMeridianFieldPerp α u v, psNormal u v)` is an oriented surface
frame on `{v > 1}`. -/
theorem isOrientedSurfaceFrame_psMeridianField (u : ℝ) {v : ℝ} (hv : 1 < v) (α : ℝ) :
    IsOrientedSurfaceFrame (psMeridianField α u v) (psMeridianFieldPerp α u v) (psNormal u v) := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  refine ⟨?_, ?_, hf.unit_ν, ?_, ?_⟩
  · rw [isUnitNormal_def]
    simp only [psMeridianField_def, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self,
      hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    linear_combination hsc
  · rw [isUnitNormal_def]
    simp only [psMeridianFieldPerp_def, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self,
      hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    linear_combination hcs
  · simp only [psMeridianField_def, psMeridianFieldPerp_def, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hf.unit_e₁.dotProduct_self,
      hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    ring
  · have hc21 : crossProduct (psEv u v) (psEu u) = -psNormal u v := by
      rw [← cross_anticomm, hf.cross_e₁_e₂]
    simp only [psMeridianField_def, psMeridianFieldPerp_def, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero, zero_add, add_zero,
      hf.cross_e₁_e₂, hc21]
    have hlin :
        -Real.cos α • Real.cos α • -psNormal u v + Real.sin α • Real.sin α • psNormal u v =
          (Real.sin α ^ 2 + Real.cos α ^ 2) • psNormal u v := by
      module
    rw [hlin, hsc, one_smul]

/-- The meridian-conveyed director field `n(u, v) = sin α e_u + cos α e_v` satisfies the
uniform gliding law with constant spin connector `c = e_u = sin α n - cos α n_⊥`, constant
splay `S = tr(∇_s n) = -cos α`, and constant normal curl `curl_s n · ν = -b_⊥ = sin α`
(so `b_⊥² + S² = 1 = -K`). -/
theorem psMeridianField_uniform_distortions (u : ℝ) {v : ℝ} (hv : 1 < v) (α : ℝ) :
    psGrad u v (fun a b ↦ psMeridianField α a b) =
      Matrix.vecMulVec (psMeridianFieldPerp α u v) (psEu u) +
        Matrix.vecMulVec (psNormal u v)
          ((-Real.sin α * Real.sqrt (v ^ 2 - 1)) • psEu u +
            (Real.cos α / Real.sqrt (v ^ 2 - 1)) • psEv u v) ∧
      (psGrad u v (fun a b ↦ psMeridianField α a b)).trace = -Real.cos α ∧
      dotProduct (axialVec (psGrad u v (fun a b ↦ psMeridianField α a b)))
        (psNormal u v) = Real.sin α ∧
      psEu u = Real.sin α • psMeridianField α u v - Real.cos α • psMeridianFieldPerp α u v := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hdu : deriv (fun a ↦ psMeridianField α a v) u =
      Real.sin α • deriv psEu u + Real.cos α • deriv (fun a ↦ psEv a v) u := by
    have h1 := ((differentiableAt_psEu u).hasDerivAt.const_smul (Real.sin α)).add
      (((differentiableAt_psEv_pair (u := u) hv).comp u
        (differentiableAt_id.prodMk (differentiableAt_const v))).hasDerivAt.const_smul
        (Real.cos α))
    exact h1.deriv
  have hdv : deriv (fun b ↦ psMeridianField α u b) v =
      Real.cos α • deriv (fun b ↦ psEv u b) v := by
    have hfun : (fun b ↦ psMeridianField α u b) =
        (fun _ ↦ Real.sin α • psEu u) + Real.cos α • fun b ↦ psEv u b :=
      funext fun b ↦ psMeridianField_def α u b
    have h1 := (hasDerivAt_const v (Real.sin α • psEu u)).add
      ((differentiableAt_v_psEv u hv).hasDerivAt.const_smul (Real.cos α))
    rw [hfun, h1.deriv, zero_add]
  have hgrad_lin : psGrad u v (fun a b ↦ psMeridianField α a b) =
      Real.sin α • psGrad u v (fun a _ ↦ psEu a) + Real.cos α • psGrad u v psEv := by
    have h0 : deriv (fun _ : ℝ ↦ psEu u) v = 0 := deriv_const v (psEu u)
    ext i j
    simp only [psGrad_apply, hdu, hdv, h0, Pi.zero_apply, Pi.add_apply, Pi.smul_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hgrad : psGrad u v (fun a b ↦ psMeridianField α a b) =
      Matrix.vecMulVec (psMeridianFieldPerp α u v) (psEu u) +
        Matrix.vecMulVec (psNormal u v)
          ((-Real.sin α * Real.sqrt (v ^ 2 - 1)) • psEu u +
            (Real.cos α / Real.sqrt (v ^ 2 - 1)) • psEv u v) := by
    rw [hgrad_lin, psGrad_psEu u hv, psGrad_psEv u hv]
    ext i j
    simp only [psMeridianFieldPerp_def, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have htr : (psGrad u v (fun a b ↦ psMeridianField α a b)).trace = -Real.cos α := by
    rw [hgrad, Matrix.trace_add, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec]
    simp only [psMeridianFieldPerp_def, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.orth_e₂_e₁, hf.orth_ν_e₁, hf.orth_ν_e₂]
    ring
  have hcurl : dotProduct (axialVec (psGrad u v (fun a b ↦ psMeridianField α a b)))
      (psNormal u v) = Real.sin α := by
    have hadj : ∀ x y : Fin 3 → ℝ,
        dotProduct (axialVec (Matrix.vecMulVec x y)) (psNormal u v) =
          dotProduct (crossProduct y x) (psNormal u v) := fun x y ↦ by
      rw [axialVec_vecMulVec]
    rw [hgrad]
    have hax : axialVec
        (Matrix.vecMulVec (psMeridianFieldPerp α u v) (psEu u) +
          Matrix.vecMulVec (psNormal u v)
            ((-Real.sin α * Real.sqrt (v ^ 2 - 1)) • psEu u +
              (Real.cos α / Real.sqrt (v ^ 2 - 1)) • psEv u v)) =
        axialVec (Matrix.vecMulVec (psMeridianFieldPerp α u v) (psEu u)) +
          axialVec (Matrix.vecMulVec (psNormal u v)
            ((-Real.sin α * Real.sqrt (v ^ 2 - 1)) • psEu u +
              (Real.cos α / Real.sqrt (v ^ 2 - 1)) • psEv u v)) := by
      ext i; fin_cases i <;> simp [axialVec_def] <;> ring
    rw [hax, add_dotProduct, hadj, hadj,
      dotProduct_comm (crossProduct _ (psNormal u v)) (psNormal u v),
      dot_cross_self, add_zero]
    simp only [psMeridianFieldPerp_def, map_add, map_smul,
      cross_self, smul_zero, zero_add,
      hf.cross_e₁_e₂, smul_dotProduct, smul_eq_mul, hf.unit_ν.dotProduct_self, mul_one]
  have hconn : psEu u =
      Real.sin α • psMeridianField α u v - Real.cos α • psMeridianFieldPerp α u v := by
    ext i
    simp only [psMeridianField_def, psMeridianFieldPerp_def, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination -(psEu u i * hsc)
  exact ⟨hgrad, htr, hcurl, hconn⟩

/-- Along every meridian `s ↦ pseudosphereR u₀ (v₀ * exp(sgn * s))`, the meridian-conveyed
field `s ↦ psMeridianField α u₀ (v₀ * exp(sgn * s))` is Levi-Civita parallel transported
(`tangentProj ν *ᵥ n' = 0`). -/
theorem isParallelTransported_psMeridianField_meridian {α u₀ v₀ sgn s : ℝ}
    (hv : 1 < v₀ * Real.exp (sgn * s)) :
    IsParallelTransported
      (fun τ ↦ psMeridianField α u₀ (v₀ * Real.exp (sgn * τ)))
      (fun τ ↦ psNormal u₀ (v₀ * Real.exp (sgn * τ))) s := by
  set v : ℝ → ℝ := fun τ ↦ v₀ * Real.exp (sgn * τ)
  have hvs : 1 < v s := hv
  have hf := isOrientedSurfaceFrame_psFrame u₀ hvs
  have hv_der : HasDerivAt v (sgn * v s) s := by
    have h1 := ((Real.hasDerivAt_exp (sgn * s)).comp s
      ((hasDerivAt_id' s).const_mul sgn)).const_mul v₀
    convert h1 using 1
    · rfl
    · dsimp [v]; ring
  have h_ev : HasDerivAt (fun τ ↦ psEv u₀ (v τ))
      ((sgn * v s) • deriv (fun r ↦ psEv u₀ r) (v s)) s :=
    (differentiableAt_v_psEv u₀ hvs).hasDerivAt.scomp s hv_der
  have hfun : (fun τ ↦ psMeridianField α u₀ (v τ)) =
      (fun _ ↦ Real.sin α • psEu u₀) + Real.cos α • fun τ ↦ psEv u₀ (v τ) :=
    funext fun τ ↦ psMeridianField_def α u₀ (v τ)
  have h1 := (hasDerivAt_const s (Real.sin α • psEu u₀)).add
    (h_ev.const_smul (Real.cos α))
  have hn_diff : DifferentiableAt ℝ (fun τ ↦ psMeridianField α u₀ (v τ)) s := by
    rw [hfun]
    exact h1.differentiableAt
  have hn_der : deriv (fun τ ↦ psMeridianField α u₀ (v τ)) s =
      (Real.cos α * (sgn * v s) * (1 / (v s * Real.sqrt (v s ^ 2 - 1)))) •
        psNormal u₀ (v s) := by
    have hd : deriv (fun τ ↦ psMeridianField α u₀ (v τ)) s =
        Real.cos α • ((sgn * v s) • deriv (fun r ↦ psEv u₀ r) (v s)) := by
      rw [hfun, h1.deriv, zero_add]
    rw [hd, deriv_v_psEv_eq u₀ hvs, smul_smul, smul_smul]
  rw [isParallelTransported_def, hn_der, mulVec_smul, tangentProj_mulVec_self hf.unit_ν,
    smul_zero]
  exact ⟨hn_diff, rfl⟩

/-- A regular coordinate curve `τ ↦ pseudosphereR (u τ) (v τ)` is a **loxodrome** at angle `α`
at `t` if its velocity is nonzero and orthogonal to `psMeridianFieldPerp α (u t) (v t)`, i.e., it
cuts the meridians at constant angle `α` (footnote 15 & Fig. 3). -/
def IsLoxodrome (α : ℝ) (u v : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) t ≠ 0 ∧
    dotProduct (deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) t)
      (psMeridianFieldPerp α (u t) (v t)) = 0

theorem isLoxodrome_def (α : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    IsLoxodrome α u v t ↔
      deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) t ≠ 0 ∧
        dotProduct (deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) t)
          (psMeridianFieldPerp α (u t) (v t)) = 0 := Iff.rfl

/-- Coordinate characterization of loxodromes on `{v > 1}`: `(u, v)` is a loxodrome at angle `α`
if and only if `(u'(t), v'(t)) ≠ (0, 0)` and `u'(t) cos α = v'(t) sin α`. -/
theorem isLoxodrome_iff {α : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) (hv1 : 1 < v t) :
    IsLoxodrome α u v t ↔
      (deriv u t ≠ 0 ∨ deriv v t ≠ 0) ∧
        deriv u t * Real.cos α = deriv v t * Real.sin α := by
  have hv_pos : 0 < v t := by linarith
  have hf := isOrientedSurfaceFrame_psFrame (u t) hv1
  have hvel := deriv_comp_pseudosphereR hu hv hv1
  rw [isLoxodrome_def, hvel]
  have hreg : (deriv u t / v t) • psEu (u t) + (deriv v t / v t) • psEv (u t) (v t) ≠ 0 ↔
      deriv u t ≠ 0 ∨ deriv v t ≠ 0 := by
    constructor
    · intro hne
      by_contra hboth
      push Not at hboth
      apply hne
      simp only [hboth.1, hboth.2, zero_div, zero_smul, add_zero]
    · rintro (hdu | hdv) h0
      · have hdot := congrArg (dotProduct · (psEu (u t))) h0
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.unit_e₁.dotProduct_self,
          hf.orth_e₂_e₁, mul_one, mul_zero, add_zero, zero_dotProduct, div_eq_zero_iff,
          hv_pos.ne', or_false] at hdot
        exact hdu hdot
      · have hdot := congrArg (dotProduct · (psEv (u t) (v t))) h0
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.orth_e₁_e₂,
          hf.unit_e₂.dotProduct_self, mul_one, mul_zero, zero_add, zero_dotProduct,
          div_eq_zero_iff, hv_pos.ne', or_false] at hdot
        exact hdv hdot
  have horth :
      dotProduct ((deriv u t / v t) • psEu (u t) + (deriv v t / v t) • psEv (u t) (v t))
        (psMeridianFieldPerp α (u t) (v t)) = 0 ↔
      deriv u t * Real.cos α = deriv v t * Real.sin α := by
    simp only [psMeridianFieldPerp_def, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hf.unit_e₁.dotProduct_self,
      hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁,
      mul_one, mul_zero, add_zero, zero_add]
    have hsimp :
        -Real.cos α * (deriv u t / v t) + Real.sin α * (deriv v t / v t) =
          (deriv v t * Real.sin α - deriv u t * Real.cos α) / v t := by
      field_simp [hv_pos.ne']
      ring
    rw [hsimp, div_eq_zero_iff]
    simp only [hv_pos.ne', or_false, sub_eq_zero]
    exact eq_comm
  exact and_congr hreg horth

/-- Explicit loxodrome trajectory `u(t) = u₀ + tan α · v(t)` (fn. 15 & Fig. 3): in the
conformal `(u, v)` chart, `r_u = (1 / v) e_u` and `r_v = (1 / v) e_v` share the same metric
factor `1 / v`, so a curve cutting meridians at constant angle `α` (`cos α ≠ 0`) is a straight
line `u(t) = u₀ + tan α · v(t)` in the `(u, v)` plane, and `psMeridianField α` is everywhere
tangent to it! -/
theorem isLoxodrome_linear_trajectory {α u₀ : ℝ} (hcos : Real.cos α ≠ 0)
    {v : ℝ → ℝ} {t : ℝ} (hv : DifferentiableAt ℝ v t) (hv1 : 1 < v t) (hdv : deriv v t ≠ 0) :
    let u : ℝ → ℝ := fun τ ↦ u₀ + Real.tan α * v τ
    IsLoxodrome α u v t ∧
      deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) t =
        (deriv v t / (v t * Real.cos α)) • psMeridianField α (u t) (v t) := by
  intro u
  have hv_pos : 0 < v t := by linarith
  have hu_der : HasDerivAt u (Real.tan α * deriv v t) t := by
    have h1 := (hasDerivAt_const t u₀).add (hv.hasDerivAt.const_mul (Real.tan α))
    convert h1 using 1
    ring
  have htan_eq : Real.tan α * Real.cos α = Real.sin α := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos]
  have heq : deriv u t * Real.cos α = deriv v t * Real.sin α := by
    rw [hu_der.deriv]
    calc Real.tan α * deriv v t * Real.cos α = (Real.tan α * Real.cos α) * deriv v t := by ring
      _ = deriv v t * Real.sin α := by rw [htan_eq]; ring
  have hlox : IsLoxodrome α u v t :=
    (isLoxodrome_iff hu_der.differentiableAt hv hv1).mpr ⟨Or.inr hdv, heq⟩
  refine ⟨hlox, ?_⟩
  rw [deriv_comp_pseudosphereR hu_der.differentiableAt hv hv1, hu_der.deriv, psMeridianField_def,
    smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1
    field_simp [hv_pos.ne', hcos]
    exact htan_eq
  · congr 1
    field_simp [hv_pos.ne', hcos]

/-- Parallel circles `v(t) = v₀ > 1` with `u'(t) ≠ 0` are loxodromes at `α = π / 2` (or `-π / 2`)
cutting meridians orthogonally (`e_u ⊥ e_v`). -/
theorem isLoxodrome_parallel_circle {v₀ : ℝ} (hv₀ : 1 < v₀)
    {u : ℝ → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t) (hdu : deriv u t ≠ 0) :
    IsLoxodrome (Real.pi / 2) u (fun _ ↦ v₀) t := by
  refine (isLoxodrome_iff hu (differentiableAt_const v₀) hv₀).mpr ⟨Or.inl hdu, ?_⟩
  rw [deriv_const, Real.cos_pi_div_two, mul_zero, zero_mul]

end MeridiansAndLoxodromes

/-! ### 2. Semicircular Clairaut geodesics and full Clairaut classification -/

section ClairautGeodesics

/-- Admissibility condition `1 < ρ * sin ϑ` for a semicircle `(u₀ + ρ cos ϑ, ρ sin ϑ)` to lie
strictly inside the pseudosphere domain `{v > 1}` (Eq. 65). -/
def IsClairautAdmissible (ρ θ : ℝ) : Prop :=
  1 < ρ * Real.sin θ

theorem isClairautAdmissible_def (ρ θ : ℝ) :
    IsClairautAdmissible ρ θ ↔ 1 < ρ * Real.sin θ := Iff.rfl

@[simp]
theorem isClairautAdmissible_iff (ρ θ : ℝ) :
    IsClairautAdmissible ρ θ ↔ 1 < ρ * Real.sin θ := Iff.rfl

/-- Equivalence between `1 < ρ * sin ϑ` and the open angular interval
`arcsin(1 / ρ) < ϑ < π - arcsin(1 / ρ)` for `1 < ρ` and `0 ≤ ϑ ≤ π` (Eq. 65). -/
theorem isClairautAdmissible_iff_arcsin {ρ θ : ℝ} (hρ : 1 < ρ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    IsClairautAdmissible ρ θ ↔
      Real.arcsin (1 / ρ) < θ ∧ θ < Real.pi - Real.arcsin (1 / ρ) := by
  have hρ_pos : 0 < ρ := by linarith
  have hinv_nonneg : 0 ≤ 1 / ρ := by positivity
  have hinv_mem : 1 / ρ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith, (div_le_one hρ_pos).mpr hρ.le⟩
  have hsin_gt : 1 / ρ < Real.sin θ ↔ 1 < ρ * Real.sin θ := by
    rw [div_lt_iff₀ hρ_pos, mul_comm]
  rw [isClairautAdmissible_iff, ← hsin_gt]
  by_cases hhalf : θ ≤ Real.pi / 2
  · have hθ_mem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hhalf⟩
    rw [← Real.arcsin_lt_iff_lt_sin hinv_mem hθ_mem]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    have harc_pos : 0 < Real.arcsin (1 / ρ) :=
      Real.arcsin_pos.mpr (div_pos one_pos hρ_pos)
    linarith
  · push Not at hhalf
    set φ := Real.pi - θ
    have hφ0 : 0 ≤ φ := by dsimp [φ]; linarith
    have hφhalf : φ ≤ Real.pi / 2 := by dsimp [φ]; linarith
    have hφ_mem : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hφhalf⟩
    have hsin_eq : Real.sin θ = Real.sin φ := (Real.sin_pi_sub θ).symm
    rw [hsin_eq, ← Real.arcsin_lt_iff_lt_sin hinv_mem hφ_mem]
    have harc_pos : 0 < Real.arcsin (1 / ρ) :=
      Real.arcsin_pos.mpr (div_pos one_pos hρ_pos)
    dsimp [φ]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · intro h; linarith

/-- Semicircular Clairaut geodesic parametrization `ϑ ↦ pseudosphereR (u₀ + ρ cos ϑ) (ρ sin ϑ)`
centered on the `u`-axis at `(u₀, 0)` with radius `ρ > 1` (Eq. 64). -/
def clairautSemicircle (u₀ ρ θ : ℝ) : Fin 3 → ℝ :=
  pseudosphereR (u₀ + ρ * Real.cos θ) (ρ * Real.sin θ)

theorem clairautSemicircle_def (u₀ ρ θ : ℝ) :
    clairautSemicircle u₀ ρ θ = pseudosphereR (u₀ + ρ * Real.cos θ) (ρ * Real.sin θ) := by rfl

/-- Unit tangent vector `t = -sin ϑ e_u + cos ϑ e_v` along a semicircular Clairaut geodesic
(Eq. 68). -/
def psGeodesicTangent (u v θ : ℝ) : Fin 3 → ℝ :=
  -Real.sin θ • psEu u + Real.cos θ • psEv u v

/-- Orthogonal unit normal tangent vector `t_⊥ = -cos ϑ e_u - sin ϑ e_v = ν × t` along a
semicircular Clairaut geodesic (Eq. 69). -/
def psGeodesicNormal (u v θ : ℝ) : Fin 3 → ℝ :=
  -Real.cos θ • psEu u - Real.sin θ • psEv u v

theorem psGeodesicTangent_def (u v θ : ℝ) :
    psGeodesicTangent u v θ = -Real.sin θ • psEu u + Real.cos θ • psEv u v := by rfl

theorem psGeodesicNormal_def (u v θ : ℝ) :
    psGeodesicNormal u v θ = -Real.cos θ • psEu u - Real.sin θ • psEv u v := by rfl

/-- `(psGeodesicTangent u v θ, psGeodesicNormal u v θ, psNormal u v)` is an oriented surface
frame on `{v > 1}` (Eqs. 68–69). -/
theorem isOrientedSurfaceFrame_psGeodesicFrame (u : ℝ) {v : ℝ} (hv : 1 < v) (θ : ℝ) :
    IsOrientedSurfaceFrame (psGeodesicTangent u v θ) (psGeodesicNormal u v θ) (psNormal u v) := by
  have hf := isOrientedSurfaceFrame_psFrame u hv
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_, hf.unit_ν, ?_, ?_⟩
  · rw [isUnitNormal_def]
    simp only [psGeodesicTangent_def, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hf.unit_e₁.dotProduct_self,
      hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    linear_combination hsc
  · rw [isUnitNormal_def]
    simp only [psGeodesicNormal_def, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hf.unit_e₁.dotProduct_self,
      hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    linear_combination hcs
  · simp only [psGeodesicTangent_def, psGeodesicNormal_def, add_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁]
    ring
  · have hc21 : crossProduct (psEv u v) (psEu u) = -psNormal u v := by
      rw [← cross_anticomm, hf.cross_e₁_e₂]
    simp only [psGeodesicTangent_def, psGeodesicNormal_def, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero, zero_add, add_zero,
      hf.cross_e₁_e₂, hc21, smul_neg]
    have hlin :
        -(-Real.cos θ • Real.cos θ • psNormal u v) - Real.sin θ • -Real.sin θ • psNormal u v =
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) • psNormal u v := by
      module
    rw [hlin, hsc, one_smul]

/-- Tangent velocity of `clairautSemicircle u₀ ρ` with respect to `ϑ` (Eq. B4 at `φ' = 0` &
Eq. 68): `∂_ϑ r(u₀ + ρ cos ϑ, ρ sin ϑ) = (1 / sin ϑ) • psGeodesicTangent u v ϑ`. -/
theorem deriv_clairautSemicircle {u₀ ρ θ : ℝ} (hadm : IsClairautAdmissible ρ θ)
    (hsin : Real.sin θ ≠ 0) :
    deriv (clairautSemicircle u₀ ρ) θ =
      (1 / Real.sin θ) • psGeodesicTangent (u₀ + ρ * Real.cos θ) (ρ * Real.sin θ) θ := by
  have hρ : ρ ≠ 0 := fun h0 ↦ by
    have hv1 : 1 < ρ * Real.sin θ := hadm
    rw [h0, zero_mul] at hv1
    linarith
  have hu : DifferentiableAt ℝ (fun τ ↦ u₀ + ρ * Real.cos τ) θ :=
    (differentiableAt_const u₀).add ((Real.differentiable_cos.differentiableAt).const_mul ρ)
  have hv : DifferentiableAt ℝ (fun τ ↦ ρ * Real.sin τ) θ :=
    (Real.differentiable_sin.differentiableAt).const_mul ρ
  have hdu : deriv (fun τ ↦ u₀ + ρ * Real.cos τ) θ = -(ρ * Real.sin θ) := by
    have h1 : HasDerivAt (fun τ ↦ u₀ + ρ * Real.cos τ) (0 + ρ * (-Real.sin θ)) θ :=
      (hasDerivAt_const θ u₀).add ((Real.hasDerivAt_cos θ).const_mul ρ)
    rw [h1.deriv]; ring
  have hdv : deriv (fun τ ↦ ρ * Real.sin τ) θ = ρ * Real.cos θ := by
    have h1 : HasDerivAt (fun τ ↦ ρ * Real.sin τ) (ρ * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul ρ
    exact h1.deriv
  rw [show clairautSemicircle u₀ ρ =
      fun τ ↦ pseudosphereR (u₀ + ρ * Real.cos τ) (ρ * Real.sin τ) from
    funext (clairautSemicircle_def u₀ ρ),
    deriv_comp_pseudosphereR hu hv hadm, hdu, hdv, psGeodesicTangent_def, smul_add, smul_smul,
    smul_smul]
  congr 1
  · congr 1
    field_simp [hsin, hρ]
  · congr 1
    field_simp [hsin, hρ]

/-- **Clairaut's integral** along a semicircular geodesic `(u₀ + ρ cos ϑ, ρ sin ϑ)`:
`cos γ / v = (t · e_u) / v = -1 / ρ` is constant along the curve! -/
theorem clairaut_integral_semicircle {u₀ ρ θ : ℝ} (hadm : IsClairautAdmissible ρ θ)
    (hρ : ρ ≠ 0) :
    dotProduct (psGeodesicTangent (u₀ + ρ * Real.cos θ) (ρ * Real.sin θ) θ)
        (psEu (u₀ + ρ * Real.cos θ)) / (ρ * Real.sin θ) =
      -(1 / ρ) := by
  have hv1 : 1 < ρ * Real.sin θ := hadm
  have hsin_ne : Real.sin θ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hv1; linarith
  have hf := isOrientedSurfaceFrame_psFrame (u₀ + ρ * Real.cos θ) hv1
  rw [psGeodesicTangent_def, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, hf.unit_e₁.dotProduct_self, hf.orth_e₂_e₁, mul_one, mul_zero,
    add_zero]
  field_simp [hρ, hsin_ne]

/-- Second derivative `r''(s)` of a `C²` coordinate curve `τ ↦ pseudosphereR (u τ) (v τ)` on
`{v > 1}` decomposed in the coordinate moving frame `(e_u, e_v, ν)`. -/
theorem secondDeriv_comp_pseudosphereR {u v : ℝ → ℝ} {s : ℝ}
    (hu1 : ∀ᶠ τ in nhds s, DifferentiableAt ℝ u τ)
    (hv1 : ∀ᶠ τ in nhds s, DifferentiableAt ℝ v τ)
    (hu2 : DifferentiableAt ℝ (deriv u) s)
    (hv2 : DifferentiableAt ℝ (deriv v) s)
    (hv_gt : ∀ᶠ τ in nhds s, 1 < v τ) :
    deriv (deriv (fun τ ↦ pseudosphereR (u τ) (v τ))) s =
      ((deriv (deriv u) s * v s - 2 * deriv u s * deriv v s) / v s ^ 2) • psEu (u s) +
        ((deriv (deriv v) s * v s + deriv u s ^ 2 - deriv v s ^ 2) / v s ^ 2) •
          psEv (u s) (v s) +
        ((deriv v s ^ 2 - deriv u s ^ 2 * (v s ^ 2 - 1)) /
          (v s ^ 2 * Real.sqrt (v s ^ 2 - 1))) • psNormal (u s) (v s) := by
  have hvs : 1 < v s := hv_gt.self_of_nhds
  have hv_pos : 0 < v s := by linarith
  have hs_pos : 0 < Real.sqrt (v s ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : Real.sqrt (v s ^ 2 - 1) ^ 2 = v s ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hf := isOrientedSurfaceFrame_psFrame (u s) hvs
  have hev_eq : deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) =ᶠ[nhds s]
      fun τ ↦ (deriv u τ / v τ) • psEu (u τ) + (deriv v τ / v τ) • psEv (u τ) (v τ) := by
    filter_upwards [hu1, hv1, hv_gt] with τ huτ hvτ hgtτ
    exact deriv_comp_pseudosphereR huτ hvτ hgtτ
  have heu_comp : HasDerivAt (fun τ ↦ psEu (u τ))
      (deriv u s • deriv psEu (u s)) s :=
    (differentiableAt_psEu (u s)).hasDerivAt.scomp s hu1.self_of_nhds.hasDerivAt
  have hev_comp : HasDerivAt (fun τ ↦ psEv (u τ) (v τ))
      (deriv u s • deriv (fun a ↦ psEv a (v s)) (u s) +
        deriv v s • deriv (fun b ↦ psEv (u s) b) (v s)) s :=
    hasDerivAt_comp_pair (differentiableAt_psEv_pair hvs) hu1.self_of_nhds hv1.self_of_nhds
  have ha_der : HasDerivAt (fun τ ↦ deriv u τ / v τ)
      ((deriv (deriv u) s * v s - deriv u s * deriv v s) / v s ^ 2) s :=
    hu2.hasDerivAt.fun_div hv1.self_of_nhds.hasDerivAt hv_pos.ne'
  have hb_der : HasDerivAt (fun τ ↦ deriv v τ / v τ)
      ((deriv (deriv v) s * v s - deriv v s ^ 2) / v s ^ 2) s := by
    have h := hv2.hasDerivAt.fun_div hv1.self_of_nhds.hasDerivAt hv_pos.ne'
    convert h using 1
    ring
  have hsum_der : HasDerivAt
      (fun τ ↦ (deriv u τ / v τ) • psEu (u τ) + (deriv v τ / v τ) • psEv (u τ) (v τ))
      (((deriv (deriv u) s * v s - deriv u s * deriv v s) / v s ^ 2) • psEu (u s) +
        (deriv u s / v s) • (deriv u s • deriv psEu (u s)) +
        (((deriv (deriv v) s * v s - deriv v s ^ 2) / v s ^ 2) • psEv (u s) (v s) +
          (deriv v s / v s) • (deriv u s • deriv (fun a ↦ psEv a (v s)) (u s) +
            deriv v s • deriv (fun b ↦ psEv (u s) b) (v s)))) s := by
    convert (ha_der.smul heu_comp).add (hb_der.smul hev_comp) using 1
    module
  rw [hev_eq.deriv_eq, hsum_der.deriv]
  have h_eu_val : v s • deriv psEu (u s) =
      psEv (u s) (v s) - Real.sqrt (v s ^ 2 - 1) • psNormal (u s) (v s) := by
    have h1 := psGrad_psEu (u s) hvs
    have h2 := congrArg (· *ᵥ psEu (u s)) h1
    rw [psGrad_mulVec_psEu (u s) hvs, sub_mulVec, smul_mulVec, vecMulVec_mulVec_real,
      vecMulVec_mulVec_real, hf.unit_e₁.dotProduct_self, one_smul, one_smul] at h2
    exact h2
  have h_evu_val : deriv (fun a ↦ psEv a (v s)) (u s) = -(1 / v s) • psEu (u s) := by
    have h1 := psGrad_psEv (u s) hvs
    have h2 := congrArg (· *ᵥ psEu (u s)) h1
    rw [psGrad_mulVec_psEu (u s) hvs, add_mulVec, neg_mulVec, smul_mulVec,
      vecMulVec_mulVec_real, vecMulVec_mulVec_real, hf.unit_e₁.dotProduct_self,
      hf.orth_e₂_e₁, one_smul, zero_smul, smul_zero, add_zero] at h2
    calc deriv (fun a ↦ psEv a (v s)) (u s)
        = (1 / v s) • (v s • deriv (fun a ↦ psEv a (v s)) (u s)) := by
            rw [smul_smul, one_div_mul_cancel hv_pos.ne', one_smul]
      _ = -(1 / v s) • psEu (u s) := by rw [h2, smul_neg, neg_smul]
  have h_evv_val : deriv (fun b ↦ psEv (u s) b) (v s) =
      (1 / (v s * Real.sqrt (v s ^ 2 - 1))) • psNormal (u s) (v s) :=
    deriv_v_psEv_eq (u s) hvs
  have h_eu_der : deriv psEu (u s) =
      (1 / v s) • psEv (u s) (v s) - (Real.sqrt (v s ^ 2 - 1) / v s) • psNormal (u s) (v s) := by
    calc deriv psEu (u s) = (1 / v s) • (v s • deriv psEu (u s)) := by
            rw [smul_smul, one_div_mul_cancel hv_pos.ne', one_smul]
      _ = (1 / v s) • psEv (u s) (v s) -
            (Real.sqrt (v s ^ 2 - 1) / v s) • psNormal (u s) (v s) := by
            rw [h_eu_val, smul_sub, smul_smul]; congr 2; field_simp [hv_pos.ne']
  rw [h_eu_der, h_evu_val, h_evv_val]
  simp only [smul_add, smul_sub, smul_smul]
  have hc_eu :
      ((deriv (deriv u) s * v s - deriv u s * deriv v s) / v s ^ 2 +
        deriv v s / v s * (deriv u s * -(1 / v s))) =
      (deriv (deriv u) s * v s - 2 * deriv u s * deriv v s) / v s ^ 2 := by
    field_simp [hv_pos.ne']; ring
  have hc_ev :
      (deriv u s / v s * (deriv u s * (1 / v s)) +
        (deriv (deriv v) s * v s - deriv v s ^ 2) / v s ^ 2) =
      (deriv (deriv v) s * v s + deriv u s ^ 2 - deriv v s ^ 2) / v s ^ 2 := by
    field_simp [hv_pos.ne']; ring
  have hc_nu :
      (-(deriv u s / v s * (deriv u s * (Real.sqrt (v s ^ 2 - 1) / v s))) +
        deriv v s / v s * (deriv v s * (1 / (v s * Real.sqrt (v s ^ 2 - 1))))) =
      (deriv v s ^ 2 - deriv u s ^ 2 * (v s ^ 2 - 1)) /
        (v s ^ 2 * Real.sqrt (v s ^ 2 - 1)) := by
    field_simp [hv_pos.ne', hs_pos.ne']
    linear_combination -(deriv u s ^ 2 * hs_sq)
  have hrearr :
      ((deriv (deriv u) s * v s - deriv u s * deriv v s) / v s ^ 2) • psEu (u s) +
        ((deriv u s / v s * (deriv u s * (1 / v s))) • psEv (u s) (v s) -
          (deriv u s / v s * (deriv u s * (Real.sqrt (v s ^ 2 - 1) / v s))) •
            psNormal (u s) (v s)) +
        (((deriv (deriv v) s * v s - deriv v s ^ 2) / v s ^ 2) • psEv (u s) (v s) +
          ((deriv v s / v s * (deriv u s * -(1 / v s))) • psEu (u s) +
            (deriv v s / v s * (deriv v s * (1 / (v s * Real.sqrt (v s ^ 2 - 1))))) •
              psNormal (u s) (v s))) =
      ((deriv (deriv u) s * v s - deriv u s * deriv v s) / v s ^ 2 +
            deriv v s / v s * (deriv u s * -(1 / v s))) • psEu (u s) +
          (deriv u s / v s * (deriv u s * (1 / v s)) +
            (deriv (deriv v) s * v s - deriv v s ^ 2) / v s ^ 2) • psEv (u s) (v s) +
          (-(deriv u s / v s * (deriv u s * (Real.sqrt (v s ^ 2 - 1) / v s))) +
            deriv v s / v s * (deriv v s * (1 / (v s * Real.sqrt (v s ^ 2 - 1))))) •
            psNormal (u s) (v s) := by
    module
  rw [hrearr, hc_eu, hc_ev, hc_nu]

/-- **Semicircular Clairaut geodesics have zero geodesic curvature (`κ_g = 0`)**:
1. For *any* smooth reparametrization `θ(s)` along the semicircle `(u₀ + ρ cos θ(s), ρ sin θ(s))`
   on `{v > 1}`, the acceleration `r''(s)` is orthogonal to `t_⊥ = psGeodesicNormal` (`κ_g = 0`).
2. Under the unit-speed arc-length parametrization `θ'(τ) = sin θ(τ)` near `s`, the entire
   tangential projection `tangentProj ν *ᵥ r''(s)` vanishes (`r''(s)` is purely normal). -/
theorem geodesic_semicircle_tangProj_accel_zero {u₀ ρ : ℝ} {θ : ℝ → ℝ} {s : ℝ}
    (hθ1 : ∀ᶠ τ in nhds s, DifferentiableAt ℝ θ τ)
    (hθ2 : DifferentiableAt ℝ (deriv θ) s)
    (hadm : ∀ᶠ τ in nhds s, IsClairautAdmissible ρ (θ τ)) :
    let u : ℝ → ℝ := fun τ ↦ u₀ + ρ * Real.cos (θ τ)
    let v : ℝ → ℝ := fun τ ↦ ρ * Real.sin (θ τ)
    let r : ℝ → Fin 3 → ℝ := fun τ ↦ pseudosphereR (u τ) (v τ)
    dotProduct (deriv (deriv r) s) (psGeodesicNormal (u s) (v s) (θ s)) = 0 ∧
      ((∀ᶠ τ in nhds s, deriv θ τ = Real.sin (θ τ)) →
        tangentProj (psNormal (u s) (v s)) *ᵥ deriv (deriv r) s = 0) := by
  intro u v r
  have hvs : 1 < v s := hadm.self_of_nhds
  have hv_pos : 0 < v s := by linarith
  have hf := isOrientedSurfaceFrame_psFrame (u s) hvs
  have hu1_ev : ∀ᶠ τ in nhds s, DifferentiableAt ℝ u τ := hθ1.mono fun τ hτ ↦
    (differentiableAt_const u₀).add
      ((Real.differentiable_cos.differentiableAt.comp τ hτ).const_mul ρ)
  have hv1_ev : ∀ᶠ τ in nhds s, DifferentiableAt ℝ v τ :=
    hθ1.mono fun τ hτ ↦ (Real.differentiable_sin.differentiableAt.comp τ hτ).const_mul ρ
  have hdu_ev : deriv u =ᶠ[nhds s] fun τ ↦ -ρ * Real.sin (θ τ) * deriv θ τ := by
    filter_upwards [hθ1] with τ hτ
    have h1 := (hasDerivAt_const τ u₀).add
      (((Real.hasDerivAt_cos (θ τ)).comp τ hτ.hasDerivAt).const_mul ρ)
    have h2 : deriv u τ = 0 + ρ * (-Real.sin (θ τ) * deriv θ τ) := h1.deriv
    rw [h2]; ring
  have hdv_ev : deriv v =ᶠ[nhds s] fun τ ↦ ρ * Real.cos (θ τ) * deriv θ τ := by
    filter_upwards [hθ1] with τ hτ
    have h1 := ((Real.hasDerivAt_sin (θ τ)).comp τ hτ.hasDerivAt).const_mul ρ
    have h2 : deriv v τ = ρ * (Real.cos (θ τ) * deriv θ τ) := h1.deriv
    rw [h2]; ring
  have hu2_hd : HasDerivAt (fun τ ↦ -ρ * Real.sin (θ τ) * deriv θ τ)
      (-ρ * Real.cos (θ s) * deriv θ s ^ 2 - ρ * Real.sin (θ s) * deriv (deriv θ) s) s := by
    have h1 :=
      (((Real.hasDerivAt_sin (θ s)).comp s hθ1.self_of_nhds.hasDerivAt).const_mul (-ρ)).fun_mul
        hθ2.hasDerivAt
    dsimp only [Function.comp_def] at h1
    convert h1 using 1
    ring
  have hv2_hd : HasDerivAt (fun τ ↦ ρ * Real.cos (θ τ) * deriv θ τ)
      (-ρ * Real.sin (θ s) * deriv θ s ^ 2 + ρ * Real.cos (θ s) * deriv (deriv θ) s) s := by
    have h1 :=
      (((Real.hasDerivAt_cos (θ s)).comp s hθ1.self_of_nhds.hasDerivAt).const_mul ρ).fun_mul
        hθ2.hasDerivAt
    dsimp only [Function.comp_def] at h1
    convert h1 using 1
    ring
  have hu2 : DifferentiableAt ℝ (deriv u) s :=
    (hu2_hd.differentiableAt).congr_of_eventuallyEq hdu_ev
  have hv2 : DifferentiableAt ℝ (deriv v) s :=
    (hv2_hd.differentiableAt).congr_of_eventuallyEq hdv_ev
  have hdu_s : deriv u s = -ρ * Real.sin (θ s) * deriv θ s := hdu_ev.self_of_nhds
  have hdv_s : deriv v s = ρ * Real.cos (θ s) * deriv θ s := hdv_ev.self_of_nhds
  have hddu_s : deriv (deriv u) s =
      -ρ * Real.cos (θ s) * deriv θ s ^ 2 - ρ * Real.sin (θ s) * deriv (deriv θ) s := by
    rw [hdu_ev.deriv_eq]; exact hu2_hd.deriv
  have hddv_s : deriv (deriv v) s =
      -ρ * Real.sin (θ s) * deriv θ s ^ 2 + ρ * Real.cos (θ s) * deriv (deriv θ) s := by
    rw [hdv_ev.deriv_eq]; exact hv2_hd.deriv
  have hr2 := secondDeriv_comp_pseudosphereR hu1_ev hv1_ev hu2 hv2 hadm
  change deriv (deriv r) s = _ at hr2
  have hnum_u : deriv (deriv u) s * v s - 2 * deriv u s * deriv v s =
      ρ ^ 2 * Real.sin (θ s) * Real.cos (θ s) * deriv θ s ^ 2 -
        ρ ^ 2 * Real.sin (θ s) ^ 2 * deriv (deriv θ) s := by
    rw [hddu_s, hdu_s, hdv_s]; dsimp [v]; ring
  have hnum_v : deriv (deriv v) s * v s + deriv u s ^ 2 - deriv v s ^ 2 =
      -ρ ^ 2 * Real.cos (θ s) ^ 2 * deriv θ s ^ 2 +
        ρ ^ 2 * Real.sin (θ s) * Real.cos (θ s) * deriv (deriv θ) s := by
    rw [hddv_s, hdu_s, hdv_s]; dsimp [v]; ring
  refine ⟨?_, ?_⟩
  · rw [hr2, psGeodesicNormal_def]
    simp only [add_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self,
      hf.orth_e₁_e₂, hf.orth_e₂_e₁, hf.orth_ν_e₁, hf.orth_ν_e₂,
      mul_one, mul_zero]
    rw [hnum_u, hnum_v]
    field_simp [hv_pos.ne']
    ring
  · intro hunit
    have hdθ1 : deriv θ s = Real.sin (θ s) := hunit.self_of_nhds
    have hsin_hd : HasDerivAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ s) * deriv θ s) s :=
      (Real.hasDerivAt_sin (θ s)).comp s hθ1.self_of_nhds.hasDerivAt
    have hdθ2 : deriv (deriv θ) s = Real.cos (θ s) * Real.sin (θ s) := by
      rw [Filter.EventuallyEq.deriv_eq hunit, hsin_hd.deriv, hdθ1]
    have hu0 : deriv (deriv u) s * v s - 2 * deriv u s * deriv v s = 0 := by
      rw [hnum_u, hdθ1, hdθ2]; ring
    have hv0 : deriv (deriv v) s * v s + deriv u s ^ 2 - deriv v s ^ 2 = 0 := by
      rw [hnum_v, hdθ1, hdθ2]; ring
    simp only [hr2, hu0, hv0, zero_div, zero_smul, zero_add, mulVec_smul,
      tangentProj_mulVec_self hf.unit_ν, smul_zero]

/-- **Clairaut geodesic classification** on Beltrami's pseudosphere (Section 5, Eq. 64):
every `C²` unit-speed geodesic `(u(s), v(s))` on an open connected interval `I` in `{v > 1}`
satisfies Clairaut's conservation law `u'(s) = C v(s)²` and is either a meridian `u(s) = u₀`
(`C = 0`) or a semicircle `(u(s) - u₀)² + v(s)² = ρ²` centered on the `u`-axis with radius
`ρ > 1` (`C ≠ 0`). -/
theorem clairaut_geodesic_classification {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {u v : ℝ → ℝ} (hu1 : ∀ s ∈ I, DifferentiableAt ℝ u s)
    (hv1 : ∀ s ∈ I, DifferentiableAt ℝ v s) (hu2 : ∀ s ∈ I, DifferentiableAt ℝ (deriv u) s)
    (hv2 : ∀ s ∈ I, DifferentiableAt ℝ (deriv v) s) (hv_gt : ∀ s ∈ I, 1 < v s)
    (hunit : ∀ s ∈ I,
      dotProduct (deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) s)
        (deriv (fun τ ↦ pseudosphereR (u τ) (v τ)) s) = 1)
    (hgeo : ∀ s ∈ I,
      tangentProj (psNormal (u s) (v s)) *ᵥ
        deriv (deriv (fun τ ↦ pseudosphereR (u τ) (v τ))) s = 0) :
    (∃ u₀ : ℝ, ∀ s ∈ I, u s = u₀) ∨
      (∃ u₀ ρ : ℝ, 1 < ρ ∧ ∀ s ∈ I, (u s - u₀) ^ 2 + v s ^ 2 = ρ ^ 2) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact Or.inl ⟨0, by simp⟩
  have hspeed : ∀ s ∈ I, deriv u s ^ 2 + deriv v s ^ 2 = v s ^ 2 := by
    intro s hs
    have hv_pos : 0 < v s := by linarith [hv_gt s hs]
    have hf := isOrientedSurfaceFrame_psFrame (u s) (hv_gt s hs)
    have h1 := hunit s hs
    rw [deriv_comp_pseudosphereR (hu1 s hs) (hv1 s hs) (hv_gt s hs)] at h1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁,
      mul_one, mul_zero, add_zero, zero_add] at h1
    field_simp [hv_pos.ne'] at h1
    exact h1
  have hode : ∀ s ∈ I, deriv (deriv u) s * v s - 2 * deriv u s * deriv v s = 0 ∧
      deriv (deriv v) s * v s + deriv u s ^ 2 - deriv v s ^ 2 = 0 := by
    intro s hs
    have hv_pos : 0 < v s := by linarith [hv_gt s hs]
    have hf := isOrientedSurfaceFrame_psFrame (u s) (hv_gt s hs)
    have h1 := hgeo s hs
    rw [secondDeriv_comp_pseudosphereR
      (Filter.eventually_of_mem (hI.mem_nhds hs) hu1)
      (Filter.eventually_of_mem (hI.mem_nhds hs) hv1)
      (hu2 s hs) (hv2 s hs)
      (Filter.eventually_of_mem (hI.mem_nhds hs) hv_gt),
      mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
      tangentProj_mulVec_eq_self hf.tang_e₁, tangentProj_mulVec_eq_self hf.tang_e₂,
      tangentProj_mulVec_self hf.unit_ν, smul_zero, add_zero] at h1
    have hc1 : (deriv (deriv u) s * v s - 2 * deriv u s * deriv v s) / v s ^ 2 = 0 := by
      have hdot := congrArg (dotProduct · (psEu (u s))) h1
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.unit_e₁.dotProduct_self,
        hf.orth_e₂_e₁, mul_one, mul_zero, add_zero, zero_dotProduct] at hdot
      exact hdot
    have hc2 : (deriv (deriv v) s * v s + deriv u s ^ 2 - deriv v s ^ 2) / v s ^ 2 = 0 := by
      have hdot := congrArg (dotProduct · (psEv (u s) (v s))) h1
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.orth_e₁_e₂,
        hf.unit_e₂.dotProduct_self, mul_one, mul_zero, zero_add, zero_dotProduct] at hdot
      exact hdot
    exact ⟨(div_eq_zero_iff.mp hc1).resolve_right (pow_ne_zero 2 hv_pos.ne'),
      (div_eq_zero_iff.mp hc2).resolve_right (pow_ne_zero 2 hv_pos.ne')⟩
  set C : ℝ := deriv u s₀ / v s₀ ^ 2
  have hf_hd : ∀ s ∈ I, HasDerivAt (fun τ ↦ deriv u τ / v τ ^ 2) 0 s := by
    intro s hs
    have hv_pos : 0 < v s := by linarith [hv_gt s hs]
    have h1 := (hu2 s hs).hasDerivAt.fun_div ((hv1 s hs).hasDerivAt.pow 2)
      (pow_ne_zero 2 hv_pos.ne')
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h1
    convert h1 using 1
    have hode1 := (hode s hs).1
    field_simp [hv_pos.ne']
    linear_combination -hode1
  have hdu_law : ∀ s ∈ I, deriv u s = C * v s ^ 2 := by
    intro s hs
    have hv_pos : 0 < v s := by linarith [hv_gt s hs]
    have hconst : deriv u s / v s ^ 2 = C :=
      hI.is_const_of_deriv_eq_zero hI_conn
        (fun τ hτ ↦ (hf_hd τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ (hf_hd τ hτ).deriv) hs hs₀
    exact (div_eq_iff (pow_ne_zero 2 hv_pos.ne')).mp hconst
  by_cases hC : C = 0
  · refine Or.inl ⟨u s₀, fun s hs ↦ ?_⟩
    exact hI.is_const_of_deriv_eq_zero hI_conn
      (fun τ hτ ↦ (hu1 τ hτ).differentiableWithinAt)
      (fun τ hτ ↦ by rw [hdu_law τ hτ, hC, zero_mul, Pi.zero_apply]) hs hs₀
  · right
    let g : ℝ → ℝ := fun τ ↦ u τ + deriv v τ / (C * v τ)
    have hg_hd : ∀ s ∈ I, HasDerivAt g 0 s := by
      intro s hs
      have hv_pos : 0 < v s := by linarith [hv_gt s hs]
      have hCv : C * v s ≠ 0 := mul_ne_zero hC hv_pos.ne'
      have h1 := (hu1 s hs).hasDerivAt.add
        ((hv2 s hs).hasDerivAt.fun_div ((hv1 s hs).hasDerivAt.const_mul C) hCv)
      convert h1 using 1
      have hdu_s := hdu_law s hs
      have hode2 := (hode s hs).2
      rw [hdu_s] at hode2 ⊢
      field_simp [hCv]
      linear_combination -hode2
    have hg_const : ∀ s ∈ I, g s = g s₀ := fun s hs ↦
      hI.is_const_of_deriv_eq_zero hI_conn
        (fun τ hτ ↦ (hg_hd τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ (hg_hd τ hτ).deriv) hs hs₀
    refine ⟨g s₀, 1 / |C|, ?_, fun s hs ↦ ?_⟩
    · have hv_pos : 0 < v s₀ := by linarith [hv_gt s₀ hs₀]
      have hCv : C * v s₀ ≠ 0 := mul_ne_zero hC hv_pos.ne'
      have hsub : u s₀ - g s₀ = -(deriv v s₀ / (C * v s₀)) := by dsimp [g]; ring
      have hcirc0 : (u s₀ - g s₀) ^ 2 + v s₀ ^ 2 = (1 / |C|) ^ 2 := by
        rw [hsub, one_div, inv_pow, sq_abs]
        have hsp := hspeed s₀ hs₀
        have hdu0 := hdu_law s₀ hs₀
        rw [hdu0] at hsp
        field_simp [hCv]
        linear_combination hsp
      have hρ_pos : 0 < 1 / |C| := div_pos one_pos (abs_pos.mpr hC)
      have hsq_nonneg : 0 ≤ (u s₀ - g s₀) ^ 2 := sq_nonneg _
      have hv1 : 1 < v s₀ := hv_gt s₀ hs₀
      nlinarith
    · have hv_pos : 0 < v s := by linarith [hv_gt s hs]
      have hCv : C * v s ≠ 0 := mul_ne_zero hC hv_pos.ne'
      have hsub : u s - g s₀ = -(deriv v s / (C * v s)) := by
        rw [← hg_const s hs]; dsimp [g]; ring
      rw [hsub, one_div, inv_pow, sq_abs]
      have hsp := hspeed s hs
      have hdus := hdu_law s hs
      rw [hdus] at hsp
      field_simp [hCv]
      linear_combination hsp

/-- Non-vacuity witness at `(u, v) = (0, 2)` and semicircle `(ρ, ϑ) = (2, π / 2)` on Beltrami's
pseudosphere: isothermal chart, oriented surface frame, constant Gaussian curvature `K = -1`,
oriented Clairaut geodesic frame, and oriented meridian-conveyed field frame all hold jointly. -/
theorem exists_pseudosphere_nonvacuity :
    (0, (2 : ℝ)) ∈ pseudosphereOmega ∧
      IsIsothermalChart pseudosphereR 0 2 ∧
      IsOrientedSurfaceFrame (psEu 0) (psEv 0 2) (psNormal 0 2) ∧
      gaussianCurvatureFromConnectors (psNormal 0 2)
        (psCurvConnectorU 0 2) (psCurvConnectorV 0 2) = -1 ∧
      IsClairautAdmissible 2 (Real.pi / 2) ∧
      IsOrientedSurfaceFrame (psGeodesicTangent 0 2 (Real.pi / 2))
        (psGeodesicNormal 0 2 (Real.pi / 2)) (psNormal 0 2) ∧
      IsOrientedSurfaceFrame (psMeridianField (Real.pi / 4) 0 2)
        (psMeridianFieldPerp (Real.pi / 4) 0 2) (psNormal 0 2) := by
  have hv : (1 : ℝ) < 2 := by norm_num
  refine ⟨?_, isIsothermalChart_pseudosphereR 0 hv, isOrientedSurfaceFrame_psFrame 0 hv,
    gaussianCurvatureFromConnectors_psFrame 0 hv, ?_,
    isOrientedSurfaceFrame_psGeodesicFrame 0 hv (Real.pi / 2),
    isOrientedSurfaceFrame_psMeridianField 0 hv (Real.pi / 4)⟩
  · rw [mem_pseudosphereOmega_iff]; exact ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, hv⟩
  · simp [IsClairautAdmissible]

end ClairautGeodesics

/-! ### 3. Ambient shell meridian-conveyed uniform nematic director field -/

section AmbientMeridianUniformField

/-- Ambient extension `n(p) = sin α e_u(p) + cos α e_v(p)` of the meridian-conveyed uniform
director field `psMeridianField α` to the open cylindrical shell `psShell`. -/
def psAmbientMeridian (α : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Real.sin α • psAmbientEu p + Real.cos α • psAmbientEv p

/-- Ambient extension `n_⊥(p) = -cos α e_u(p) + sin α e_v(p)` of `psMeridianFieldPerp α` to
`psShell`. -/
def psAmbientMeridianPerp (α : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -Real.cos α • psAmbientEu p + Real.sin α • psAmbientEv p

theorem psAmbientMeridian_def (α : ℝ) (p : Fin 3 → ℝ) :
    psAmbientMeridian α p = Real.sin α • psAmbientEu p + Real.cos α • psAmbientEv p := by rfl

theorem psAmbientMeridianPerp_def (α : ℝ) (p : Fin 3 → ℝ) :
    psAmbientMeridianPerp α p = -Real.cos α • psAmbientEu p + Real.sin α • psAmbientEv p := by rfl

@[simp]
theorem psAmbientMeridian_pseudosphereR (α u : ℝ) {v : ℝ} (hv : 1 < v) :
    psAmbientMeridian α (pseudosphereR u v) = psMeridianField α u v := by
  rw [psAmbientMeridian_def, psAmbientEu_pseudosphereR u hv, psAmbientEv_pseudosphereR u hv,
    psMeridianField_def]

@[simp]
theorem psAmbientMeridianPerp_pseudosphereR (α u : ℝ) {v : ℝ} (hv : 1 < v) :
    psAmbientMeridianPerp α (pseudosphereR u v) = psMeridianFieldPerp α u v := by
  rw [psAmbientMeridianPerp_def, psAmbientEu_pseudosphereR u hv, psAmbientEv_pseudosphereR u hv,
    psMeridianFieldPerp_def]

/-- Smoothness (`C²`) of `psAmbientMeridian α` everywhere on `psShell`. -/
theorem contDiffAt_psAmbientMeridian (α : ℝ) {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    ContDiffAt ℝ 2 (psAmbientMeridian α) p := by
  obtain ⟨heu, hev, _⟩ := contDiffAt_psAmbientFrame hp
  have heq : psAmbientMeridian α =
      fun q ↦ Real.sin α • psAmbientEu q + Real.cos α • psAmbientEv q :=
    funext (psAmbientMeridian_def α)
  rw [heq]
  exact ((contDiffAt_const (c := Real.sin α)).smul heu).add
    ((contDiffAt_const (c := Real.cos α)).smul hev)

/-- Differentiability of `psAmbientMeridianPerp α` everywhere on `psShell`. -/
theorem differentiableAt_psAmbientMeridianPerp (α : ℝ) {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    DifferentiableAt ℝ (psAmbientMeridianPerp α) p := by
  obtain ⟨heu, hev, _⟩ := contDiffAt_psAmbientFrame hp
  have heq : psAmbientMeridianPerp α =
      fun q ↦ (-Real.cos α) • psAmbientEu q + Real.sin α • psAmbientEv q :=
    funext fun q ↦ by simp only [psAmbientMeridianPerp_def, neg_smul]
  rw [heq]
  exact ((heu.differentiableAt (by norm_num)).const_smul (-Real.cos α)).add
    ((hev.differentiableAt (by norm_num)).const_smul (Real.sin α))

/-- Everywhere on `psShell`, `(psAmbientMeridian α p, psAmbientMeridianPerp α p, psAmbientNormal p)`
is an oriented surface frame. -/
theorem isOrientedSurfaceFrame_psAmbientMeridian (α : ℝ) {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    IsOrientedSurfaceFrame (psAmbientMeridian α p) (psAmbientMeridianPerp α p)
      (psAmbientNormal p) := by
  have hrot := isOrientedSurfaceFrame_rotated (α := Real.pi / 2 - α)
    (isOrientedSurfaceFrame_psAmbientFrame hp) (Or.inl rfl)
  simpa only [psAmbientMeridian_def, psAmbientMeridianPerp_def, one_smul,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, neg_smul] using hrot

/-- Cartanian gliding laws of `(psAmbientMeridian α, psAmbientMeridianPerp α, psAmbientNormal)`
on the open cylindrical shell `psShell` with spin connector `c = psAmbientEu p`. -/
theorem hasGlidingLaws_psAmbientMeridian (α : ℝ) {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    HasGlidingLaws (psAmbientMeridian α) (psAmbientMeridianPerp α) psAmbientNormal
      (psAmbientEu p)
      (Real.sin α • psAmbientCurvU p + Real.cos α • psAmbientCurvV p)
      (Real.sin α • psAmbientCurvV p - Real.cos α • psAmbientCurvU p) p := by
  obtain ⟨heu_cd, hev_cd, _⟩ := contDiffAt_psAmbientFrame hp
  have hgl := (hasGlidingLaws_psAmbientFrame hp).2.2.2
  have hrot := hasGlidingLaws_rotated_tangent_frame
    (t := psAmbientMeridian α) (t_perp := psAmbientMeridianPerp α)
    (sgn := 1) (α := Real.pi / 2 - α) hgl
    (heu_cd.differentiableAt (by norm_num)) (hev_cd.differentiableAt (by norm_num)) (Or.inl rfl)
    (Filter.Eventually.of_forall fun q ↦ by
      simp only [psAmbientMeridian_def, one_smul, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub])
    (Filter.Eventually.of_forall fun q ↦ by
      simp only [psAmbientMeridianPerp_def, one_smul, Real.cos_pi_div_two_sub,
        Real.sin_pi_div_two_sub, neg_smul])
  simpa only [one_smul, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] using hrot

/-- **Global Meridian-Conveyed Uniform Field on Beltrami's Pseudosphere**: for every constant
angle `α : ℝ`, `psAmbientMeridian α` satisfies `IsUniformNematicFieldWith` across the entire open
`K = -1` cylindrical shell `psShell` with constant bend `b_perp = -sin α` and constant splay
`S = -cos α` (`b_perp² + S² = 1 = -K`). -/
theorem isUniformNematicFieldWith_psAmbientMeridian (α : ℝ) :
    IsUniformNematicFieldWith (psAmbientMeridian α) (psAmbientMeridianPerp α)
      psAmbientNormal psShell (-Real.sin α) (-Real.cos α) := by
  intro p hp
  refine ⟨isOrientedSurfaceFrame_psAmbientMeridian α hp,
    (hasGlidingLaws_psAmbientMeridian α hp).diff_e₁,
    (hasGlidingLaws_psAmbientMeridian α hp).diff_e₂,
    (hasGlidingLaws_psAmbientMeridian α hp).diff_ν,
    psAmbientEu p,
    Real.sin α • psAmbientCurvU p + Real.cos α • psAmbientCurvV p,
    Real.sin α • psAmbientCurvV p - Real.cos α • psAmbientCurvU p,
    hasGlidingLaws_psAmbientMeridian α hp, ?_⟩
  ext i
  simp only [psAmbientMeridian_def, psAmbientMeridianPerp_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hsc := Real.sin_sq_add_cos_sq α
  linear_combination -(psAmbientEu p i * hsc)

/-- Every meridian-conveyed ambient director field `psAmbientMeridian α` is uniform across
`psShell`. -/
theorem isUniformNematicField_psAmbientMeridian (α : ℝ) :
    IsUniformNematicField (psAmbientMeridian α) (psAmbientMeridianPerp α)
      psAmbientNormal psShell :=
  ⟨-Real.sin α, -Real.cos α, isUniformNematicFieldWith_psAmbientMeridian α⟩

end AmbientMeridianUniformField

end Papers.arxiv_2505_06037
