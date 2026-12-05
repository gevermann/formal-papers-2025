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
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.FluxAndEntropy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Rankine–Hugoniot 3-Shock Conditions and Self-Similar ODE Reduction

Formalization of the Rankine–Hugoniot 3-shock jump equivalence (`\eqref{pplus}`, `\eqref{ungl}`,
`\eqref{shockvalues}`) and the self-similar ODE vector field and PDE reduction
(`\eqref{GL_ODE_sys}`) from Section 5 of Ferdinand Thein and Hendrik Ranocha, *Computing
Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with Entropy-Stable
Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Radial `(p, v)` conserved variables and Rankine–Hugoniot 3-shock relations**: `radEnergyPV`,
  `radMomPV`, `radMomFluxPV`, `energyComp_primToCons_radial`, `momentumVec_primToCons_radial`,
  `primToCons_and_primFlux_oneD_radial`, `radMomFluxPV_eq_five_thirds_sub`,
  `IsRankineHugoniotJump`, `rankineHugoniot_threeShock_iff`, `shockJumpValues_bounds`.
* **Self-similar ODE vector field and radial PDE reduction**: `selfSimilarDenom`,
  `selfSimilarOdeV`, `selfSimilarOdeP`, `selfSimilarDomain`, `selfSimilarVecField`,
  `isOpen_selfSimilarDomain`, `contDiffOn_selfSimilarVecField`, `radial_selfSimilar_reduction`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 5
  (`lines 1196–1243`, `1349–1360`): `\eqref{pplus}`, `\eqref{ungl}`, `\eqref{GL_ODE_sys}`,
  `\eqref{shockvalues}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped Topology

/-! ### 1. Rankine–Hugoniot 3-Shock Conditions (`\eqref{pplus}`, `\eqref{ungl}`) -/

section RankineHugoniot

/-- Radial energy density `a(p, v) = p (3 + v²) / (1 - v²)` in `(p, v)` coordinates. -/
noncomputable def radEnergyPV (p v : ℝ) : ℝ := p * (3 + v ^ 2) / (1 - v ^ 2)
theorem radEnergyPV_def : radEnergyPV = fun p v ↦ p * (3 + v ^ 2) / (1 - v ^ 2) := rfl
@[simp, grind =] theorem radEnergyPV_apply (p v : ℝ) :
    radEnergyPV p v = p * (3 + v ^ 2) / (1 - v ^ 2) := rfl

/-- Radial momentum density `b(p, v) = 4 p v / (1 - v²)` in `(p, v)` coordinates. -/
noncomputable def radMomPV (p v : ℝ) : ℝ := 4 * p * v / (1 - v ^ 2)
theorem radMomPV_def : radMomPV = fun p v ↦ 4 * p * v / (1 - v ^ 2) := rfl
@[simp, grind =] theorem radMomPV_apply (p v : ℝ) :
    radMomPV p v = 4 * p * v / (1 - v ^ 2) := rfl

/-- Radial momentum flux `c(p, v) = p (1 + 3 v²) / (1 - v²)` in `(p, v)` coordinates. -/
noncomputable def radMomFluxPV (p v : ℝ) : ℝ := p * (1 + 3 * v ^ 2) / (1 - v ^ 2)
theorem radMomFluxPV_def : radMomFluxPV = fun p v ↦ p * (1 + 3 * v ^ 2) / (1 - v ^ 2) := rfl
@[simp, grind =] theorem radMomFluxPV_apply (p v : ℝ) :
    radMomFluxPV p v = p * (1 + 3 * v ^ 2) / (1 - v ^ 2) := rfl

private lemma one_sub_sq_pos_of_abs_lt_one {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 := by
  nlinarith [abs_lt.mp hv]

/-- Consistency of `radEnergyPV` with `energyComp (primToCons p (uFromRelVelocity (v • n)))`. -/
theorem energyComp_primToCons_radial {d : ℕ} (p : ℝ) {v : ℝ} (hv : |v| < 1)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    energyComp (primToCons p (uFromRelVelocity (v • n))) = radEnergyPV p v := by
  have hsub := one_sub_sq_pos_of_abs_lt_one hv
  have hnorm_sq : ‖v • n‖ ^ 2 = v ^ 2 := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  rw [energyComp_primToCons, uFromRelVelocity_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, hnorm_sq,
    Real.sq_sqrt hsub.le, radEnergyPV_apply]
  field_simp [hsub.ne']; ring

/-- Consistency of `radMomPV` with `momentumVec (primToCons p (uFromRelVelocity (v • n)))`. -/
theorem momentumVec_primToCons_radial {d : ℕ} (p : ℝ) {v : ℝ} (hv : |v| < 1)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    momentumVec (primToCons p (uFromRelVelocity (v • n))) = radMomPV p v • n := by
  have hsub := one_sub_sq_pos_of_abs_lt_one hv
  have hs : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  have hnorm : ‖v • n‖ < 1 := by rwa [norm_smul, hn, mul_one, Real.norm_eq_abs]
  have hnorm_sq : ‖v • n‖ ^ 2 = v ^ 2 := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  rw [momentumVec_primToCons, lorentzFactor_uFromRelVelocity hnorm, hnorm_sq,
    uFromRelVelocity_apply, hnorm_sq, smul_smul, smul_smul, radMomPV_apply]
  congr 1; field_simp [hs]; rw [Real.sq_sqrt hsub.le]

/-- 1D radial consistency for `primToCons` and `primFlux` (`u = uFromRelVelocity (v • e₀)`). -/
theorem primToCons_and_primFlux_oneD_radial (p : ℝ) {v : ℝ} (hv : |v| < 1) :
    let u : EuclideanSpace ℝ (Fin 1) :=
      uFromRelVelocity (v • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    primToCons p u (Fin.last 1) = radEnergyPV p v ∧ primToCons p u 0 = radMomPV p v ∧
      primFlux 0 p u 0 = radMomFluxPV p v ∧ primFlux 0 p u (Fin.last 1) = radMomPV p v := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hn : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [e₀, EuclideanSpace.single, PiLp.single_apply]
    nlinarith [norm_nonneg e₀]
  have hsub := one_sub_sq_pos_of_abs_lt_one hv
  have hs : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  have hnorm : ‖v • e₀‖ < 1 := by rwa [norm_smul, hn, mul_one, Real.norm_eq_abs]
  have hnorm_sq : ‖v • e₀‖ ^ 2 = v ^ 2 := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  have hu0 : uFromRelVelocity (v • e₀) (0 : Fin 1) = v / Real.sqrt (1 - v ^ 2) := by
    rw [uFromRelVelocity_apply, hnorm_sq, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul]
    simp [e₀, EuclideanSpace.single, div_eq_inv_mul]
  refine ⟨energyComp_primToCons_radial p hv hn, ?_, ?_, ?_⟩
  · simpa [e₀, momentumVec_apply, EuclideanSpace.single, PiLp.single_apply] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (momentumVec_primToCons_radial p hv hn)
  · change primFlux (0 : Fin 1) p (uFromRelVelocity (v • e₀)) (0 : Fin 1).castSucc =
      radMomFluxPV p v
    rw [primFlux_castSucc]; simp only [↓reduceIte, hu0, radMomFluxPV_apply]
    field_simp [hs, hsub.ne']; rw [Real.sq_sqrt hsub.le]; ring
  · rw [primFlux_last, hu0, lorentzFactor_uFromRelVelocity hnorm, hnorm_sq, radMomPV_apply]
    field_simp [hs]; rw [Real.sq_sqrt hsub.le]

/-- Algebraic closure `\eqref{cdefinition}`:
`c(p, v) = (5/3) a(p, v) - (2/3) √(4 a² - 3 b²)`. -/
theorem radMomFluxPV_eq_five_thirds_sub {p v : ℝ} (hp : 0 < p) (hv : |v| < 1) :
    radMomFluxPV p v = (5 / 3 : ℝ) * radEnergyPV p v -
      (2 / 3 : ℝ) * Real.sqrt (4 * (radEnergyPV p v) ^ 2 - 3 * (radMomPV p v) ^ 2) := by
  have hsub := one_sub_sq_pos_of_abs_lt_one hv
  have hrad_sq : 4 * (radEnergyPV p v) ^ 2 - 3 * (radMomPV p v) ^ 2 =
      (2 * p * (3 - v ^ 2) / (1 - v ^ 2)) ^ 2 := by
    rw [radEnergyPV_apply, radMomPV_apply]; field_simp [hsub.ne']; ring
  have hpos : 0 ≤ 2 * p * (3 - v ^ 2) / (1 - v ^ 2) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) hsub.le
  rw [hrad_sq, Real.sqrt_sq hpos, radEnergyPV_apply, radMomFluxPV_apply]
  field_simp [hsub.ne']; ring

/-- Rankine–Hugoniot jump relations across a shock of speed `s` separating `(pL, vL)` and
`(pR, vR)`: `s (aR - aL) = bR - bL` and `s (bR - bL) = cR - cL`. -/
def IsRankineHugoniotJump (s pL vL pR vR : ℝ) : Prop :=
  s * (radEnergyPV pR vR - radEnergyPV pL vL) = radMomPV pR vR - radMomPV pL vL ∧
    s * (radMomPV pR vR - radMomPV pL vL) = radMomFluxPV pR vR - radMomFluxPV pL vL
theorem isRankineHugoniotJump_def : IsRankineHugoniotJump = fun s pL vL pR vR ↦
    s * (radEnergyPV pR vR - radEnergyPV pL vL) = radMomPV pR vR - radMomPV pL vL ∧
      s * (radMomPV pR vR - radMomPV pL vL) = radMomFluxPV pR vR - radMomFluxPV pL vL := rfl
@[simp, grind =] theorem isRankineHugoniotJump_iff (s pL vL pR vR : ℝ) :
    IsRankineHugoniotJump s pL vL pR vR ↔
      s * (radEnergyPV pR vR - radEnergyPV pL vL) = radMomPV pR vR - radMomPV pL vL ∧
        s * (radMomPV pR vR - radMomPV pL vL) = radMomFluxPV pR vR - radMomFluxPV pL vL := Iff.rfl

private lemma threeShock_rh_alg (pL s q D : ℝ) (hD : D = 1 - s ^ 2)
    (hs0 : s ≠ 0) (hq0 : q ≠ 0) (hD0 : D ≠ 0) :
    let pR := pL * q / (3 * D); let vR := (3 / 2 : ℝ) * s - 1 / (2 * s)
    let oneSubVsq := q * D / (4 * s ^ 2)
    s * (pR * (3 + vR ^ 2) / oneSubVsq - 3 * pL) = 4 * pR * vR / oneSubVsq ∧
      s * (4 * pR * vR / oneSubVsq) = pR * (1 + 3 * vR ^ 2) / oneSubVsq - pL := by
  intro pR vR oneSubVsq; dsimp only [pR, vR, oneSubVsq]
  constructor <;> · field_simp [hs0, hq0, hD0]; rw [hD]; ring

/-- Exact algebraic characterization `\eqref{pplus}`, `\eqref{ungl}` of a 3-shock connecting
`(pL, 0)` to `(pR, vR)` (`pR < pL`, `vR ≠ 0`, `|vR| < 1`) with shock speed `s ∈ (0, 1)`. -/
theorem rankineHugoniot_threeShock_iff {s pL pR vR : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hpL : 0 < pL) (hpR : 0 < pR)
    (hvR : |vR| < 1) (hvR_ne : vR ≠ 0) (hp : pR < pL) :
    IsRankineHugoniotJump s pL 0 pR vR ↔
      (pR / pL = (9 * s ^ 2 - 1) / (3 * (1 - s ^ 2)) ∧
        vR = (3 / 2 : ℝ) * s - 1 / (2 * s) ∧
        1 / 3 < s ∧ s < 1 / Real.sqrt 3 ∧ 0 < pR ∧ pR < pL) := by
  have hs0 : 0 < s := hs.1; have hs1 : s < 1 := hs.2; have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  have h1v2 := one_sub_sq_pos_of_abs_lt_one hvR
  rw [isRankineHugoniotJump_iff, radEnergyPV_apply, radEnergyPV_apply, radMomPV_apply,
    radMomPV_apply, radMomFluxPV_apply, radMomFluxPV_apply]
  have hE0 : pL * (3 + (0 : ℝ) ^ 2) / (1 - (0 : ℝ) ^ 2) = 3 * pL := by norm_num; ring
  have hM0 : 4 * pL * (0 : ℝ) / (1 - (0 : ℝ) ^ 2) = 0 := by norm_num
  have hF0 : pL * (1 + 3 * (0 : ℝ) ^ 2) / (1 - (0 : ℝ) ^ 2) = pL := by norm_num
  rw [hE0, hM0, hF0, sub_zero]; constructor
  · rintro ⟨h1, h2⟩
    have h1' : s * pR * (3 + vR ^ 2) - 3 * s * pL * (1 - vR ^ 2) = 4 * pR * vR := by
      have := congrArg (· * (1 - vR ^ 2)) h1; field_simp [h1v2.ne'] at this; linarith
    have h2' : 4 * s * pR * vR = pR * (1 + 3 * vR ^ 2) - pL * (1 - vR ^ 2) := by
      have := congrArg (· * (1 - vR ^ 2)) h2; field_simp [h1v2.ne'] at this; linarith
    have hpL_expr : pL * (1 - vR ^ 2) = pR * (1 + 3 * vR ^ 2 - 4 * s * vR) := by linarith
    have hv_eq : vR = (3 / 2 : ℝ) * s - 1 / (2 * s) := by
      have hsub : pR * (-4 * vR * (2 * s * vR - 3 * s ^ 2 + 1)) = 0 := by nlinarith
      have hlin := (mul_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hpR.ne')).resolve_left
        (mul_ne_zero (by norm_num) hvR_ne)
      field_simp [hs0.ne']; linarith
    have hp_cross : pL * (9 * s ^ 2 - 1) = pR * (3 * (1 - s ^ 2)) := by
      have hsub := congrArg (· * (4 * s ^ 2)) hpL_expr
      rw [hv_eq] at hsub; field_simp [hs0.ne'] at hsub
      nlinarith [show pL * ((9 * s ^ 2 - 1) * (1 - s ^ 2)) = pR * (3 * (1 - s ^ 2) ^ 2) by linarith]
    have h9s : 0 < 9 * s ^ 2 - 1 := by
      nlinarith [mul_pos hpR (by positivity : 0 < 3 * (1 - s ^ 2))]
    have hs_hi : s < 1 / Real.sqrt 3 := by
      have h3s2 : 3 * s ^ 2 < 1 := by
        nlinarith [show pR * (3 * (1 - s ^ 2)) < pL * (3 * (1 - s ^ 2)) by nlinarith]
      have hsq : s ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; linarith
      exact (sq_lt_sq₀ hs0.le (by positivity)).mp hsq
    exact ⟨by field_simp [hpL.ne', h1s2.ne']; linarith, hv_eq, by nlinarith, hs_hi, hpR, hp⟩
  · rintro ⟨hratio, hv_eq, hs_lo, _, -, -⟩
    have hpR_eq : pR = pL * (9 * s ^ 2 - 1) / (3 * (1 - s ^ 2)) := by
      field_simp [hpL.ne', h1s2.ne'] at hratio ⊢; linarith
    have hv_den : 1 - (3 / 2 * s - 1 / (2 * s)) ^ 2 =
        (9 * s ^ 2 - 1) * (1 - s ^ 2) / (4 * s ^ 2) := by field_simp [hs0.ne']; ring
    rw [hpR_eq, hv_eq, hv_den]
    exact threeShock_rh_alg pL s (9 * s ^ 2 - 1) (1 - s ^ 2) rfl hs0.ne' (by nlinarith) h1s2.ne'

/-- Forward verification of `\eqref{pplus}`, `\eqref{ungl}`, subluminality, and the
Rankine–Hugoniot jump condition from `1 / 3 < s < 1 / √3` and `0 < pR`. -/
theorem shockJumpValues_bounds {s pR : ℝ}
    (hs_lo : 1 / 3 < s) (hs_hi : s < 1 / Real.sqrt 3) (hpR : 0 < pR) :
    let pL := pR * (3 * (1 - s ^ 2)) / (9 * s ^ 2 - 1)
    let vR := (3 / 2 : ℝ) * s - 1 / (2 * s)
    0 < pR ∧ pR < pL ∧ vR ∈ Set.Ioo (-1 : ℝ) 0 ∧ IsRankineHugoniotJump s pL 0 pR vR := by
  intro pL vR; have hs0 : 0 < s := by linarith
  have hs3 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs1 : s < 1 := lt_trans hs_hi ((div_lt_one (by positivity)).mpr hs3)
  have h9s : 0 < 9 * s ^ 2 - 1 := by nlinarith
  have h3s2 : 3 * s ^ 2 < 1 := by
    have hsq := (sq_lt_sq₀ hs0.le (by positivity)).mpr hs_hi
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  have hpL_pos : 0 < pL := by dsimp only [pL]; positivity
  have hp_lt : pR < pL := by dsimp only [pL]; rw [lt_div_iff₀ h9s]; nlinarith
  have hv_eq_frac : vR = (3 * s ^ 2 - 1) / (2 * s) := by dsimp only [vR]; field_simp [hs0.ne']
  have hv_lo : -1 < vR := by rw [hv_eq_frac, lt_div_iff₀ (by positivity)]; nlinarith
  have hv_hi : vR < 0 := by rw [hv_eq_frac, div_neg_iff]; right; exact ⟨by nlinarith, by positivity⟩
  exact ⟨hpR, hp_lt, ⟨hv_lo, hv_hi⟩, (rankineHugoniot_threeShock_iff ⟨hs0, hs1⟩ hpL_pos hpR
    (abs_lt.mpr ⟨hv_lo, by linarith⟩) hv_hi.ne hp_lt).mpr
    ⟨by dsimp only [pL]; field_simp [hpR.ne', h9s.ne', h1s2.ne'], rfl, hs_lo, hs_hi, hpR, hp_lt⟩⟩

end RankineHugoniot

/-! ### 2. Self-Similar ODE `\eqref{GL_ODE_sys}`, Radial Reduction, and Shock Root -/

section SelfSimilarODE

/-- Denominator `3 (θ V - 1)² - (V - θ)²` of the self-similar ODE `\eqref{GL_ODE_sys}`. -/
noncomputable def selfSimilarDenom (θ V : ℝ) : ℝ := 3 * (θ * V - 1) ^ 2 - (V - θ) ^ 2
theorem selfSimilarDenom_def : selfSimilarDenom = fun θ V ↦ 3 * (θ * V - 1) ^ 2 - (V - θ) ^ 2 := rfl
@[simp, grind =] theorem selfSimilarDenom_apply (θ V : ℝ) :
    selfSimilarDenom θ V = 3 * (θ * V - 1) ^ 2 - (V - θ) ^ 2 := rfl

/-- Right-hand side for `V̇(θ)` in `\eqref{GL_ODE_sys}`. -/
noncomputable def selfSimilarOdeV (d : ℕ) (θ V : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (V * (V - θ) * (1 - V ^ 2)) / selfSimilarDenom θ V
theorem selfSimilarOdeV_def (d : ℕ) : selfSimilarOdeV d =
    fun θ V ↦ ((d : ℝ) - 1) * (V * (V - θ) * (1 - V ^ 2)) / selfSimilarDenom θ V := rfl
@[simp, grind =] theorem selfSimilarOdeV_apply (d : ℕ) (θ V : ℝ) : selfSimilarOdeV d θ V =
    ((d : ℝ) - 1) * (V * (V - θ) * (1 - V ^ 2)) / selfSimilarDenom θ V := rfl

/-- Right-hand side for `Ṗ(θ)` in `\eqref{GL_ODE_sys}`. -/
noncomputable def selfSimilarOdeP (d : ℕ) (θ V P : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (4 * P * V * (θ * V - 1)) / selfSimilarDenom θ V
theorem selfSimilarOdeP_def (d : ℕ) : selfSimilarOdeP d =
    fun θ V P ↦ ((d : ℝ) - 1) * (4 * P * V * (θ * V - 1)) / selfSimilarDenom θ V := rfl
@[simp, grind =] theorem selfSimilarOdeP_apply (d : ℕ) (θ V P : ℝ) : selfSimilarOdeP d θ V P =
    ((d : ℝ) - 1) * (4 * P * V * (θ * V - 1)) / selfSimilarDenom θ V := rfl

/-- Open domain `{z : (θ, V, P) | -1 < V ∧ V < 1 ∧ 0 < P ∧ 0 < selfSimilarDenom θ V}`. -/
def selfSimilarDomain : Set (Fin 3 → ℝ) :=
  {z | -1 < z 1 ∧ z 1 < 1 ∧ 0 < z 2 ∧ 0 < selfSimilarDenom (z 0) (z 1)}
theorem selfSimilarDomain_def : selfSimilarDomain =
    {z : Fin 3 → ℝ | -1 < z 1 ∧ z 1 < 1 ∧ 0 < z 2 ∧ 0 < selfSimilarDenom (z 0) (z 1)} := rfl
@[simp, grind =] theorem mem_selfSimilarDomain {z : Fin 3 → ℝ} :
    z ∈ selfSimilarDomain ↔ -1 < z 1 ∧ z 1 < 1 ∧ 0 < z 2 ∧ 0 < selfSimilarDenom (z 0) (z 1) :=
  Iff.rfl

/-- Autonomous vector field `(1, selfSimilarOdeV d θ V, selfSimilarOdeP d θ V P)` on `Fin 3 → ℝ`. -/
noncomputable def selfSimilarVecField (d : ℕ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1, selfSimilarOdeV d (z 0) (z 1), selfSimilarOdeP d (z 0) (z 1) (z 2)]
theorem selfSimilarVecField_def (d : ℕ) : selfSimilarVecField d =
    fun z ↦ ![1, selfSimilarOdeV d (z 0) (z 1), selfSimilarOdeP d (z 0) (z 1) (z 2)] := rfl
@[simp, grind =] theorem selfSimilarVecField_apply (d : ℕ) (z : Fin 3 → ℝ) :
    selfSimilarVecField d z =
      ![1, selfSimilarOdeV d (z 0) (z 1), selfSimilarOdeP d (z 0) (z 1) (z 2)] := rfl

/-- The phase-space domain `selfSimilarDomain` is open. -/
theorem isOpen_selfSimilarDomain : IsOpen selfSimilarDomain := by
  have h1 : IsOpen {z : Fin 3 → ℝ | -1 < z 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h2 : IsOpen {z : Fin 3 → ℝ | z 1 < 1} := isOpen_lt (continuous_apply 1) continuous_const
  have h3 : IsOpen {z : Fin 3 → ℝ | 0 < z 2} := isOpen_lt continuous_const (continuous_apply 2)
  have h4 : IsOpen {z : Fin 3 → ℝ | 0 < selfSimilarDenom (z 0) (z 1)} := by
    refine isOpen_lt continuous_const ?_; simp only [selfSimilarDenom_apply]; fun_prop
  have heq : selfSimilarDomain = {z : Fin 3 → ℝ | -1 < z 1} ∩ ({z : Fin 3 → ℝ | z 1 < 1} ∩
      ({z : Fin 3 → ℝ | 0 < z 2} ∩ {z : Fin 3 → ℝ | 0 < selfSimilarDenom (z 0) (z 1)})) := rfl
  rw [heq]; exact h1.inter (h2.inter (h3.inter h4))

/-- The autonomous vector field `selfSimilarVecField d` is `C¹` on `selfSimilarDomain`. -/
theorem contDiffOn_selfSimilarVecField (d : ℕ) :
    ContDiffOn ℝ 1 (selfSimilarVecField d) selfSimilarDomain := by
  rw [contDiffOn_pi]; intro i; fin_cases i
  · simpa [selfSimilarVecField_apply] using contDiffOn_const (c := (1 : ℝ))
  · have hnum : ContDiff ℝ 1
        (fun z : Fin 3 → ℝ ↦ ((d : ℝ) - 1) * (z 1 * (z 1 - z 0) * (1 - z 1 ^ 2))) := by fun_prop
    have hden : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ selfSimilarDenom (z 0) (z 1)) := by
      simp only [selfSimilarDenom_apply]; fun_prop
    simpa [selfSimilarVecField_apply, selfSimilarOdeV_apply] using
      hnum.contDiffOn.fun_div hden.contDiffOn (fun z hz ↦ (mem_selfSimilarDomain.mp hz).2.2.2.ne')
  · have hnum : ContDiff ℝ 1
        (fun z : Fin 3 → ℝ ↦ ((d : ℝ) - 1) * (4 * z 2 * z 1 * (z 0 * z 1 - 1))) := by fun_prop
    have hden : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ selfSimilarDenom (z 0) (z 1)) := by
      simp only [selfSimilarDenom_apply]; fun_prop
    simpa [selfSimilarVecField_apply, selfSimilarOdeP_apply] using
      hnum.contDiffOn.fun_div hden.contDiffOn (fun z hz ↦ (mem_selfSimilarDomain.mp hz).2.2.2.ne')

private lemma selfSimilar_radial_alg1 (d θ V₀ P₀ D : ℝ)
    (hD : D = 3 * (θ * V₀ - 1) ^ 2 - (V₀ - θ) ^ 2) (h1v2 : 1 - V₀ ^ 2 ≠ 0) (hD0 : D ≠ 0) :
    let V' := (d - 1) * (V₀ * (V₀ - θ) * (1 - V₀ ^ 2)) / D
    let P' := (d - 1) * (4 * P₀ * V₀ * (θ * V₀ - 1)) / D
    (P' * (3 + V₀ ^ 2) * (1 - V₀ ^ 2) + 8 * P₀ * V₀ * V') / (1 - V₀ ^ 2) ^ 2 +
      ((d - 1) * (4 * P₀ * V₀ / (1 - V₀ ^ 2)) -
        θ * (4 * P' * V₀ * (1 - V₀ ^ 2) + 4 * P₀ * (1 + V₀ ^ 2) * V') / (1 - V₀ ^ 2) ^ 2) = 0 := by
  intro V' P'; dsimp only [V', P']; field_simp [h1v2, hD0]; rw [hD]; ring

private lemma selfSimilar_radial_alg2 (d θ V₀ P₀ D : ℝ)
    (hD : D = 3 * (θ * V₀ - 1) ^ 2 - (V₀ - θ) ^ 2) (h1v2 : 1 - V₀ ^ 2 ≠ 0) (hD0 : D ≠ 0) :
    let V' := (d - 1) * (V₀ * (V₀ - θ) * (1 - V₀ ^ 2)) / D
    let P' := (d - 1) * (4 * P₀ * V₀ * (θ * V₀ - 1)) / D
    (4 * P' * V₀ * (1 - V₀ ^ 2) + 4 * P₀ * (1 + V₀ ^ 2) * V') / (1 - V₀ ^ 2) ^ 2 +
      ((d - 1) * (P₀ * (1 + 3 * V₀ ^ 2) / (1 - V₀ ^ 2)) -
        θ * (P' * (1 + 3 * V₀ ^ 2) * (1 - V₀ ^ 2) + 8 * P₀ * V₀ * V') / (1 - V₀ ^ 2) ^ 2) =
      (d - 1) / 2 * (P₀ * (3 + V₀ ^ 2) / (1 - V₀ ^ 2) - P₀ * (1 + 3 * V₀ ^ 2) / (1 - V₀ ^ 2)) := by
  intro V' P'; dsimp only [V', P']; field_simp [h1v2, hD0]; rw [hD]; ring

/-- Reduction of the radial PDE system `\eqref{radsys}` to the self-similar ODE
`\eqref{GL_ODE_sys}` along rays `θ = t / x` (`x > 0`, `2 ≤ d`). -/
theorem radial_selfSimilar_reduction {d : ℕ} (hd : 2 ≤ d) {V P : ℝ → ℝ}
    {t x : ℝ} (hx : 0 < x)
    (hV : HasDerivAt V (selfSimilarOdeV d (t / x) (V (t / x))) (t / x))
    (hP : HasDerivAt P (selfSimilarOdeP d (t / x) (V (t / x)) (P (t / x))) (t / x))
    (hv_abs : |V (t / x)| < 1) (hP_pos : 0 < P (t / x))
    (hden : selfSimilarDenom (t / x) (V (t / x)) ≠ 0) :
    let p : ℝ → ℝ → ℝ := fun τ ξ ↦ P (τ / ξ); let v : ℝ → ℝ → ℝ := fun τ ξ ↦ V (τ / ξ)
    let a : ℝ → ℝ → ℝ := fun τ ξ ↦ radEnergyPV (p τ ξ) (v τ ξ)
    let b : ℝ → ℝ → ℝ := fun τ ξ ↦ radMomPV (p τ ξ) (v τ ξ)
    let c : ℝ → ℝ → ℝ := fun τ ξ ↦ radMomFluxPV (p τ ξ) (v τ ξ)
    0 < a t x ∧ |b t x| < a t x ∧
      c t x = (5 / 3 : ℝ) * a t x - (2 / 3 : ℝ) * Real.sqrt (4 * a t x ^ 2 - 3 * b t x ^ 2) ∧
      deriv (fun τ ↦ x ^ (d - 1) * a τ x) t + deriv (fun ξ ↦ ξ ^ (d - 1) * b t ξ) x = 0 ∧
      deriv (fun τ ↦ x ^ (d - 1) * b τ x) t + deriv (fun ξ ↦ ξ ^ (d - 1) * c t ξ) x =
        ((d : ℝ) - 1) / 2 * x ^ (d - 2) * (a t x - c t x) := by
  intro p v a b c; let θ := t / x; let V₀ := V θ; let P₀ := P θ
  let V' := selfSimilarOdeV d θ V₀; let P' := selfSimilarOdeP d θ V₀ P₀
  have hP0_pos : 0 < P₀ := hP_pos; have hv_abs0 : |V₀| < 1 := hv_abs
  have h1v2 : 0 < 1 - V₀ ^ 2 := one_sub_sq_pos_of_abs_lt_one hv_abs0
  have ha_pos : 0 < a t x := by dsimp only [a, p, v]; rw [radEnergyPV_apply]; positivity
  have hba : |b t x| < a t x := by
    dsimp only [a, b, p, v]
    rw [radEnergyPV_apply, radMomPV_apply, abs_div, abs_of_pos h1v2,
      div_lt_div_iff_of_pos_right h1v2]
    rcases abs_lt.mp hv_abs0 with ⟨hv_l, hv_u⟩
    by_cases hv0 : 0 ≤ V₀
    · rw [abs_of_nonneg (by positivity)]
      linarith [mul_pos (mul_pos hP0_pos (by linarith : 0 < 1 - V₀)) (by linarith : 0 < 3 - V₀)]
    · rw [abs_of_nonpos (by
        linarith [mul_pos (by positivity : 0 < 4 * P₀) (by linarith : 0 < -V₀)])]
      linarith [mul_pos (mul_pos hP0_pos (by linarith : 0 < 1 + V₀)) (by linarith : 0 < 3 + V₀)]
  have hθ_t : HasDerivAt (fun τ ↦ τ / x) (1 / x) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' t).mul_const x⁻¹
  have hθ_x : HasDerivAt (fun ξ ↦ t / ξ) (-t / x ^ 2) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' x).inv hx.ne').const_mul t
  have hP_t : HasDerivAt (fun τ ↦ p τ x) (P' / x) t := (hP.comp t hθ_t).congr_deriv (by ring)
  have hV_t : HasDerivAt (fun τ ↦ v τ x) (V' / x) t := (hV.comp t hθ_t).congr_deriv (by ring)
  have hP_x : HasDerivAt (fun ξ ↦ p t ξ) (-θ * P' / x) x := by
    refine (hP.comp x hθ_x).congr_deriv ?_; dsimp only [θ]; field_simp [hx.ne']; ring
  have hV_x : HasDerivAt (fun ξ ↦ v t ξ) (-θ * V' / x) x := by
    refine (hV.comp x hθ_x).congr_deriv ?_; dsimp only [θ]; field_simp [hx.ne']; ring
  have h1v2_t : HasDerivAt (fun τ ↦ 1 - v τ x ^ 2) (-2 * V₀ * (V' / x)) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hV_t.fun_pow 2)).congr_deriv
      (by dsimp only [v, θ, V₀]; ring)
  have h1v2_x : HasDerivAt (fun ξ ↦ 1 - v t ξ ^ 2) (-2 * V₀ * (-θ * V' / x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hV_x.fun_pow 2)).congr_deriv
      (by dsimp only [v, θ, V₀]; ring)
  have ha_t : HasDerivAt (fun τ ↦ a τ x)
      ((P' * (3 + V₀ ^ 2) * (1 - V₀ ^ 2) + 8 * P₀ * V₀ * V') / (x * (1 - V₀ ^ 2) ^ 2)) t :=
    ((hP_t.fun_mul ((hasDerivAt_const t (3 : ℝ)).fun_add (hV_t.fun_pow 2))).fun_div h1v2_t
      h1v2.ne').congr_deriv (by dsimp only [p, v, θ, P₀, V₀]; field_simp [hx.ne', h1v2.ne']; ring)
  have hb_t : HasDerivAt (fun τ ↦ b τ x)
      ((4 * P' * V₀ * (1 - V₀ ^ 2) + 4 * P₀ * (1 + V₀ ^ 2) * V') / (x * (1 - V₀ ^ 2) ^ 2)) t :=
    (((hP_t.const_mul 4).fun_mul hV_t).fun_div h1v2_t h1v2.ne').congr_deriv
      (by dsimp only [p, v, θ, P₀, V₀]; field_simp [hx.ne', h1v2.ne']; ring)
  have hb_x : HasDerivAt (fun ξ ↦ b t ξ)
      (-θ * (4 * P' * V₀ * (1 - V₀ ^ 2) + 4 * P₀ * (1 + V₀ ^ 2) * V') /
        (x * (1 - V₀ ^ 2) ^ 2)) x :=
    (((hP_x.const_mul 4).fun_mul hV_x).fun_div h1v2_x h1v2.ne').congr_deriv
      (by dsimp only [p, v, θ, P₀, V₀]; field_simp [hx.ne', h1v2.ne']; ring)
  have hc_x : HasDerivAt (fun ξ ↦ c t ξ)
      (-θ * (P' * (1 + 3 * V₀ ^ 2) * (1 - V₀ ^ 2) + 8 * P₀ * V₀ * V') /
        (x * (1 - V₀ ^ 2) ^ 2)) x :=
    ((hP_x.fun_mul ((hasDerivAt_const x (1 : ℝ)).fun_add
      ((hV_x.fun_pow 2).const_mul 3))).fun_div h1v2_x h1v2.ne').congr_deriv
      (by dsimp only [p, v, θ, P₀, V₀]; field_simp [hx.ne', h1v2.ne']; ring)
  have hpow : HasDerivAt (fun ξ : ℝ ↦ ξ ^ (d - 1)) (((d - 1 : ℕ) : ℝ) * x ^ (d - 2)) x := by
    have := hasDerivAt_pow (d - 1) x; rwa [show d - 1 - 1 = d - 2 by omega] at this
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hx_pow_eq : x ^ (d - 1) = x * x ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
  have hx_cancel : ∀ A : ℝ,
      (x * x ^ (d - 2)) * (A / (x * (1 - V₀ ^ 2) ^ 2)) = x ^ (d - 2) * (A / (1 - V₀ ^ 2) ^ 2) :=
    fun A ↦ by field_simp [hx.ne']
  refine ⟨ha_pos, hba, radMomFluxPV_eq_five_thirds_sub hP0_pos hv_abs0, ?_, ?_⟩
  · rw [(ha_t.const_mul (x ^ (d - 1))).deriv, (hpow.fun_mul hb_x).deriv, hd_cast, hx_pow_eq,
      hx_cancel, hx_cancel]
    have halg := selfSimilar_radial_alg1 (d : ℝ) θ V₀ P₀ (selfSimilarDenom θ V₀)
      (selfSimilarDenom_apply θ V₀) h1v2.ne' hden
    dsimp only [V', P', selfSimilarOdeV_apply, selfSimilarOdeP_apply, b, p, v, θ, V₀, P₀] at halg ⊢
    rw [radMomPV_apply]; linear_combination x ^ (d - 2) * halg
  · rw [(hb_t.const_mul (x ^ (d - 1))).deriv, (hpow.fun_mul hc_x).deriv, hd_cast, hx_pow_eq,
      hx_cancel, hx_cancel]
    have halg := selfSimilar_radial_alg2 (d : ℝ) θ V₀ P₀ (selfSimilarDenom θ V₀)
      (selfSimilarDenom_apply θ V₀) h1v2.ne' hden
    dsimp only [V', P', selfSimilarOdeV_apply, selfSimilarOdeP_apply, a, c, p, v, θ, V₀, P₀]
      at halg ⊢
    rw [radEnergyPV_apply, radMomFluxPV_apply]; linear_combination x ^ (d - 2) * halg

end SelfSimilarODE

end Papers.arxiv_2508_21427
