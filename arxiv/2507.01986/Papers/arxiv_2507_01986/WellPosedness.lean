module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Balitactac, C. Rodriguez, "Inclined flow
   of a second-gradient incompressible fluid with pressure-dependent viscosity",
   arXiv:2507.01986 (v1), https://arxiv.org/abs/2507.01986v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01986.Defs

import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Well-Posedness of the Second-Gradient Pressure-Dependent Viscosity Inclined Flow BVP

Energy uniqueness for the homogeneous second-order Neumann problem, existence and uniqueness of the
dimensionless shear rate `f = u'` via nonautonomous linear propagator fundamental solutions and
variation of parameters, existence and uniqueness of the dimensionless velocity `u` on `[0, 1]`,
stationarity at zero incline angle `\alpha = 0`, and well-posedness of the dimensional BVP on
`[0, h]`.

## Main declarations

* Homogeneous Neumann BVP energy identity & triviality: `hom_neumann_energy_identity`,
  `hom_neumann_eq_zero`.
* Dimensionless shear-rate and velocity well-posedness: `existsUnique_nondimShearRateSol`,
  `isNondimVelocitySol_integral`, `isNondimVelocitySol_iff_integral`,
  `existsUnique_nondimVelocitySol`, `continuous_nondimPressure`, `existsUnique_nondimInclinedFlow`.
* Stationarity at zero slope: `nondimVelocity_eq_zero_of_sin_eq_zero`,
  `nondimVelocity_eq_zero_of_alpha_zero`.
* Dimensional BVP well-posedness: `isDimVelocitySol_iff_nondim`, `existsUnique_dimVelocitySol`,
  `continuous_secondGradPressure`, `existsUnique_dimInclinedFlow`.

## Source correspondence

`main.tex` (`arXiv:2507.01986v1`):
- `\label{eq:homeq}` (Section 2): `hom_neumann_energy_identity`, `hom_neumann_eq_zero`.
- `\label{eq:nondvelocitypressuredep2}` (Section 2): `existsUnique_nondimShearRateSol`.
- `\label{eq:nondvelocitypressuredep}` (Section 2): `isNondimVelocitySol_integral`,
  `isNondimVelocitySol_iff_integral`, `existsUnique_nondimVelocitySol`,
  `existsUnique_nondimInclinedFlow`.
- Section 3 (limiting case `\alpha = 0`): `nondimVelocity_eq_zero_of_sin_eq_zero`,
  `nondimVelocity_eq_zero_of_alpha_zero`.
- `\label{eq:velocitypressuredep}` (Section 2): `isDimVelocitySol_iff_nondim`,
  `existsUnique_dimVelocitySol`, `existsUnique_dimInclinedFlow`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_01986

/-! ### 1. Calculus and Scaling Helpers -/

private lemma contDiffAt_deriv_of_succ {n : ℕ} {y : ℝ → ℝ} {t : ℝ}
    (hy : ContDiffAt ℝ (n + 1 : ℕ) y t) : ContDiffAt ℝ n (deriv y) t := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hy
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp t hf'
    ).congr_of_eventuallyEq (eventually_of_mem hu fun τ hτ ↦ (hff' τ hτ).hasDerivAt.deriv)

private lemma contDiffAt_succ_of_hasDerivAt {n : ℕ} {v v' : ℝ → ℝ} {t : ℝ}
    (hv : ∀ᶠ τ in 𝓝 t, HasDerivAt v (v' τ) τ) (hv' : ContDiffAt ℝ n v' t) :
    ContDiffAt ℝ (n + 1 : ℕ) v t := by
  rcases eventually_iff_exists_mem.mp hv with ⟨u, hu, hvu⟩
  exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun τ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v' τ),
      ⟨u, hu, fun τ hτ ↦ (hvu τ hτ).hasFDerivAt⟩,
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt).comp t hv'⟩

private lemma hasDerivAt_deriv_of_contDiffAt_two {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiffAt_deriv_of_succ (n := 1) hy).differentiableAt (by decide)).hasDerivAt
private lemma contDiffAt_comp_const_mul {n : ℕ} {g : ℝ → ℝ} {c a x : ℝ}
    (hg : ContDiffAt ℝ n g (a * x)) : ContDiffAt ℝ n (fun t ↦ c * g (a * t)) x :=
  contDiffAt_const.mul (hg.comp x ((contDiff_id.const_smul a).contDiffAt))
private lemma iteratedDeriv_comp_const_mul_at : ∀ {n : ℕ} {g : ℝ → ℝ} {a x : ℝ},
    ContDiffAt ℝ n g (a * x) →
    iteratedDeriv n (fun t ↦ g (a * t)) x = a ^ n * iteratedDeriv n g (a * x)
  | 0, g, a, x, _ => by simp
  | n + 1, g, a, x, hg => by
    have hderiv : deriv (fun t ↦ g (a * t)) =ᶠ[𝓝 x] fun t ↦ a * deriv g (a * t) := by
      have hev : ∀ᶠ τ in 𝓝 (a * x), ContDiffAt ℝ (n + 1 : ℕ) g τ := hg.eventually (by simp)
      have hcont : ContinuousAt (fun t ↦ a * t) x :=
        (continuous_const.mul continuous_id).continuousAt
      filter_upwards [hcont.preimage_mem_nhds hev] with t ht
      have ht' : ContDiffAt ℝ (n + 1 : ℕ) g (a * t) := ht
      have h1 : HasDerivAt g (deriv g (a * t)) (a * t) :=
        (ht'.differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun s ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
      simpa [Function.comp_def, mul_comm] using (h1.comp t h2).deriv
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul_at (contDiffAt_deriv_of_succ hg), iteratedDeriv_succ', pow_succ']
    ring
private lemma iteratedDeriv_const_mul_comp_const_mul {n : ℕ} {g : ℝ → ℝ} {c a x : ℝ}
    (hg : ContDiffAt ℝ n g (a * x)) :
    iteratedDeriv n (fun t ↦ c * g (a * t)) x = c * a ^ n * iteratedDeriv n g (a * x) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul_at hg, mul_assoc]
private lemma exists_Ioo_contDiffAt {k : ℕ} {f : ℝ → ℝ}
    (hf : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ k f σ) :
    ∃ δ > 0, ∀ τ ∈ Set.Ioo (-δ) (1 + δ), ContDiffAt ℝ k f τ := by
  have hopen : IsOpen {τ : ℝ | ContDiffAt ℝ k f τ} :=
    isOpen_iff_mem_nhds.mpr fun τ hτ ↦ hτ.eventually (by simp)
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hopen hf
  refine ⟨δ, hδ, fun τ hτ ↦ hsub (Metric.mem_thickening_iff.mpr ?_)⟩
  rcases lt_or_ge τ 0 with hlt | hge
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩,
      by rw [Real.dist_eq, sub_zero, abs_of_neg hlt]; linarith [hτ.1]⟩
  · rcases le_or_gt τ 1 with hle | hgt
    · exact ⟨τ, ⟨hge, hle⟩, by simp [hδ]⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩,
        by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; linarith [hτ.2]⟩

private lemma uIcc_subset_Ioo_of_mem {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ ∈ Set.Ioo (-δ) (1 + δ)) :
    Set.uIcc 0 σ ⊆ Set.Ioo (-δ) (1 + δ) := by
  intro s hs
  rw [Set.mem_uIcc] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

private lemma intervalIntegral_eq_sub_of_contDiffAt {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ s ∈ Set.uIcc a b, ContDiffAt ℝ 1 u s) :
    ∫ s in a..b, deriv u s = u b - u a := by
  have hcont : ContinuousOn (deriv u) (Set.uIcc a b) :=
    fun s hs ↦ (contDiffAt_deriv_of_succ (n := 0) (hu s hs)).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ ((hu s hs).differentiableAt (by decide)).hasDerivAt) hcont.intervalIntegrable

/-! ### 2. Homogeneous Neumann Energy Identity and Triviality -/

private lemma continuousOn_energyIntegrand {pi g : ℝ → ℝ}
    (hpi : ContinuousOn pi (Set.Icc (0 : ℝ) 1)) (lam γ : ℝ)
    (hg : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g σ) :
    ContinuousOn
      (fun σ ↦ lam ^ 2 * (deriv g σ) ^ 2 + Real.exp (γ * pi σ) * (g σ) ^ 2)
      (Set.Icc (0 : ℝ) 1) := by
  have hgc : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun σ hσ ↦ (hg σ hσ).continuousAt.continuousWithinAt
  have hdgc : ContinuousOn (deriv g) (Set.Icc (0 : ℝ) 1) :=
    fun σ hσ ↦ (contDiffAt_deriv_of_succ (n := 1) (hg σ hσ)).continuousAt.continuousWithinAt
  exact (continuousOn_const.mul (hdgc.pow 2)).add
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hpi)).mul (hgc.pow 2))

/-- Energy identity for the homogeneous second-order Neumann problem
`-\lambda^2 g''(\sigma) + \exp(\gamma\pi(\sigma)) g(\sigma) = 0`, `g'(0) = g'(1) = 0`:
`\int_0^1 (\lambda^2 [g'(\sigma)]^2 + \exp(\gamma\pi(\sigma)) [g(\sigma)]^2)\,d\sigma = 0`. -/
theorem hom_neumann_energy_identity {pi g : ℝ → ℝ}
    (hpi : ContinuousOn pi (Set.Icc (0 : ℝ) 1)) (lam γ : ℝ)
    (hg : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g σ)
    (heq : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      -(lam ^ 2 * iteratedDeriv 2 g σ) + Real.exp (γ * pi σ) * g σ = 0)
    (hd0 : deriv g 0 = 0) (hd1 : deriv g 1 = 0) :
    ∫ σ in (0 : ℝ)..1,
      (lam ^ 2 * (deriv g σ) ^ 2 + Real.exp (γ * pi σ) * (g σ) ^ 2) = 0 := by
  have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ -(lam ^ 2 * g τ * deriv g τ))
        (-(lam ^ 2 * (deriv g σ) ^ 2 + Real.exp (γ * pi σ) * (g σ) ^ 2)) σ := by
    intro σ hσ; rw [Set.uIcc_of_le zero_le_one] at hσ
    have hprod := ((((hg σ hσ).differentiableAt (by decide)).hasDerivAt.const_mul (lam ^ 2)).mul
      (hasDerivAt_deriv_of_contDiffAt_two (hg σ hσ))).neg
    have h1 : lam ^ 2 * iteratedDeriv 2 g σ = Real.exp (γ * pi σ) * g σ := by linarith [heq σ hσ]
    refine hprod.congr_deriv ?_
    calc -((lam ^ 2 * deriv g σ) * deriv g σ + (lam ^ 2 * g σ) * iteratedDeriv 2 g σ)
        = -(lam ^ 2 * (deriv g σ) ^ 2 + g σ * (lam ^ 2 * iteratedDeriv 2 g σ)) := by ring
      _ = -(lam ^ 2 * (deriv g σ) ^ 2 + Real.exp (γ * pi σ) * (g σ) ^ 2) := by rw [h1]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_energyIntegrand hpi lam γ hg).neg.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_neg] at hftc
  simp only [hd0, hd1, mul_zero, neg_zero, sub_self] at hftc
  linarith

/-- Uniqueness (triviality) for the homogeneous second-order Neumann problem: any `C^2` solution
`g` of `-\lambda^2 g''(\sigma) + \exp(\gamma\pi(\sigma)) g(\sigma) = 0` with `g'(0) = g'(1) = 0`
vanishes identically on `[0, 1]`. -/
theorem hom_neumann_eq_zero {pi g : ℝ → ℝ}
    (hpi : ContinuousOn pi (Set.Icc (0 : ℝ) 1)) (lam γ : ℝ)
    (hg : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g σ)
    (heq : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      -(lam ^ 2 * iteratedDeriv 2 g σ) + Real.exp (γ * pi σ) * g σ = 0)
    (hd0 : deriv g 0 = 0) (hd1 : deriv g 1 = 0) :
    ∀ σ ∈ Set.Icc (0 : ℝ) 1, g σ = 0 := by
  intro σ hσ; by_contra hne
  have hpos_pt : 0 < lam ^ 2 * (deriv g σ) ^ 2 + Real.exp (γ * pi σ) * (g σ) ^ 2 := by
    have h1 : 0 ≤ lam ^ 2 * (deriv g σ) ^ 2 := by positivity
    have h2 : 0 < Real.exp (γ * pi σ) * (g σ) ^ 2 := by positivity
    linarith
  have hint_pos := intervalIntegral.integral_pos zero_lt_one
    (continuousOn_energyIntegrand hpi lam γ hg) (fun x _ ↦ by positivity) ⟨σ, hσ, hpos_pt⟩
  linarith [hom_neumann_energy_identity hpi lam γ hg heq hd0 hd1]

/-! ### 3. Variation of Parameters and Well-Posedness for the Shear Rate `f = u'` -/

private noncomputable def shearRateOp (lam γ : ℝ) (pi : ℝ → ℝ) (σ : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ) +
    (Real.exp (γ * pi σ) / lam ^ 2) •
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

private lemma shearRateOp_apply (lam γ : ℝ) (pi : ℝ → ℝ) (σ : ℝ) (x : ℝ × ℝ) :
    shearRateOp lam γ pi σ x = (x.2, (Real.exp (γ * pi σ) / lam ^ 2) * x.1) := by
  ext <;> simp [shearRateOp]

private lemma continuous_shearRateOp (lam γ : ℝ) {pi : ℝ → ℝ} (hpi : Continuous pi) :
    Continuous (shearRateOp lam γ pi) :=
  continuous_const.add
    (((Real.continuous_exp.comp (continuous_const.mul hpi)).div_const _).smul continuous_const)

private noncomputable def homShearRateSol (lam γ : ℝ) (pi : ℝ → ℝ) (x₀ : ℝ × ℝ) (σ : ℝ) : ℝ :=
  (Dynamics.linearODEEvol (shearRateOp lam γ pi) σ 0 x₀).1

private lemma homShearRateSol_properties {lam : ℝ} (hlam : lam ≠ 0) (γ : ℝ) {pi : ℝ → ℝ}
    (hpi : Continuous pi) (x₀ : ℝ × ℝ) :
    let y := homShearRateSol lam γ pi x₀
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ lam ^ 2) 0 (fun σ ↦ -Real.exp (γ * pi σ))
      0 Set.univ y ∧
    y 0 = x₀.1 ∧ deriv y 0 = x₀.2 ∧
    (∀ σ : ℝ, HasDerivAt y (deriv y σ) σ) ∧
    (∀ σ : ℝ, HasDerivAt (deriv y) ((Real.exp (γ * pi σ) / lam ^ 2) * y σ) σ) := by
  intro y
  have hT := Dynamics.isLinearODEEvol_linearODEEvol (continuous_shearRateOp lam γ hpi)
  set vec : ℝ → ℝ × ℝ := fun σ ↦ Dynamics.linearODEEvol (shearRateOp lam γ pi) σ 0 x₀
  have hvec_deriv : ∀ σ : ℝ, HasDerivAt vec (shearRateOp lam γ pi σ (vec σ)) σ := fun σ ↦ by
    simpa only [vec, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hT.hasDerivAt_fst σ 0).clm_apply (hasDerivAt_const σ x₀)
  have hy_deriv : ∀ σ : ℝ, HasDerivAt y (vec σ).2 σ := fun σ ↦ by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hvec_deriv σ)
    rw [shearRateOp_apply] at h; exact h
  have hz_deriv : ∀ σ : ℝ, HasDerivAt (fun τ ↦ (vec τ).2)
      ((Real.exp (γ * pi σ) / lam ^ 2) * y σ) σ := fun σ ↦ by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hvec_deriv σ)
    rw [shearRateOp_apply] at h; exact h
  have hdy_eq : deriv y = fun σ ↦ (vec σ).2 := funext fun σ ↦ (hy_deriv σ).deriv
  have hdy_deriv : ∀ σ : ℝ, HasDerivAt (deriv y) ((Real.exp (γ * pi σ) / lam ^ 2) * y σ) σ := by
    rw [hdy_eq]; exact hz_deriv
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun σ ↦ (hy_deriv σ).continuousAt
  have hq_cont : Continuous (fun σ ↦ (Real.exp (γ * pi σ) / lam ^ 2) * y σ) :=
    ((Real.continuous_exp.comp (continuous_const.mul hpi)).div_const _).mul hy_cont
  have hdy_c1 : ∀ σ : ℝ, ContDiffAt ℝ 1 (deriv y) σ := fun σ ↦
    contDiffAt_succ_of_hasDerivAt (Eventually.of_forall hdy_deriv)
      (contDiff_zero.mpr hq_cont).contDiffAt
  have hy_c2 : ∀ σ : ℝ, ContDiffAt ℝ 2 y σ := fun σ ↦
    contDiffAt_succ_of_hasDerivAt
      (Eventually.of_forall fun τ ↦ by rw [hdy_eq]; exact hy_deriv τ) (hdy_c1 σ)
  refine ⟨⟨fun σ _ ↦ hy_c2 σ, fun σ _ ↦ ?_⟩,
    by simp [y, homShearRateSol, Dynamics.linearODEEvol_def],
    by simp [hdy_eq, vec, Dynamics.linearODEEvol_def],
    fun σ ↦ by rw [hdy_eq]; exact hy_deriv σ, hdy_deriv⟩
  simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, zero_mul, add_zero]
  have hd2 : iteratedDeriv 2 y σ = (Real.exp (γ * pi σ) / lam ^ 2) * y σ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hdy_deriv σ).deriv
  rw [hd2]; field_simp [hlam]; ring

private lemma homShearRateSol_wronskian {lam : ℝ} (hlam : lam ≠ 0) (γ : ℝ) {pi : ℝ → ℝ}
    (hpi : Continuous pi) (σ : ℝ) :
    TauCeti.scalarWronskian (homShearRateSol lam γ pi (1, 0))
      (deriv (homShearRateSol lam γ pi (1, 0)))
      (homShearRateSol lam γ pi (0, 1))
      (deriv (homShearRateSol lam γ pi (0, 1))) σ = 1 := by
  obtain ⟨_, hy1_0, hdy1_0, hy1_d, hdy1_d⟩ := homShearRateSol_properties hlam γ hpi (1, 0)
  obtain ⟨_, hy2_0, hdy2_0, hy2_d, hdy2_d⟩ := homShearRateSol_properties hlam γ hpi (0, 1)
  rw [TauCeti.scalarWronskian_eq_of_hasDerivAt hy2_d hdy2_d hy1_d hdy1_d σ 0,
    TauCeti.scalarWronskian_apply, hy1_0, hdy1_0, hy2_0, hdy2_0]
  ring

/-- Existence and uniqueness on `[0, 1]` of the dimensionless shear-rate boundary value problem
`\lambda^2 f''(\sigma) - \exp(\gamma\pi(\sigma)) f(\sigma) = -(1 - \sigma)\sin\alpha`,
`f'(0) = f'(1) = 0` for any `\lambda \ne 0` and continuous `\pi`. -/
theorem existsUnique_nondimShearRateSol {lam : ℝ} (hlam : lam ≠ 0) (γ α : ℝ)
    {pi : ℝ → ℝ} (hpi : Continuous pi) :
    (∃ f, IsNondimShearRateSol lam γ α pi f) ∧
      ∀ f₁ f₂, IsNondimShearRateSol lam γ α pi f₁ → IsNondimShearRateSol lam γ α pi f₂ →
        ∀ σ ∈ Set.Icc (0 : ℝ) 1, f₁ σ = f₂ σ := by
  constructor
  · set y₁ := homShearRateSol lam γ pi (1, 0)
    set y₂ := homShearRateSol lam γ pi (0, 1)
    obtain ⟨hsol₁, hy₁_0, hdy₁_0, hy₁_d, _⟩ := homShearRateSol_properties hlam γ hpi (1, 0)
    obtain ⟨hsol₂, hy₂_0, hdy₂_0, hy₂_d, _⟩ := homShearRateSol_properties hlam γ hpi (0, 1)
    have hW : ∀ σ : ℝ, TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) σ = 1 :=
      homShearRateSol_wronskian hlam γ hpi
    let f₂ : ℝ → ℝ := fun _ ↦ lam ^ 2
    let rhs : ℝ → ℝ := fun s ↦ -(1 - s) * Real.sin α
    let v₁' := ODE.variationParamDeriv₁ f₂ rhs y₁ y₂
    let v₂' := ODE.variationParamDeriv₂ f₂ rhs y₁ y₂
    let v₁ : ℝ → ℝ := fun σ ↦ ∫ s in (0 : ℝ)..σ, v₁' s
    let v₂ : ℝ → ℝ := fun σ ↦ ∫ s in (0 : ℝ)..σ, v₂' s
    have hy₁_c : Continuous y₁ := continuous_iff_continuousAt.mpr fun σ ↦ (hy₁_d σ).continuousAt
    have hy₂_c : Continuous y₂ := continuous_iff_continuousAt.mpr fun σ ↦ (hy₂_d σ).continuousAt
    have hrhs_c : Continuous rhs := ((continuous_const.sub continuous_id).neg).mul continuous_const
    have hv₁'_c : Continuous v₁' := by
      have heq : v₁' = fun s ↦ -y₂ s * (rhs s / lam ^ 2) := by
        ext s; rw [show v₁' s = ODE.variationParamDeriv₁ f₂ rhs y₁ y₂ s from rfl,
          ODE.variationParamDeriv₁_def]; dsimp only [f₂]; rw [hW s, div_one]
      rw [heq]; exact (hy₂_c.neg).mul (hrhs_c.div_const _)
    have hv₂'_c : Continuous v₂' := by
      have heq : v₂' = fun s ↦ y₁ s * (rhs s / lam ^ 2) := by
        ext s; rw [show v₂' s = ODE.variationParamDeriv₂ f₂ rhs y₁ y₂ s from rfl,
          ODE.variationParamDeriv₂_def]; dsimp only [f₂]; rw [hW s, div_one]
      rw [heq]; exact hy₁_c.mul (hrhs_c.div_const _)
    have hv₁_d : ∀ σ : ℝ, HasDerivAt v₁ (v₁' σ) σ := fun σ ↦
      intervalIntegral.integral_hasDerivAt_right (hv₁'_c.intervalIntegrable 0 σ)
        (hv₁'_c.stronglyMeasurableAtFilter _ _) hv₁'_c.continuousAt
    have hv₂_d : ∀ σ : ℝ, HasDerivAt v₂ (v₂' σ) σ := fun σ ↦
      intervalIntegral.integral_hasDerivAt_right (hv₂'_c.intervalIntegrable 0 σ)
        (hv₂'_c.stronglyMeasurableAtFilter _ _) hv₂'_c.continuousAt
    let fp : ℝ → ℝ := fun σ ↦ v₁ σ * y₁ σ + v₂ σ * y₂ σ
    have hfp_sol : ODE.IsSecondOrderLinearSolOn f₂ 0 (fun σ ↦ -Real.exp (γ * pi σ))
        rhs Set.univ fp :=
      ODE.isSecondOrderLinearSolOn_variationOfParameters_cramer isOpen_univ hsol₁ hsol₂
        (fun _ _ ↦ pow_ne_zero 2 hlam) (fun σ _ ↦ by rw [hW σ]; exact one_ne_zero)
        continuousOn_const hrhs_c.continuousOn (fun σ _ ↦ hv₁_d σ) (fun σ _ ↦ hv₂_d σ)
    have hdfp_0 : deriv fp 0 = 0 := by
      have hd0 := ((hv₁_d 0).fun_mul (hy₁_d 0)).fun_add ((hv₂_d 0).fun_mul (hy₂_d 0))
      rw [hd0.deriv, show v₁ 0 = 0 from intervalIntegral.integral_same,
        show v₂ 0 = 0 from intervalIntegral.integral_same, zero_mul, add_zero, zero_mul, add_zero]
      exact ODE.variationParamDeriv_orthogonality f₂ rhs y₁ y₂ 0
    have hdy₁_1 : deriv y₁ 1 ≠ 0 := by
      intro hzero
      have hhom : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
          -(lam ^ 2 * iteratedDeriv 2 y₁ σ) + Real.exp (γ * pi σ) * y₁ σ = 0 := by
        intro σ _; have hode := hsol₁.2 σ (Set.mem_univ σ)
        simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, zero_mul, add_zero] at hode
        linarith
      have hy₁_zero := hom_neumann_eq_zero hpi.continuousOn lam γ
        (fun σ _ ↦ hsol₁.1 σ (Set.mem_univ σ)) hhom hdy₁_0 hzero 0 ⟨le_rfl, zero_le_one⟩
      linarith
    let c : ℝ := deriv fp 1 / deriv y₁ 1
    refine ⟨fun σ ↦ fp σ - c * y₁ σ, ?_⟩
    rw [isNondimShearRateSol_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [ODE.isSecondOrderLinearSolOn_iff_nthOrder] at hfp_sol hsol₁ ⊢
      have hsub := (hfp_sol.mono (Set.subset_univ (Set.Icc 0 1))).sub
        ((hsol₁.mono (Set.subset_univ (Set.Icc 0 1))).smul c)
      convert hsub using 1; ext σ; simp [rhs]
    · change deriv (fp - c • y₁) 0 = 0
      rw [deriv_sub ((hfp_sol.1 0 (Set.mem_univ 0)).differentiableAt (by decide))
        (((hsol₁.1 0 (Set.mem_univ 0)).differentiableAt (by decide)).const_smul c),
        deriv_const_smul c ((hsol₁.1 0 (Set.mem_univ 0)).differentiableAt (by decide)),
        hdfp_0, hdy₁_0]; simp
    · change deriv (fp - c • y₁) 1 = 0
      rw [deriv_sub ((hfp_sol.1 1 (Set.mem_univ 1)).differentiableAt (by decide))
        (((hsol₁.1 1 (Set.mem_univ 1)).differentiableAt (by decide)).const_smul c),
        deriv_const_smul c ((hsol₁.1 1 (Set.mem_univ 1)).differentiableAt (by decide)),
        smul_eq_mul]
      dsimp only [c]; field_simp [hdy₁_1]; ring
  · intro f₁ f₂ hf₁ hf₂
    rw [isNondimShearRateSol_iff, ODE.isSecondOrderLinearSolOn_iff] at hf₁ hf₂
    have hg_c2 : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (f₁ - f₂) σ :=
      fun σ hσ ↦ (hf₁.1.1 σ hσ).sub (hf₂.1.1 σ hσ)
    have hg_ode : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        -(lam ^ 2 * iteratedDeriv 2 (f₁ - f₂) σ) + Real.exp (γ * pi σ) * (f₁ - f₂) σ = 0 := by
      intro σ hσ; have h1 := hf₁.1.2 σ hσ; have h2 := hf₂.1.2 σ hσ
      simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, zero_mul, add_zero] at h1 h2
      rw [Pi.sub_apply, iteratedDeriv_sub (hf₁.1.1 σ hσ) (hf₂.1.1 σ hσ)]; linarith
    have hgd0 : deriv (f₁ - f₂) 0 = 0 := by
      rw [deriv_sub ((hf₁.1.1 0 ⟨le_rfl, zero_le_one⟩).differentiableAt (by decide))
        ((hf₂.1.1 0 ⟨le_rfl, zero_le_one⟩).differentiableAt (by decide)),
        hf₁.2.1, hf₂.2.1, sub_self]
    have hgd1 : deriv (f₁ - f₂) 1 = 0 := by
      rw [deriv_sub ((hf₁.1.1 1 ⟨zero_le_one, le_rfl⟩).differentiableAt (by decide))
        ((hf₂.1.1 1 ⟨zero_le_one, le_rfl⟩).differentiableAt (by decide)),
        hf₁.2.2, hf₂.2.2, sub_self]
    intro σ hσ
    exact sub_eq_zero.mp (hom_neumann_eq_zero hpi.continuousOn lam γ hg_c2 hg_ode hgd0 hgd1 σ hσ)

/-! ### 4. Dimensionless Velocity Well-Posedness and Stationarity at `\alpha = 0` -/

/-- Integrating a shear-rate BVP solution `f` from `0` yields a dimensionless velocity BVP
solution `u(\sigma) = \int_0^\sigma f(s)\,ds` on `[0, 1]`. -/
theorem isNondimVelocitySol_integral {lam γ α : ℝ} {pi f : ℝ → ℝ}
    (hf : IsNondimShearRateSol lam γ α pi f) :
    IsNondimVelocitySol lam γ α pi (fun σ ↦ ∫ s in (0 : ℝ)..σ, f s) := by
  rw [isNondimShearRateSol_iff, ODE.isSecondOrderLinearSolOn_iff] at hf
  rw [isNondimVelocitySol_iff]
  obtain ⟨δ, hδ, hfc2⟩ := exists_Ioo_contDiffAt hf.1.1
  have hcont : ContinuousOn f (Set.Ioo (-δ) (1 + δ)) :=
    fun s hs ↦ (hfc2 s hs).continuousAt.continuousWithinAt
  have hderiv : ∀ τ ∈ Set.Ioo (-δ) (1 + δ),
      HasDerivAt (fun σ ↦ ∫ s in (0 : ℝ)..σ, f s) (f τ) τ := fun τ hτ ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono (uIcc_subset_Ioo_of_mem hδ hτ)).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo τ hτ) (hfc2 τ hτ).continuousAt
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-δ) (1 + δ) := fun σ hσ ↦
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hdu_eq : ∀ σ ∈ Set.Icc (0 : ℝ) 1, deriv (fun τ ↦ ∫ s in (0 : ℝ)..τ, f s) =ᶠ[𝓝 σ] f := by
    intro σ hσ; filter_upwards [isOpen_Ioo.mem_nhds (hsub hσ)] with τ hτ; exact (hderiv τ hτ).deriv
  refine ⟨fun σ hσ ↦ contDiffAt_succ_of_hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hsub hσ)) fun τ hτ ↦ hderiv τ hτ)
      (hf.1.1 σ hσ),
    fun σ hσ ↦ ?_, intervalIntegral.integral_same, ?_, ?_⟩
  · have h1 := hf.1.2 σ hσ
    simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, zero_mul, add_zero] at h1
    rw [(hdu_eq σ hσ).eq_of_nhds, iteratedDeriv_succ', (hdu_eq σ hσ).iteratedDeriv_eq]; linarith
  · rw [iteratedDeriv_succ, iteratedDeriv_one, (hdu_eq 0 ⟨le_rfl, zero_le_one⟩).deriv_eq]
    exact hf.2.1
  · rw [iteratedDeriv_succ, iteratedDeriv_one, (hdu_eq 1 ⟨zero_le_one, le_rfl⟩).deriv_eq]
    exact hf.2.2

/-- Forward bridge from a dimensionless velocity solution `u` to its shear rate `f = u'` and
integral representation `u(\sigma) = \int_0^\sigma u'(s)\,ds` on `[0, 1]`. -/
theorem IsNondimVelocitySol.isNondimShearRateSol_deriv {lam γ α : ℝ} {pi u : ℝ → ℝ}
    (hu : IsNondimVelocitySol lam γ α pi u) :
    IsNondimShearRateSol lam γ α pi (deriv u) ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, u σ = ∫ s in (0 : ℝ)..σ, deriv u s := by
  rw [isNondimVelocitySol_iff] at hu
  rw [isNondimShearRateSol_iff, ODE.isSecondOrderLinearSolOn_iff]
  refine ⟨⟨⟨fun σ hσ ↦ contDiffAt_deriv_of_succ (n := 2) (hu.1 σ hσ), fun σ hσ ↦ ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, zero_mul, add_zero]
    rw [← iteratedDeriv_succ' (n := 2)]; linarith [hu.2.1 σ hσ]
  · rw [← iteratedDeriv_one (f := deriv u), ← iteratedDeriv_succ' (n := 1)]; exact hu.2.2.2.1
  · rw [← iteratedDeriv_one (f := deriv u), ← iteratedDeriv_succ' (n := 1)]; exact hu.2.2.2.2
  · intro σ hσ
    have hsub : Set.uIcc 0 σ ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hσ.1]; exact Set.Icc_subset_Icc_right hσ.2
    linarith [intervalIntegral_eq_sub_of_contDiffAt fun s hs ↦ (hu.1 s (hsub hs)).of_le (by decide),
      hu.2.2.1]

/-- Equivalence between dimensionless velocity solutions `u` on `[0, 1]` and antiderivatives of
dimensionless shear-rate solutions `f` on a neighborhood of `[0, 1]`. -/
theorem isNondimVelocitySol_iff_integral {lam γ α : ℝ} {pi u : ℝ → ℝ} :
    IsNondimVelocitySol lam γ α pi u ↔
      ∃ f, IsNondimShearRateSol lam γ α pi f ∧
        u =ᶠ[𝓝ˢ (Set.Icc (0 : ℝ) 1)] fun σ ↦ ∫ s in (0 : ℝ)..σ, f s := by
  constructor
  · intro hu
    obtain ⟨hf, _⟩ := hu.isNondimShearRateSol_deriv
    rw [isNondimVelocitySol_iff] at hu
    obtain ⟨δ, hδ, hIoo_sub⟩ := exists_Ioo_contDiffAt hu.1
    refine ⟨deriv u, hf, Filter.eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhdsSet.mpr (show Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-δ) (1 + δ) from
        fun σ hσ ↦ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)) ?_⟩
    intro σ hσ
    linarith [intervalIntegral_eq_sub_of_contDiffAt
      fun s hs ↦ (hIoo_sub s (uIcc_subset_Ioo_of_mem hδ hσ hs)).of_le (by decide), hu.2.2.1]
  · rintro ⟨f, hf, heq⟩
    have hint_sol := isNondimVelocitySol_integral hf
    rw [isNondimVelocitySol_iff] at hint_sol ⊢
    have h0 : u 0 = ∫ s in (0 : ℝ)..0, f s := heq.self_of_nhdsSet ⟨le_rfl, zero_le_one⟩
    refine ⟨fun σ hσ ↦ (hint_sol.1 σ hσ).congr_of_eventuallyEq
        (heq.filter_mono (nhds_le_nhdsSet hσ)),
      fun σ hσ ↦ ?_, by linarith [hint_sol.2.2.1],
      by rw [(heq.filter_mono (nhds_le_nhdsSet ⟨le_rfl, zero_le_one⟩)).iteratedDeriv_eq]
         exact hint_sol.2.2.2.1,
      by rw [(heq.filter_mono (nhds_le_nhdsSet ⟨zero_le_one, le_rfl⟩)).iteratedDeriv_eq]
         exact hint_sol.2.2.2.2⟩
    have hnhds := heq.filter_mono (nhds_le_nhdsSet hσ)
    rw [hnhds.deriv_eq, hnhds.iteratedDeriv_eq]; exact hint_sol.2.1 σ hσ

/-- Existence and uniqueness on `[0, 1]` of the dimensionless velocity boundary value problem
`\lambda^2 u'''(\sigma) - \exp(\gamma\pi(\sigma)) u'(\sigma) = -(1 - \sigma)\sin\alpha`,
`u(0) = 0`, `u''(0) = u''(1) = 0` for any `\lambda \ne 0` and continuous `\pi`. -/
theorem existsUnique_nondimVelocitySol {lam : ℝ} (hlam : lam ≠ 0) (γ α : ℝ)
    {pi : ℝ → ℝ} (hpi : Continuous pi) :
    (∃ u, IsNondimVelocitySol lam γ α pi u) ∧
      ∀ u₁ u₂, IsNondimVelocitySol lam γ α pi u₁ → IsNondimVelocitySol lam γ α pi u₂ →
        ∀ σ ∈ Set.Icc (0 : ℝ) 1, u₁ σ = u₂ σ := by
  obtain ⟨⟨f, hf⟩, huniq⟩ := existsUnique_nondimShearRateSol hlam γ α hpi
  refine ⟨⟨fun σ ↦ ∫ s in (0 : ℝ)..σ, f s, isNondimVelocitySol_integral hf⟩, ?_⟩
  intro u₁ u₂ hu₁ hu₂ σ hσ
  obtain ⟨hf₁, heq₁⟩ := hu₁.isNondimShearRateSol_deriv
  obtain ⟨hf₂, heq₂⟩ := hu₂.isNondimShearRateSol_deriv
  rw [heq₁ σ hσ, heq₂ σ hσ]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hσ.1] at hs; exact huniq _ _ hf₁ hf₂ s (Set.Icc_subset_Icc_right hσ.2 hs)

private lemma continuous_expLinProfile (A B C s D F G : ℝ) :
    Continuous (fun t : ℝ ↦ A * (B * Real.exp (t / s) + C * Real.exp (-t / s)) + D + (F - t) * G) :=
  ((continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
    (continuous_id.div_const _))).add (continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.neg.div_const _))))).add continuous_const).add
    ((continuous_const.sub continuous_id).mul continuous_const)

/-- Continuity of the dimensionless second-gradient pressure profile `\pi(\sigma)` on `ℝ`. -/
theorem continuous_nondimPressure (lam α π₁ : ℝ) :
    Continuous (nondimPressure lam α π₁) := by
  rw [show nondimPressure lam α π₁ = fun σ ↦ _ from funext fun σ ↦ nondimPressure_def lam α π₁ σ]
  exact continuous_expLinProfile _ _ _ _ _ _ _

/-- Existence and uniqueness on `[0, 1]` of the coupled dimensionless second-gradient inclined
flow velocity boundary value problem (`\pi` given by `nondimPressure`) for `\lambda \ne 0`. -/
theorem existsUnique_nondimInclinedFlow {lam : ℝ} (hlam : lam ≠ 0) (γ α π₁ : ℝ) :
    (∃ u, IsNondimVelocitySol lam γ α (nondimPressure lam α π₁) u) ∧
      ∀ u₁ u₂, IsNondimVelocitySol lam γ α (nondimPressure lam α π₁) u₁ →
        IsNondimVelocitySol lam γ α (nondimPressure lam α π₁) u₂ →
        ∀ σ ∈ Set.Icc (0 : ℝ) 1, u₁ σ = u₂ σ :=
  existsUnique_nondimVelocitySol hlam γ α (continuous_nondimPressure lam α π₁)

/-- Stationarity on a horizontal plane (`\sin\alpha = 0`): any dimensionless velocity solution
vanishes identically on `[0, 1]`. -/
theorem nondimVelocity_eq_zero_of_sin_eq_zero {lam γ α : ℝ} (hsin : Real.sin α = 0)
    {pi u : ℝ → ℝ} (hpi : ContinuousOn pi (Set.Icc (0 : ℝ) 1))
    (hu : IsNondimVelocitySol lam γ α pi u) :
    ∀ σ ∈ Set.Icc (0 : ℝ) 1, u σ = 0 := by
  obtain ⟨hf, heq⟩ := hu.isNondimShearRateSol_deriv
  rw [isNondimShearRateSol_iff, ODE.isSecondOrderLinearSolOn_iff] at hf
  have hhom : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      -(lam ^ 2 * iteratedDeriv 2 (deriv u) σ) + Real.exp (γ * pi σ) * deriv u σ = 0 := by
    intro σ hσ; have hode := hf.1.2 σ hσ
    simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, zero_mul, add_zero, hsin,
      mul_zero] at hode
    linarith
  have hdu_zero := hom_neumann_eq_zero hpi lam γ hf.1.1 hhom hf.2.1 hf.2.2
  intro σ hσ
  rw [heq σ hσ, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
    intervalIntegral.integral_zero]
  rw [Set.uIcc_of_le hσ.1] at hs; exact hdu_zero s (Set.Icc_subset_Icc_right hσ.2 hs)

/-- Stationarity at zero incline angle `\alpha = 0`: any dimensionless velocity solution vanishes
identically on `[0, 1]`. -/
theorem nondimVelocity_eq_zero_of_alpha_zero {lam γ : ℝ}
    {pi u : ℝ → ℝ} (hpi : ContinuousOn pi (Set.Icc (0 : ℝ) 1))
    (hu : IsNondimVelocitySol lam γ 0 pi u) :
    ∀ σ ∈ Set.Icc (0 : ℝ) 1, u σ = 0 :=
  nondimVelocity_eq_zero_of_sin_eq_zero Real.sin_zero hpi hu

/-! ### 5. Dimensional Velocity Well-Posedness on `[0, h]` -/

/-- Rescaling equivalence between the dimensional velocity BVP on `[0, h]` and the dimensionless
velocity BVP on `[0, 1]` under `v(y) = (\rho g h^2 / \mu_0) u(y / h)`. -/
theorem isDimVelocitySol_iff_nondim {μ₀ β ℓ ρ g α h : ℝ}
    (hμ₀ : μ₀ ≠ 0) (hρ : ρ ≠ 0) (hg : g ≠ 0) (hh : 0 < h) (p v : ℝ → ℝ) :
    IsDimVelocitySol μ₀ β ℓ ρ g α h p v ↔
      IsNondimVelocitySol (ℓ / h) (β * ρ * g * h) α
        (fun σ ↦ p (h * σ) / (ρ * g * h))
        (fun σ ↦ (μ₀ / (ρ * g * h ^ 2)) * v (h * σ)) := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hrgh : ρ * g * h ≠ 0 := mul_ne_zero (mul_ne_zero hρ hg) hh_ne
  rw [isDimVelocitySol_iff, isNondimVelocitySol_iff]
  constructor
  · rintro ⟨hvc3, hv_ode, hv0, hdv0, hdvh⟩
    have hmap : ∀ σ ∈ Set.Icc (0 : ℝ) 1, h * σ ∈ Set.Icc (0 : ℝ) h := fun σ hσ ↦
      ⟨mul_nonneg hh.le hσ.1, by simpa using mul_le_mul_of_nonneg_left hσ.2 hh.le⟩
    refine ⟨fun σ hσ ↦ contDiffAt_comp_const_mul (hvc3 (h * σ) (hmap σ hσ)), fun σ hσ ↦ ?_,
      by simp [hv0], ?_, ?_⟩
    · have hc3 := hvc3 (h * σ) (hmap σ hσ)
      have hd1 : deriv (fun t ↦ (μ₀ / (ρ * g * h ^ 2)) * v (h * t)) σ =
          (μ₀ / (ρ * g * h ^ 2)) * h ^ 1 * deriv v (h * σ) := by
        simpa only [iteratedDeriv_one] using
          iteratedDeriv_const_mul_comp_const_mul (n := 1) (c := μ₀ / (ρ * g * h ^ 2))
            (hc3.of_le (by decide))
      rw [hd1, iteratedDeriv_const_mul_comp_const_mul hc3]
      have hode := hv_ode (h * σ) (hmap σ hσ); rw [barusViscosity_def] at hode
      rw [show (β * ρ * g * h) * (p (h * σ) / (ρ * g * h)) = β * p (h * σ) by field_simp [hrgh]]
      calc (ℓ / h) ^ 2 * (μ₀ / (ρ * g * h ^ 2) * h ^ 3 * iteratedDeriv 3 v (h * σ)) -
            Real.exp (β * p (h * σ)) * (μ₀ / (ρ * g * h ^ 2) * h ^ 1 * deriv v (h * σ))
          = (μ₀ * ℓ ^ 2 * iteratedDeriv 3 v (h * σ) -
              μ₀ * Real.exp (β * p (h * σ)) * deriv v (h * σ)) / (ρ * g * h) := by
            field_simp [hμ₀, hρ, hg, hh_ne]
        _ = -(1 - σ) * Real.sin α := by rw [hode]; field_simp [hrgh]
    · have hc2 : ContDiffAt ℝ 2 v (h * 0) := by
        simpa using (hvc3 0 ⟨le_rfl, hh.le⟩).of_le (by decide)
      rw [iteratedDeriv_const_mul_comp_const_mul hc2, mul_zero, hdv0, mul_zero]
    · have hc2 : ContDiffAt ℝ 2 v (h * 1) := by
        simpa using (hvc3 h ⟨hh.le, le_rfl⟩).of_le (by decide)
      rw [iteratedDeriv_const_mul_comp_const_mul hc2, mul_one, hdvh, mul_zero]
  · set u : ℝ → ℝ := fun σ ↦ (μ₀ / (ρ * g * h ^ 2)) * v (h * σ)
    rintro ⟨huc3, hu_ode, hu0, hdu0, hdu1⟩
    have hv_alt : v = fun y ↦ (ρ * g * h ^ 2 / μ₀) * u (h⁻¹ * y) := by
      ext y; dsimp only [u]; rw [mul_inv_cancel_left₀ hh_ne]; field_simp [hμ₀, hrgh]
    have hmap : ∀ y ∈ Set.Icc (0 : ℝ) h, h⁻¹ * y ∈ Set.Icc (0 : ℝ) 1 := fun y hy ↦
      ⟨mul_nonneg (inv_nonneg.mpr hh.le) hy.1, by rw [inv_mul_le_iff₀ hh, mul_one]; exact hy.2⟩
    rw [hv_alt]
    refine ⟨fun y hy ↦ contDiffAt_comp_const_mul (huc3 (h⁻¹ * y) (hmap y hy)), fun y hy ↦ ?_,
      ?_, ?_, ?_⟩
    · have hc3 := huc3 (h⁻¹ * y) (hmap y hy)
      have hd1 : deriv (fun t ↦ (ρ * g * h ^ 2 / μ₀) * u (h⁻¹ * t)) y =
          (ρ * g * h ^ 2 / μ₀) * (h⁻¹) ^ 1 * deriv u (h⁻¹ * y) := by
        simpa only [iteratedDeriv_one] using
          iteratedDeriv_const_mul_comp_const_mul (n := 1) (c := ρ * g * h ^ 2 / μ₀)
            (hc3.of_le (by decide))
      rw [hd1, iteratedDeriv_const_mul_comp_const_mul hc3, barusViscosity_def]
      have hode := hu_ode (h⁻¹ * y) (hmap y hy)
      rw [show (β * ρ * g * h) * (p (h * (h⁻¹ * y)) / (ρ * g * h)) = β * p y by
        rw [mul_inv_cancel_left₀ hh_ne]; field_simp [hrgh]] at hode
      calc μ₀ * ℓ ^ 2 * (ρ * g * h ^ 2 / μ₀ * (h⁻¹) ^ 3 * iteratedDeriv 3 u (h⁻¹ * y)) -
            μ₀ * Real.exp (β * p y) * (ρ * g * h ^ 2 / μ₀ * (h⁻¹) ^ 1 * deriv u (h⁻¹ * y))
          = (ρ * g * h) * ((ℓ / h) ^ 2 * iteratedDeriv 3 u (h⁻¹ * y) -
              Real.exp (β * p y) * deriv u (h⁻¹ * y)) := by field_simp [hμ₀, hρ, hg, hh_ne]
        _ = -(ρ * g * (h - y) * Real.sin α) := by rw [hode]; field_simp [hh_ne]
    · change (ρ * g * h ^ 2 / μ₀) * u (h⁻¹ * 0) = 0
      have hu0' : u 0 = 0 := hu0; rw [mul_zero, hu0', mul_zero]
    · have hc2 : ContDiffAt ℝ 2 u (h⁻¹ * 0) := by
        simpa using (huc3 0 ⟨le_rfl, zero_le_one⟩).of_le (by decide)
      rw [iteratedDeriv_const_mul_comp_const_mul hc2, mul_zero, hdu0, mul_zero]
    · have h1 : h⁻¹ * h = 1 := inv_mul_cancel₀ hh_ne
      have hc2 : ContDiffAt ℝ 2 u (h⁻¹ * h) := by
        rw [h1]; exact (huc3 1 ⟨zero_le_one, le_rfl⟩).of_le (by decide)
      rw [iteratedDeriv_const_mul_comp_const_mul hc2, h1, hdu1, mul_zero]

/-- Existence and uniqueness on `[0, h]` of the dimensional velocity boundary value problem
`\mu_0 \ell^2 v'''(y) - \hat{\mu}(p(y)) v'(y) = -\rho g(h - y)\sin\alpha`,
`v(0) = 0`, `v''(0) = v''(h) = 0` for `0 < \mu_0`, `\ell \ne 0`, `0 < \rho`, `0 < g`, `0 < h`,
and continuous `p`. -/
theorem existsUnique_dimVelocitySol {μ₀ β ℓ ρ g α h : ℝ} (hμ₀ : 0 < μ₀) (hℓ : ℓ ≠ 0)
    (hρ : 0 < ρ) (hg : 0 < g) (hh : 0 < h) {p : ℝ → ℝ} (hp : Continuous p) :
    (∃ v, IsDimVelocitySol μ₀ β ℓ ρ g α h p v) ∧
      ∀ v₁ v₂, IsDimVelocitySol μ₀ β ℓ ρ g α h p v₁ → IsDimVelocitySol μ₀ β ℓ ρ g α h p v₂ →
        ∀ y ∈ Set.Icc (0 : ℝ) h, v₁ y = v₂ y := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hpi : Continuous (fun σ ↦ p (h * σ) / (ρ * g * h)) :=
    (hp.comp (continuous_const.mul continuous_id)).div_const _
  obtain ⟨⟨u, hu⟩, huniq⟩ :=
    existsUnique_nondimVelocitySol (div_ne_zero hℓ hh_ne) (β * ρ * g * h) α hpi
  constructor
  · refine ⟨fun y ↦ (ρ * g * h ^ 2 / μ₀) * u (y / h), ?_⟩
    rw [isDimVelocitySol_iff_nondim hμ₀.ne' hρ.ne' hg.ne' hh]
    have hu_eq : (fun σ ↦ (μ₀ / (ρ * g * h ^ 2)) * ((ρ * g * h ^ 2 / μ₀) * u (h * σ / h))) = u := by
      ext σ; rw [mul_div_cancel_left₀ σ hh_ne]; field_simp [hμ₀.ne', hρ.ne', hg.ne', hh_ne]
    rwa [hu_eq]
  · intro v₁ v₂ hv₁ hv₂ y hy
    rw [isDimVelocitySol_iff_nondim hμ₀.ne' hρ.ne' hg.ne' hh] at hv₁ hv₂
    have heq := huniq _ _ hv₁ hv₂ (y / h) ⟨div_nonneg hy.1 hh.le, (div_le_one hh).mpr hy.2⟩
    rw [mul_div_cancel₀ y hh_ne] at heq
    exact mul_left_cancel₀
      (div_ne_zero hμ₀.ne' (mul_ne_zero (mul_ne_zero hρ.ne' hg.ne') (pow_ne_zero 2 hh_ne))) heq

/-- Continuity of the dimensional second-gradient pressure profile `p(y)` on `ℝ`. -/
theorem continuous_secondGradPressure (ℓ ρ g α p₁ h : ℝ) :
    Continuous (secondGradPressure ℓ ρ g α p₁ h) := by
  rw [show secondGradPressure ℓ ρ g α p₁ h = fun y ↦
      (ℓ * ρ * g * Real.cos α) / (2 * Real.sinh (h / ℓ)) *
          ((1 - Real.exp (-h / ℓ)) * Real.exp (y / ℓ) +
            (1 - Real.exp (h / ℓ)) * Real.exp (-y / ℓ)) +
        p₁ + (h - y) * (ρ * g * Real.cos α) by ext y; rw [secondGradPressure_def]; ring]
  exact continuous_expLinProfile _ _ _ _ _ _ _

/-- Existence and uniqueness on `[0, h]` of the coupled dimensional second-gradient inclined flow
velocity boundary value problem (`p` given by `secondGradPressure`). -/
theorem existsUnique_dimInclinedFlow {μ₀ β ℓ ρ g α p₁ h : ℝ} (hμ₀ : 0 < μ₀) (hℓ : ℓ ≠ 0)
    (hρ : 0 < ρ) (hg : 0 < g) (hh : 0 < h) :
    (∃ v, IsDimVelocitySol μ₀ β ℓ ρ g α h (secondGradPressure ℓ ρ g α p₁ h) v) ∧
      ∀ v₁ v₂, IsDimVelocitySol μ₀ β ℓ ρ g α h (secondGradPressure ℓ ρ g α p₁ h) v₁ →
        IsDimVelocitySol μ₀ β ℓ ρ g α h (secondGradPressure ℓ ρ g α p₁ h) v₂ →
        ∀ y ∈ Set.Icc (0 : ℝ) h, v₁ y = v₂ y :=
  existsUnique_dimVelocitySol hμ₀ hℓ hρ hg hh (continuous_secondGradPressure ℓ ρ g α p₁ h)

end Papers.arxiv_2507_01986
