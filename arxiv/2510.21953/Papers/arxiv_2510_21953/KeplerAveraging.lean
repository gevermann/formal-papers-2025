module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián P. Bustamante, Alessandra Celletti,
   Christoph Lhotka, "The dynamics of the spin-spin problem in Celestial Mechanics",
   arXiv:2510.21953, https://arxiv.org/abs/2510.21953, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108548. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2510_21953.EllipsoidPair
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce

/-!
# Keplerian Spin-Spin Model, Appendix A Period Averages, and Dissipative Tidal Equations

Formalization of Section 3.2 (`\label{sec:Kepler}`, `\eqref{orbital_eqs_kep}`, `\eqref{HK}`),
Section 4 (`\label{sub:dissipative}`, `\eqref{diss}`, `\eqref{dissave}`, `\eqref{gm}`), Appendix
A, and the Section 7.2 pericenter Poincaré section condition (lines 841–844) of
Adrián P. Bustamante, Alessandra Celletti, and Christoph Lhotka, *The dynamics of the spin-spin
problem in Celestial Mechanics* (`CNSNS_2024.tex`,
`arXiv:2510.21953`).

## Main declarations

- **Keplerian orbit bridge (`TauCeti.centralForceHamiltonian`)**:
  - `Papers.arxiv_2510_21953.keplerAngularMomentum`: orbital angular momentum
    $p_f(a, e) = \mu a^2 \sqrt{1 - e^2}$.
  - `Papers.arxiv_2510_21953.keplerConicRadius`: polar conic radius
    $r(f) = a (1 - e^2) / (1 + e \cos f)$ and equality with `‖r₂ t - r₁ t‖` under
    `IsBarycentricKeplerOrbit`.
  - `Papers.arxiv_2510_21953.keplerOrbitalPotential`: two-body Kepler potential
    $V_0(r) = -G M_1 M_2 / r = -\mu G (M_1 + M_2) / r$.
  - `Papers.arxiv_2510_21953.norm_rungeLenz_and_conic_of_planar_elliptic`,
    `Papers.arxiv_2510_21953.norm_rungeLenz_and_conic_unitMass_of_planar_elliptic`: planar
    elliptic
    bridge to `TauCeti.centralForceHamiltonian`, `TauCeti.rungeLenz`, and
    `TauCeti.norm_fst_mul_add_norm_rungeLenz_mul_cos_angle`, plus an elliptic pericenter witness.
- **Keplerian Hamiltonian, equations of motion, and pericenter section**:
  - `Papers.arxiv_2510_21953.keplerSpinHamiltonian`: time-dependent rotational Hamiltonian
    $H_K(p_1, p_2, \theta_1, \theta_2, t)$ (`\eqref{HK}`).
  - `Papers.arxiv_2510_21953.IsKeplerianSpinSpinSolution`: coupled orbital-rotational ODEs
    `\eqref{orbital_eqs_kep}` with conservation of $p_f$ and orbital energy, instantiated on
    `patroclusMenoetius`.
  - `Papers.arxiv_2510_21953.IsPericenterCrossing`,
    `Papers.arxiv_2510_21953.pericenter_section_iff`,
    `Papers.arxiv_2510_21953.pericenter_crossing_from_below`: Section 7.2 characterization of
    $r \sin f = 0$ crossing from below as $f(t) \in 2\pi\mathbb{Z}$.
- **Appendix A period averages & Section 4 dissipative tidal equations**:
  - `Papers.arxiv_2510_21953.integral_one_add_mul_cos_pow_four`,
    `Papers.arxiv_2510_21953.integral_one_add_mul_cos_pow_six`: exact trigonometric period
    averages.
  - `Papers.arxiv_2510_21953.keplerMeanToTrueFactor`,
    `Papers.arxiv_2510_21953.keplerTrueAnomalyDeriv`,
    `Papers.arxiv_2510_21953.integral_kepler_radius_inv_pow_six`,
    `Papers.arxiv_2510_21953.integral_kepler_radius_inv_pow_six_mul_meanMotion`: Keplerian
    change-of-variables period integrals.
  - `Papers.arxiv_2510_21953.avgGamma`, `Papers.arxiv_2510_21953.avgMu`,
    `Papers.arxiv_2510_21953.avgMu_equal`,
    `Papers.arxiv_2510_21953.avgGamma_ne_of_mul_ne`,
    `Papers.arxiv_2510_21953.avgGamma_mul_avgMu_eq`:
    averaged tidal damping and drift constants `\eqref{gm}`.
  - `Papers.arxiv_2510_21953.macDonaldTorque`, `Papers.arxiv_2510_21953.averagedTidalTorque`,
    `Papers.arxiv_2510_21953.averagedTidalTorque_eq_kepler_average`,
    `Papers.arxiv_2510_21953.IsDissipativeKeplerianSpinSpin`,
    `Papers.arxiv_2510_21953.IsAveragedDissipativeSpinSpin`,
    `Papers.arxiv_2510_21953.dissave_body2_erratum_witness`: MacDonald tidal torque
    `\eqref{diss}`, its
    exact Keplerian period average, and a discrepancy witness for the printed body-2 RHS in
    `\eqref{dissave}` (line 388).

## Source correspondence

Corresponds to `CNSNS_2024.tex` (`arXiv:2510.21953`):
- Section 3.2 (`\label{sec:Kepler}`, lines 330–365): `\eqref{orbital_eqs_kep}`,
  $p_f(a, e) = \mu a^2 \sqrt{1 - e^2}$, and `\eqref{HK}`.
- Section 4 (`\label{sub:dissipative}`, lines 368–399) and Section 5 (`\eqref{eqall}`, lines
  404–405): `\eqref{diss}`, `\eqref{dissave}`, and `\eqref{gm}`.
- Section 7.2 (`\label{sec:72}`, lines 841–844): pericenter Poincaré section condition
  $r \sin(f) = 0$ crossing from below.
- Appendix A (`\label{app:gm}`, lines 916–950): Keplerian averages for $\bar\gamma_j$ and
  $\bar\mu_j$.

## Formalization Notes

In `CNSNS_2024.tex` (`arXiv:2510.21953`), `\eqref{dissave}` (line
388) prints the averaged dissipative torque on the secondary body $\mathcal{E}_2$ as
$-\bar\gamma_2 (\dot\theta_1 - \bar\mu_2)$, writing $\dot\theta_1$ in place of $\dot\theta_2$.
The unaveraged equation `\eqref{diss}` (line 374) has
$-\delta_2 C_2 (a / r(t))^6 (\dot\theta_2 - \dot f(t))$, whose period average is
$-\bar\gamma_2 (\dot\theta_2 - \bar\mu_2)$ (as written later in lines 405 and 424). Both
`dissave_body2_rhs_ne_averaged_torque` and `dissave_body2_erratum_witness` verify that the
printed line-388 expression differs from the averaged body-2 torque whenever $\bar\gamma_2 \neq 0$
and $\dot\theta_1 \neq \dot\theta_2$.
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_21953

/-! ### 1. Keplerian Orbit Geometry and `TauCeti.centralForceHamiltonian` Bridge -/

/-- Keplerian orbital angular momentum $p_f(a, e) = \mu a^2 \sqrt{1 - e^2}$ in normalized units
(`CNSNS_2024.tex`, line 349). -/
def keplerAngularMomentum (P : BinaryEllipsoids) (a e : ℝ) : ℝ :=
  P.reducedMass * a ^ 2 * Real.sqrt (1 - e ^ 2)

/-- Definitional expansion of `keplerAngularMomentum`. -/
theorem keplerAngularMomentum_def (P : BinaryEllipsoids) (a e : ℝ) :
    keplerAngularMomentum P a e = P.reducedMass * a ^ 2 * Real.sqrt (1 - e ^ 2) := rfl

/-- Strict positivity of `keplerAngularMomentum` for `0 < a` and `0 ≤ e < 1`. -/
theorem keplerAngularMomentum_pos (P : BinaryEllipsoids) {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e)
    (he1 : e < 1) : 0 < keplerAngularMomentum P a e := by
  rw [keplerAngularMomentum_def]
  exact mul_pos (mul_pos P.reducedMass_pos (sq_pos_of_pos ha)) (Real.sqrt_pos.mpr (by nlinarith))

/-- Polar conic equation $r(f) = \frac{a (1 - e^2)}{1 + e \cos f}$ (`CNSNS_2024.tex`, line 921).
-/
def keplerConicRadius (a e f : ℝ) : ℝ := a * (1 - e ^ 2) / (1 + e * Real.cos f)

/-- Definitional expansion of `keplerConicRadius`. -/
theorem keplerConicRadius_def (a e f : ℝ) :
    keplerConicRadius a e f = a * (1 - e ^ 2) / (1 + e * Real.cos f) := rfl

/-- Strict positivity of `1 + e * Real.cos f` for `0 ≤ e < 1`. -/
theorem one_add_mul_cos_pos {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (f : ℝ) :
    0 < 1 + e * Real.cos f := by
  have hcos : -1 ≤ Real.cos f := Real.neg_one_le_cos f
  nlinarith

/-- Strict positivity of `keplerConicRadius` for `0 < a` and `0 ≤ e < 1`. -/
theorem keplerConicRadius_pos {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (f : ℝ) :
    0 < keplerConicRadius a e f := by
  rw [keplerConicRadius_def]
  exact div_pos (mul_pos ha (by nlinarith)) (one_add_mul_cos_pos he0 he1 f)

/-- Polar conic product identity $r(f) (1 + e \cos f) = a (1 - e^2)$ for `0 ≤ e < 1`. -/
theorem keplerConicRadius_mul_one_add_cos (a : ℝ) {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (f : ℝ) :
    keplerConicRadius a e f * (1 + e * Real.cos f) = a * (1 - e ^ 2) := by
  rw [keplerConicRadius_def, div_mul_cancel₀ _ (one_add_mul_cos_pos he0 he1 f).ne']

/-- Inverse radius ratio $a / r(f) = (1 + e \cos f) / (1 - e^2)$ for `a ≠ 0` and `0 ≤ e < 1`. -/
theorem div_keplerConicRadius_eq {a e : ℝ} (ha : a ≠ 0) (he0 : 0 ≤ e) (he1 : e < 1) (f : ℝ) :
    a / keplerConicRadius a e f = (1 + e * Real.cos f) / (1 - e ^ 2) := by
  rw [keplerConicRadius_def]
  have h1e : 1 - e ^ 2 ≠ 0 := by nlinarith
  field_simp [ha, h1e]

/-- Under Assumption C (`IsBarycentricKeplerOrbit`), `‖r₂ t - r₁ t‖ = keplerConicRadius a e (f t)`.
-/
theorem norm_rel_eq_keplerConicRadius_of_isBarycentricKeplerOrbit {P : BinaryEllipsoids}
    {nOrb : EuclideanSpace ℝ (Fin 3)} {a e : ℝ} {r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f : ℝ → ℝ} (hC : IsBarycentricKeplerOrbit P nOrb a e r₁ r₂ f) (t : ℝ) :
    ‖r₂ t - r₁ t‖ = keplerConicRadius a e (f t) := by
  rcases (isBarycentricKeplerOrbit_iff P nOrb a e r₁ r₂ f).mp hC with
    ⟨_, he0, he1, _, _, _, _, _, hconic⟩
  rw [keplerConicRadius_def]
  exact eq_div_of_mul_eq (one_add_mul_cos_pos he0 he1 (f t)).ne' (hconic t)

/-- Two-body Keplerian potential $V_0(r) = -G M_1 M_2 / r$ (`CNSNS_2024.tex`, line 307). -/
def keplerOrbitalPotential (P : BinaryEllipsoids) (a r : ℝ) : ℝ :=
  -(P.gravConst a * P.M₁ * P.M₂) / r

/-- Definitional expansion of `keplerOrbitalPotential`. -/
theorem keplerOrbitalPotential_def (P : BinaryEllipsoids) (a r : ℝ) :
    keplerOrbitalPotential P a r = -(P.gravConst a * P.M₁ * P.M₂) / r := rfl

/-- Normalized equivalent forms of `keplerOrbitalPotential`:
$V_0(r) = -\mu G (M_1 + M_2) / r = -\mu a^3 / r$. -/
theorem keplerOrbitalPotential_eq (P : BinaryEllipsoids) (a r : ℝ) :
    keplerOrbitalPotential P a r = -(P.reducedMass * (P.gravConst a * (P.M₁ + P.M₂))) / r ∧
      keplerOrbitalPotential P a r = -(P.reducedMass * a ^ 3) / r := by
  rw [keplerOrbitalPotential_def, P.reducedMass_def, P.M₁_add_M₂, P.gravConst_eq]
  exact ⟨by ring_nf, by ring_nf⟩

/-- Radial derivative $\partial_r V_0(r) = G M_1 M_2 / r^2$ for `r ≠ 0`, reusing
`TauCeti.hasDerivAt_kepler_potential`. -/
theorem hasDerivAt_keplerOrbitalPotential (P : BinaryEllipsoids) (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (keplerOrbitalPotential P a) (P.gravConst a * P.M₁ * P.M₂ / r ^ 2) r := by
  have h : keplerOrbitalPotential P a = fun s ↦ -(P.gravConst a * P.M₁ * P.M₂) / s := rfl
  rw [h]
  exact TauCeti.hasDerivAt_kepler_potential (P.gravConst a * P.M₁ * P.M₂) hr

private lemma grav_coupling_eq (P : BinaryEllipsoids) (a : ℝ) :
    P.gravConst a * P.M₁ * P.M₂ = P.reducedMass * (P.gravConst a * (P.M₁ + P.M₂)) ∧
      P.gravConst a * P.M₁ * P.M₂ = P.reducedMass * a ^ 3 := by
  rw [P.reducedMass_def, P.M₁_add_M₂, P.gravConst_eq]
  exact ⟨by ring, by ring⟩

/-- **Planar elliptic bridge to `TauCeti.centralForceHamiltonian` and `TauCeti.rungeLenz`**:
for a planar elliptic state `(q, p)` of `P : BinaryEllipsoids` (`q ≠ 0`, `a > 0`, `0 ≤ e < 1`)
with reduced-mass Kepler energy $H = -G M_1 M_2 / (2 a)$ and angular momentum
$L = \mu a^2 \sqrt{1 - e^2}$, the Runge–Lenz vector has length $\mu (G M_1 M_2) e$ and satisfies
the conic equation $\|q\| (1 + e \cos \varphi) = a (1 - e^2)$. -/
theorem norm_rungeLenz_and_conic_of_planar_elliptic
    (P : BinaryEllipsoids) {a e : ℝ} {q p : EuclideanSpace ℝ (Fin 2)}
    (hq : q ≠ 0) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hH : TauCeti.centralForceHamiltonian P.reducedMass
        (fun r ↦ -(P.gravConst a * P.M₁ * P.M₂) / r) (q, p) =
      -(P.gravConst a * P.M₁ * P.M₂) / (2 * a))
    (hL : TauCeti.angularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) (q, p) = keplerAngularMomentum P a e) :
    let κ := P.gravConst a * P.M₁ * P.M₂
    let A := TauCeti.rungeLenz P.reducedMass κ (q, p)
    ‖A‖ = P.reducedMass * κ * e ∧
      ‖q‖ * (1 + e * Real.cos (InnerProductGeometry.angle A q)) = a * (1 - e ^ 2) ∧
      ‖q‖ = keplerConicRadius a e (InnerProductGeometry.angle A q) := by
  intro κ A
  have hm : 0 < P.reducedMass := P.reducedMass_pos
  have hκ' : P.gravConst a * P.M₁ * P.M₂ = P.reducedMass * a ^ 3 := (grav_coupling_eq P a).2
  have hκ_pos : 0 < κ := by dsimp [κ]; rw [hκ']; positivity
  have hℓ_sq : ‖q‖ ^ 2 * ‖p‖ ^ 2 - ⟪q, p⟫_ℝ ^ 2 = (P.reducedMass * a ^ 2) ^ 2 * (1 - e ^ 2) := by
    rw [← TauCeti.sq_angularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ) (q, p),
      hL, keplerAngularMomentum_def, mul_pow, Real.sq_sqrt (by nlinarith)]
  have hℓ_ne : ‖q‖ ^ 2 * ‖p‖ ^ 2 - ⟪q, p⟫_ℝ ^ 2 ≠ 0 := by
    have : 0 < 1 - e ^ 2 := by nlinarith
    rw [hℓ_sq]; positivity
  have hA_sq : ‖A‖ ^ 2 = (P.reducedMass * κ * e) ^ 2 := by
    dsimp [A, κ]
    rw [TauCeti.norm_rungeLenz_sq hm.ne' (P.gravConst a * P.M₁ * P.M₂) hq, hH, hℓ_sq, hκ']
    field_simp [ha.ne']; ring
  have hA_norm : ‖A‖ = P.reducedMass * κ * e :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hA_sq
  have hconic_prod :
      ‖q‖ * (1 + e * Real.cos (InnerProductGeometry.angle A q)) = a * (1 - e ^ 2) := by
    have horb := TauCeti.norm_fst_mul_add_norm_rungeLenz_mul_cos_angle P.reducedMass κ (q, p)
    change ‖q‖ * (P.reducedMass * κ + ‖A‖ * Real.cos (InnerProductGeometry.angle A q)) =
      ‖q‖ ^ 2 * ‖p‖ ^ 2 - ⟪q, p⟫_ℝ ^ 2 at horb
    rw [hA_norm, hℓ_sq] at horb
    rw [show ‖q‖ * (P.reducedMass * κ + P.reducedMass * κ * e *
            Real.cos (InnerProductGeometry.angle A q)) =
          (P.reducedMass * κ) * (‖q‖ * (1 + e * Real.cos (InnerProductGeometry.angle A q))) by
          ring,
      show (P.reducedMass * a ^ 2) ^ 2 * (1 - e ^ 2) = (P.reducedMass * κ) * (a * (1 - e ^ 2)) by
          dsimp [κ]; rw [hκ']; ring] at horb
    exact mul_left_cancel₀ (mul_pos hm hκ_pos).ne' horb
  have hconic_div : ‖q‖ = keplerConicRadius a e (InnerProductGeometry.angle A q) := by
    have hTau := TauCeti.norm_fst_eq_div_one_add_sqrt_mul_cos_angle hm hκ_pos (x := (q, p)) hℓ_ne
    have hsqrt : √(1 + 2 * TauCeti.centralForceHamiltonian P.reducedMass (fun r ↦ -κ / r) (q, p) *
        (‖q‖ ^ 2 * ‖p‖ ^ 2 - ⟪q, p⟫_ℝ ^ 2) / (P.reducedMass * κ ^ 2)) = e := by
      dsimp [κ]; rw [hH, hℓ_sq, hκ']
      rw [show 1 + 2 * (-(P.reducedMass * a ^ 3) / (2 * a)) *
            ((P.reducedMass * a ^ 2) ^ 2 * (1 - e ^ 2)) /
            (P.reducedMass * (P.reducedMass * a ^ 3) ^ 2) = e ^ 2 by
          field_simp [hm.ne', ha.ne']; ring, Real.sqrt_sq he0]
    rw [hTau, hsqrt, hℓ_sq, keplerConicRadius_def]
    dsimp [κ]
    have hnum : (P.reducedMass * a ^ 2) ^ 2 * (1 - e ^ 2) / (P.reducedMass *
          (P.gravConst a * P.M₁ * P.M₂) *
          (1 + e * Real.cos (InnerProductGeometry.angle A q))) =
        a * (1 - e ^ 2) / (1 + e * Real.cos (InnerProductGeometry.angle A q)) := by
      rw [hκ']; field_simp [hm.ne', ha.ne']
    exact hnum
  exact ⟨hA_norm, hconic_prod, hconic_div⟩

/-- Scaling correspondence between the reduced-mass Kepler Hamiltonian with potential
$-G M_1 M_2 / r$ and `TauCeti.centralForceHamiltonian 1 (fun r ↦ -(P.gravConst a * (P.M₁ + P.M₂))
/ r)` under velocity $v = \mu^{-1} p$. -/
theorem centralForceHamiltonian_and_rungeLenz_unitMass_scaling
    (P : BinaryEllipsoids) (a : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    let v := P.reducedMass⁻¹ • p
    let κ₀ := P.gravConst a * (P.M₁ + P.M₂)
    TauCeti.centralForceHamiltonian P.reducedMass
        (fun r ↦ -(P.gravConst a * P.M₁ * P.M₂) / r) (q, p) =
      P.reducedMass * TauCeti.centralForceHamiltonian 1 (fun r ↦ -κ₀ / r) (q, v) ∧
    TauCeti.rungeLenz P.reducedMass (P.gravConst a * P.M₁ * P.M₂) (q, p) =
      P.reducedMass ^ 2 • TauCeti.rungeLenz 1 κ₀ (q, v) := by
  intro v κ₀
  have hm : P.reducedMass ≠ 0 := P.reducedMass_pos.ne'
  have hκ : P.gravConst a * P.M₁ * P.M₂ = P.reducedMass * κ₀ := (grav_coupling_eq P a).1
  have hv_norm : ‖v‖ = P.reducedMass⁻¹ * ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr P.reducedMass_pos)]
  constructor
  · simp only [TauCeti.centralForceHamiltonian_apply, hv_norm, hκ]; field_simp [hm]
  · have hq_inner : ⟪q, v⟫_ℝ = P.reducedMass⁻¹ * ⟪q, p⟫_ℝ := by simp [v, real_inner_smul_right]
    simp only [TauCeti.rungeLenz_apply, hv_norm, hq_inner, hκ, v]
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
      show P.reducedMass ^ 2 * (P.reducedMass⁻¹ * ‖p‖) ^ 2 = ‖p‖ ^ 2 by field_simp [hm],
      show P.reducedMass ^ 2 * (P.reducedMass⁻¹ * ⟪q, p⟫_ℝ) * P.reducedMass⁻¹ = ⟪q, p⟫_ℝ by
        field_simp [hm],
      show P.reducedMass ^ 2 * (1 * κ₀ / ‖q‖) = P.reducedMass * (P.reducedMass * κ₀) / ‖q‖ by
        ring]

/-- Unit-mass (specific) elliptic bridge to
`TauCeti.centralForceHamiltonian 1 (fun r ↦ -(P.gravConst a * (P.M₁ + P.M₂)) / r)` for velocity
$v = \mu^{-1} p$. -/
theorem norm_rungeLenz_and_conic_unitMass_of_planar_elliptic
    (P : BinaryEllipsoids) {a e : ℝ} {q p : EuclideanSpace ℝ (Fin 2)}
    (hq : q ≠ 0) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hH : TauCeti.centralForceHamiltonian P.reducedMass
        (fun r ↦ -(P.gravConst a * P.M₁ * P.M₂) / r) (q, p) =
      -(P.gravConst a * P.M₁ * P.M₂) / (2 * a))
    (hL : TauCeti.angularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) (q, p) = keplerAngularMomentum P a e) :
    let v := P.reducedMass⁻¹ • p
    let κ₀ := P.gravConst a * (P.M₁ + P.M₂)
    let A₀ := TauCeti.rungeLenz 1 κ₀ (q, v)
    TauCeti.centralForceHamiltonian 1 (fun r ↦ -κ₀ / r) (q, v) = -κ₀ / (2 * a) ∧
      TauCeti.angularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) (q, v) = a ^ 2 * Real.sqrt (1 - e ^ 2) ∧
      ‖A₀‖ = κ₀ * e ∧
      ‖q‖ * (1 + e * Real.cos (InnerProductGeometry.angle A₀ q)) = a * (1 - e ^ 2) := by
  intro v κ₀ A₀
  have hm : 0 < P.reducedMass := P.reducedMass_pos
  have hsc := centralForceHamiltonian_and_rungeLenz_unitMass_scaling P a q p
  have hmain := norm_rungeLenz_and_conic_of_planar_elliptic P hq ha he0 he1 hH hL
  have hκ : P.gravConst a * P.M₁ * P.M₂ = P.reducedMass * κ₀ := (grav_coupling_eq P a).1
  have hH0 : TauCeti.centralForceHamiltonian 1 (fun r ↦ -κ₀ / r) (q, v) = -κ₀ / (2 * a) :=
    mul_left_cancel₀ hm.ne' (by rw [← hsc.1, hH, hκ]; ring)
  have hL0 : TauCeti.angularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) (q, v) = a ^ 2 * Real.sqrt (1 - e ^ 2) := by
    have hlv : TauCeti.angularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) (q, v) =
        P.reducedMass⁻¹ * TauCeti.angularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ 0)
          (EuclideanSpace.basisFun (Fin 2) ℝ 1) (q, p) := by
      simp [TauCeti.angularMomentum_apply, v, real_inner_smul_left]; ring
    rw [hlv, hL, keplerAngularMomentum_def]; field_simp [hm.ne']
  have hA_eq : TauCeti.rungeLenz P.reducedMass (P.gravConst a * P.M₁ * P.M₂) (q, p) =
      P.reducedMass ^ 2 • A₀ := hsc.2
  have hA0_norm : ‖A₀‖ = κ₀ * e := by
    have hnorm := hmain.1
    rw [hA_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hm), hκ] at hnorm
    exact mul_left_cancel₀ (sq_pos_of_pos hm).ne' (by linarith)
  have hconic0 := hmain.2.1
  rw [hA_eq, InnerProductGeometry.angle_smul_left_of_pos A₀ q (sq_pos_of_pos hm)] at hconic0
  exact ⟨hH0, hL0, hA0_norm, hconic0⟩

/-- Explicit planar elliptic pericenter witness for any `P : BinaryEllipsoids`, `a > 0`, and
`0 ≤ e < 1`: $q = (a(1 - e), 0)$, $p = (0, \mu a \sqrt{(1 + e)/(1 - e)})$. -/
theorem planar_elliptic_state_witness (P : BinaryEllipsoids) {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e)
    (he1 : e < 1) :
    ∃ q p : EuclideanSpace ℝ (Fin 2),
      q ≠ 0 ∧
      TauCeti.centralForceHamiltonian P.reducedMass
          (fun r ↦ -(P.gravConst a * P.M₁ * P.M₂) / r) (q, p) =
        -(P.gravConst a * P.M₁ * P.M₂) / (2 * a) ∧
      TauCeti.angularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ 0)
          (EuclideanSpace.basisFun (Fin 2) ℝ 1) (q, p) = keplerAngularMomentum P a e := by
  let q : EuclideanSpace ℝ (Fin 2) := (a * (1 - e)) • EuclideanSpace.basisFun (Fin 2) ℝ 0
  let p : EuclideanSpace ℝ (Fin 2) :=
    (P.reducedMass * a * Real.sqrt ((1 + e) / (1 - e))) • EuclideanSpace.basisFun (Fin 2) ℝ 1
  have h1e_pos : 0 < 1 - e := sub_pos.mpr he1
  have hq0_pos : 0 < a * (1 - e) := mul_pos ha h1e_pos
  have hp1_nonneg : 0 ≤ P.reducedMass * a * Real.sqrt ((1 + e) / (1 - e)) :=
    mul_nonneg (mul_nonneg P.reducedMass_pos.le ha.le) (Real.sqrt_nonneg _)
  have hq_norm : ‖q‖ = a * (1 - e) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq0_pos,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, mul_one]
  have hp_norm : ‖p‖ = P.reducedMass * a * Real.sqrt ((1 + e) / (1 - e)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp1_nonneg,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1, mul_one]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hq_norm; exact hq0_pos.ne' hq_norm.symm
  refine ⟨q, p, hq_ne, ?_, ?_⟩
  · rw [TauCeti.centralForceHamiltonian_apply, hq_norm, hp_norm, (grav_coupling_eq P a).2, mul_pow,
      mul_pow, Real.sq_sqrt (div_nonneg (by linarith) h1e_pos.le)]
    field_simp [P.reducedMass_pos.ne', ha.ne', h1e_pos.ne']; ring
  · rw [TauCeti.angularMomentum_apply]
    simp only [q, p, real_inner_smul_left, (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_one 0,
      (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_one 1,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (by decide : (1 : Fin 2) ≠ 0),
      mul_one, mul_zero, sub_zero, keplerAngularMomentum_def]
    have hsqrt : (1 - e) * Real.sqrt ((1 + e) / (1 - e)) = Real.sqrt (1 - e ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq h1e_pos.le]; rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [h1e_pos.ne']; ring
    rw [← hsqrt]; ring

/-! ### 2. Keplerian Spin-Spin Hamiltonian, ODEs, and Section 7.2 Pericenter Condition -/

/-- Time-dependent 2-DOF Keplerian rotational Hamiltonian
$H_K(p_1, p_2, \theta_1, \theta_2, t) = \frac{p_1^2}{2 C_1} + \frac{p_2^2}{2 C_2} +
V_{\mathrm{per}}(\theta_1, \theta_2, t)$ (`\eqref{HK}`, line 353). -/
def keplerSpinHamiltonian (P : BinaryEllipsoids) (Vper : ℝ → ℝ → ℝ → ℝ)
    (p₁ p₂ θ₁ θ₂ t : ℝ) : ℝ :=
  p₁ ^ 2 / (2 * P.C₁) + p₂ ^ 2 / (2 * P.C₂) + Vper θ₁ θ₂ t

/-- Definitional expansion of `keplerSpinHamiltonian`. -/
theorem keplerSpinHamiltonian_def (P : BinaryEllipsoids) (Vper : ℝ → ℝ → ℝ → ℝ)
    (p₁ p₂ θ₁ θ₂ t : ℝ) :
    keplerSpinHamiltonian P Vper p₁ p₂ θ₁ θ₂ t =
      p₁ ^ 2 / (2 * P.C₁) + p₂ ^ 2 / (2 * P.C₂) + Vper θ₁ θ₂ t := rfl

/-- Partial derivative $\partial_{p_1} H_K = p_1 / C_1$. -/
theorem hasDerivAt_keplerSpinHamiltonian_p₁ (P : BinaryEllipsoids) (Vper : ℝ → ℝ → ℝ → ℝ)
    (p₁ p₂ θ₁ θ₂ t : ℝ) :
    HasDerivAt (fun p ↦ keplerSpinHamiltonian P Vper p p₂ θ₁ θ₂ t) (p₁ / P.C₁) p₁ := by
  rw [show (fun p ↦ keplerSpinHamiltonian P Vper p p₂ θ₁ θ₂ t) =
      fun p ↦ p ^ 2 / (2 * P.C₁) + (p₂ ^ 2 / (2 * P.C₂) + Vper θ₁ θ₂ t) by
    funext p; rw [keplerSpinHamiltonian_def]; ring]
  have hd : HasDerivAt (fun p : ℝ ↦ p ^ 2 / (2 * P.C₁)) (2 * p₁ / (2 * P.C₁)) p₁ := by
    simpa [pow_one] using ((hasDerivAt_pow 2 p₁).div_const (2 * P.C₁))
  convert hd.add_const (p₂ ^ 2 / (2 * P.C₂) + Vper θ₁ θ₂ t) using 1
  field_simp [P.C₁_pos.ne']

/-- Partial derivative $\partial_{p_2} H_K = p_2 / C_2$. -/
theorem hasDerivAt_keplerSpinHamiltonian_p₂ (P : BinaryEllipsoids) (Vper : ℝ → ℝ → ℝ → ℝ)
    (p₁ p₂ θ₁ θ₂ t : ℝ) :
    HasDerivAt (fun p ↦ keplerSpinHamiltonian P Vper p₁ p θ₁ θ₂ t) (p₂ / P.C₂) p₂ := by
  rw [show (fun p ↦ keplerSpinHamiltonian P Vper p₁ p θ₁ θ₂ t) =
      fun p ↦ p ^ 2 / (2 * P.C₂) + (p₁ ^ 2 / (2 * P.C₁) + Vper θ₁ θ₂ t) by
    funext p; rw [keplerSpinHamiltonian_def]; ring]
  have hd : HasDerivAt (fun p : ℝ ↦ p ^ 2 / (2 * P.C₂)) (2 * p₂ / (2 * P.C₂)) p₂ := by
    simpa [pow_one] using ((hasDerivAt_pow 2 p₂).div_const (2 * P.C₂))
  convert hd.add_const (p₁ ^ 2 / (2 * P.C₁) + Vper θ₁ θ₂ t) using 1
  field_simp [P.C₂_pos.ne']

/-- Keplerian spin-orbit/spin-spin equations of motion (`\eqref{orbital_eqs_kep}`, lines 333–339).
-/
def IsKeplerianSpinSpinSolution (P : BinaryEllipsoids) (a : ℝ) (Vper : ℝ → ℝ → ℝ → ℝ)
    (r f pr pf θ₁ θ₂ p₁ p₂ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, r t ≠ 0) ∧ (∀ t : ℝ, HasDerivAt r (pr t / P.reducedMass) t) ∧
    (∀ t : ℝ, HasDerivAt f (pf t / (P.reducedMass * r t ^ 2)) t) ∧
    (∀ t : ℝ, HasDerivAt pr
      (pf t ^ 2 / (P.reducedMass * r t ^ 3) - deriv (keplerOrbitalPotential P a) (r t)) t) ∧
    (∀ t : ℝ, HasDerivAt pf 0 t) ∧
    (∀ t : ℝ, HasDerivAt θ₁ (p₁ t / P.C₁) t) ∧ (∀ t : ℝ, HasDerivAt θ₂ (p₂ t / P.C₂) t) ∧
    (∀ t : ℝ, ∃ dV₁, HasDerivAt (fun θ ↦ Vper θ (θ₂ t) t) dV₁ (θ₁ t) ∧ HasDerivAt p₁ (-dV₁) t) ∧
    (∀ t : ℝ, ∃ dV₂, HasDerivAt (fun θ ↦ Vper (θ₁ t) θ t) dV₂ (θ₂ t) ∧ HasDerivAt p₂ (-dV₂) t)

/-- Definitional expansion of `IsKeplerianSpinSpinSolution`. -/
theorem isKeplerianSpinSpinSolution_def (P : BinaryEllipsoids) (a : ℝ) (Vper : ℝ → ℝ → ℝ → ℝ)
    (r f pr pf θ₁ θ₂ p₁ p₂ : ℝ → ℝ) :
    IsKeplerianSpinSpinSolution P a Vper r f pr pf θ₁ θ₂ p₁ p₂ =
      ((∀ t : ℝ, r t ≠ 0) ∧ (∀ t : ℝ, HasDerivAt r (pr t / P.reducedMass) t) ∧
        (∀ t : ℝ, HasDerivAt f (pf t / (P.reducedMass * r t ^ 2)) t) ∧
        (∀ t : ℝ, HasDerivAt pr
          (pf t ^ 2 / (P.reducedMass * r t ^ 3) - deriv (keplerOrbitalPotential P a) (r t)) t) ∧
        (∀ t : ℝ, HasDerivAt pf 0 t) ∧
        (∀ t : ℝ, HasDerivAt θ₁ (p₁ t / P.C₁) t) ∧ (∀ t : ℝ, HasDerivAt θ₂ (p₂ t / P.C₂) t) ∧
        (∀ t, ∃ dV₁, HasDerivAt (fun θ ↦ Vper θ (θ₂ t) t) dV₁ (θ₁ t) ∧ HasDerivAt p₁ (-dV₁) t) ∧
        (∀ t, ∃ dV₂, HasDerivAt (fun θ ↦ Vper (θ₁ t) θ t) dV₂ (θ₂ t) ∧ HasDerivAt p₂ (-dV₂) t)) :=
  rfl

/-- Characterization of `IsKeplerianSpinSpinSolution`. -/
@[simp, grind =]
theorem isKeplerianSpinSpinSolution_iff (P : BinaryEllipsoids) (a : ℝ) (Vper : ℝ → ℝ → ℝ → ℝ)
    (r f pr pf θ₁ θ₂ p₁ p₂ : ℝ → ℝ) :
    IsKeplerianSpinSpinSolution P a Vper r f pr pf θ₁ θ₂ p₁ p₂ ↔
      (∀ t : ℝ, r t ≠ 0) ∧ (∀ t : ℝ, HasDerivAt r (pr t / P.reducedMass) t) ∧
        (∀ t : ℝ, HasDerivAt f (pf t / (P.reducedMass * r t ^ 2)) t) ∧
        (∀ t : ℝ, HasDerivAt pr
          (pf t ^ 2 / (P.reducedMass * r t ^ 3) - deriv (keplerOrbitalPotential P a) (r t)) t) ∧
        (∀ t : ℝ, HasDerivAt pf 0 t) ∧
        (∀ t : ℝ, HasDerivAt θ₁ (p₁ t / P.C₁) t) ∧ (∀ t : ℝ, HasDerivAt θ₂ (p₂ t / P.C₂) t) ∧
        (∀ t, ∃ dV₁, HasDerivAt (fun θ ↦ Vper θ (θ₂ t) t) dV₁ (θ₁ t) ∧ HasDerivAt p₁ (-dV₁) t) ∧
        (∀ t, ∃ dV₂, HasDerivAt (fun θ ↦ Vper (θ₁ t) θ t) dV₂ (θ₂ t) ∧ HasDerivAt p₂ (-dV₂) t) :=
  Iff.rfl

/-- Angular momentum $p_f$ is conserved along every solution of `\eqref{orbital_eqs_kep}`. -/
theorem pf_const_of_isKeplerianSpinSpinSolution {P : BinaryEllipsoids} {a : ℝ}
    {Vper : ℝ → ℝ → ℝ → ℝ} {r f pr pf θ₁ θ₂ p₁ p₂ : ℝ → ℝ}
    (hsol : IsKeplerianSpinSpinSolution P a Vper r f pr pf θ₁ θ₂ p₁ p₂) (t : ℝ) :
    pf t = pf 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hsol.2.2.2.2.1 s).differentiableAt)
    (fun s ↦ (hsol.2.2.2.2.1 s).deriv) t 0

/-- Explicit radial momentum equation $\dot{p}_r = \frac{p_f^2}{\mu r^3} - \frac{G M_1 M_2}{r^2}$
along `\eqref{orbital_eqs_kep}`. -/
theorem orbital_radial_ode_of_isKeplerianSpinSpinSolution {P : BinaryEllipsoids} {a : ℝ}
    {Vper : ℝ → ℝ → ℝ → ℝ} {r f pr pf θ₁ θ₂ p₁ p₂ : ℝ → ℝ}
    (hsol : IsKeplerianSpinSpinSolution P a Vper r f pr pf θ₁ θ₂ p₁ p₂) (t : ℝ) :
    HasDerivAt pr
      (pf t ^ 2 / (P.reducedMass * r t ^ 3) - P.gravConst a * P.M₁ * P.M₂ / r t ^ 2) t := by
  have hpr := hsol.2.2.2.1 t
  rwa [(hasDerivAt_keplerOrbitalPotential P a (hsol.1 t)).deriv] at hpr

/-- Conservation of the Keplerian orbital energy
$\frac{p_r^2}{2\mu} + \frac{p_f^2}{2\mu r^2} + V_0(r)$ along `\eqref{orbital_eqs_kep}`. -/
theorem orbital_energy_const_of_isKeplerianSpinSpinSolution {P : BinaryEllipsoids} {a : ℝ}
    {Vper : ℝ → ℝ → ℝ → ℝ} {r f pr pf θ₁ θ₂ p₁ p₂ : ℝ → ℝ}
    (hsol : IsKeplerianSpinSpinSolution P a Vper r f pr pf θ₁ θ₂ p₁ p₂) (t : ℝ) :
    pr t ^ 2 / (2 * P.reducedMass) + pf t ^ 2 / (2 * P.reducedMass * r t ^ 2) +
        keplerOrbitalPotential P a (r t) =
      pr 0 ^ 2 / (2 * P.reducedMass) + pf 0 ^ 2 / (2 * P.reducedMass * r 0 ^ 2) +
        keplerOrbitalPotential P a (r 0) := by
  let E : ℝ → ℝ := fun s ↦
    pr s ^ 2 / (2 * P.reducedMass) + pf s ^ 2 / (2 * P.reducedMass * r s ^ 2) +
      keplerOrbitalPotential P a (r s)
  have hE_deriv : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
    have hr0 : r s ≠ 0 := hsol.1 s
    have hμ : P.reducedMass ≠ 0 := P.reducedMass_pos.ne'
    have hdr := hsol.2.1 s
    have hdpr := orbital_radial_ode_of_isKeplerianSpinSpinSolution hsol s
    have hdpf := hsol.2.2.2.2.1 s
    have hd1 : HasDerivAt (fun u ↦ pr u ^ 2 / (2 * P.reducedMass))
        (2 * pr s * (pf s ^ 2 / (P.reducedMass * r s ^ 3) -
          P.gravConst a * P.M₁ * P.M₂ / r s ^ 2) / (2 * P.reducedMass)) s := by
      simpa [pow_one] using ((hdpr.pow 2).div_const (2 * P.reducedMass))
    have hden : HasDerivAt (fun u ↦ 2 * P.reducedMass * r u ^ 2)
        (2 * P.reducedMass * (2 * r s * (pr s / P.reducedMass))) s := by
      simpa [pow_one] using ((hdr.pow 2).const_mul (2 * P.reducedMass))
    have hd2 : HasDerivAt (fun u ↦ pf u ^ 2 / (2 * P.reducedMass * r u ^ 2))
        ((2 * pf s * 0 * (2 * P.reducedMass * r s ^ 2) -
            pf s ^ 2 * (2 * P.reducedMass * (2 * r s * (pr s / P.reducedMass)))) /
          (2 * P.reducedMass * r s ^ 2) ^ 2) s := by
      convert ((hdpf.pow 2).div hden (mul_ne_zero (mul_ne_zero two_ne_zero hμ)
        (pow_ne_zero 2 hr0))) using 1
      simp [pow_one]
    have hd3 := (hasDerivAt_keplerOrbitalPotential P a hr0).comp s hdr
    refine (((hd1.add hd2).add hd3).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by rfl)).congr_deriv ?_
    field_simp [hr0, hμ]; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
    (fun s ↦ (hE_deriv s).deriv) t 0

/-- Spin Hamiltonian equations for `keplerSpinHamiltonian` along `\eqref{orbital_eqs_kep}`. -/
theorem spin_hamiltonian_eqs_of_isKeplerianSpinSpinSolution {P : BinaryEllipsoids} {a : ℝ}
    {Vper : ℝ → ℝ → ℝ → ℝ} {r f pr pf θ₁ θ₂ p₁ p₂ : ℝ → ℝ}
    (hsol : IsKeplerianSpinSpinSolution P a Vper r f pr pf θ₁ θ₂ p₁ p₂) (t : ℝ) :
    HasDerivAt θ₁
      (deriv (fun p ↦ keplerSpinHamiltonian P Vper p (p₂ t) (θ₁ t) (θ₂ t) t) (p₁ t)) t ∧
    HasDerivAt θ₂
      (deriv (fun p ↦ keplerSpinHamiltonian P Vper (p₁ t) p (θ₁ t) (θ₂ t) t) (p₂ t)) t ∧
    HasDerivAt p₁
      (-deriv (fun θ ↦ keplerSpinHamiltonian P Vper (p₁ t) (p₂ t) θ (θ₂ t) t) (θ₁ t)) t ∧
    HasDerivAt p₂
      (-deriv (fun θ ↦ keplerSpinHamiltonian P Vper (p₁ t) (p₂ t) (θ₁ t) θ t) (θ₂ t)) t := by
  rcases hsol with ⟨_, _, _, _, _, hθ₁, hθ₂, hp₁, hp₂⟩
  have hdp1 := (hasDerivAt_keplerSpinHamiltonian_p₁ P Vper (p₁ t) (p₂ t) (θ₁ t) (θ₂ t) t).deriv
  have hdp2 := (hasDerivAt_keplerSpinHamiltonian_p₂ P Vper (p₁ t) (p₂ t) (θ₁ t) (θ₂ t) t).deriv
  obtain ⟨dV₁, hdV₁, hd1⟩ := hp₁ t
  obtain ⟨dV₂, hdV₂, hd2⟩ := hp₂ t
  have hH1 : HasDerivAt (fun θ ↦ keplerSpinHamiltonian P Vper (p₁ t) (p₂ t) θ (θ₂ t) t)
      dV₁ (θ₁ t) := hdV₁.const_add _
  have hH2 : HasDerivAt (fun θ ↦ keplerSpinHamiltonian P Vper (p₁ t) (p₂ t) (θ₁ t) θ t)
      dV₂ (θ₂ t) := hdV₂.const_add _
  rw [hdp1, hdp2, hH1.deriv, hH2.deriv]
  exact ⟨hθ₁ t, hθ₂ t, hd1, hd2⟩

private lemma spinOrbitV2_partial_zero (P : BinaryEllipsoids) (a : ℝ) :
    let V₂ : ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ t ↦
      -(P.gravConst a * P.M₂ / (4 * a ^ 3)) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ₁ - 2 * t)) -
        (P.gravConst a * P.M₁ / (4 * a ^ 3)) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ₂ - 2 * t))
    ∀ t : ℝ, HasDerivAt (fun θ ↦ V₂ θ t t) 0 t ∧ HasDerivAt (fun θ ↦ V₂ t θ t) 0 t := by
  intro V₂ t
  have harg : HasDerivAt (fun θ ↦ 2 * θ - 2 * t) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const (2 * t)
  have hcos := (Real.hasDerivAt_cos _).comp t harg
  have h1 : HasDerivAt (fun θ ↦ -(P.gravConst a * P.M₂ / (4 * a ^ 3)) *
      (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ - 2 * t))) 0 t := by
    simpa [sub_self, Real.sin_zero] using
      (((hcos.const_mul (3 * P.d₁)).const_add P.q₁).const_mul
        (-(P.gravConst a * P.M₂ / (4 * a ^ 3))))
  have h2 : HasDerivAt (fun θ ↦ (P.gravConst a * P.M₁ / (4 * a ^ 3)) *
      (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ - 2 * t))) 0 t := by
    simpa [sub_self, Real.sin_zero] using
      (((hcos.const_mul (3 * P.d₂)).const_add P.q₂).const_mul (P.gravConst a * P.M₁ / (4 * a ^ 3)))
  have hv1 : HasDerivAt (fun θ ↦ V₂ θ t t) 0 t := by
    simpa [V₂] using h1.sub_const
      ((P.gravConst a * P.M₁ / (4 * a ^ 3)) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * t - 2 * t)))
  have hv2 : HasDerivAt (fun θ ↦ V₂ t θ t) 0 t := by
    simpa [V₂, sub_eq_add_neg] using h2.neg.const_add
      (-(P.gravConst a * P.M₂ / (4 * a ^ 3)) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * t - 2 * t)))
  exact ⟨hv1, hv2⟩

/-- Joint non-vacuity witness for `\eqref{orbital_eqs_kep}`: on `patroclusMenoetius` with
circular orbit ($a = 18.2$, $e = 0$, $r(t) = a$, $f(t) = t$) and quadrupole potential $V_2$,
$\theta_1(t) = \theta_2(t) = t$, $p_j = C_j$ solves `IsKeplerianSpinSpinSolution`. -/
theorem patroclusMenoetius_keplerianSpinSpin_witness :
    let P := patroclusMenoetius
    let a : ℝ := 182 / 10
    let V₂ : ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ t ↦
      -(P.gravConst a * P.M₂ / (4 * a ^ 3)) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ₁ - 2 * t)) -
        (P.gravConst a * P.M₁ / (4 * a ^ 3)) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ₂ - 2 * t))
    IsKeplerianSpinSpinSolution P a V₂ (fun _ ↦ a) id (fun _ ↦ 0)
      (fun _ ↦ keplerAngularMomentum P a 0) id id (fun _ ↦ P.C₁) (fun _ ↦ P.C₂) := by
  intro P a V₂
  have ha : (a : ℝ) ≠ 0 := by norm_num [a]
  have hμ : P.reducedMass ≠ 0 := P.reducedMass_pos.ne'
  refine ⟨fun _ ↦ ha, fun t ↦ by simpa [zero_div] using hasDerivAt_const t a, ?_, ?_,
    fun _ ↦ hasDerivAt_const _ _, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · intro t
    rw [show keplerAngularMomentum P a 0 / (P.reducedMass * a ^ 2) = 1 by
      rw [keplerAngularMomentum_def, show Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 by norm_num]
      field_simp [hμ, ha]]
    exact hasDerivAt_id t
  · intro t
    rw [(hasDerivAt_keplerOrbitalPotential P a ha).deriv,
      show keplerAngularMomentum P a 0 ^ 2 / (P.reducedMass * a ^ 3) -
          P.gravConst a * P.M₁ * P.M₂ / a ^ 2 = 0 by
        rw [keplerAngularMomentum_def, (grav_coupling_eq P a).2,
          show Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 by norm_num]
        field_simp [hμ, ha]; ring]
    exact hasDerivAt_const t 0
  · rw [div_self P.C₁_pos.ne']; exact hasDerivAt_id t
  · rw [div_self P.C₂_pos.ne']; exact hasDerivAt_id t
  · exact ⟨0, (spinOrbitV2_partial_zero P a t).1, by simpa using hasDerivAt_const t P.C₁⟩
  · exact ⟨0, (spinOrbitV2_partial_zero P a t).2, by simpa using hasDerivAt_const t P.C₂⟩

/-- Section 7.2 upward pericenter crossing condition: $r(t) \sin f(t) = 0$ with
$\frac{d}{dt}(r \sin f)(t) > 0$ (`CNSNS_2024.tex`, lines 843–844). -/
def IsPericenterCrossing (r f : ℝ → ℝ) (t : ℝ) : Prop :=
  r t * Real.sin (f t) = 0 ∧ 0 < deriv (fun s ↦ r s * Real.sin (f s)) t

/-- Definitional expansion of `IsPericenterCrossing`. -/
theorem isPericenterCrossing_def (r f : ℝ → ℝ) (t : ℝ) :
    IsPericenterCrossing r f t =
      (r t * Real.sin (f t) = 0 ∧ 0 < deriv (fun s ↦ r s * Real.sin (f s)) t) := rfl

/-- Characterization of `IsPericenterCrossing`. -/
@[simp, grind =]
theorem isPericenterCrossing_iff (r f : ℝ → ℝ) (t : ℝ) :
    IsPericenterCrossing r f t ↔
      r t * Real.sin (f t) = 0 ∧ 0 < deriv (fun s ↦ r s * Real.sin (f s)) t := Iff.rfl

private lemma hasDerivAt_mul_sin_of_sin_eq_zero {r f : ℝ → ℝ} {t f' : ℝ}
    (hrc : ContinuousAt r t) (hf : HasDerivAt f f' t) (hsin : Real.sin (f t) = 0) :
    HasDerivAt (fun s ↦ r s * Real.sin (f s)) (r t * Real.cos (f t) * f') t := by
  have hslope_sin := ((Real.hasDerivAt_sin (f t)).comp t hf).tendsto_slope
  have hslope_prod : Tendsto (slope (fun s ↦ r s * Real.sin (f s)) t) (𝓝[≠] t)
      (𝓝 (r t * (Real.cos (f t) * f'))) := by
    refine ((hrc.tendsto.mono_left nhdsWithin_le_nhds).mul hslope_sin).congr'
      (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
    simp only [slope, Function.comp_apply, vsub_eq_sub, smul_eq_mul, hsin, mul_zero, sub_zero]
    ring
  simpa [mul_assoc] using hasDerivAt_iff_tendsto_slope.mpr hslope_prod

/-- **Section 7.2 pericenter Poincaré section equivalence** (`CNSNS_2024.tex`, lines 841–844):
when $r(t) > 0$, $r$ is continuous at $t$, and $\dot{f}(t) > 0$, $\cos f(t) = 1$,
`IsPericenterCrossing r f t`, and $f(t) \in \{2k\pi \mid k \in \mathbb{Z}\}$ are equivalent. -/
theorem pericenter_section_iff {r f : ℝ → ℝ} {t : ℝ} (hr : 0 < r t)
    (hrc : ContinuousAt r t) (hf : 0 < deriv f t) :
    (Real.cos (f t) = 1 ↔ IsPericenterCrossing r f t) ∧
      (Real.cos (f t) = 1 ↔ f t ∈ {2 * (k : ℝ) * Real.pi | k : ℤ}) := by
  have hf_diff : DifferentiableAt ℝ f t :=
    by_contra fun hnd ↦ hf.ne' (deriv_zero_of_not_differentiableAt hnd)
  refine ⟨?_, ?_⟩
  · constructor
    · intro hcos
      have hsin := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl hcos)
      have hd := hasDerivAt_mul_sin_of_sin_eq_zero hrc hf_diff.hasDerivAt hsin
      refine ⟨by rw [hsin, mul_zero], ?_⟩
      rw [hd.deriv, hcos, mul_one]; exact mul_pos hr hf
    · rintro ⟨hzero, hderiv⟩
      have hsin : Real.sin (f t) = 0 := (mul_eq_zero.mp hzero).resolve_left hr.ne'
      have hd := hasDerivAt_mul_sin_of_sin_eq_zero hrc hf_diff.hasDerivAt hsin
      rw [hd.deriv] at hderiv
      have hcos_pos : 0 < Real.cos (f t) := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le hle) hf.le
        linarith
      rcases Real.sin_eq_zero_iff_cos_eq.mp hsin with h1 | hm1
      · exact h1
      · linarith
  · rw [Real.cos_eq_one_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; ring⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; ring⟩⟩

/-- Geometric meaning of "crossing from below" (line 844): whenever `IsPericenterCrossing r f t`
holds, $r(s) \sin f(s) < 0$ immediately before $t$ and $r(s) \sin f(s) > 0$ immediately after $t$.
-/
theorem pericenter_crossing_from_below {r f : ℝ → ℝ} {t : ℝ}
    (hc : IsPericenterCrossing r f t) :
    (∀ᶠ s in 𝓝[<] t, r s * Real.sin (f s) < 0) ∧
      (∀ᶠ s in 𝓝[>] t, 0 < r s * Real.sin (f s)) := by
  let g : ℝ → ℝ := fun s ↦ r s * Real.sin (f s)
  have hg_diff : DifferentiableAt ℝ g t :=
    by_contra fun hnd ↦ hc.2.ne' (deriv_zero_of_not_differentiableAt hnd)
  have hpos := hg_diff.hasDerivAt.tendsto_slope.eventually (Ioi_mem_nhds hc.2)
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos.filter_mono (nhdsWithin_mono t (fun _ hx ↦ ne_of_lt (Set.mem_Iio.mp hx))),
      self_mem_nhdsWithin] with s hs_slope hs_lt
    have hmul : g s = slope g t s * (s - t) := by
      simp only [slope, vsub_eq_sub, smul_eq_mul, g, hc.1, sub_zero, inv_mul_eq_div]
      field_simp [sub_ne_zero.mpr (Set.mem_Iio.mp hs_lt).ne]
    have hsub : s - t < 0 := sub_neg.mpr (Set.mem_Iio.mp hs_lt)
    nlinarith
  · filter_upwards [hpos.filter_mono (nhdsWithin_mono t (fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))),
      self_mem_nhdsWithin] with s hs_slope hs_gt
    have hmul : g s = slope g t s * (s - t) := by
      simp only [slope, vsub_eq_sub, smul_eq_mul, g, hc.1, sub_zero, inv_mul_eq_div]
      field_simp [sub_ne_zero.mpr (Set.mem_Ioi.mp hs_gt).ne']
    have hsub : 0 < s - t := sub_pos.mpr (Set.mem_Ioi.mp hs_gt)
    nlinarith

/-- Keplerian pericenter crossing times (`CNSNS_2024.tex`, lines 841–843): along
$r(t) = \mathrm{keplerConicRadius}\ a\ e\ t$ and $f(t) = t$, pericenter crossings occur exactly at
$t \in 2\pi\mathbb{Z}$, in particular at $t = 0$ and $t = 2\pi$. -/
theorem keplerian_pericenter_times_witness {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    (∀ t : ℝ, IsPericenterCrossing (keplerConicRadius a e) id t ↔
      t ∈ {2 * (k : ℝ) * Real.pi | k : ℤ}) ∧
    IsPericenterCrossing (keplerConicRadius a e) id 0 ∧
    IsPericenterCrossing (keplerConicRadius a e) id (2 * Real.pi) := by
  have hiff : ∀ t : ℝ, IsPericenterCrossing (keplerConicRadius a e) id t ↔
      t ∈ {2 * (k : ℝ) * Real.pi | k : ℤ} := fun t ↦ by
    have hrc : ContinuousAt (keplerConicRadius a e) t := by
      change ContinuousAt (fun s ↦ a * (1 - e ^ 2) / (1 + e * Real.cos s)) t
      exact ContinuousAt.div continuousAt_const
        (continuousAt_const.add (continuousAt_const.mul Real.continuous_cos.continuousAt))
        (one_add_mul_cos_pos he0 he1 t).ne'
    have hf : 0 < deriv (id : ℝ → ℝ) t := by simp
    have hsec := pericenter_section_iff (keplerConicRadius_pos ha he0 he1 t) hrc hf
    exact hsec.1.symm.trans hsec.2
  exact ⟨hiff, (hiff 0).mpr ⟨0, by simp⟩, (hiff (2 * Real.pi)).mpr ⟨1, by simp⟩⟩

/-! ### 3. Appendix A Exact Period-Averaging Integrals -/

private lemma integral_cos_pow_two_pi (n : ℕ) :
    ∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ (n + 2) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * ∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ n := by
  rw [integral_cos_pow, Real.sin_two_pi, Real.sin_zero]; simp

private lemma integral_cos_pow_one_two_pi :
    ∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f = 0 := by
  rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]

private lemma integral_cos_pow_two_two_pi :
    ∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ 2 = Real.pi := by
  rw [integral_cos_sq, Real.sin_two_pi, Real.sin_zero]; ring

private lemma integral_cos_pow_three_two_pi :
    ∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ 3 = 0 := by
  rw [integral_cos_pow_two_pi 1]; simp only [pow_one]; rw [integral_cos_pow_one_two_pi, mul_zero]

private lemma integral_cos_pow_four_two_pi :
    ∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ 4 = (3 / 4 : ℝ) * Real.pi := by
  rw [integral_cos_pow_two_pi 2, integral_cos_pow_two_two_pi]; norm_num

private lemma integral_cos_pow_five_two_pi :
    ∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ 5 = 0 := by
  rw [integral_cos_pow_two_pi 3, integral_cos_pow_three_two_pi, mul_zero]

private lemma integral_cos_pow_six_two_pi :
    ∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ 6 = (5 / 8 : ℝ) * Real.pi := by
  rw [integral_cos_pow_two_pi 4, integral_cos_pow_four_two_pi]; ring

private lemma integrable_mul_cos_pow (c : ℝ) (k : ℕ) :
    IntervalIntegrable (fun f : ℝ ↦ c * Real.cos f ^ k) volume 0 (2 * Real.pi) :=
  Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)

/-- Exact period average $\frac{1}{2\pi} \int_0^{2\pi} (1 + e \cos f)^4 \, df =
1 + 3 e^2 + \frac{3}{8} e^4$ (`\label{app:gm}`, line 929–930). -/
theorem integral_one_add_mul_cos_pow_four (e : ℝ) :
    (1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi), (1 + e * Real.cos f) ^ 4 =
      1 + 3 * e ^ 2 + (3 / 8) * e ^ 4 := by
  have hexp : (fun f : ℝ ↦ (1 + e * Real.cos f) ^ 4) = fun f : ℝ ↦
      1 + (4 * e) * Real.cos f + (6 * e ^ 2) * Real.cos f ^ 2 +
        (4 * e ^ 3) * Real.cos f ^ 3 + e ^ 4 * Real.cos f ^ 4 := by funext f; ring
  have hc0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hc1 := integrable_mul_cos_pow (4 * e) 1
  simp only [pow_one] at hc1
  rw [hexp,
    intervalIntegral.integral_add (((hc0.add hc1).add (integrable_mul_cos_pow _ 2)).add
      (integrable_mul_cos_pow _ 3)) (integrable_mul_cos_pow _ 4),
    intervalIntegral.integral_add ((hc0.add hc1).add (integrable_mul_cos_pow _ 2))
      (integrable_mul_cos_pow _ 3),
    intervalIntegral.integral_add (hc0.add hc1) (integrable_mul_cos_pow _ 2),
    intervalIntegral.integral_add hc0 hc1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_pow_one_two_pi, integral_cos_pow_two_two_pi,
    integral_cos_pow_three_two_pi, integral_cos_pow_four_two_pi]
  field_simp [Real.pi_ne_zero]; ring

/-- Exact period average $\frac{1}{2\pi} \int_0^{2\pi} (1 + e \cos f)^6 \, df =
1 + \frac{15}{2} e^2 + \frac{45}{8} e^4 + \frac{5}{16} e^6$ (`\label{app:gm}`, line 936–937). -/
theorem integral_one_add_mul_cos_pow_six (e : ℝ) :
    (1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi), (1 + e * Real.cos f) ^ 6 =
      1 + (15 / 2) * e ^ 2 + (45 / 8) * e ^ 4 + (5 / 16) * e ^ 6 := by
  have hexp : (fun f : ℝ ↦ (1 + e * Real.cos f) ^ 6) = fun f : ℝ ↦
      1 + (6 * e) * Real.cos f + (15 * e ^ 2) * Real.cos f ^ 2 +
        (20 * e ^ 3) * Real.cos f ^ 3 + (15 * e ^ 4) * Real.cos f ^ 4 +
        (6 * e ^ 5) * Real.cos f ^ 5 + e ^ 6 * Real.cos f ^ 6 := by funext f; ring
  have hc0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hc1 := integrable_mul_cos_pow (6 * e) 1
  simp only [pow_one] at hc1
  rw [hexp,
    intervalIntegral.integral_add (((((hc0.add hc1).add (integrable_mul_cos_pow _ 2)).add
      (integrable_mul_cos_pow _ 3)).add (integrable_mul_cos_pow _ 4)).add
      (integrable_mul_cos_pow _ 5)) (integrable_mul_cos_pow _ 6),
    intervalIntegral.integral_add ((((hc0.add hc1).add (integrable_mul_cos_pow _ 2)).add
      (integrable_mul_cos_pow _ 3)).add (integrable_mul_cos_pow _ 4))
      (integrable_mul_cos_pow _ 5),
    intervalIntegral.integral_add (((hc0.add hc1).add (integrable_mul_cos_pow _ 2)).add
      (integrable_mul_cos_pow _ 3)) (integrable_mul_cos_pow _ 4),
    intervalIntegral.integral_add ((hc0.add hc1).add (integrable_mul_cos_pow _ 2))
      (integrable_mul_cos_pow _ 3),
    intervalIntegral.integral_add (hc0.add hc1) (integrable_mul_cos_pow _ 2),
    intervalIntegral.integral_add hc0 hc1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_pow_one_two_pi, integral_cos_pow_two_two_pi,
    integral_cos_pow_three_two_pi, integral_cos_pow_four_two_pi,
    integral_cos_pow_five_two_pi, integral_cos_pow_six_two_pi]
  field_simp [Real.pi_ne_zero]; ring

/-- Keplerian change-of-variables Jacobian $\frac{d\ell}{df} =
\frac{r(f)^2}{a^2 \sqrt{1 - e^2}}$ (`\label{app:gm}`, line 923–924). -/
def keplerMeanToTrueFactor (a e f : ℝ) : ℝ :=
  keplerConicRadius a e f ^ 2 / (a ^ 2 * Real.sqrt (1 - e ^ 2))

/-- Definitional expansion of `keplerMeanToTrueFactor`. -/
theorem keplerMeanToTrueFactor_def (a e f : ℝ) :
    keplerMeanToTrueFactor a e f =
      keplerConicRadius a e f ^ 2 / (a ^ 2 * Real.sqrt (1 - e ^ 2)) := rfl

/-- True-anomaly time derivative $\dot{f} = n \frac{a^2 \sqrt{1 - e^2}}{r(f)^2}$
(`CNSNS_2024.tex`, lines 922–924). -/
def keplerTrueAnomalyDeriv (n a e f : ℝ) : ℝ :=
  n * a ^ 2 * Real.sqrt (1 - e ^ 2) / keplerConicRadius a e f ^ 2

/-- Definitional expansion of `keplerTrueAnomalyDeriv`. -/
theorem keplerTrueAnomalyDeriv_def (n a e f : ℝ) :
    keplerTrueAnomalyDeriv n a e f =
      n * a ^ 2 * Real.sqrt (1 - e ^ 2) / keplerConicRadius a e f ^ 2 := rfl

/-- Chain-rule cancellation $\dot{f} \frac{d\ell}{df} = n$ (`0 < a`, `0 ≤ e < 1`). -/
theorem keplerTrueAnomalyDeriv_mul_keplerMeanToTrueFactor {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e)
    (he1 : e < 1) (n f : ℝ) :
    keplerTrueAnomalyDeriv n a e f * keplerMeanToTrueFactor a e f = n := by
  rw [keplerTrueAnomalyDeriv_def, keplerMeanToTrueFactor_def]
  have hr : keplerConicRadius a e f ≠ 0 := (keplerConicRadius_pos ha he0 he1 f).ne'
  have hs : Real.sqrt (1 - e ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp [ha.ne', hr, hs]

/-- At $n = 1$, `keplerTrueAnomalyDeriv 1 a e f = keplerAngularMomentum P a e / (P.reducedMass *
keplerConicRadius a e f ^ 2)` (`\eqref{orbital_eqs_kep}`, line 334). -/
theorem keplerTrueAnomalyDeriv_one_eq_angularMomentum_div (P : BinaryEllipsoids) (a e f : ℝ) :
    keplerTrueAnomalyDeriv 1 a e f =
      keplerAngularMomentum P a e / (P.reducedMass * keplerConicRadius a e f ^ 2) := by
  rw [keplerTrueAnomalyDeriv_def, keplerAngularMomentum_def]
  field_simp [P.reducedMass_pos.ne']

private lemma rpow_nine_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ ((9 : ℝ) / 2) = x ^ 4 * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 4, ← Real.rpow_add hx]; norm_num

/-- Appendix A integral of $(a / r)^6$ over one orbital period (`\label{app:gm}`, lines 927–930):
$$\frac{1}{2\pi} \int_0^{2\pi} \left(\frac{a}{r(f)}\right)^6 \frac{r(f)^2}{a^2 \sqrt{1 - e^2}} \, df
= \frac{1 + 3 e^2 + \frac{3}{8} e^4}{(1 - e^2)^{9/2}}.$$ -/
theorem integral_kepler_radius_inv_pow_six {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    (1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
        (a / keplerConicRadius a e f) ^ 6 *
          (keplerConicRadius a e f ^ 2 / (a ^ 2 * Real.sqrt (1 - e ^ 2))) =
      (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) / (1 - e ^ 2) ^ ((9 : ℝ) / 2) := by
  have h1e_pos : 0 < 1 - e ^ 2 := by nlinarith
  have hs_pos : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.mpr h1e_pos
  have hint_eq : (fun f : ℝ ↦ (a / keplerConicRadius a e f) ^ 6 *
        (keplerConicRadius a e f ^ 2 / (a ^ 2 * Real.sqrt (1 - e ^ 2)))) =
      fun f : ℝ ↦ (1 / (1 - e ^ 2) ^ ((9 : ℝ) / 2)) * (1 + e * Real.cos f) ^ 4 := by
    funext f
    have hr := (keplerConicRadius_pos ha he0 he1 f).ne'
    calc (a / keplerConicRadius a e f) ^ 6 *
          (keplerConicRadius a e f ^ 2 / (a ^ 2 * Real.sqrt (1 - e ^ 2)))
        = (a / keplerConicRadius a e f) ^ 4 / Real.sqrt (1 - e ^ 2) := by
            field_simp [ha.ne', hr, hs_pos.ne']
      _ = ((1 + e * Real.cos f) / (1 - e ^ 2)) ^ 4 / Real.sqrt (1 - e ^ 2) := by
            rw [div_keplerConicRadius_eq ha.ne' he0 he1 f]
      _ = (1 / (1 - e ^ 2) ^ ((9 : ℝ) / 2)) * (1 + e * Real.cos f) ^ 4 := by
            rw [rpow_nine_halves_eq h1e_pos]; field_simp [h1e_pos.ne', hs_pos.ne']
  rw [hint_eq, intervalIntegral.integral_const_mul,
    show (1 / (2 * Real.pi)) * ((1 / (1 - e ^ 2) ^ ((9 : ℝ) / 2)) *
        ∫ f in (0 : ℝ)..(2 * Real.pi), (1 + e * Real.cos f) ^ 4) =
      (1 / (1 - e ^ 2) ^ ((9 : ℝ) / 2)) *
        ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi), (1 + e * Real.cos f) ^ 4) by ring,
    integral_one_add_mul_cos_pow_four e]
  ring

/-- Appendix A integral of $(a / r)^6 \dot{f}$ over one orbital period (`\label{app:gm}`, lines
934–937):
$$\frac{1}{2\pi} \int_0^{2\pi} \left(\frac{a}{r(f)}\right)^6 n \, df =
\frac{n \left(1 + \frac{15}{2} e^2 + \frac{45}{8} e^4 + \frac{5}{16} e^6\right)}{(1 - e^2)^6}.$$ -/
theorem integral_kepler_radius_inv_pow_six_mul_meanMotion {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e)
    (he1 : e < 1) (n : ℝ) :
    (1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi), (a / keplerConicRadius a e f) ^ 6 * n =
      n * (1 + (15 / 2) * e ^ 2 + (45 / 8) * e ^ 4 + (5 / 16) * e ^ 6) / (1 - e ^ 2) ^ 6 := by
  have hint_eq : (fun f : ℝ ↦ (a / keplerConicRadius a e f) ^ 6 * n) =
      fun f : ℝ ↦ (n / (1 - e ^ 2) ^ 6) * (1 + e * Real.cos f) ^ 6 := by
    funext f; rw [div_keplerConicRadius_eq ha.ne' he0 he1 f, div_pow]; ring
  rw [hint_eq, intervalIntegral.integral_const_mul,
    show (1 / (2 * Real.pi)) * ((n / (1 - e ^ 2) ^ 6) *
        ∫ f in (0 : ℝ)..(2 * Real.pi), (1 + e * Real.cos f) ^ 6) =
      (n / (1 - e ^ 2) ^ 6) *
        ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi), (1 + e * Real.cos f) ^ 6) by ring,
    integral_one_add_mul_cos_pow_six e]
  ring

/-- Change-of-variables formulation of `integral_kepler_radius_inv_pow_six_mul_meanMotion` with
explicit $\dot{f} \, \frac{d\ell}{df}$ integrand (`\label{app:gm}`, lines 934–935). -/
theorem integral_kepler_radius_inv_pow_six_mul_fdot {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e)
    (he1 : e < 1) (n : ℝ) :
    (1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
        (a / keplerConicRadius a e f) ^ 6 *
          keplerTrueAnomalyDeriv n a e f * keplerMeanToTrueFactor a e f =
      n * (1 + (15 / 2) * e ^ 2 + (45 / 8) * e ^ 4 + (5 / 16) * e ^ 6) / (1 - e ^ 2) ^ 6 := by
  rw [show (fun f : ℝ ↦ (a / keplerConicRadius a e f) ^ 6 *
        keplerTrueAnomalyDeriv n a e f * keplerMeanToTrueFactor a e f) =
      fun f : ℝ ↦ (a / keplerConicRadius a e f) ^ 6 * n by
    funext f; rw [mul_assoc, keplerTrueAnomalyDeriv_mul_keplerMeanToTrueFactor ha he0 he1]]
  exact integral_kepler_radius_inv_pow_six_mul_meanMotion ha he0 he1 n

/-! ### 4. Section 4 Dissipative Equations, Tidal Constants, and Erratum Witness -/

/-- Averaged tidal damping coefficient
$\bar{\gamma}(\delta, C, e) = \delta C \frac{1 + 3 e^2 + \frac{3}{8} e^4}{(1 - e^2)^{9/2}}$
(`\eqref{gm}`, line 392). -/
def avgGamma (δ C e : ℝ) : ℝ :=
  δ * C / (1 - e ^ 2) ^ ((9 : ℝ) / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4)

/-- Definitional expansion of `avgGamma`. -/
theorem avgGamma_def (δ C e : ℝ) :
    avgGamma δ C e = δ * C / (1 - e ^ 2) ^ ((9 : ℝ) / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) := rfl

/-- Averaged tidal drift frequency
$\bar{\mu}(n, e) = \frac{n}{(1 - e^2)^{3/2}}
\frac{1 + \frac{15}{2} e^2 + \frac{45}{8} e^4 + \frac{5}{16} e^6}{1 + 3 e^2 + \frac{3}{8} e^4}$
(`\eqref{gm}`, line 393). -/
def avgMu (n e : ℝ) : ℝ :=
  n / (1 - e ^ 2) ^ ((3 : ℝ) / 2) *
    ((1 + (15 / 2) * e ^ 2 + (45 / 8) * e ^ 4 + (5 / 16) * e ^ 6) /
      (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4))

/-- Definitional expansion of `avgMu`. -/
theorem avgMu_def (n e : ℝ) :
    avgMu n e = n / (1 - e ^ 2) ^ ((3 : ℝ) / 2) *
      ((1 + (15 / 2) * e ^ 2 + (45 / 8) * e ^ 4 + (5 / 16) * e ^ 6) /
        (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4)) := rfl

/-- Circular-orbit simplification $\bar\gamma(\delta, C, 0) = \delta C$. -/
@[simp] theorem avgGamma_zero (δ C : ℝ) : avgGamma δ C 0 = δ * C := by
  rw [avgGamma_def]; norm_num

/-- Circular-orbit simplification $\bar\mu(n, 0) = n$. -/
@[simp] theorem avgMu_zero (n : ℝ) : avgMu n 0 = n := by
  rw [avgMu_def]; norm_num

private lemma poly_four_pos (e : ℝ) : 0 < 1 + 3 * e ^ 2 + (3 / 8 : ℝ) * e ^ 4 := by
  have h2 : 0 ≤ e ^ 2 := by positivity
  have h4 : 0 ≤ e ^ 4 := by positivity
  linarith

private lemma poly_six_pos (e : ℝ) :
    0 < 1 + (15 / 2 : ℝ) * e ^ 2 + (45 / 8 : ℝ) * e ^ 4 + (5 / 16 : ℝ) * e ^ 6 := by
  have h2 : 0 ≤ e ^ 2 := by positivity
  have h4 : 0 ≤ e ^ 4 := by positivity
  have h6 : 0 ≤ e ^ 6 := by positivity
  linarith

/-- Strict positivity of `avgGamma` when `0 < δ`, `0 < C`, and `0 ≤ e < 1`. -/
theorem avgGamma_pos {δ C e : ℝ} (hδ : 0 < δ) (hC : 0 < C) (he0 : 0 ≤ e) (he1 : e < 1) :
    0 < avgGamma δ C e := by
  rw [avgGamma_def]
  exact mul_pos (div_pos (mul_pos hδ hC) (Real.rpow_pos_of_pos (by nlinarith) _)) (poly_four_pos e)

/-- Nonnegativity of `avgGamma` when `0 ≤ δ`, `0 ≤ C`, and `0 ≤ e < 1`. -/
theorem avgGamma_nonneg {δ C e : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (he0 : 0 ≤ e) (he1 : e < 1) :
    0 ≤ avgGamma δ C e := by
  rw [avgGamma_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hδ hC) (Real.rpow_nonneg (by nlinarith) _))
    (poly_four_pos e).le

/-- Strict positivity of `avgMu` when `0 < n` and `0 ≤ e < 1`. -/
theorem avgMu_pos {n e : ℝ} (hn : 0 < n) (he0 : 0 ≤ e) (he1 : e < 1) : 0 < avgMu n e := by
  rw [avgMu_def]
  exact mul_pos (div_pos hn (Real.rpow_pos_of_pos (by nlinarith) _))
    (div_pos (poly_six_pos e) (poly_four_pos e))

/-- Super-synchronous tidal equilibrium drift: $1 \le \bar{\mu}(1, e)$ for all $0 \le e < 1$. -/
theorem one_le_avgMu_one {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) : 1 ≤ avgMu 1 e := by
  rw [avgMu_def]
  have h1e_pos : 0 < 1 - e ^ 2 := by nlinarith
  have hrp_le : (1 - e ^ 2) ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one h1e_pos.le (by nlinarith) (by norm_num)
  have hfac1 : 1 ≤ 1 / (1 - e ^ 2) ^ ((3 : ℝ) / 2) :=
    one_le_div (Real.rpow_pos_of_pos h1e_pos _) |>.mpr hrp_le
  have hpoly : 1 + 3 * e ^ 2 + (3 / 8 : ℝ) * e ^ 4 ≤
      1 + (15 / 2 : ℝ) * e ^ 2 + (45 / 8 : ℝ) * e ^ 4 + (5 / 16 : ℝ) * e ^ 6 := by
    have : 0 ≤ e ^ 2 := by positivity
    have : 0 ≤ e ^ 4 := by positivity
    have : 0 ≤ e ^ 6 := by positivity
    linarith
  have hfac2 : 1 ≤ (1 + (15 / 2) * e ^ 2 + (45 / 8) * e ^ 4 + (5 / 16) * e ^ 6) /
      (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) := (one_le_div (poly_four_pos e)).mpr hpoly
  exact one_le_mul_of_one_le_of_one_le hfac1 hfac2

/-- Integral formula $\bar\gamma = \delta C \langle (a/r)^6 \rangle$
(`\label{app:gm}`, line 941). -/
theorem avgGamma_eq_delta_mul_C_mul_average {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (δ C : ℝ) :
    avgGamma δ C e = δ * C * ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
      (a / keplerConicRadius a e f) ^ 6 * keplerMeanToTrueFactor a e f) := by
  change avgGamma δ C e = δ * C * ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
    (a / keplerConicRadius a e f) ^ 6 *
      (keplerConicRadius a e f ^ 2 / (a ^ 2 * Real.sqrt (1 - e ^ 2))))
  rw [integral_kepler_radius_inv_pow_six ha he0 he1, avgGamma_def]; ring

/-- Product identity $\bar\gamma_j \bar\mu_j = \delta_j C_j \langle (a/r)^6 \dot{f} \rangle$
(`\label{app:gm}`, lines 940–948). -/
theorem avgGamma_mul_avgMu_eq {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (δ C n : ℝ) :
    avgGamma δ C e * avgMu n e =
      δ * C * ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
        (a / keplerConicRadius a e f) ^ 6 * n) := by
  rw [integral_kepler_radius_inv_pow_six_mul_meanMotion ha he0 he1 n, avgGamma_def, avgMu_def]
  have h1e_pos : 0 < 1 - e ^ 2 := by nlinarith
  have hpow : (1 - e ^ 2) ^ ((9 : ℝ) / 2) * (1 - e ^ 2) ^ ((3 : ℝ) / 2) = (1 - e ^ 2) ^ 6 := by
    rw [← Real.rpow_add h1e_pos, ← Real.rpow_natCast]; norm_num
  have hp4 : 1 + 3 * e ^ 2 + (3 / 8) * e ^ 4 ≠ 0 := (poly_four_pos e).ne'
  have hrp1 : (1 - e ^ 2) ^ ((9 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1e_pos _).ne'
  have hrp2 : (1 - e ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1e_pos _).ne'
  calc (δ * C / (1 - e ^ 2) ^ ((9 : ℝ) / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4)) *
        (n / (1 - e ^ 2) ^ ((3 : ℝ) / 2) *
          ((1 + (15 / 2) * e ^ 2 + (45 / 8) * e ^ 4 + (5 / 16) * e ^ 6) /
            (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4)))
      = (δ * C * (n * (1 + (15 / 2) * e ^ 2 + (45 / 8) * e ^ 4 + (5 / 16) * e ^ 6))) /
          ((1 - e ^ 2) ^ ((9 : ℝ) / 2) * (1 - e ^ 2) ^ ((3 : ℝ) / 2)) := by
          field_simp [hp4, hrp1, hrp2]
    _ = _ := by rw [hpow]; ring

/-- Independence of $\bar{\mu}_j$ from $(\delta_j, C_j)$ (`\label{app:gm}`, lines 946–949):
for any nonzero couplings $\delta_1 C_1 \neq 0$ and $\delta_2 C_2 \neq 0$, both flux-to-damping
ratios $\frac{\delta_j C_j \langle (a/r)^6 \dot{f} \rangle}{\delta_j C_j \langle (a/r)^6 \rangle}$
coincide with `avgMu n e`. -/
theorem avgMu_equal {δ₁ C₁ δ₂ C₂ a n e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (h₁ : δ₁ * C₁ ≠ 0) (h₂ : δ₂ * C₂ ≠ 0) :
    (δ₁ * C₁ * ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
        (a / keplerConicRadius a e f) ^ 6 *
          keplerTrueAnomalyDeriv n a e f * keplerMeanToTrueFactor a e f)) /
      avgGamma δ₁ C₁ e =
      (δ₂ * C₂ * ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
        (a / keplerConicRadius a e f) ^ 6 *
          keplerTrueAnomalyDeriv n a e f * keplerMeanToTrueFactor a e f)) /
      avgGamma δ₂ C₂ e ∧
    (δ₁ * C₁ * ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
        (a / keplerConicRadius a e f) ^ 6 *
          keplerTrueAnomalyDeriv n a e f * keplerMeanToTrueFactor a e f)) /
      avgGamma δ₁ C₁ e = avgMu n e := by
  have hrw (δ C : ℝ) (hδC : δ * C ≠ 0) :
      (δ * C * ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
          (a / keplerConicRadius a e f) ^ 6 *
            keplerTrueAnomalyDeriv n a e f * keplerMeanToTrueFactor a e f)) /
        avgGamma δ C e = avgMu n e := by
    rw [show (fun f : ℝ ↦ (a / keplerConicRadius a e f) ^ 6 *
          keplerTrueAnomalyDeriv n a e f * keplerMeanToTrueFactor a e f) =
        fun f : ℝ ↦ (a / keplerConicRadius a e f) ^ 6 * n by
      funext f; rw [mul_assoc, keplerTrueAnomalyDeriv_mul_keplerMeanToTrueFactor ha he0 he1],
      ← avgGamma_mul_avgMu_eq ha he0 he1 δ C n]
    have hg_ne : avgGamma δ C e ≠ 0 := by
      rw [avgGamma_def]
      exact mul_ne_zero (div_ne_zero hδC (Real.rpow_pos_of_pos (by nlinarith) _).ne')
        (poly_four_pos e).ne'
    exact mul_div_cancel_left₀ _ hg_ne
  rw [hrw δ₁ C₁ h₁, hrw δ₂ C₂ h₂]
  exact ⟨rfl, rfl⟩

/-- Distinct dissipative couplings produce distinct averaged damping coefficients:
$\bar{\gamma}_1 \neq \bar{\gamma}_2$ whenever $\delta_1 C_1 \neq \delta_2 C_2$ and $0 \le e < 1$
(`\label{app:gm}`, line 949). -/
theorem avgGamma_ne_of_mul_ne {δ₁ C₁ δ₂ C₂ e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (hne : δ₁ * C₁ ≠ δ₂ * C₂) : avgGamma δ₁ C₁ e ≠ avgGamma δ₂ C₂ e := by
  intro heq
  rw [avgGamma_def, avgGamma_def] at heq
  have hfac : (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) / (1 - e ^ 2) ^ ((9 : ℝ) / 2) ≠ 0 :=
    (div_pos (poly_four_pos e) (Real.rpow_pos_of_pos (by nlinarith) _)).ne'
  apply hne
  apply mul_right_cancel₀ hfac
  linarith [show δ₁ * C₁ / (1 - e ^ 2) ^ ((9 : ℝ) / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) =
      (δ₁ * C₁) * ((1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) / (1 - e ^ 2) ^ ((9 : ℝ) / 2)) by ring,
    show δ₂ * C₂ / (1 - e ^ 2) ^ ((9 : ℝ) / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) =
      (δ₂ * C₂) * ((1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) / (1 - e ^ 2) ^ ((9 : ℝ) / 2)) by ring]

/-- Instantiation of `avgGamma_ne_of_mul_ne` on `patroclusMenoetius` (`C₁ = 0.6 ≠ 0.4 = C₂`):
even with equal dissipation rates `δ ≠ 0`, `avgGamma δ C₁ e ≠ avgGamma δ C₂ e`. -/
theorem patroclusMenoetius_avgGamma_ne {δ e : ℝ} (hδ : δ ≠ 0) (he0 : 0 ≤ e) (he1 : e < 1) :
    avgGamma δ patroclusMenoetius.C₁ e ≠ avgGamma δ patroclusMenoetius.C₂ e :=
  avgGamma_ne_of_mul_ne he0 he1 fun h ↦ by
    have hc : patroclusMenoetius.C₁ = patroclusMenoetius.C₂ := mul_left_cancel₀ hδ h
    simp only [patroclusMenoetius_C₁, patroclusMenoetius_C₂] at hc
    norm_num at hc

/-- Unaveraged MacDonald tidal torque $-\delta C (a / r)^6 (\dot{\theta} - \dot{f})$
(`\eqref{diss}`, lines 372 and 374). -/
def macDonaldTorque (δ C a r θdot fdot : ℝ) : ℝ :=
  -δ * C * (a / r) ^ 6 * (θdot - fdot)

/-- Definitional expansion of `macDonaldTorque`. -/
theorem macDonaldTorque_def (δ C a r θdot fdot : ℝ) :
    macDonaldTorque δ C a r θdot fdot = -δ * C * (a / r) ^ 6 * (θdot - fdot) := rfl

/-- Period-averaged tidal torque $-\bar{\gamma} (\dot{\theta} - \bar{\mu})$ (`\eqref{eqall}`,
line 405). -/
def averagedTidalTorque (γbar μbar θdot : ℝ) : ℝ := -γbar * (θdot - μbar)

/-- Definitional expansion of `averagedTidalTorque`. -/
theorem averagedTidalTorque_def (γbar μbar θdot : ℝ) :
    averagedTidalTorque γbar μbar θdot = -γbar * (θdot - μbar) := rfl

/-- Zero damping yields zero averaged tidal torque (single-dissipative limit, line 398). -/
@[simp] theorem averagedTidalTorque_zero_damping (μbar θdot : ℝ) :
    averagedTidalTorque 0 μbar θdot = 0 := by
  rw [averagedTidalTorque_def]; ring

/-- **Exact period-averaging theorem** (`\eqref{diss}` to `\eqref{gm}`): averaging
`macDonaldTorque` with respect to $d\ell = \frac{d\ell}{df}\,df$ over $[0, 2\pi]$ at fixed
$\dot{\theta}$ produces `averagedTidalTorque (avgGamma δ C e) (avgMu n e) θdot`. -/
theorem averagedTidalTorque_eq_kepler_average {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (δ C n θdot : ℝ) :
    (1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
        macDonaldTorque δ C a (keplerConicRadius a e f) θdot (keplerTrueAnomalyDeriv n a e f) *
          keplerMeanToTrueFactor a e f =
      averagedTidalTorque (avgGamma δ C e) (avgMu n e) θdot := by
  have hint : (fun f : ℝ ↦
        macDonaldTorque δ C a (keplerConicRadius a e f) θdot (keplerTrueAnomalyDeriv n a e f) *
          keplerMeanToTrueFactor a e f) =
      fun f : ℝ ↦
        (-δ * C * θdot) * ((a / keplerConicRadius a e f) ^ 6 * keplerMeanToTrueFactor a e f) +
          (δ * C) * ((a / keplerConicRadius a e f) ^ 6 * n) := by
    funext f
    rw [macDonaldTorque_def]
    have hmul := keplerTrueAnomalyDeriv_mul_keplerMeanToTrueFactor ha he0 he1 n f
    calc -δ * C * (a / keplerConicRadius a e f) ^ 6 *
          (θdot - keplerTrueAnomalyDeriv n a e f) * keplerMeanToTrueFactor a e f
        = (-δ * C * θdot) * ((a / keplerConicRadius a e f) ^ 6 * keplerMeanToTrueFactor a e f) +
            (δ * C) * ((a / keplerConicRadius a e f) ^ 6 *
              (keplerTrueAnomalyDeriv n a e f * keplerMeanToTrueFactor a e f)) := by ring
      _ = _ := by rw [hmul]
  have h1e_pos : 0 < 1 - e ^ 2 := by nlinarith
  have hs_pos : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.mpr h1e_pos
  have hcont1 : Continuous fun f : ℝ ↦
      (a / keplerConicRadius a e f) ^ 6 * keplerMeanToTrueFactor a e f := by
    rw [show (fun f : ℝ ↦ (a / keplerConicRadius a e f) ^ 6 * keplerMeanToTrueFactor a e f) =
        fun f : ℝ ↦ (1 / (1 - e ^ 2) ^ ((9 : ℝ) / 2)) * (1 + e * Real.cos f) ^ 4 by
      funext f; rw [keplerMeanToTrueFactor_def]
      have hr := (keplerConicRadius_pos ha he0 he1 f).ne'
      calc (a / keplerConicRadius a e f) ^ 6 *
            (keplerConicRadius a e f ^ 2 / (a ^ 2 * Real.sqrt (1 - e ^ 2)))
          = ((1 + e * Real.cos f) / (1 - e ^ 2)) ^ 4 / Real.sqrt (1 - e ^ 2) := by
              rw [← div_keplerConicRadius_eq ha.ne' he0 he1 f]; field_simp [ha.ne', hr, hs_pos.ne']
        _ = (1 / (1 - e ^ 2) ^ ((9 : ℝ) / 2)) * (1 + e * Real.cos f) ^ 4 := by
              rw [rpow_nine_halves_eq h1e_pos]; field_simp [h1e_pos.ne', hs_pos.ne']]
    fun_prop
  have hcont2 : Continuous fun f : ℝ ↦ (a / keplerConicRadius a e f) ^ 6 * n := by
    rw [show (fun f : ℝ ↦ (a / keplerConicRadius a e f) ^ 6 * n) =
        fun f : ℝ ↦ (n / (1 - e ^ 2) ^ 6) * (1 + e * Real.cos f) ^ 6 by
      funext f; rw [div_keplerConicRadius_eq ha.ne' he0 he1 f, div_pow]; ring]
    fun_prop
  have hi1 : IntervalIntegrable (fun f : ℝ ↦
      (-δ * C * θdot) * ((a / keplerConicRadius a e f) ^ 6 * keplerMeanToTrueFactor a e f))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcont1).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun f : ℝ ↦
      (δ * C) * ((a / keplerConicRadius a e f) ^ 6 * n)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcont2).intervalIntegrable 0 (2 * Real.pi)
  rw [hint, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add,
    show (1 / (2 * Real.pi)) * ((-δ * C * θdot) * ∫ f in (0 : ℝ)..(2 * Real.pi),
          (a / keplerConicRadius a e f) ^ 6 * keplerMeanToTrueFactor a e f) =
        -(δ * C * ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
          (a / keplerConicRadius a e f) ^ 6 * keplerMeanToTrueFactor a e f)) * θdot by ring,
    ← avgGamma_eq_delta_mul_C_mul_average ha he0 he1 δ C,
    show (1 / (2 * Real.pi)) * ((δ * C) * ∫ f in (0 : ℝ)..(2 * Real.pi),
          (a / keplerConicRadius a e f) ^ 6 * n) =
        δ * C * ((1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
          (a / keplerConicRadius a e f) ^ 6 * n) by ring,
    ← avgGamma_mul_avgMu_eq ha he0 he1 δ C n, averagedTidalTorque_def]
  ring

/-- Dissipative Keplerian spin-spin equations of motion with MacDonald tidal torque
(`\eqref{diss}`, lines 370–375). -/
def IsDissipativeKeplerianSpinSpin (P : BinaryEllipsoids) (a δ₁ δ₂ : ℝ)
    (Vper : ℝ → ℝ → ℝ → ℝ) (r f θ₁ θ₂ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ∃ dV₁, HasDerivAt (fun θ ↦ Vper θ (θ₂ t) t) dV₁ (θ₁ t) ∧
    HasDerivAt (fun s ↦ P.C₁ * deriv θ₁ s)
      (-dV₁ + macDonaldTorque δ₁ P.C₁ a (r t) (deriv θ₁ t) (deriv f t)) t) ∧
  (∀ t : ℝ, ∃ dV₂, HasDerivAt (fun θ ↦ Vper (θ₁ t) θ t) dV₂ (θ₂ t) ∧
    HasDerivAt (fun s ↦ P.C₂ * deriv θ₂ s)
      (-dV₂ + macDonaldTorque δ₂ P.C₂ a (r t) (deriv θ₂ t) (deriv f t)) t)

/-- Definitional expansion of `IsDissipativeKeplerianSpinSpin`. -/
theorem isDissipativeKeplerianSpinSpin_def (P : BinaryEllipsoids) (a δ₁ δ₂ : ℝ)
    (Vper : ℝ → ℝ → ℝ → ℝ) (r f θ₁ θ₂ : ℝ → ℝ) :
    IsDissipativeKeplerianSpinSpin P a δ₁ δ₂ Vper r f θ₁ θ₂ =
      ((∀ t : ℝ, ∃ dV₁, HasDerivAt (fun θ ↦ Vper θ (θ₂ t) t) dV₁ (θ₁ t) ∧
        HasDerivAt (fun s ↦ P.C₁ * deriv θ₁ s)
          (-dV₁ + macDonaldTorque δ₁ P.C₁ a (r t) (deriv θ₁ t) (deriv f t)) t) ∧
      (∀ t : ℝ, ∃ dV₂, HasDerivAt (fun θ ↦ Vper (θ₁ t) θ t) dV₂ (θ₂ t) ∧
        HasDerivAt (fun s ↦ P.C₂ * deriv θ₂ s)
          (-dV₂ + macDonaldTorque δ₂ P.C₂ a (r t) (deriv θ₂ t) (deriv f t)) t)) := rfl

/-- Characterization of `IsDissipativeKeplerianSpinSpin`. -/
@[simp, grind =]
theorem isDissipativeKeplerianSpinSpin_iff (P : BinaryEllipsoids) (a δ₁ δ₂ : ℝ)
    (Vper : ℝ → ℝ → ℝ → ℝ) (r f θ₁ θ₂ : ℝ → ℝ) :
    IsDissipativeKeplerianSpinSpin P a δ₁ δ₂ Vper r f θ₁ θ₂ ↔
      (∀ t : ℝ, ∃ dV₁, HasDerivAt (fun θ ↦ Vper θ (θ₂ t) t) dV₁ (θ₁ t) ∧
        HasDerivAt (fun s ↦ P.C₁ * deriv θ₁ s)
          (-dV₁ + macDonaldTorque δ₁ P.C₁ a (r t) (deriv θ₁ t) (deriv f t)) t) ∧
      (∀ t : ℝ, ∃ dV₂, HasDerivAt (fun θ ↦ Vper (θ₁ t) θ t) dV₂ (θ₂ t) ∧
        HasDerivAt (fun s ↦ P.C₂ * deriv θ₂ s)
          (-dV₂ + macDonaldTorque δ₂ P.C₂ a (r t) (deriv θ₂ t) (deriv f t)) t) := Iff.rfl

/-- Averaged dissipative Keplerian spin-spin equations of motion (lines 404–405 and repaired
`\eqref{dissave}`): $C_j \ddot\theta_j + \partial_{\theta_j} V_{\mathrm{per}} =
-\bar\gamma_j (\dot\theta_j - \bar\mu_j)$. -/
def IsAveragedDissipativeSpinSpin (P : BinaryEllipsoids) (γbar₁ γbar₂ μbar₁ μbar₂ : ℝ)
    (Vper : ℝ → ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ∃ dV₁, HasDerivAt (fun θ ↦ Vper θ (θ₂ t) t) dV₁ (θ₁ t) ∧
    HasDerivAt (fun s ↦ P.C₁ * deriv θ₁ s)
      (-dV₁ + averagedTidalTorque γbar₁ μbar₁ (deriv θ₁ t)) t) ∧
  (∀ t : ℝ, ∃ dV₂, HasDerivAt (fun θ ↦ Vper (θ₁ t) θ t) dV₂ (θ₂ t) ∧
    HasDerivAt (fun s ↦ P.C₂ * deriv θ₂ s)
      (-dV₂ + averagedTidalTorque γbar₂ μbar₂ (deriv θ₂ t)) t)

/-- Definitional expansion of `IsAveragedDissipativeSpinSpin`. -/
theorem isAveragedDissipativeSpinSpin_def (P : BinaryEllipsoids) (γbar₁ γbar₂ μbar₁ μbar₂ : ℝ)
    (Vper : ℝ → ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    IsAveragedDissipativeSpinSpin P γbar₁ γbar₂ μbar₁ μbar₂ Vper θ₁ θ₂ =
      ((∀ t : ℝ, ∃ dV₁, HasDerivAt (fun θ ↦ Vper θ (θ₂ t) t) dV₁ (θ₁ t) ∧
        HasDerivAt (fun s ↦ P.C₁ * deriv θ₁ s)
          (-dV₁ + averagedTidalTorque γbar₁ μbar₁ (deriv θ₁ t)) t) ∧
      (∀ t : ℝ, ∃ dV₂, HasDerivAt (fun θ ↦ Vper (θ₁ t) θ t) dV₂ (θ₂ t) ∧
        HasDerivAt (fun s ↦ P.C₂ * deriv θ₂ s)
          (-dV₂ + averagedTidalTorque γbar₂ μbar₂ (deriv θ₂ t)) t)) := rfl

/-- Characterization of `IsAveragedDissipativeSpinSpin`. -/
@[simp, grind =]
theorem isAveragedDissipativeSpinSpin_iff (P : BinaryEllipsoids) (γbar₁ γbar₂ μbar₁ μbar₂ : ℝ)
    (Vper : ℝ → ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    IsAveragedDissipativeSpinSpin P γbar₁ γbar₂ μbar₁ μbar₂ Vper θ₁ θ₂ ↔
      (∀ t : ℝ, ∃ dV₁, HasDerivAt (fun θ ↦ Vper θ (θ₂ t) t) dV₁ (θ₁ t) ∧
        HasDerivAt (fun s ↦ P.C₁ * deriv θ₁ s)
          (-dV₁ + averagedTidalTorque γbar₁ μbar₁ (deriv θ₁ t)) t) ∧
      (∀ t : ℝ, ∃ dV₂, HasDerivAt (fun θ ↦ Vper (θ₁ t) θ t) dV₂ (θ₂ t) ∧
        HasDerivAt (fun s ↦ P.C₂ * deriv θ₂ s)
          (-dV₂ + averagedTidalTorque γbar₂ μbar₂ (deriv θ₂ t)) t) := Iff.rfl

/-- Joint non-vacuity witness for `\eqref{diss}` and `\eqref{eqall}` on `patroclusMenoetius`:
at circular orbit ($e = 0$, $n = 1$), synchronous rotation $\theta_1 = \theta_2 = \mathrm{id}$
solves both `IsDissipativeKeplerianSpinSpin` and `IsAveragedDissipativeSpinSpin` for all
$\delta_1, \delta_2$. -/
theorem patroclusMenoetius_dissipative_sync_witness (δ₁ δ₂ : ℝ) :
    let P := patroclusMenoetius
    let a : ℝ := 182 / 10
    let V₂ : ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ t ↦
      -(P.gravConst a * P.M₂ / (4 * a ^ 3)) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ₁ - 2 * t)) -
        (P.gravConst a * P.M₁ / (4 * a ^ 3)) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ₂ - 2 * t))
    IsDissipativeKeplerianSpinSpin P a δ₁ δ₂ V₂ (fun _ ↦ a) id id id ∧
      IsAveragedDissipativeSpinSpin P (avgGamma δ₁ P.C₁ 0) (avgGamma δ₂ P.C₂ 0)
        (avgMu 1 0) (avgMu 1 0) V₂ id id := by
  intro P a V₂
  have hid : (fun _ : ℝ ↦ (1 : ℝ)) = deriv (id : ℝ → ℝ) := funext fun s ↦ by simp
  have hd_const (C : ℝ) (t : ℝ) : HasDerivAt (fun s ↦ C * deriv (id : ℝ → ℝ) s) 0 t := by
    simpa [hid] using hasDerivAt_const t (C * 1)
  refine ⟨⟨fun t ↦ ⟨0, (spinOrbitV2_partial_zero P a t).1, ?_⟩,
      fun t ↦ ⟨0, (spinOrbitV2_partial_zero P a t).2, ?_⟩⟩,
    ⟨fun t ↦ ⟨0, (spinOrbitV2_partial_zero P a t).1, ?_⟩,
      fun t ↦ ⟨0, (spinOrbitV2_partial_zero P a t).2, ?_⟩⟩⟩
  · simpa [macDonaldTorque_def, ← hid] using hd_const P.C₁ t
  · simpa [macDonaldTorque_def, ← hid] using hd_const P.C₂ t
  · simpa [averagedTidalTorque_def, ← hid] using hd_const P.C₁ t
  · simpa [averagedTidalTorque_def, ← hid] using hd_const P.C₂ t

/-- General discrepancy lemma for printed `\eqref{dissave}` (line 388): whenever
$\bar\gamma_2 \neq 0$ and $\dot\theta_1 \neq \dot\theta_2$, the printed body-2 RHS
$-\bar\gamma_2 (\dot\theta_1 - \bar\mu_2)$ differs from the period-averaged body-2 MacDonald torque
$-\bar\gamma_2 (\dot\theta_2 - \bar\mu_2)$. -/
theorem dissave_body2_rhs_ne_averaged_torque (P : BinaryEllipsoids) {a e δ₂ n θdot₁ θdot₂ : ℝ}
    (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (hδ₂ : δ₂ ≠ 0) (hθ : θdot₁ ≠ θdot₂) :
    averagedTidalTorque (avgGamma δ₂ P.C₂ e) (avgMu n e) θdot₁ ≠
      (1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
        macDonaldTorque δ₂ P.C₂ a (keplerConicRadius a e f) θdot₂
          (keplerTrueAnomalyDeriv n a e f) * keplerMeanToTrueFactor a e f := by
  rw [averagedTidalTorque_eq_kepler_average ha he0 he1 δ₂ P.C₂ n θdot₂]
  intro heq
  rw [averagedTidalTorque_def, averagedTidalTorque_def] at heq
  have hγ : avgGamma δ₂ P.C₂ e ≠ 0 := by
    rw [avgGamma_def]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hδ₂ P.C₂_pos.ne')
      (Real.rpow_pos_of_pos (by nlinarith) _).ne') (poly_four_pos e).ne'
  have hsub : θdot₁ - avgMu n e = θdot₂ - avgMu n e :=
    neg_inj.mp (mul_left_cancel₀ (neg_ne_zero.mpr hγ) (by linarith))
  exact hθ (by linarith)

/-- Concrete `patroclusMenoetius` erratum witness for printed `\eqref{dissave}` (line 388):
at $a = 18.2$, $e = 1/10$, $\delta_2 = 1/1000$, $n = 1$, $\dot\theta_1 = 1$, $\dot\theta_2 = 3/2$,
the printed line-388 RHS $-\bar\gamma_2 (\dot\theta_1 - \bar\mu_2)$ differs strictly from the
period-averaged body-2 MacDonald torque $-\bar\gamma_2 (\dot\theta_2 - \bar\mu_2)$. -/
theorem dissave_body2_erratum_witness :
    let P := patroclusMenoetius
    let a : ℝ := 182 / 10
    let e : ℝ := 1 / 10
    let δ₂ : ℝ := 1 / 1000
    let γbar₂ := avgGamma δ₂ P.C₂ e
    let μbar₂ := avgMu 1 e
    averagedTidalTorque γbar₂ μbar₂ 1 ≠ averagedTidalTorque γbar₂ μbar₂ (3 / 2) ∧
      averagedTidalTorque γbar₂ μbar₂ (3 / 2) =
        (1 / (2 * Real.pi)) * ∫ f in (0 : ℝ)..(2 * Real.pi),
          macDonaldTorque δ₂ P.C₂ a (keplerConicRadius a e f) (3 / 2)
            (keplerTrueAnomalyDeriv 1 a e f) * keplerMeanToTrueFactor a e f := by
  intro P a e δ₂ γbar₂ μbar₂
  have havg := averagedTidalTorque_eq_kepler_average (a := a) (e := e)
    (by norm_num [a]) (by norm_num [e]) (by norm_num [e]) δ₂ P.C₂ 1 (3 / 2)
  have hne := dissave_body2_rhs_ne_averaged_torque P (a := a) (e := e) (δ₂ := δ₂) (n := 1)
    (θdot₁ := 1) (θdot₂ := 3 / 2) (by norm_num [a]) (by norm_num [e]) (by norm_num [e])
    (by norm_num [δ₂]) (by norm_num)
  rw [havg] at hne
  exact ⟨hne, havg.symm⟩

end Papers.arxiv_2510_21953
