module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili and Samad Noeiaghdam,
   "A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite
   Beams", arXiv:2509.11946 (v1), https://arxiv.org/abs/2509.11946v1. Original paper copyright (c)
   2025 Maryam Jalili and Samad Noeiaghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and derivations formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Material Homogenization, Sectional Stiffnesses, and Frequency Sensitivity for CNTRC Beams

This module formalizes the micromechanical homogenization, through-thickness sectional integration,
functionally graded stiffness enhancement, and interfacial load-transfer frequency sensitivity of
carbon nanotube-reinforced composite (CNTRC) Euler--Bernoulli beams from Maryam Jalili and Samad
Noeiaghdam, *A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced
Composite Beams* (`arXiv:2509.11946v1`).

## Main declarations

- **Constituent materials and beam cross-sections**:
  - `ConstituentMaterial`, `ConstituentMaterial.IsPhysical`: matrix and
    carbon-nanotube moduli, densities, and interfacial load-transfer efficiency $\eta_E \in (0, 1]$.
  - `BeamSection`, `BeamSection.IsPositive`,
    `BeamSection.IsSlender`: rectangular beam geometry and Euler--Bernoulli
    slenderness regime $L / h \ge 10$.
  - `referenceMaterial`, `referenceBeamSection`,
    `isPhysical_referenceMaterial`, `isSlender_referenceBeamSection`,
    `rectArea_referenceBeamSection`,
    `rectMomentInertia_referenceBeamSection`: concrete SWCNT/polyimide reference
    configuration with $L / h = 100$, $A = 2 \times 10^{-5}\,\mathrm{m}^2$, and
    $I = \frac{20}{3} \times 10^{-12}\,\mathrm{m}^4$.
- **Modified rule-of-mixtures homogenization**:
  - `effectiveModulus`, `effectiveDensity`,
    `IsVolumeFractionOn`, `uniformDistribution`: local effective
    modulus $E_{\mathrm{eff}}(\bar{z})$ and density $\rho_{\mathrm{eff}}(\bar{z})$ together with
    positivity, unreinforced matrix limits, and monotonicity in $\eta_E$ and $V_{\mathrm{CNT}}$.
- **Sectional stiffnesses and symmetric functionally graded enhancement**:
  - `rectArea`, `rectMomentInertia`, `axialStiffness`,
    `bendingStiffness`, `linearMassDensity`: through-thickness integral
    definitions of $EA$, $EI$, and $\rho A$, rectangular section evaluations, uniform-distribution
    reductions $EA = E_{\mathrm{eff}} A$, $EI = E_{\mathrm{eff}} I$, and
    $\rho A = \rho_{\mathrm{eff}} A$, plus strict positivity on admissible volume-fraction
    distributions.
  - `fgSymmetricDistribution`,
    `isVolumeFractionOn_fgSymmetricDistribution`,
    `average_fgSymmetricDistribution`,
    `axialStiffness_fgSymmetricDistribution`,
    `linearMassDensity_fgSymmetricDistribution`,
    `bendingStiffness_fgSymmetricDistribution`,
    `bendingStiffness_uniformDistribution_lt_fgSymmetricDistribution`,
    `bendingStiffness_fgSymmetricDistribution_strictMono`: symmetric outer-face
    graded CNT distributions conserving average volume fraction, linear mass density, and axial
    stiffness while strictly enhancing bending stiffness for every gradation order $k \ge 1$.
- **Reference frequency and interfacial efficiency sensitivity**:
  - `referenceFrequency`, `udReferenceFrequency`,
    `udReferenceFrequency_pos`: dimensional reference frequency
    $f_{\mathrm{ref}} = \frac{1}{2\pi}\sqrt{EI / (\rho A L^4)}$.
  - `hasDerivAt_log_udReferenceFrequency_efficiency`: exact logarithmic sensitivity
    $\partial \ln f / \partial \eta_E = \frac{1}{2} V_{\mathrm{CNT}} E_{\mathrm{CNT}} /
    E_{\mathrm{eff}}(\eta_E)$ for uniform CNTRC beams.
  - `effectiveModulus_worked_example`,
    `udReferenceFrequency_ratio_worked_example`,
    `udReferenceFrequency_ratio_referenceMaterial`,
    `sqrt_worked_frequency_ratio_bounds`: worked interfacial-efficiency comparison at
    $V_{\mathrm{CNT}} = 1/5$ yielding exact ratio $\sqrt{203 / 78} \in (1.613, 1.614)$.
  - `strictMonoOn_udReferenceFrequency_ratio`,
    `strictMonoOn_udReferenceFrequency_ratio_referenceMaterial`: strict monotonicity
    of the normalized linear fundamental frequency with respect to CNT volume fraction on $[0, 1]$.

## Source correspondence

- `\label{sec:assumptions}` (Section 2.1): `ConstituentMaterial.IsPhysical`,
  `BeamSection.IsSlender`.
- `\label{eq:Eeff_local}` (Eq. 1): `effectiveModulus`.
- `\label{eq:rhoeff_local}` (Eq. 2): `effectiveDensity`.
- `\label{eq:sectional}` (Eq. 3): `axialStiffness`, `bendingStiffness`,
  `linearMassDensity`, `axialStiffness_uniformDistribution`,
  `bendingStiffness_uniformDistribution`,
  `linearMassDensity_uniformDistribution`.
- `\label{eq:freq_sens}` (Eq. 4 and Section 2.3 worked example):
  `hasDerivAt_log_udReferenceFrequency_efficiency`,
  `effectiveModulus_worked_example`,
  `udReferenceFrequency_ratio_worked_example`,
  `sqrt_worked_frequency_ratio_bounds`.
- `\label{eq:freq_ref}` (Eq. 13): `referenceFrequency`,
  `udReferenceFrequency`.
- `\label{tab:material-properties}` (Table 4, Section 4.1): `referenceMaterial`,
  `referenceBeamSection`, `isPhysical_referenceMaterial`,
  `isSlender_referenceBeamSection`, `rectArea_referenceBeamSection`,
  `rectMomentInertia_referenceBeamSection`.
- `\label{sec:cnt_distribution}` and `\label{tab:distribution_performance}` (Section 4.6, Table 6):
  `fgSymmetricDistribution`,
  `isVolumeFractionOn_fgSymmetricDistribution_one_tenth`,
  `bendingStiffness_fgSymmetricDistribution`,
  `bendingStiffness_uniformDistribution_lt_fgSymmetricDistribution`.
- `\label{sec:sensitivity}` (Section 4.7): `strictMono_effectiveModulus_efficiency`,
  `strictMonoOn_udReferenceFrequency_ratio`.

## Formalization Notes

None. Note that Eq. (4) writes $\approx$ for the logarithmic derivative of
a uniform-distribution linear frequency because nonlinear mode-shape and amplitude corrections are
omitted in the linear scaling motivation; for `udReferenceFrequency` the identity holds
with exact equality (`hasDerivAt_log_udReferenceFrequency_efficiency`). In Table 4, the reported
second moment of area
$I = (6.7 \pm 1.1) \times 10^{-12}\,\mathrm{m}^4$ is the two-significant-figure rounding of the
exact rectangular value $b h^3 / 12 = \frac{20}{3} \times 10^{-12}\,\mathrm{m}^4$.
-/

@[expose] public section

namespace Papers.arxiv_2509_11946

/-! ### 1. Constituent Material and Beam Section Carriers -/

/-- Micromechanical constituent properties of a carbon nanotube-reinforced composite beam:
matrix Young's modulus $E_m$, matrix mass density $\rho_m$, carbon-nanotube Young's modulus
$E_{\mathrm{CNT}}$, carbon-nanotube mass density $\rho_{\mathrm{CNT}}$, and phenomenological
interfacial load-transfer efficiency $\eta_E$. -/
@[ext]
structure ConstituentMaterial where
  /-- Young's modulus $E_m$ of the isotropic matrix phase (in $\mathrm{Pa}$). -/
  matrixModulus : ℝ
  /-- Mass density $\rho_m$ of the isotropic matrix phase (in $\mathrm{kg}/\mathrm{m}^3$). -/
  matrixDensity : ℝ
  /-- Axial Young's modulus $E_{\mathrm{CNT}}$ of the carbon-nanotube reinforcement
  (in $\mathrm{Pa}$). -/
  cntModulus : ℝ
  /-- Mass density $\rho_{\mathrm{CNT}}$ of the carbon-nanotube reinforcement
  (in $\mathrm{kg}/\mathrm{m}^3$). -/
  cntDensity : ℝ
  /-- Interfacial load-transfer efficiency parameter $\eta_E$ accounting for CNT waviness,
  agglomeration, and imperfect interfacial shear transfer. -/
  efficiency : ℝ

/-- Physical admissibility of constituent material constants: strictly positive constituent moduli
and mass densities together with interfacial efficiency $\eta_E \in (0, 1]$. -/
def ConstituentMaterial.IsPhysical (m : ConstituentMaterial) : Prop :=
  0 < m.matrixModulus ∧ 0 < m.matrixDensity ∧ 0 < m.cntModulus ∧
    0 < m.cntDensity ∧ 0 < m.efficiency ∧ m.efficiency ≤ 1

theorem ConstituentMaterial.isPhysical_def (m : ConstituentMaterial) :
    m.IsPhysical = (0 < m.matrixModulus ∧ 0 < m.matrixDensity ∧ 0 < m.cntModulus ∧
      0 < m.cntDensity ∧ 0 < m.efficiency ∧ m.efficiency ≤ 1) :=
  rfl

@[simp, grind =]
theorem ConstituentMaterial.isPhysical_iff (m : ConstituentMaterial) :
    m.IsPhysical ↔ 0 < m.matrixModulus ∧ 0 < m.matrixDensity ∧ 0 < m.cntModulus ∧
      0 < m.cntDensity ∧ 0 < m.efficiency ∧ m.efficiency ≤ 1 :=
  Iff.rfl

/-- Geometric dimensions of a single-span rectangular beam of span length $L$, cross-sectional
width $b$, and total thickness $h$ over $\bar{z} \in [-h/2, h/2]$. -/
@[ext]
structure BeamSection where
  /-- Span length $L$ of the beam (in $\mathrm{m}$). -/
  length : ℝ
  /-- Cross-sectional width $b$ of the rectangular beam (in $\mathrm{m}$). -/
  width : ℝ
  /-- Cross-sectional thickness $h$ of the rectangular beam (in $\mathrm{m}$). -/
  thickness : ℝ

/-- Strict positivity of all three beam dimensions $L > 0$, $b > 0$, and $h > 0$. -/
def BeamSection.IsPositive (s : BeamSection) : Prop :=
  0 < s.length ∧ 0 < s.width ∧ 0 < s.thickness

theorem BeamSection.isPositive_def (s : BeamSection) :
    s.IsPositive = (0 < s.length ∧ 0 < s.width ∧ 0 < s.thickness) :=
  rfl

@[simp, grind =]
theorem BeamSection.isPositive_iff (s : BeamSection) :
    s.IsPositive ↔ 0 < s.length ∧ 0 < s.width ∧ 0 < s.thickness :=
  Iff.rfl

/-- Euler--Bernoulli slenderness condition requiring strictly positive dimensions and aspect ratio
$L / h \ge 10$, under which transverse shear deformation and rotary inertia are neglected. -/
def BeamSection.IsSlender (s : BeamSection) : Prop :=
  s.IsPositive ∧ 10 ≤ s.length / s.thickness

theorem BeamSection.isSlender_def (s : BeamSection) :
    s.IsSlender = (s.IsPositive ∧ 10 ≤ s.length / s.thickness) :=
  rfl

@[simp, grind =]
theorem BeamSection.isSlender_iff (s : BeamSection) :
    s.IsSlender ↔ s.IsPositive ∧ 10 ≤ s.length / s.thickness :=
  Iff.rfl

/-- Every slender rectangular beam section has strictly positive dimensions. -/
theorem BeamSection.IsSlender.isPositive {s : BeamSection} (hs : s.IsSlender) : s.IsPositive :=
  hs.1

/-- Reference SWCNT/polyimide constituent material mean values in SI units:
$E_m = 3.0\,\mathrm{GPa}$, $\rho_m = 1200\,\mathrm{kg}/\mathrm{m}^3$,
$E_{\mathrm{CNT}} = 1.00\,\mathrm{TPa}$, $\rho_{\mathrm{CNT}} = 1400\,\mathrm{kg}/\mathrm{m}^3$,
and $\eta_E = 0.80$. -/
noncomputable def referenceMaterial : ConstituentMaterial where
  matrixModulus := 3 * 10 ^ 9
  matrixDensity := 1200
  cntModulus := 10 ^ 12
  cntDensity := 1400
  efficiency := 4 / 5

theorem referenceMaterial_def :
    referenceMaterial =
      { matrixModulus := 3 * 10 ^ 9
        matrixDensity := 1200
        cntModulus := 10 ^ 12
        cntDensity := 1400
        efficiency := 4 / 5 } :=
  rfl

@[simp, grind =]
theorem referenceMaterial_matrixModulus : referenceMaterial.matrixModulus = 3 * 10 ^ 9 := rfl

@[simp, grind =]
theorem referenceMaterial_matrixDensity : referenceMaterial.matrixDensity = 1200 := rfl

@[simp, grind =]
theorem referenceMaterial_cntModulus : referenceMaterial.cntModulus = 10 ^ 12 := rfl

@[simp, grind =]
theorem referenceMaterial_cntDensity : referenceMaterial.cntDensity = 1400 := rfl

@[simp, grind =]
theorem referenceMaterial_efficiency : referenceMaterial.efficiency = 4 / 5 := rfl

/-- The reference SWCNT/polyimide material satisfies all physical positivity and efficiency
bounds. -/
theorem isPhysical_referenceMaterial : referenceMaterial.IsPhysical := by
  rw [ConstituentMaterial.isPhysical_iff]
  norm_num

/-- In the reference SWCNT/polyimide composite, the efficiency-weighted nanotube modulus
$\eta_E E_{\mathrm{CNT}} = 800\,\mathrm{GPa}$ strictly exceeds the matrix modulus
$E_m = 3\,\mathrm{GPa}$. -/
theorem matrixModulus_lt_efficiency_mul_cntModulus_referenceMaterial :
    referenceMaterial.matrixModulus <
      referenceMaterial.efficiency * referenceMaterial.cntModulus := by
  norm_num

/-- In the reference SWCNT/polyimide composite, the constituent density ratio
$\rho_{\mathrm{CNT}} / \rho_m = 7 / 6$ is strictly smaller than the efficiency-weighted modulus
ratio $\eta_E E_{\mathrm{CNT}} / E_m = 800 / 3$. -/
theorem density_ratio_lt_modulus_ratio_referenceMaterial :
    referenceMaterial.cntDensity / referenceMaterial.matrixDensity <
      referenceMaterial.efficiency * referenceMaterial.cntModulus /
        referenceMaterial.matrixModulus := by
  norm_num

/-- Reference rectangular beam mean geometry in SI units: $L = 0.200\,\mathrm{m}$,
$b = 0.0100\,\mathrm{m}$, and $h = 0.0020\,\mathrm{m}$. -/
noncomputable def referenceBeamSection : BeamSection where
  length := 1 / 5
  width := 1 / 100
  thickness := 1 / 500

theorem referenceBeamSection_def :
    referenceBeamSection =
      { length := 1 / 5
        width := 1 / 100
        thickness := 1 / 500 } :=
  rfl

@[simp, grind =]
theorem referenceBeamSection_length : referenceBeamSection.length = 1 / 5 := rfl

@[simp, grind =]
theorem referenceBeamSection_width : referenceBeamSection.width = 1 / 100 := rfl

@[simp, grind =]
theorem referenceBeamSection_thickness : referenceBeamSection.thickness = 1 / 500 := rfl

/-- The reference beam cross-section has strictly positive length, width, and thickness. -/
theorem isPositive_referenceBeamSection : referenceBeamSection.IsPositive := by
  rw [BeamSection.isPositive_iff]
  norm_num

/-- The reference beam has exact slenderness ratio $L / h = 100$. -/
theorem slenderness_referenceBeamSection :
    referenceBeamSection.length / referenceBeamSection.thickness = 100 := by
  norm_num

/-- The reference beam satisfies the Euler--Bernoulli slenderness criterion $L / h = 100 \ge 10$. -/
theorem isSlender_referenceBeamSection : referenceBeamSection.IsSlender := by
  rw [BeamSection.isSlender_iff]
  refine ⟨isPositive_referenceBeamSection, ?_⟩
  norm_num

/-! ### 2. Modified Rule-of-Mixtures Homogenization -/

/-- Local effective Young's modulus through the thickness coordinate $\bar{z}$ under the modified
rule of mixtures:
$E_{\mathrm{eff}}(\bar{z}) = \eta_E V_{\mathrm{CNT}}(\bar{z}) E_{\mathrm{CNT}} +
(1 - V_{\mathrm{CNT}}(\bar{z})) E_m$. -/
noncomputable def effectiveModulus (m : ConstituentMaterial) (v : ℝ → ℝ) (z : ℝ) : ℝ :=
  m.efficiency * v z * m.cntModulus + (1 - v z) * m.matrixModulus

theorem effectiveModulus_def (m : ConstituentMaterial) (v : ℝ → ℝ) (z : ℝ) :
    effectiveModulus m v z =
      m.efficiency * v z * m.cntModulus + (1 - v z) * m.matrixModulus :=
  rfl

/-- Local effective mass density through the thickness coordinate $\bar{z}$ under the rule of
mixtures:
$\rho_{\mathrm{eff}}(\bar{z}) = V_{\mathrm{CNT}}(\bar{z}) \rho_{\mathrm{CNT}} +
(1 - V_{\mathrm{CNT}}(\bar{z})) \rho_m$. -/
noncomputable def effectiveDensity (m : ConstituentMaterial) (v : ℝ → ℝ) (z : ℝ) : ℝ :=
  v z * m.cntDensity + (1 - v z) * m.matrixDensity

theorem effectiveDensity_def (m : ConstituentMaterial) (v : ℝ → ℝ) (z : ℝ) :
    effectiveDensity m v z = v z * m.cntDensity + (1 - v z) * m.matrixDensity :=
  rfl

/-- Admissibility of a through-thickness CNT volume-fraction distribution $V_{\mathrm{CNT}}$ on the
beam thickness interval $[-h/2, h/2]$: continuity on $[-h/2, h/2]$ and pointwise bounds
$0 \le V_{\mathrm{CNT}}(\bar{z}) \le 1$. -/
def IsVolumeFractionOn (s : BeamSection) (v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Set.Icc (-s.thickness / 2) (s.thickness / 2)) ∧
    ∀ z ∈ Set.Icc (-s.thickness / 2) (s.thickness / 2), 0 ≤ v z ∧ v z ≤ 1

theorem isVolumeFractionOn_def (s : BeamSection) (v : ℝ → ℝ) :
    IsVolumeFractionOn s v =
      (ContinuousOn v (Set.Icc (-s.thickness / 2) (s.thickness / 2)) ∧
        ∀ z ∈ Set.Icc (-s.thickness / 2) (s.thickness / 2), 0 ≤ v z ∧ v z ≤ 1) :=
  rfl

@[simp, grind =]
theorem isVolumeFractionOn_iff (s : BeamSection) (v : ℝ → ℝ) :
    IsVolumeFractionOn s v ↔
      ContinuousOn v (Set.Icc (-s.thickness / 2) (s.thickness / 2)) ∧
        ∀ z ∈ Set.Icc (-s.thickness / 2) (s.thickness / 2), 0 ≤ v z ∧ v z ≤ 1 :=
  Iff.rfl

/-- Spatially uniform CNT volume-fraction distribution $V_{\mathrm{CNT}}(\bar{z}) = v_0$. -/
def uniformDistribution (v₀ : ℝ) : ℝ → ℝ := fun _ ↦ v₀

theorem uniformDistribution_def (v₀ : ℝ) : uniformDistribution v₀ = fun _ ↦ v₀ := rfl

@[simp, grind =]
theorem uniformDistribution_apply (v₀ z : ℝ) : uniformDistribution v₀ z = v₀ := rfl

/-- A constant volume fraction $v_0 \in [0, 1]$ defines an admissible through-thickness volume
fraction distribution on any beam cross-section. -/
theorem isVolumeFractionOn_uniformDistribution {s : BeamSection} {v₀ : ℝ}
    (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1) :
    IsVolumeFractionOn s (uniformDistribution v₀) :=
  ⟨continuousOn_const, fun _ _ ↦ ⟨hv₀, hv₁⟩⟩

@[simp, grind =]
theorem effectiveModulus_uniformDistribution (m : ConstituentMaterial) (v₀ z : ℝ) :
    effectiveModulus m (uniformDistribution v₀) z =
      m.efficiency * v₀ * m.cntModulus + (1 - v₀) * m.matrixModulus :=
  rfl

@[simp, grind =]
theorem effectiveDensity_uniformDistribution (m : ConstituentMaterial) (v₀ z : ℝ) :
    effectiveDensity m (uniformDistribution v₀) z =
      v₀ * m.cntDensity + (1 - v₀) * m.matrixDensity :=
  rfl

/-- Under physical constituent parameters and a local volume fraction $v(\bar{z}) \in [0, 1]$,
the homogenized modulus $E_{\mathrm{eff}}(\bar{z})$ is strictly positive. -/
theorem effectiveModulus_pos {m : ConstituentMaterial} {v : ℝ → ℝ} {z : ℝ}
    (hm : m.IsPhysical) (hv₀ : 0 ≤ v z) (hv₁ : v z ≤ 1) :
    0 < effectiveModulus m v z := by
  rcases hm with ⟨hEm, -, hEc, -, hη, -⟩
  rw [effectiveModulus_def]
  have h1 : 0 ≤ m.efficiency * v z * m.cntModulus := by positivity
  have h2 : 0 ≤ (1 - v z) * m.matrixModulus := mul_nonneg (sub_nonneg.mpr hv₁) hEm.le
  rcases eq_or_lt_of_le hv₀ with hv_zero | hv_pos
  · rw [← hv_zero]
    linarith
  · have h1_pos : 0 < m.efficiency * v z * m.cntModulus := by positivity
    linarith

/-- Under physical constituent parameters and a local volume fraction $v(\bar{z}) \in [0, 1]$,
the homogenized density $\rho_{\mathrm{eff}}(\bar{z})$ is strictly positive. -/
theorem effectiveDensity_pos {m : ConstituentMaterial} {v : ℝ → ℝ} {z : ℝ}
    (hm : m.IsPhysical) (hv₀ : 0 ≤ v z) (hv₁ : v z ≤ 1) :
    0 < effectiveDensity m v z := by
  rcases hm with ⟨-, hρm, -, hρc, -, -⟩
  rw [effectiveDensity_def]
  have h1 : 0 ≤ v z * m.cntDensity := mul_nonneg hv₀ hρc.le
  have h2 : 0 ≤ (1 - v z) * m.matrixDensity := mul_nonneg (sub_nonneg.mpr hv₁) hρm.le
  rcases eq_or_lt_of_le hv₀ with hv_zero | hv_pos
  · rw [← hv_zero]
    linarith
  · have h1_pos : 0 < v z * m.cntDensity := mul_pos hv_pos hρc
    linarith

/-- At any point where the CNT volume fraction vanishes, the homogenized modulus reduces to the
pure matrix modulus $E_m$. -/
theorem effectiveModulus_of_apply_eq_zero {m : ConstituentMaterial} {v : ℝ → ℝ} {z : ℝ}
    (hz : v z = 0) :
    effectiveModulus m v z = m.matrixModulus := by
  rw [effectiveModulus_def, hz]
  ring

/-- At any point where the CNT volume fraction vanishes, the homogenized density reduces to the
pure matrix density $\rho_m$. -/
theorem effectiveDensity_of_apply_eq_zero {m : ConstituentMaterial} {v : ℝ → ℝ} {z : ℝ}
    (hz : v z = 0) :
    effectiveDensity m v z = m.matrixDensity := by
  rw [effectiveDensity_def, hz]
  ring

/-- Continuity of the homogenized modulus $E_{\mathrm{eff}}$ across $[-h/2, h/2]$ for any
admissible through-thickness CNT volume-fraction distribution. -/
theorem continuousOn_effectiveModulus {m : ConstituentMaterial} {s : BeamSection} {v : ℝ → ℝ}
    (hv : IsVolumeFractionOn s v) :
    ContinuousOn (effectiveModulus m v) (Set.Icc (-s.thickness / 2) (s.thickness / 2)) := by
  have hmul1 : ContinuousOn (fun z ↦ m.efficiency * v z * m.cntModulus)
      (Set.Icc (-s.thickness / 2) (s.thickness / 2)) :=
    (continuousOn_const.mul hv.1).mul continuousOn_const
  have hmul2 : ContinuousOn (fun z ↦ (1 - v z) * m.matrixModulus)
      (Set.Icc (-s.thickness / 2) (s.thickness / 2)) :=
    (continuousOn_const.sub hv.1).mul continuousOn_const
  exact hmul1.add hmul2

/-- Continuity of the homogenized density $\rho_{\mathrm{eff}}$ across $[-h/2, h/2]$ for any
admissible through-thickness CNT volume-fraction distribution. -/
theorem continuousOn_effectiveDensity {m : ConstituentMaterial} {s : BeamSection} {v : ℝ → ℝ}
    (hv : IsVolumeFractionOn s v) :
    ContinuousOn (effectiveDensity m v) (Set.Icc (-s.thickness / 2) (s.thickness / 2)) :=
  (hv.1.mul continuousOn_const).add ((continuousOn_const.sub hv.1).mul continuousOn_const)

/-- Monotonicity of $E_{\mathrm{eff}}(\bar{z})$ with respect to the interfacial efficiency
parameter $\eta_E$ when $E_{\mathrm{CNT}} \ge 0$ and $V_{\mathrm{CNT}}(\bar{z}) \ge 0$. -/
theorem monotone_effectiveModulus_efficiency (m : ConstituentMaterial) {v : ℝ → ℝ} {z : ℝ}
    (hcnt : 0 ≤ m.cntModulus) (hv : 0 ≤ v z) :
    Monotone (fun η ↦ effectiveModulus { m with efficiency := η } v z) := by
  intro η₁ η₂ hη
  dsimp only [effectiveModulus]
  have hprod : 0 ≤ v z * m.cntModulus := mul_nonneg hv hcnt
  nlinarith

/-- Strict monotonicity of $E_{\mathrm{eff}}(\bar{z})$ with respect to the interfacial efficiency
parameter $\eta_E$ whenever $E_{\mathrm{CNT}} > 0$ and $V_{\mathrm{CNT}}(\bar{z}) > 0$. -/
theorem strictMono_effectiveModulus_efficiency (m : ConstituentMaterial) {v : ℝ → ℝ} {z : ℝ}
    (hcnt : 0 < m.cntModulus) (hv : 0 < v z) :
    StrictMono (fun η ↦ effectiveModulus { m with efficiency := η } v z) := by
  intro η₁ η₂ hη
  dsimp only [effectiveModulus]
  have hprod : 0 < v z * m.cntModulus := mul_pos hv hcnt
  nlinarith

/-- Monotonicity of $E_{\mathrm{eff}}(\bar{z})$ with respect to the local CNT volume fraction
$V_{\mathrm{CNT}}(\bar{z})$ whenever the effective reinforcement modulus $\eta_E E_{\mathrm{CNT}}$
is at least the matrix modulus $E_m$. -/
theorem effectiveModulus_le_effectiveModulus_of_le (m : ConstituentMaterial) {v₁ v₂ : ℝ → ℝ}
    {z : ℝ} (hmod : m.matrixModulus ≤ m.efficiency * m.cntModulus) (hv : v₁ z ≤ v₂ z) :
    effectiveModulus m v₁ z ≤ effectiveModulus m v₂ z := by
  rw [effectiveModulus_def, effectiveModulus_def]
  nlinarith

/-- Strict monotonicity of $E_{\mathrm{eff}}(\bar{z})$ with respect to the local CNT volume
fraction $V_{\mathrm{CNT}}(\bar{z})$ whenever $\eta_E E_{\mathrm{CNT}} > E_m$. -/
theorem effectiveModulus_lt_effectiveModulus_of_lt (m : ConstituentMaterial) {v₁ v₂ : ℝ → ℝ}
    {z : ℝ} (hmod : m.matrixModulus < m.efficiency * m.cntModulus) (hv : v₁ z < v₂ z) :
    effectiveModulus m v₁ z < effectiveModulus m v₂ z := by
  rw [effectiveModulus_def, effectiveModulus_def]
  nlinarith

/-! ### 3. Sectional Properties and Functionally Graded Stiffness Enhancement -/

/-- Cross-sectional area $A = b h$ of a rectangular beam cross-section. -/
noncomputable def rectArea (s : BeamSection) : ℝ :=
  s.width * s.thickness

theorem rectArea_def (s : BeamSection) : rectArea s = s.width * s.thickness := rfl

/-- Second moment of area $I = b h^3 / 12$ of a rectangular beam cross-section about its mid-plane
$\bar{z} = 0$. -/
noncomputable def rectMomentInertia (s : BeamSection) : ℝ :=
  s.width * s.thickness ^ 3 / 12

theorem rectMomentInertia_def (s : BeamSection) :
    rectMomentInertia s = s.width * s.thickness ^ 3 / 12 :=
  rfl

/-- Strict positivity of the rectangular cross-sectional area $A = b h > 0$. -/
theorem rectArea_pos {s : BeamSection} (hs : s.IsPositive) : 0 < rectArea s := by
  rw [rectArea_def]
  exact mul_pos hs.2.1 hs.2.2

/-- Strict positivity of the rectangular second moment of area $I = b h^3 / 12 > 0$. -/
theorem rectMomentInertia_pos {s : BeamSection} (hs : s.IsPositive) : 0 < rectMomentInertia s := by
  rcases hs with ⟨-, hb, hh⟩
  rw [rectMomentInertia_def]
  positivity

/-- The reference beam cross-section has area $A = 2 \times 10^{-5}\,\mathrm{m}^2$. -/
theorem rectArea_referenceBeamSection :
    rectArea referenceBeamSection = 2 * (10 : ℝ) ^ (-5 : ℤ) := by
  rw [rectArea_def]
  norm_num

/-- The reference beam cross-section has exact second moment of area
$I = \frac{20}{3} \times 10^{-12}\,\mathrm{m}^4$. -/
theorem rectMomentInertia_referenceBeamSection :
    rectMomentInertia referenceBeamSection = (20 / 3) * (10 : ℝ) ^ (-12 : ℤ) := by
  rw [rectMomentInertia_def]
  norm_num

/-- Effective axial stiffness $EA = \int_{-h/2}^{h/2} b\,E_{\mathrm{eff}}(\bar{z})\,d\bar{z}$ of a
rectangular CNTRC beam cross-section. -/
noncomputable def axialStiffness (m : ConstituentMaterial) (s : BeamSection) (v : ℝ → ℝ) : ℝ :=
  ∫ z in (-s.thickness / 2)..(s.thickness / 2), s.width * effectiveModulus m v z

theorem axialStiffness_def (m : ConstituentMaterial) (s : BeamSection) (v : ℝ → ℝ) :
    axialStiffness m s v =
      ∫ z in (-s.thickness / 2)..(s.thickness / 2), s.width * effectiveModulus m v z :=
  rfl

/-- Effective bending stiffness
$EI = \int_{-h/2}^{h/2} b\,E_{\mathrm{eff}}(\bar{z})\,\bar{z}^2\,d\bar{z}$ of a rectangular CNTRC
beam cross-section. -/
noncomputable def bendingStiffness (m : ConstituentMaterial) (s : BeamSection) (v : ℝ → ℝ) : ℝ :=
  ∫ z in (-s.thickness / 2)..(s.thickness / 2), s.width * effectiveModulus m v z * z ^ 2

theorem bendingStiffness_def (m : ConstituentMaterial) (s : BeamSection) (v : ℝ → ℝ) :
    bendingStiffness m s v =
      ∫ z in (-s.thickness / 2)..(s.thickness / 2), s.width * effectiveModulus m v z * z ^ 2 :=
  rfl

/-- Effective mass per unit length
$\rho A = \int_{-h/2}^{h/2} b\,\rho_{\mathrm{eff}}(\bar{z})\,d\bar{z}$ of a rectangular CNTRC beam
cross-section. -/
noncomputable def linearMassDensity (m : ConstituentMaterial) (s : BeamSection) (v : ℝ → ℝ) : ℝ :=
  ∫ z in (-s.thickness / 2)..(s.thickness / 2), s.width * effectiveDensity m v z

theorem linearMassDensity_def (m : ConstituentMaterial) (s : BeamSection) (v : ℝ → ℝ) :
    linearMassDensity m s v =
      ∫ z in (-s.thickness / 2)..(s.thickness / 2), s.width * effectiveDensity m v z :=
  rfl

/-- Integrating the section width $b$ through the thickness $[-h/2, h/2]$ recovers the rectangular
area $A = b h$. -/
theorem integral_width_eq_rectArea (s : BeamSection) :
    (∫ _ in (-s.thickness / 2)..(s.thickness / 2), s.width) = rectArea s := by
  rw [intervalIntegral.integral_const, smul_eq_mul, rectArea_def]
  ring

/-- Integrating $b \bar{z}^2$ through the thickness $[-h/2, h/2]$ recovers the rectangular second
moment of area $I = b h^3 / 12$. -/
theorem integral_width_mul_sq_eq_rectMomentInertia (s : BeamSection) :
    (∫ z in (-s.thickness / 2)..(s.thickness / 2), s.width * z ^ 2) = rectMomentInertia s := by
  rw [intervalIntegral.integral_const_mul, integral_pow, rectMomentInertia_def]
  ring

private lemma axialStiffness_eq_of_intervalIntegrable (m : ConstituentMaterial) (s : BeamSection)
    {v : ℝ → ℝ}
    (hv : IntervalIntegrable v MeasureTheory.volume (-s.thickness / 2) (s.thickness / 2)) :
    axialStiffness m s v =
      m.matrixModulus * rectArea s +
        s.width * (m.efficiency * m.cntModulus - m.matrixModulus) *
          ∫ z in (-s.thickness / 2)..(s.thickness / 2), v z := by
  have hfun : (fun z ↦ s.width * effectiveModulus m v z) =
      fun z ↦ s.width * m.matrixModulus +
        s.width * (m.efficiency * m.cntModulus - m.matrixModulus) * v z := by
    ext z
    rw [effectiveModulus_def]
    ring
  rw [axialStiffness_def, hfun,
    intervalIntegral.integral_add intervalIntegrable_const (hv.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    rectArea_def]
  ring

private lemma linearMassDensity_eq_of_intervalIntegrable (m : ConstituentMaterial)
    (s : BeamSection) {v : ℝ → ℝ}
    (hv : IntervalIntegrable v MeasureTheory.volume (-s.thickness / 2) (s.thickness / 2)) :
    linearMassDensity m s v =
      m.matrixDensity * rectArea s +
        s.width * (m.cntDensity - m.matrixDensity) *
          ∫ z in (-s.thickness / 2)..(s.thickness / 2), v z := by
  have hfun : (fun z ↦ s.width * effectiveDensity m v z) =
      fun z ↦ s.width * m.matrixDensity + s.width * (m.cntDensity - m.matrixDensity) * v z := by
    ext z
    rw [effectiveDensity_def]
    ring
  rw [linearMassDensity_def, hfun,
    intervalIntegral.integral_add intervalIntegrable_const (hv.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    rectArea_def]
  ring

private lemma bendingStiffness_eq_of_intervalIntegrable (m : ConstituentMaterial)
    (s : BeamSection) {v : ℝ → ℝ}
    (hv : IntervalIntegrable (fun z ↦ v z * z ^ 2) MeasureTheory.volume
      (-s.thickness / 2) (s.thickness / 2)) :
    bendingStiffness m s v =
      m.matrixModulus * rectMomentInertia s +
        s.width * (m.efficiency * m.cntModulus - m.matrixModulus) *
          ∫ z in (-s.thickness / 2)..(s.thickness / 2), v z * z ^ 2 := by
  have hsq : IntervalIntegrable (fun z : ℝ ↦ s.width * m.matrixModulus * z ^ 2)
      MeasureTheory.volume (-s.thickness / 2) (s.thickness / 2) :=
    ((continuous_pow 2).intervalIntegrable _ _).const_mul _
  have hfun : (fun z ↦ s.width * effectiveModulus m v z * z ^ 2) =
      fun z ↦ s.width * m.matrixModulus * z ^ 2 +
        s.width * (m.efficiency * m.cntModulus - m.matrixModulus) * (v z * z ^ 2) := by
    ext z
    rw [effectiveModulus_def]
    ring
  rw [bendingStiffness_def, hfun, intervalIntegral.integral_add hsq (hv.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    rectMomentInertia_def]
  ring

/-- For a uniform CNT distribution, the effective axial stiffness factors as
$EA = E_{\mathrm{eff}} A$. -/
theorem axialStiffness_uniformDistribution (m : ConstituentMaterial) (s : BeamSection) (v₀ : ℝ) :
    axialStiffness m s (uniformDistribution v₀) =
      effectiveModulus m (uniformDistribution v₀) 0 * rectArea s := by
  rw [axialStiffness_eq_of_intervalIntegrable m s (v := uniformDistribution v₀)
    intervalIntegrable_const]
  simp only [uniformDistribution_apply, intervalIntegral.integral_const, smul_eq_mul,
    effectiveModulus_uniformDistribution, rectArea_def]
  ring

/-- For a uniform CNT distribution, the effective bending stiffness factors as
$EI = E_{\mathrm{eff}} I$. -/
theorem bendingStiffness_uniformDistribution (m : ConstituentMaterial) (s : BeamSection) (v₀ : ℝ) :
    bendingStiffness m s (uniformDistribution v₀) =
      effectiveModulus m (uniformDistribution v₀) 0 * rectMomentInertia s := by
  have hint : IntervalIntegrable (fun z : ℝ ↦ uniformDistribution v₀ z * z ^ 2)
      MeasureTheory.volume (-s.thickness / 2) (s.thickness / 2) :=
    ((continuous_pow 2).intervalIntegrable _ _).const_mul v₀
  rw [bendingStiffness_eq_of_intervalIntegrable m s hint]
  simp only [uniformDistribution_apply, intervalIntegral.integral_const_mul, integral_pow,
    effectiveModulus_uniformDistribution, rectMomentInertia_def]
  ring

/-- For a uniform CNT distribution, the effective linear mass density factors as
$\rho A = \rho_{\mathrm{eff}} A$. -/
theorem linearMassDensity_uniformDistribution (m : ConstituentMaterial) (s : BeamSection)
    (v₀ : ℝ) :
    linearMassDensity m s (uniformDistribution v₀) =
      effectiveDensity m (uniformDistribution v₀) 0 * rectArea s := by
  rw [linearMassDensity_eq_of_intervalIntegrable m s (v := uniformDistribution v₀)
    intervalIntegrable_const]
  simp only [uniformDistribution_apply, intervalIntegral.integral_const, smul_eq_mul,
    effectiveDensity_uniformDistribution, rectArea_def]
  ring

/-- Strict positivity of the axial stiffness $EA > 0$ for any physical composite, positive beam
cross-section, and admissible through-thickness CNT volume-fraction distribution. -/
theorem axialStiffness_pos {m : ConstituentMaterial} {s : BeamSection} {v : ℝ → ℝ}
    (hm : m.IsPhysical) (hs : s.IsPositive) (hv : IsVolumeFractionOn s v) :
    0 < axialStiffness m s v := by
  rcases hs with ⟨-, hb, hh⟩
  rw [axialStiffness_def]
  have hab : -s.thickness / 2 < s.thickness / 2 := by linarith
  have hcont : ContinuousOn (fun z ↦ s.width * effectiveModulus m v z)
      (Set.Icc (-s.thickness / 2) (s.thickness / 2)) :=
    continuousOn_const.mul (continuousOn_effectiveModulus hv)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-s.thickness / 2) (s.thickness / 2) :=
    ⟨by linarith, by linarith⟩
  refine intervalIntegral.integral_pos hab hcont (fun z hz ↦ ?_) ⟨0, h0_mem, ?_⟩
  · have hz' := Set.Ioc_subset_Icc_self hz
    exact mul_nonneg hb.le (effectiveModulus_pos hm (hv.2 z hz').1 (hv.2 z hz').2).le
  · exact mul_pos hb (effectiveModulus_pos hm (hv.2 0 h0_mem).1 (hv.2 0 h0_mem).2)

/-- Strict positivity of the bending stiffness $EI > 0$ for any physical composite, positive beam
cross-section, and admissible through-thickness CNT volume-fraction distribution. -/
theorem bendingStiffness_pos {m : ConstituentMaterial} {s : BeamSection} {v : ℝ → ℝ}
    (hm : m.IsPhysical) (hs : s.IsPositive) (hv : IsVolumeFractionOn s v) :
    0 < bendingStiffness m s v := by
  rcases hs with ⟨-, hb, hh⟩
  rw [bendingStiffness_def]
  have hab : -s.thickness / 2 < s.thickness / 2 := by linarith
  have hcont : ContinuousOn (fun z ↦ s.width * effectiveModulus m v z * z ^ 2)
      (Set.Icc (-s.thickness / 2) (s.thickness / 2)) :=
    (continuousOn_const.mul (continuousOn_effectiveModulus hv)).mul
      (continuous_pow 2).continuousOn
  have htop_mem : s.thickness / 2 ∈ Set.Icc (-s.thickness / 2) (s.thickness / 2) :=
    ⟨by linarith, le_rfl⟩
  refine intervalIntegral.integral_pos hab hcont (fun z hz ↦ ?_)
    ⟨s.thickness / 2, htop_mem, ?_⟩
  · have hz' := Set.Ioc_subset_Icc_self hz
    have hE := effectiveModulus_pos hm (hv.2 z hz').1 (hv.2 z hz').2
    positivity
  · have hE :=
      effectiveModulus_pos hm (hv.2 (s.thickness / 2) htop_mem).1
        (hv.2 (s.thickness / 2) htop_mem).2
    positivity

/-- Strict positivity of the linear mass density $\rho A > 0$ for any physical composite, positive
beam cross-section, and admissible through-thickness CNT volume-fraction distribution. -/
theorem linearMassDensity_pos {m : ConstituentMaterial} {s : BeamSection} {v : ℝ → ℝ}
    (hm : m.IsPhysical) (hs : s.IsPositive) (hv : IsVolumeFractionOn s v) :
    0 < linearMassDensity m s v := by
  rcases hs with ⟨-, hb, hh⟩
  rw [linearMassDensity_def]
  have hab : -s.thickness / 2 < s.thickness / 2 := by linarith
  have hcont : ContinuousOn (fun z ↦ s.width * effectiveDensity m v z)
      (Set.Icc (-s.thickness / 2) (s.thickness / 2)) :=
    continuousOn_const.mul (continuousOn_effectiveDensity hv)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-s.thickness / 2) (s.thickness / 2) :=
    ⟨by linarith, by linarith⟩
  refine intervalIntegral.integral_pos hab hcont (fun z hz ↦ ?_) ⟨0, h0_mem, ?_⟩
  · have hz' := Set.Ioc_subset_Icc_self hz
    exact mul_nonneg hb.le (effectiveDensity_pos hm (hv.2 z hz').1 (hv.2 z hz').2).le
  · exact mul_pos hb (effectiveDensity_pos hm (hv.2 0 h0_mem).1 (hv.2 0 h0_mem).2)

/-- Symmetric outer-face functionally graded CNT distribution of even polynomial order $2k$ with
target average volume fraction $V^*$:
$V_{\mathrm{FG},k}(\bar{z}) = (2k + 1)\,V^*\,(2\bar{z} / h)^{2k}$, concentrating carbon nanotubes
near the outer tensile and compressive faces $\bar{z} = \pm h/2$ for $k \ge 1$. -/
noncomputable def fgSymmetricDistribution (k : ℕ) (s : BeamSection) (vStar : ℝ) (z : ℝ) : ℝ :=
  ((2 * k + 1 : ℕ) : ℝ) * vStar * (2 * z / s.thickness) ^ (2 * k)

theorem fgSymmetricDistribution_def (k : ℕ) (s : BeamSection) (vStar : ℝ) :
    fgSymmetricDistribution k s vStar =
      fun z ↦ ((2 * k + 1 : ℕ) : ℝ) * vStar * (2 * z / s.thickness) ^ (2 * k) :=
  rfl

@[simp, grind =]
theorem fgSymmetricDistribution_apply (k : ℕ) (s : BeamSection) (vStar z : ℝ) :
    fgSymmetricDistribution k s vStar z =
      ((2 * k + 1 : ℕ) : ℝ) * vStar * (2 * z / s.thickness) ^ (2 * k) :=
  rfl

/-- At gradation order $k = 0$, the symmetric functionally graded distribution reduces to the
uniform distribution of volume fraction $V^*$. -/
theorem fgSymmetricDistribution_zero (s : BeamSection) (vStar : ℝ) :
    fgSymmetricDistribution 0 s vStar = uniformDistribution vStar := by
  ext z
  simp

/-- Admissibility of `fgSymmetricDistribution k s vStar` as a volume fraction on $[-h/2, h/2]$
whenever $s$ has positive dimensions, $0 \le V^*$, and $(2k + 1) V^* \le 1$. -/
theorem isVolumeFractionOn_fgSymmetricDistribution {k : ℕ} {s : BeamSection} {vStar : ℝ}
    (hs : s.IsPositive) (hv₀ : 0 ≤ vStar) (hv₁ : ((2 * k + 1 : ℕ) : ℝ) * vStar ≤ 1) :
    IsVolumeFractionOn s (fgSymmetricDistribution k s vStar) := by
  have hh : 0 < s.thickness := hs.2.2
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hlin : Continuous fun z : ℝ ↦ 2 * z / s.thickness :=
      (continuous_const.mul continuous_id).div_const s.thickness
    exact (continuous_const.mul (hlin.pow (2 * k))).continuousOn
  · rcases hz with ⟨hz_lo, hz_hi⟩
    have hlo : -1 ≤ 2 * z / s.thickness := by
      rw [le_div_iff₀ hh]
      linarith
    have hhi : 2 * z / s.thickness ≤ 1 := by
      rw [div_le_iff₀ hh]
      linarith
    have hsq_le : (2 * z / s.thickness) ^ 2 ≤ 1 := by nlinarith
    have hpow_nonneg : 0 ≤ (2 * z / s.thickness) ^ (2 * k) := by
      rw [pow_mul]
      positivity
    have hpow_le : (2 * z / s.thickness) ^ (2 * k) ≤ 1 := by
      rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg _) hsq_le
    have hcoef_nonneg : 0 ≤ ((2 * k + 1 : ℕ) : ℝ) * vStar := by positivity
    rw [fgSymmetricDistribution_apply]
    refine ⟨mul_nonneg hcoef_nonneg hpow_nonneg, ?_⟩
    calc
      ((2 * k + 1 : ℕ) : ℝ) * vStar * (2 * z / s.thickness) ^ (2 * k)
          ≤ ((2 * k + 1 : ℕ) : ℝ) * vStar * 1 :=
        mul_le_mul_of_nonneg_left hpow_le hcoef_nonneg
      _ ≤ 1 := by linarith

/-- Concrete volume-fraction admissibility of the quadratic outer-face graded pattern (`k = 1`) and
quartic outer-face graded pattern (`k = 2`) at average CNT volume fraction $V^* = 1 / 10$. -/
theorem isVolumeFractionOn_fgSymmetricDistribution_one_tenth {s : BeamSection}
    (hs : s.IsPositive) :
    IsVolumeFractionOn s (fgSymmetricDistribution 1 s (1 / 10)) ∧
      IsVolumeFractionOn s (fgSymmetricDistribution 2 s (1 / 10)) :=
  ⟨isVolumeFractionOn_fgSymmetricDistribution hs (by norm_num) (by norm_num),
    isVolumeFractionOn_fgSymmetricDistribution hs (by norm_num) (by norm_num)⟩

private lemma integral_two_mul_div_pow_two_mul {h : ℝ} (hh : h ≠ 0) (m : ℕ) :
    (∫ z in (-h / 2)..(h / 2), (2 * z / h) ^ (2 * m)) = h / (2 * (m : ℝ) + 1) := by
  have hfun : (fun z : ℝ ↦ (2 * z / h) ^ (2 * m)) = fun z ↦ (2 / h) ^ (2 * m) * z ^ (2 * m) := by
    ext z
    rw [show 2 * z / h = (2 / h) * z by ring, mul_pow]
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hneg : (-h / 2) ^ (2 * m + 1) = -((h / 2) ^ (2 * m + 1)) := by
    rw [show -h / 2 = -(h / 2) by ring]
    exact hodd.neg_pow (h / 2)
  have hprod : (2 / h) ^ (2 * m) * (h / 2) ^ (2 * m) = 1 := by
    rw [← mul_pow, show (2 / h) * (h / 2) = 1 by field_simp [hh], one_pow]
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow, hneg]
  push_cast
  have hnum : (h / 2) ^ (2 * m + 1) - -((h / 2) ^ (2 * m + 1)) = h * (h / 2) ^ (2 * m) := by
    rw [pow_succ]
    ring
  rw [hnum, mul_div_assoc', ← mul_assoc, mul_right_comm ((2 / h) ^ (2 * m)) h, hprod, one_mul]

/-- Exact through-thickness integral of `fgSymmetricDistribution k s vStar` over $[-h/2, h/2]$. -/
theorem integral_fgSymmetricDistribution (k : ℕ) {s : BeamSection} (vStar : ℝ)
    (hs : s.IsPositive) :
    (∫ z in (-s.thickness / 2)..(s.thickness / 2), fgSymmetricDistribution k s vStar z) =
      s.thickness * vStar := by
  have hh : s.thickness ≠ 0 := hs.2.2.ne'
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  simp only [fgSymmetricDistribution_apply, intervalIntegral.integral_const_mul]
  rw [integral_two_mul_div_pow_two_mul hh k]
  push_cast
  field_simp [h2k1]

/-- The thickness-averaged CNT volume fraction of `fgSymmetricDistribution k s vStar` over
$[-h/2, h/2]$ equals $V^*$ for every gradation order $k$. -/
theorem average_fgSymmetricDistribution (k : ℕ) {s : BeamSection} (vStar : ℝ)
    (hs : s.IsPositive) :
    (1 / s.thickness) *
        (∫ z in (-s.thickness / 2)..(s.thickness / 2), fgSymmetricDistribution k s vStar z) =
      vStar := by
  have hh : s.thickness ≠ 0 := hs.2.2.ne'
  rw [integral_fgSymmetricDistribution k vStar hs]
  field_simp [hh]

private lemma intervalIntegrable_fgSymmetricDistribution (k : ℕ) (s : BeamSection) (vStar : ℝ) :
    IntervalIntegrable (fgSymmetricDistribution k s vStar) MeasureTheory.volume
      (-s.thickness / 2) (s.thickness / 2) := by
  have hcont : Continuous (fgSymmetricDistribution k s vStar) :=
    continuous_const.mul (((continuous_const.mul continuous_id).div_const s.thickness).pow (2 * k))
  exact hcont.intervalIntegrable _ _

/-- Symmetric outer-face gradation preserves the effective axial stiffness $EA$ relative to a
uniform distribution with the same average CNT volume fraction $V^*$. -/
theorem axialStiffness_fgSymmetricDistribution (m : ConstituentMaterial) {s : BeamSection}
    (k : ℕ) (vStar : ℝ) (hs : s.IsPositive) :
    axialStiffness m s (fgSymmetricDistribution k s vStar) =
      axialStiffness m s (uniformDistribution vStar) := by
  rw [axialStiffness_eq_of_intervalIntegrable m s
      (intervalIntegrable_fgSymmetricDistribution k s vStar),
    axialStiffness_eq_of_intervalIntegrable m s (v := uniformDistribution vStar)
      intervalIntegrable_const,
    integral_fgSymmetricDistribution k vStar hs]
  simp only [uniformDistribution_apply, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Symmetric outer-face gradation preserves the linear mass density $\rho A$ relative to a
uniform distribution with the same average CNT volume fraction $V^*$. -/
theorem linearMassDensity_fgSymmetricDistribution (m : ConstituentMaterial) {s : BeamSection}
    (k : ℕ) (vStar : ℝ) (hs : s.IsPositive) :
    linearMassDensity m s (fgSymmetricDistribution k s vStar) =
      linearMassDensity m s (uniformDistribution vStar) := by
  rw [linearMassDensity_eq_of_intervalIntegrable m s
      (intervalIntegrable_fgSymmetricDistribution k s vStar),
    linearMassDensity_eq_of_intervalIntegrable m s (v := uniformDistribution vStar)
      intervalIntegrable_const,
    integral_fgSymmetricDistribution k vStar hs]
  simp only [uniformDistribution_apply, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exact closed-form bending stiffness $EI$ of the symmetric outer-face graded distribution
`fgSymmetricDistribution k s vStar`, decomposed into the uniform-distribution bending stiffness
plus the nonnegative outer-face reinforcement gain
$\frac{4k}{2k + 3} V^* (\eta_E E_{\mathrm{CNT}} - E_m) I$. -/
theorem bendingStiffness_fgSymmetricDistribution (m : ConstituentMaterial) {s : BeamSection}
    (k : ℕ) (vStar : ℝ) (hs : s.IsPositive) :
    bendingStiffness m s (fgSymmetricDistribution k s vStar) =
      bendingStiffness m s (uniformDistribution vStar) +
        (4 * (k : ℝ) / (2 * (k : ℝ) + 3)) * vStar *
          (m.efficiency * m.cntModulus - m.matrixModulus) * rectMomentInertia s := by
  have hh : s.thickness ≠ 0 := hs.2.2.ne'
  have h2k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hint : IntervalIntegrable (fun z ↦ fgSymmetricDistribution k s vStar z * z ^ 2)
      MeasureTheory.volume (-s.thickness / 2) (s.thickness / 2) := by
    have hcont : Continuous fun z ↦ fgSymmetricDistribution k s vStar z * z ^ 2 :=
      (continuous_const.mul
        (((continuous_const.mul continuous_id).div_const s.thickness).pow (2 * k))).mul
        (continuous_pow 2)
    exact hcont.intervalIntegrable _ _
  have hfun : (fun z ↦ fgSymmetricDistribution k s vStar z * z ^ 2) =
      fun z ↦ (((2 * k + 1 : ℕ) : ℝ) * vStar * (s.thickness ^ 2 / 4)) *
        (2 * z / s.thickness) ^ (2 * (k + 1)) := by
    ext z
    rw [fgSymmetricDistribution_apply, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    field_simp [hh]
    ring
  rw [bendingStiffness_eq_of_intervalIntegrable m s hint, hfun,
    intervalIntegral.integral_const_mul, integral_two_mul_div_pow_two_mul hh (k + 1),
    bendingStiffness_uniformDistribution, effectiveModulus_uniformDistribution,
    rectMomentInertia_def]
  push_cast
  have hden : (2 * ((k : ℝ) + 1) + 1) = 2 * (k : ℝ) + 3 := by ring
  rw [hden]
  field_simp [h2k3]
  ring

/-- Concentrating CNTs near the outer tensile and compressive faces (`fgSymmetricDistribution k`)
strictly increases the beam bending stiffness $EI$ relative to the uniform distribution with the
same average CNT volume fraction $V^* > 0$, for every gradation order $k \ge 1$ whenever
$\eta_E E_{\mathrm{CNT}} > E_m$. -/
theorem bendingStiffness_uniformDistribution_lt_fgSymmetricDistribution
    {m : ConstituentMaterial} {s : BeamSection} {k : ℕ} {vStar : ℝ}
    (hk : 1 ≤ k) (hs : s.IsPositive) (hvStar : 0 < vStar)
    (hmod : m.matrixModulus < m.efficiency * m.cntModulus) :
    bendingStiffness m s (uniformDistribution vStar) <
      bendingStiffness m s (fgSymmetricDistribution k s vStar) := by
  rw [bendingStiffness_fgSymmetricDistribution m k vStar hs]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hk |> Nat.pos_of_ne_zero)
  have hdiff_pos : 0 < m.efficiency * m.cntModulus - m.matrixModulus := sub_pos.mpr hmod
  have hI_pos : 0 < rectMomentInertia s := rectMomentInertia_pos hs
  have hgain_pos : 0 < (4 * (k : ℝ) / (2 * (k : ℝ) + 3)) * vStar *
      (m.efficiency * m.cntModulus - m.matrixModulus) * rectMomentInertia s := by
    positivity
  linarith

/-- Higher outer-face gradation orders strictly increase bending stiffness: for $k_1 < k_2$,
`fgSymmetricDistribution k₂` strictly exceeds `fgSymmetricDistribution k₁` in bending stiffness
at fixed positive average CNT volume fraction $V^*$. -/
theorem bendingStiffness_fgSymmetricDistribution_strictMono
    {m : ConstituentMaterial} {s : BeamSection} {vStar : ℝ}
    (hs : s.IsPositive) (hvStar : 0 < vStar)
    (hmod : m.matrixModulus < m.efficiency * m.cntModulus) :
    StrictMono (fun k ↦ bendingStiffness m s (fgSymmetricDistribution k s vStar)) := by
  intro k₁ k₂ hk
  dsimp only
  rw [bendingStiffness_fgSymmetricDistribution m k₁ vStar hs,
    bendingStiffness_fgSymmetricDistribution m k₂ vStar hs]
  have hk_real : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
  have hd₁ : (0 : ℝ) < 2 * (k₁ : ℝ) + 3 := by positivity
  have hd₂ : (0 : ℝ) < 2 * (k₂ : ℝ) + 3 := by positivity
  have hfrac : 4 * (k₁ : ℝ) / (2 * (k₁ : ℝ) + 3) < 4 * (k₂ : ℝ) / (2 * (k₂ : ℝ) + 3) := by
    rw [div_lt_div_iff₀ hd₁ hd₂]
    linarith
  have hprod_pos :
      0 < vStar * (m.efficiency * m.cntModulus - m.matrixModulus) * rectMomentInertia s :=
    mul_pos (mul_pos hvStar (sub_pos.mpr hmod)) (rectMomentInertia_pos hs)
  have hlt :
      (4 * (k₁ : ℝ) / (2 * (k₁ : ℝ) + 3)) *
          (vStar * (m.efficiency * m.cntModulus - m.matrixModulus) * rectMomentInertia s) <
        (4 * (k₂ : ℝ) / (2 * (k₂ : ℝ) + 3)) *
          (vStar * (m.efficiency * m.cntModulus - m.matrixModulus) * rectMomentInertia s) :=
    mul_lt_mul_of_pos_right hfrac hprod_pos
  linarith

/-! ### 4. Reference Frequency and Interfacial Efficiency Sensitivity -/

/-- Dimensional Euler--Bernoulli reference frequency
$f_{\mathrm{ref}} = \frac{1}{2\pi}\sqrt{EI / (\rho A L^4)}$. -/
noncomputable def referenceFrequency (L EI ρA : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.sqrt (EI / (ρA * L ^ 4))

theorem referenceFrequency_def (L EI ρA : ℝ) :
    referenceFrequency L EI ρA = (1 / (2 * Real.pi)) * Real.sqrt (EI / (ρA * L ^ 4)) :=
  rfl

/-- Strict positivity of `referenceFrequency L EI ρA` whenever $L > 0$, $EI > 0$, and
$\rho A > 0$. -/
theorem referenceFrequency_pos {L EI ρA : ℝ} (hL : 0 < L) (hEI : 0 < EI) (hρA : 0 < ρA) :
    0 < referenceFrequency L EI ρA := by
  rw [referenceFrequency_def]
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  have hrad : 0 < EI / (ρA * L ^ 4) := by positivity
  exact mul_pos hpi (Real.sqrt_pos.mpr hrad)

/-- Angular frequency identity $2\pi f_{\mathrm{ref}} = \sqrt{EI / (\rho A L^4)}$ linking
`referenceFrequency` to the dimensionless time rescaling. -/
theorem two_pi_mul_referenceFrequency (L EI ρA : ℝ) :
    2 * Real.pi * referenceFrequency L EI ρA = Real.sqrt (EI / (ρA * L ^ 4)) := by
  rw [referenceFrequency_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Reference frequency $f_{\mathrm{ref}}$ specialized to a rectangular CNTRC beam with uniform CNT
volume fraction $v_0$. -/
noncomputable def udReferenceFrequency (m : ConstituentMaterial) (s : BeamSection) (v₀ : ℝ) : ℝ :=
  referenceFrequency s.length (bendingStiffness m s (uniformDistribution v₀))
    (linearMassDensity m s (uniformDistribution v₀))

theorem udReferenceFrequency_def (m : ConstituentMaterial) (s : BeamSection) (v₀ : ℝ) :
    udReferenceFrequency m s v₀ =
      referenceFrequency s.length (bendingStiffness m s (uniformDistribution v₀))
        (linearMassDensity m s (uniformDistribution v₀)) :=
  rfl

/-- Strict positivity of the uniform-distribution reference frequency `udReferenceFrequency` for
any physical composite, positive beam cross-section, and volume fraction $v_0 \in [0, 1]$. -/
theorem udReferenceFrequency_pos {m : ConstituentMaterial} {s : BeamSection} {v₀ : ℝ}
    (hm : m.IsPhysical) (hs : s.IsPositive) (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1) :
    0 < udReferenceFrequency m s v₀ := by
  have hv := isVolumeFractionOn_uniformDistribution (s := s) hv₀ hv₁
  exact referenceFrequency_pos hs.1 (bendingStiffness_pos hm hs hv)
    (linearMassDensity_pos hm hs hv)

private lemma effectiveModulus_efficiency_pos {m : ConstituentMaterial} {v₀ η : ℝ}
    (hEm : 0 < m.matrixModulus) (hEc : 0 < m.cntModulus)
    (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1) (hη : 0 < η) :
    0 < effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 := by
  rw [effectiveModulus_uniformDistribution]
  have h2 : 0 ≤ (1 - v₀) * m.matrixModulus := mul_nonneg (sub_nonneg.mpr hv₁) hEm.le
  rcases eq_or_lt_of_le hv₀ with rfl | hv_pos
  · linarith
  · have h1 : 0 < η * v₀ * m.cntModulus := by positivity
    linarith

/-- Exact logarithmic sensitivity of the uniform-distribution reference frequency with respect to
the interfacial load-transfer efficiency $\eta_E$:
$\partial \ln f / \partial \eta_E = \frac{1}{2} V_{\mathrm{CNT}} E_{\mathrm{CNT}} /
E_{\mathrm{eff}}(\eta_E)$. -/
theorem hasDerivAt_log_udReferenceFrequency_efficiency
    {m : ConstituentMaterial} {s : BeamSection} {v₀ η : ℝ}
    (hm : m.IsPhysical) (hs : s.IsPositive) (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1) (hη : 0 < η) :
    HasDerivAt (fun x ↦ Real.log (udReferenceFrequency { m with efficiency := x } s v₀))
      ((1 / 2) * (v₀ * m.cntModulus /
        effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0)) η := by
  let I := rectMomentInertia s
  let D := linearMassDensity m s (uniformDistribution v₀) * s.length ^ 4
  let K := I / D
  have hI : 0 < I := rectMomentInertia_pos hs
  have hρA : 0 < linearMassDensity m s (uniformDistribution v₀) :=
    linearMassDensity_pos hm hs (isVolumeFractionOn_uniformDistribution hv₀ hv₁)
  have hL4 : 0 < s.length ^ 4 := pow_pos hs.1 4
  have hD : 0 < D := mul_pos hρA hL4
  have hK : 0 < K := div_pos hI hD
  have hEη : 0 < effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 :=
    effectiveModulus_efficiency_pos hm.1 hm.2.2.1 hv₀ hv₁ hη
  have hfun : (fun x ↦ Real.log (udReferenceFrequency { m with efficiency := x } s v₀)) =
      fun x ↦ Real.log ((1 / (2 * Real.pi)) *
        Real.sqrt
          (effectiveModulus { m with efficiency := x } (uniformDistribution v₀) 0 * K)) := by
    ext x
    congr 1
    have hρ_eq : linearMassDensity { m with efficiency := x } s (uniformDistribution v₀) =
        linearMassDensity m s (uniformDistribution v₀) := by
      rw [linearMassDensity_uniformDistribution, linearMassDensity_uniformDistribution]
      rfl
    rw [udReferenceFrequency_def, referenceFrequency_def, bendingStiffness_uniformDistribution,
      hρ_eq, mul_div_assoc]
  rw [hfun]
  have hg : HasDerivAt
      (fun x ↦ effectiveModulus { m with efficiency := x } (uniformDistribution v₀) 0)
      (v₀ * m.cntModulus) η := by
    have hlin : (fun x ↦ effectiveModulus { m with efficiency := x } (uniformDistribution v₀) 0) =
        fun x ↦ x * (v₀ * m.cntModulus) + (1 - v₀) * m.matrixModulus := by
      ext x
      rw [effectiveModulus_uniformDistribution]
      ring
    rw [hlin]
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id η).mul_const (v₀ * m.cntModulus)).add_const
        ((1 - v₀) * m.matrixModulus)
  have hgK : HasDerivAt
      (fun x ↦ effectiveModulus { m with efficiency := x } (uniformDistribution v₀) 0 * K)
      (v₀ * m.cntModulus * K) η :=
    hg.mul_const K
  have hEK_pos : 0 < effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K :=
    mul_pos hEη hK
  have hsqrt : HasDerivAt
      (fun x ↦
        Real.sqrt (effectiveModulus { m with efficiency := x } (uniformDistribution v₀) 0 * K))
      ((v₀ * m.cntModulus * K) /
        (2 * Real.sqrt
          (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K))) η :=
    hgK.sqrt hEK_pos.ne'
  have hc_pos : 0 < 1 / (2 * Real.pi) := by positivity
  have hf : HasDerivAt
      (fun x ↦ (1 / (2 * Real.pi)) *
        Real.sqrt (effectiveModulus { m with efficiency := x } (uniformDistribution v₀) 0 * K))
      ((1 / (2 * Real.pi)) *
        ((v₀ * m.cntModulus * K) /
          (2 * Real.sqrt
            (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K)))) η :=
    hsqrt.const_mul (1 / (2 * Real.pi))
  have hsqrt_pos :
      0 < Real.sqrt (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K) :=
    Real.sqrt_pos.mpr hEK_pos
  have hf_pos : 0 < (1 / (2 * Real.pi)) *
      Real.sqrt (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K) :=
    mul_pos hc_pos hsqrt_pos
  convert hf.log hf_pos.ne' using 1
  have hsq :
      Real.sqrt (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K) *
        Real.sqrt (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K) =
      effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K :=
    Real.mul_self_sqrt hEK_pos.le
  have hc_ne : (1 / (2 * Real.pi) : ℝ) ≠ 0 := hc_pos.ne'
  have hsqrt_ne :
      Real.sqrt (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K) ≠ 0 :=
    hsqrt_pos.ne'
  have hE_ne : effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 ≠ 0 :=
    hEη.ne'
  have hK_ne : K ≠ 0 := hK.ne'
  calc
    (1 / 2) * (v₀ * m.cntModulus /
        effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0)
        = (v₀ * m.cntModulus * K) /
            (2 * (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K)) := by
      field_simp [hE_ne, hK_ne]
    _ = (v₀ * m.cntModulus * K) /
          (2 * (Real.sqrt
              (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K) *
            Real.sqrt
              (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K))) := by
      rw [hsq]
    _ = (1 / (2 * Real.pi)) *
          ((v₀ * m.cntModulus * K) /
            (2 * Real.sqrt
              (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K))) /
        ((1 / (2 * Real.pi)) *
          Real.sqrt
            (effectiveModulus { m with efficiency := η } (uniformDistribution v₀) 0 * K)) := by
      field_simp [hc_ne, hsqrt_ne]

/-- At fixed geometry, constituent densities, and uniform CNT volume fraction $v_0 \in [0, 1]$,
the ratio of uniform-distribution reference frequencies at two positive efficiencies $\eta_1$ and
$\eta_2$ equals $\sqrt{E_{\mathrm{eff}}(\eta_1) / E_{\mathrm{eff}}(\eta_2)}$. -/
theorem udReferenceFrequency_div_efficiency {m : ConstituentMaterial} {s : BeamSection}
    {v₀ η₁ η₂ : ℝ} (hEm : 0 < m.matrixModulus) (hEc : 0 < m.cntModulus)
    (hρm : 0 < m.matrixDensity) (hρc : 0 < m.cntDensity) (hs : s.IsPositive)
    (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    udReferenceFrequency { m with efficiency := η₁ } s v₀ /
        udReferenceFrequency { m with efficiency := η₂ } s v₀ =
      Real.sqrt
        (effectiveModulus { m with efficiency := η₁ } (uniformDistribution v₀) 0 /
          effectiveModulus { m with efficiency := η₂ } (uniformDistribution v₀) 0) := by
  let E₁ := effectiveModulus { m with efficiency := η₁ } (uniformDistribution v₀) 0
  let E₂ := effectiveModulus { m with efficiency := η₂ } (uniformDistribution v₀) 0
  let K := rectMomentInertia s /
    (linearMassDensity m s (uniformDistribution v₀) * s.length ^ 4)
  have hE₁ : 0 < E₁ := effectiveModulus_efficiency_pos hEm hEc hv₀ hv₁ hη₁
  have hE₂ : 0 < E₂ := effectiveModulus_efficiency_pos hEm hEc hv₀ hv₁ hη₂
  have hρ_eff : 0 < effectiveDensity m (uniformDistribution v₀) 0 := by
    rw [effectiveDensity_uniformDistribution]
    have h1 : 0 ≤ v₀ * m.cntDensity := mul_nonneg hv₀ hρc.le
    have h2 : 0 ≤ (1 - v₀) * m.matrixDensity := mul_nonneg (sub_nonneg.mpr hv₁) hρm.le
    rcases eq_or_lt_of_le hv₀ with rfl | hv_pos
    · linarith
    · have h1_pos : 0 < v₀ * m.cntDensity := mul_pos hv_pos hρc
      linarith
  have hρA : 0 < linearMassDensity m s (uniformDistribution v₀) := by
    rw [linearMassDensity_uniformDistribution]
    exact mul_pos hρ_eff (rectArea_pos hs)
  have hK : 0 < K := div_pos (rectMomentInertia_pos hs) (mul_pos hρA (pow_pos hs.1 4))
  have hf₁ : udReferenceFrequency { m with efficiency := η₁ } s v₀ =
      (1 / (2 * Real.pi)) * Real.sqrt E₁ * Real.sqrt K := by
    rw [udReferenceFrequency_def, referenceFrequency_def, bendingStiffness_uniformDistribution]
    have hρ1 : linearMassDensity { m with efficiency := η₁ } s (uniformDistribution v₀) =
        linearMassDensity m s (uniformDistribution v₀) := by
      rw [linearMassDensity_uniformDistribution, linearMassDensity_uniformDistribution]
      rfl
    rw [hρ1, mul_div_assoc, Real.sqrt_mul hE₁.le, mul_assoc]
  have hf₂ : udReferenceFrequency { m with efficiency := η₂ } s v₀ =
      (1 / (2 * Real.pi)) * Real.sqrt E₂ * Real.sqrt K := by
    rw [udReferenceFrequency_def, referenceFrequency_def, bendingStiffness_uniformDistribution]
    have hρ2 : linearMassDensity { m with efficiency := η₂ } s (uniformDistribution v₀) =
        linearMassDensity m s (uniformDistribution v₀) := by
      rw [linearMassDensity_uniformDistribution, linearMassDensity_uniformDistribution]
      rfl
    rw [hρ2, mul_div_assoc, Real.sqrt_mul hE₂.le, mul_assoc]
  change udReferenceFrequency { m with efficiency := η₁ } s v₀ /
      udReferenceFrequency { m with efficiency := η₂ } s v₀ = Real.sqrt (E₁ / E₂)
  rw [hf₁, hf₂]
  have hc_ne : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have hsqrtK_ne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  have hsqrtE₂_ne : Real.sqrt E₂ ≠ 0 := (Real.sqrt_pos.mpr hE₂).ne'
  rw [Real.sqrt_div hE₁.le]
  field_simp [hc_ne, hsqrtK_ne, hsqrtE₂_ne]

/-- Worked sensitivity modulus formula: for $V_{\mathrm{CNT}} = 1/5$, $E_{\mathrm{CNT}} = 1000$,
and $E_m = 3$ (in $\mathrm{GPa}$ units), the effective modulus equals $200 \eta_E + 12 / 5$. -/
theorem effectiveModulus_worked_example {m : ConstituentMaterial} (z : ℝ)
    (hEm : m.matrixModulus = 3) (hEc : m.cntModulus = 1000) :
    effectiveModulus m (uniformDistribution (1 / 5)) z = 200 * m.efficiency + 12 / 5 := by
  rw [effectiveModulus_uniformDistribution, hEm, hEc]
  ring

/-- Worked sensitivity frequency ratio: for $V_{\mathrm{CNT}} = 1/5$, $E_{\mathrm{CNT}} = 1000$,
and $E_m = 3$, increasing the interfacial efficiency from $\eta_E = 3/10$ to $\eta_E = 4/5$
multiplies the uniform-distribution reference frequency by $\sqrt{203 / 78}$. -/
theorem udReferenceFrequency_ratio_worked_example {m : ConstituentMaterial} {s : BeamSection}
    (hEm : m.matrixModulus = 3) (hEc : m.cntModulus = 1000)
    (hρm : 0 < m.matrixDensity) (hρc : 0 < m.cntDensity) (hs : s.IsPositive) :
    udReferenceFrequency { m with efficiency := 4 / 5 } s (1 / 5) /
        udReferenceFrequency { m with efficiency := 3 / 10 } s (1 / 5) =
      Real.sqrt (203 / 78) := by
  have hEm_pos : 0 < m.matrixModulus := by linarith
  have hEc_pos : 0 < m.cntModulus := by linarith
  rw [udReferenceFrequency_div_efficiency hEm_pos hEc_pos hρm hρc hs (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  congr 1
  rw [effectiveModulus_worked_example (m := { m with efficiency := 4 / 5 }) 0 hEm hEc,
    effectiveModulus_worked_example (m := { m with efficiency := 3 / 10 }) 0 hEm hEc]
  norm_num

/-- On the SI-unit reference SWCNT/polyimide material (`referenceMaterial`), comparing strong
interfacial bonding ($\eta_E = 4/5$) against weak interfacial bonding ($\eta_E = 3/10$) at
$V_{\mathrm{CNT}} = 1/5$ likewise yields the exact reference-frequency ratio $\sqrt{203 / 78}$. -/
theorem udReferenceFrequency_ratio_referenceMaterial {s : BeamSection} (hs : s.IsPositive) :
    udReferenceFrequency { referenceMaterial with efficiency := 4 / 5 } s (1 / 5) /
        udReferenceFrequency { referenceMaterial with efficiency := 3 / 10 } s (1 / 5) =
      Real.sqrt (203 / 78) := by
  have hm := isPhysical_referenceMaterial
  rw [udReferenceFrequency_div_efficiency hm.1 hm.2.2.1 hm.2.1 hm.2.2.2.1 hs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  congr 1
  simp only [effectiveModulus_uniformDistribution, referenceMaterial_cntModulus,
    referenceMaterial_matrixModulus]
  norm_num

/-- Tight rational enclosure of the worked frequency ratio $\sqrt{203 / 78} \in (1.613, 1.614)$,
confirming the $61\%$ fundamental frequency increase between $\eta_E = 0.30$ and
$\eta_E = 0.80$. -/
theorem sqrt_worked_frequency_ratio_bounds :
    1613 / 1000 < Real.sqrt (203 / 78) ∧ Real.sqrt (203 / 78) < 1614 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Closed-form expression for the normalized uniform-distribution reference frequency ratio
relative to the unreinforced matrix beam ($v_0 = 0$):
$\frac{f_{\mathrm{ref}}(v_0)}{f_{\mathrm{ref}}(0)} =
\sqrt{\frac{\rho_m E_{\mathrm{eff}}(v_0)}{E_m \rho_{\mathrm{eff}}(v_0)}}$. -/
theorem udReferenceFrequency_div_zero_eq_sqrt {m : ConstituentMaterial} {s : BeamSection}
    {v₀ : ℝ} (hm : m.IsPhysical) (hs : s.IsPositive) (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1) :
    udReferenceFrequency m s v₀ / udReferenceFrequency m s 0 =
      Real.sqrt
        ((m.matrixDensity * effectiveModulus m (uniformDistribution v₀) 0) /
          (m.matrixModulus * effectiveDensity m (uniformDistribution v₀) 0)) := by
  rcases hm with ⟨hEm, hρm, hEc, hρc, hη, hη1⟩
  have hIL : 0 < rectMomentInertia s / (rectArea s * s.length ^ 4) :=
    div_pos (rectMomentInertia_pos hs) (mul_pos (rectArea_pos hs) (pow_pos hs.1 4))
  have hEv : 0 < effectiveModulus m (uniformDistribution v₀) 0 :=
    effectiveModulus_pos ⟨hEm, hρm, hEc, hρc, hη, hη1⟩ hv₀ hv₁
  have hρv : 0 < effectiveDensity m (uniformDistribution v₀) 0 :=
    effectiveDensity_pos ⟨hEm, hρm, hEc, hρc, hη, hη1⟩ hv₀ hv₁
  have hfv : udReferenceFrequency m s v₀ =
      (1 / (2 * Real.pi)) *
        Real.sqrt (effectiveModulus m (uniformDistribution v₀) 0 /
          effectiveDensity m (uniformDistribution v₀) 0) *
        Real.sqrt (rectMomentInertia s / (rectArea s * s.length ^ 4)) := by
    rw [udReferenceFrequency_def, referenceFrequency_def, bendingStiffness_uniformDistribution,
      linearMassDensity_uniformDistribution]
    have hsplit :
        effectiveModulus m (uniformDistribution v₀) 0 * rectMomentInertia s /
            (effectiveDensity m (uniformDistribution v₀) 0 * rectArea s * s.length ^ 4) =
          (effectiveModulus m (uniformDistribution v₀) 0 /
              effectiveDensity m (uniformDistribution v₀) 0) *
            (rectMomentInertia s / (rectArea s * s.length ^ 4)) := by
      ring
    rw [hsplit, Real.sqrt_mul (div_pos hEv hρv).le, mul_assoc]
  have hf0 : udReferenceFrequency m s 0 =
      (1 / (2 * Real.pi)) * Real.sqrt (m.matrixModulus / m.matrixDensity) *
        Real.sqrt (rectMomentInertia s / (rectArea s * s.length ^ 4)) := by
    rw [udReferenceFrequency_def, referenceFrequency_def, bendingStiffness_uniformDistribution,
      linearMassDensity_uniformDistribution,
      effectiveModulus_of_apply_eq_zero (uniformDistribution_apply 0 0),
      effectiveDensity_of_apply_eq_zero (uniformDistribution_apply 0 0)]
    have hsplit :
        m.matrixModulus * rectMomentInertia s / (m.matrixDensity * rectArea s * s.length ^ 4) =
          (m.matrixModulus / m.matrixDensity) *
            (rectMomentInertia s / (rectArea s * s.length ^ 4)) := by
      ring
    rw [hsplit, Real.sqrt_mul (div_pos hEm hρm).le, mul_assoc]
  rw [hfv, hf0]
  have hc_ne : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have hIL_ne : Real.sqrt (rectMomentInertia s / (rectArea s * s.length ^ 4)) ≠ 0 :=
    (Real.sqrt_pos.mpr hIL).ne'
  have h0_ne : Real.sqrt (m.matrixModulus / m.matrixDensity) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hEm hρm)).ne'
  have cancel_geom :
      (1 / (2 * Real.pi)) *
          Real.sqrt (effectiveModulus m (uniformDistribution v₀) 0 /
            effectiveDensity m (uniformDistribution v₀) 0) *
          Real.sqrt (rectMomentInertia s / (rectArea s * s.length ^ 4)) /
        ((1 / (2 * Real.pi)) * Real.sqrt (m.matrixModulus / m.matrixDensity) *
          Real.sqrt (rectMomentInertia s / (rectArea s * s.length ^ 4))) =
      Real.sqrt (effectiveModulus m (uniformDistribution v₀) 0 /
          effectiveDensity m (uniformDistribution v₀) 0) /
        Real.sqrt (m.matrixModulus / m.matrixDensity) := by
    field_simp [hc_ne, hIL_ne, h0_ne]
  rw [cancel_geom, ← Real.sqrt_div (div_pos hEv hρv).le]
  congr 1
  field_simp [hEm.ne', hρm.ne', hρv.ne']

/-- Strict monotonicity of the normalized uniform-distribution linear frequency ratio
$f_{\mathrm{ref}}(v_0) / f_{\mathrm{ref}}(0)$ across $v_0 \in [0, 1]$ whenever the specific
efficiency-weighted modulus ratio $\eta_E E_{\mathrm{CNT}} / E_m$ exceeds the constituent density
ratio $\rho_{\mathrm{CNT}} / \rho_m$. -/
theorem strictMonoOn_udReferenceFrequency_ratio {m : ConstituentMaterial} {s : BeamSection}
    (hm : m.IsPhysical) (hs : s.IsPositive)
    (hratio : m.cntDensity / m.matrixDensity < m.efficiency * m.cntModulus / m.matrixModulus) :
    StrictMonoOn (fun v₀ ↦ udReferenceFrequency m s v₀ / udReferenceFrequency m s 0)
      (Set.Icc 0 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  dsimp only
  rw [udReferenceFrequency_div_zero_eq_sqrt hm hs hv₁.1 hv₁.2,
    udReferenceFrequency_div_zero_eq_sqrt hm hs hv₂.1 hv₂.2]
  have hEm : 0 < m.matrixModulus := hm.1
  have hρm : 0 < m.matrixDensity := hm.2.1
  have hcross : m.cntDensity * m.matrixModulus < m.efficiency * m.cntModulus * m.matrixDensity :=
    (div_lt_div_iff₀ hρm hEm).mp hratio
  have hEv₁ : 0 < effectiveModulus m (uniformDistribution v₁) 0 :=
    effectiveModulus_pos hm hv₁.1 hv₁.2
  have hρv₁ : 0 < effectiveDensity m (uniformDistribution v₁) 0 :=
    effectiveDensity_pos hm hv₁.1 hv₁.2
  have hρv₂ : 0 < effectiveDensity m (uniformDistribution v₂) 0 :=
    effectiveDensity_pos hm hv₂.1 hv₂.2
  have hd₁ : 0 < m.matrixModulus * effectiveDensity m (uniformDistribution v₁) 0 :=
    mul_pos hEm hρv₁
  have hd₂ : 0 < m.matrixModulus * effectiveDensity m (uniformDistribution v₂) 0 :=
    mul_pos hEm hρv₂
  refine Real.sqrt_lt_sqrt (div_nonneg (mul_pos hρm hEv₁).le hd₁.le) ?_
  rw [div_lt_div_iff₀ hd₁ hd₂]
  simp only [effectiveModulus_uniformDistribution, effectiveDensity_uniformDistribution]
  have hdiff :
      (m.matrixDensity * (m.efficiency * v₂ * m.cntModulus + (1 - v₂) * m.matrixModulus)) *
          (m.matrixModulus * (v₁ * m.cntDensity + (1 - v₁) * m.matrixDensity)) -
        (m.matrixDensity * (m.efficiency * v₁ * m.cntModulus + (1 - v₁) * m.matrixModulus)) *
          (m.matrixModulus * (v₂ * m.cntDensity + (1 - v₂) * m.matrixDensity)) =
      m.matrixDensity * m.matrixModulus *
        (m.efficiency * m.cntModulus * m.matrixDensity - m.cntDensity * m.matrixModulus) *
        (v₂ - v₁) := by
    ring
  have hpos :
      0 < m.matrixDensity * m.matrixModulus *
        (m.efficiency * m.cntModulus * m.matrixDensity - m.cntDensity * m.matrixModulus) *
        (v₂ - v₁) :=
    mul_pos (mul_pos (mul_pos hρm hEm) (sub_pos.mpr hcross)) (sub_pos.mpr hlt)
  linarith

/-- On the reference SWCNT/polyimide material (`referenceMaterial`), the normalized
uniform-distribution linear frequency ratio strictly increases with CNT volume fraction across
$[0, 1]$ on every positive rectangular beam section. -/
theorem strictMonoOn_udReferenceFrequency_ratio_referenceMaterial {s : BeamSection}
    (hs : s.IsPositive) :
    StrictMonoOn
      (fun v₀ ↦
        udReferenceFrequency referenceMaterial s v₀ /
          udReferenceFrequency referenceMaterial s 0)
      (Set.Icc 0 1) :=
  strictMonoOn_udReferenceFrequency_ratio isPhysical_referenceMaterial hs
    density_ratio_lt_modulus_ratio_referenceMaterial

end Papers.arxiv_2509_11946
