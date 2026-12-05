module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_07453.BilayerProblem
public import Papers.arxiv_2511_07453.Eigenmodes
public import Papers.arxiv_2511_07453.NumericalScheme
public import Papers.arxiv_2511_07453.NumericalStability
public import Papers.arxiv_2511_07453.Orthogonality

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_07453.LateralEigenmodes
import Papers.arxiv_2511_07453.NondimEquivalence
import Papers.arxiv_2511_07453.ShiftEquivalence

/-!
# Section 6 Material Properties, Example 1 Source Analysis, and Joint Non-Vacuity

Formalizes the analytical and numerical properties of Section 6
(`Paper_GUDRDT_5NOV2025.tex:924-1254`) of Umbricht, Rubio, and Tarzia (`arXiv:2511.07453v1`):

* Table 1 thermal properties (`Pb`, `Fe`, `Ni`, `Al`, `Cu`) and Table 2 heat-capacity quotient
  differences `|κ₁ / α₁ - κ₂ / α₂|`.
* Example 1 parameters, `y`-direction compatibility,
  determinant positivity, and source `s_m(x, y, t)` smoothness, boundary vanishing, positivity,
  unimodal temporal profile, and exact global midpoint maximum at `t = t_∞ / 2 = 1.5 h`.
* Remark 2 (`Paper_GUDRDT_5NOV2025.tex:1251-1253`): invariance of the dimensional, dimensionless,
  shifted, and finite-difference formulations under `(ρ, C)` preserving `κ / α`.
* End-to-end joint non-vacuity theorems establishing existence of nontrivial dimensional solutions
  `IsBilayerCDRSSolution` for every compatible physical bilayer and on the Example 1 `Pb-Fe` data,
  plus joint 2D von Neumann / CFL stability of the Section 5 finite-difference scheme.

## Source correspondence

- `Paper_GUDRDT_5NOV2025.tex`, Section 6 (Table 1 `\label{Prop_Termicas}`, Example 1
  `\label{example1}`, Table 2 `\label{cocientes}`, and Remark at lines
  1251–1253).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter Set TopologicalSpace

/-! ### 1. Table 1 Materials and Table 2 Capacity Quotients -/

/-- Construct a `ThermalLayer` from thermal diffusivity `α > 0`, conductivity `κ > 0`,
reaction coefficient `ν`, and velocity `β` by setting `ρ = 1` and `C = κ / α`. -/
def mkMaterialLayer (alpha kappa nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2))
    (ha : 0 < alpha) (hk : 0 < kappa) : ThermalLayer where
  alpha := alpha
  kappa := kappa
  rho := 1
  cHeat := kappa / alpha
  nu := nu
  beta := beta
  alpha_pos := ha
  kappa_pos := hk
  rho_pos := one_pos
  cHeat_pos := div_pos hk ha
  diffusivity_eq := by field_simp [ha.ne', hk.ne']

@[simp]
theorem mkMaterialLayer_alpha (alpha kappa nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2))
    (ha : 0 < alpha) (hk : 0 < kappa) :
    (mkMaterialLayer alpha kappa nu beta ha hk).alpha = alpha := by rfl

@[simp]
theorem mkMaterialLayer_kappa (alpha kappa nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2))
    (ha : 0 < alpha) (hk : 0 < kappa) :
    (mkMaterialLayer alpha kappa nu beta ha hk).kappa = kappa := by rfl

@[simp]
theorem mkMaterialLayer_nu (alpha kappa nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2))
    (ha : 0 < alpha) (hk : 0 < kappa) :
    (mkMaterialLayer alpha kappa nu beta ha hk).nu = nu := by rfl

@[simp]
theorem mkMaterialLayer_beta (alpha kappa nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2))
    (ha : 0 < alpha) (hk : 0 < kappa) :
    (mkMaterialLayer alpha kappa nu beta ha hk).beta = beta := by rfl

/-- Thermal diffusivity of Lead (`Pb`, Table 1): `0.23673 × 10⁻⁴ m²/s`. -/
def pbAlpha : ℝ := 23673 / 10 ^ 9
/-- Thermal conductivity of Lead (`Pb`, Table 1): `35 W/(m °C)`. -/
def pbKappa : ℝ := 35
/-- Thermal diffusivity of Iron (`Fe`, Table 1): `0.20451 × 10⁻⁴ m²/s`. -/
def feAlpha : ℝ := 20451 / 10 ^ 9
/-- Thermal conductivity of Iron (`Fe`, Table 1): `73 W/(m °C)`. -/
def feKappa : ℝ := 73
/-- Thermal diffusivity of Nickel (`Ni`, Table 1): `0.22663 × 10⁻⁴ m²/s`. -/
def niAlpha : ℝ := 22663 / 10 ^ 9
/-- Thermal conductivity of Nickel (`Ni`, Table 1): `90 W/(m °C)`. -/
def niKappa : ℝ := 90
/-- Thermal diffusivity of Aluminium (`Al`, Table 1): `0.84010 × 10⁻⁴ m²/s`. -/
def alAlpha : ℝ := 84010 / 10 ^ 9
/-- Thermal conductivity of Aluminium (`Al`, Table 1): `204 W/(m °C)`. -/
def alKappa : ℝ := 204
/-- Thermal diffusivity of Copper (`Cu`, Table 1): `1.12530 × 10⁻⁴ m²/s`. -/
def cuAlpha : ℝ := 112530 / 10 ^ 9
/-- Thermal conductivity of Copper (`Cu`, Table 1): `386 W/(m °C)`. -/
def cuKappa : ℝ := 386

theorem pbAlpha_pos : 0 < pbAlpha := by norm_num [pbAlpha]
theorem pbKappa_pos : 0 < pbKappa := by norm_num [pbKappa]
theorem feAlpha_pos : 0 < feAlpha := by norm_num [feAlpha]
theorem feKappa_pos : 0 < feKappa := by norm_num [feKappa]
theorem niAlpha_pos : 0 < niAlpha := by norm_num [niAlpha]
theorem niKappa_pos : 0 < niKappa := by norm_num [niKappa]
theorem alAlpha_pos : 0 < alAlpha := by norm_num [alAlpha]
theorem alKappa_pos : 0 < alKappa := by norm_num [alKappa]
theorem cuAlpha_pos : 0 < cuAlpha := by norm_num [cuAlpha]
theorem cuKappa_pos : 0 < cuKappa := by norm_num [cuKappa]

/-- Lead (`Pb`) `ThermalLayer` from Table 1. -/
def pbLayer (nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2)) : ThermalLayer :=
  mkMaterialLayer pbAlpha pbKappa nu beta pbAlpha_pos pbKappa_pos

/-- Iron (`Fe`) `ThermalLayer` from Table 1. -/
def feLayer (nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2)) : ThermalLayer :=
  mkMaterialLayer feAlpha feKappa nu beta feAlpha_pos feKappa_pos

/-- Nickel (`Ni`) `ThermalLayer` from Table 1. -/
def niLayer (nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2)) : ThermalLayer :=
  mkMaterialLayer niAlpha niKappa nu beta niAlpha_pos niKappa_pos

/-- Aluminium (`Al`) `ThermalLayer` from Table 1. -/
def alLayer (nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2)) : ThermalLayer :=
  mkMaterialLayer alAlpha alKappa nu beta alAlpha_pos alKappa_pos

/-- Copper (`Cu`) `ThermalLayer` from Table 1. -/
def cuLayer (nu : ℝ) (beta : EuclideanSpace ℝ (Fin 2)) : ThermalLayer :=
  mkMaterialLayer cuAlpha cuKappa nu beta cuAlpha_pos cuKappa_pos

/-- Monotonicity of the volumetric heat-capacity quotient differences `|κ₁/α₁ - κ₂/α₂|` across
the `Pb-*` and `*-Fe` bilayer pairs in Table 2. -/
theorem table2_quotient_ordering :
    (0 : ℝ) < |pbKappa / pbAlpha - alKappa / alAlpha| ∧
    |pbKappa / pbAlpha - alKappa / alAlpha| < |pbKappa / pbAlpha - cuKappa / cuAlpha| ∧
    |pbKappa / pbAlpha - cuKappa / cuAlpha| < |pbKappa / pbAlpha - feKappa / feAlpha| ∧
    |pbKappa / pbAlpha - feKappa / feAlpha| < |pbKappa / pbAlpha - niKappa / niAlpha| ∧
    (0 : ℝ) < |cuKappa / cuAlpha - feKappa / feAlpha| ∧
    |cuKappa / cuAlpha - feKappa / feAlpha| < |niKappa / niAlpha - feKappa / feAlpha| ∧
    |niKappa / niAlpha - feKappa / feAlpha| < |alKappa / alAlpha - feKappa / feAlpha| := by
  simp only [pbAlpha, pbKappa, feAlpha, feKappa, niAlpha, niKappa, alAlpha, alKappa,
    cuAlpha, cuKappa]
  norm_num

/-- Two-decimal rational bounds (`× 10⁻⁴`) matching the Table 2 values
`94.98`, `195.17`, `209.10`, `249.27` (`249.2753...` truncated in Table 2), `13.93`, `40.17`, and
`114.12`. -/
theorem table2_quotient_bounds :
    (94.97e4 : ℝ) < |pbKappa / pbAlpha - alKappa / alAlpha| ∧
      |pbKappa / pbAlpha - alKappa / alAlpha| < 94.99e4 ∧
    (195.16e4 : ℝ) < |pbKappa / pbAlpha - cuKappa / cuAlpha| ∧
      |pbKappa / pbAlpha - cuKappa / cuAlpha| < 195.18e4 ∧
    (209.09e4 : ℝ) < |pbKappa / pbAlpha - feKappa / feAlpha| ∧
      |pbKappa / pbAlpha - feKappa / feAlpha| < 209.11e4 ∧
    (249.27e4 : ℝ) < |pbKappa / pbAlpha - niKappa / niAlpha| ∧
      |pbKappa / pbAlpha - niKappa / niAlpha| < 249.28e4 ∧
    (13.92e4 : ℝ) < |cuKappa / cuAlpha - feKappa / feAlpha| ∧
      |cuKappa / cuAlpha - feKappa / feAlpha| < 13.94e4 ∧
    (40.16e4 : ℝ) < |niKappa / niAlpha - feKappa / feAlpha| ∧
      |niKappa / niAlpha - feKappa / feAlpha| < 40.18e4 ∧
    (114.11e4 : ℝ) < |alKappa / alAlpha - feKappa / feAlpha| ∧
      |alKappa / alAlpha - feKappa / feAlpha| < 114.13e4 := by
  simp only [pbAlpha, pbKappa, feAlpha, feKappa, niAlpha, niKappa, alAlpha, alKappa,
    cuAlpha, cuKappa]
  norm_num

/-! ### 2. Remark 2: Invariance Under `(ρ, C)` Preserving `κ / α` -/

/-- **Remark 2** (`Paper_GUDRDT_5NOV2025.tex:1251-1253`): all dimensionless, shifted, and
finite-difference coefficients, as well as the classical solution predicate `IsBilayerCDRSSolution`,
depend on `(ρₘ, Cₘ)` solely through `αₘ` and `κₘ`. -/
theorem dimless_shifted_fdm_independent_of_rho_cHeat
    (g : BilayerGeometry) (L1 L1' L2 L2' : ThermalLayer) (bc : BilayerConvection)
    (ha1 : L1.alpha = L1'.alpha) (hk1 : L1.kappa = L1'.kappa)
    (hn1 : L1.nu = L1'.nu) (hb1 : L1.beta = L1'.beta)
    (ha2 : L2.alpha = L2'.alpha) (hk2 : L2.kappa = L2'.kappa)
    (hn2 : L2.nu = L2'.nu) (hb2 : L2.beta = L2'.beta)
    (dx dy dt : ℝ)
    (s1 s2 : ℕ → ℕ → ℕ → ℝ) (T10d T20d : ℕ → ℕ → ℝ) (U1 U2 : ℕ → ℕ → ℕ → ℝ) (G : FDMGrid)
    (S1 S2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (T10 T20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (sol1 sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    mkDimlessCoefficients g L1 L2 bc = mkDimlessCoefficients g L1' L2' bc ∧
    mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc) =
      mkShiftedCoefficients (mkDimlessCoefficients g L1' L2' bc) ∧
    mkFDMCoeffs L1 L2 bc dx dy dt = mkFDMCoeffs L1' L2' bc dx dy dt ∧
    (IsDiscreteFDMScheme G L1 L2 bc s1 s2 T10d T20d U1 U2 ↔
      IsDiscreteFDMScheme G L1' L2' bc s1 s2 T10d T20d U1 U2) ∧
    (IsBilayerCDRSSolution g L1 L2 bc S1 S2 T10 T20 sol1 sol2 ↔
      IsBilayerCDRSSolution g L1' L2' bc S1 S2 T10 T20 sol1 sol2) := by
  have hd : mkDimlessCoefficients g L1 L2 bc = mkDimlessCoefficients g L1' L2' bc := by
    ext <;> simp [mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_wBar,
      mkDimlessCoefficients_rBar, mkDimlessCoefficients_alphaBar, mkDimlessCoefficients_kappaBar,
      mkDimlessCoefficients_pe1, mkDimlessCoefficients_pe2, mkDimlessCoefficients_nu1Bar,
      mkDimlessCoefficients_nu2Bar, mkDimlessCoefficients_bi1, mkDimlessCoefficients_bi2,
      mkDimlessCoefficients_biA, mkDimlessCoefficients_biB,
      ha1, hk1, hn1, hb1, ha2, hk2, hn2, hb2]
  have hfdm : mkFDMCoeffs L1 L2 bc dx dy dt = mkFDMCoeffs L1' L2' bc dx dy dt := by
    ext <;> simp [mkFDMCoeffs_zeta11, mkFDMCoeffs_zeta12, mkFDMCoeffs_zeta13, mkFDMCoeffs_zeta14,
      mkFDMCoeffs_zeta15, mkFDMCoeffs_zeta21, mkFDMCoeffs_zeta22, mkFDMCoeffs_zeta23,
      mkFDMCoeffs_zeta24, mkFDMCoeffs_zeta25, mkFDMCoeffs_piA, mkFDMCoeffs_piB, mkFDMCoeffs_pi10,
      mkFDMCoeffs_pi1w, mkFDMCoeffs_pi20, mkFDMCoeffs_pi2w, mkFDMCoeffs_iotaA, mkFDMCoeffs_iotaB,
      mkFDMCoeffs_iota10, mkFDMCoeffs_iota1w, mkFDMCoeffs_iota20, mkFDMCoeffs_iota2w,
      mkFDMCoeffs_upsilon, mkFDMCoeffs_z1, mkFDMCoeffs_z2, mkFDMCoeffs_lambdaDenom,
      mkFDMCoeffs_ups11, mkFDMCoeffs_ups12, mkFDMCoeffs_ups13, mkFDMCoeffs_ups14,
      ha1, hk1, hn1, hb1, ha2, hk2, hn2, hb2]
  have hrc1 : L1.rho * L1.cHeat = L1'.rho * L1'.cHeat := by
    rw [L1.rho_mul_cHeat_eq_kappa_div_alpha, L1'.rho_mul_cHeat_eq_kappa_div_alpha, ha1, hk1]
  have hrc2 : L2.rho * L2.cHeat = L2'.rho * L2'.cHeat := by
    rw [L2.rho_mul_cHeat_eq_kappa_div_alpha, L2'.rho_mul_cHeat_eq_kappa_div_alpha, ha2, hk2]
  refine ⟨hd, congrArg mkShiftedCoefficients hd, hfdm, ?_, ?_⟩
  · simp only [isDiscreteFDMScheme_iff, ha1, hk1, hn1, hb1, ha2, hk2, hn2, hb2, hrc1, hrc2]
  · simp only [isBilayerCDRSSolution_spec_iff, cdrsOp_apply,
      ha1, hk1, hn1, hb1, ha2, hk2, hn2, hb2, hrc1, hrc2]

/-! ### 3. Example 1 Parameters and Heat Source (`\eqref{fuente}`) -/

/-- Example 1 bilayer geometry (`x₁ = 0.4 m`, `x₂ = 1 m`, width `w > 0`). -/
def exampleGeom (w : ℝ) (hw : 0 < w) : BilayerGeometry where
  x1 := 2 / 5
  x2 := 1
  w := w
  x1_pos := by norm_num
  x1_lt_x2 := by norm_num
  w_pos := hw

/-- Example 1 time horizon `t_∞ = 10800 s` (`3 h`). -/
def exampleHorizon : ℝ := 10800

/-- Example 1 internal reaction coefficient `ν₁ = ν₂ = -0.0003 s⁻¹`. -/
def exampleNu : ℝ := -3 / 10000

/-- Example 1 layer-1 fluid velocity `β₁ = (0.02, 0.02) m/s`. -/
def exampleVel1 : EuclideanSpace ℝ (Fin 2) := pt (1 / 50) (1 / 50)

/-- Example 1 layer-2 fluid velocity `β₂ = (0.02, 0.02 * α₂ / α₁) m/s`. -/
def exampleVel2 (alpha1 alpha2 : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt (1 / 50) ((1 / 50) * (alpha2 / alpha1))

/-- Example 1 boundary convection with `R = 0.05 m`. -/
def exampleBC (hA hB h1 h2 : ℝ) : BilayerConvection where
  hA := hA
  hB := hB
  h1 := h1
  h2 := h2
  R := 1 / 20

/-- Example 1 verifies the `y`-interface velocity law `β₁^y α₂ = β₂^y α₁`
and positive determinant condition `1 + R β₁^x / α₁ > 0` (yielding `bilayerWeight > 0` and
infinitely many positive longitudinal eigenvalues) for any layer diffusivities `α₁, α₂ > 0`. -/
theorem example_interface_compatibility (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (hb1 : L1.beta = exampleVel1)
    (hb2 : L2.beta = exampleVel2 L1.alpha L2.alpha) (hR : bc.R = 1 / 20) (eps1 eps2 : ℝ) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    let si := mkScaledInterface sp 1
    L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha ∧
      0 < 1 + bc.R * L1.beta 0 / L1.alpha ∧
      0 < sp.phi * sp.varphi - sp.eta * sp.mu ∧
      0 < bilayerWeight d sp ∧
      Set.Infinite {lam : ℝ | 0 < lam ∧ 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2 ∧
        0 < lam ^ 2 + sp.psi2 - eps2 ^ 2 ∧
        let w1 := omega1 d sp lam eps1; let w2 := omega2 sp lam eps2
        let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
        let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
        longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
          (b2Coeff w2 d.x1Bar j1 j2) = 0} := by
  have hy : L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha := by
    rw [hb1, hb2]
    simp only [exampleVel1, exampleVel2, pt_one]
    field_simp [L1.alpha_ne_zero]
  have hnonneg : 0 ≤ bc.R * L1.beta 0 := by
    rw [hR, hb1]
    simp only [exampleVel1, pt_zero]
    norm_num
  have hphys : 0 < 1 + bc.R * L1.beta 0 / L1.alpha := by
    have := div_nonneg hnonneg L1.alpha_pos.le; linarith
  have hdet : 0 < (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).phi *
      (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).varphi -
      (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).eta *
      (mkShiftedCoefficients (mkDimlessCoefficients g L1 L2 bc)).mu :=
    shifted_det_pos_dim g L1 L2 bc hphys
  refine ⟨hy, hphys, hdet, bilayerWeight_pos _ _ hdet,
    exists_infinite_pos_longitudinalEigenvalues_physical g L1 L2 bc eps1 eps2 hphys⟩

/-- Layer-1 external heat source `s₁(x, y, t)` from `\eqref{fuente}` (`Example 1`). -/
def exampleSource1 (x1 w tInf : ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  (100 / (x1 * w * tInf ^ 2)) *
    q.1 0 * (x1 - q.1 0) * q.1 1 * (w - q.1 1) * q.2 * (tInf - q.2)

/-- Layer-2 external heat source `s₂(x, y, t)` from `\eqref{fuente}` (`Example 1`). -/
def exampleSource2 (x1 x2 w tInf : ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  (100 / ((x2 - x1) * w * tInf ^ 2)) *
    (q.1 0 - x1) * (x2 - q.1 0) * q.1 1 * (w - q.1 1) * q.2 * (tInf - q.2)

theorem exampleSource1_def : exampleSource1 = fun x1 w tInf q ↦
    (100 / (x1 * w * tInf ^ 2)) *
      q.1 0 * (x1 - q.1 0) * q.1 1 * (w - q.1 1) * q.2 * (tInf - q.2) := by rfl

@[simp]
theorem exampleSource1_apply (x1 w tInf x y t : ℝ) :
    exampleSource1 x1 w tInf (pt x y, t) =
      (100 / (x1 * w * tInf ^ 2)) * x * (x1 - x) * y * (w - y) * t * (tInf - t) := by rfl

theorem exampleSource2_def : exampleSource2 = fun x1 x2 w tInf q ↦
    (100 / ((x2 - x1) * w * tInf ^ 2)) *
      (q.1 0 - x1) * (x2 - q.1 0) * q.1 1 * (w - q.1 1) * q.2 * (tInf - q.2) := by rfl

@[simp]
theorem exampleSource2_apply (x1 x2 w tInf x y t : ℝ) :
    exampleSource2 x1 x2 w tInf (pt x y, t) =
      (100 / ((x2 - x1) * w * tInf ^ 2)) *
        (x - x1) * (x2 - x) * y * (w - y) * t * (tInf - t) := by rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `exampleSource1` in space and time. -/
theorem contDiff_exampleSource1 (x1 w tInf : ℝ) :
    ContDiff ℝ ⊤ (exampleSource1 x1 w tInf) := by
  have hx : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.2) := contDiff_snd
  rw [exampleSource1_def]
  exact ((((((contDiff_const.mul hx).mul (contDiff_const.sub hx)).mul hy).mul
    (contDiff_const.sub hy)).mul ht).mul (contDiff_const.sub ht))

/-- Smoothness (`ContDiff ℝ ⊤`) of `exampleSource2` in space and time. -/
theorem contDiff_exampleSource2 (x1 x2 w tInf : ℝ) :
    ContDiff ℝ ⊤ (exampleSource2 x1 x2 w tInf) := by
  have hx : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.2) := contDiff_snd
  rw [exampleSource2_def]
  exact ((((((contDiff_const.mul (hx.sub contDiff_const)).mul (contDiff_const.sub hx)).mul
    hy).mul (contDiff_const.sub hy)).mul ht).mul (contDiff_const.sub ht))

/-- Boundary and terminal-time vanishing of `exampleSource1` and `exampleSource2`. -/
theorem exampleSource_eq_zero_boundary (x1 x2 w tInf x y t : ℝ) :
    (x = 0 ∨ x = x1 ∨ y = 0 ∨ y = w ∨ t = 0 ∨ t = tInf →
      exampleSource1 x1 w tInf (pt x y, t) = 0) ∧
    (x = x1 ∨ x = x2 ∨ y = 0 ∨ y = w ∨ t = 0 ∨ t = tInf →
      exampleSource2 x1 x2 w tInf (pt x y, t) = 0) := by
  constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma quad_factor_nonneg {a b z : ℝ} (h1 : a ≤ z) (h2 : z ≤ b) :
    0 ≤ (z - a) * (b - z) :=
  mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)

private lemma quad_factor_pos {a b z : ℝ} (h1 : a < z) (h2 : z < b) :
    0 < (z - a) * (b - z) :=
  mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)

private lemma quad_factor_le_mid {a b z : ℝ} :
    (z - a) * (b - z) ≤ ((b - a) / 2) ^ 2 := by
  have hd : ((b - a) / 2) ^ 2 - (z - a) * (b - z) = (z - (a + b) / 2) ^ 2 := by ring
  linarith [sq_nonneg (z - (a + b) / 2)]

/-- Sign, interior positivity, global midpoint maximum (`(x₁/2, w/2, t_∞/2)` and
`((x₁+x₂)/2, w/2, t_∞/2)`), and temporal monotonicity (`t ≤ t_∞/2` vs `t_∞/2 ≤ t`) of
`exampleSource1` and `exampleSource2` (`Paper_GUDRDT_5NOV2025.tex:954-966`). -/
theorem exampleSource_bounds_and_max {x1 x2 w tInf : ℝ}
    (hx1 : 0 < x1) (hx12 : x1 < x2) (hw : 0 < w) (ht : 0 < tInf) :
    (∀ x ∈ Set.Icc 0 x1, ∀ y ∈ Set.Icc 0 w, ∀ t ∈ Set.Icc 0 tInf,
      0 ≤ exampleSource1 x1 w tInf (pt x y, t) ∧
      exampleSource1 x1 w tInf (pt x y, t) ≤
        exampleSource1 x1 w tInf (pt (x1 / 2) (w / 2), tInf / 2)) ∧
    (∀ x ∈ Set.Ioo 0 x1, ∀ y ∈ Set.Ioo 0 w, ∀ t ∈ Set.Ioo 0 tInf,
      0 < exampleSource1 x1 w tInf (pt x y, t)) ∧
    exampleSource1 x1 w tInf (pt (x1 / 2) (w / 2), tInf / 2) = 100 * x1 * w / 64 ∧
    (∀ x ∈ Set.Icc x1 x2, ∀ y ∈ Set.Icc 0 w, ∀ t ∈ Set.Icc 0 tInf,
      0 ≤ exampleSource2 x1 x2 w tInf (pt x y, t) ∧
      exampleSource2 x1 x2 w tInf (pt x y, t) ≤
        exampleSource2 x1 x2 w tInf (pt ((x1 + x2) / 2) (w / 2), tInf / 2)) ∧
    (∀ x ∈ Set.Ioo x1 x2, ∀ y ∈ Set.Ioo 0 w, ∀ t ∈ Set.Ioo 0 tInf,
      0 < exampleSource2 x1 x2 w tInf (pt x y, t)) ∧
    exampleSource2 x1 x2 w tInf (pt ((x1 + x2) / 2) (w / 2), tInf / 2) =
      100 * (x2 - x1) * w / 64 ∧
    (∀ x ∈ Set.Ioo 0 x1, ∀ y ∈ Set.Ioo 0 w, ∀ t1 t2 : ℝ,
      (0 ≤ t1 → t1 < t2 → t2 ≤ tInf / 2 →
        exampleSource1 x1 w tInf (pt x y, t1) < exampleSource1 x1 w tInf (pt x y, t2)) ∧
      (tInf / 2 ≤ t1 → t1 < t2 → t2 ≤ tInf →
        exampleSource1 x1 w tInf (pt x y, t2) < exampleSource1 x1 w tInf (pt x y, t1))) := by
  have hx21 : 0 < x2 - x1 := sub_pos.mpr hx12
  have hc1 : 0 < 100 / (x1 * w * tInf ^ 2) := by positivity
  have hc2 : 0 < 100 / ((x2 - x1) * w * tInf ^ 2) := by positivity
  have hmid1 : exampleSource1 x1 w tInf (pt (x1 / 2) (w / 2), tInf / 2) = 100 * x1 * w / 64 := by
    rw [exampleSource1_apply]; field_simp [hx1.ne', hw.ne', ht.ne']; ring
  have hmid2 : exampleSource2 x1 x2 w tInf (pt ((x1 + x2) / 2) (w / 2), tInf / 2) =
      100 * (x2 - x1) * w / 64 := by
    rw [exampleSource2_apply]; field_simp [hx21.ne', hw.ne', ht.ne']; ring
  refine ⟨fun x hx y hy t htI ↦ ⟨?_, ?_⟩, fun x hx y hy t htI ↦ ?_, hmid1,
    fun x hx y hy t htI ↦ ⟨?_, ?_⟩, fun x hx y hy t htI ↦ ?_, hmid2,
    fun x hx y hy t1 t2 ↦ ⟨fun h0 h12 h2m ↦ ?_, fun hm1 h12 h2t ↦ ?_⟩⟩
  · rw [exampleSource1_apply]
    have hpx := quad_factor_nonneg (a := 0) hx.1 hx.2
    have hpy := quad_factor_nonneg (a := 0) hy.1 hy.2
    have hpt := quad_factor_nonneg (a := 0) htI.1 htI.2
    rw [sub_zero] at hpx hpy hpt
    have heq : 100 / (x1 * w * tInf ^ 2) * x * (x1 - x) * y * (w - y) * t * (tInf - t) =
        100 / (x1 * w * tInf ^ 2) * ((x * (x1 - x)) * (y * (w - y)) * (t * (tInf - t))) := by ring
    rw [heq]; positivity
  · rw [exampleSource1_apply, hmid1]
    have hpx : x * (x1 - x) ≤ (x1 / 2) ^ 2 := by simpa using quad_factor_le_mid (a := 0) (b := x1)
    have hpy : y * (w - y) ≤ (w / 2) ^ 2 := by simpa using quad_factor_le_mid (a := 0) (b := w)
    have hpt : t * (tInf - t) ≤ (tInf / 2) ^ 2 := by
      simpa using quad_factor_le_mid (a := 0) (b := tInf)
    have hnnx := quad_factor_nonneg (a := 0) hx.1 hx.2
    have hnny := quad_factor_nonneg (a := 0) hy.1 hy.2
    rw [sub_zero] at hnnx hnny
    have hmul := mul_le_mul (mul_le_mul hpx hpy (by positivity) (by positivity)) hpt
      (by simpa using quad_factor_nonneg (a := 0) htI.1 htI.2) (by positivity)
    calc 100 / (x1 * w * tInf ^ 2) * x * (x1 - x) * y * (w - y) * t * (tInf - t)
        = (100 / (x1 * w * tInf ^ 2)) * (x * (x1 - x) * (y * (w - y)) * (t * (tInf - t))) := by
            ring
      _ ≤ (100 / (x1 * w * tInf ^ 2)) * ((x1 / 2) ^ 2 * (w / 2) ^ 2 * (tInf / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hmul hc1.le
      _ = 100 * x1 * w / 64 := by field_simp [hx1.ne', hw.ne', ht.ne']; ring
  · rw [exampleSource1_apply]
    have hpx := quad_factor_pos (a := 0) hx.1 hx.2
    have hpy := quad_factor_pos (a := 0) hy.1 hy.2
    have hpt := quad_factor_pos (a := 0) htI.1 htI.2
    rw [sub_zero] at hpx hpy hpt
    have heq : 100 / (x1 * w * tInf ^ 2) * x * (x1 - x) * y * (w - y) * t * (tInf - t) =
        100 / (x1 * w * tInf ^ 2) * ((x * (x1 - x)) * (y * (w - y)) * (t * (tInf - t))) := by ring
    rw [heq]; positivity
  · rw [exampleSource2_apply]
    have hpx := quad_factor_nonneg hx.1 hx.2
    have hpy := quad_factor_nonneg (a := 0) hy.1 hy.2
    have hpt := quad_factor_nonneg (a := 0) htI.1 htI.2
    rw [sub_zero] at hpy hpt
    have heq : 100 / ((x2 - x1) * w * tInf ^ 2) * (x - x1) * (x2 - x) * y * (w - y) * t *
          (tInf - t) =
        100 / ((x2 - x1) * w * tInf ^ 2) *
          (((x - x1) * (x2 - x)) * (y * (w - y)) * (t * (tInf - t))) := by ring
    rw [heq]; positivity
  · rw [exampleSource2_apply, hmid2]
    have hpx : (x - x1) * (x2 - x) ≤ ((x2 - x1) / 2) ^ 2 := quad_factor_le_mid
    have hpy : y * (w - y) ≤ (w / 2) ^ 2 := by simpa using quad_factor_le_mid (a := 0) (b := w)
    have hpt : t * (tInf - t) ≤ (tInf / 2) ^ 2 := by
      simpa using quad_factor_le_mid (a := 0) (b := tInf)
    have hnnx := quad_factor_nonneg hx.1 hx.2
    have hnny := quad_factor_nonneg (a := 0) hy.1 hy.2
    rw [sub_zero] at hnny
    have hmul := mul_le_mul (mul_le_mul hpx hpy (by positivity) (by positivity)) hpt
      (by simpa using quad_factor_nonneg (a := 0) htI.1 htI.2) (by positivity)
    calc 100 / ((x2 - x1) * w * tInf ^ 2) * (x - x1) * (x2 - x) * y * (w - y) * t * (tInf - t)
        = (100 / ((x2 - x1) * w * tInf ^ 2)) *
            ((x - x1) * (x2 - x) * (y * (w - y)) * (t * (tInf - t))) := by ring
      _ ≤ (100 / ((x2 - x1) * w * tInf ^ 2)) *
            (((x2 - x1) / 2) ^ 2 * (w / 2) ^ 2 * (tInf / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hmul hc2.le
      _ = 100 * (x2 - x1) * w / 64 := by field_simp [hx21.ne', hw.ne', ht.ne']; ring
  · rw [exampleSource2_apply]
    have hpx := quad_factor_pos hx.1 hx.2
    have hpy := quad_factor_pos (a := 0) hy.1 hy.2
    have hpt := quad_factor_pos (a := 0) htI.1 htI.2
    rw [sub_zero] at hpy hpt
    have heq : 100 / ((x2 - x1) * w * tInf ^ 2) * (x - x1) * (x2 - x) * y * (w - y) * t *
          (tInf - t) =
        100 / ((x2 - x1) * w * tInf ^ 2) *
          (((x - x1) * (x2 - x)) * (y * (w - y)) * (t * (tInf - t))) := by ring
    rw [heq]; positivity
  · rw [exampleSource1_apply, exampleSource1_apply]
    have hpos : 0 < (100 / (x1 * w * tInf ^ 2)) * (x * (x1 - x) * (y * (w - y))) := by
      have := quad_factor_pos (a := 0) hx.1 hx.2
      have := quad_factor_pos (a := 0) hy.1 hy.2
      rw [sub_zero] at *; positivity
    have ht_lt : t1 * (tInf - t1) < t2 * (tInf - t2) := by
      have : t2 * (tInf - t2) - t1 * (tInf - t1) = (t2 - t1) * (tInf - (t1 + t2)) := by ring
      have : 0 < (t2 - t1) * (tInf - (t1 + t2)) := mul_pos (by linarith) (by linarith)
      linarith
    have h1 := mul_lt_mul_of_pos_left ht_lt hpos
    linarith
  · rw [exampleSource1_apply, exampleSource1_apply]
    have hpos : 0 < (100 / (x1 * w * tInf ^ 2)) * (x * (x1 - x) * (y * (w - y))) := by
      have := quad_factor_pos (a := 0) hx.1 hx.2
      have := quad_factor_pos (a := 0) hy.1 hy.2
      rw [sub_zero] at *; positivity
    have ht_lt : t2 * (tInf - t2) < t1 * (tInf - t1) := by
      have : t1 * (tInf - t1) - t2 * (tInf - t2) = (t2 - t1) * ((t1 + t2) - tInf) := by ring
      have : 0 < (t2 - t1) * ((t1 + t2) - tInf) := mul_pos (by linarith) (by linarith)
      linarith
    have h1 := mul_lt_mul_of_pos_left ht_lt hpos
    linarith

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses (Analytical & Numerical) -/

/-- General physical existence theorem: for every compatible bilayer geometry, material pair,
convection data satisfying `β₁^y α₂ = β₂^y α₁`, `h₁ / κ₁ = h₂ / κ₂`, and `1 + R β₁^x / α₁ > 0`,
and any `Tr ≠ 0`, `K ≠ 0`, there exist a positive lateral eigenvalue `ε > 0`, infinitely many
positive temporal eigenvalues `λ > 0`, and nontrivial separated dimensional solutions
`(sol₁, sol₂)` satisfying `IsBilayerCDRSSolution g L1 L2 bc 0 0`. -/
theorem exists_nontrivial_homogMode_bilayerCDRSSolution
    (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (hbeta : L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha)
    (hlatComp : bc.h1 / L1.kappa = bc.h2 / L2.kappa)
    (hphys : 0 < 1 + bc.R * L1.beta 0 / L1.alpha) {Tr K : ℝ} (hTr : Tr ≠ 0) (hK : K ≠ 0) :
    let d := mkDimlessCoefficients g L1 L2 bc
    let sp := mkShiftedCoefficients d
    ∃ eps > 0, lateralEigenEq sp.bi10Bar sp.bi1wBar d.wBar eps = 0 ∧
      ∃ lam > 0,
        0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 ∧
        0 < lam ^ 2 + sp.psi2 - eps ^ 2 ∧
        ∃ T10 T20 sol1 sol2,
          sol1 (pt 0 0, 0) ≠ 0 ∧
          IsBilayerCDRSSolution g L1 L2 bc 0 0 T10 T20 sol1 sol2 := by
  intro d sp
  obtain ⟨eps, heps_mem⟩ :=
    (exists_infinite_pos_lateralEigenvalues sp.bi10Bar sp.bi1wBar d.wBar d.wBar_pos).nonempty
  rcases heps_mem with ⟨heps, hlat, _, _, _⟩
  obtain ⟨lam, hlam_mem⟩ :=
    (exists_infinite_pos_longitudinalEigenvalues_physical g L1 L2 bc eps eps hphys).nonempty
  rcases hlam_mem with ⟨hlam, hlam1, hlam2, hlon⟩
  have hcomp : hasCompatibleLateralBiot d :=
    (hasCompatibleLateralBiot_iff_dim g L1 L2 bc).mpr hlatComp
  have hpe : d.pe1 1 = d.alphaBar * d.pe2 1 := by
    simp only [d, mkDimlessCoefficients_pe1, mkDimlessCoefficients_pe2,
      mkDimlessCoefficients_alphaBar, PiLp.smul_apply, smul_eq_mul]
    field_simp [L1.alpha_ne_zero, L2.alpha_ne_zero]
    rw [show g.x2 * L2.alpha * L1.beta 1 = g.x2 * (L1.beta 1 * L2.alpha) by ring, hbeta]; ring
  let si := mkScaledInterface sp 1
  let w1 := omega1 d sp lam eps; let w2 := omega2 sp lam eps
  let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
  let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
  let a2 := a2Coeff w2 d.x1Bar j1 j2; let b2 := b2Coeff w2 d.x1Bar j1 j2
  let u := uMode sp.bi10Bar eps; let f1 := f1Mode sp.biABar w1; let f2 := f2Mode a2 b2 w2
  let Theta1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun q ↦ K * f1 (q.1 0) * u (q.1 1) * Real.exp (-lam ^ 2 * q.2)
  let Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun q ↦ K * f2 (q.1 0) * u (q.1 1) * Real.exp (-lam ^ 2 * q.2)
  have hsh := homogMode_isShiftedBilayerSolution d hpe hcomp (K := K) heps hlat hlam1 hlam2 hlon
  let theta1 := shiftedField sp.chi1 Theta1
  let theta2 := shiftedField sp.chi2 Theta2
  let theta10 := fun p ↦ theta1 (p, 0)
  let theta20 := fun p ↦ theta2 (p, 0)
  have hsh_eq : IsShiftedBilayerSolution d sp
      (shiftedSource sp.chi1 0) (shiftedSource sp.chi2 0)
      (shiftedInit sp.chi1 theta10) (shiftedInit sp.chi2 theta20)
      (unshiftedField sp.chi1 theta1) (unshiftedField sp.chi2 theta2) := by
    have hs1 : shiftedSource sp.chi1 0 = 0 := by ext ⟨p, tau⟩; simp
    have hs2 : shiftedSource sp.chi2 0 = 0 := by ext ⟨p, tau⟩; simp
    have hi1 : shiftedInit sp.chi1 theta10 = fun p ↦ Theta1 (p, 0) := by
      ext p
      simp only [shiftedInit_apply, theta10, theta1, shiftedField_apply]
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hi2 : shiftedInit sp.chi2 theta20 = fun p ↦ Theta2 (p, 0) := by
      ext p
      simp only [shiftedInit_apply, theta20, theta2, shiftedField_apply]
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hs1, hs2, hi1, hi2, unshiftedField_shiftedField, unshiftedField_shiftedField]
    exact hsh
  have hdim := (isShiftedBilayerSolution_iff d 0 0 theta10 theta20 theta1 theta2).mp hsh_eq
  let sol1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun q ↦ Tr * theta1 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
  let sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun q ↦ Tr * theta2 (g.x2⁻¹ • q.1, (L2.alpha / g.x2 ^ 2) * q.2)
  let T10 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ sol1 (p, 0)
  let T20 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ sol2 (p, 0)
  have hds1 : dimlessSource g L2 Tr 0 = 0 := by ext ⟨p, tau⟩; simp
  have hdt1 : dimlessField g L2 Tr sol1 = theta1 := by
    ext ⟨p, tau⟩; simp only [dimlessField_apply, sol1]
    rw [smul_smul, inv_mul_cancel₀ g.x2_ne_zero, one_smul,
      show L2.alpha / g.x2 ^ 2 * (g.x2 ^ 2 / L2.alpha * tau) = tau by
        field_simp [g.x2_ne_zero, L2.alpha_ne_zero], mul_div_cancel_left₀ _ hTr]
  have hdt2 : dimlessField g L2 Tr sol2 = theta2 := by
    ext ⟨p, tau⟩; simp only [dimlessField_apply, sol2]
    rw [smul_smul, inv_mul_cancel₀ g.x2_ne_zero, one_smul,
      show L2.alpha / g.x2 ^ 2 * (g.x2 ^ 2 / L2.alpha * tau) = tau by
        field_simp [g.x2_ne_zero, L2.alpha_ne_zero], mul_div_cancel_left₀ _ hTr]
  have hdi1 : dimlessInit g Tr T10 = theta10 := by
    ext p; simp only [dimlessInit_apply, T10, sol1, mul_zero]
    rw [smul_smul, inv_mul_cancel₀ g.x2_ne_zero, one_smul, mul_div_cancel_left₀ _ hTr]
  have hdi2 : dimlessInit g Tr T20 = theta20 := by
    ext p; simp only [dimlessInit_apply, T20, sol2, mul_zero]
    rw [smul_smul, inv_mul_cancel₀ g.x2_ne_zero, one_smul, mul_div_cancel_left₀ _ hTr]
  rw [← hds1, ← hdi1, ← hdi2, ← hdt1, ← hdt2] at hdim
  have hsol : IsBilayerCDRSSolution g L1 L2 bc 0 0 T10 T20 sol1 sol2 :=
    (isDimlessBilayerSolution_iff g L1 L2 bc hTr 0 0 T10 T20 sol1 sol2).mp hdim
  have hnz : sol1 (pt 0 0, 0) ≠ 0 := by
    have hpt0 : g.x2⁻¹ • pt 0 0 = pt 0 0 := by simp
    simp only [sol1, theta1, Theta1, hpt0, shiftedField_apply, inner_pt, mul_zero, add_zero,
      pt_zero, pt_one, f1, f1Mode_eq_uMode, u, uMode_zero, Real.exp_zero, mul_one, one_mul]
    exact mul_ne_zero hTr hK
  exact ⟨eps, heps, hlat, lam, hlam, hlam1, hlam2, T10, T20, sol1, sol2, hnz, hsol⟩

/-- Concrete non-vacuity witness on the Example 1 `Pb–Fe` bilayer (`x₁ = 0.4`, `x₂ = 1`, `w = 1`,
`R = 0.05`, `ν = -0.0003`, `β₁ = (0.02, 0.02)`, `β₂ = (0.02, 0.02 α_Fe / α_Pb)` with compatible
Robin coefficients `h₁ = 35`, `h₂ = 73`): distinct diffusivities/conductivities, nonzero advection,
nonzero contact resistance, nonzero reaction, and a nontrivial dimensional
`IsBilayerCDRSSolution`. -/
theorem example_pb_fe_nontrivial_solution :
    let g := exampleGeom 1 one_pos
    let L1 := pbLayer exampleNu exampleVel1
    let L2 := feLayer exampleNu (exampleVel2 pbAlpha feAlpha)
    let bc := exampleBC 10 10 pbKappa feKappa
    L1.alpha ≠ L2.alpha ∧ L1.kappa ≠ L2.kappa ∧ 0 < bc.R ∧
      ∃ T10 T20 sol1 sol2,
        sol1 (pt 0 0, 0) ≠ 0 ∧
        IsBilayerCDRSSolution g L1 L2 bc 0 0 T10 T20 sol1 sol2 := by
  intro g L1 L2 bc
  have hcomp := example_interface_compatibility g L1 L2 bc rfl rfl rfl 1 1
  have hlat : bc.h1 / L1.kappa = bc.h2 / L2.kappa := by
    simp only [bc, exampleBC, L1, L2, pbLayer, feLayer, mkMaterialLayer_kappa]
    field_simp [pbKappa_pos.ne', feKappa_pos.ne']
  obtain ⟨_, _, _, _, _, _, _, T10, T20, sol1, sol2, hnz, hsol⟩ :=
    exists_nontrivial_homogMode_bilayerCDRSSolution g L1 L2 bc hcomp.1 hlat hcomp.2.1
      (Tr := 1) (K := 1) one_ne_zero one_ne_zero
  refine ⟨?_, ?_, by norm_num [bc, exampleBC], T10, T20, sol1, sol2, hnz, hsol⟩
  · simp [L1, L2, pbLayer, feLayer, pbAlpha, feAlpha]
  · simp [L1, L2, pbLayer, feLayer, pbKappa, feKappa]

/-- Joint finite-difference non-vacuity and stability witness on Example 1 (`Pb–Fe`, `x₁ = 0.4`,
`x₂ = 1`, `w = 1`, `t_∞ = 10800`, `R = 0.05`) using a fine Peclet-resolved grid
(`Δx = Δy = 1/1000`, `Δt = 1/1000`): verifies domain alignment, nonvanishing boundary/interface
denominators, algebraic scheme equivalence `IsDiscreteFDMScheme ↔ IsUpdateFormFDMScheme`,
2D von Neumann stability (`vonNeumann_stable_iff`), and nonnegative CFL interior stencil weights
(`zeta_weights_nonneg_of_cfl`). -/
theorem fdm_example_pb_fe_joint_stability :
    let g := exampleGeom 1 one_pos
    let L1 := pbLayer exampleNu exampleVel1
    let L2 := feLayer exampleNu (exampleVel2 pbAlpha feAlpha)
    let bc := exampleBC 10 10 pbKappa feKappa
    let G : FDMGrid :=
      { nx1 := 400, nx2 := 1000, nw := 1000, nt := 10800000
        dx := 1 / 1000, dy := 1 / 1000, dt := 1 / 1000
        two_le_nx1 := by norm_num, nx1_add_two_le_nx2 := by norm_num
        two_le_nw := by norm_num, one_le_nt := by norm_num
        dx_pos := by norm_num, dy_pos := by norm_num, dt_pos := by norm_num }
    let c := mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt
    G.matchesDomain g exampleHorizon ∧
    (∀ thX thY : ℝ,
      ‖ampFactor (rX L1.alpha G.dt G.dx) (rY L1.alpha G.dt G.dy)
        (cX (L1.beta 0) G.dt G.dx) (cY (L1.beta 1) G.dt G.dy) 0 thX thY‖ ≤ 1) ∧
    (∀ thX thY : ℝ,
      ‖ampFactor (rX L2.alpha G.dt G.dx) (rY L2.alpha G.dt G.dy)
        (cX (L2.beta 0) G.dt G.dx) (cY (L2.beta 1) G.dt G.dy) 0 thX thY‖ ≤ 1) ∧
    0 ≤ c.zeta11 ∧ 0 ≤ c.zeta12 ∧ 0 ≤ c.zeta13 ∧ 0 ≤ c.zeta14 ∧ 0 ≤ c.zeta15 ∧
    0 ≤ c.zeta21 ∧ 0 ≤ c.zeta22 ∧ 0 ≤ c.zeta23 ∧ 0 ≤ c.zeta24 ∧ 0 ≤ c.zeta25 ∧
    IsDiscreteFDMScheme G L1 L2 bc 0 0 0 0 0 0 ∧
    IsUpdateFormFDMScheme G c 0 0 0 0 0 0 := by
  intro g L1 L2 bc G c
  have hdom : G.matchesDomain g exampleHorizon := by
    rw [FDMGrid.matchesDomain_iff]
    simp [G, g, exampleGeom, exampleHorizon]; norm_num
  have hr1 : 0 < rX L1.alpha G.dt G.dx ∧ 0 < rY L1.alpha G.dt G.dy := by
    simp only [rX_apply, rY_apply, G, L1, pbLayer, pbAlpha, mkMaterialLayer_alpha]; norm_num
  have hr2 : 0 < rX L2.alpha G.dt G.dx ∧ 0 < rY L2.alpha G.dt G.dy := by
    simp only [rX_apply, rY_apply, G, L2, feLayer, feAlpha, mkMaterialLayer_alpha]; norm_num
  have hvn1 : rX L1.alpha G.dt G.dx + rY L1.alpha G.dt G.dy ≤ 1 / 2 ∧
      cX (L1.beta 0) G.dt G.dx ^ 2 / rX L1.alpha G.dt G.dx +
        cY (L1.beta 1) G.dt G.dy ^ 2 / rY L1.alpha G.dt G.dy ≤ 1 / 2 := by
    simp only [rX_apply, rY_apply, cX_apply, cY_apply, G, L1, pbLayer, pbAlpha,
      mkMaterialLayer_alpha, mkMaterialLayer_beta, exampleVel1, pt_zero, pt_one]; norm_num
  have hvn2 : rX L2.alpha G.dt G.dx + rY L2.alpha G.dt G.dy ≤ 1 / 2 ∧
      cX (L2.beta 0) G.dt G.dx ^ 2 / rX L2.alpha G.dt G.dx +
        cY (L2.beta 1) G.dt G.dy ^ 2 / rY L2.alpha G.dt G.dy ≤ 1 / 2 := by
    simp only [rX_apply, rY_apply, cX_apply, cY_apply, G, L2, feLayer, feAlpha,
      mkMaterialLayer_alpha, mkMaterialLayer_beta, exampleVel2, pbAlpha, pt_zero, pt_one]; norm_num
  have hcfl1 : |cX (L1.beta 0) G.dt G.dx| ≤ rX L1.alpha G.dt G.dx ∧
      |cY (L1.beta 1) G.dt G.dy| ≤ rY L1.alpha G.dt G.dy ∧
      2 * rX L1.alpha G.dt G.dx + 2 * rY L1.alpha G.dt G.dy - L1.nu * G.dt ≤ 1 := by
    simp only [rX_apply, rY_apply, cX_apply, cY_apply, G, L1, pbLayer, pbAlpha,
      mkMaterialLayer_alpha, mkMaterialLayer_beta, mkMaterialLayer_nu, exampleNu,
      exampleVel1, pt_zero, pt_one]; norm_num
  have hcfl2 : |cX (L2.beta 0) G.dt G.dx| ≤ rX L2.alpha G.dt G.dx ∧
      |cY (L2.beta 1) G.dt G.dy| ≤ rY L2.alpha G.dt G.dy ∧
      2 * rX L2.alpha G.dt G.dx + 2 * rY L2.alpha G.dt G.dy - L2.nu * G.dt ≤ 1 := by
    simp only [rX_apply, rY_apply, cX_apply, cY_apply, G, L2, feLayer, feAlpha,
      mkMaterialLayer_alpha, mkMaterialLayer_beta, mkMaterialLayer_nu, exampleNu,
      exampleVel2, pbAlpha, pt_zero, pt_one]; norm_num
  have hz1 := zeta_weights_nonneg_of_cfl hcfl1.1 hcfl1.2.1 hcfl1.2.2
  have hz2 := zeta_weights_nonneg_of_cfl hcfl2.1 hcfl2.2.1 hcfl2.2.2
  have hdisc : IsDiscreteFDMScheme G L1 L2 bc 0 0 0 0 0 0 := by
    rw [isDiscreteFDMScheme_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> simp
  have hden : 1 + c.piA * G.dx ≠ 0 ∧ 1 + c.piB * G.dx ≠ 0 ∧ 1 + c.pi10 * G.dy ≠ 0 ∧
      1 + c.pi1w * G.dy ≠ 0 ∧ 1 + c.pi20 * G.dy ≠ 0 ∧ 1 + c.pi2w * G.dy ≠ 0 ∧
      c.lambdaDenom ≠ 0 := by
    simp only [c, mkFDMCoeffs_piA, mkFDMCoeffs_piB, mkFDMCoeffs_pi10, mkFDMCoeffs_pi1w,
      mkFDMCoeffs_pi20, mkFDMCoeffs_pi2w, mkFDMCoeffs_lambdaDenom, mkFDMCoeffs_z1,
      mkFDMCoeffs_z2, mkFDMCoeffs_upsilon, G, L1, L2, bc, pbLayer, feLayer, pbAlpha, pbKappa,
      feAlpha, feKappa, exampleBC, exampleVel1, exampleVel2]
    norm_num
  have hupd : IsUpdateFormFDMScheme G c 0 0 0 0 0 0 :=
    (isDiscreteFDMScheme_iff_updateForm G L1 L2 bc 0 0 0 0 0 0
      hden.1 hden.2.1 hden.2.2.1 hden.2.2.2.1 hden.2.2.2.2.1 hden.2.2.2.2.2.1
      hden.2.2.2.2.2.2).mp hdisc
  refine ⟨hdom, (vonNeumann_stable_iff hr1.1 hr1.2).mpr hvn1,
    (vonNeumann_stable_iff hr2.1 hr2.2).mpr hvn2,
    hz1.1, hz1.2.1, hz1.2.2.1, hz1.2.2.2.1, hz1.2.2.2.2.1,
    hz2.1, hz2.2.1, hz2.2.2.1, hz2.2.2.2.1, hz2.2.2.2.2.1, hdisc, hupd⟩

end Papers.arxiv_2511_07453
