module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Layer Thin Film Constitutive Laws, Lubrication Profiles, and Fluxes

Formalization of the constitutive laws, lubrication pressure/velocity profiles, and fluxes in
Section 2 (`sec:2`, `main.tex:634–781`) and Appendix A (`sec: appendix`, `main.tex:1518–1553`) of
Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
perfectly soluble anti-surfactant* (`arXiv:2502.17205v2`, DOI `10.1137/25m1736992`), proved under
standard Lean axioms. (The unit normal and tangent frames at `main.tex:542–553` are in
`ThinFilmNormals`.)

## Main definitions

* `interfacialConcentration`, `effectiveInterfacialThickness`, `dimInterfacialTension`,
  `dimSurfaceTension`, `dimlessInterfacialTension`, `dimlessSurfaceTension`: constitutive laws for
  the perfectly soluble anti-surfactant (`eq: 2.14main`, `eq: 2.15main`, `main.tex:652–663, 730`).
* `lubricationPressure1`, `lubricationPressure2`, `lubricationVel1`, `lubricationVel2`,
  `lubricationVel1Deriv`, `lubricationVel2Deriv`: lubrication pressures and parabolic velocity
  profiles (`eq: 2.18main`–`eq: 2.6a_velocity_2`, Appendix A).
* `capillarityFlux1`, `capillarityFlux2`, `volumetricFlux1`, `volumetricFlux2`: third-order
  capillarity fluxes (`eq: 2.22main`–`eq: 2.23main`) and depth-integrated volumetric fluxes
  (`eq: 2.24main`–`eq: 2.24second`).

## Main results

* `interface_noFlux_of_nondegenerate`, `interfacialConcentration_eq_of_equilibrium`,
  `dimInterfacialTension_div_eq_dimless`, `dimSurfaceTension_div_eq_dimless`: Remark 2.1
  (`interfacial_remark`) and rescaling of the constitutive laws.
* `second_deriv_lubricationVel1`, `second_deriv_lubricationVel2`, `lubricationVel1_at_zero`,
  `lubricationVel1_eq_lubricationVel2_at_interface`, `lubricationVel2Deriv_at_freeSurface`,
  `lubricationVel1Deriv_at_interface`, `lubricationVel1_leadingOrder`,
  `lubricationVel2_leadingOrder`: verification of the lubrication momentum equations and boundary
  conditions (`eq: 2.3b`, `eq: 2.4a`–`eq: 2.4h`).
* `volumetricFlux1_eq_sub_capillarityFlux1`, `volumetricFlux2_eq_sub_capillarityFlux2`:
  decomposition of the depth-integrated volumetric fluxes into Marangoni and capillarity parts
  (`eq: 2.22main`–`eq: 2.24second`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

/-! ### 1. Constitutive laws (`main.tex:634–676, 730`, Remark 2.1, `eq: 2.14main`,
  `eq: 2.15main`) -/

/-- Interfacial anti-surfactant concentration $C_{\mathrm{interface}}^* = -\eta_{11}^* c_1^* -
\eta_{12}^* c_2^*$ (`main.tex:652`). -/
def interfacialConcentration (eta11 eta12 c1 c2 : ℝ) : ℝ := -(eta11 * c1) - eta12 * c2

/-- Effective interfacial thickness $\eta_1^* = \eta_{11}^* + \eta_{12}^* K_{\mathrm{eq}}^{-1}$
(`main.tex:655`). -/
def effectiveInterfacialThickness (eta11 eta12 Keq : ℝ) : ℝ := eta11 + eta12 * Keq⁻¹

/-- Under interfacial equilibrium $c_1^* = K_{\mathrm{eq}} c_2^*$ with $K_{\mathrm{eq}} \ne 0$,
the interfacial concentration simplifies to $C_{\mathrm{interface}}^* = -\eta_1^* c_1^*$
(`main.tex:654–655`). -/
theorem interfacialConcentration_eq_of_equilibrium
    (eta11 eta12 Keq c1 c2 : ℝ) (hK : Keq ≠ 0) (heq : c1 = Keq * c2) :
    interfacialConcentration eta11 eta12 c1 c2 =
      -(effectiveInterfacialThickness eta11 eta12 Keq * c1) := by
  unfold interfacialConcentration effectiveInterfacialThickness
  subst heq
  field_simp
  ring

/-- Remark 2.1 (`interfacial_remark`, `main.tex:634–643`): diffusive flux balance
$D_{b_1}^* n_1 = D_{b_2}^* n_2$ together with the equilibrium normal-derivative relation
$n_1 = K_{\mathrm{eq}} n_2$ under the non-degeneracy condition
$K_{\mathrm{eq}} D_{b_1}^* - D_{b_2}^* \ne 0$ forces vanishing normal fluxes $n_1 = n_2 = 0$
(`eq: interface`). -/
theorem interface_noFlux_of_nondegenerate
    (Db1 Db2 Keq n1 n2 : ℝ)
    (hflux : Db1 * n1 = Db2 * n2) (heq : n1 = Keq * n2) (hnd : Keq * Db1 - Db2 ≠ 0) :
    n1 = 0 ∧ n2 = 0 := by
  have h2 : (Keq * Db1 - Db2) * n2 = 0 := by
    rw [heq] at hflux
    linarith
  have hn2 : n2 = 0 := (mul_eq_zero.mp h2).resolve_left hnd
  exact ⟨by rw [heq, hn2, mul_zero], hn2⟩

/-- Dimensional interfacial tension $\sigma_1^* = \sigma_0^* + R^* T^* \eta_1^* c_1^*$ at the
interface $z^* = f^*$ (`eq: 2.14main`, `main.tex:657`). -/
def dimInterfacialTension (sigma0 R T eta1 c1 : ℝ) : ℝ := sigma0 + R * T * eta1 * c1

/-- Dimensional surface tension $\sigma_2^* = \sigma_s^* + R^* T^* \eta_2^* c_2^*$ at the free
surface $z^* = f^* + g^*$ (`eq: 2.15main`, `main.tex:663`). -/
def dimSurfaceTension (sigmaS R T eta2 c2 : ℝ) : ℝ := sigmaS + R * T * eta2 * c2

/-- Dimensionless interfacial tension $\sigma_1 = 1 + \alpha_1 c_1$ at $z = f$ (`main.tex:730`). -/
def dimlessInterfacialTension (alpha1 c1 : ℝ) : ℝ := 1 + alpha1 * c1

/-- Dimensionless surface tension $\sigma_2 = 1 + \alpha_2 c_2$ at $z = f + g$
(`main.tex:730`). -/
def dimlessSurfaceTension (alpha2 c2 : ℝ) : ℝ := 1 + alpha2 * c2

/-- Non-dimensionalization of `dimInterfacialTension` (`eq: 2.14main`) by $\sigma_0^*$ recovers
$\sigma_1 = 1 + \alpha_1 c_1$ with $\alpha_1 = R^* T^* \eta_1^* C_1^* / \sigma_0^*$
(`main.tex:730`). -/
theorem dimInterfacialTension_div_eq_dimless
    (sigma0 R T eta1 C1 c1 : ℝ) (h0 : sigma0 ≠ 0) (hC1 : C1 ≠ 0) :
    dimInterfacialTension sigma0 R T eta1 c1 / sigma0 =
      dimlessInterfacialTension (R * T * eta1 * C1 / sigma0) (c1 / C1) := by
  unfold dimInterfacialTension dimlessInterfacialTension
  field_simp

/-- Non-dimensionalization of `dimSurfaceTension` (`eq: 2.15main`) by $\sigma_s^*$ recovers
$\sigma_2 = 1 + \alpha_2 c_2$ with $\alpha_2 = R^* T^* \eta_2^* C_2^* / \sigma_s^*$
(`main.tex:730`). -/
theorem dimSurfaceTension_div_eq_dimless
    (sigmaS R T eta2 C2 c2 : ℝ) (hS : sigmaS ≠ 0) (hC2 : C2 ≠ 0) :
    dimSurfaceTension sigmaS R T eta2 c2 / sigmaS =
      dimlessSurfaceTension (R * T * eta2 * C2 / sigmaS) (c2 / C2) := by
  unfold dimSurfaceTension dimlessSurfaceTension
  field_simp

/-! ### 2. Lubrication pressure and velocity profiles (`main.tex:731–771`, Appendix A) -/

/-- Upper-layer lubrication pressure $p_2 = -\frac{1}{\mathrm{Ca}_2}\partial_x^2(f + g)$
(`main.tex:1521`). -/
def lubricationPressure2 (Ca2 fxx gxx : ℝ) : ℝ := -(1 / Ca2) * (fxx + gxx)

/-- Lower-layer lubrication pressure
$p_1 = -\frac{\mu}{\mathrm{Ca}_2}\partial_x^2(f + g) - \frac{1}{\mathrm{Ca}_1}\partial_x^2 f$
(`main.tex:1521`). -/
def lubricationPressure1 (mu Ca1 Ca2 fxx gxx : ℝ) : ℝ :=
  -(mu / Ca2) * (fxx + gxx) - (1 / Ca1) * fxx

/-- Free-surface normal stress balance $-p_2 = \frac{1}{\mathrm{Ca}_2}\partial_x^2(f + g)$
(`eq: 2.4f`, `main.tex:741–742`). -/
theorem lubricationPressure2_normalStress (Ca2 fxx gxx : ℝ) :
    -lubricationPressure2 Ca2 fxx gxx = (1 / Ca2) * (fxx + gxx) := by
  unfold lubricationPressure2
  ring

/-- Interface normal stress balance $\mu p_2 - p_1 = \frac{1}{\mathrm{Ca}_1}\partial_x^2 f$
(`eq: 2.4e`, `main.tex:739–740`). -/
theorem lubricationPressure1_normalStress (mu Ca1 Ca2 fxx gxx : ℝ) :
    mu * lubricationPressure2 Ca2 fxx gxx - lubricationPressure1 mu Ca1 Ca2 fxx gxx =
      (1 / Ca1) * fxx := by
  unfold lubricationPressure2 lubricationPressure1
  ring

/-- Lower-layer horizontal lubrication velocity profile $u_1(z)$ (`eq: 2.18main`,
`main.tex:768, 1548–1551`), retaining the full free-surface tangential gradient
$\partial_x c_2 + \partial_z c_2 \partial_x(f + g)$ from `eq: 2.4h`. -/
def lubricationVel1
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) : ℝ :=
  (mu / Ca2) * (fxxx + gxxx) * z * ((f + g) - z / 2) +
    (1 / Ca1) * fxxx * z * (f - z / 2) +
    mu * Ma2 * (c2x + c2z * (fx + gx)) * z +
    Ma1 * c1x * z

/-- Pointwise evaluation formula for `lubricationVel1` at height $z$. -/
theorem lubricationVel1_apply
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) :
    lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z =
      (mu / Ca2) * (fxxx + gxxx) * z * ((f + g) - z / 2) +
        (1 / Ca1) * fxxx * z * (f - z / 2) +
        mu * Ma2 * (c2x + c2z * (fx + gx)) * z +
        Ma1 * c1x * z := by
  unfold lubricationVel1; rfl

/-- Upper-layer horizontal lubrication velocity profile $u_2(z)$ (`eq: 2.6a_velocity_2`,
`main.tex:769–770, 1553`), retaining the full free-surface tangential gradient
$\partial_x c_2 + \partial_z c_2 \partial_x(f + g)$ from `eq: 2.4h`. -/
def lubricationVel2
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) : ℝ :=
  (1 / Ca2) * (fxxx + gxxx) *
      (f * (g + f / 2) * (mu - 1) + z * ((f + g) - z / 2)) +
    (1 / Ca1) * fxxx * (f ^ 2 / 2) +
    Ma2 * (c2x + c2z * (fx + gx)) * (f * (mu - 1) + z) +
    Ma1 * c1x * f

/-- Pointwise evaluation formula for `lubricationVel2` at height $z$. -/
theorem lubricationVel2_apply
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) :
    lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z =
      (1 / Ca2) * (fxxx + gxxx) *
          (f * (g + f / 2) * (mu - 1) + z * ((f + g) - z / 2)) +
        (1 / Ca1) * fxxx * (f ^ 2 / 2) +
        Ma2 * (c2x + c2z * (fx + gx)) * (f * (mu - 1) + z) +
        Ma1 * c1x * f := by
  unfold lubricationVel2; rfl

/-- Vertical shear $\partial_z u_1(z)$ of the lower-layer velocity profile
(`main.tex:1525, 1548`). -/
def lubricationVel1Deriv
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) : ℝ :=
  (mu / Ca2) * (fxxx + gxxx) * ((f + g) - z) +
    (1 / Ca1) * fxxx * (f - z) +
    mu * Ma2 * (c2x + c2z * (fx + gx)) +
    Ma1 * c1x

/-- Vertical shear $\partial_z u_2(z)$ of the upper-layer velocity profile
(`eq: 2.20u_2`, `main.tex:1540`). -/
def lubricationVel2Deriv
    (Ca2 Ma2 f g fx gx fxxx gxxx c2x c2z z : ℝ) : ℝ :=
  (1 / Ca2) * (fxxx + gxxx) * ((f + g) - z) +
    Ma2 * (c2x + c2z * (fx + gx))

/-- Vertical derivative of `lubricationVel1` with respect to $z$. -/
theorem hasDerivAt_lubricationVel1
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) :
    HasDerivAt
      (lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z)
      (lubricationVel1Deriv mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z) z := by
  have hz : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
  have h1 : HasDerivAt (fun t : ℝ ↦ t * ((f + g) - t / 2))
      (1 * ((f + g) - z / 2) + z * (0 - 1 / 2)) z :=
    hz.mul ((hasDerivAt_const z (f + g)).sub (hz.div_const 2))
  have h2 : HasDerivAt (fun t : ℝ ↦ t * (f - t / 2))
      (1 * (f - z / 2) + z * (0 - 1 / 2)) z :=
    hz.mul ((hasDerivAt_const z f).sub (hz.div_const 2))
  have hall :=
    (((h1.const_mul ((mu / Ca2) * (fxxx + gxxx))).add
      (h2.const_mul ((1 / Ca1) * fxxx))).add
      (hz.const_mul (mu * Ma2 * (c2x + c2z * (fx + gx))))).add
      (hz.const_mul (Ma1 * c1x))
  refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, lubricationVel1]
    ring
  · unfold lubricationVel1Deriv
    ring

/-- Continuity of the lower-layer velocity profile `lubricationVel1` in the vertical
coordinate $z$. -/
theorem continuous_lubricationVel1
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    Continuous (lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_lubricationVel1
      mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z).continuousAt

/-- Lower-layer vertical momentum balance $\partial_z^2 u_1 = \partial_x p_1$ (`eq: 2.3b`). -/
theorem hasDerivAt_lubricationVel1Deriv
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) :
    HasDerivAt
      (lubricationVel1Deriv mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z)
      (-(mu / Ca2) * (fxxx + gxxx) - (1 / Ca1) * fxxx) z := by
  have hz : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
  have hall :=
    (((((hasDerivAt_const z (f + g)).sub hz).const_mul ((mu / Ca2) * (fxxx + gxxx))).add
      (((hasDerivAt_const z f).sub hz).const_mul ((1 / Ca1) * fxxx))).add
      (hasDerivAt_const z (mu * Ma2 * (c2x + c2z * (fx + gx))))).add
      (hasDerivAt_const z (Ma1 * c1x))
  refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, lubricationVel1Deriv]
  · ring

/-- Second $z$-derivative of `lubricationVel1` equals $\partial_x p_1$ (`eq: 2.3b`). -/
theorem second_deriv_lubricationVel1
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) :
    deriv (deriv
        (lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z)) z =
      -(mu / Ca2) * (fxxx + gxxx) - (1 / Ca1) * fxxx := by
  have h1 : deriv
      (lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z) =
      lubricationVel1Deriv mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z := by
    ext t
    exact (hasDerivAt_lubricationVel1
      mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z t).deriv
  rw [h1]
  exact (hasDerivAt_lubricationVel1Deriv
    mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z).deriv

/-- Vertical derivative of `lubricationVel2` with respect to $z$. -/
theorem hasDerivAt_lubricationVel2
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) :
    HasDerivAt
      (lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z)
      (lubricationVel2Deriv Ca2 Ma2 f g fx gx fxxx gxxx c2x c2z z) z := by
  have hz : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
  have h1 : HasDerivAt (fun t : ℝ ↦ f * (g + f / 2) * (mu - 1) + t * ((f + g) - t / 2))
      (0 + (1 * ((f + g) - z / 2) + z * (0 - 1 / 2))) z :=
    (hasDerivAt_const z _).add (hz.mul ((hasDerivAt_const z (f + g)).sub (hz.div_const 2)))
  have h2 : HasDerivAt (fun t : ℝ ↦ f * (mu - 1) + t) (0 + 1) z :=
    (hasDerivAt_const z _).add hz
  have hall :=
    (((h1.const_mul ((1 / Ca2) * (fxxx + gxxx))).add
      (hasDerivAt_const z ((1 / Ca1) * fxxx * (f ^ 2 / 2)))).add
      (h2.const_mul (Ma2 * (c2x + c2z * (fx + gx))))).add
      (hasDerivAt_const z (Ma1 * c1x * f))
  refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, lubricationVel2]
  · unfold lubricationVel2Deriv
    ring

/-- Continuity of the upper-layer velocity profile `lubricationVel2` in the vertical
coordinate $z$. -/
theorem continuous_lubricationVel2
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    Continuous (lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_lubricationVel2
      mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z).continuousAt

/-- Upper-layer vertical momentum balance $\partial_z^2 u_2 = \partial_x p_2$ (`eq: 2.3b`). -/
theorem hasDerivAt_lubricationVel2Deriv
    (Ca2 Ma2 f g fx gx fxxx gxxx c2x c2z z : ℝ) :
    HasDerivAt
      (lubricationVel2Deriv Ca2 Ma2 f g fx gx fxxx gxxx c2x c2z)
      (-(1 / Ca2) * (fxxx + gxxx)) z := by
  have hz : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
  have hall :=
    ((((hasDerivAt_const z (f + g)).sub hz).const_mul ((1 / Ca2) * (fxxx + gxxx))).add
      (hasDerivAt_const z (Ma2 * (c2x + c2z * (fx + gx)))))
  refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, lubricationVel2Deriv]
  · ring

/-- Second $z$-derivative of `lubricationVel2` equals $\partial_x p_2$ (`eq: 2.3b`). -/
theorem second_deriv_lubricationVel2
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z : ℝ) :
    deriv (deriv
        (lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z)) z =
      -(1 / Ca2) * (fxxx + gxxx) := by
  have h1 : deriv
      (lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z) =
      lubricationVel2Deriv Ca2 Ma2 f g fx gx fxxx gxxx c2x c2z := by
    ext t
    exact (hasDerivAt_lubricationVel2
      mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z t).deriv
  rw [h1]
  exact (hasDerivAt_lubricationVel2Deriv Ca2 Ma2 f g fx gx fxxx gxxx c2x c2z z).deriv

/-- Substrate no-slip boundary condition $u_1|_{z=0} = 0$ (`eq: 2.4a`, `main.tex:733`). -/
theorem lubricationVel1_at_zero
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z 0 = 0 := by
  unfold lubricationVel1
  ring

/-- Interface velocity continuity $u_1|_{z=f} = u_2|_{z=f}$ (`eq: 2.4b`, `main.tex:734`). -/
theorem lubricationVel1_eq_lubricationVel2_at_interface
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z f =
      lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z f := by
  unfold lubricationVel1 lubricationVel2
  ring

/-- Free-surface tangential stress balance
$\partial_z u_2|_{z=f+g} = \mathrm{Ma}_2(\partial_x c_2 + \partial_z c_2 \partial_x(f + g))$
(`eq: 2.4h`, `main.tex:746–748`). -/
theorem lubricationVel2Deriv_at_freeSurface
    (Ca2 Ma2 f g fx gx fxxx gxxx c2x c2z : ℝ) :
    lubricationVel2Deriv Ca2 Ma2 f g fx gx fxxx gxxx c2x c2z (f + g) =
      Ma2 * (c2x + c2z * (fx + gx)) := by
  unfold lubricationVel2Deriv
  ring

/-- Interface tangential stress balance
$\partial_z u_1|_{z=f} = \mu \partial_z u_2|_{z=f} + \mathrm{Ma}_1 \partial_x c_1^0$
(`eq: 2.4g`, `main.tex:743–745`). -/
theorem lubricationVel1Deriv_at_interface
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    lubricationVel1Deriv mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z f =
      mu * lubricationVel2Deriv Ca2 Ma2 f g fx gx fxxx gxxx c2x c2z f + Ma1 * c1x := by
  unfold lubricationVel1Deriv lubricationVel2Deriv
  ring

/-- Free-surface horizontal velocity $u_2|_{z = f + g}$ (`eq: 2.6a_velocity_2` evaluated at
$z = f + g$). -/
theorem lubricationVel2_at_freeSurface
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z (f + g) =
      (1 / Ca2) * (fxxx + gxxx) * (f * (g + f / 2) * (mu - 1) + (f + g) ^ 2 / 2) +
        (1 / Ca1) * fxxx * (f ^ 2 / 2) +
        Ma2 * (c2x + c2z * (fx + gx)) * (mu * f + g) +
        Ma1 * c1x * f := by
  unfold lubricationVel2
  ring

/-- Leading-order ($\partial_z c_2^0 = 0$) specialization of `lubricationVel1`, matching
`eq: 2.18main` (`main.tex:768`) verbatim. -/
theorem lubricationVel1_leadingOrder
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x z : ℝ) :
    lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x 0 z =
      (mu * (fxxx + gxxx) / Ca2) * z * ((f + g) - z / 2) +
        (fxxx / Ca1) * z * (f - z / 2) +
        mu * z * Ma2 * c2x + z * Ma1 * c1x := by
  unfold lubricationVel1
  ring

/-- Leading-order ($\partial_z c_2^0 = 0$) specialization of `lubricationVel2`, matching
`eq: 2.6a_velocity_2` (`main.tex:769–770`) verbatim. -/
theorem lubricationVel2_leadingOrder
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x z : ℝ) :
    lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x 0 z =
      ((fxxx + gxxx) / Ca2) *
          (f * (g + f / 2) * (mu - 1) + z * ((f + g) - z / 2)) +
        (fxxx / Ca1) * (f ^ 2 / 2) +
        Ma1 * c1x * f + Ma2 * c2x * (f * (mu - 1) + z) := by
  unfold lubricationVel2
  ring

/-! ### 3. Capillarity fluxes (`eq: 2.22main`–`eq: 2.23main`) and volumetric fluxes -/

/-- Lower-layer third-order capillarity flux $Q_1$ (`eq: 2.22main`, `main.tex:780`). -/
def capillarityFlux1 (mu Ca1 Ca2 f g fxxx gxxx : ℝ) : ℝ :=
  -(mu * (fxxx + gxxx) / Ca2) * (f ^ 2 / 2) * (2 * f / 3 + g) -
    (fxxx / Ca1) * (f ^ 3 / 3)

/-- Unfolding lemma for `capillarityFlux1`. -/
theorem capillarityFlux1_def (mu Ca1 Ca2 f g fxxx gxxx : ℝ) :
    capillarityFlux1 mu Ca1 Ca2 f g fxxx gxxx =
      -(mu * (fxxx + gxxx) / Ca2) * (f ^ 2 / 2) * (2 * f / 3 + g) -
        (fxxx / Ca1) * (f ^ 3 / 3) := by
  unfold capillarityFlux1
  rfl

/-- Upper-layer third-order capillarity flux $Q_2$ (`eq: 2.23main`, `main.tex:781`). -/
def capillarityFlux2 (mu Ca1 Ca2 f g fxxx gxxx : ℝ) : ℝ :=
  -((fxxx + gxxx) / Ca2) *
      ((mu - 1) * (f ^ 2 * g + 2 * f * g ^ 2) / 2 +
        (f + g) ^ 3 / 3 - f ^ 2 * (2 * f + 3 * g) / 6) -
    f ^ 2 * g * fxxx / (2 * Ca1)

/-- Unfolding lemma for `capillarityFlux2`. -/
theorem capillarityFlux2_def (mu Ca1 Ca2 f g fxxx gxxx : ℝ) :
    capillarityFlux2 mu Ca1 Ca2 f g fxxx gxxx =
      -((fxxx + gxxx) / Ca2) *
          ((mu - 1) * (f ^ 2 * g + 2 * f * g ^ 2) / 2 +
            (f + g) ^ 3 / 3 - f ^ 2 * (2 * f + 3 * g) / 6) -
        f ^ 2 * g * fxxx / (2 * Ca1) := by
  unfold capillarityFlux2
  rfl

/-- Closed-form lower-layer depth-integrated volumetric flux $\int_0^f u_1(z)\,dz$
(`eq: 2.24main`, `main.tex:774, 780`). -/
def volumetricFlux1
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) : ℝ :=
  (mu / Ca2) * (fxxx + gxxx) * (f ^ 2 / 2) * (2 * f / 3 + g) +
    (1 / Ca1) * fxxx * (f ^ 3 / 3) +
    Ma1 * c1x * (f ^ 2 / 2) +
    mu * Ma2 * (c2x + c2z * (fx + gx)) * (f ^ 2 / 2)

/-- Unfolding lemma for `volumetricFlux1`. -/
theorem volumetricFlux1_def
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    volumetricFlux1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z =
      (mu / Ca2) * (fxxx + gxxx) * (f ^ 2 / 2) * (2 * f / 3 + g) +
        (1 / Ca1) * fxxx * (f ^ 3 / 3) +
        Ma1 * c1x * (f ^ 2 / 2) +
        mu * Ma2 * (c2x + c2z * (fx + gx)) * (f ^ 2 / 2) := by
  unfold volumetricFlux1
  rfl

/-- Closed-form upper-layer depth-integrated volumetric flux $\int_f^{f+g} u_2(z)\,dz$
(`eq: 2.24second`, `main.tex:775, 781`). -/
def volumetricFlux2
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) : ℝ :=
  (1 / Ca2) * (fxxx + gxxx) *
      (f * g * (f / 2 + g) * (mu - 1) + (f + g) ^ 3 / 3 - f ^ 2 / 2 * (2 * f / 3 + g)) +
    (1 / Ca1) * fxxx * (f ^ 2 * g / 2) +
    Ma1 * c1x * (f * g) +
    Ma2 * (c2x + c2z * (fx + gx)) * (g * (mu * f + g / 2))

/-- Unfolding lemma for `volumetricFlux2`. -/
theorem volumetricFlux2_def
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    volumetricFlux2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z =
      (1 / Ca2) * (fxxx + gxxx) *
          (f * g * (f / 2 + g) * (mu - 1) + (f + g) ^ 3 / 3 -
            f ^ 2 / 2 * (2 * f / 3 + g)) +
        (1 / Ca1) * fxxx * (f ^ 2 * g / 2) +
        Ma1 * c1x * (f * g) +
        Ma2 * (c2x + c2z * (fx + gx)) * (g * (mu * f + g / 2)) := by
  unfold volumetricFlux2
  rfl

/-- Decomposition of `volumetricFlux1` into Marangoni flux minus `capillarityFlux1`
(`eq: 2.24main`, `eq: 2.22main`). -/
theorem volumetricFlux1_eq_sub_capillarityFlux1
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    volumetricFlux1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z =
      f ^ 2 * (Ma1 * c1x + mu * Ma2 * (c2x + c2z * (fx + gx))) / 2 -
        capillarityFlux1 mu Ca1 Ca2 f g fxxx gxxx := by
  unfold volumetricFlux1 capillarityFlux1
  ring

/-- Decomposition of `volumetricFlux2` into Marangoni flux minus `capillarityFlux2`
(`eq: 2.24second`, `eq: 2.23main`). -/
theorem volumetricFlux2_eq_sub_capillarityFlux2
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    volumetricFlux2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z =
      f * g * Ma1 * c1x +
        Ma2 * (c2x + c2z * (fx + gx)) * (g * (mu * f + g / 2)) -
        capillarityFlux2 mu Ca1 Ca2 f g fxxx gxxx := by
  unfold volumetricFlux2 capillarityFlux2
  ring

end Papers.arxiv_2502_17205
