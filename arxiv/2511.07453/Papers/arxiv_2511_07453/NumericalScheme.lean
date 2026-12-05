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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Finite Difference Scheme and Algebraic Equivalence

Formalizes the finite-difference discretization of Section 5
(`\eqref{particion1}`–`\eqref{OtroAux4}`) of Umbricht, Rubio, and Tarzia (`arXiv:2511.07453v1`):
uniform 3D grids, dimensionless mesh
and Courant numbers, update/boundary/interface coefficients, and full equivalence between the
direct difference scheme and the explicit algebraic update form.

## Main declarations

* `Papers.arxiv_2511_07453.FDMGrid`, `Papers.arxiv_2511_07453.FDMCoeffs`,
  `Papers.arxiv_2511_07453.mkFDMCoeffs`: 3D partitions and stencil/BC/interface coefficients.
* `Papers.arxiv_2511_07453.rX`, `Papers.arxiv_2511_07453.rY`,
  `Papers.arxiv_2511_07453.cX`, `Papers.arxiv_2511_07453.cY`:
  parabolic mesh and Courant numbers.
* `Papers.arxiv_2511_07453.IsDiscreteFDMScheme`,
  `Papers.arxiv_2511_07453.IsUpdateFormFDMScheme`,
  `Papers.arxiv_2511_07453.isDiscreteFDMScheme_iff_updateForm`: scheme equivalence.

## Source correspondence & errata

- `Paper_GUDRDT_5NOV2025.tex`, Section 5 (`\eqref{particion1}`–`\eqref{OtroAux4}`).
- L804, L809 (`\eqref{Discret_Equat}`): time index starts at `k = 0..nt-1` (`1..n_{t∞}-1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

/-! ### 1. Uniform 3D Partitions and Discretization Coefficients -/

/-- Uniform 3D finite-difference grid (`\eqref{particion1}`–`\eqref{particion4}`), using `0`-based
indices (`i_paper = i + 1`, `nx1_paper = nx1 + 1`, `nx2_paper = nx2 + 1`, etc.). -/
@[ext]
structure FDMGrid where
  /-- Interface `x`-index `nx1 ≥ 2`. -/
  nx1 : ℕ
  /-- Right-boundary `x`-index `nx2 ≥ nx1 + 2`. -/
  nx2 : ℕ
  /-- Top-boundary `y`-index `nw ≥ 2`. -/
  nw : ℕ
  /-- Final time index `nt ≥ 1`. -/
  nt : ℕ
  /-- Uniform `x`-step `Δx > 0`. -/
  dx : ℝ
  /-- Uniform `y`-step `Δy > 0`. -/
  dy : ℝ
  /-- Uniform time step `Δt > 0`. -/
  dt : ℝ
  /-- Layer 1 has interior `x`-nodes (`1 ≤ i < nx1`). -/
  two_le_nx1 : 2 ≤ nx1
  /-- Layer 2 has interior `x`-nodes (`nx1 < i < nx2`). -/
  nx1_add_two_le_nx2 : nx1 + 2 ≤ nx2
  /-- Interior `y`-nodes exist (`1 ≤ j < nw`). -/
  two_le_nw : 2 ≤ nw
  /-- At least one forward time step (`0 ≤ k < nt`). -/
  one_le_nt : 1 ≤ nt
  /-- Positivity of `Δx`. -/
  dx_pos : 0 < dx
  /-- Positivity of `Δy`. -/
  dy_pos : 0 < dy
  /-- Positivity of `Δt`. -/
  dt_pos : 0 < dt

theorem FDMGrid.dx_ne_zero (G : FDMGrid) : G.dx ≠ 0 := G.dx_pos.ne'
theorem FDMGrid.dy_ne_zero (G : FDMGrid) : G.dy ≠ 0 := G.dy_pos.ne'
theorem FDMGrid.dt_ne_zero (G : FDMGrid) : G.dt ≠ 0 := G.dt_pos.ne'
theorem FDMGrid.one_le_nx1 (G : FDMGrid) : 1 ≤ G.nx1 := by have := G.two_le_nx1; omega
theorem FDMGrid.nx1_lt_nx2 (G : FDMGrid) : G.nx1 < G.nx2 := by
  have := G.nx1_add_two_le_nx2; omega
theorem FDMGrid.one_le_nw (G : FDMGrid) : 1 ≤ G.nw := by have := G.two_le_nw; omega

/-- Uniform `x`-grid node `x_i = i * Δx`. -/
@[expose] def FDMGrid.xNode (G : FDMGrid) (i : ℕ) : ℝ := (i : ℝ) * G.dx
theorem FDMGrid.xNode_def (G : FDMGrid) : G.xNode = fun i : ℕ ↦ (i : ℝ) * G.dx := rfl
@[simp] theorem FDMGrid.xNode_apply (G : FDMGrid) (i : ℕ) : G.xNode i = (i : ℝ) * G.dx := rfl

/-- Uniform `y`-grid node `y_j = j * Δy`. -/
@[expose] def FDMGrid.yNode (G : FDMGrid) (j : ℕ) : ℝ := (j : ℝ) * G.dy
theorem FDMGrid.yNode_def (G : FDMGrid) : G.yNode = fun j : ℕ ↦ (j : ℝ) * G.dy := rfl
@[simp] theorem FDMGrid.yNode_apply (G : FDMGrid) (j : ℕ) : G.yNode j = (j : ℝ) * G.dy := rfl

/-- Uniform `t`-grid node `t_k = k * Δt`. -/
@[expose] def FDMGrid.tNode (G : FDMGrid) (k : ℕ) : ℝ := (k : ℝ) * G.dt
theorem FDMGrid.tNode_def (G : FDMGrid) : G.tNode = fun k : ℕ ↦ (k : ℝ) * G.dt := rfl
@[simp] theorem FDMGrid.tNode_apply (G : FDMGrid) (k : ℕ) : G.tNode k = (k : ℝ) * G.dt := rfl

/-- Alignment of `G` with the bilayer geometry `(x₁, x₂, w)` and horizon `t_∞`. -/
@[expose] def FDMGrid.matchesDomain (G : FDMGrid) (g : BilayerGeometry) (tInf : ℝ) : Prop :=
  G.xNode G.nx1 = g.x1 ∧ G.xNode G.nx2 = g.x2 ∧ G.yNode G.nw = g.w ∧ G.tNode G.nt = tInf

theorem FDMGrid.matchesDomain_def (G : FDMGrid) (g : BilayerGeometry) :
    G.matchesDomain g = fun tInf ↦
      G.xNode G.nx1 = g.x1 ∧ G.xNode G.nx2 = g.x2 ∧ G.yNode G.nw = g.w ∧ G.tNode G.nt = tInf :=
  rfl

theorem FDMGrid.matchesDomain_iff (G : FDMGrid) (g : BilayerGeometry) (tInf : ℝ) :
    G.matchesDomain g tInf ↔
      G.xNode G.nx1 = g.x1 ∧ G.xNode G.nx2 = g.x2 ∧ G.yNode G.nw = g.w ∧ G.tNode G.nt = tInf :=
  Iff.rfl

/-- Dimensionless parabolic diffusion mesh number `r_x = α Δt / Δx²`. -/
@[expose] def rX (alpha dt dx : ℝ) : ℝ := alpha * dt / dx ^ 2
theorem rX_def : rX = fun alpha dt dx ↦ alpha * dt / dx ^ 2 := rfl
@[simp] theorem rX_apply (alpha dt dx : ℝ) : rX alpha dt dx = alpha * dt / dx ^ 2 := rfl

/-- Dimensionless parabolic diffusion mesh number `r_y = α Δt / Δy²`. -/
@[expose] def rY (alpha dt dy : ℝ) : ℝ := alpha * dt / dy ^ 2
theorem rY_def : rY = fun alpha dt dy ↦ alpha * dt / dy ^ 2 := rfl
@[simp] theorem rY_apply (alpha dt dy : ℝ) : rY alpha dt dy = alpha * dt / dy ^ 2 := rfl

/-- Dimensionless central-difference Courant number `c_x = β^x Δt / (2 Δx)`. -/
@[expose] def cX (betaX dt dx : ℝ) : ℝ := betaX * dt / (2 * dx)
theorem cX_def : cX = fun betaX dt dx ↦ betaX * dt / (2 * dx) := rfl
@[simp] theorem cX_apply (betaX dt dx : ℝ) : cX betaX dt dx = betaX * dt / (2 * dx) := rfl

/-- Dimensionless central-difference Courant number `c_y = β^y Δt / (2 Δy)`. -/
@[expose] def cY (betaY dt dy : ℝ) : ℝ := betaY * dt / (2 * dy)
theorem cY_def : cY = fun betaY dt dy ↦ betaY * dt / (2 * dy) := rfl
@[simp] theorem cY_apply (betaY dt dy : ℝ) : cY betaY dt dy = betaY * dt / (2 * dy) := rfl

/-- Explicit finite-difference update, boundary, and interface coefficients
(`\eqref{OtroAux}`–`\eqref{OtroAux4}`). -/
@[ext]
structure FDMCoeffs where
  /-- Layer-1 east stencil weight `ζ_{11}`. -/
  zeta11 : ℝ
  /-- Layer-1 north stencil weight `ζ_{12}`. -/
  zeta12 : ℝ
  /-- Layer-1 center stencil weight `ζ_{13}`. -/
  zeta13 : ℝ
  /-- Layer-1 west stencil weight `ζ_{14}`. -/
  zeta14 : ℝ
  /-- Layer-1 south stencil weight `ζ_{15}`. -/
  zeta15 : ℝ
  /-- Layer-2 east stencil weight `ζ_{21}`. -/
  zeta21 : ℝ
  /-- Layer-2 north stencil weight `ζ_{22}`. -/
  zeta22 : ℝ
  /-- Layer-2 center stencil weight `ζ_{23}`. -/
  zeta23 : ℝ
  /-- Layer-2 west stencil weight `ζ_{24}`. -/
  zeta24 : ℝ
  /-- Layer-2 south stencil weight `ζ_{25}`. -/
  zeta25 : ℝ
  /-- Left-boundary parameter `Π_A`. -/
  piA : ℝ
  /-- Right-boundary parameter `Π_B`. -/
  piB : ℝ
  /-- Layer-1 bottom-boundary parameter `Π_{1,0}`. -/
  pi10 : ℝ
  /-- Layer-1 top-boundary parameter `Π_{1,w}`. -/
  pi1w : ℝ
  /-- Layer-2 bottom-boundary parameter `Π_{2,0}`. -/
  pi20 : ℝ
  /-- Layer-2 top-boundary parameter `Π_{2,w}`. -/
  pi2w : ℝ
  /-- Left-boundary factor `ι_A`. -/
  iotaA : ℝ
  /-- Right-boundary factor `ι_B`. -/
  iotaB : ℝ
  /-- Layer-1 bottom factor `ι_{1,0}`. -/
  iota10 : ℝ
  /-- Layer-1 top factor `ι_{1,w}`. -/
  iota1w : ℝ
  /-- Layer-2 bottom factor `ι_{2,0}`. -/
  iota20 : ℝ
  /-- Layer-2 top factor `ι_{2,w}`. -/
  iota2w : ℝ
  /-- Interface resistance ratio `Υ = R / Δx`. -/
  upsilon : ℝ
  /-- Interface layer-1 factor `z_1 = 1 - (β_1^x / α_1) Δx`. -/
  z1 : ℝ
  /-- Interface layer-2 factor `z_2 = 1 + (β_2^x / α_2) Δx`. -/
  z2 : ℝ
  /-- Interface denominator `Λ = κ_1 z_1 + κ_2 z_2 (1 + Υ)`. -/
  lambdaDenom : ℝ
  /-- Interface weight `υ_{11}`. -/
  ups11 : ℝ
  /-- Interface weight `υ_{12}`. -/
  ups12 : ℝ
  /-- Interface weight `υ_{13}`. -/
  ups13 : ℝ
  /-- Interface weight `υ_{14}`. -/
  ups14 : ℝ

/-- Construct `FDMCoeffs` (`\eqref{OtroAux}`–`\eqref{OtroAux4}`) from physical parameters and step
sizes `(dx, dy, dt)`. -/
@[expose] def mkFDMCoeffs (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (dx dy dt : ℝ) : FDMCoeffs :=
  let piA := bc.hA / L1.kappa + L1.beta 0 / L1.alpha
  let piB := bc.hB / L2.kappa - L2.beta 0 / L2.alpha
  let pi10 := bc.h1 / L1.kappa + L1.beta 1 / L1.alpha
  let pi1w := bc.h1 / L1.kappa - L1.beta 1 / L1.alpha
  let pi20 := bc.h2 / L2.kappa + L2.beta 1 / L2.alpha
  let pi2w := bc.h2 / L2.kappa - L2.beta 1 / L2.alpha
  let upsilon := bc.R / dx
  let z1 := 1 - L1.beta 0 / L1.alpha * dx
  let z2 := 1 + L2.beta 0 / L2.alpha * dx
  let lambdaDenom := L1.kappa * z1 + L2.kappa * z2 * (1 + upsilon)
  { zeta11 := rX L1.alpha dt dx - cX (L1.beta 0) dt dx
    zeta12 := rY L1.alpha dt dy - cY (L1.beta 1) dt dy
    zeta13 := 1 + L1.nu * dt - 2 * rX L1.alpha dt dx - 2 * rY L1.alpha dt dy
    zeta14 := rX L1.alpha dt dx + cX (L1.beta 0) dt dx
    zeta15 := rY L1.alpha dt dy + cY (L1.beta 1) dt dy
    zeta21 := rX L2.alpha dt dx - cX (L2.beta 0) dt dx
    zeta22 := rY L2.alpha dt dy - cY (L2.beta 1) dt dy
    zeta23 := 1 + L2.nu * dt - 2 * rX L2.alpha dt dx - 2 * rY L2.alpha dt dy
    zeta24 := rX L2.alpha dt dx + cX (L2.beta 0) dt dx
    zeta25 := rY L2.alpha dt dy + cY (L2.beta 1) dt dy
    piA, piB, pi10, pi1w, pi20, pi2w
    iotaA := 1 / (1 + piA * dx), iotaB := 1 / (1 + piB * dx)
    iota10 := 1 / (1 + pi10 * dy), iota1w := 1 / (1 + pi1w * dy)
    iota20 := 1 / (1 + pi20 * dy), iota2w := 1 / (1 + pi2w * dy)
    upsilon, z1, z2, lambdaDenom
    ups11 := (L1.kappa + L2.kappa * z2 * upsilon) / lambdaDenom
    ups12 := L2.kappa / lambdaDenom
    ups13 := L1.kappa * (1 + upsilon - z1 * upsilon) / lambdaDenom
    ups14 := L2.kappa * (1 + upsilon) / lambdaDenom }

section FDMCoeffsMkLemmas
variable (L1 L2 : ThermalLayer) (bc : BilayerConvection) (dx dy dt : ℝ)

theorem mkFDMCoeffs_zeta11 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta11 = rX L1.alpha dt dx - cX (L1.beta 0) dt dx := rfl
theorem mkFDMCoeffs_zeta12 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta12 = rY L1.alpha dt dy - cY (L1.beta 1) dt dy := rfl
theorem mkFDMCoeffs_zeta13 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta13 =
      1 + L1.nu * dt - 2 * rX L1.alpha dt dx - 2 * rY L1.alpha dt dy := rfl
theorem mkFDMCoeffs_zeta14 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta14 = rX L1.alpha dt dx + cX (L1.beta 0) dt dx := rfl
theorem mkFDMCoeffs_zeta15 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta15 = rY L1.alpha dt dy + cY (L1.beta 1) dt dy := rfl
theorem mkFDMCoeffs_zeta21 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta21 = rX L2.alpha dt dx - cX (L2.beta 0) dt dx := rfl
theorem mkFDMCoeffs_zeta22 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta22 = rY L2.alpha dt dy - cY (L2.beta 1) dt dy := rfl
theorem mkFDMCoeffs_zeta23 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta23 =
      1 + L2.nu * dt - 2 * rX L2.alpha dt dx - 2 * rY L2.alpha dt dy := rfl
theorem mkFDMCoeffs_zeta24 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta24 = rX L2.alpha dt dx + cX (L2.beta 0) dt dx := rfl
theorem mkFDMCoeffs_zeta25 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).zeta25 = rY L2.alpha dt dy + cY (L2.beta 1) dt dy := rfl
theorem mkFDMCoeffs_piA :
    (mkFDMCoeffs L1 L2 bc dx dy dt).piA = bc.hA / L1.kappa + L1.beta 0 / L1.alpha := rfl
theorem mkFDMCoeffs_piB :
    (mkFDMCoeffs L1 L2 bc dx dy dt).piB = bc.hB / L2.kappa - L2.beta 0 / L2.alpha := rfl
theorem mkFDMCoeffs_pi10 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).pi10 = bc.h1 / L1.kappa + L1.beta 1 / L1.alpha := rfl
theorem mkFDMCoeffs_pi1w :
    (mkFDMCoeffs L1 L2 bc dx dy dt).pi1w = bc.h1 / L1.kappa - L1.beta 1 / L1.alpha := rfl
theorem mkFDMCoeffs_pi20 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).pi20 = bc.h2 / L2.kappa + L2.beta 1 / L2.alpha := rfl
theorem mkFDMCoeffs_pi2w :
    (mkFDMCoeffs L1 L2 bc dx dy dt).pi2w = bc.h2 / L2.kappa - L2.beta 1 / L2.alpha := rfl
theorem mkFDMCoeffs_iotaA :
    (mkFDMCoeffs L1 L2 bc dx dy dt).iotaA =
      1 / (1 + (mkFDMCoeffs L1 L2 bc dx dy dt).piA * dx) := rfl
theorem mkFDMCoeffs_iotaB :
    (mkFDMCoeffs L1 L2 bc dx dy dt).iotaB =
      1 / (1 + (mkFDMCoeffs L1 L2 bc dx dy dt).piB * dx) := rfl
theorem mkFDMCoeffs_iota10 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).iota10 =
      1 / (1 + (mkFDMCoeffs L1 L2 bc dx dy dt).pi10 * dy) := rfl
theorem mkFDMCoeffs_iota1w :
    (mkFDMCoeffs L1 L2 bc dx dy dt).iota1w =
      1 / (1 + (mkFDMCoeffs L1 L2 bc dx dy dt).pi1w * dy) := rfl
theorem mkFDMCoeffs_iota20 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).iota20 =
      1 / (1 + (mkFDMCoeffs L1 L2 bc dx dy dt).pi20 * dy) := rfl
theorem mkFDMCoeffs_iota2w :
    (mkFDMCoeffs L1 L2 bc dx dy dt).iota2w =
      1 / (1 + (mkFDMCoeffs L1 L2 bc dx dy dt).pi2w * dy) := rfl
theorem mkFDMCoeffs_upsilon :
    (mkFDMCoeffs L1 L2 bc dx dy dt).upsilon = bc.R / dx := rfl
theorem mkFDMCoeffs_z1 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).z1 = 1 - L1.beta 0 / L1.alpha * dx := rfl
theorem mkFDMCoeffs_z2 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).z2 = 1 + L2.beta 0 / L2.alpha * dx := rfl
theorem mkFDMCoeffs_lambdaDenom :
    (mkFDMCoeffs L1 L2 bc dx dy dt).lambdaDenom =
      L1.kappa * (mkFDMCoeffs L1 L2 bc dx dy dt).z1 +
        L2.kappa * (mkFDMCoeffs L1 L2 bc dx dy dt).z2 *
          (1 + (mkFDMCoeffs L1 L2 bc dx dy dt).upsilon) := rfl
theorem mkFDMCoeffs_ups11 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).ups11 =
      (L1.kappa + L2.kappa * (mkFDMCoeffs L1 L2 bc dx dy dt).z2 *
          (mkFDMCoeffs L1 L2 bc dx dy dt).upsilon) /
        (mkFDMCoeffs L1 L2 bc dx dy dt).lambdaDenom := rfl
theorem mkFDMCoeffs_ups12 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).ups12 =
      L2.kappa / (mkFDMCoeffs L1 L2 bc dx dy dt).lambdaDenom := rfl
theorem mkFDMCoeffs_ups13 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).ups13 =
      L1.kappa * (1 + (mkFDMCoeffs L1 L2 bc dx dy dt).upsilon -
          (mkFDMCoeffs L1 L2 bc dx dy dt).z1 * (mkFDMCoeffs L1 L2 bc dx dy dt).upsilon) /
        (mkFDMCoeffs L1 L2 bc dx dy dt).lambdaDenom := rfl
theorem mkFDMCoeffs_ups14 :
    (mkFDMCoeffs L1 L2 bc dx dy dt).ups14 =
      L2.kappa * (1 + (mkFDMCoeffs L1 L2 bc dx dy dt).upsilon) /
        (mkFDMCoeffs L1 L2 bc dx dy dt).lambdaDenom := rfl

end FDMCoeffsMkLemmas

/-! ### 2. Discrete PDE/BC/Interface System and Algebraic Equivalence -/

/-- Direct finite-difference discretization of `\eqref{Ec_Parab}`–`\eqref{Cond_Inicial}`:
forward in time and central in space on interior nodes (`0 ≤ k < nt`), one-sided differences on
boundaries and interface (`1 ≤ k ≤ nt`), and initial data (`k = 0`). -/
def IsDiscreteFDMScheme (G : FDMGrid) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (s1 s2 : ℕ → ℕ → ℕ → ℝ) (T10 T20 : ℕ → ℕ → ℝ)
    (U1 U2 : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i < G.nx1 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
    (U1 i j (k + 1) - U1 i j k) / G.dt =
      L1.alpha * ((U1 (i + 1) j k - 2 * U1 i j k + U1 (i - 1) j k) / G.dx ^ 2 +
          (U1 i (j + 1) k - 2 * U1 i j k + U1 i (j - 1) k) / G.dy ^ 2) -
        L1.beta 0 * ((U1 (i + 1) j k - U1 (i - 1) j k) / (2 * G.dx)) -
        L1.beta 1 * ((U1 i (j + 1) k - U1 i (j - 1) k) / (2 * G.dy)) +
        L1.nu * U1 i j k + s1 i j k) ∧
  (∀ i, G.nx1 < i → i < G.nx2 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
    (U2 i j (k + 1) - U2 i j k) / G.dt =
      L2.alpha * ((U2 (i + 1) j k - 2 * U2 i j k + U2 (i - 1) j k) / G.dx ^ 2 +
          (U2 i (j + 1) k - 2 * U2 i j k + U2 i (j - 1) k) / G.dy ^ 2) -
        L2.beta 0 * ((U2 (i + 1) j k - U2 (i - 1) j k) / (2 * G.dx)) -
        L2.beta 1 * ((U2 i (j + 1) k - U2 i (j - 1) k) / (2 * G.dy)) +
        L2.nu * U2 i j k + s2 i j k) ∧
  (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
    L1.kappa * ((U1 1 j k - U1 0 j k) / G.dx) =
      (bc.hA + L1.rho * L1.cHeat * L1.beta 0) * U1 0 j k) ∧
  (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
    L2.kappa * ((U2 G.nx2 j k - U2 (G.nx2 - 1) j k) / G.dx) =
      (-bc.hB + L2.rho * L2.cHeat * L2.beta 0) * U2 G.nx2 j k) ∧
  (∀ i, 1 ≤ i → i < G.nx1 → ∀ k, 1 ≤ k → k ≤ G.nt →
    L1.kappa * ((U1 i 1 k - U1 i 0 k) / G.dy) =
      (bc.h1 + L1.rho * L1.cHeat * L1.beta 1) * U1 i 0 k) ∧
  (∀ i, 1 ≤ i → i < G.nx1 → ∀ k, 1 ≤ k → k ≤ G.nt →
    L1.kappa * ((U1 i G.nw k - U1 i (G.nw - 1) k) / G.dy) =
      (-bc.h1 + L1.rho * L1.cHeat * L1.beta 1) * U1 i G.nw k) ∧
  (∀ i, G.nx1 < i → i < G.nx2 → ∀ k, 1 ≤ k → k ≤ G.nt →
    L2.kappa * ((U2 i 1 k - U2 i 0 k) / G.dy) =
      (bc.h2 + L2.rho * L2.cHeat * L2.beta 1) * U2 i 0 k) ∧
  (∀ i, G.nx1 < i → i < G.nx2 → ∀ k, 1 ≤ k → k ≤ G.nt →
    L2.kappa * ((U2 i G.nw k - U2 i (G.nw - 1) k) / G.dy) =
      (-bc.h2 + L2.rho * L2.cHeat * L2.beta 1) * U2 i G.nw k) ∧
  (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
    U2 G.nx1 j k = U1 G.nx1 j k + bc.R * ((U1 G.nx1 j k - U1 (G.nx1 - 1) j k) / G.dx)) ∧
  (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
    L2.kappa * ((U2 (G.nx1 + 1) j k - U2 G.nx1 j k) / G.dx) -
        L2.rho * L2.cHeat * L2.beta 0 * U2 G.nx1 j k =
      L1.kappa * ((U1 G.nx1 j k - U1 (G.nx1 - 1) j k) / G.dx) -
        L1.rho * L1.cHeat * L1.beta 0 * U1 G.nx1 j k) ∧
  (∀ i ≤ G.nx1, ∀ j ≤ G.nw, U1 i j 0 = T10 i j) ∧
  (∀ i, G.nx1 ≤ i → i ≤ G.nx2 → ∀ j ≤ G.nw, U2 i j 0 = T20 i j)

/-- Unfolding characterization of `IsDiscreteFDMScheme`. -/
theorem isDiscreteFDMScheme_iff (G : FDMGrid) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
    (s1 s2 : ℕ → ℕ → ℕ → ℝ) (T10 T20 : ℕ → ℕ → ℝ)
    (U1 U2 : ℕ → ℕ → ℕ → ℝ) :
    IsDiscreteFDMScheme G L1 L2 bc s1 s2 T10 T20 U1 U2 ↔
      (∀ i, 1 ≤ i → i < G.nx1 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
        (U1 i j (k + 1) - U1 i j k) / G.dt =
          L1.alpha * ((U1 (i + 1) j k - 2 * U1 i j k + U1 (i - 1) j k) / G.dx ^ 2 +
              (U1 i (j + 1) k - 2 * U1 i j k + U1 i (j - 1) k) / G.dy ^ 2) -
            L1.beta 0 * ((U1 (i + 1) j k - U1 (i - 1) j k) / (2 * G.dx)) -
            L1.beta 1 * ((U1 i (j + 1) k - U1 i (j - 1) k) / (2 * G.dy)) +
            L1.nu * U1 i j k + s1 i j k) ∧
      (∀ i, G.nx1 < i → i < G.nx2 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
        (U2 i j (k + 1) - U2 i j k) / G.dt =
          L2.alpha * ((U2 (i + 1) j k - 2 * U2 i j k + U2 (i - 1) j k) / G.dx ^ 2 +
              (U2 i (j + 1) k - 2 * U2 i j k + U2 i (j - 1) k) / G.dy ^ 2) -
            L2.beta 0 * ((U2 (i + 1) j k - U2 (i - 1) j k) / (2 * G.dx)) -
            L2.beta 1 * ((U2 i (j + 1) k - U2 i (j - 1) k) / (2 * G.dy)) +
            L2.nu * U2 i j k + s2 i j k) ∧
      (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
        L1.kappa * ((U1 1 j k - U1 0 j k) / G.dx) =
          (bc.hA + L1.rho * L1.cHeat * L1.beta 0) * U1 0 j k) ∧
      (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
        L2.kappa * ((U2 G.nx2 j k - U2 (G.nx2 - 1) j k) / G.dx) =
          (-bc.hB + L2.rho * L2.cHeat * L2.beta 0) * U2 G.nx2 j k) ∧
      (∀ i, 1 ≤ i → i < G.nx1 → ∀ k, 1 ≤ k → k ≤ G.nt →
        L1.kappa * ((U1 i 1 k - U1 i 0 k) / G.dy) =
          (bc.h1 + L1.rho * L1.cHeat * L1.beta 1) * U1 i 0 k) ∧
      (∀ i, 1 ≤ i → i < G.nx1 → ∀ k, 1 ≤ k → k ≤ G.nt →
        L1.kappa * ((U1 i G.nw k - U1 i (G.nw - 1) k) / G.dy) =
          (-bc.h1 + L1.rho * L1.cHeat * L1.beta 1) * U1 i G.nw k) ∧
      (∀ i, G.nx1 < i → i < G.nx2 → ∀ k, 1 ≤ k → k ≤ G.nt →
        L2.kappa * ((U2 i 1 k - U2 i 0 k) / G.dy) =
          (bc.h2 + L2.rho * L2.cHeat * L2.beta 1) * U2 i 0 k) ∧
      (∀ i, G.nx1 < i → i < G.nx2 → ∀ k, 1 ≤ k → k ≤ G.nt →
        L2.kappa * ((U2 i G.nw k - U2 i (G.nw - 1) k) / G.dy) =
          (-bc.h2 + L2.rho * L2.cHeat * L2.beta 1) * U2 i G.nw k) ∧
      (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
        U2 G.nx1 j k = U1 G.nx1 j k + bc.R * ((U1 G.nx1 j k - U1 (G.nx1 - 1) j k) / G.dx)) ∧
      (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
        L2.kappa * ((U2 (G.nx1 + 1) j k - U2 G.nx1 j k) / G.dx) -
            L2.rho * L2.cHeat * L2.beta 0 * U2 G.nx1 j k =
          L1.kappa * ((U1 G.nx1 j k - U1 (G.nx1 - 1) j k) / G.dx) -
            L1.rho * L1.cHeat * L1.beta 0 * U1 G.nx1 j k) ∧
      (∀ i ≤ G.nx1, ∀ j ≤ G.nw, U1 i j 0 = T10 i j) ∧
      (∀ i, G.nx1 ≤ i → i ≤ G.nx2 → ∀ j ≤ G.nw, U2 i j 0 = T20 i j) := Iff.rfl

/-- Explicit algebraic update formulation `\eqref{Discret_Equat}`–`\eqref{Discret_Cond_Inicial}`
using `0`-indexed interior time steps `0 ≤ k < G.nt` (fixing the paper's `k = 2..n_{t∞}` typo). -/
def IsUpdateFormFDMScheme (G : FDMGrid) (c : FDMCoeffs) (s1 s2 : ℕ → ℕ → ℕ → ℝ)
    (T10 T20 : ℕ → ℕ → ℝ) (U1 U2 : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i < G.nx1 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
    U1 i j (k + 1) =
      c.zeta11 * U1 (i + 1) j k + c.zeta12 * U1 i (j + 1) k + c.zeta13 * U1 i j k +
        c.zeta14 * U1 (i - 1) j k + c.zeta15 * U1 i (j - 1) k + s1 i j k * G.dt) ∧
  (∀ i, G.nx1 < i → i < G.nx2 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
    U2 i j (k + 1) =
      c.zeta21 * U2 (i + 1) j k + c.zeta22 * U2 i (j + 1) k + c.zeta23 * U2 i j k +
        c.zeta24 * U2 (i - 1) j k + c.zeta25 * U2 i (j - 1) k + s2 i j k * G.dt) ∧
  (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt → U1 0 j k = c.iotaA * U1 1 j k) ∧
  (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
    U2 G.nx2 j k = c.iotaB * U2 (G.nx2 - 1) j k) ∧
  (∀ i, 1 ≤ i → i < G.nx1 → ∀ k, 1 ≤ k → k ≤ G.nt → U1 i 0 k = c.iota10 * U1 i 1 k) ∧
  (∀ i, 1 ≤ i → i < G.nx1 → ∀ k, 1 ≤ k → k ≤ G.nt →
    U1 i G.nw k = c.iota1w * U1 i (G.nw - 1) k) ∧
  (∀ i, G.nx1 < i → i < G.nx2 → ∀ k, 1 ≤ k → k ≤ G.nt → U2 i 0 k = c.iota20 * U2 i 1 k) ∧
  (∀ i, G.nx1 < i → i < G.nx2 → ∀ k, 1 ≤ k → k ≤ G.nt →
    U2 i G.nw k = c.iota2w * U2 i (G.nw - 1) k) ∧
  (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
    U1 G.nx1 j k = c.ups11 * U1 (G.nx1 - 1) j k + c.ups12 * U2 (G.nx1 + 1) j k) ∧
  (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
    U2 G.nx1 j k = c.ups13 * U1 (G.nx1 - 1) j k + c.ups14 * U2 (G.nx1 + 1) j k) ∧
  (∀ i ≤ G.nx1, ∀ j ≤ G.nw, U1 i j 0 = T10 i j) ∧
  (∀ i, G.nx1 ≤ i → i ≤ G.nx2 → ∀ j ≤ G.nw, U2 i j 0 = T20 i j)

/-- Unfolding characterization of `IsUpdateFormFDMScheme`. -/
theorem isUpdateFormFDMScheme_iff (G : FDMGrid) (c : FDMCoeffs) (s1 s2 : ℕ → ℕ → ℕ → ℝ)
    (T10 T20 : ℕ → ℕ → ℝ) (U1 U2 : ℕ → ℕ → ℕ → ℝ) :
    IsUpdateFormFDMScheme G c s1 s2 T10 T20 U1 U2 ↔
      (∀ i, 1 ≤ i → i < G.nx1 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
        U1 i j (k + 1) =
          c.zeta11 * U1 (i + 1) j k + c.zeta12 * U1 i (j + 1) k + c.zeta13 * U1 i j k +
            c.zeta14 * U1 (i - 1) j k + c.zeta15 * U1 i (j - 1) k + s1 i j k * G.dt) ∧
      (∀ i, G.nx1 < i → i < G.nx2 → ∀ j, 1 ≤ j → j < G.nw → ∀ k < G.nt,
        U2 i j (k + 1) =
          c.zeta21 * U2 (i + 1) j k + c.zeta22 * U2 i (j + 1) k + c.zeta23 * U2 i j k +
            c.zeta24 * U2 (i - 1) j k + c.zeta25 * U2 i (j - 1) k + s2 i j k * G.dt) ∧
      (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt → U1 0 j k = c.iotaA * U1 1 j k) ∧
      (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
        U2 G.nx2 j k = c.iotaB * U2 (G.nx2 - 1) j k) ∧
      (∀ i, 1 ≤ i → i < G.nx1 → ∀ k, 1 ≤ k → k ≤ G.nt → U1 i 0 k = c.iota10 * U1 i 1 k) ∧
      (∀ i, 1 ≤ i → i < G.nx1 → ∀ k, 1 ≤ k → k ≤ G.nt →
        U1 i G.nw k = c.iota1w * U1 i (G.nw - 1) k) ∧
      (∀ i, G.nx1 < i → i < G.nx2 → ∀ k, 1 ≤ k → k ≤ G.nt → U2 i 0 k = c.iota20 * U2 i 1 k) ∧
      (∀ i, G.nx1 < i → i < G.nx2 → ∀ k, 1 ≤ k → k ≤ G.nt →
        U2 i G.nw k = c.iota2w * U2 i (G.nw - 1) k) ∧
      (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
        U1 G.nx1 j k = c.ups11 * U1 (G.nx1 - 1) j k + c.ups12 * U2 (G.nx1 + 1) j k) ∧
      (∀ j, 1 ≤ j → j ≤ G.nw → ∀ k, 1 ≤ k → k ≤ G.nt →
        U2 G.nx1 j k = c.ups13 * U1 (G.nx1 - 1) j k + c.ups14 * U2 (G.nx1 + 1) j k) ∧
      (∀ i ≤ G.nx1, ∀ j ≤ G.nw, U1 i j 0 = T10 i j) ∧
      (∀ i, G.nx1 ≤ i → i ≤ G.nx2 → ∀ j ≤ G.nw, U2 i j 0 = T20 i j) := Iff.rfl

private theorem pde_step_iff_stencil {α bx by_ ν dt dx dy s uNext uC uE uW uN uS : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) (hdy : dy ≠ 0) :
    ((uNext - uC) / dt =
        α * ((uE - 2 * uC + uW) / dx ^ 2 + (uN - 2 * uC + uS) / dy ^ 2) -
          bx * ((uE - uW) / (2 * dx)) - by_ * ((uN - uS) / (2 * dy)) + ν * uC + s) ↔
      uNext =
        (rX α dt dx - cX bx dt dx) * uE + (rY α dt dy - cY by_ dt dy) * uN +
          (1 + ν * dt - 2 * rX α dt dx - 2 * rY α dt dy) * uC +
          (rX α dt dx + cX bx dt dx) * uW + (rY α dt dy + cY by_ dt dy) * uS + s * dt := by
  simp only [rX_apply, rY_apply, cX_apply, cY_apply]
  constructor <;> intro h <;>
    [apply eq_of_sub_eq_zero; rw [← sub_eq_zero]] <;>
    [have h0 := congrArg (· * dt) h; have h0 := h] <;>
    field_simp [hdt, hdx, hdy] at h0 ⊢ <;> linarith

private theorem robin_fwd_iff {κ ρ C β α hh h u0 u1 : ℝ}
    (hκ : κ ≠ 0) (hα : α ≠ 0) (hρC : ρ * C = κ / α) (hh_ne : h ≠ 0)
    (hden : 1 + (hh / κ + β / α) * h ≠ 0) :
    κ * ((u1 - u0) / h) = (hh + ρ * C * β) * u0 ↔
      u0 = (1 / (1 + (hh / κ + β / α) * h)) * u1 := by
  rw [hρC]
  have h1 : κ * ((u1 - u0) / h) = (hh + κ / α * β) * u0 ↔
      (1 + (hh / κ + β / α) * h) * u0 = u1 := by
    constructor <;> intro hq <;>
      [have h0 := congrArg (· * (h / κ)) hq; have h0 := congrArg (· * (κ / h)) hq] <;>
      field_simp [hκ, hα, hh_ne] at h0 ⊢ <;> linarith
  exact h1.trans
    ⟨fun h0 ↦ by rw [← h0, ← mul_assoc, one_div, inv_mul_cancel₀ hden, one_mul],
     fun h0 ↦ by rw [h0, ← mul_assoc, mul_one_div_cancel hden, one_mul]⟩

private theorem robin_bwd_iff {κ ρ C β α hh h u0 u1 : ℝ}
    (hκ : κ ≠ 0) (hα : α ≠ 0) (hρC : ρ * C = κ / α) (hh_ne : h ≠ 0)
    (hden : 1 + (hh / κ - β / α) * h ≠ 0) :
    κ * ((u1 - u0) / h) = (-hh + ρ * C * β) * u1 ↔
      u1 = (1 / (1 + (hh / κ - β / α) * h)) * u0 := by
  rw [hρC]
  have h1 : κ * ((u1 - u0) / h) = (-hh + κ / α * β) * u1 ↔
      (1 + (hh / κ - β / α) * h) * u1 = u0 := by
    constructor <;> intro hq <;>
      [have h0 := congrArg (· * (h / κ)) hq; have h0 := congrArg (· * (κ / h)) hq] <;>
      field_simp [hκ, hα, hh_ne] at h0 ⊢ <;> linarith
  exact h1.trans
    ⟨fun h0 ↦ by rw [← h0, ← mul_assoc, one_div, inv_mul_cancel₀ hden, one_mul],
     fun h0 ↦ by rw [h0, ← mul_assoc, mul_one_div_cancel hden, one_mul]⟩

private theorem interface_iff (L1 L2 : ThermalLayer) (bc : BilayerConvection) (dx : ℝ)
    (hdx : dx ≠ 0)
    (hLam : L1.kappa * (1 - L1.beta 0 / L1.alpha * dx) +
      L2.kappa * (1 + L2.beta 0 / L2.alpha * dx) * (1 + bc.R / dx) ≠ 0)
    (u1 u2 a b : ℝ) :
    (u2 = u1 + bc.R * ((u1 - a) / dx) ∧
        L2.kappa * ((b - u2) / dx) - L2.rho * L2.cHeat * L2.beta 0 * u2 =
          L1.kappa * ((u1 - a) / dx) - L1.rho * L1.cHeat * L1.beta 0 * u1) ↔
      (u1 = (L1.kappa + L2.kappa * (1 + L2.beta 0 / L2.alpha * dx) * (bc.R / dx)) /
            (L1.kappa * (1 - L1.beta 0 / L1.alpha * dx) +
              L2.kappa * (1 + L2.beta 0 / L2.alpha * dx) * (1 + bc.R / dx)) * a +
          L2.kappa / (L1.kappa * (1 - L1.beta 0 / L1.alpha * dx) +
            L2.kappa * (1 + L2.beta 0 / L2.alpha * dx) * (1 + bc.R / dx)) * b ∧
        u2 = L1.kappa * (1 + bc.R / dx - (1 - L1.beta 0 / L1.alpha * dx) * (bc.R / dx)) /
            (L1.kappa * (1 - L1.beta 0 / L1.alpha * dx) +
              L2.kappa * (1 + L2.beta 0 / L2.alpha * dx) * (1 + bc.R / dx)) * a +
          L2.kappa * (1 + bc.R / dx) /
            (L1.kappa * (1 - L1.beta 0 / L1.alpha * dx) +
              L2.kappa * (1 + L2.beta 0 / L2.alpha * dx) * (1 + bc.R / dx)) * b) := by
  have ha1 := L1.alpha_ne_zero; have ha2 := L2.alpha_ne_zero
  rw [L1.rho_mul_cHeat_eq_kappa_div_alpha, L2.rho_mul_cHeat_eq_kappa_div_alpha]
  set z1 := 1 - L1.beta 0 / L1.alpha * dx
  set z2 := 1 + L2.beta 0 / L2.alpha * dx
  set ups := bc.R / dx
  set lam := L1.kappa * z1 + L2.kappa * z2 * (1 + ups)
  constructor
  · rintro ⟨hj, hf⟩
    have hu2 : u2 = (1 + ups) * u1 - ups * a := by
      dsimp only [ups]; field_simp [hdx] at hj ⊢; linarith
    have hfl : L2.kappa * b - L2.kappa * z2 * u2 = L1.kappa * z1 * u1 - L1.kappa * a := by
      have := congrArg (· * dx) hf
      dsimp only [z1, z2]; field_simp [hdx, ha1, ha2] at this ⊢; linarith
    have hlam_u1 : lam * u1 = (L1.kappa + L2.kappa * z2 * ups) * a + L2.kappa * b := by
      rw [hu2] at hfl; dsimp only [lam]; linarith
    have hu1_eq : u1 = (L1.kappa + L2.kappa * z2 * ups) / lam * a + L2.kappa / lam * b := by
      apply mul_left_cancel₀ hLam
      calc lam * u1 = (L1.kappa + L2.kappa * z2 * ups) * a + L2.kappa * b := hlam_u1
        _ = lam * ((L1.kappa + L2.kappa * z2 * ups) / lam * a + L2.kappa / lam * b) := by
            field_simp [hLam]
    refine ⟨hu1_eq, ?_⟩
    rw [hu2, hu1_eq]
    apply mul_left_cancel₀ hLam
    field_simp [hLam]; dsimp only [lam]; ring
  · rintro ⟨hu1, hu2⟩
    have h1 : u2 = (1 + ups) * u1 - ups * a := by
      apply mul_left_cancel₀ hLam
      rw [hu1, hu2]; field_simp [hLam]; dsimp only [lam]; ring
    have h2 : L2.kappa * b - L2.kappa * z2 * u2 = L1.kappa * z1 * u1 - L1.kappa * a := by
      apply mul_left_cancel₀ hLam
      rw [hu1, hu2]; field_simp [hLam]; dsimp only [lam]; ring
    refine ⟨?_, ?_⟩
    · rw [h1]; dsimp only [ups]; field_simp [hdx]; ring
    · have hdx_eq := congrArg (· / dx) h2
      dsimp only [z1, z2] at hdx_eq
      apply eq_of_sub_eq_zero; field_simp [hdx, ha1, ha2] at hdx_eq ⊢; linarith

/-- Full algebraic equivalence between `IsDiscreteFDMScheme` and `IsUpdateFormFDMScheme`
(`\eqref{Discret_Equat}`–`\eqref{OtroAux4}`) when all elimination denominators are nonzero. -/
theorem isDiscreteFDMScheme_iff_updateForm (G : FDMGrid) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (s1 s2 : ℕ → ℕ → ℕ → ℝ) (T10 T20 : ℕ → ℕ → ℝ)
    (U1 U2 : ℕ → ℕ → ℕ → ℝ)
    (hA : 1 + (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt).piA * G.dx ≠ 0)
    (hB : 1 + (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt).piB * G.dx ≠ 0)
    (h10 : 1 + (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt).pi10 * G.dy ≠ 0)
    (h1w : 1 + (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt).pi1w * G.dy ≠ 0)
    (h20 : 1 + (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt).pi20 * G.dy ≠ 0)
    (h2w : 1 + (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt).pi2w * G.dy ≠ 0)
    (hLam : (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt).lambdaDenom ≠ 0) :
    IsDiscreteFDMScheme G L1 L2 bc s1 s2 T10 T20 U1 U2 ↔
      IsUpdateFormFDMScheme G (mkFDMCoeffs L1 L2 bc G.dx G.dy G.dt) s1 s2 T10 T20 U1 U2 := by
  have hk1 := L1.kappa_ne_zero; have hk2 := L2.kappa_ne_zero
  have ha1 := L1.alpha_ne_zero; have ha2 := L2.alpha_ne_zero
  have hr1 := L1.rho_mul_cHeat_eq_kappa_div_alpha
  have hr2 := L2.rho_mul_cHeat_eq_kappa_div_alpha
  have hdt := G.dt_ne_zero; have hdx := G.dx_ne_zero; have hdy := G.dy_ne_zero
  rw [isDiscreteFDMScheme_iff, isUpdateFormFDMScheme_iff]
  simp only [mkFDMCoeffs_zeta11, mkFDMCoeffs_zeta12, mkFDMCoeffs_zeta13, mkFDMCoeffs_zeta14,
    mkFDMCoeffs_zeta15, mkFDMCoeffs_zeta21, mkFDMCoeffs_zeta22, mkFDMCoeffs_zeta23,
    mkFDMCoeffs_zeta24, mkFDMCoeffs_zeta25, mkFDMCoeffs_iotaA, mkFDMCoeffs_iotaB,
    mkFDMCoeffs_iota10, mkFDMCoeffs_iota1w, mkFDMCoeffs_iota20, mkFDMCoeffs_iota2w,
    mkFDMCoeffs_piA, mkFDMCoeffs_piB, mkFDMCoeffs_pi10, mkFDMCoeffs_pi1w, mkFDMCoeffs_pi20,
    mkFDMCoeffs_pi2w, mkFDMCoeffs_ups11, mkFDMCoeffs_ups12, mkFDMCoeffs_ups13, mkFDMCoeffs_ups14,
    mkFDMCoeffs_lambdaDenom, mkFDMCoeffs_upsilon, mkFDMCoeffs_z1, mkFDMCoeffs_z2]
  simp only [pde_step_iff_stencil hdt hdx hdy, robin_fwd_iff hk1 ha1 hr1 hdx hA,
    robin_bwd_iff hk2 ha2 hr2 hdx hB, robin_fwd_iff hk1 ha1 hr1 hdy h10,
    robin_bwd_iff hk1 ha1 hr1 hdy h1w, robin_fwd_iff hk2 ha2 hr2 hdy h20,
    robin_bwd_iff hk2 ha2 hr2 hdy h2w]
  constructor <;>
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10', h11, h12⟩ <;>
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, h11, h12⟩ <;>
    intro j hj1 hj2 k hk1' hk2'
  · exact ((interface_iff L1 L2 bc G.dx hdx hLam ..).mp
      ⟨h9 j hj1 hj2 k hk1' hk2', h10' j hj1 hj2 k hk1' hk2'⟩).1
  · exact ((interface_iff L1 L2 bc G.dx hdx hLam ..).mp
      ⟨h9 j hj1 hj2 k hk1' hk2', h10' j hj1 hj2 k hk1' hk2'⟩).2
  · exact ((interface_iff L1 L2 bc G.dx hdx hLam ..).mpr
      ⟨h9 j hj1 hj2 k hk1' hk2', h10' j hj1 hj2 k hk1' hk2'⟩).1
  · exact ((interface_iff L1 L2 bc G.dx hdx hLam ..).mpr
      ⟨h9 j hj1 hj2 k hk1' hk2', h10' j hj1 hj2 k hk1' hk2'⟩).2

end Papers.arxiv_2511_07453
