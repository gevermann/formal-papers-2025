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

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.RectangleSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bilayer 2D Convection-Diffusion-Reaction-Source Model

Formalizes the mathematical model, nondimensional parameters, and exponential moving-frame
substitution of Sections 2 and 3.1 of Umbricht, Rubio, and Tarzia (`arXiv:2511.07453v1`).

## Main declarations

* `Papers.arxiv_2511_07453.pt`, `Papers.arxiv_2511_07453.layer1Box`,
  `Papers.arxiv_2511_07453.layer2Box`: canonical planar points and layer boxes in
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2511_07453.cdrsOp`: parabolic CDRS differential operator
  `α * Δ T - ⟪β, ∇ T⟫ + ν * T`.
* `Papers.arxiv_2511_07453.BilayerGeometry`, `Papers.arxiv_2511_07453.ThermalLayer`,
  `Papers.arxiv_2511_07453.BilayerConvection`: physical and geometric parameter structures.
* `Papers.arxiv_2511_07453.IsRegularLayerField`,
  `Papers.arxiv_2511_07453.IsBilayerCDRSSolution`: dimensional bilayer PDE, Robin-advective BCs,
  interface jump/flux/matching conditions, and initial conditions.
* `Papers.arxiv_2511_07453.DimlessCoefficients`,
  `Papers.arxiv_2511_07453.mkDimlessCoefficients`,
  `Papers.arxiv_2511_07453.IsDimlessBilayerSolution`: dimensionless coefficients and solution
  predicate.
* `Papers.arxiv_2511_07453.ShiftedCoefficients`,
  `Papers.arxiv_2511_07453.mkShiftedCoefficients`,
  `Papers.arxiv_2511_07453.IsShiftedBilayerSolution`: advection-eliminated coefficients,
  exponential moving-frame maps, and shifted solution predicate.

## Source correspondence

- `Paper_GUDRDT_5NOV2025.tex`, Section 2 (Eqs. (1)–(6), Fig. 1).
- `Paper_GUDRDT_5NOV2025.tex`, Section 3 (Eqs. (7)–(14)).

## Formalization notes

- In Eq. (14), `ξ = exp((1/2) * x̄₁ * (χ₁^x̄ - χ₂^x̄))` contains a spurious factor `1/2`;
  `mkShiftedCoefficients` stores the repaired factor `xi = exp(x̄₁ * (χ₁^x̄ - χ₂^x̄))` alongside
  `xiPaper` for formal refutation in `ShiftEquivalence.lean`.
-/

@[expose] public section

namespace TauCeti.PDE
export PaperLib.Analysis.PDE (partialDeriv)
end TauCeti.PDE

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter InnerProductSpace Laplacian Set TopologicalSpace
open scoped Gradient RealInnerProductSpace

/-! ### 1. Planar Coordinates, Boxes, and Differential Operators -/

/-- Canonical planar coordinate embedding `(x, y) ↦ ![x, y]` into `EuclideanSpace ℝ (Fin 2)`. -/
def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

theorem pt_def (x y : ℝ) :
    pt x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := rfl

@[simp]
theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl

@[simp]
theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

@[simp]
theorem pt_apply_coords (p : EuclideanSpace ℝ (Fin 2)) : pt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem smul_pt (c x y : ℝ) : c • pt x y = pt (c * x) (c * y) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem pt_add_smul_single_zero (x y s : ℝ) :
    pt x y + s • EuclideanSpace.single 0 1 = pt (x + s) y := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem pt_add_smul_single_one (x y s : ℝ) :
    pt x y + s • EuclideanSpace.single 1 1 = pt x (y + s) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem inner_pt (u : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    ⟪u, pt x y⟫_ℝ = u 0 * x + u 1 * y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

@[simp]
theorem inner_pt_left (x y : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪pt x y, v⟫_ℝ = x * v 0 + y * v 1 := by
  rw [real_inner_comm, inner_pt]
  ring

/-- Open rectangular spatial domain `(0, x₁) × (0, w)` of the first layer. -/
def layer1Box (x₁ w : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.PDE.openBox ![0, 0] ![x₁, w]

/-- Open rectangular spatial domain `(x₁, x₂) × (0, w)` of the second layer. -/
def layer2Box (x₁ x₂ w : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.PDE.openBox ![x₁, 0] ![x₂, w]

theorem layer1Box_def (x₁ w : ℝ) :
    layer1Box x₁ w = TauCeti.PDE.openBox ![0, 0] ![x₁, w] := rfl

theorem layer2Box_def (x₁ x₂ w : ℝ) :
    layer2Box x₁ x₂ w = TauCeti.PDE.openBox ![x₁, 0] ![x₂, w] := rfl

@[simp]
theorem mem_layer1Box_iff (x₁ w : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ layer1Box x₁ w ↔ (0 < p 0 ∧ p 0 < x₁) ∧ (0 < p 1 ∧ p 1 < w) := by
  rw [layer1Box_def, TauCeti.PDE.mem_openBox_iff, Fin.forall_fin_two]
  simp

@[simp]
theorem mem_layer2Box_iff (x₁ x₂ w : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ layer2Box x₁ x₂ w ↔ (x₁ < p 0 ∧ p 0 < x₂) ∧ (0 < p 1 ∧ p 1 < w) := by
  rw [layer2Box_def, TauCeti.PDE.mem_openBox_iff, Fin.forall_fin_two]
  simp

theorem pt_mem_layer1Box_iff (x₁ w x y : ℝ) :
    pt x y ∈ layer1Box x₁ w ↔ (0 < x ∧ x < x₁) ∧ (0 < y ∧ y < w) := by
  simp

theorem pt_mem_layer2Box_iff (x₁ x₂ w x y : ℝ) :
    pt x y ∈ layer2Box x₁ x₂ w ↔ (x₁ < x ∧ x < x₂) ∧ (0 < y ∧ y < w) := by
  simp

/-- Parabolic convection-diffusion-reaction differential operator
`D(T)(p, t) = α * Δ T(·, t)(p) - ⟪β, ∇ T(·, t)(p)⟫ + ν * T(p, t)`. -/
def cdrsOp (α : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (ν : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  α * Δ (fun q ↦ T (q, t)) p - ⟪β, ∇ (fun q ↦ T (q, t)) p⟫_ℝ + ν * T (p, t)

theorem cdrsOp_def (α : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (ν : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    cdrsOp α β ν T = fun p t ↦
      α * Δ (fun q ↦ T (q, t)) p - ⟪β, ∇ (fun q ↦ T (q, t)) p⟫_ℝ + ν * T (p, t) := rfl

@[simp]
theorem cdrsOp_apply (α : ℝ) (β : EuclideanSpace ℝ (Fin 2)) (ν : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cdrsOp α β ν T p t =
      α * Δ (fun q ↦ T (q, t)) p - ⟪β, ∇ (fun q ↦ T (q, t)) p⟫_ℝ + ν * T (p, t) := rfl

theorem cdrsOp_zero_beta (α ν : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cdrsOp α 0 ν T p t = α * Δ (fun q ↦ T (q, t)) p + ν * T (p, t) := by
  simp [cdrsOp_apply]

/-- Explicit second-partial coordinate form of `cdrsOp` for `C²` spatial fields. -/
theorem cdrsOp_eq_second_partialDeriv {α : ℝ} {β : EuclideanSpace ℝ (Fin 2)} {ν : ℝ}
    {T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hT : ContDiffAt ℝ 2 (fun q ↦ T (q, t)) p) :
    cdrsOp α β ν T p t =
      α * (TauCeti.PDE.partialDeriv 0 (TauCeti.PDE.partialDeriv 0 (fun q ↦ T (q, t))) p +
          TauCeti.PDE.partialDeriv 1 (TauCeti.PDE.partialDeriv 1 (fun q ↦ T (q, t))) p) -
        (β 0 * TauCeti.PDE.partialDeriv 0 (fun q ↦ T (q, t)) p +
          β 1 * TauCeti.PDE.partialDeriv 1 (fun q ↦ T (q, t)) p) +
        ν * T (p, t) := by
  have hL := PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt (d := 2) hT
  have hG := PaperLib.Analysis.PDE.spatialGrad_eq_gradient (fun q ↦ T (q, t)) p
  rw [cdrsOp_apply, hL, ← hG, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, PaperLib.Analysis.PDE.spatialGrad_apply]
  ring

/-! ### 2. Physical Parameters and Dimensional Bilayer CDRS Problem -/

/-- Geometric dimensions of the two-dimensional bilayer rectangle `[0, x₂] × [0, w]` with
interface at `x = x₁`. -/
@[ext]
structure BilayerGeometry where
  /-- Interface position `x₁` along the `x`-axis. -/
  x1 : ℝ
  /-- Total length `x₂` along the `x`-axis. -/
  x2 : ℝ
  /-- Thickness `w` along the `y`-axis. -/
  w : ℝ
  /-- Positivity of interface coordinate `x₁`. -/
  x1_pos : 0 < x1
  /-- Interface strictly inside `(0, x₂)`. -/
  x1_lt_x2 : x1 < x2
  /-- Positivity of thickness `w`. -/
  w_pos : 0 < w

theorem BilayerGeometry.x2_pos (g : BilayerGeometry) : 0 < g.x2 :=
  g.x1_pos.trans g.x1_lt_x2

theorem BilayerGeometry.x2_ne_zero (g : BilayerGeometry) : g.x2 ≠ 0 :=
  g.x2_pos.ne'

/-- Homogeneous isotropic thermal and transport coefficients of one layer, satisfying the
physical thermal-diffusivity relation `α = κ / (ρ * C)`. -/
@[ext]
structure ThermalLayer where
  /-- Thermal diffusivity `α`. -/
  alpha : ℝ
  /-- Thermal conductivity `κ`. -/
  kappa : ℝ
  /-- Density `ρ`. -/
  rho : ℝ
  /-- Specific heat at constant pressure `C`. -/
  cHeat : ℝ
  /-- Internal heat generation/absorption coefficient `ν`. -/
  nu : ℝ
  /-- Imposed fluid velocity vector `β = (β^x, β^y)`. -/
  beta : EuclideanSpace ℝ (Fin 2)
  /-- Positivity of thermal diffusivity `α`. -/
  alpha_pos : 0 < alpha
  /-- Positivity of thermal conductivity `κ`. -/
  kappa_pos : 0 < kappa
  /-- Positivity of density `ρ`. -/
  rho_pos : 0 < rho
  /-- Positivity of specific heat `C`. -/
  cHeat_pos : 0 < cHeat
  /-- Physical relation `α = κ / (ρ * C)`. -/
  diffusivity_eq : alpha = kappa / (rho * cHeat)

theorem ThermalLayer.alpha_ne_zero (L : ThermalLayer) : L.alpha ≠ 0 := L.alpha_pos.ne'
theorem ThermalLayer.kappa_ne_zero (L : ThermalLayer) : L.kappa ≠ 0 := L.kappa_pos.ne'
theorem ThermalLayer.rho_ne_zero (L : ThermalLayer) : L.rho ≠ 0 := L.rho_pos.ne'
theorem ThermalLayer.cHeat_ne_zero (L : ThermalLayer) : L.cHeat ≠ 0 := L.cHeat_pos.ne'

/-- Physical identity `ρ * C = κ / α` deduced from `α = κ / (ρ * C)`. -/
theorem ThermalLayer.rho_mul_cHeat_eq_kappa_div_alpha (L : ThermalLayer) :
    L.rho * L.cHeat = L.kappa / L.alpha := by
  have h1 : L.rho * L.cHeat ≠ 0 := mul_ne_zero L.rho_ne_zero L.cHeat_ne_zero
  have ha : L.alpha ≠ 0 := L.alpha_ne_zero
  calc
    L.rho * L.cHeat = L.kappa / (L.kappa / (L.rho * L.cHeat)) := by
      field_simp [h1, L.kappa_ne_zero]
    _ = L.kappa / L.alpha := by rw [← L.diffusivity_eq]

/-- External convective heat-transfer coefficients `(h_A, h_B, h_1, h_2)` and interfacial thermal
resistance length parameter `R`. -/
@[ext]
structure BilayerConvection where
  /-- Left boundary convective coefficient `h_A` at `x = 0`. -/
  hA : ℝ
  /-- Right boundary convective coefficient `h_B` at `x = x₂`. -/
  hB : ℝ
  /-- Top/bottom convective coefficient `h₁` on layer 1. -/
  h1 : ℝ
  /-- Top/bottom convective coefficient `h₂` on layer 2. -/
  h2 : ℝ
  /-- Thermal contact resistance length `R` at interface `x = x₁`. -/
  R : ℝ

/-- Spatial-temporal regularity on `[xL, xR] × [0, w] × [0, ∞)` needed for the classical PDE and
closed-rectangle boundary/interface derivatives. -/
def IsRegularLayerField (xL xR w : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) : Prop :=
  (∀ t > 0, ContDiffOn ℝ 2 (fun q ↦ T (q, t)) (TauCeti.PDE.openBox ![xL, 0] ![xR, w])) ∧
  (∀ p ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, w],
    ContDiffOn ℝ 1 (fun s ↦ T (p, s)) (Set.Ioi 0)) ∧
  (∀ y ∈ Set.Ioo 0 w, ∀ t > 0,
    DifferentiableWithinAt ℝ (fun ξ ↦ T (pt ξ y, t)) (Set.Icc xL xR) xL ∧
    DifferentiableWithinAt ℝ (fun ξ ↦ T (pt ξ y, t)) (Set.Icc xL xR) xR) ∧
  (∀ x ∈ Set.Ioo xL xR, ∀ t > 0,
    DifferentiableWithinAt ℝ (fun η ↦ T (pt x η, t)) (Set.Icc 0 w) 0 ∧
    DifferentiableWithinAt ℝ (fun η ↦ T (pt x η, t)) (Set.Icc 0 w) w)

/-- Explicit characterization of `IsRegularLayerField`. -/
theorem isRegularLayerField_iff (xL xR w : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    IsRegularLayerField xL xR w T ↔
      (∀ t > 0, ContDiffOn ℝ 2 (fun q ↦ T (q, t))
        (TauCeti.PDE.openBox ![xL, 0] ![xR, w])) ∧
      (∀ p ∈ TauCeti.PDE.openBox ![xL, 0] ![xR, w],
        ContDiffOn ℝ 1 (fun s ↦ T (p, s)) (Set.Ioi 0)) ∧
      (∀ y ∈ Set.Ioo 0 w, ∀ t > 0,
        DifferentiableWithinAt ℝ (fun ξ ↦ T (pt ξ y, t)) (Set.Icc xL xR) xL ∧
        DifferentiableWithinAt ℝ (fun ξ ↦ T (pt ξ y, t)) (Set.Icc xL xR) xR) ∧
      (∀ x ∈ Set.Ioo xL xR, ∀ t > 0,
        DifferentiableWithinAt ℝ (fun η ↦ T (pt x η, t)) (Set.Icc 0 w) 0 ∧
        DifferentiableWithinAt ℝ (fun η ↦ T (pt x η, t)) (Set.Icc 0 w) w) := Iff.rfl

/-- Classical solution predicate for the dimensional 2D bilayer CDRS problem
(`\eqref{Ec_Parab}`–`\eqref{Cond_Inicial}`): interior PDEs, 6 convective/advective external
boundary conditions, interface jump/flux/matching conditions, and initial conditions. -/
def IsBilayerCDRSSolution (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (s1 s2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (T10 T20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (sol1 sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) : Prop :=
  IsRegularLayerField 0 g.x1 g.w sol1 ∧
  IsRegularLayerField g.x1 g.x2 g.w sol2 ∧
  (∀ p ∈ layer1Box g.x1 g.w, ∀ t > 0,
    deriv (fun s ↦ sol1 (p, s)) t = cdrsOp L1.alpha L1.beta L1.nu sol1 p t + s1 (p, t)) ∧
  (∀ p ∈ layer2Box g.x1 g.x2 g.w, ∀ t > 0,
    deriv (fun s ↦ sol2 (p, s)) t = cdrsOp L2.alpha L2.beta L2.nu sol2 p t + s2 (p, t)) ∧
  (∀ y ∈ Set.Ioo 0 g.w, ∀ t > 0,
    L1.kappa * derivWithin (fun ξ ↦ sol1 (pt ξ y, t)) (Set.Icc 0 g.x1) 0 =
      (bc.hA + L1.rho * L1.cHeat * L1.beta 0) * sol1 (pt 0 y, t)) ∧
  (∀ y ∈ Set.Ioo 0 g.w, ∀ t > 0,
    L2.kappa * derivWithin (fun ξ ↦ sol2 (pt ξ y, t)) (Set.Icc g.x1 g.x2) g.x2 =
      (-bc.hB + L2.rho * L2.cHeat * L2.beta 0) * sol2 (pt g.x2 y, t)) ∧
  (∀ x ∈ Set.Ioo 0 g.x1, ∀ t > 0,
    L1.kappa * derivWithin (fun η ↦ sol1 (pt x η, t)) (Set.Icc 0 g.w) 0 =
      (bc.h1 + L1.rho * L1.cHeat * L1.beta 1) * sol1 (pt x 0, t)) ∧
  (∀ x ∈ Set.Ioo 0 g.x1, ∀ t > 0,
    L1.kappa * derivWithin (fun η ↦ sol1 (pt x η, t)) (Set.Icc 0 g.w) g.w =
      (-bc.h1 + L1.rho * L1.cHeat * L1.beta 1) * sol1 (pt x g.w, t)) ∧
  (∀ x ∈ Set.Ioo g.x1 g.x2, ∀ t > 0,
    L2.kappa * derivWithin (fun η ↦ sol2 (pt x η, t)) (Set.Icc 0 g.w) 0 =
      (bc.h2 + L2.rho * L2.cHeat * L2.beta 1) * sol2 (pt x 0, t)) ∧
  (∀ x ∈ Set.Ioo g.x1 g.x2, ∀ t > 0,
    L2.kappa * derivWithin (fun η ↦ sol2 (pt x η, t)) (Set.Icc 0 g.w) g.w =
      (-bc.h2 + L2.rho * L2.cHeat * L2.beta 1) * sol2 (pt x g.w, t)) ∧
  (∀ y ∈ Set.Ioo 0 g.w, ∀ t > 0,
    sol2 (pt g.x1 y, t) =
      sol1 (pt g.x1 y, t) +
        bc.R * derivWithin (fun ξ ↦ sol1 (pt ξ y, t)) (Set.Icc 0 g.x1) g.x1) ∧
  (∀ y ∈ Set.Ioo 0 g.w, ∀ t > 0,
    L2.kappa * derivWithin (fun ξ ↦ sol2 (pt ξ y, t)) (Set.Icc g.x1 g.x2) g.x1 -
        L2.rho * L2.cHeat * L2.beta 0 * sol2 (pt g.x1 y, t) =
      L1.kappa * derivWithin (fun ξ ↦ sol1 (pt ξ y, t)) (Set.Icc 0 g.x1) g.x1 -
        L1.rho * L1.cHeat * L1.beta 0 * sol1 (pt g.x1 y, t)) ∧
  L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha ∧
  (∀ x ∈ Set.Icc 0 g.x1, ∀ y ∈ Set.Icc 0 g.w, sol1 (pt x y, 0) = T10 (pt x y)) ∧
  (∀ x ∈ Set.Icc g.x1 g.x2, ∀ y ∈ Set.Icc 0 g.w, sol2 (pt x y, 0) = T20 (pt x y))

/-- Unfolding characterization of `IsBilayerCDRSSolution`. -/
theorem isBilayerCDRSSolution_spec_iff (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) (s1 s2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (T10 T20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (sol1 sol2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    IsBilayerCDRSSolution g L1 L2 bc s1 s2 T10 T20 sol1 sol2 ↔
      IsRegularLayerField 0 g.x1 g.w sol1 ∧
      IsRegularLayerField g.x1 g.x2 g.w sol2 ∧
      (∀ p ∈ layer1Box g.x1 g.w, ∀ t > 0,
        deriv (fun s ↦ sol1 (p, s)) t =
          cdrsOp L1.alpha L1.beta L1.nu sol1 p t + s1 (p, t)) ∧
      (∀ p ∈ layer2Box g.x1 g.x2 g.w, ∀ t > 0,
        deriv (fun s ↦ sol2 (p, s)) t =
          cdrsOp L2.alpha L2.beta L2.nu sol2 p t + s2 (p, t)) ∧
      (∀ y ∈ Set.Ioo 0 g.w, ∀ t > 0,
        L1.kappa * derivWithin (fun ξ ↦ sol1 (pt ξ y, t)) (Set.Icc 0 g.x1) 0 =
          (bc.hA + L1.rho * L1.cHeat * L1.beta 0) * sol1 (pt 0 y, t)) ∧
      (∀ y ∈ Set.Ioo 0 g.w, ∀ t > 0,
        L2.kappa * derivWithin (fun ξ ↦ sol2 (pt ξ y, t)) (Set.Icc g.x1 g.x2) g.x2 =
          (-bc.hB + L2.rho * L2.cHeat * L2.beta 0) * sol2 (pt g.x2 y, t)) ∧
      (∀ x ∈ Set.Ioo 0 g.x1, ∀ t > 0,
        L1.kappa * derivWithin (fun η ↦ sol1 (pt x η, t)) (Set.Icc 0 g.w) 0 =
          (bc.h1 + L1.rho * L1.cHeat * L1.beta 1) * sol1 (pt x 0, t)) ∧
      (∀ x ∈ Set.Ioo 0 g.x1, ∀ t > 0,
        L1.kappa * derivWithin (fun η ↦ sol1 (pt x η, t)) (Set.Icc 0 g.w) g.w =
          (-bc.h1 + L1.rho * L1.cHeat * L1.beta 1) * sol1 (pt x g.w, t)) ∧
      (∀ x ∈ Set.Ioo g.x1 g.x2, ∀ t > 0,
        L2.kappa * derivWithin (fun η ↦ sol2 (pt x η, t)) (Set.Icc 0 g.w) 0 =
          (bc.h2 + L2.rho * L2.cHeat * L2.beta 1) * sol2 (pt x 0, t)) ∧
      (∀ x ∈ Set.Ioo g.x1 g.x2, ∀ t > 0,
        L2.kappa * derivWithin (fun η ↦ sol2 (pt x η, t)) (Set.Icc 0 g.w) g.w =
          (-bc.h2 + L2.rho * L2.cHeat * L2.beta 1) * sol2 (pt x g.w, t)) ∧
      (∀ y ∈ Set.Ioo 0 g.w, ∀ t > 0,
        sol2 (pt g.x1 y, t) =
          sol1 (pt g.x1 y, t) +
            bc.R * derivWithin (fun ξ ↦ sol1 (pt ξ y, t)) (Set.Icc 0 g.x1) g.x1) ∧
      (∀ y ∈ Set.Ioo 0 g.w, ∀ t > 0,
        L2.kappa * derivWithin (fun ξ ↦ sol2 (pt ξ y, t)) (Set.Icc g.x1 g.x2) g.x1 -
            L2.rho * L2.cHeat * L2.beta 0 * sol2 (pt g.x1 y, t) =
          L1.kappa * derivWithin (fun ξ ↦ sol1 (pt ξ y, t)) (Set.Icc 0 g.x1) g.x1 -
            L1.rho * L1.cHeat * L1.beta 0 * sol1 (pt g.x1 y, t)) ∧
      L1.beta 1 * L2.alpha = L2.beta 1 * L1.alpha ∧
      (∀ x ∈ Set.Icc 0 g.x1, ∀ y ∈ Set.Icc 0 g.w, sol1 (pt x y, 0) = T10 (pt x y)) ∧
      (∀ x ∈ Set.Icc g.x1 g.x2, ∀ y ∈ Set.Icc 0 g.w, sol2 (pt x y, 0) = T20 (pt x y)) := Iff.rfl

/-! ### 3. Nondimensionalization (`\eqref{Aux0}`–`\eqref{Par_nuevos}`) -/

/-- Dimensionless geometric, physical, Péclet, Biot, and interface coefficients derived from
`(g, L1, L2, bc)` via `\eqref{Aux0}` and `\eqref{Par_nuevos}`. -/
@[ext]
structure DimlessCoefficients where
  /-- Dimensionless interface coordinate `x̄₁ = x₁ / x₂`. -/
  x1Bar : ℝ
  /-- Dimensionless thickness `w̄ = w / x₂`. -/
  wBar : ℝ
  /-- Dimensionless interfacial thermal resistance `R̄ = R / x₂`. -/
  rBar : ℝ
  /-- Thermal diffusivity ratio `ᾱ = α₁ / α₂`. -/
  alphaBar : ℝ
  /-- Thermal conductivity ratio `κ̄ = κ₁ / κ₂`. -/
  kappaBar : ℝ
  /-- Layer-1 Péclet vector `Pe₁`. -/
  pe1 : EuclideanSpace ℝ (Fin 2)
  /-- Layer-2 Péclet vector `Pe₂`. -/
  pe2 : EuclideanSpace ℝ (Fin 2)
  /-- Dimensionless layer-1 reaction coefficient `ν̄₁`. -/
  nu1Bar : ℝ
  /-- Dimensionless layer-2 reaction coefficient `ν̄₂`. -/
  nu2Bar : ℝ
  /-- Layer-1 lateral Biot number `Bi₁`. -/
  bi1 : ℝ
  /-- Layer-2 lateral Biot number `Bi₂`. -/
  bi2 : ℝ
  /-- Left-boundary Biot number `Bi_A`. -/
  biA : ℝ
  /-- Right-boundary Biot number `Bi_B`. -/
  biB : ℝ
  /-- Positivity of `x̄₁`. -/
  x1Bar_pos : 0 < x1Bar
  /-- Interface strictly inside `(0, 1)`. -/
  x1Bar_lt_one : x1Bar < 1
  /-- Positivity of `w̄`. -/
  wBar_pos : 0 < wBar
  /-- Positivity of `ᾱ`. -/
  alphaBar_pos : 0 < alphaBar
  /-- Positivity of `κ̄`. -/
  kappaBar_pos : 0 < kappaBar

/-- Construct dimensionless coefficients `\eqref{Aux0}` from dimensional data. -/
def mkDimlessCoefficients (g : BilayerGeometry) (L1 L2 : ThermalLayer)
    (bc : BilayerConvection) : DimlessCoefficients where
  x1Bar := g.x1 / g.x2
  wBar := g.w / g.x2
  rBar := bc.R / g.x2
  alphaBar := L1.alpha / L2.alpha
  kappaBar := L1.kappa / L2.kappa
  pe1 := (g.x2 / L2.alpha) • L1.beta
  pe2 := (g.x2 / L2.alpha) • L2.beta
  nu1Bar := g.x2 ^ 2 / L2.alpha * L1.nu
  nu2Bar := g.x2 ^ 2 / L2.alpha * L2.nu
  bi1 := g.x2 / L2.kappa * bc.h1
  bi2 := g.x2 / L2.kappa * bc.h2
  biA := g.x2 / L2.kappa * bc.hA
  biB := g.x2 / L2.kappa * bc.hB
  x1Bar_pos := div_pos g.x1_pos g.x2_pos
  x1Bar_lt_one := (div_lt_one g.x2_pos).mpr g.x1_lt_x2
  wBar_pos := div_pos g.w_pos g.x2_pos
  alphaBar_pos := div_pos L1.alpha_pos L2.alpha_pos
  kappaBar_pos := div_pos L1.kappa_pos L2.kappa_pos

section DimlessMkLemmas

variable (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)

theorem mkDimlessCoefficients_x1Bar :
    (mkDimlessCoefficients g L1 L2 bc).x1Bar = g.x1 / g.x2 := rfl

theorem mkDimlessCoefficients_wBar :
    (mkDimlessCoefficients g L1 L2 bc).wBar = g.w / g.x2 := rfl

theorem mkDimlessCoefficients_rBar :
    (mkDimlessCoefficients g L1 L2 bc).rBar = bc.R / g.x2 := rfl

theorem mkDimlessCoefficients_alphaBar :
    (mkDimlessCoefficients g L1 L2 bc).alphaBar = L1.alpha / L2.alpha := rfl

theorem mkDimlessCoefficients_kappaBar :
    (mkDimlessCoefficients g L1 L2 bc).kappaBar = L1.kappa / L2.kappa := rfl

theorem mkDimlessCoefficients_pe1 :
    (mkDimlessCoefficients g L1 L2 bc).pe1 = (g.x2 / L2.alpha) • L1.beta := rfl

theorem mkDimlessCoefficients_pe2 :
    (mkDimlessCoefficients g L1 L2 bc).pe2 = (g.x2 / L2.alpha) • L2.beta := rfl

theorem mkDimlessCoefficients_nu1Bar :
    (mkDimlessCoefficients g L1 L2 bc).nu1Bar = g.x2 ^ 2 / L2.alpha * L1.nu := rfl

theorem mkDimlessCoefficients_nu2Bar :
    (mkDimlessCoefficients g L1 L2 bc).nu2Bar = g.x2 ^ 2 / L2.alpha * L2.nu := rfl

theorem mkDimlessCoefficients_bi1 :
    (mkDimlessCoefficients g L1 L2 bc).bi1 = g.x2 / L2.kappa * bc.h1 := rfl

theorem mkDimlessCoefficients_bi2 :
    (mkDimlessCoefficients g L1 L2 bc).bi2 = g.x2 / L2.kappa * bc.h2 := rfl

theorem mkDimlessCoefficients_biA :
    (mkDimlessCoefficients g L1 L2 bc).biA = g.x2 / L2.kappa * bc.hA := rfl

theorem mkDimlessCoefficients_biB :
    (mkDimlessCoefficients g L1 L2 bc).biB = g.x2 / L2.kappa * bc.hB := rfl

end DimlessMkLemmas

section DimlessAux
variable (d : DimlessCoefficients)

/-- Effective dimensionless left-boundary parameter `Bi_A^*` (`\eqref{Par_nuevos}`). -/
def DimlessCoefficients.biAStar : ℝ := d.pe1 0 / d.alphaBar + d.biA / d.kappaBar

/-- Effective dimensionless right-boundary parameter `Bi_B^*` (`\eqref{Par_nuevos}`). -/
def DimlessCoefficients.biBStar : ℝ := d.pe2 0 - d.biB

/-- Effective dimensionless bottom-boundary parameter `Bi_{1,0}^*` (`\eqref{Par_nuevos}`). -/
def DimlessCoefficients.bi10Star : ℝ := d.pe1 1 / d.alphaBar + d.bi1 / d.kappaBar

/-- Effective dimensionless top-boundary parameter `Bi_{1,w̄}^*` (`\eqref{Par_nuevos}`). -/
def DimlessCoefficients.bi1wStar : ℝ := d.pe1 1 / d.alphaBar - d.bi1 / d.kappaBar

/-- Effective dimensionless bottom-boundary parameter `Bi_{2,0}^*` (`\eqref{Par_nuevos}`). -/
def DimlessCoefficients.bi20Star : ℝ := d.pe2 1 + d.bi2

/-- Effective dimensionless top-boundary parameter `Bi_{2,w̄}^*` (`\eqref{Par_nuevos}`). -/
def DimlessCoefficients.bi2wStar : ℝ := d.pe2 1 - d.bi2

/-- Dimensionless interface flux coupling parameter `γ` (`\eqref{Par_nuevos}`). -/
def DimlessCoefficients.gamma : ℝ := d.pe2 0 - d.pe1 0 * (d.kappaBar / d.alphaBar)

/-- Dimensionless interface flux slope parameter `σ` (`\eqref{Par_nuevos}`). -/
def DimlessCoefficients.sigma : ℝ := d.kappaBar + d.rBar * d.pe2 0

theorem DimlessCoefficients.biAStar_eq :
    d.biAStar = d.pe1 0 / d.alphaBar + d.biA / d.kappaBar := rfl

theorem DimlessCoefficients.biBStar_eq :
    d.biBStar = d.pe2 0 - d.biB := rfl

theorem DimlessCoefficients.bi10Star_eq :
    d.bi10Star = d.pe1 1 / d.alphaBar + d.bi1 / d.kappaBar := rfl

theorem DimlessCoefficients.bi1wStar_eq :
    d.bi1wStar = d.pe1 1 / d.alphaBar - d.bi1 / d.kappaBar := rfl

theorem DimlessCoefficients.bi20Star_eq :
    d.bi20Star = d.pe2 1 + d.bi2 := rfl

theorem DimlessCoefficients.bi2wStar_eq :
    d.bi2wStar = d.pe2 1 - d.bi2 := rfl

theorem DimlessCoefficients.gamma_eq :
    d.gamma = d.pe2 0 - d.pe1 0 * (d.kappaBar / d.alphaBar) := rfl

theorem DimlessCoefficients.sigma_eq :
    d.sigma = d.kappaBar + d.rBar * d.pe2 0 := rfl

end DimlessAux

/-- Dimensionless field `θ(p̄, τ) = T(x₂ • p̄, (x₂² / α₂) * τ) / Tr` from `\eqref{Aux0}`. -/
def dimlessField (g : BilayerGeometry) (L2 : ThermalLayer) (Tr : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  T (g.x2 • q.1, g.x2 ^ 2 / L2.alpha * q.2) / Tr

/-- Dimensionless source `s̄(p̄, τ) = (x₂² / (Tr * α₂)) * s(x₂ • p̄, (x₂² / α₂) * τ)` from
`\eqref{Aux0}`. -/
def dimlessSource (g : BilayerGeometry) (L2 : ThermalLayer) (Tr : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  g.x2 ^ 2 / (Tr * L2.alpha) * s (g.x2 • q.1, g.x2 ^ 2 / L2.alpha * q.2)

/-- Dimensionless initial temperature `θ₀(p̄) = T₀(x₂ • p̄) / Tr`. -/
def dimlessInit (g : BilayerGeometry) (Tr : ℝ)
    (T0 : EuclideanSpace ℝ (Fin 2) → ℝ) (pBar : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  T0 (g.x2 • pBar) / Tr

@[simp]
theorem dimlessField_apply (g : BilayerGeometry) (L2 : ThermalLayer) (Tr : ℝ)
    (T : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (pBar : EuclideanSpace ℝ (Fin 2)) (tau : ℝ) :
    dimlessField g L2 Tr T (pBar, tau) = T (g.x2 • pBar, g.x2 ^ 2 / L2.alpha * tau) / Tr := rfl

@[simp]
theorem dimlessSource_apply (g : BilayerGeometry) (L2 : ThermalLayer) (Tr : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (pBar : EuclideanSpace ℝ (Fin 2)) (tau : ℝ) :
    dimlessSource g L2 Tr s (pBar, tau) =
      g.x2 ^ 2 / (Tr * L2.alpha) * s (g.x2 • pBar, g.x2 ^ 2 / L2.alpha * tau) := rfl

@[simp]
theorem dimlessInit_apply (g : BilayerGeometry) (Tr : ℝ)
    (T0 : EuclideanSpace ℝ (Fin 2) → ℝ) (pBar : EuclideanSpace ℝ (Fin 2)) :
    dimlessInit g Tr T0 pBar = T0 (g.x2 • pBar) / Tr := rfl

/-- Solution predicate for the dimensionless bilayer CDRS system
(`\eqref{SisT_adimen}`–`\eqref{Par_nuevos}`). -/
def IsDimlessBilayerSolution (d : DimlessCoefficients)
    (s1Bar s2Bar : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (theta10 theta20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (theta1 theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) : Prop :=
  IsRegularLayerField 0 d.x1Bar d.wBar theta1 ∧
  IsRegularLayerField d.x1Bar 1 d.wBar theta2 ∧
  (∀ pBar ∈ layer1Box d.x1Bar d.wBar, ∀ tau > 0,
    deriv (fun s ↦ theta1 (pBar, s)) tau =
      cdrsOp d.alphaBar d.pe1 d.nu1Bar theta1 pBar tau + s1Bar (pBar, tau)) ∧
  (∀ pBar ∈ layer2Box d.x1Bar 1 d.wBar, ∀ tau > 0,
    deriv (fun s ↦ theta2 (pBar, s)) tau =
      cdrsOp 1 d.pe2 d.nu2Bar theta2 pBar tau + s2Bar (pBar, tau)) ∧
  (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
    derivWithin (fun ξ ↦ theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) 0 =
      d.biAStar * theta1 (pt 0 yBar, tau)) ∧
  (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
    derivWithin (fun ξ ↦ theta2 (pt ξ yBar, tau)) (Set.Icc d.x1Bar 1) 1 =
      d.biBStar * theta2 (pt 1 yBar, tau)) ∧
  (∀ xBar ∈ Set.Ioo 0 d.x1Bar, ∀ tau > 0,
    derivWithin (fun η ↦ theta1 (pt xBar η, tau)) (Set.Icc 0 d.wBar) 0 =
      d.bi10Star * theta1 (pt xBar 0, tau)) ∧
  (∀ xBar ∈ Set.Ioo 0 d.x1Bar, ∀ tau > 0,
    derivWithin (fun η ↦ theta1 (pt xBar η, tau)) (Set.Icc 0 d.wBar) d.wBar =
      d.bi1wStar * theta1 (pt xBar d.wBar, tau)) ∧
  (∀ xBar ∈ Set.Ioo d.x1Bar 1, ∀ tau > 0,
    derivWithin (fun η ↦ theta2 (pt xBar η, tau)) (Set.Icc 0 d.wBar) 0 =
      d.bi20Star * theta2 (pt xBar 0, tau)) ∧
  (∀ xBar ∈ Set.Ioo d.x1Bar 1, ∀ tau > 0,
    derivWithin (fun η ↦ theta2 (pt xBar η, tau)) (Set.Icc 0 d.wBar) d.wBar =
      d.bi2wStar * theta2 (pt xBar d.wBar, tau)) ∧
  (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
    theta2 (pt d.x1Bar yBar, tau) =
      theta1 (pt d.x1Bar yBar, tau) +
        d.rBar * derivWithin (fun ξ ↦ theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) d.x1Bar) ∧
  (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
    derivWithin (fun ξ ↦ theta2 (pt ξ yBar, tau)) (Set.Icc d.x1Bar 1) d.x1Bar =
      d.gamma * theta1 (pt d.x1Bar yBar, tau) +
        d.sigma * derivWithin (fun ξ ↦ theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) d.x1Bar) ∧
  d.pe1 1 = d.alphaBar * d.pe2 1 ∧
  (∀ xBar ∈ Set.Icc 0 d.x1Bar, ∀ yBar ∈ Set.Icc 0 d.wBar,
    theta1 (pt xBar yBar, 0) = theta10 (pt xBar yBar)) ∧
  (∀ xBar ∈ Set.Icc d.x1Bar 1, ∀ yBar ∈ Set.Icc 0 d.wBar,
    theta2 (pt xBar yBar, 0) = theta20 (pt xBar yBar))

/-- Unfolding characterization of `IsDimlessBilayerSolution`. -/
theorem isDimlessBilayerSolution_spec_iff (d : DimlessCoefficients)
    (s1Bar s2Bar : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (theta10 theta20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (theta1 theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    IsDimlessBilayerSolution d s1Bar s2Bar theta10 theta20 theta1 theta2 ↔
      IsRegularLayerField 0 d.x1Bar d.wBar theta1 ∧
      IsRegularLayerField d.x1Bar 1 d.wBar theta2 ∧
      (∀ pBar ∈ layer1Box d.x1Bar d.wBar, ∀ tau > 0,
        deriv (fun s ↦ theta1 (pBar, s)) tau =
          cdrsOp d.alphaBar d.pe1 d.nu1Bar theta1 pBar tau + s1Bar (pBar, tau)) ∧
      (∀ pBar ∈ layer2Box d.x1Bar 1 d.wBar, ∀ tau > 0,
        deriv (fun s ↦ theta2 (pBar, s)) tau =
          cdrsOp 1 d.pe2 d.nu2Bar theta2 pBar tau + s2Bar (pBar, tau)) ∧
      (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
        derivWithin (fun ξ ↦ theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) 0 =
          d.biAStar * theta1 (pt 0 yBar, tau)) ∧
      (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
        derivWithin (fun ξ ↦ theta2 (pt ξ yBar, tau)) (Set.Icc d.x1Bar 1) 1 =
          d.biBStar * theta2 (pt 1 yBar, tau)) ∧
      (∀ xBar ∈ Set.Ioo 0 d.x1Bar, ∀ tau > 0,
        derivWithin (fun η ↦ theta1 (pt xBar η, tau)) (Set.Icc 0 d.wBar) 0 =
          d.bi10Star * theta1 (pt xBar 0, tau)) ∧
      (∀ xBar ∈ Set.Ioo 0 d.x1Bar, ∀ tau > 0,
        derivWithin (fun η ↦ theta1 (pt xBar η, tau)) (Set.Icc 0 d.wBar) d.wBar =
          d.bi1wStar * theta1 (pt xBar d.wBar, tau)) ∧
      (∀ xBar ∈ Set.Ioo d.x1Bar 1, ∀ tau > 0,
        derivWithin (fun η ↦ theta2 (pt xBar η, tau)) (Set.Icc 0 d.wBar) 0 =
          d.bi20Star * theta2 (pt xBar 0, tau)) ∧
      (∀ xBar ∈ Set.Ioo d.x1Bar 1, ∀ tau > 0,
        derivWithin (fun η ↦ theta2 (pt xBar η, tau)) (Set.Icc 0 d.wBar) d.wBar =
          d.bi2wStar * theta2 (pt xBar d.wBar, tau)) ∧
      (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
        theta2 (pt d.x1Bar yBar, tau) =
          theta1 (pt d.x1Bar yBar, tau) +
            d.rBar * derivWithin (fun ξ ↦ theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) d.x1Bar) ∧
      (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
        derivWithin (fun ξ ↦ theta2 (pt ξ yBar, tau)) (Set.Icc d.x1Bar 1) d.x1Bar =
          d.gamma * theta1 (pt d.x1Bar yBar, tau) +
            d.sigma *
              derivWithin (fun ξ ↦ theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) d.x1Bar) ∧
      d.pe1 1 = d.alphaBar * d.pe2 1 ∧
      (∀ xBar ∈ Set.Icc 0 d.x1Bar, ∀ yBar ∈ Set.Icc 0 d.wBar,
        theta1 (pt xBar yBar, 0) = theta10 (pt xBar yBar)) ∧
      (∀ xBar ∈ Set.Icc d.x1Bar 1, ∀ yBar ∈ Set.Icc 0 d.wBar,
        theta2 (pt xBar yBar, 0) = theta20 (pt xBar yBar)) := Iff.rfl

/-! ### 4. Exponential Moving-Frame Coefficients and System (`\eqref{Def_w}`–`\eqref{Aux1}`) -/

/-- Shifted coefficients (`\eqref{chis}` and `\eqref{Aux1}`) with the repaired exponential interface
factor `ξ = exp (x̄₁ * (χ₁^x̄ - χ₂^x̄))` and the paper's misstated `xiPaper` for comparison. -/
@[ext]
structure ShiftedCoefficients where
  /-- Layer-1 shift vector `χ₁ = Pe₁ / (2 ᾱ)`. -/
  chi1 : EuclideanSpace ℝ (Fin 2)
  /-- Layer-2 shift vector `χ₂ = Pe₂ / 2`. -/
  chi2 : EuclideanSpace ℝ (Fin 2)
  /-- Shifted layer-1 reaction coefficient `ψ₁ = ν̄₁ - ᾱ ‖χ₁‖²`. -/
  psi1 : ℝ
  /-- Shifted layer-2 reaction coefficient `ψ₂ = ν̄₂ - ‖χ₂‖²`. -/
  psi2 : ℝ
  /-- Shifted left Biot coefficient `Bī_A`. -/
  biABar : ℝ
  /-- Shifted right Biot coefficient `Bī_B`. -/
  biBBar : ℝ
  /-- Shifted layer-1 bottom Biot coefficient `Bī_{1,0}`. -/
  bi10Bar : ℝ
  /-- Shifted layer-1 top Biot coefficient `Bī_{1,w̄}`. -/
  bi1wBar : ℝ
  /-- Shifted layer-2 bottom Biot coefficient `Bī_{2,0}`. -/
  bi20Bar : ℝ
  /-- Shifted layer-2 top Biot coefficient `Bī_{2,w̄}`. -/
  bi2wBar : ℝ
  /-- Auxiliary shift ratio `δ = 1 + R̄ χ₁^x̄`. -/
  delta : ℝ
  /-- Corrected exponential interface ratio `ξ = exp(x̄₁ (χ₁^x̄ - χ₂^x̄))`. -/
  xi : ℝ
  /-- Misstated interface ratio `exp((1/2) x̄₁ (χ₁^x̄ - χ₂^x̄))` printed in `\eqref{Aux1}`. -/
  xiPaper : ℝ
  /-- Transformed interface jump value coefficient `φ = δ ξ`. -/
  phi : ℝ
  /-- Transformed interface jump slope coefficient `μ = R̄ ξ`. -/
  mu : ℝ
  /-- Transformed interface flux value coefficient `η = ξ (γ + σ χ₁^x̄ - δ χ₂^x̄)`. -/
  eta : ℝ
  /-- Transformed interface flux slope coefficient `ϕ = ξ (σ - R̄ χ₂^x̄)`. -/
  varphi : ℝ

/-- Construct shifted coefficients `\eqref{chis}`–`\eqref{Aux1}` from dimensionless coefficients
`d`. -/
def mkShiftedCoefficients (d : DimlessCoefficients) : ShiftedCoefficients :=
  let chi1 := (1 / (2 * d.alphaBar)) • d.pe1
  let chi2 := (1 / 2 : ℝ) • d.pe2
  let delta := 1 + d.rBar * chi1 0
  let xi := Real.exp (d.x1Bar * (chi1 0 - chi2 0))
  let xiPaper := Real.exp ((1 / 2 : ℝ) * d.x1Bar * (chi1 0 - chi2 0))
  { chi1 := chi1
    chi2 := chi2
    psi1 := d.nu1Bar - d.alphaBar * ‖chi1‖ ^ 2
    psi2 := d.nu2Bar - ‖chi2‖ ^ 2
    biABar := d.biAStar - chi1 0
    biBBar := d.biBStar - chi2 0
    bi10Bar := d.bi10Star - chi1 1
    bi1wBar := d.bi1wStar - chi1 1
    bi20Bar := d.bi20Star - chi2 1
    bi2wBar := d.bi2wStar - chi2 1
    delta := delta
    xi := xi
    xiPaper := xiPaper
    phi := delta * xi
    mu := d.rBar * xi
    eta := xi * (d.gamma + d.sigma * chi1 0 - delta * chi2 0)
    varphi := xi * (d.sigma - d.rBar * chi2 0) }

section ShiftedMkLemmas

variable (d : DimlessCoefficients)

theorem mkShiftedCoefficients_chi1 :
    (mkShiftedCoefficients d).chi1 = (1 / (2 * d.alphaBar)) • d.pe1 := rfl

theorem mkShiftedCoefficients_chi2 :
    (mkShiftedCoefficients d).chi2 = (1 / 2 : ℝ) • d.pe2 := rfl

theorem mkShiftedCoefficients_psi1 :
    (mkShiftedCoefficients d).psi1 = d.nu1Bar - d.alphaBar * ‖(mkShiftedCoefficients d).chi1‖ ^ 2 :=
  rfl

theorem mkShiftedCoefficients_psi2 :
    (mkShiftedCoefficients d).psi2 = d.nu2Bar - ‖(mkShiftedCoefficients d).chi2‖ ^ 2 := rfl

theorem mkShiftedCoefficients_biABar :
    (mkShiftedCoefficients d).biABar = d.biAStar - (mkShiftedCoefficients d).chi1 0 := rfl

theorem mkShiftedCoefficients_biBBar :
    (mkShiftedCoefficients d).biBBar = d.biBStar - (mkShiftedCoefficients d).chi2 0 := rfl

theorem mkShiftedCoefficients_bi10Bar :
    (mkShiftedCoefficients d).bi10Bar = d.bi10Star - (mkShiftedCoefficients d).chi1 1 := rfl

theorem mkShiftedCoefficients_bi1wBar :
    (mkShiftedCoefficients d).bi1wBar = d.bi1wStar - (mkShiftedCoefficients d).chi1 1 := rfl

theorem mkShiftedCoefficients_bi20Bar :
    (mkShiftedCoefficients d).bi20Bar = d.bi20Star - (mkShiftedCoefficients d).chi2 1 := rfl

theorem mkShiftedCoefficients_bi2wBar :
    (mkShiftedCoefficients d).bi2wBar = d.bi2wStar - (mkShiftedCoefficients d).chi2 1 := rfl

theorem mkShiftedCoefficients_delta :
    (mkShiftedCoefficients d).delta = 1 + d.rBar * (mkShiftedCoefficients d).chi1 0 := rfl

theorem mkShiftedCoefficients_xi :
    (mkShiftedCoefficients d).xi =
      Real.exp (d.x1Bar * ((mkShiftedCoefficients d).chi1 0 - (mkShiftedCoefficients d).chi2 0)) :=
  rfl

theorem mkShiftedCoefficients_xiPaper :
    (mkShiftedCoefficients d).xiPaper =
      Real.exp ((1 / 2 : ℝ) * d.x1Bar *
        ((mkShiftedCoefficients d).chi1 0 - (mkShiftedCoefficients d).chi2 0)) := rfl

theorem mkShiftedCoefficients_phi :
    (mkShiftedCoefficients d).phi =
      (mkShiftedCoefficients d).delta * (mkShiftedCoefficients d).xi := rfl

theorem mkShiftedCoefficients_mu :
    (mkShiftedCoefficients d).mu = d.rBar * (mkShiftedCoefficients d).xi := rfl

theorem mkShiftedCoefficients_eta :
    (mkShiftedCoefficients d).eta =
      (mkShiftedCoefficients d).xi *
        (d.gamma + d.sigma * (mkShiftedCoefficients d).chi1 0 -
          (mkShiftedCoefficients d).delta * (mkShiftedCoefficients d).chi2 0) := rfl

theorem mkShiftedCoefficients_varphi :
    (mkShiftedCoefficients d).varphi =
      (mkShiftedCoefficients d).xi * (d.sigma - d.rBar * (mkShiftedCoefficients d).chi2 0) := rfl

theorem mkShiftedCoefficients_xi_pos : 0 < (mkShiftedCoefficients d).xi :=
  Real.exp_pos _

end ShiftedMkLemmas

/-- Exponential moving-frame forward map `θ(p̄, τ) = exp ⟪χ, p̄⟫ * Θ(p̄, τ)` (`\eqref{Def_w}`). -/
def shiftedField (χ : EuclideanSpace ℝ (Fin 2)) (Θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  Real.exp ⟪χ, q.1⟫_ℝ * Θ q

/-- Exponential moving-frame inverse map `Θ(p̄, τ) = exp (-⟪χ, p̄⟫) * θ(p̄, τ)`. -/
def unshiftedField (χ : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  Real.exp (-⟪χ, q.1⟫_ℝ) * θ q

/-- Shifted source `ŝ(p̄, τ) = s̄(p̄, τ) * exp (-⟪χ, p̄⟫)` from `\eqref{Aux1}`. -/
def shiftedSource (χ : EuclideanSpace ℝ (Fin 2)) (sBar : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  sBar q * Real.exp (-⟪χ, q.1⟫_ℝ)

/-- Shifted initial data `Θ₀(p̄) = θ₀(p̄) * exp (-⟪χ, p̄⟫)` from `\eqref{Aux1}`. -/
def shiftedInit (χ : EuclideanSpace ℝ (Fin 2)) (theta0 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  theta0 pBar * Real.exp (-⟪χ, pBar⟫_ℝ)

@[simp]
theorem shiftedField_apply (χ : EuclideanSpace ℝ (Fin 2)) (Θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2)) (tau : ℝ) :
    shiftedField χ Θ (pBar, tau) = Real.exp ⟪χ, pBar⟫_ℝ * Θ (pBar, tau) := rfl

@[simp]
theorem unshiftedField_apply (χ : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2)) (tau : ℝ) :
    unshiftedField χ θ (pBar, tau) = Real.exp (-⟪χ, pBar⟫_ℝ) * θ (pBar, tau) := rfl

@[simp]
theorem shiftedSource_apply (χ : EuclideanSpace ℝ (Fin 2)) (sBar : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2)) (tau : ℝ) :
    shiftedSource χ sBar (pBar, tau) = sBar (pBar, tau) * Real.exp (-⟪χ, pBar⟫_ℝ) := rfl

@[simp]
theorem shiftedInit_apply (χ : EuclideanSpace ℝ (Fin 2)) (theta0 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2)) :
    shiftedInit χ theta0 pBar = theta0 pBar * Real.exp (-⟪χ, pBar⟫_ℝ) := rfl

@[simp]
theorem shiftedField_unshiftedField (χ : EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    shiftedField χ (unshiftedField χ θ) = θ := by
  ext ⟨p, tau⟩
  simp [← mul_assoc, ← Real.exp_add]

@[simp]
theorem unshiftedField_shiftedField (χ : EuclideanSpace ℝ (Fin 2))
    (Θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    unshiftedField χ (shiftedField χ Θ) = Θ := by
  ext ⟨p, tau⟩
  simp [← mul_assoc, ← Real.exp_add]

/-- Solution predicate for the advection-free dimensionless bilayer system
(`\eqref{Sist_w1}`–`\eqref{Aux1}`). -/
def IsShiftedBilayerSolution (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (sHat1 sHat2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (Theta10 Theta20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Theta1 Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) : Prop :=
  IsRegularLayerField 0 d.x1Bar d.wBar Theta1 ∧
  IsRegularLayerField d.x1Bar 1 d.wBar Theta2 ∧
  (∀ pBar ∈ layer1Box d.x1Bar d.wBar, ∀ tau > 0,
    deriv (fun s ↦ Theta1 (pBar, s)) tau =
      d.alphaBar * Δ (fun q ↦ Theta1 (q, tau)) pBar + sp.psi1 * Theta1 (pBar, tau) +
        sHat1 (pBar, tau)) ∧
  (∀ pBar ∈ layer2Box d.x1Bar 1 d.wBar, ∀ tau > 0,
    deriv (fun s ↦ Theta2 (pBar, s)) tau =
      Δ (fun q ↦ Theta2 (q, tau)) pBar + sp.psi2 * Theta2 (pBar, tau) + sHat2 (pBar, tau)) ∧
  (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
    derivWithin (fun ξ ↦ Theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) 0 =
      sp.biABar * Theta1 (pt 0 yBar, tau)) ∧
  (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
    derivWithin (fun ξ ↦ Theta2 (pt ξ yBar, tau)) (Set.Icc d.x1Bar 1) 1 =
      sp.biBBar * Theta2 (pt 1 yBar, tau)) ∧
  (∀ xBar ∈ Set.Ioo 0 d.x1Bar, ∀ tau > 0,
    derivWithin (fun η ↦ Theta1 (pt xBar η, tau)) (Set.Icc 0 d.wBar) 0 =
      sp.bi10Bar * Theta1 (pt xBar 0, tau)) ∧
  (∀ xBar ∈ Set.Ioo 0 d.x1Bar, ∀ tau > 0,
    derivWithin (fun η ↦ Theta1 (pt xBar η, tau)) (Set.Icc 0 d.wBar) d.wBar =
      sp.bi1wBar * Theta1 (pt xBar d.wBar, tau)) ∧
  (∀ xBar ∈ Set.Ioo d.x1Bar 1, ∀ tau > 0,
    derivWithin (fun η ↦ Theta2 (pt xBar η, tau)) (Set.Icc 0 d.wBar) 0 =
      sp.bi20Bar * Theta2 (pt xBar 0, tau)) ∧
  (∀ xBar ∈ Set.Ioo d.x1Bar 1, ∀ tau > 0,
    derivWithin (fun η ↦ Theta2 (pt xBar η, tau)) (Set.Icc 0 d.wBar) d.wBar =
      sp.bi2wBar * Theta2 (pt xBar d.wBar, tau)) ∧
  (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
    Theta2 (pt d.x1Bar yBar, tau) =
      sp.phi * Theta1 (pt d.x1Bar yBar, tau) +
        sp.mu * derivWithin (fun ξ ↦ Theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) d.x1Bar) ∧
  (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
    derivWithin (fun ξ ↦ Theta2 (pt ξ yBar, tau)) (Set.Icc d.x1Bar 1) d.x1Bar =
      sp.eta * Theta1 (pt d.x1Bar yBar, tau) +
        sp.varphi * derivWithin (fun ξ ↦ Theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) d.x1Bar) ∧
  d.pe1 1 = d.alphaBar * d.pe2 1 ∧
  (∀ xBar ∈ Set.Icc 0 d.x1Bar, ∀ yBar ∈ Set.Icc 0 d.wBar,
    Theta1 (pt xBar yBar, 0) = Theta10 (pt xBar yBar)) ∧
  (∀ xBar ∈ Set.Icc d.x1Bar 1, ∀ yBar ∈ Set.Icc 0 d.wBar,
    Theta2 (pt xBar yBar, 0) = Theta20 (pt xBar yBar))

/-- Unfolding characterization of `IsShiftedBilayerSolution`. -/
theorem isShiftedBilayerSolution_spec_iff (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (sHat1 sHat2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (Theta10 Theta20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Theta1 Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    IsShiftedBilayerSolution d sp sHat1 sHat2 Theta10 Theta20 Theta1 Theta2 ↔
      IsRegularLayerField 0 d.x1Bar d.wBar Theta1 ∧
      IsRegularLayerField d.x1Bar 1 d.wBar Theta2 ∧
      (∀ pBar ∈ layer1Box d.x1Bar d.wBar, ∀ tau > 0,
        deriv (fun s ↦ Theta1 (pBar, s)) tau =
          d.alphaBar * Δ (fun q ↦ Theta1 (q, tau)) pBar + sp.psi1 * Theta1 (pBar, tau) +
            sHat1 (pBar, tau)) ∧
      (∀ pBar ∈ layer2Box d.x1Bar 1 d.wBar, ∀ tau > 0,
        deriv (fun s ↦ Theta2 (pBar, s)) tau =
          Δ (fun q ↦ Theta2 (q, tau)) pBar + sp.psi2 * Theta2 (pBar, tau) +
            sHat2 (pBar, tau)) ∧
      (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
        derivWithin (fun ξ ↦ Theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) 0 =
          sp.biABar * Theta1 (pt 0 yBar, tau)) ∧
      (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
        derivWithin (fun ξ ↦ Theta2 (pt ξ yBar, tau)) (Set.Icc d.x1Bar 1) 1 =
          sp.biBBar * Theta2 (pt 1 yBar, tau)) ∧
      (∀ xBar ∈ Set.Ioo 0 d.x1Bar, ∀ tau > 0,
        derivWithin (fun η ↦ Theta1 (pt xBar η, tau)) (Set.Icc 0 d.wBar) 0 =
          sp.bi10Bar * Theta1 (pt xBar 0, tau)) ∧
      (∀ xBar ∈ Set.Ioo 0 d.x1Bar, ∀ tau > 0,
        derivWithin (fun η ↦ Theta1 (pt xBar η, tau)) (Set.Icc 0 d.wBar) d.wBar =
          sp.bi1wBar * Theta1 (pt xBar d.wBar, tau)) ∧
      (∀ xBar ∈ Set.Ioo d.x1Bar 1, ∀ tau > 0,
        derivWithin (fun η ↦ Theta2 (pt xBar η, tau)) (Set.Icc 0 d.wBar) 0 =
          sp.bi20Bar * Theta2 (pt xBar 0, tau)) ∧
      (∀ xBar ∈ Set.Ioo d.x1Bar 1, ∀ tau > 0,
        derivWithin (fun η ↦ Theta2 (pt xBar η, tau)) (Set.Icc 0 d.wBar) d.wBar =
          sp.bi2wBar * Theta2 (pt xBar d.wBar, tau)) ∧
      (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
        Theta2 (pt d.x1Bar yBar, tau) =
          sp.phi * Theta1 (pt d.x1Bar yBar, tau) +
            sp.mu *
              derivWithin (fun ξ ↦ Theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) d.x1Bar) ∧
      (∀ yBar ∈ Set.Ioo 0 d.wBar, ∀ tau > 0,
        derivWithin (fun ξ ↦ Theta2 (pt ξ yBar, tau)) (Set.Icc d.x1Bar 1) d.x1Bar =
          sp.eta * Theta1 (pt d.x1Bar yBar, tau) +
            sp.varphi *
              derivWithin (fun ξ ↦ Theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) d.x1Bar) ∧
      d.pe1 1 = d.alphaBar * d.pe2 1 ∧
      (∀ xBar ∈ Set.Icc 0 d.x1Bar, ∀ yBar ∈ Set.Icc 0 d.wBar,
        Theta1 (pt xBar yBar, 0) = Theta10 (pt xBar yBar)) ∧
      (∀ xBar ∈ Set.Icc d.x1Bar 1, ∀ yBar ∈ Set.Icc 0 d.wBar,
        Theta2 (pt xBar yBar, 0) = Theta20 (pt xBar yBar)) := Iff.rfl

end Papers.arxiv_2511_07453
