module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony Wong, Colin B. Macdonald, Byungjoon
   Lee, "The Closest Point Method for Surface PDEs with General Boundary Conditions",
   arXiv:2511.17820v2, https://arxiv.org/abs/2511.17820v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Closest Point Method Definitions for Open Surfaces

Core definitions and basic extension identities for the closest point method (CPM) on an open
smooth surface `S` embedded in `ℝ³` with co-dimension one boundary `dS ⊆ S` and tubular
neighbourhood `B`, following Section 1.1 and Section 2.1 of Wong, Macdonald, and Lee
(`arXiv:2511.17820`).

## Main declarations

- `Papers.«arxiv-2511.17820».Vec3`: Ambient three-dimensional Euclidean space `ℝ³`.
- `Papers.«arxiv-2511.17820».IsClosestPointOn`: Closest-point property of `cp` on `B` onto `S`.
- `Papers.«arxiv-2511.17820».interiorPoints` and `Papers.«arxiv-2511.17820».exteriorPoints`:
  Partition of `B` into `I(S)` and `E(S)` according to whether `cp x ∈ dS`.
- `Papers.«arxiv-2511.17820».reflectPoint` and `Papers.«arxiv-2511.17820».modifiedClosestPoint`:
  Reflection `r(x) = 2 cp(x) - x` and modified closest point `cp_bar(x) = cp(r(x))`.
- `Papers.«arxiv-2511.17820».cpExtension` and `Papers.«arxiv-2511.17820».modifiedCpExtension`:
  Closest point extension `E u(x) = u(cp(x))` and modified extension `E_bar u(x) = u(cp_bar(x))`.
- `Papers.«arxiv-2511.17820».directionalDeriv` and `Papers.«arxiv-2511.17820».surfaceGrad`:
  Directional derivative `∂_v u` and tangential surface gradient `∇_S u`.
- `Papers.«arxiv-2511.17820».generalBoundaryCondition`: General nonlinear co-normal boundary
  condition `∂_n u(y) = j(y, u(y))` on `dS`.
- `Papers.«arxiv-2511.17820».extrapolationFormula` and
  `Papers.«arxiv-2511.17820».combinedExtensionFormula`: Boundary extrapolation and unified
  tubular-neighbourhood extension equations.

## Source correspondence

- `main.tex:139-161`: Section 1.1 (`eqn:gbc`, closest point `cp`, bands `I(S)` and `E(S)`,
  reflection `r(x)`, modified closest point `cp_bar`, operators `E` and `E_bar`).
- `main.tex:251-257`: Extrapolation formula `eqn:extrap`.
- `main.tex:283-287`: Combined extension formula `eqn:extension`.
-/

namespace Papers.arxiv_2511_17820

open scoped RealInnerProductSpace

public section

/-- Three-dimensional Euclidean ambient space `ℝ³`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `IsClosestPointOn S B cp` holds when `cp` maps every point `x ∈ B` to a nearest point
`cp x ∈ S` in Euclidean distance, fixing points already on `S ∩ B`. -/
def IsClosestPointOn (S B : Set Vec3) (cp : Vec3 → Vec3) : Prop :=
  (∀ x ∈ B, cp x ∈ S ∧ ∀ y ∈ S, ‖x - cp x‖ ≤ ‖x - y‖) ∧
  (∀ y ∈ S, y ∈ B → cp y = y)

theorem isClosestPointOn_def {S B : Set Vec3} {cp : Vec3 → Vec3} :
    IsClosestPointOn S B cp ↔
      (∀ x ∈ B, cp x ∈ S ∧ ∀ y ∈ S, ‖x - cp x‖ ≤ ‖x - y‖) ∧
      (∀ y ∈ S, y ∈ B → cp y = y) := by
  unfold IsClosestPointOn
  rfl

theorem IsClosestPointOn.mem_surface {S B : Set Vec3} {cp : Vec3 → Vec3}
    (hcp : IsClosestPointOn S B cp) {x : Vec3} (hx : x ∈ B) : cp x ∈ S :=
  (hcp.1 x hx).1

theorem IsClosestPointOn.norm_sub_le {S B : Set Vec3} {cp : Vec3 → Vec3}
    (hcp : IsClosestPointOn S B cp) {x : Vec3} (hx : x ∈ B) {y : Vec3} (hy : y ∈ S) :
    ‖x - cp x‖ ≤ ‖x - y‖ :=
  (hcp.1 x hx).2 y hy

theorem IsClosestPointOn.cp_eq_self {S B : Set Vec3} {cp : Vec3 → Vec3}
    (hcp : IsClosestPointOn S B cp) {y : Vec3} (hyS : y ∈ S) (hyB : y ∈ B) :
    cp y = y :=
  hcp.2 y hyS hyB

theorem IsClosestPointOn.cp_cp_eq {S B : Set Vec3} {cp : Vec3 → Vec3}
    (hcp : IsClosestPointOn S B cp) (hSB : S ⊆ B) {x : Vec3} (hx : x ∈ B) :
    cp (cp x) = cp x :=
  hcp.cp_eq_self (hcp.mem_surface hx) (hSB (hcp.mem_surface hx))

/-- Interior points `I(S) = {x ∈ B : cp x ∉ dS}` of the tubular neighbourhood `B`, whose
closest point lies in the relative interior `S \ dS`. -/
def interiorPoints (dS B : Set Vec3) (cp : Vec3 → Vec3) : Set Vec3 :=
  {x ∈ B | cp x ∉ dS}

/-- Exterior points `E(S) = {x ∈ B : cp x ∈ dS}` of the tubular neighbourhood `B`, whose
closest point lies on the boundary `dS`. -/
def exteriorPoints (dS B : Set Vec3) (cp : Vec3 → Vec3) : Set Vec3 :=
  {x ∈ B | cp x ∈ dS}

@[simp]
theorem mem_interiorPoints_iff {dS B : Set Vec3} {cp : Vec3 → Vec3} {x : Vec3} :
    x ∈ interiorPoints dS B cp ↔ x ∈ B ∧ cp x ∉ dS := by
  unfold interiorPoints
  rfl

@[simp]
theorem mem_exteriorPoints_iff {dS B : Set Vec3} {cp : Vec3 → Vec3} {x : Vec3} :
    x ∈ exteriorPoints dS B cp ↔ x ∈ B ∧ cp x ∈ dS := by
  unfold exteriorPoints
  rfl

theorem interiorPoints_union_exteriorPoints (dS B : Set Vec3) (cp : Vec3 → Vec3) :
    interiorPoints dS B cp ∪ exteriorPoints dS B cp = B := by
  ext x
  simp only [Set.mem_union, mem_interiorPoints_iff, mem_exteriorPoints_iff]
  tauto

theorem interiorPoints_disjoint_exteriorPoints (dS B : Set Vec3) (cp : Vec3 → Vec3) :
    Disjoint (interiorPoints dS B cp) (exteriorPoints dS B cp) := by
  rw [Set.disjoint_left]
  intro x hxI hxE
  exact hxI.2 hxE.2

/-- Reflection `r(x) = 2 cp(x) - x` of `x` across its closest point `cp(x)` on `S`. -/
def reflectPoint (cp : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  (2 : ℝ) • cp x - x

theorem reflectPoint_def (cp : Vec3 → Vec3) (x : Vec3) :
    reflectPoint cp x = (2 : ℝ) • cp x - x := by
  unfold reflectPoint
  rfl

@[simp]
theorem reflectPoint_apply (cp : Vec3 → Vec3) (x : Vec3) :
    reflectPoint cp x = (2 : ℝ) • cp x - x := by
  unfold reflectPoint
  rfl

theorem reflectPoint_sub_cp (cp : Vec3 → Vec3) (x : Vec3) :
    reflectPoint cp x - cp x = -(x - cp x) := by
  rw [reflectPoint_apply, two_smul]
  abel

theorem cp_sub_reflectPoint (cp : Vec3 → Vec3) (x : Vec3) :
    cp x - reflectPoint cp x = x - cp x := by
  rw [reflectPoint_apply, two_smul]
  abel

theorem sub_reflectPoint (cp : Vec3 → Vec3) (x : Vec3) :
    x - reflectPoint cp x = (2 : ℝ) • (x - cp x) := by
  rw [reflectPoint_apply]
  module

theorem norm_sub_reflectPoint (cp : Vec3 → Vec3) (x : Vec3) :
    ‖x - reflectPoint cp x‖ = 2 * ‖x - cp x‖ := by
  rw [sub_reflectPoint, norm_smul, Real.norm_ofNat]

theorem midpoint_reflectPoint (cp : Vec3 → Vec3) (x : Vec3) :
    ((1 / 2 : ℝ) • (x + reflectPoint cp x)) = cp x := by
  rw [reflectPoint_apply]
  module

/-- Modified closest point function `cp_bar(x) = cp(r(x)) = cp(2 cp(x) - x)`. -/
def modifiedClosestPoint (cp : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  cp (reflectPoint cp x)

theorem modifiedClosestPoint_def (cp : Vec3 → Vec3) (x : Vec3) :
    modifiedClosestPoint cp x = cp (reflectPoint cp x) := by
  unfold modifiedClosestPoint
  rfl

@[simp]
theorem modifiedClosestPoint_apply (cp : Vec3 → Vec3) (x : Vec3) :
    modifiedClosestPoint cp x = cp (reflectPoint cp x) := by
  unfold modifiedClosestPoint
  rfl

/-- Closest point extension operator `(E u)(x) = u(cp(x))`. -/
def cpExtension (cp : Vec3 → Vec3) (u : Vec3 → ℝ) (x : Vec3) : ℝ :=
  u (cp x)

theorem cpExtension_def (cp : Vec3 → Vec3) (u : Vec3 → ℝ) :
    cpExtension cp u = fun x ↦ u (cp x) := by
  unfold cpExtension
  rfl

@[simp]
theorem cpExtension_apply (cp : Vec3 → Vec3) (u : Vec3 → ℝ) (x : Vec3) :
    cpExtension cp u x = u (cp x) := by
  unfold cpExtension
  rfl

/-- Modified closest point extension operator `(E_bar u)(x) = u(cp_bar(x))`. -/
def modifiedCpExtension (cp : Vec3 → Vec3) (u : Vec3 → ℝ) (x : Vec3) : ℝ :=
  u (modifiedClosestPoint cp x)

theorem modifiedCpExtension_def (cp : Vec3 → Vec3) (u : Vec3 → ℝ) :
    modifiedCpExtension cp u = fun x ↦ u (modifiedClosestPoint cp x) := by
  unfold modifiedCpExtension
  rfl

@[simp]
theorem modifiedCpExtension_apply (cp : Vec3 → Vec3) (u : Vec3 → ℝ) (x : Vec3) :
    modifiedCpExtension cp u x = u (modifiedClosestPoint cp x) := by
  unfold modifiedCpExtension
  rfl

/-- Idempotence `E(E u)(x) = E u(x)` of the closest point extension on `B` when `S ⊆ B`. -/
theorem cpExtension_idempotent {S B : Set Vec3} {cp : Vec3 → Vec3}
    (hcp : IsClosestPointOn S B cp) (hSB : S ⊆ B) (u : Vec3 → ℝ) {x : Vec3} (hx : x ∈ B) :
    cpExtension cp (cpExtension cp u) x = cpExtension cp u x := by
  simp only [cpExtension_apply, hcp.cp_cp_eq hSB hx]

/-- On `I(S)`, when `cp` is symmetric across `S` (`cp(r(x)) = cp(x)`), `cp_bar(x) = cp(x)`
and the modified extension `E_bar u` coincides with `E u`. -/
theorem modifiedCpExtension_eq_cpExtension_of_cp_reflect {cp : Vec3 → Vec3} (u : Vec3 → ℝ)
    {x : Vec3} (hrefl : cp (reflectPoint cp x) = cp x) :
    modifiedCpExtension cp u x = cpExtension cp u x := by
  simp only [modifiedCpExtension_apply, modifiedClosestPoint_apply, hrefl, cpExtension_apply]

/-- For every `x`, `E_bar u(x) = E u(r(x))`. -/
theorem modifiedCpExtension_eq_cpExtension_reflectPoint (cp : Vec3 → Vec3) (u : Vec3 → ℝ)
    (x : Vec3) :
    modifiedCpExtension cp u x = cpExtension cp u (reflectPoint cp x) := by
  simp only [modifiedCpExtension_apply, modifiedClosestPoint_apply, cpExtension_apply]

/-- Directional derivative `∂_v u(y) = D u(y)[v]` of a scalar function `u : ℝ³ → ℝ`. -/
noncomputable def directionalDeriv (u : Vec3 → ℝ) (y v : Vec3) : ℝ :=
  fderiv ℝ u y v

theorem directionalDeriv_def (u : Vec3 → ℝ) (y v : Vec3) :
    directionalDeriv u y v = fderiv ℝ u y v := by
  unfold directionalDeriv
  rfl

@[simp]
theorem directionalDeriv_apply (u : Vec3 → ℝ) (y v : Vec3) :
    directionalDeriv u y v = fderiv ℝ u y v := by
  unfold directionalDeriv
  rfl

theorem directionalDeriv_add (u : Vec3 → ℝ) (y v w : Vec3) :
    directionalDeriv u y (v + w) = directionalDeriv u y v + directionalDeriv u y w :=
  map_add (fderiv ℝ u y) v w

theorem directionalDeriv_smul (u : Vec3 → ℝ) (y : Vec3) (c : ℝ) (v : Vec3) :
    directionalDeriv u y (c • v) = c * directionalDeriv u y v := by
  simp [directionalDeriv_apply, smul_eq_mul]

/-- Ambient Euclidean gradient vector `∇u(y) ∈ ℝ³` represented via Riesz duality. -/
noncomputable def gradientVec (u : Vec3 → ℝ) (y : Vec3) : Vec3 :=
  (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ u y)

theorem inner_gradientVec_eq_directionalDeriv (u : Vec3 → ℝ) (y v : Vec3) :
    ⟪gradientVec u y, v⟫ = directionalDeriv u y v := by
  unfold gradientVec
  simp [directionalDeriv_apply]

/-- Tangential surface gradient `∇_S u(y) = ∇u(y) - ⟨∇u(y), N(y)⟩ N(y)` along `S` with unit
normal `N(y)`. -/
noncomputable def surfaceGrad (N : Vec3 → Vec3) (u : Vec3 → ℝ) (y : Vec3) : Vec3 :=
  gradientVec u y - ⟪gradientVec u y, N y⟫ • N y

theorem surfaceGrad_def (N : Vec3 → Vec3) (u : Vec3 → ℝ) (y : Vec3) :
    surfaceGrad N u y = gradientVec u y - ⟪gradientVec u y, N y⟫ • N y := by
  unfold surfaceGrad
  rfl

/-- Since the co-normal `n(y)` is orthogonal to the surface normal `N(y)`, the co-normal
derivative `⟨n(y), ∇_S u(y)⟩` equals the directional derivative `∂_{n(y)} u(y)`. -/
theorem inner_coNormal_surfaceGrad_eq_directionalDeriv {N n : Vec3 → Vec3}
    (u : Vec3 → ℝ) {y : Vec3} (horth : ⟪n y, N y⟫ = 0) :
    ⟪n y, surfaceGrad N u y⟫ = directionalDeriv u y (n y) := by
  rw [surfaceGrad_def, inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero,
    real_inner_comm, inner_gradientVec_eq_directionalDeriv]

/-- General boundary condition `∂_n u(y) = j(y, u(y))` for all `y ∈ dS`. -/
def generalBoundaryCondition (dS : Set Vec3) (n : Vec3 → Vec3)
    (j : Vec3 → ℝ → ℝ) (u : Vec3 → ℝ) : Prop :=
  ∀ y ∈ dS, directionalDeriv u y (n y) = j y (u y)

theorem generalBoundaryCondition_def {dS : Set Vec3} {n : Vec3 → Vec3}
    {j : Vec3 → ℝ → ℝ} {u : Vec3 → ℝ} :
    generalBoundaryCondition dS n j u ↔ ∀ y ∈ dS, directionalDeriv u y (n y) = j y (u y) := by
  unfold generalBoundaryCondition
  rfl

/-- Boundary extrapolation identity (`eqn:extrap`) at a point `x`:
`u_bar(x) = u_bar(cp_bar(x)) + 2 ⟨x - cp(x), n(cp(x))⟩ j(cp(x), u_bar(cp(x)))`. -/
def extrapolationFormula (cp n : Vec3 → Vec3) (j : Vec3 → ℝ → ℝ)
    (uBar : Vec3 → ℝ) (x : Vec3) : Prop :=
  uBar x = uBar (modifiedClosestPoint cp x) +
    2 * ⟪x - cp x, n (cp x)⟫ * j (cp x) (uBar (cp x))

theorem extrapolationFormula_iff_extensions (cp n : Vec3 → Vec3) (j : Vec3 → ℝ → ℝ)
    (uBar : Vec3 → ℝ) (x : Vec3) :
    extrapolationFormula cp n j uBar x ↔
      uBar x = modifiedCpExtension cp uBar x +
        2 * ⟪x - cp x, n (cp x)⟫ * j (cp x) (cpExtension cp uBar x) := by
  unfold extrapolationFormula
  simp only [modifiedCpExtension_apply, cpExtension_apply]

/-- Combined extension condition (`eqn:extension`) on `B`:
`u_bar(x) = E_bar u_bar(x) + 2 χ_{E(S)}(x) ⟨x - cp(x), n(cp(x))⟩ j(cp(x), E u_bar(x))`. -/
def combinedExtensionFormula (dS B : Set Vec3) (cp n : Vec3 → Vec3)
    (j : Vec3 → ℝ → ℝ) (uBar : Vec3 → ℝ) : Prop :=
  ∀ x ∈ B, uBar x = modifiedCpExtension cp uBar x +
    2 * (exteriorPoints dS B cp).indicator (fun _ ↦ (1 : ℝ)) x *
      ⟪x - cp x, n (cp x)⟫ * j (cp x) (cpExtension cp uBar x)

theorem combinedExtensionFormula_def {dS B : Set Vec3} {cp n : Vec3 → Vec3}
    {j : Vec3 → ℝ → ℝ} {uBar : Vec3 → ℝ} :
    combinedExtensionFormula dS B cp n j uBar ↔
      ∀ x ∈ B, uBar x = modifiedCpExtension cp uBar x +
        2 * (exteriorPoints dS B cp).indicator (fun _ ↦ (1 : ℝ)) x *
          ⟪x - cp x, n (cp x)⟫ * j (cp x) (cpExtension cp uBar x) := by
  unfold combinedExtensionFormula
  rfl

theorem combinedExtensionFormula_eq_interior {dS B : Set Vec3} {cp n : Vec3 → Vec3}
    {j : Vec3 → ℝ → ℝ} {uBar : Vec3 → ℝ}
    (hcomb : combinedExtensionFormula dS B cp n j uBar)
    {x : Vec3} (hx : x ∈ interiorPoints dS B cp) :
    uBar x = uBar (modifiedClosestPoint cp x) := by
  have hxE : x ∉ exteriorPoints dS B cp :=
    Set.disjoint_left.mp (interiorPoints_disjoint_exteriorPoints dS B cp) hx
  have h := hcomb x hx.1
  rw [Set.indicator_of_notMem hxE] at h
  simpa [modifiedCpExtension_apply] using h

theorem combinedExtensionFormula_eq_exterior {dS B : Set Vec3} {cp n : Vec3 → Vec3}
    {j : Vec3 → ℝ → ℝ} {uBar : Vec3 → ℝ}
    (hcomb : combinedExtensionFormula dS B cp n j uBar)
    {x : Vec3} (hx : x ∈ exteriorPoints dS B cp) :
    extrapolationFormula cp n j uBar x := by
  have h := hcomb x hx.1
  rw [Set.indicator_of_mem hx] at h
  unfold extrapolationFormula
  simpa [modifiedCpExtension_apply, cpExtension_apply] using h

theorem combinedExtensionFormula_of_interior_exterior {dS B : Set Vec3} {cp n : Vec3 → Vec3}
    {j : Vec3 → ℝ → ℝ} {uBar : Vec3 → ℝ}
    (hI : ∀ x ∈ interiorPoints dS B cp, uBar x = uBar (modifiedClosestPoint cp x))
    (hE : ∀ x ∈ exteriorPoints dS B cp, extrapolationFormula cp n j uBar x) :
    combinedExtensionFormula dS B cp n j uBar := by
  intro x hxB
  by_cases hxdS : cp x ∈ dS
  · have hxE : x ∈ exteriorPoints dS B cp := ⟨hxB, hxdS⟩
    rw [Set.indicator_of_mem hxE]
    have hEx := hE x hxE
    unfold extrapolationFormula at hEx
    simpa [modifiedCpExtension_apply, cpExtension_apply] using hEx
  · have hxI : x ∈ interiorPoints dS B cp := ⟨hxB, hxdS⟩
    have hxE : x ∉ exteriorPoints dS B cp := fun h ↦ hxdS h.2
    rw [Set.indicator_of_notMem hxE]
    simpa [modifiedCpExtension_apply] using hI x hxI

end

end Papers.arxiv_2511_17820
