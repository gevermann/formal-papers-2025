module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Plasma dynamics in thin domains", arXiv:2501.19171 (v1), https://arxiv.org/abs/2501.19171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate-Free Cartan Calculus and 2D Vector Calculus for RSW-MHD

This module establishes the differential-geometric and two-dimensional Cartesian vector-calculus
identities used throughout Holm, Hu, and Street, *Plasma dynamics in thin domains*
(`arXiv:2501.19171v1`):

1. **Coordinate-free 2-manifold Cartan calculus**:
   - Closedness of top-degree `2`-forms on a `2`-dimensional manifold (`isClosed_topForm_two`),
     yielding `ℒ_B ω = d(ι_B ω)` (`lieDeriv_topForm_eq_mextDeriv_interior`).
   - Advection preservation `(∂_t + ℒ_u)(ℒ_B Ω) = 0` (`advect_lieDeriv_topForm_eq_zero`) when
     `(∂_t + ℒ_u)Ω = 0` and `(∂_t + ℒ_u)B = 0`.
   - Vanishing of closed-loop line integrals of exact `1`-forms (`pathIntegral_mextDerivₗ_eq_zero`)
     and loop Lie-derivative reduction
     (`pathIntegral_lieDeriv_oneForm_eq_pathIntegral_interior_mextDeriv`)
     for Kelvin–Noether circulation theorems, plus vanishing of oriented integrals of `ℒ_X Ω`
     on boundaryless `2`-manifolds (`integralTopForm_lieDeriv_topForm_eq_zero`) for `L^2` diamond
     integration by parts.
2. **Two-dimensional Cartesian vector calculus on `EuclideanSpace ℝ (Fin 2)`**:
   - Perpendicular rotation `perp`, partial derivatives `partialX`/`partialY`, `grad`, `gradPerp`,
     `div2`, `curl2`, scalar advection `advect`, vector advection `vecAdvect`, and Lie bracket
     `lieBracketVec2`.
   - Fundamental 2D identities including `curl2_grad_eq_zero`, `div2_gradPerp_eq_zero`,
     the two equivalent forms of the `1`-form Lie derivative
     (`lieDeriv_oneForm_vec_eq_curl2_perp_add_grad_inner`),
     the magnetic tension identity `B · ∇B = (∇⊥ · B) B⊥ + ∇(|B|² / 2)`
     (`vecAdvect_self_eq_curl2_perp_add_half_grad_normSq`), the Coriolis vector-potential curl
     `∇⊥ · (f x⊥ / 2) = f` (`curl2_coriolisPotential_eq`), the vorticity advection identity
     `curl2_vecAdvect`, and Cartesian advection of `∇ · (η B)`
     (`div2_weighted_advection_preservation`).

## Main declarations

- `isClosed_topForm_two`, `lieDeriv_topForm_eq_mextDeriv_interior`,
  `advect_lieDeriv_topForm_eq_zero`, `pathIntegral_mextDerivₗ_eq_zero`,
  `integralTopForm_lieDeriv_topForm_eq_zero`.
- `Vec2`, `perp`, `partialX`, `partialY`, `grad`, `gradPerp`, `div2`, `curl2`, `advect`,
  `vecAdvect`, `lieBracketVec2`.
- `lieDeriv_oneForm_vec_eq_curl2_perp_add_grad_inner`,
  `vecAdvect_self_eq_curl2_perp_add_half_grad_normSq`, `curl2_coriolisPotential_eq`,
  `curl2_vecAdvect`, `div2_weighted_advection_preservation`.

## Source correspondence

- `main.tex` (`arXiv:2501.19171v1`):
  - Remark 2.1 (`\label{rmk:divergence-condition}`, lines 272–282): `isClosed_topForm_two`,
    `lieDeriv_topForm_eq_mextDeriv_interior`, `advect_lieDeriv_topForm_eq_zero`,
    `div2_weighted_advection_preservation`.
  - Equation (`\label{eqn:diamond-def}`, lines 337–343): `integralTopForm_lieDeriv_topForm_eq_zero`.
  - Equations (`\label{eq:LieXform}`, lines 374–382):
    `lieDeriv_oneForm_vec_eq_curl2_perp_add_grad_inner`, `curl2_coriolisPotential_eq`.
  - Remark 2.4 & Equation (454) (lines 384–395, 453–455):
    `pathIntegral_mextDerivₗ_eq_zero`, `vecAdvect_self_eq_curl2_perp_add_half_grad_normSq`.
-/

@[expose] public noncomputable section

open Bundle Filter Manifold MeasureTheory Set VectorField TauCeti
open scoped ContDiff Manifold Topology InnerProductSpace

namespace Papers.arxiv_2501_19171

/-! ### Coordinate-free Cartan calculus on smooth 2-manifolds -/

section ManifoldCartan

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- On a `2`-dimensional smooth manifold, every smooth `2`-form is closed (`dΩ = 0`) because
alternating `3`-forms vanish on `2`-dimensional tangent spaces. -/
theorem isClosed_topForm_two (hdim : Module.finrank ℝ E = 2) (Ω : SmoothForm I M ℝ 2) :
    Ω.IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  refine Subtype.ext (funext fun x ↦ ?_)
  have hlt : Module.finrank ℝ (TangentSpace I x) < Fintype.card (Fin 3) := by
    simp [hdim]
  exact ContinuousAlternatingMap.eq_zero_of_finrank_lt ((mextDerivₗ I 2 Ω).1 x) hlt

/-- On a `2`-dimensional smooth manifold, Cartan's magic formula reduces on `2`-forms to
`ℒ_B Ω = d(ι_B Ω)` (Remark 2.1, `arXiv:2501.19171v1`, eq. 275). -/
theorem lieDeriv_topForm_eq_mextDeriv_interior (hdim : Module.finrank ℝ E = 2)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Ω : SmoothForm I M ℝ 2) :
    SmoothForm.lieDeriv B Ω = mextDerivₗ I 1 (Ω.interior B) :=
  SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed B (isClosed_topForm_two hdim Ω)

/-- Advection invariance of `ℒ_B Ω` under `u` (Remark 2.1, `arXiv:2501.19171v1`, eq. 279):
if `∂_t Ω + ℒ_u Ω = 0`, `∂_t B + [u, B] = 0`, and the time derivative of `ℒ_B Ω` satisfies the
Leibniz rule `Ω_L_t = ℒ_{∂_t B} Ω + ℒ_B (∂_t Ω)`, then `Ω_L_t + ℒ_u (ℒ_B Ω) = 0`. -/
theorem advect_lieDeriv_topForm_eq_zero
    {u B B_t : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {Ω Ω_t Ω_L_t : SmoothForm I M ℝ 2}
    (hΩ : Ω_t + SmoothForm.lieDeriv u Ω = 0)
    (hB : B_t + (LieAlgebroid.tangent I M).bracket u B = 0)
    (hLeibniz : Ω_L_t = SmoothForm.lieDeriv B_t Ω + SmoothForm.lieDeriv B Ω_t) :
    Ω_L_t + SmoothForm.lieDeriv u (SmoothForm.lieDeriv B Ω) = 0 := by
  have hΩ_t : Ω_t = -SmoothForm.lieDeriv u Ω := eq_neg_of_add_eq_zero_left hΩ
  have hB_t : B_t = -(LieAlgebroid.tangent I M).bracket u B := eq_neg_of_add_eq_zero_left hB
  rw [hLeibniz, hB_t, hΩ_t, SmoothForm.lieDeriv_neg_field, map_neg]
  have hcomm := SmoothForm.lieDeriv_lieDeriv_sub u B Ω
  calc
    -(SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket u B) Ω) +
        -(SmoothForm.lieDeriv B (SmoothForm.lieDeriv u Ω)) +
        SmoothForm.lieDeriv u (SmoothForm.lieDeriv B Ω)
      = (SmoothForm.lieDeriv u (SmoothForm.lieDeriv B Ω) -
          SmoothForm.lieDeriv B (SmoothForm.lieDeriv u Ω)) -
        SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket u B) Ω := by abel
    _ = 0 := sub_eq_zero.mpr hcomm

omit [FiniteDimensional ℝ E] in
/-- Exact smooth `1`-forms `d g` have zero line integral around any closed `C¹` loop `γ`
(`γ a = γ b`), used in the Kelvin–Noether circulation theorems (`arXiv:2501.19171v1`,
Remarks 2.4, 3.1, 4.2, and 4.4). -/
theorem pathIntegral_mextDerivₗ_eq_zero (g : SmoothForm I M ℝ 0)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ} (hab : γ a = γ b) :
    pathIntegral ((mextDerivₗ I 0 g : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) γ a b = 0 := by
  refine pathIntegral_eq_zero_of_mem_exactForms ?_ hγ hab
  rw [exactForms_succ]
  exact ⟨g, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Around a closed `C¹` loop `γ`, the line integral of `ℒ_u α` equals the line integral of
`ι_u (dα)` by Cartan's magic formula and exact-form loop vanishing. -/
theorem pathIntegral_lieDeriv_oneForm_eq_pathIntegral_interior_mextDeriv
    (u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ} (hab : γ a = γ b) :
    pathIntegral ((SmoothForm.lieDeriv u α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) γ a b =
      pathIntegral (((mextDerivₗ I 1 α).interior u : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1)
        γ a b := by
  have hcartan : ((SmoothForm.lieDeriv u α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) =
      (((mextDerivₗ I 1 α).interior u : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) +
        ((mextDerivₗ I 0 (α.interior u) : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) := by
    rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add u α, SmoothForm.add_toRoughForm]
  have hi1 : IntervalIntegrable
      (fun t ↦ (((mextDerivₗ I 1 α).interior u : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) (γ t)
        fun _ ↦ Manifold.curveVelocity I γ t) volume a b :=
    ((mextDerivₗ I 1 α).interior u).isSmoothForm.of_le (by exact_mod_cast le_top)
      |>.intervalIntegrable_apply_curveVelocity hγ a b
  have hi2 : IntervalIntegrable
      (fun t ↦ ((mextDerivₗ I 0 (α.interior u) : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) (γ t)
        fun _ ↦ Manifold.curveVelocity I γ t) volume a b :=
    (mextDerivₗ I 0 (α.interior u)).isSmoothForm.of_le (by exact_mod_cast le_top)
      |>.intervalIntegrable_apply_curveVelocity hγ a b
  rw [hcartan, pathIntegral_add hi1 hi2, pathIntegral_mextDerivₗ_eq_zero (α.interior u) hγ hab,
    add_zero]

/-- On an oriented boundaryless `2`-manifold, the canonical integral of `ℒ_X Ω` vanishes for every
smooth `2`-form `Ω` and vector field `X` whose contraction `ι_X Ω` has compact support (Stokes'
theorem for the diamond integration-by-parts identities, `arXiv:2501.19171v1`, eq. 338). -/
theorem integralTopForm_lieDeriv_topForm_eq_zero [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] (hdim : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I M (Fin 2))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Ω : SmoothForm I M ℝ 2)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ)
      (Ω.interior X : RoughForm I M ℝ 1))) :
    integralTopForm o
      ((SmoothForm.lieDeriv X Ω : SmoothForm I M ℝ 2) : RoughForm I M ℝ 2) = 0 := by
  have hlie : ((SmoothForm.lieDeriv X Ω : SmoothForm I M ℝ 2) : RoughForm I M ℝ 2) =
      TauCeti.mextDeriv (Ω.interior X : RoughForm I M ℝ 1) := by
    rw [lieDeriv_topForm_eq_mextDeriv_interior hdim X Ω, mextDerivₗ_apply]
  rw [hlie]
  exact integralTopForm_mextDeriv_eq_zero o
    ((Ω.interior X).isSmoothForm.of_le (by exact_mod_cast le_top)) hc

end ManifoldCartan

/-! ### Two-dimensional Cartesian vector calculus on `EuclideanSpace ℝ (Fin 2)` -/

section Euclidean2D

/-- Canonical two-dimensional Euclidean horizontal domain `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- First standard unit basis vector `e₁ = (1, 0)` in `Vec2`. -/
def basisX : Vec2 := EuclideanSpace.single 0 1

/-- Second standard unit basis vector `e₂ = (0, 1)` in `Vec2`. -/
def basisY : Vec2 := EuclideanSpace.single 1 1

theorem basisX_def : basisX = EuclideanSpace.single 0 1 := rfl
theorem basisY_def : basisY = EuclideanSpace.single 1 1 := rfl

@[simp] theorem basisX_apply_zero : basisX 0 = 1 := by simp [basisX]
@[simp] theorem basisX_apply_one : basisX 1 = 0 := by simp [basisX]
@[simp] theorem basisY_apply_zero : basisY 0 = 0 := by simp [basisY]
@[simp] theorem basisY_apply_one : basisY 1 = 1 := by simp [basisY]

/-- Counterclockwise `90°` planar rotation `u⊥ = (-u₂, u₁)` (`arXiv:2501.19171v1`, eq. 227). -/
def perp (u : Vec2) : Vec2 :=
  !₂[-u 1, u 0]

/-- Definitional expansion of `perp`. -/
theorem perp_def (u : Vec2) : perp u = !₂[-u 1, u 0] := rfl

@[simp, grind =] theorem perp_apply_zero (u : Vec2) : perp u 0 = -u 1 := rfl
@[simp, grind =] theorem perp_apply_one (u : Vec2) : perp u 1 = u 0 := rfl

/-- Applying `perp` twice negates a planar vector: `(u⊥)⊥ = -u`. -/
@[simp, grind =] theorem perp_perp (u : Vec2) : perp (perp u) = -u := by
  ext i; fin_cases i <;> simp

/-- `perp` is additive. -/
@[simp, grind =] theorem perp_add (u v : Vec2) : perp (u + v) = perp u + perp v := by
  ext i; fin_cases i <;> simp [add_comm]

/-- `perp` commutes with scalar multiplication. -/
@[simp, grind =] theorem perp_smul (c : ℝ) (u : Vec2) : perp (c • u) = c • perp u := by
  ext i; fin_cases i <;> simp

/-- `perp` commutes with negation. -/
@[simp, grind =] theorem perp_neg (u : Vec2) : perp (-u) = -perp u := by
  ext i; fin_cases i <;> simp

/-- A vector is orthogonal to its `90°` rotation: `⟪u, u⊥⟫ = 0`. -/
@[simp, grind =] theorem inner_self_perp (u : Vec2) : ⟪u, perp u⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `⟪u⊥, u⟫ = 0`. -/
@[simp, grind =] theorem inner_perp_self (u : Vec2) : ⟪perp u, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_perp]

/-- `perp` is skew-adjoint with respect to the Euclidean inner product: `⟪u⊥, v⟫ = -⟪u, v⊥⟫`. -/
theorem inner_perp_left (u v : Vec2) : ⟪perp u, v⟫_ℝ = -⟪u, perp v⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- `⟪u⊥, v⊥⟫ = ⟪u, v⟫`. -/
@[simp, grind =] theorem inner_perp_perp (u v : Vec2) : ⟪perp u, perp v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- First partial derivative `∂₁ f(x) = Df(x)(e₁)` on `Vec2`. -/
def partialX (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  fderiv ℝ f x basisX

theorem partialX_def (f : Vec2 → ℝ) (x : Vec2) : partialX f x = fderiv ℝ f x basisX := rfl

/-- Second partial derivative `∂₂ f(x) = Df(x)(e₂)` on `Vec2`. -/
def partialY (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  fderiv ℝ f x basisY

theorem partialY_def (f : Vec2 → ℝ) (x : Vec2) : partialY f x = fderiv ℝ f x basisY := rfl

/-- Planar gradient `∇f(x) = (∂₁ f(x), ∂₂ f(x))`. -/
def grad (f : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  !₂[partialX f x, partialY f x]

theorem grad_def (f : Vec2 → ℝ) (x : Vec2) : grad f x = !₂[partialX f x, partialY f x] := rfl

/-- Planar skew-gradient `∇⊥ f(x) = (-∂₂ f(x), ∂₁ f(x))` (`arXiv:2501.19171v1`, eq. 399). -/
def gradPerp (f : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  !₂[-partialY f x, partialX f x]

theorem gradPerp_def (f : Vec2 → ℝ) (x : Vec2) :
    gradPerp f x = !₂[-partialY f x, partialX f x] := rfl

/-- Planar divergence `∇ · u(x) = ∂₁ u₁(x) + ∂₂ u₂(x)`. -/
def div2 (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  partialX (fun y ↦ u y 0) x + partialY (fun y ↦ u y 1) x

theorem div2_def (u : Vec2 → Vec2) (x : Vec2) :
    div2 u x = partialX (fun y ↦ u y 0) x + partialY (fun y ↦ u y 1) x := rfl

/-- Planar scalar curl `∇⊥ · u(x) = ∂₁ u₂(x) - ∂₂ u₁(x)` (`arXiv:2501.19171v1`, eq. 375). -/
def curl2 (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  partialX (fun y ↦ u y 1) x - partialY (fun y ↦ u y 0) x

theorem curl2_def (u : Vec2 → Vec2) (x : Vec2) :
    curl2 u x = partialX (fun y ↦ u y 1) x - partialY (fun y ↦ u y 0) x := rfl

/-- Directional derivative `(u · ∇)f(x) = u₁(x) ∂₁ f(x) + u₂(x) ∂₂ f(x)`. -/
def advect (u : Vec2 → Vec2) (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  u x 0 * partialX f x + u x 1 * partialY f x

theorem advect_def (u : Vec2 → Vec2) (f : Vec2 → ℝ) (x : Vec2) :
    advect u f x = u x 0 * partialX f x + u x 1 * partialY f x := rfl

/-- Vector advection `(u · ∇)v(x) = ((u · ∇)v₁(x), (u · ∇)v₂(x))`. -/
def vecAdvect (u v : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  !₂[advect u (fun y ↦ v y 0) x, advect u (fun y ↦ v y 1) x]

theorem vecAdvect_def (u v : Vec2 → Vec2) (x : Vec2) :
    vecAdvect u v x = !₂[advect u (fun y ↦ v y 0) x, advect u (fun y ↦ v y 1) x] := rfl

/-- Planar Lie bracket of vector fields `[u, B] = u · ∇B - B · ∇u` (`arXiv:2501.19171v1`,
eq. 332). -/
def lieBracketVec2 (u B : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  vecAdvect u B x - vecAdvect B u x

theorem lieBracketVec2_def (u B : Vec2 → Vec2) (x : Vec2) :
    lieBracketVec2 u B x = vecAdvect u B x - vecAdvect B u x := rfl

@[simp, grind =] theorem grad_apply_zero (f : Vec2 → ℝ) (x : Vec2) :
    grad f x 0 = partialX f x := rfl

@[simp, grind =] theorem grad_apply_one (f : Vec2 → ℝ) (x : Vec2) :
    grad f x 1 = partialY f x := rfl

@[simp, grind =] theorem gradPerp_apply_zero (f : Vec2 → ℝ) (x : Vec2) :
    gradPerp f x 0 = -partialY f x := rfl

@[simp, grind =] theorem gradPerp_apply_one (f : Vec2 → ℝ) (x : Vec2) :
    gradPerp f x 1 = partialX f x := rfl

@[simp, grind =] theorem vecAdvect_apply_zero (u v : Vec2 → Vec2) (x : Vec2) :
    vecAdvect u v x 0 = advect u (fun y ↦ v y 0) x := rfl

@[simp, grind =] theorem vecAdvect_apply_one (u v : Vec2 → Vec2) (x : Vec2) :
    vecAdvect u v x 1 = advect u (fun y ↦ v y 1) x := rfl

/-- `∇⊥ f = (∇f)⊥`. -/
theorem gradPerp_eq_perp_grad (f : Vec2 → ℝ) (x : Vec2) : gradPerp f x = perp (grad f x) := by
  ext i; fin_cases i <;> rfl

/-- `∇f` and `∇⊥ f` are pointwise orthogonal: `⟪∇f(x), ∇⊥ f(x)⟫ = 0`. -/
@[simp, grind =] theorem inner_grad_gradPerp (f : Vec2 → ℝ) (x : Vec2) :
    ⟪grad f x, gradPerp f x⟫_ℝ = 0 := by
  rw [gradPerp_eq_perp_grad, inner_self_perp]

/-- `⟪∇⊥ f(x), ∇g(x)⟫ = -⟪∇⊥ g(x), ∇f(x)⟫`. -/
theorem inner_gradPerp_skew (f g : Vec2 → ℝ) (x : Vec2) :
    ⟪gradPerp f x, grad g x⟫_ℝ = -⟪gradPerp g x, grad f x⟫_ℝ := by
  rw [gradPerp_eq_perp_grad, gradPerp_eq_perp_grad, inner_perp_left, real_inner_comm]

/-- Scalar curl of a rotated vector field equals its divergence: `∇⊥ · (u⊥) = ∇ · u`. -/
theorem curl2_perp_eq_div2 (u : Vec2 → Vec2) (x : Vec2) :
    curl2 (fun y ↦ perp (u y)) x = div2 u x := by
  simp only [curl2, div2, perp_apply_zero, perp_apply_one, partialX, partialY]
  have hneg : (fun y : Vec2 ↦ -u y 1) = -(fun y : Vec2 ↦ u y 1) := rfl
  rw [hneg, fderiv_neg, neg_apply]
  ring

/-- Divergence of a rotated vector field equals minus its curl: `∇ · (u⊥) = -(∇⊥ · u)`. -/
theorem div2_perp_eq_neg_curl2 (u : Vec2 → Vec2) (x : Vec2) :
    div2 (fun y ↦ perp (u y)) x = -curl2 u x := by
  simp only [div2, curl2, perp_apply_zero, perp_apply_one, partialX, partialY]
  have hneg : (fun y : Vec2 ↦ -u y 1) = -(fun y : Vec2 ↦ u y 1) := rfl
  rw [hneg, fderiv_neg, neg_apply]
  ring

/-- Product rule for `partialX` on differentiable scalar functions. -/
theorem partialX_mul {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialX (fun y ↦ f y * g y) x = f x * partialX g x + g x * partialX f x := by
  simp only [partialX]
  change fderiv ℝ (f * g) x basisX = _
  rw [fderiv_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- Product rule for `partialY` on differentiable scalar functions. -/
theorem partialY_mul {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialY (fun y ↦ f y * g y) x = f x * partialY g x + g x * partialY f x := by
  simp only [partialY]
  change fderiv ℝ (f * g) x basisY = _
  rw [fderiv_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- Additivity of `partialX`. -/
theorem partialX_add {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialX (fun y ↦ f y + g y) x = partialX f x + partialX g x := by
  change fderiv ℝ (f + g) x basisX = _
  rw [fderiv_add hf hg, add_apply]; rfl

/-- Additivity of `partialY`. -/
theorem partialY_add {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialY (fun y ↦ f y + g y) x = partialY f x + partialY g x := by
  change fderiv ℝ (f + g) x basisY = _
  rw [fderiv_add hf hg, add_apply]; rfl

/-- Subtraction rule for `partialX`. -/
theorem partialX_sub {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialX (fun y ↦ f y - g y) x = partialX f x - partialX g x := by
  change fderiv ℝ (f - g) x basisX = _
  rw [fderiv_sub hf hg, sub_apply]; rfl

/-- Subtraction rule for `partialY`. -/
theorem partialY_sub {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialY (fun y ↦ f y - g y) x = partialY f x - partialY g x := by
  change fderiv ℝ (f - g) x basisY = _
  rw [fderiv_sub hf hg, sub_apply]; rfl

/-- Negation rule for `partialX`. -/
theorem partialX_neg {f : Vec2 → ℝ} {x : Vec2} :
    partialX (fun y ↦ -f y) x = -partialX f x := by
  change fderiv ℝ (-f) x basisX = _
  rw [fderiv_neg, neg_apply]; rfl

/-- Negation rule for `partialY`. -/
theorem partialY_neg {f : Vec2 → ℝ} {x : Vec2} :
    partialY (fun y ↦ -f y) x = -partialY f x := by
  change fderiv ℝ (-f) x basisY = _
  rw [fderiv_neg, neg_apply]; rfl

/-- Constant scalar multiplication rule for `partialX`. -/
theorem partialX_const_mul (c : ℝ) {f : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) :
    partialX (fun y ↦ c * f y) x = c * partialX f x := by
  change fderiv ℝ (c • f) x basisX = _
  rw [fderiv_const_smul hf, smul_apply, smul_eq_mul]; rfl

/-- Constant scalar multiplication rule for `partialY`. -/
theorem partialY_const_mul (c : ℝ) {f : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) :
    partialY (fun y ↦ c * f y) x = c * partialY f x := by
  change fderiv ℝ (c • f) x basisY = _
  rw [fderiv_const_smul hf, smul_apply, smul_eq_mul]; rfl

/-- First partial derivative `partialX f` of a `C²` function is differentiable everywhere. -/
theorem differentiableAt_partialX {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    DifferentiableAt ℝ (partialX f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply
    (differentiableAt_const basisX)

/-- Second partial derivative `partialY f` of a `C²` function is differentiable everywhere. -/
theorem differentiableAt_partialY {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    DifferentiableAt ℝ (partialY f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply
    (differentiableAt_const basisY)

/-- Product rule for the planar gradient `∇(f g) = f ∇g + g ∇f`. -/
theorem grad_mul {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun y ↦ f y * g y) x = f x • grad g x + g x • grad f x := by
  ext i; fin_cases i
  · simp [grad, partialX_mul hf hg]
  · simp [grad, partialY_mul hf hg]

/-- Product rule for planar divergence: `∇ · (η u) = η (∇ · u) + (u · ∇)η`. -/
theorem div2_smul_eq {η : Vec2 → ℝ} {u : Vec2 → Vec2} {x : Vec2}
    (hη : DifferentiableAt ℝ η x) (hu : DifferentiableAt ℝ u x) :
    div2 (fun y ↦ η y • u y) x = η x * div2 u x + advect u η x := by
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  simp only [div2, advect, PiLp.smul_apply, smul_eq_mul, partialX_mul hη hu0, partialY_mul hη hu1]
  ring

/-- Schwarz symmetry of mixed second partial derivatives `∂₁(∂₂ f)(x) = ∂₂(∂₁ f)(x)` for `C²`
functions on `Vec2`. -/
theorem partialX_partialY_eq {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    partialX (partialY f) x = partialY (partialX f) x := by
  have hsymm := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hpx_fn : partialX f = fun y ↦ fderiv ℝ f y basisX := funext fun y ↦ partialX_def f y
  have hpy_fn : partialY f = fun y ↦ fderiv ℝ f y basisY := funext fun y ↦ partialY_def f y
  have h1 : partialX (partialY f) x = fderiv ℝ (fderiv ℝ f) x basisX basisY := by
    rw [partialX_def, hpy_fn]
    have hclm := congrArg (· basisX) (fderiv_clm_apply hdf (differentiableAt_const basisY))
    simpa [fderiv_const_apply] using hclm
  have h2 : partialY (partialX f) x = fderiv ℝ (fderiv ℝ f) x basisY basisX := by
    rw [partialY_def, hpx_fn]
    have hclm := congrArg (· basisY) (fderiv_clm_apply hdf (differentiableAt_const basisX))
    simpa [fderiv_const_apply] using hclm
  rw [h1, h2]
  exact hsymm.eq basisX basisY

/-- Curl of a gradient vanishes identically for `C²` functions: `∇⊥ · (∇f) = 0`. -/
@[simp] theorem curl2_grad_eq_zero {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    curl2 (grad f) x = 0 := by
  simp only [curl2, grad_apply_zero, grad_apply_one, partialX_partialY_eq hf x, sub_self]

/-- Divergence of a skew-gradient vanishes identically for `C²` functions: `∇ · (∇⊥ f) = 0`. -/
@[simp] theorem div2_gradPerp_eq_zero {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    div2 (gradPerp f) x = 0 := by
  have hgp : gradPerp f = fun y ↦ perp (grad f y) :=
    funext fun y ↦ gradPerp_eq_perp_grad f y
  rw [hgp, div2_perp_eq_neg_curl2, curl2_grad_eq_zero hf x, neg_zero]

/-- Curl of `f ∇g` equals `⟪∇⊥ f, ∇g⟫` for `C²` functions (`arXiv:2501.19171v1`, eq. 652). -/
theorem curl2_smul_grad_eq {f g : Vec2 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (x : Vec2) :
    curl2 (fun y ↦ f y • grad g y) x = ⟪gradPerp f x, grad g x⟫_ℝ := by
  have hfx : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
  have hgx : DifferentiableAt ℝ (partialX g) x := differentiableAt_partialX hg x
  have hgy : DifferentiableAt ℝ (partialY g) x := differentiableAt_partialY hg x
  simp only [curl2, PiLp.smul_apply, grad_apply_zero, grad_apply_one, smul_eq_mul,
    partialX_mul hfx hgy, partialY_mul hfx hgx, partialX_partialY_eq hg x,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    gradPerp_apply_zero, gradPerp_apply_one]
  ring

/-- Divergence of `f ∇⊥ g` equals `⟪∇f, ∇⊥ g⟫` for `C²` functions (`arXiv:2501.19171v1`,
Proposition 2.1). -/
theorem div2_smul_gradPerp_eq {f g : Vec2 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (x : Vec2) :
    div2 (fun y ↦ f y • gradPerp g y) x = ⟪grad f x, gradPerp g x⟫_ℝ := by
  have hfx : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
  have hgx : DifferentiableAt ℝ (partialX g) x := differentiableAt_partialX hg x
  have hgy : DifferentiableAt ℝ (partialY g) x := differentiableAt_partialY hg x
  have hneggy : DifferentiableAt ℝ (fun y ↦ -partialY g y) x := hgy.neg
  have hneg : partialX (fun y ↦ -partialY g y) x = -partialX (partialY g) x := partialX_neg
  simp only [div2, PiLp.smul_apply, gradPerp_apply_zero, gradPerp_apply_one, smul_eq_mul,
    partialX_mul hfx hneggy, partialY_mul hfx hgx, hneg, partialX_partialY_eq hg x,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    grad_apply_zero, grad_apply_one]
  ring

/-- Two equivalent Cartesian forms of the Lie derivative `ℒ_u R` of a `1`-form `R = R · dx` along
`u = u · ∇` (`arXiv:2501.19171v1`, eq. 375):
`u · ∇R + R_j ∇u^j = (∇⊥ · R) u⊥ + ∇(u · R)`. -/
theorem lieDeriv_oneForm_vec_eq_curl2_perp_add_grad_inner {u R : Vec2 → Vec2} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (hR : DifferentiableAt ℝ R x) :
    vecAdvect u R x +
        (R x 0 • grad (fun y ↦ u y 0) x + R x 1 • grad (fun y ↦ u y 1) x) =
      curl2 R x • perp (u x) + grad (fun y ↦ ⟪u y, R y⟫_ℝ) x := by
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hR0 : DifferentiableAt ℝ (fun y ↦ R y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hR
  have hR1 : DifferentiableAt ℝ (fun y ↦ R y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hR
  have hinner : (fun y ↦ ⟪u y, R y⟫_ℝ) =
      fun y ↦ u y 0 * R y 0 + u y 1 * R y 1 := by
    ext y; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hpx : partialX (fun y ↦ ⟪u y, R y⟫_ℝ) x =
      u x 0 * partialX (fun y ↦ R y 0) x + R x 0 * partialX (fun y ↦ u y 0) x +
      u x 1 * partialX (fun y ↦ R y 1) x + R x 1 * partialX (fun y ↦ u y 1) x := by
    have h1 := (congrArg (fun g ↦ partialX g x) hinner).trans
      (partialX_add (hu0.mul hR0) (hu1.mul hR1))
    rw [h1, partialX_mul hu0 hR0, partialX_mul hu1 hR1]
    ring
  have hpy : partialY (fun y ↦ ⟪u y, R y⟫_ℝ) x =
      u x 0 * partialY (fun y ↦ R y 0) x + R x 0 * partialY (fun y ↦ u y 0) x +
      u x 1 * partialY (fun y ↦ R y 1) x + R x 1 * partialY (fun y ↦ u y 1) x := by
    have h1 := (congrArg (fun g ↦ partialY g x) hinner).trans
      (partialY_add (hu0.mul hR0) (hu1.mul hR1))
    rw [h1, partialY_mul hu0 hR0, partialY_mul hu1 hR1]
    ring
  ext i; fin_cases i
  · simp [vecAdvect, advect, grad, curl2, perp, hpx]
    ring
  · simp [vecAdvect, advect, grad, curl2, perp, hpy]
    ring

/-- Magnetic tension decomposition (`arXiv:2501.19171v1`, eqs. 394 & 454):
`B · ∇B = (∇⊥ · B) B⊥ + ∇(|B|² / 2)`. -/
theorem vecAdvect_self_eq_curl2_perp_add_half_grad_normSq {B : Vec2 → Vec2} {x : Vec2}
    (hB : DifferentiableAt ℝ B x) :
    vecAdvect B B x =
      curl2 B x • perp (B x) + grad (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x := by
  have h := lieDeriv_oneForm_vec_eq_curl2_perp_add_grad_inner hB hB
  have hnorm : (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ⟪B y, B y⟫_ℝ := by
    ext y; rw [real_inner_self_eq_norm_sq]
  have hB0 : DifferentiableAt ℝ (fun y ↦ B y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
  have hB1 : DifferentiableAt ℝ (fun y ↦ B y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
  have hgrad_half : grad (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x =
      grad (fun y ↦ ⟪B y, B y⟫_ℝ) x -
        (B x 0 • grad (fun y ↦ B y 0) x + B x 1 • grad (fun y ↦ B y 1) x) := by
    have hinner_pt : ∀ y, ⟪B y, B y⟫_ℝ = B y 0 * B y 0 + B y 1 * B y 1 := fun y ↦ by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    have hdsum : DifferentiableAt ℝ (fun y ↦ B y 0 * B y 0 + B y 1 * B y 1) x :=
      (hB0.mul hB0).add (hB1.mul hB1)
    rw [hnorm]
    simp only [hinner_pt]
    ext i; fin_cases i
    · have hpx : partialX (fun y ↦ (1 / 2 : ℝ) * (B y 0 * B y 0 + B y 1 * B y 1)) x =
          (1 / 2 : ℝ) * (partialX (fun y ↦ B y 0 * B y 0) x + partialX (fun y ↦ B y 1 * B y 1) x) :=
        (partialX_const_mul (1 / 2 : ℝ) hdsum).trans
          (congrArg ((1 / 2 : ℝ) * ·) (partialX_add (hB0.mul hB0) (hB1.mul hB1)))
      have hrhsX : partialX (fun y ↦ B y 0 * B y 0 + B y 1 * B y 1) x =
          partialX (fun y ↦ B y 0 * B y 0) x + partialX (fun y ↦ B y 1 * B y 1) x :=
        partialX_add (hB0.mul hB0) (hB1.mul hB1)
      simp only [Fin.zero_eta, grad, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul]
      rw [hpx, hrhsX, partialX_mul hB0 hB0, partialX_mul hB1 hB1]
      ring
    · have hpy : partialY (fun y ↦ (1 / 2 : ℝ) * (B y 0 * B y 0 + B y 1 * B y 1)) x =
          (1 / 2 : ℝ) * (partialY (fun y ↦ B y 0 * B y 0) x + partialY (fun y ↦ B y 1 * B y 1) x) :=
        (partialY_const_mul (1 / 2 : ℝ) hdsum).trans
          (congrArg ((1 / 2 : ℝ) * ·) (partialY_add (hB0.mul hB0) (hB1.mul hB1)))
      have hrhsY : partialY (fun y ↦ B y 0 * B y 0 + B y 1 * B y 1) x =
          partialY (fun y ↦ B y 0 * B y 0) x + partialY (fun y ↦ B y 1 * B y 1) x :=
        partialY_add (hB0.mul hB0) (hB1.mul hB1)
      simp only [Fin.mk_one, grad, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      rw [hpy, hrhsY, partialY_mul hB0 hB0, partialY_mul hB1 hB1]
      ring
  rw [hgrad_half, ← add_sub_assoc]
  exact eq_sub_of_add_eq h

/-- Coriolis vector potential `R(x) = (f / 2) x⊥` satisfies `∇⊥ · R = f`
(`arXiv:2501.19171v1`, eq. 382). -/
theorem curl2_coriolisPotential_eq (f : ℝ) (x : Vec2) :
    curl2 (fun y : Vec2 ↦ ((1 / 2 : ℝ) * f) • perp y) x = f := by
  have hp1 : DifferentiableAt ℝ (fun y : Vec2 ↦ -y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.neg
  have hp0 : DifferentiableAt ℝ (fun y : Vec2 ↦ y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt
  have h0 : partialY (fun y : Vec2 ↦ ((1 / 2 : ℝ) * f) * (-y 1)) x = -((1 / 2 : ℝ) * f) := by
    have hstep := (partialY_const_mul ((1 / 2 : ℝ) * f) hp1).trans
      (congrArg (((1 / 2 : ℝ) * f) * ·) partialY_neg)
    have hy : partialY (fun y : Vec2 ↦ y 1) x = 1 := by
      change fderiv ℝ (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ) x basisY = 1
      rw [ContinuousLinearMap.fderiv]
      simp
    rw [hstep, hy]; ring
  have h1 : partialX (fun y : Vec2 ↦ ((1 / 2 : ℝ) * f) * y 0) x = (1 / 2 : ℝ) * f := by
    have hstep := partialX_const_mul ((1 / 2 : ℝ) * f) hp0
    have hx : partialX (fun y : Vec2 ↦ y 0) x = 1 := by
      change fderiv ℝ (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ) x basisX = 1
      rw [ContinuousLinearMap.fderiv]
      simp
    rw [hstep, hx]; ring
  simp only [curl2, PiLp.smul_apply, perp_apply_zero, perp_apply_one, smul_eq_mul]
  rw [h0, h1]
  ring

/-- Scalar curl of the nonlinear advection term `u · ∇u` on `Vec2`:
`∇⊥ · (u · ∇u) = (u · ∇)(∇⊥ · u) + (∇ · u)(∇⊥ · u)`. -/
theorem curl2_vecAdvect {u : Vec2 → Vec2} (hu : ContDiff ℝ 2 u) (x : Vec2) :
    curl2 (vecAdvect u u) x = advect u (curl2 u) x + div2 u x * curl2 u x := by
  have hu0 : ContDiff ℝ 2 (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hu1 : ContDiff ℝ 2 (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hu0_d : DifferentiableAt ℝ (fun y ↦ u y 0) x := hu0.differentiable (by norm_num) x
  have hu1_d : DifferentiableAt ℝ (fun y ↦ u y 1) x := hu1.differentiable (by norm_num) x
  have hx0 : DifferentiableAt ℝ (partialX (fun y ↦ u y 0)) x := differentiableAt_partialX hu0 x
  have hy0 : DifferentiableAt ℝ (partialY (fun y ↦ u y 0)) x := differentiableAt_partialY hu0 x
  have hx1 : DifferentiableAt ℝ (partialX (fun y ↦ u y 1)) x := differentiableAt_partialX hu1 x
  have hy1 : DifferentiableAt ℝ (partialY (fun y ↦ u y 1)) x := differentiableAt_partialY hu1 x
  have hp1 : partialX (fun y ↦ advect u (fun z ↦ u z 1) y) x =
      u x 0 * partialX (partialX (fun y ↦ u y 1)) x +
        partialX (fun y ↦ u y 1) x * partialX (fun y ↦ u y 0) x +
      u x 1 * partialX (partialY (fun y ↦ u y 1)) x +
        partialY (fun y ↦ u y 1) x * partialX (fun y ↦ u y 1) x := by
    have hstep := partialX_add (hu0_d.mul hx1) (hu1_d.mul hy1)
    dsimp only [advect]
    exact hstep.trans (by linear_combination partialX_mul hu0_d hx1 + partialX_mul hu1_d hy1)
  have hp0 : partialY (fun y ↦ advect u (fun z ↦ u z 0) y) x =
      u x 0 * partialY (partialX (fun y ↦ u y 0)) x +
        partialX (fun y ↦ u y 0) x * partialY (fun y ↦ u y 0) x +
      u x 1 * partialY (partialY (fun y ↦ u y 0)) x +
        partialY (fun y ↦ u y 0) x * partialY (fun y ↦ u y 1) x := by
    have hstep := partialY_add (hu0_d.mul hx0) (hu1_d.mul hy0)
    dsimp only [advect]
    exact hstep.trans (by linear_combination partialY_mul hu0_d hx0 + partialY_mul hu1_d hy0)
  have hcurl_x : partialX (curl2 u) x =
      partialX (partialX (fun y ↦ u y 1)) x - partialX (partialY (fun y ↦ u y 0)) x :=
    partialX_sub hx1 hy0
  have hcurl_y : partialY (curl2 u) x =
      partialY (partialX (fun y ↦ u y 1)) x - partialY (partialY (fun y ↦ u y 0)) x :=
    partialY_sub hx1 hy0
  simp only [curl2, vecAdvect_apply_zero, vecAdvect_apply_one, div2]
  rw [hp1, hp0, advect, hcurl_x, hcurl_y, partialX_partialY_eq hu0 x,
    partialX_partialY_eq hu1 x]
  ring

/-- Cartesian preservation of the weighted magnetic divergence `ρ = ∇ · (η B)` under RSW-MHD
advection (`arXiv:2501.19171v1`, eq. 254 & Remark 2.1): if `η_t + ∇ · (η u) = 0` and
`B_t + [u, B] = 0`, then `ρ_t + ∇ · (ρ u) = 0` where `ρ_t = ∇ · (η_t B + η B_t)`. -/
theorem div2_weighted_advection_preservation
    {η η_t : Vec2 → ℝ} {u B B_t : Vec2 → Vec2}
    (hη : ContDiff ℝ 2 η) (hη_t : ContDiff ℝ 1 η_t)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hB_t : ContDiff ℝ 1 B_t)
    (h_adv_η : ∀ y, η_t y + div2 (fun z ↦ η z • u z) y = 0)
    (h_adv_B : ∀ y, B_t y + lieBracketVec2 u B y = 0) (x : Vec2) :
    div2 (fun y ↦ η_t y • B y + η y • B_t y) x +
      div2 (fun y ↦ div2 (fun z ↦ η z • B z) y • u y) x = 0 := by
  have _ := hη_t
  have _ := hB_t
  have hη_t_eq : η_t = fun z ↦ -div2 (fun w ↦ η w • u w) z :=
    funext fun z ↦ eq_neg_of_add_eq_zero_left (h_adv_η z)
  have hB_t_eq : B_t = fun z ↦ -lieBracketVec2 u B z :=
    funext fun z ↦ eq_neg_of_add_eq_zero_left (h_adv_B z)
  have hu0 : ContDiff ℝ 2 (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hu1 : ContDiff ℝ 2 (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hB0 : ContDiff ℝ 2 (fun y ↦ B y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hB
  have hB1 : ContDiff ℝ 2 (fun y ↦ B y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hB
  have hflux : (fun y ↦ η_t y • B y + η y • B_t y) =
      fun y ↦ !₂[-advect u (fun z ↦ η z * B z 0) y - div2 u y * (η y * B y 0) +
          η y * advect B (fun z ↦ u z 0) y,
        -advect u (fun z ↦ η z * B z 1) y - div2 u y * (η y * B y 1) +
          η y * advect B (fun z ↦ u z 1) y] := by
    ext z i
    have hη_d := hη.differentiable (by norm_num) z
    have hu_d := hu.differentiable (by norm_num) z
    have hB0_d := hB0.differentiable (by norm_num) z
    have hB1_d := hB1.differentiable (by norm_num) z
    have hdiv := div2_smul_eq hη_d hu_d
    rw [hη_t_eq, hB_t_eq]
    dsimp only
    rw [hdiv]
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply,
        lieBracketVec2, vecAdvect_apply_zero, advect, smul_eq_mul, Matrix.cons_val_zero,
        partialX_mul hη_d hB0_d, partialY_mul hη_d hB0_d]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply,
        lieBracketVec2, vecAdvect_apply_one, advect, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, partialX_mul hη_d hB1_d, partialY_mul hη_d hB1_d]
      ring
  have hρ : (fun y ↦ div2 (fun z ↦ η z • B z) y) =
      fun y ↦ partialX (fun z ↦ η z * B z 0) y + partialY (fun z ↦ η z * B z 1) y := by
    ext y; simp [div2]
  have hηB0 : ContDiff ℝ 2 (fun y ↦ η y * B y 0) := hη.mul hB0
  have hηB1 : ContDiff ℝ 2 (fun y ↦ η y * B y 1) := hη.mul hB1
  have hη_d := hη.differentiable (by norm_num) x
  have hu0_d := hu0.differentiable (by norm_num) x
  have hu1_d := hu1.differentiable (by norm_num) x
  have hB0_d := hB0.differentiable (by norm_num) x
  have hB1_d := hB1.differentiable (by norm_num) x
  have hx_ηB0 : DifferentiableAt ℝ (partialX (fun z ↦ η z * B z 0)) x :=
    differentiableAt_partialX hηB0 x
  have hy_ηB0 : DifferentiableAt ℝ (partialY (fun z ↦ η z * B z 0)) x :=
    differentiableAt_partialY hηB0 x
  have hx_ηB1 : DifferentiableAt ℝ (partialX (fun z ↦ η z * B z 1)) x :=
    differentiableAt_partialX hηB1 x
  have hy_ηB1 : DifferentiableAt ℝ (partialY (fun z ↦ η z * B z 1)) x :=
    differentiableAt_partialY hηB1 x
  have hx_u0 : DifferentiableAt ℝ (partialX (fun z ↦ u z 0)) x := differentiableAt_partialX hu0 x
  have hy_u0 : DifferentiableAt ℝ (partialY (fun z ↦ u z 0)) x := differentiableAt_partialY hu0 x
  have hx_u1 : DifferentiableAt ℝ (partialX (fun z ↦ u z 1)) x := differentiableAt_partialX hu1 x
  have hy_u1 : DifferentiableAt ℝ (partialY (fun z ↦ u z 1)) x := differentiableAt_partialY hu1 x
  have hdiv_u_d : DifferentiableAt ℝ (div2 u) x := hx_u0.add hy_u1
  have hρ_d : DifferentiableAt ℝ (fun y ↦ div2 (fun z ↦ η z • B z) y) x := by
    rw [hρ]; exact hx_ηB0.add hy_ηB1
  rw [div2_smul_eq hρ_d (hu.differentiable (by norm_num) x), hflux]
  have hf0_1 : DifferentiableAt ℝ (fun y ↦ -advect u (fun z ↦ η z * B z 0) y) x :=
    ((hu0_d.mul hx_ηB0).add (hu1_d.mul hy_ηB0)).neg
  have hf0_2 : DifferentiableAt ℝ (fun y ↦ div2 u y * (η y * B y 0)) x :=
    hdiv_u_d.mul (hη_d.mul hB0_d)
  have hf0_3 : DifferentiableAt ℝ (fun y ↦ η y * advect B (fun z ↦ u z 0) y) x :=
    hη_d.mul ((hB0_d.mul hx_u0).add (hB1_d.mul hy_u0))
  have hf1_1 : DifferentiableAt ℝ (fun y ↦ -advect u (fun z ↦ η z * B z 1) y) x :=
    ((hu0_d.mul hx_ηB1).add (hu1_d.mul hy_ηB1)).neg
  have hf1_2 : DifferentiableAt ℝ (fun y ↦ div2 u y * (η y * B y 1)) x :=
    hdiv_u_d.mul (hη_d.mul hB1_d)
  have hf1_3 : DifferentiableAt ℝ (fun y ↦ η y * advect B (fun z ↦ u z 1) y) x :=
    hη_d.mul ((hB0_d.mul hx_u1).add (hB1_d.mul hy_u1))
  have hpX0 : partialX (fun y ↦ -advect u (fun z ↦ η z * B z 0) y - div2 u y * (η y * B y 0) +
      η y * advect B (fun z ↦ u z 0) y) x =
      -(u x 0 * partialX (partialX (fun z ↦ η z * B z 0)) x +
        partialX (fun z ↦ η z * B z 0) x * partialX (fun z ↦ u z 0) x +
        u x 1 * partialX (partialY (fun z ↦ η z * B z 0)) x +
        partialY (fun z ↦ η z * B z 0) x * partialX (fun z ↦ u z 1) x) -
      ((partialX (partialX (fun z ↦ u z 0)) x + partialX (partialY (fun z ↦ u z 1)) x) *
          (η x * B x 0) +
        div2 u x * partialX (fun z ↦ η z * B z 0) x) +
      (η x * (B x 0 * partialX (partialX (fun z ↦ u z 0)) x +
          partialX (fun z ↦ u z 0) x * partialX (fun z ↦ B z 0) x +
          B x 1 * partialX (partialY (fun z ↦ u z 0)) x +
          partialY (fun z ↦ u z 0) x * partialX (fun z ↦ B z 1) x) +
        advect B (fun z ↦ u z 0) x * partialX η x) := by
    have s0 := (partialX_add (hf0_1.sub hf0_2) hf0_3).trans
      (congrArg (· + _) (partialX_sub hf0_1 hf0_2))
    have s1 := partialX_neg.trans (congrArg Neg.neg
      ((partialX_add (hu0_d.mul hx_ηB0) (hu1_d.mul hy_ηB0)).trans
        (congrArg₂ (· + ·) (partialX_mul hu0_d hx_ηB0) (partialX_mul hu1_d hy_ηB0))))
    have s2 := (partialX_mul hdiv_u_d (hη_d.mul hB0_d)).trans
      (congrArg (fun t ↦ div2 u x * partialX (fun z ↦ η z * B z 0) x +
        (η x * B x 0) * t) (partialX_add hx_u0 hy_u1))
    have s3 := (partialX_mul hη_d ((hB0_d.mul hx_u0).add (hB1_d.mul hy_u0))).trans
      (congrArg (fun t ↦ η x * t + advect B (fun z ↦ u z 0) x * partialX η x)
        ((partialX_add (hB0_d.mul hx_u0) (hB1_d.mul hy_u0)).trans
          (congrArg₂ (· + ·) (partialX_mul hB0_d hx_u0) (partialX_mul hB1_d hy_u0))))
    refine s0.trans ?_
    simp only [advect_def] at s3 ⊢
    linear_combination s1 - s2 + s3
  have hpY1 : partialY (fun y ↦ -advect u (fun z ↦ η z * B z 1) y - div2 u y * (η y * B y 1) +
      η y * advect B (fun z ↦ u z 1) y) x =
      -(u x 0 * partialY (partialX (fun z ↦ η z * B z 1)) x +
        partialX (fun z ↦ η z * B z 1) x * partialY (fun z ↦ u z 0) x +
        u x 1 * partialY (partialY (fun z ↦ η z * B z 1)) x +
        partialY (fun z ↦ η z * B z 1) x * partialY (fun z ↦ u z 1) x) -
      ((partialY (partialX (fun z ↦ u z 0)) x + partialY (partialY (fun z ↦ u z 1)) x) *
          (η x * B x 1) +
        div2 u x * partialY (fun z ↦ η z * B z 1) x) +
      (η x * (B x 0 * partialY (partialX (fun z ↦ u z 1)) x +
          partialX (fun z ↦ u z 1) x * partialY (fun z ↦ B z 0) x +
          B x 1 * partialY (partialY (fun z ↦ u z 1)) x +
          partialY (fun z ↦ u z 1) x * partialY (fun z ↦ B z 1) x) +
        advect B (fun z ↦ u z 1) x * partialY η x) := by
    have s0 := (partialY_add (hf1_1.sub hf1_2) hf1_3).trans
      (congrArg (· + _) (partialY_sub hf1_1 hf1_2))
    have s1 := partialY_neg.trans (congrArg Neg.neg
      ((partialY_add (hu0_d.mul hx_ηB1) (hu1_d.mul hy_ηB1)).trans
        (congrArg₂ (· + ·) (partialY_mul hu0_d hx_ηB1) (partialY_mul hu1_d hy_ηB1))))
    have s2 := (partialY_mul hdiv_u_d (hη_d.mul hB1_d)).trans
      (congrArg (fun t ↦ div2 u x * partialY (fun z ↦ η z * B z 1) x +
        (η x * B x 1) * t) (partialY_add hx_u0 hy_u1))
    have s3 := (partialY_mul hη_d ((hB0_d.mul hx_u1).add (hB1_d.mul hy_u1))).trans
      (congrArg (fun t ↦ η x * t + advect B (fun z ↦ u z 1) x * partialY η x)
        ((partialY_add (hB0_d.mul hx_u1) (hB1_d.mul hy_u1)).trans
          (congrArg₂ (· + ·) (partialY_mul hB0_d hx_u1) (partialY_mul hB1_d hy_u1))))
    refine s0.trans ?_
    simp only [advect_def] at s3 ⊢
    linear_combination s1 - s2 + s3
  have hρX : partialX (fun y ↦ div2 (fun z ↦ η z • B z) y) x =
      partialX (partialX (fun z ↦ η z * B z 0)) x +
        partialX (partialY (fun z ↦ η z * B z 1)) x :=
    (congrArg (fun g ↦ partialX g x) hρ).trans (partialX_add hx_ηB0 hy_ηB1)
  have hρY : partialY (fun y ↦ div2 (fun z ↦ η z • B z) y) x =
      partialY (partialX (fun z ↦ η z * B z 0)) x +
        partialY (partialY (fun z ↦ η z * B z 1)) x :=
    (congrArg (fun g ↦ partialY g x) hρ).trans (partialY_add hx_ηB0 hy_ηB1)
  dsimp only [div2, advect, Matrix.cons_val_zero, Matrix.cons_val_one] at hpX0 hpY1 hρX hρY ⊢
  rw [hpX0, hpY1, hρX, hρY,
    partialX_partialY_eq hηB0 x, partialX_partialY_eq hηB1 x,
    partialX_partialY_eq hu0 x, partialX_partialY_eq hu1 x]
  simp only [PiLp.smul_apply, smul_eq_mul, partialX_mul hη_d hB0_d, partialY_mul hη_d hB0_d,
    partialX_mul hη_d hB1_d, partialY_mul hη_d hB1_d]
  ring

end Euclidean2D

end Papers.arxiv_2501_19171
