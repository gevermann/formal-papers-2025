module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, D. A. Kaltsas, P. J. Morrison,
   E. Tassi, G. N. Throumoulopoulos, "Hamiltonian formulation of the quasineutral Vlasov-Poisson
   system", arXiv:2506.21415 (v2), https://arxiv.org/abs/2506.21415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21415.PoissonDiracFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Centered-Bracket and QNVP Jacobi Identities

This module completes Proposition 1 (`PD_proposition`, `manuscript.tex:238, 330, 399-403`) of
`arXiv:2506.21415v2`, under standard Lean axioms:

1. **Directional derivatives along constant-density variations** (`manuscript.tex:238`):
   `dCenteredPullbackCovec`, `isRegularCovec_dCenteredPullbackCovec`, and
   `hasDerivAt_centeredBracketCovec_constDensity`.
2. **Jacobi identity for $\{\cdot, \cdot\}_E$ at constant density** (`manuscript.tex:238`):
   `centeredBracketCovec_constDensity_jacobi` and `centeredBracketCovec_eq_of_divFree`.
3. **Jacobi identity for $\{\cdot, \cdot\}_\Sigma$ (Proposition 1 Part B)**
   (`manuscript.tex:330, 400`): `hasDerivAt_qnvpBracketCovec` and `qnvpBracketCovec_jacobi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

private lemma integral_phase_const_mul (c : ℝ) (f : PhaseFn) :
    (∫ z, ∫ η, c * f z η ∂volume ∂torusMeasure) = c * ∫ z, ∫ η, f z η ∂volume ∂torusMeasure := by
  simp_rw [integral_const_mul]

private lemma isSchwartzPhase_cmul (c : ℝ) {f : PhaseFn} (hf : IsSchwartzPhase f) :
    IsSchwartzPhase (fun z η ↦ c * f z η) :=
  (isSmoothTorus_const c).mul_isSchwartzPhase hf

/-- Directional derivative $d(m \mapsto E^*_m X)(v)$ of the pullback covector
`centeredPullbackCovec m X` along a constant-density variation $v$ with $v.1 = 0$. -/
def dCenteredPullbackCovec (m v : AmbientTriple) (X : SemidirectAlg) : SemidirectAlg :=
  let h : PhaseFn := fun w η ↦ (m.1 w)⁻¹ * X.2 w η
  let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
  let du : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • v.2.1 w
  let Y₀ : Torus2 → Vec2 := velVecMoment (velGrad h) m.2.2
  let dY : Torus2 → Vec2 := velVecMoment (velGrad h) v.2.2
  ((fun z ↦ -velMoment h v.2.2 z + ⟪du z, Y₀ z⟫_ℝ + ⟪u z, dY z⟫_ℝ,
    fun z ↦ -dY z),
   fun z ξ ↦ -⟪du z, velGrad h z (ξ - u z)⟫_ℝ)

theorem dCenteredPullbackCovec_def (m v : AmbientTriple) (X : SemidirectAlg) :
    dCenteredPullbackCovec m v X =
      let h : PhaseFn := fun w η ↦ (m.1 w)⁻¹ * X.2 w η
      let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
      let du : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • v.2.1 w
      let Y₀ : Torus2 → Vec2 := velVecMoment (velGrad h) m.2.2
      let dY : Torus2 → Vec2 := velVecMoment (velGrad h) v.2.2
      ((fun z ↦ -velMoment h v.2.2 z + ⟪du z, Y₀ z⟫_ℝ + ⟪u z, dY z⟫_ℝ,
        fun z ↦ -dY z),
       fun z ξ ↦ -⟪du z, velGrad h z (ξ - u z)⟫_ℝ) := by rfl

/-- Regularity preservation for `dCenteredPullbackCovec`. -/
theorem isRegularCovec_dCenteredPullbackCovec {m v : AmbientTriple} (hm : IsRegularAmbient m)
    (hne : ∀ z, m.1 z ≠ 0) (hv : IsRegularAmbient v) {X : SemidirectAlg} (hX : IsRegularCovec X) :
    IsRegularCovec (dCenteredPullbackCovec m v X) := by
  rw [isRegularAmbient_iff] at hm hv; rw [isRegularCovec_iff] at hX ⊢
  let h : PhaseFn := fun w η ↦ (m.1 w)⁻¹ * X.2 w η
  let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
  let du : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • v.2.1 w
  have hh : IsPolyGrowthPhase h := (hm.1.inv hne).isPolyGrowthPhase_spatial.mul hX.2.2
  have hu : IsSmoothTorusVec u := IsSmoothTorusVec.smul_fun (hm.1.inv hne) hm.2.1
  have hdu : IsSmoothTorusVec du := IsSmoothTorusVec.smul_fun (hm.1.inv hne) hv.2.1
  rw [dCenteredPullbackCovec_def]
  refine ⟨((hh.isSmoothTorus_velMoment hv.2.2).neg_fun.add_fun
      (hdu.inner_fun (isSmoothTorusVec_velGradMoment hh hm.2.2))).add_fun
      (hu.inner_fun (isSmoothTorusVec_velGradMoment hh hv.2.2)),
    (isSmoothTorusVec_velGradMoment hh hv.2.2).neg, ?_⟩
  dsimp only
  rw [show (fun z ξ ↦ -⟪du z, velGrad h z (ξ - u z)⟫_ℝ) =
      velShift u (fun w η ↦ -⟪du w, velGrad h w η⟫_ℝ) from
    funext₂ fun z ξ ↦ by simp only [velShift_apply]]
  exact (isPolyGrowthPhase_inner_velGrad hdu hh).neg.velShift hu

/-- Symmetry of the second-variation bilinear form
$(v_1, v_2) \mapsto \langle dE^{-1}_m(v_1), d(E^*_m X)(v_2) \rangle$ for $v_1.1 = v_2.1 = 0$. -/
private lemma sStarPairing_dMomentTransformInv_dCenteredPullbackCovec_symm
    {m v₁ v₂ : AmbientTriple} (hm : IsRegularAmbient m) (hne : ∀ z, m.1 z ≠ 0)
    (hv₁ : IsRegularAmbient v₁) (hv₂ : IsRegularAmbient v₂)
    (hv₁1 : v₁.1 = 0) (hv₂1 : v₂.1 = 0) {X : SemidirectAlg} (hX : IsRegularCovec X) :
    sStarPairing (dMomentTransformInv m v₁) (dCenteredPullbackCovec m v₂ X) =
      sStarPairing (dMomentTransformInv m v₂) (dCenteredPullbackCovec m v₁ X) := by
  have hm' := (isRegularAmbient_iff m).mp hm; have hX' := (isRegularCovec_iff X).mp hX
  let h : PhaseFn := fun y η ↦ (m.1 y)⁻¹ * X.2 y η
  let u : Torus2 → Vec2 := fun y ↦ (m.1 y)⁻¹ • m.2.1 y
  have hh : IsPolyGrowthPhase h := (hm'.1.inv hne).isPolyGrowthPhase_spatial.mul hX'.2.2
  have hexpand : ∀ {w₁ w₂ : AmbientTriple}, IsRegularAmbient w₁ → IsRegularAmbient w₂ →
      w₁.1 = 0 →
      sStarPairing (dMomentTransformInv m w₁) (dCenteredPullbackCovec m w₂ X) =
        -(∫ z, ∫ η, ⟪w₁.2.1 z, velGrad h z η⟫_ℝ * w₂.2.2 z η ∂volume ∂torusMeasure) -
        (∫ z, ∫ η, ⟪w₂.2.1 z, velGrad h z η⟫_ℝ * w₁.2.2 z η ∂volume ∂torusMeasure) -
        ∫ z, ∫ η, ⟪(m.1 z)⁻¹ • w₁.2.1 z,
          velGrad (fun y ξ ↦ ⟪w₂.2.1 y, velGrad h y ξ⟫_ℝ) z η⟫_ℝ * m.2.2 z η
          ∂volume ∂torusMeasure := by
    intro w₁ w₂ hw₁ hw₂ hw₁1
    have hw₁' := (isRegularAmbient_iff w₁).mp hw₁; have hw₂' := (isRegularAmbient_iff w₂).mp hw₂
    let Q₂ : PhaseFn := fun y η ↦ ⟪w₂.2.1 y, velGrad h y η⟫_ℝ
    have hdu₁ := IsSmoothTorusVec.smul_fun (hm'.1.inv hne) hw₁'.2.1
    have hQ₂ : IsPolyGrowthPhase Q₂ := isPolyGrowthPhase_inner_velGrad hw₂'.2.1 hh
    have hD₁ϱ : IsSchwartzPhase (fun y η ↦ -⟪(m.1 y)⁻¹ • w₁.2.1 y, velGrad m.2.2 y η⟫_ℝ) :=
      (isSchwartzPhase_inner_velGrad hdu₁ hm'.2.2).neg
    have hvec : (∫ z, ⟪-velVecMoment (velGrad h) w₂.2.2 z, w₁.2.1 z⟫_ℝ ∂torusMeasure) =
        -(∫ z, ∫ η, ⟪w₁.2.1 z, velGrad h z η⟫_ℝ * w₂.2.2 z η ∂volume ∂torusMeasure) := by
      rw [show (fun z ↦ ⟪-velVecMoment (velGrad h) w₂.2.2 z, w₁.2.1 z⟫_ℝ) =
          fun z ↦ -(∫ η, ⟪w₁.2.1 z, velGrad h z η⟫_ℝ * w₂.2.2 z η) from funext fun z ↦ by
        rw [show (fun η ↦ ⟪w₁.2.1 z, velGrad h z η⟫_ℝ * w₂.2.2 z η) =
            fun η ↦ w₁.2.1 z 0 * (velPartial 0 h z η * w₂.2.2 z η) +
              w₁.2.1 z 1 * (velPartial 1 h z η * w₂.2.2 z η) from
          funext fun η ↦ by simp only [inner_vec2_eq, velGrad_apply]; ring,
          integral_add
            (((hh.velPartial 0).mul_isSchwartzPhase hw₂'.2.2).integrable_vel z |>.const_mul _)
            (((hh.velPartial 1).mul_isSchwartzPhase hw₂'.2.2).integrable_vel z |>.const_mul _),
          integral_const_mul, integral_const_mul, inner_neg_left]
        simp only [inner_vec2_eq, velVecMoment_apply, velGrad_apply]; ring, integral_neg]
    have hkin : (∫ z, ∫ ξ, (-⟪(m.1 z)⁻¹ • w₂.2.1 z, velGrad h z (ξ - u z)⟫_ℝ) *
          (m.1 z * (w₁.2.2 z (ξ - u z) -
            ⟪(m.1 z)⁻¹ • w₁.2.1 z, velGrad m.2.2 z (ξ - u z)⟫_ℝ)) ∂volume ∂torusMeasure) =
        -(∫ z, ∫ η, Q₂ z η * w₁.2.2 z η ∂volume ∂torusMeasure) -
        ∫ z, ∫ η, ⟪(m.1 z)⁻¹ • w₁.2.1 z, velGrad Q₂ z η⟫_ℝ * m.2.2 z η ∂volume ∂torusMeasure := by
      have h1 : (∫ z, ∫ ξ, (-⟪(m.1 z)⁻¹ • w₂.2.1 z, velGrad h z (ξ - u z)⟫_ℝ) *
            (m.1 z * (w₁.2.2 z (ξ - u z) -
              ⟪(m.1 z)⁻¹ • w₁.2.1 z, velGrad m.2.2 z (ξ - u z)⟫_ℝ)) ∂volume ∂torusMeasure) =
          ∫ z, ∫ η, ((-1) * (Q₂ z η * w₁.2.2 z η) +
            (-1) * (Q₂ z η * (-⟪(m.1 z)⁻¹ • w₁.2.1 z, velGrad m.2.2 z η⟫_ℝ)))
            ∂volume ∂torusMeasure :=
        integral_phase_velShift u fun z ξ ↦ by
          simp only [velShift_apply, Q₂, inner_smul_left, RCLike.conj_to_real]
          field_simp [hne z]; ring
      rw [h1, integral_phase_add (isSchwartzPhase_cmul (-1) (hQ₂.mul_isSchwartzPhase hw₁'.2.2))
          (isSchwartzPhase_cmul (-1) (hQ₂.mul_isSchwartzPhase hD₁ϱ)),
        integral_phase_const_mul, integral_phase_const_mul,
        show (∫ z, ∫ η, Q₂ z η * (-⟪(m.1 z)⁻¹ • w₁.2.1 z, velGrad m.2.2 z η⟫_ℝ)
            ∂volume ∂torusMeasure) =
          ∫ z, ∫ η, ⟪(m.1 z)⁻¹ • w₁.2.1 z, velGrad Q₂ z η⟫_ℝ * m.2.2 z η
            ∂volume ∂torusMeasure from by
          congr 1; ext z; exact (integral_velDirectionalDeriv_mul _ hQ₂ hm'.2.2 z).symm]
      ring
    rw [sStarPairing_def, dMomentTransformInv_def, dCenteredPullbackCovec_def]
    change (∫ z, _ * w₁.1 z ∂torusMeasure) +
        (∫ z, ⟪-velVecMoment (velGrad h) w₂.2.2 z, w₁.2.1 z⟫_ℝ ∂torusMeasure) +
        (∫ z, ∫ ξ, (-⟪(m.1 z)⁻¹ • w₂.2.1 z, velGrad h z (ξ - u z)⟫_ℝ) *
          (m.1 z * (w₁.2.2 z (ξ - u z) -
            ⟪(m.1 z)⁻¹ • w₁.2.1 z, velGrad m.2.2 z (ξ - u z)⟫_ℝ)) ∂volume ∂torusMeasure) = _
    rw [hw₁1, hvec, hkin]; simp only [Pi.zero_apply, mul_zero, integral_zero, zero_add]; ring
  rw [hexpand hv₁ hv₂ hv₁1, hexpand hv₂ hv₁ hv₂1]
  have hcomm : (∫ z, ∫ η, ⟪(m.1 z)⁻¹ • v₁.2.1 z,
        velGrad (fun y ξ ↦ ⟪v₂.2.1 y, velGrad h y ξ⟫_ℝ) z η⟫_ℝ * m.2.2 z η
        ∂volume ∂torusMeasure) =
      ∫ z, ∫ η, ⟪(m.1 z)⁻¹ • v₂.2.1 z,
        velGrad (fun y ξ ↦ ⟪v₁.2.1 y, velGrad h y ξ⟫_ℝ) z η⟫_ℝ * m.2.2 z η
        ∂volume ∂torusMeasure := by
    have hv₁s := (isSmoothTorusVec_iff v₁.2.1).mp ((isRegularAmbient_iff v₁).mp hv₁).2.1
    have hv₂s := (isSmoothTorusVec_iff v₂.2.1).mp ((isRegularAmbient_iff v₂).mp hv₂).2.1
    have hvp : ∀ {w : Torus2 → Vec2} (_ : ∀ i, IsSmoothTorus (fun y ↦ w y i)) (i : Fin 2)
        (z : Torus2) (η : Vec2),
        velPartial i (fun y ξ ↦ ⟪w y, velGrad h y ξ⟫_ℝ) z η =
          w z 0 * velPartial i (velPartial 0 h) z η + w z 1 * velPartial i (velPartial 1 h) z η :=
      fun {w} hw i z η ↦ by
        rw [show (fun y ξ ↦ ⟪w y, velGrad h y ξ⟫_ℝ) =
            fun y ξ ↦ w y 0 * velPartial 0 h y ξ + w y 1 * velPartial 1 h y ξ from
          funext₂ fun y ξ ↦ by simp only [inner_vec2_eq, velGrad_apply],
          velPartial_add ((hw 0).isPolyGrowthPhase_spatial.isSmoothPhase.mul
              (hh.isSmoothPhase.velPartial 0))
            ((hw 1).isPolyGrowthPhase_spatial.isSmoothPhase.mul (hh.isSmoothPhase.velPartial 1)),
          velPartial_spatial_mul, velPartial_spatial_mul]
    congr 1; ext z; congr 1; ext η
    rw [inner_vec2_eq, inner_vec2_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, velGrad_apply, hvp hv₂s, hvp hv₁s,
      velPartial_comm hh.isSmoothPhase 1 0 z η]; ring
  rw [hcomm]; ring

private lemma hasDerivAt_poly5_zero (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ c₀ + s * c₁ + s ^ 2 * c₂ + s ^ 3 * c₃ + s ^ 4 * c₄ + s ^ 5 * c₅) c₁ 0 := by
  simpa using ((((((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂)).fun_add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const c₃)).fun_add
    ((hasDerivAt_pow 4 (0 : ℝ)).mul_const c₄)).fun_add ((hasDerivAt_pow 5 (0 : ℝ)).mul_const c₅)

private lemma isSmoothFluid_add {x y : FluidAlg} (hx : IsSmoothFluid x) (hy : IsSmoothFluid y) :
    IsSmoothFluid (x + y) := by
  rw [isSmoothFluid_iff] at hx hy ⊢; exact ⟨hx.1.add hy.1, hx.2.add hy.2⟩

private lemma isSmoothFluid_smul (c : ℝ) {x : FluidAlg} (hx : IsSmoothFluid x) :
    IsSmoothFluid (c • x) := by
  rw [isSmoothFluid_iff] at hx ⊢; exact ⟨hx.1.smul c, hx.2.const_smul c⟩

private lemma isRegularCovec_fluid (x : FluidAlg) (hx : IsSmoothFluid x) :
    IsRegularCovec (x, (0 : PhaseFn)) := by
  rw [isSmoothFluid_iff] at hx
  exact (isRegularCovec_iff _).mpr ⟨hx.1, hx.2, isPolyGrowthPhase_zero⟩

private lemma fluidLieBracket_add_left (ε : ℝ) (B : Torus2 → ℝ) {x₁ x₂ y : FluidAlg}
    (hx₁ : IsSmoothFluid x₁) (hx₂ : IsSmoothFluid x₂) (hy : IsSmoothFluid y) :
    fluidLieBracket ε B (x₁ + x₂) y = fluidLieBracket ε B x₁ y + fluidLieBracket ε B x₂ y := by
  apply fluidEmbed_injective; ext z v
  rw [fluidEmbed_add, ← singleParticleBracket_fluidEmbed ε B (isSmoothFluid_add hx₁ hx₂) hy]
  dsimp only
  rw [← singleParticleBracket_fluidEmbed ε B hx₁ hy, ← singleParticleBracket_fluidEmbed ε B hx₂ hy,
    fluidEmbed_add,
    singleParticleBracket_add_left ε B hx₁.isPolyGrowthPhase_fluidEmbed.isSmoothPhase
      hx₂.isPolyGrowthPhase_fluidEmbed.isSmoothPhase]

private lemma fluidLieBracket_add_right (ε : ℝ) (B : Torus2 → ℝ) {x y₁ y₂ : FluidAlg}
    (hx : IsSmoothFluid x) (hy₁ : IsSmoothFluid y₁) (hy₂ : IsSmoothFluid y₂) :
    fluidLieBracket ε B x (y₁ + y₂) = fluidLieBracket ε B x y₁ + fluidLieBracket ε B x y₂ := by
  apply fluidEmbed_injective; ext z v
  rw [fluidEmbed_add, ← singleParticleBracket_fluidEmbed ε B hx (isSmoothFluid_add hy₁ hy₂)]
  dsimp only
  rw [← singleParticleBracket_fluidEmbed ε B hx hy₁, ← singleParticleBracket_fluidEmbed ε B hx hy₂,
    fluidEmbed_add,
    singleParticleBracket_add_right ε B _ hy₁.isPolyGrowthPhase_fluidEmbed.isSmoothPhase
      hy₂.isPolyGrowthPhase_fluidEmbed.isSmoothPhase]

private lemma fluidLieBracket_smul_left (ε : ℝ) (B : Torus2 → ℝ) (c : ℝ) {x y : FluidAlg}
    (hx : IsSmoothFluid x) (hy : IsSmoothFluid y) :
    fluidLieBracket ε B (c • x) y = c • fluidLieBracket ε B x y := by
  apply fluidEmbed_injective; ext z v
  have hfe : ∀ w : FluidAlg, fluidEmbed (c • w) = fun q η ↦ c * fluidEmbed w q η := fun w ↦ by
    ext q η; simp [fluidEmbed_apply, inner_smul_right]; ring
  rw [← singleParticleBracket_fluidEmbed ε B (isSmoothFluid_smul c hx) hy, hfe, hfe]
  dsimp only; rw [singleParticleBracket_smul_left, singleParticleBracket_fluidEmbed ε B hx hy]

private lemma fluidLieBracket_smul_right (ε : ℝ) (B : Torus2 → ℝ) (c : ℝ) {x y : FluidAlg}
    (hx : IsSmoothFluid x) (hy : IsSmoothFluid y) :
    fluidLieBracket ε B x (c • y) = c • fluidLieBracket ε B x y := by
  apply fluidEmbed_injective; ext z v
  have hfe : ∀ w : FluidAlg, fluidEmbed (c • w) = fun q η ↦ c * fluidEmbed w q η := fun w ↦ by
    ext q η; simp [fluidEmbed_apply, inner_smul_right]; ring
  rw [← singleParticleBracket_fluidEmbed ε B hx (isSmoothFluid_smul c hy), hfe, hfe]
  dsimp only; rw [singleParticleBracket_smul_right, singleParticleBracket_fluidEmbed ε B hx hy]

private lemma hasDerivAt_sStarPairing_fluid_poly (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {m₀ m₁ : AmbientTriple} (hm₀ : IsRegularAmbient m₀) (hm₁ : IsRegularAmbient m₁)
    {x₀ x₁ x₂ y₀ y₁ y₂ : FluidAlg}
    (hx₀ : IsSmoothFluid x₀) (hx₁ : IsSmoothFluid x₁) (hx₂ : IsSmoothFluid x₂)
    (hy₀ : IsSmoothFluid y₀) (hy₁ : IsSmoothFluid y₁) (hy₂ : IsSmoothFluid y₂) :
    HasDerivAt
      (fun s : ℝ ↦ sStarPairing (m₀ + s • m₁)
        (fluidLieBracket ε B (x₀ + s • x₁ + (s ^ 2) • x₂) (y₀ + s • y₁ + (s ^ 2) • y₂),
          (0 : PhaseFn)))
      (sStarPairing m₁ (fluidLieBracket ε B x₀ y₀, (0 : PhaseFn)) +
        sStarPairing m₀ (fluidLieBracket ε B x₁ y₀, (0 : PhaseFn)) +
        sStarPairing m₀ (fluidLieBracket ε B x₀ y₁, (0 : PhaseFn))) 0 := by
  let P : AmbientTriple → FluidAlg → FluidAlg → ℝ := fun m x y ↦
    sStarPairing m (fluidLieBracket ε B x y, (0 : PhaseFn))
  have hP_add : ∀ {m} (_ : IsRegularAmbient m) {a b : FluidAlg}, IsSmoothFluid a →
      IsSmoothFluid b → sStarPairing m (a + b, (0 : PhaseFn)) =
        sStarPairing m (a, (0 : PhaseFn)) + sStarPairing m (b, (0 : PhaseFn)) :=
    fun {m} hm {a b} ha hb ↦ by
      rw [show ((a + b, (0 : PhaseFn)) : SemidirectAlg) =
        (a, 0) + (b, 0) from Prod.ext rfl (by simp),
        sStarPairing_add_right hm (isRegularCovec_fluid _ ha) (isRegularCovec_fluid _ hb)]
  have hP_smul : ∀ (m : AmbientTriple) (c : ℝ) (a : FluidAlg),
      sStarPairing m (c • a, (0 : PhaseFn)) = c * sStarPairing m (a, (0 : PhaseFn)) :=
        fun m c a ↦ by
    rw [show ((c • a, (0 : PhaseFn)) : SemidirectAlg) = c • (a, 0) from Prod.ext rfl (by simp),
      sStarPairing_smul_right]
  have hQ : ∀ {m} (_ : IsRegularAmbient m) (s : ℝ),
      P m (x₀ + s • x₁ + (s ^ 2) • x₂) (y₀ + s • y₁ + (s ^ 2) • y₂) =
        P m x₀ y₀ + s * (P m x₁ y₀ + P m x₀ y₁) +
          s ^ 2 * (P m x₂ y₀ + P m x₁ y₁ + P m x₀ y₂) +
          s ^ 3 * (P m x₂ y₁ + P m x₁ y₂) + s ^ 4 * P m x₂ y₂ := fun {m} hm s ↦ by
    have hys := isSmoothFluid_add (isSmoothFluid_add hy₀ (isSmoothFluid_smul s hy₁))
      (isSmoothFluid_smul (s ^ 2) hy₂)
    have hstep : ∀ {a}, IsSmoothFluid a → P m a (y₀ + s • y₁ + (s ^ 2) • y₂) =
        P m a y₀ + s * P m a y₁ + s ^ 2 * P m a y₂ := fun ha ↦ by
      dsimp only [P]
      rw [fluidLieBracket_add_right ε B ha (isSmoothFluid_add hy₀ (isSmoothFluid_smul s hy₁))
          (isSmoothFluid_smul (s ^ 2) hy₂),
        hP_add hm (ha.fluidLieBracket ε hB (isSmoothFluid_add hy₀ (isSmoothFluid_smul s hy₁)))
          (ha.fluidLieBracket ε hB (isSmoothFluid_smul (s ^ 2) hy₂)),
        fluidLieBracket_add_right ε B ha hy₀ (isSmoothFluid_smul s hy₁),
        hP_add hm (ha.fluidLieBracket ε hB hy₀)
          (ha.fluidLieBracket ε hB (isSmoothFluid_smul s hy₁)),
        fluidLieBracket_smul_right ε B s ha hy₁, fluidLieBracket_smul_right ε B (s ^ 2) ha hy₂,
        hP_smul, hP_smul]
    dsimp only [P]
    rw [fluidLieBracket_add_left ε B (isSmoothFluid_add hx₀ (isSmoothFluid_smul s hx₁))
        (isSmoothFluid_smul (s ^ 2) hx₂) hys,
      hP_add hm ((isSmoothFluid_add hx₀ (isSmoothFluid_smul s hx₁)).fluidLieBracket ε hB hys)
        ((isSmoothFluid_smul (s ^ 2) hx₂).fluidLieBracket ε hB hys),
      fluidLieBracket_add_left ε B hx₀ (isSmoothFluid_smul s hx₁) hys,
      hP_add hm (hx₀.fluidLieBracket ε hB hys)
        ((isSmoothFluid_smul s hx₁).fluidLieBracket ε hB hys),
      fluidLieBracket_smul_left ε B s hx₁ hys, fluidLieBracket_smul_left ε B (s ^ 2) hx₂ hys,
      hP_smul, hP_smul]
    change P m x₀ _ + s * P m x₁ _ + s ^ 2 * P m x₂ _ = _
    rw [hstep hx₀, hstep hx₁, hstep hx₂]; ring
  rw [show (fun s : ℝ ↦ sStarPairing (m₀ + s • m₁)
        (fluidLieBracket ε B (x₀ + s • x₁ + (s ^ 2) • x₂) (y₀ + s • y₁ + (s ^ 2) • y₂), 0)) =
      fun s ↦ P m₀ x₀ y₀ + s * (P m₁ x₀ y₀ + P m₀ x₁ y₀ + P m₀ x₀ y₁) +
        s ^ 2 * (P m₀ x₂ y₀ + P m₀ x₁ y₁ + P m₀ x₀ y₂ + P m₁ x₁ y₀ + P m₁ x₀ y₁) +
        s ^ 3 * (P m₀ x₂ y₁ + P m₀ x₁ y₂ + P m₁ x₂ y₀ + P m₁ x₁ y₁ + P m₁ x₀ y₂) +
        s ^ 4 * (P m₀ x₂ y₂ + P m₁ x₂ y₁ + P m₁ x₁ y₂) + s ^ 5 * P m₁ x₂ y₂ from funext fun s ↦ by
    have hxs := isSmoothFluid_add (isSmoothFluid_add hx₀ (isSmoothFluid_smul s hx₁))
      (isSmoothFluid_smul (s ^ 2) hx₂)
    have hys := isSmoothFluid_add (isSmoothFluid_add hy₀ (isSmoothFluid_smul s hy₁))
      (isSmoothFluid_smul (s ^ 2) hy₂)
    rw [sStarPairing_add_left hm₀ (hm₁.smul s)
      (isRegularCovec_fluid _ (hxs.fluidLieBracket ε hB hys)),
      sStarPairing_smul_left]
    change P m₀ _ _ + s * P m₁ _ _ = _
    rw [hQ hm₀ s, hQ hm₁ s]; ring]
  exact hasDerivAt_poly5_zero _ _ _ _ _ _

private lemma centeredPullbackCovec_fluid_poly {n₀ : ℝ} (_hn₀ : n₀ ≠ 0)
    {vField : Torus2 → Vec2} {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {v : AmbientTriple} (hv : IsRegularAmbient v) (hv1 : v.1 = 0)
    {X : SemidirectAlg} (hX : IsRegularCovec X) (s : ℝ) :
    let m : AmbientTriple := (fun _ ↦ n₀, vField, ϱ)
    let hX' : PhaseFn := fun w η ↦ n₀⁻¹ * X.2 w η
    let du : Torus2 → Vec2 := fun w ↦ n₀⁻¹ • v.2.1 w
    let dY : Torus2 → Vec2 := velVecMoment (velGrad hX') v.2.2
    (centeredPullbackCovec (m + s • v) X).1 =
      (centeredPullbackCovec m X).1 + s • (dCenteredPullbackCovec m v X).1 +
        (s ^ 2) • (fun z ↦ ⟪du z, dY z⟫_ℝ, (0 : Torus2 → Vec2)) := by
  intro m hX' du dY
  have hv' := (isRegularAmbient_iff v).mp hv
  have hhX' : IsPolyGrowthPhase hX' := ((isRegularCovec_iff X).mp hX).2.2.const_mul n₀⁻¹
  have hm1 : ∀ w, (m + s • v).1 w = n₀ := fun w ↦ by simp [m, hv1]
  have hmom : ∀ z, velMoment (fun w η ↦ ((m + s • v).1 w)⁻¹ * X.2 w η) (m + s • v).2.2 z =
      velMoment hX' ϱ z + s * velMoment hX' v.2.2 z := fun z ↦ by
    rw [velMoment_def, velMoment_def, velMoment_def,
      show (fun η ↦ ((m + s • v).1 z)⁻¹ * X.2 z η * (m + s • v).2.2 z η) =
          fun η ↦ hX' z η * ϱ z η + s * (hX' z η * v.2.2 z η) from funext fun η ↦ by
        simp [m, hX', hm1 z]; ring,
      integral_add ((hhX'.mul_isSchwartzPhase hϱ).integrable_vel z)
        (((hhX'.mul_isSchwartzPhase hv'.2.2).integrable_vel z).const_mul s), integral_const_mul]
  have hY : ∀ z, velVecMoment (velGrad (fun w η ↦ ((m + s • v).1 w)⁻¹ * X.2 w η))
        (m + s • v).2.2 z =
      velVecMoment (velGrad hX') ϱ z + s • dY z := fun z ↦ by
    ext i
    rw [show (fun w η ↦ ((m + s • v).1 w)⁻¹ * X.2 w η) = hX' from funext₂ fun w η ↦ by
        simp [hX', hm1 w], velVecMoment_apply,
      show (fun η ↦ velGrad hX' z η i * (m + s • v).2.2 z η) =
          fun η ↦ velPartial i hX' z η * ϱ z η + s * (velPartial i hX' z η * v.2.2 z η) from
        funext fun η ↦ by simp [m, velGrad_apply]; ring,
      integral_add (((hhX'.velPartial i).mul_isSchwartzPhase hϱ).integrable_vel z)
        ((((hhX'.velPartial i).mul_isSchwartzPhase hv'.2.2).integrable_vel z).const_mul s),
      integral_const_mul]
    simp [dY, PiLp.add_apply, PiLp.smul_apply, velVecMoment_apply, velGrad_apply]
  refine Prod.ext ?_ ?_
  · ext z
    rw [centeredPullbackCovec_def, centeredPullbackCovec_def, dCenteredPullbackCovec_def]
    change X.1.1 z - velMoment (fun w η ↦ ((m + s • v).1 w)⁻¹ * X.2 w η) (m + s • v).2.2 z +
        ⟪((m + s • v).1 z)⁻¹ • (m + s • v).2.1 z,
          velVecMoment (velGrad fun w η ↦ ((m + s • v).1 w)⁻¹ * X.2 w η) (m + s • v).2.2 z⟫_ℝ = _
    rw [hmom z, hY z, show ((m + s • v).1 z)⁻¹ • (m + s • v).2.1 z = n₀⁻¹ • vField z + s • du z
      from by rw [hm1 z]; ext i; simp [m, du]; ring,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul, m, hX', du, dY]; ring
  · ext z i
    rw [centeredPullbackCovec_def, centeredPullbackCovec_def, dCenteredPullbackCovec_def]
    change (X.1.2 z - velVecMoment (velGrad fun w η ↦ ((m + s • v).1 w)⁻¹ * X.2 w η)
        (m + s • v).2.2 z) i = _
    rw [hY z]
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, Pi.zero_apply, PiLp.zero_apply,
      smul_eq_mul, m, hX', dY]; ring

private lemma velDirectionalDeriv_singleParticleBracket (ε : ℝ) {B' : Torus2 → ℝ}
    (hB' : IsSmoothTorus B') {du : Torus2 → Vec2} (hdu : IsSmoothTorusVec du)
    {h k : PhaseFn} (hh : IsSmoothPhase h) (hk : IsSmoothPhase k) (z : Torus2) (η : Vec2) :
    let D : PhaseFn → PhaseFn := fun f w ξ ↦ -⟪du w, velGrad f w ξ⟫_ℝ
    singleParticleBracket ε B' (D h) k z η + singleParticleBracket ε B' h (D k) z η -
      D (singleParticleBracket ε B' h k) z η =
      -ε * torusVorticity du z * ⟪velGrad h z η, rotJ (velGrad k z η)⟫_ℝ := by
  intro D
  have hdus := (isSmoothTorusVec_iff du).mp hdu
  have hD_vel : ∀ {f : PhaseFn}, IsSmoothPhase f → ∀ (j : Fin 2),
      velPartial j (D f) z η =
        -(du z 0 * velPartial j (velPartial 0 f) z η +
          du z 1 * velPartial j (velPartial 1 f) z η) := fun {f} hf j ↦ by
    rw [show D f = fun w ξ ↦ -(du w 0 * velPartial 0 f w ξ + du w 1 * velPartial 1 f w ξ) from
        funext₂ fun w ξ ↦ by simp only [D, inner_vec2_eq, velGrad_apply],
      velPartial_neg,
      velPartial_add ((hdus 0).isPolyGrowthPhase_spatial.isSmoothPhase.mul (hf.velPartial 0))
        ((hdus 1).isPolyGrowthPhase_spatial.isSmoothPhase.mul (hf.velPartial 1)),
      velPartial_spatial_mul, velPartial_spatial_mul]
  have hD_sp : ∀ {f : PhaseFn}, IsSmoothPhase f → ∀ (j : Fin 2),
      phaseSpatialPartial j (D f) z η =
        -(torusPartial j (fun w ↦ du w 0) z * velPartial 0 f z η +
          du z 0 * phaseSpatialPartial j (velPartial 0 f) z η +
          torusPartial j (fun w ↦ du w 1) z * velPartial 1 f z η +
          du z 1 * phaseSpatialPartial j (velPartial 1 f) z η) := fun {f} hf j ↦ by
    rw [phaseSpatialPartial_def,
      show (fun w ↦ D f w η) = fun w ↦ -(du w 0 * velPartial 0 f w η + du w 1 * velPartial 1 f w η)
        from funext fun w ↦ by simp only [D, inner_vec2_eq, velGrad_apply],
      torusPartial_neg,
      torusPartial_add ((hdus 0).mul_fun ((hf.velPartial 0).smooth_spatial η))
        ((hdus 1).mul_fun ((hf.velPartial 1).smooth_spatial η)),
      torusPartial_mul (hdus 0) ((hf.velPartial 0).smooth_spatial η),
      torusPartial_mul (hdus 1) ((hf.velPartial 1).smooth_spatial η)]
    simp only [phaseSpatialPartial_def]; ring
  have s1 := (hh.phaseSpatialPartial 0).mul (hk.velPartial 0)
  have s2 := (hh.phaseSpatialPartial 1).mul (hk.velPartial 1)
  have s3 := (hk.phaseSpatialPartial 0).mul (hh.velPartial 0)
  have s4 := (hk.phaseSpatialPartial 1).mul (hh.velPartial 1)
  have s5 := (hh.velPartial 0).mul (hk.velPartial 1)
  have s6 := (hh.velPartial 1).mul (hk.velPartial 0)
  rw [singleParticleBracket_eq_partials, singleParticleBracket_eq_partials]
  simp only [hD_vel hh, hD_vel hk, hD_sp hh, hD_sp hk]
  dsimp only [D]
  rw [inner_vec2_eq, inner_vec2_eq, torusVorticity_eq_curl]
  simp only [velGrad_apply, rotJ_apply_zero, rotJ_apply_one,
    show singleParticleBracket ε B' h k = fun w ξ ↦
      (fun _ ↦ ε) w * ((phaseSpatialPartial 0 h w ξ * velPartial 0 k w ξ +
          phaseSpatialPartial 1 h w ξ * velPartial 1 k w ξ) -
        (phaseSpatialPartial 0 k w ξ * velPartial 0 h w ξ +
          phaseSpatialPartial 1 k w ξ * velPartial 1 h w ξ)) +
      B' w * (-(velPartial 0 h w ξ * velPartial 1 k w ξ) +
          velPartial 1 h w ξ * velPartial 0 k w ξ) from
      funext₂ fun w ξ ↦ by rw [singleParticleBracket_eq_partials]; ring,
    velPartial_add (((s1.add s2).sub (s3.add s4)).const_mul ε)
      (hB'.isPolyGrowthPhase_spatial.isSmoothPhase.mul (s5.neg.add s6)),
    velPartial_spatial_mul, velPartial_sub (s1.add s2) (s3.add s4), velPartial_add s1 s2,
    velPartial_add s3 s4, velPartial_add s5.neg s6, velPartial_neg,
    velPartial_mul (hh.phaseSpatialPartial 0) (hk.velPartial 0),
    velPartial_mul (hh.phaseSpatialPartial 1) (hk.velPartial 1),
    velPartial_mul (hk.phaseSpatialPartial 0) (hh.velPartial 0),
    velPartial_mul (hk.phaseSpatialPartial 1) (hh.velPartial 1),
    velPartial_mul (hh.velPartial 0) (hk.velPartial 1),
    velPartial_mul (hh.velPartial 1) (hk.velPartial 0),
    phaseSpatialPartial_velPartial_comm hh, phaseSpatialPartial_velPartial_comm hk,
    velPartial_comm hh 1 0 z η, velPartial_comm hk 1 0 z η]
  ring

private lemma hasDerivAt_kinPairing_curve (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hvField : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) {v : AmbientTriple} (hv : IsRegularAmbient v)
    (hv1 : v.1 = 0) {X Y : SemidirectAlg} (hX : IsRegularCovec X) (hY : IsRegularCovec Y) :
    let m : AmbientTriple := (fun _ ↦ n₀, vField, ϱ)
    HasDerivAt
      (fun s : ℝ ↦
        ∫ z, ∫ ξ,
          (semidirectLieBracket ε B (centeredPullbackCovec (m + s • v) X)
            (centeredPullbackCovec (m + s • v) Y)).2 z ξ *
            (momentTransformInv (m + s • v)).2.2 z ξ ∂volume ∂torusMeasure)
      ((∫ z, ∫ ξ,
          (semidirectLieBracket ε B (centeredPullbackCovec m X) (centeredPullbackCovec m Y)).2 z ξ *
            (dMomentTransformInv m v).2.2 z ξ ∂volume ∂torusMeasure) +
        (∫ z, ∫ ξ,
          (semidirectLieBracket ε B (dCenteredPullbackCovec m v X)
            (centeredPullbackCovec m Y)).2 z ξ *
            (momentTransformInv m).2.2 z ξ ∂volume ∂torusMeasure) +
        (∫ z, ∫ ξ,
          (semidirectLieBracket ε B (centeredPullbackCovec m X)
            (dCenteredPullbackCovec m v Y)).2 z ξ *
            (momentTransformInv m).2.2 z ξ ∂volume ∂torusMeasure)) 0 := by
  intro m
  have hm : IsRegularAmbient m := (isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const n₀, hvField, hϱ⟩
  have hv' := (isRegularAmbient_iff v).mp hv
  let u₀ : Torus2 → Vec2 := fun w ↦ n₀⁻¹ • vField w
  let du : Torus2 → Vec2 := fun w ↦ n₀⁻¹ • v.2.1 w
  let hOf : SemidirectAlg → PhaseFn := fun Z w η ↦ n₀⁻¹ * Z.2 w η
  let Φ₀ : SemidirectAlg → PhaseFn := fun Z z η ↦
    Z.1.1 z - velMoment (hOf Z) ϱ z + ⟪u₀ z, Z.1.2 z⟫_ℝ + ⟪η, Z.1.2 z⟫_ℝ -
      ⟪η, velVecMoment (velGrad (hOf Z)) ϱ z⟫_ℝ
  let dΦ : SemidirectAlg → PhaseFn := fun Z z η ↦
    -velMoment (hOf Z) v.2.2 z + ⟪du z, Z.1.2 z⟫_ℝ - ⟪η, velVecMoment (velGrad (hOf Z)) v.2.2 z⟫_ℝ
  let D : PhaseFn → PhaseFn := fun f w η ↦ -⟪du w, velGrad f w η⟫_ℝ
  let B₀ : Torus2 → ℝ := fun w ↦ B w - ε * fluidVorticity (fun _ ↦ n₀) vField w
  let e₀ : PhaseFn → PhaseFn → PhaseFn := singleParticleBracket ε B₀
  let e₁ : PhaseFn → PhaseFn → PhaseFn := fun f g w η ↦
    (-ε * torusVorticity du w) * ⟪velGrad f w η, rotJ (velGrad g w η)⟫_ℝ
  have hu₀ : IsSmoothTorusVec u₀ := hvField.const_smul n₀⁻¹
  have hdu : IsSmoothTorusVec du := hv'.2.1.const_smul n₀⁻¹
  have hdus := (isSmoothTorusVec_iff du).mp hdu
  have hB₀ : IsSmoothTorus B₀ :=
    hB.sub_fun (((isSmoothTorus_const n₀).fluidVorticity (fun _ ↦ hn₀) hvField).const_mul ε)
  have hhOf : ∀ {Z}, IsRegularCovec Z → IsPolyGrowthPhase (hOf Z) := fun {Z} hZ ↦
    ((isRegularCovec_iff Z).mp hZ).2.2.const_mul n₀⁻¹
  have hD_poly : ∀ {f : PhaseFn}, IsPolyGrowthPhase f → IsPolyGrowthPhase (D f) := fun hf ↦
    (isPolyGrowthPhase_inner_velGrad hdu hf).neg
  have hΦ₀_poly : ∀ {Z}, IsRegularCovec Z → IsPolyGrowthPhase (Φ₀ Z) := fun {Z} hZ ↦ by
    have hZ' := (isRegularCovec_iff Z).mp hZ
    rw [show Φ₀ Z = fun z η ↦ (Z.1.1 z - velMoment (hOf Z) ϱ z + ⟪u₀ z, Z.1.2 z⟫_ℝ) +
        ⟪η, Z.1.2 z - velVecMoment (velGrad (hOf Z)) ϱ z⟫_ℝ from
      funext₂ fun _ _ ↦ by dsimp [Φ₀]; rw [inner_sub_right]; ring]
    exact ((hZ'.1.sub_fun ((hhOf hZ).isSmoothTorus_velMoment hϱ)).add_fun
      (hu₀.inner_fun hZ'.2.1)).isPolyGrowthPhase_spatial.add
      (hZ'.2.1.sub (isSmoothTorusVec_velGradMoment (hhOf hZ) hϱ)).isPolyGrowthPhase_inner
  have hdΦ_poly : ∀ {Z}, IsRegularCovec Z → IsPolyGrowthPhase (dΦ Z) := fun {Z} hZ ↦ by
    have hZ' := (isRegularCovec_iff Z).mp hZ
    rw [show dΦ Z = fun z η ↦ (-velMoment (hOf Z) v.2.2 z + ⟪du z, Z.1.2 z⟫_ℝ) +
        ⟪η, -velVecMoment (velGrad (hOf Z)) v.2.2 z⟫_ℝ from
      funext₂ fun _ _ ↦ by dsimp [dΦ]; rw [inner_neg_right]; ring]
    exact (((hhOf hZ).isSmoothTorus_velMoment hv'.2.2).neg_fun.add_fun
      (hdu.inner_fun hZ'.2.1)).isPolyGrowthPhase_spatial.add
      (isSmoothTorusVec_velGradMoment (hhOf hZ) hv'.2.2).neg.isPolyGrowthPhase_inner
  have he₁_poly : ∀ {f g : PhaseFn}, IsPolyGrowthPhase f → IsPolyGrowthPhase g →
      IsPolyGrowthPhase (e₁ f g) := fun {f g} hf hg ↦ by
    rw [show e₁ f g = fun w η ↦ (-ε * torusVorticity du w) *
        (-velPartial 0 f w η * velPartial 1 g w η + velPartial 1 f w η * velPartial 0 g w η) from
      funext₂ fun _ _ ↦ by
        simp only [e₁, inner_vec2_eq, velGrad_apply, rotJ_apply_zero, rotJ_apply_one]; ring]
    exact (hdu.torusVorticity.const_mul (-ε)).isPolyGrowthPhase_spatial.mul
      (((hf.velPartial 0).neg.mul (hg.velPartial 1)).add ((hf.velPartial 1).mul (hg.velPartial 0)))
  have hΦs_eq : ∀ {Z}, IsRegularCovec Z → ∀ s : ℝ,
      fluidEmbed (centeredPullbackCovec (m + s • v) Z).1 =
        velShift (fun w ↦ u₀ w + s • du w) (fun z η ↦ Φ₀ Z z η + s * dΦ Z z η) := by
    intro Z hZ s; ext z ξ
    rw [congrArg (fun a ↦ fluidEmbed a z ξ) (centeredPullbackCovec_fluid_poly hn₀ hϱ hv hv1 hZ s)]
    simp only [fluidEmbed_apply, centeredPullbackCovec_def, dCenteredPullbackCovec_def,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, velShift_apply, Φ₀, dΦ, u₀, du, hOf, inner_add_left,
      inner_sub_left, inner_sub_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_neg_right, inner_zero_right, RCLike.conj_to_real]; ring
  have hdΦ_shift : ∀ {Z : SemidirectAlg},
      fluidEmbed (dCenteredPullbackCovec m v Z).1 =
        velShift u₀ (fun z η ↦ dΦ Z z η + D (Φ₀ Z) z η) := fun {Z} ↦ by
    ext z ξ
    have hvg : velGrad (Φ₀ Z) z (ξ - u₀ z) = Z.1.2 z - velVecMoment (velGrad (hOf Z)) ϱ z := by
      ext i; rw [velGrad_apply, velPartial_def,
        show (fun t : ℝ ↦ Φ₀ Z z (ξ - u₀ z + t • EuclideanSpace.single i 1)) =
          fun t : ℝ ↦ Φ₀ Z z (ξ - u₀ z) +
            t * (Z.1.2 z - velVecMoment (velGrad (hOf Z)) ϱ z) i from funext fun t ↦ by
          simp only [Φ₀, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
            PiLp.sub_apply, RCLike.conj_to_real]; ring]; simp
    simp only [fluidEmbed_apply, dCenteredPullbackCovec_def, velShift_apply, dΦ, D, hvg, m, hOf,
      u₀, du, inner_sub_left, inner_sub_right, inner_neg_right]; ring
  have hn₀ϱ := (isSmoothTorus_const n₀).mul_isSchwartzPhase hϱ
  have hn₀v := (isSmoothTorus_const n₀).mul_isSchwartzPhase hv'.2.2
  have hhX := hhOf hX; have hhY := hhOf hY; have hΦX₀ := hΦ₀_poly hX; have hΦY₀ := hΦ₀_poly hY
  have hdΦX := hdΦ_poly hX; have hdΦY := hdΦ_poly hY
  let A₀ : PhaseFn :=
    fun z η ↦ e₀ (hOf X) (hOf Y) z η + e₀ (Φ₀ X) (hOf Y) z η - e₀ (Φ₀ Y) (hOf X) z η
  let A₁ : PhaseFn :=
    fun z η ↦ (e₁ (hOf X) (hOf Y) z η + e₁ (Φ₀ X) (hOf Y) z η - e₁ (Φ₀ Y) (hOf X) z η) +
    (e₀ (dΦ X) (hOf Y) z η - e₀ (dΦ Y) (hOf X) z η)
  let A₂ : PhaseFn := fun z η ↦ e₁ (dΦ X) (hOf Y) z η - e₁ (dΦ Y) (hOf X) z η
  have hA₀ : IsPolyGrowthPhase A₀ :=
    ((hhX.singleParticleBracket ε hB₀ hhY).add (hΦX₀.singleParticleBracket ε hB₀ hhY)).sub
      (hΦY₀.singleParticleBracket ε hB₀ hhX)
  have hA₁ : IsPolyGrowthPhase A₁ :=
    (((he₁_poly hhX hhY).add (he₁_poly hΦX₀ hhY)).sub (he₁_poly hΦY₀ hhX)).add
      ((hdΦX.singleParticleBracket ε hB₀ hhY).sub (hdΦY.singleParticleBracket ε hB₀ hhX))
  have hA₂ : IsPolyGrowthPhase A₂ := (he₁_poly hdΦX hhY).sub (he₁_poly hdΦY hhX)
  let P₀ : PhaseFn := fun z η ↦ A₀ z η * (n₀ * ϱ z η)
  let P₁ : PhaseFn := fun z η ↦ A₀ z η * (n₀ * v.2.2 z η) + A₁ z η * (n₀ * ϱ z η)
  let P₂ : PhaseFn := fun z η ↦ A₁ z η * (n₀ * v.2.2 z η) + A₂ z η * (n₀ * ϱ z η)
  let P₃ : PhaseFn := fun z η ↦ A₂ z η * (n₀ * v.2.2 z η)
  have hP₀ : IsSchwartzPhase P₀ := hA₀.mul_isSchwartzPhase hn₀ϱ
  have hP₁ : IsSchwartzPhase P₁ := (hA₀.mul_isSchwartzPhase hn₀v).add (hA₁.mul_isSchwartzPhase hn₀ϱ)
  have hP₂ : IsSchwartzPhase P₂ := (hA₁.mul_isSchwartzPhase hn₀v).add (hA₂.mul_isSchwartzPhase hn₀ϱ)
  have hP₃ : IsSchwartzPhase P₃ := hA₂.mul_isSchwartzPhase hn₀v
  have hcurve : ∀ s : ℝ,
      (∫ z, ∫ ξ, (semidirectLieBracket ε B (centeredPullbackCovec (m + s • v) X)
          (centeredPullbackCovec (m + s • v) Y)).2 z ξ *
          (momentTransformInv (m + s • v)).2.2 z ξ ∂volume ∂torusMeasure) =
        (∫ z, ∫ η, P₀ z η ∂volume ∂torusMeasure) +
          s * (∫ z, ∫ η, P₁ z η ∂volume ∂torusMeasure) +
          s ^ 2 * (∫ z, ∫ η, P₂ z η ∂volume ∂torusMeasure) +
          s ^ 3 * (∫ z, ∫ η, P₃ z η ∂volume ∂torusMeasure) := by
    intro s
    have hm1 : (m + s • v).1 = fun _ ↦ n₀ := by ext w; simp [m, hv1]
    have hms := (isRegularAmbient_iff _).mp (hm.add (hv.smul s))
    have hmne : ∀ w, (m + s • v).1 w ≠ 0 := fun w ↦ by rw [hm1]; exact hn₀
    have hus_eq : (fun w ↦ ((m + s • v).1 w)⁻¹ • (m + s • v).2.1 w) =
        fun w ↦ u₀ w + s • du w := by ext w i; simp [hm1, m, u₀, du]; ring
    have hus_pt : ∀ w, ((m + s • v).1 w)⁻¹ • (m + s • v).2.1 w = u₀ w + s • du w :=
      congrFun hus_eq
    have hΩs : ∀ w, fluidVorticity (m + s • v).1 (m + s • v).2.1 w =
        fluidVorticity (fun _ ↦ n₀) vField w + s * torusVorticity du w := fun w ↦ by
      rw [fluidVorticity_def, fluidVorticity_def, hus_eq, torusVorticity_eq_curl,
        torusVorticity_eq_curl, torusVorticity_eq_curl]
      have hu₀s := (isSmoothTorusVec_iff u₀).mp hu₀
      rw [show (fun y ↦ (u₀ y + s • du y) 1) = fun y ↦ u₀ y 1 + s * du y 1 from funext fun _ ↦ rfl,
        show (fun y ↦ (u₀ y + s • du y) 0) = fun y ↦ u₀ y 0 + s * du y 0 from funext fun _ ↦ rfl,
        torusPartial_add (hu₀s 1) ((hdus 1).const_mul s),
        torusPartial_add (hu₀s 0) ((hdus 0).const_mul s),
        torusPartial_const_mul, torusPartial_const_mul]; simp only [u₀]; ring
    have heb_s : ∀ {f g : PhaseFn} (z : Torus2) (η : Vec2),
        singleElectronBracket ε B (m + s • v).1 (m + s • v).2.1 f g z η =
          e₀ f g z η + s * e₁ f g z η := fun z η ↦ by
      rw [singleElectronBracket_def, hΩs z]; dsimp only [e₀, e₁, B₀]; rw [singleParticleBracket_def]
      ring
    have hlin_e0 : ∀ {f₁ f₂ g : PhaseFn}, IsSmoothPhase f₁ → IsSmoothPhase f₂ →
        ∀ z η, e₀ (fun w ξ ↦ f₁ w ξ + s * f₂ w ξ) g z η = e₀ f₁ g z η + s * e₀ f₂ g z η :=
      fun hf₁ hf₂ _ _ ↦ by
        rw [show e₀ (fun w ξ ↦ _ + s * _) _ _ _ =
            singleParticleBracket ε B₀ (fun w ξ ↦ _ + (fun r ζ ↦ s * _) w ξ) _ _ _ from rfl,
          singleParticleBracket_add_left ε B₀ hf₁ (hf₂.const_mul s),
          singleParticleBracket_smul_left]
    have hlin_e1 : ∀ {f₁ f₂ g : PhaseFn}, IsSmoothPhase f₁ → IsSmoothPhase f₂ →
        ∀ z η, e₁ (fun w ξ ↦ f₁ w ξ + s * f₂ w ξ) g z η = e₁ f₁ g z η + s * e₁ f₂ g z η :=
      fun hf₁ hf₂ _ _ ↦ by
        dsimp only [e₁]; rw [inner_vec2_eq, inner_vec2_eq, inner_vec2_eq]
        simp only [velGrad_apply, rotJ_apply_zero, rotJ_apply_one,
          velPartial_add hf₁ (hf₂.const_mul s), velPartial_spatial_mul]; ring
    have hshift : (∫ z, ∫ ξ, (semidirectLieBracket ε B (centeredPullbackCovec (m + s • v) X)
          (centeredPullbackCovec (m + s • v) Y)).2 z ξ *
          (momentTransformInv (m + s • v)).2.2 z ξ ∂volume ∂torusMeasure) =
        ∫ z, ∫ η, (((P₀ z η + s * P₁ z η) + s ^ 2 * P₂ z η) + s ^ 3 * P₃ z η)
          ∂volume ∂torusMeasure :=
      integral_phase_velShift (fun w ↦ u₀ w + s • du w) fun z ξ ↦ by
        have hZ2 : ∀ Z : SemidirectAlg, (centeredPullbackCovec (m + s • v) Z).2 =
            velShift (fun w ↦ u₀ w + s • du w) (hOf Z) := fun Z ↦ by
          ext w η; simp [centeredPullbackCovec_def, velShift_apply, ← hus_eq, hm1, hOf]
        simp only [semidirectLieBracket_def, fluidAction_def, Pi.add_apply, Pi.sub_apply,
          hΦs_eq hX s, hΦs_eq hY s, hZ2 X, hZ2 Y, momentTransformInv_def]
        rw [← hus_eq,
          singleParticleBracket_velShift ε B hms.1 hmne hms.2.1 hhX.isSmoothPhase hhY.isSmoothPhase,
          singleParticleBracket_velShift ε B hms.1 hmne hms.2.1
            (hΦX₀.isSmoothPhase.add (hdΦX.isSmoothPhase.const_mul s)) hhY.isSmoothPhase,
          singleParticleBracket_velShift ε B hms.1 hmne hms.2.1
            (hΦY₀.isSmoothPhase.add (hdΦY.isSmoothPhase.const_mul s)) hhX.isSmoothPhase,
          heb_s, heb_s, heb_s,
          hlin_e0 hΦX₀.isSmoothPhase hdΦX.isSmoothPhase,
          hlin_e1 hΦX₀.isSmoothPhase hdΦX.isSmoothPhase,
          hlin_e0 hΦY₀.isSmoothPhase hdΦY.isSmoothPhase,
          hlin_e1 hΦY₀.isSmoothPhase hdΦY.isSmoothPhase]
        simp only [velShift_apply]
        simp_rw [hus_pt z]
        simp only [hm1, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          m, P₀, P₁, P₂, P₃, A₀, A₁, A₂]; ring
    rw [hshift,
      integral_phase_add ((hP₀.add (isSchwartzPhase_cmul s hP₁)).add
        (isSchwartzPhase_cmul (s ^ 2) hP₂)) (isSchwartzPhase_cmul (s ^ 3) hP₃),
      integral_phase_add (hP₀.add (isSchwartzPhase_cmul s hP₁)) (isSchwartzPhase_cmul (s ^ 2) hP₂),
      integral_phase_add hP₀ (isSchwartzPhase_cmul s hP₁),
      integral_phase_const_mul, integral_phase_const_mul, integral_phase_const_mul]
  have hd_val : (∫ z, ∫ η, P₁ z η ∂volume ∂torusMeasure) =
      (∫ z, ∫ ξ,
          (semidirectLieBracket ε B (centeredPullbackCovec m X) (centeredPullbackCovec m Y)).2 z ξ *
            (dMomentTransformInv m v).2.2 z ξ ∂volume ∂torusMeasure) +
        (∫ z, ∫ ξ, (semidirectLieBracket ε B (dCenteredPullbackCovec m v X)
            (centeredPullbackCovec m Y)).2 z ξ *
            (momentTransformInv m).2.2 z ξ ∂volume ∂torusMeasure) +
        (∫ z, ∫ ξ, (semidirectLieBracket ε B (centeredPullbackCovec m X)
            (dCenteredPullbackCovec m v Y)).2 z ξ *
            (momentTransformInv m).2.2 z ξ ∂volume ∂torusMeasure) := by
    have hΦ₀_shift : ∀ {Z}, IsRegularCovec Z → fluidEmbed (centeredPullbackCovec m Z).1 =
        velShift u₀ (Φ₀ Z) := fun hZ ↦ by simpa using hΦs_eq hZ 0
    have hZ2_shift : ∀ Z : SemidirectAlg, (centeredPullbackCovec m Z).2 = velShift u₀ (hOf Z) :=
      fun Z ↦ by ext z ξ; simp [centeredPullbackCovec_def, velShift_apply, m, hOf, u₀]
    have hdZ2_shift : ∀ Z : SemidirectAlg,
        (dCenteredPullbackCovec m v Z).2 = velShift u₀ (D (hOf Z)) := fun Z ↦ by
      ext z ξ; simp [dCenteredPullbackCovec_def, velShift_apply, D, m, hOf, u₀, du]
    let B₂ : PhaseFn := fun z η ↦ e₀ (D (hOf X)) (hOf Y) z η +
      e₀ (fun w ξ ↦ dΦ X w ξ + D (Φ₀ X) w ξ) (hOf Y) z η - e₀ (Φ₀ Y) (D (hOf X)) z η
    let B₃ : PhaseFn := fun z η ↦ e₀ (hOf X) (D (hOf Y)) z η +
      e₀ (Φ₀ X) (D (hOf Y)) z η - e₀ (fun w ξ ↦ dΦ Y w ξ + D (Φ₀ Y) w ξ) (hOf X) z η
    have hB₂ : IsPolyGrowthPhase B₂ :=
      (((hD_poly hhX).singleParticleBracket ε hB₀ hhY).add
        ((hdΦX.add (hD_poly hΦX₀)).singleParticleBracket ε hB₀ hhY)).sub
        (hΦY₀.singleParticleBracket ε hB₀ (hD_poly hhX))
    have hB₃ : IsPolyGrowthPhase B₃ :=
      ((hhX.singleParticleBracket ε hB₀ (hD_poly hhY)).add
        (hΦX₀.singleParticleBracket ε hB₀ (hD_poly hhY))).sub
        ((hdΦY.add (hD_poly hΦY₀)).singleParticleBracket ε hB₀ hhX)
    have hA₁_decomp : ∀ z η, A₁ z η = ⟪du z, velGrad A₀ z η⟫_ℝ + B₂ z η + B₃ z η := fun z η ↦ by
      have hs1 := (hhX.singleParticleBracket ε hB₀ hhY).isSmoothPhase
      have hs2 := (hΦX₀.singleParticleBracket ε hB₀ hhY).isSmoothPhase
      have hs3 := (hΦY₀.singleParticleBracket ε hB₀ hhX).isSmoothPhase
      have hL1 := velDirectionalDeriv_singleParticleBracket ε hB₀ hdu hhX.isSmoothPhase
        hhY.isSmoothPhase z η
      have hL2 := velDirectionalDeriv_singleParticleBracket ε hB₀ hdu hΦX₀.isSmoothPhase
        hhY.isSmoothPhase z η
      have hL3 := velDirectionalDeriv_singleParticleBracket ε hB₀ hdu hΦY₀.isSmoothPhase
        hhX.isSmoothPhase z η
      have hvgA₀ : ⟪du z, velGrad A₀ z η⟫_ℝ =
          -D (e₀ (hOf X) (hOf Y)) z η - D (e₀ (Φ₀ X) (hOf Y)) z η + D (e₀ (Φ₀ Y) (hOf X)) z η := by
        have hvp : ∀ j : Fin 2, velPartial j A₀ z η = velPartial j (e₀ (hOf X) (hOf Y)) z η +
            velPartial j (e₀ (Φ₀ X) (hOf Y)) z η - velPartial j (e₀ (Φ₀ Y) (hOf X)) z η :=
          fun j ↦ by dsimp only [A₀]; rw [velPartial_sub (hs1.add hs2) hs3, velPartial_add hs1 hs2]
        simp only [D, inner_vec2_eq, velGrad_apply, hvp 0, hvp 1]; ring
      have haddX := singleParticleBracket_add_left ε B₀ hdΦX.isSmoothPhase
        (hD_poly hΦX₀).isSmoothPhase (k := hOf Y) z η
      have haddY := singleParticleBracket_add_left ε B₀ hdΦY.isSmoothPhase
        (hD_poly hΦY₀).isSmoothPhase (k := hOf X) z η
      dsimp only [A₁, B₂, B₃, e₁, e₀] at hL1 hL2 hL3 hvgA₀ haddX haddY ⊢; linarith
    have hshift_br : ∀ {U V : SemidirectAlg} {fU gU fV gV : PhaseFn},
        IsSmoothPhase fU → IsSmoothPhase gU → IsSmoothPhase fV → IsSmoothPhase gV →
        fluidEmbed U.1 = velShift u₀ fU → U.2 = velShift u₀ gU →
        fluidEmbed V.1 = velShift u₀ fV → V.2 = velShift u₀ gV →
        ∀ z ξ, (semidirectLieBracket ε B U V).2 z ξ =
          velShift u₀ (fun w η ↦ e₀ gU gV w η + e₀ fU gV w η - e₀ fV gU w η) z ξ := by
      intro U V fU gU fV gV hfU hgU hfV hgV hU1 hU2 hV1 hV2 z ξ
      simp only [semidirectLieBracket_def, fluidAction_def, Pi.add_apply, Pi.sub_apply,
        hU1, hU2, hV1, hV2]
      dsimp only [u₀]
      rw [singleParticleBracket_velShift ε B (isSmoothTorus_const n₀) (fun _ ↦ hn₀) hvField hgU hgV,
        singleParticleBracket_velShift ε B (isSmoothTorus_const n₀) (fun _ ↦ hn₀) hvField hfU hgV,
        singleParticleBracket_velShift ε B (isSmoothTorus_const n₀) (fun _ ↦ hn₀) hvField hfV hgU]
      simp only [singleElectronBracket_eq_singleParticleBracket, velShift_apply, e₀, B₀]
    have hDA₀ := isPolyGrowthPhase_inner_velGrad hdu hA₀
    have hT1 : (∫ z, ∫ ξ,
          (semidirectLieBracket ε B (centeredPullbackCovec m X) (centeredPullbackCovec m Y)).2 z ξ *
            (dMomentTransformInv m v).2.2 z ξ ∂volume ∂torusMeasure) =
        (∫ z, ∫ η, A₀ z η * (n₀ * v.2.2 z η) ∂volume ∂torusMeasure) +
          ∫ z, ∫ η, ⟪du z, velGrad A₀ z η⟫_ℝ * (n₀ * ϱ z η) ∂volume ∂torusMeasure := by
      have h1 : (∫ z, ∫ ξ, (semidirectLieBracket ε B (centeredPullbackCovec m X)
            (centeredPullbackCovec m Y)).2 z ξ * (dMomentTransformInv m v).2.2 z ξ
            ∂volume ∂torusMeasure) =
          ∫ z, ∫ η, (A₀ z η * (n₀ * v.2.2 z η) +
            A₀ z η * (-⟪du z, velGrad (fun r ζ ↦ n₀ * ϱ r ζ) z η⟫_ℝ)) ∂volume ∂torusMeasure :=
        integral_phase_velShift u₀ fun z ξ ↦ by
          rw [hshift_br hΦX₀.isSmoothPhase hhX.isSmoothPhase hΦY₀.isSmoothPhase hhY.isSmoothPhase
              (hΦ₀_shift hX) (hZ2_shift X) (hΦ₀_shift hY) (hZ2_shift Y) z ξ,
            dMomentTransformInv_def]
          have hvg_n0 : velGrad (fun r ζ ↦ n₀ * ϱ r ζ) z (ξ - u₀ z) =
              n₀ • velGrad ϱ z (ξ - u₀ z) := by ext i; simp [velGrad_apply, velPartial_spatial_mul]
          simp only [velShift_apply, hvg_n0, inner_smul_right, m, A₀, u₀, du]; ring
      rw [h1, integral_phase_add (hA₀.mul_isSchwartzPhase hn₀v)
        (hA₀.mul_isSchwartzPhase (isSchwartzPhase_inner_velGrad hdu hn₀ϱ).neg)]
      congr 1; congr 1; ext z; exact (integral_velDirectionalDeriv_mul (du z) hA₀ hn₀ϱ z).symm
    have hT2 : (∫ z, ∫ ξ, (semidirectLieBracket ε B (dCenteredPullbackCovec m v X)
            (centeredPullbackCovec m Y)).2 z ξ * (momentTransformInv m).2.2 z ξ
            ∂volume ∂torusMeasure) =
        ∫ z, ∫ η, B₂ z η * (n₀ * ϱ z η) ∂volume ∂torusMeasure :=
      integral_phase_velShift u₀ fun z ξ ↦ by
        rw [hshift_br (hdΦX.isSmoothPhase.add (hD_poly hΦX₀).isSmoothPhase)
            (hD_poly hhX).isSmoothPhase hΦY₀.isSmoothPhase hhY.isSmoothPhase
            hdΦ_shift (hdZ2_shift X) (hΦ₀_shift hY) (hZ2_shift Y) z ξ, momentTransformInv_def]
        simp only [velShift_apply, m, B₂, u₀]
    have hT3 : (∫ z, ∫ ξ, (semidirectLieBracket ε B (centeredPullbackCovec m X)
            (dCenteredPullbackCovec m v Y)).2 z ξ * (momentTransformInv m).2.2 z ξ
            ∂volume ∂torusMeasure) =
        ∫ z, ∫ η, B₃ z η * (n₀ * ϱ z η) ∂volume ∂torusMeasure :=
      integral_phase_velShift u₀ fun z ξ ↦ by
        rw [hshift_br hΦX₀.isSmoothPhase hhX.isSmoothPhase
            (hdΦY.isSmoothPhase.add (hD_poly hΦY₀).isSmoothPhase) (hD_poly hhY).isSmoothPhase
            (hΦ₀_shift hX) (hZ2_shift X) hdΦ_shift (hdZ2_shift Y) z ξ, momentTransformInv_def]
        simp only [velShift_apply, m, B₃, u₀]
    have hpt : ∀ z η, A₁ z η * (n₀ * ϱ z η) =
        (⟪du z, velGrad A₀ z η⟫_ℝ * (n₀ * ϱ z η) + B₂ z η * (n₀ * ϱ z η)) +
          B₃ z η * (n₀ * ϱ z η) :=
      fun z η ↦ by rw [hA₁_decomp z η]; ring
    have hA₁_int : (∫ z, ∫ η, A₁ z η * (n₀ * ϱ z η) ∂volume ∂torusMeasure) =
        (∫ z, ∫ η, ⟪du z, velGrad A₀ z η⟫_ℝ * (n₀ * ϱ z η) ∂volume ∂torusMeasure) +
          (∫ z, ∫ η, B₂ z η * (n₀ * ϱ z η) ∂volume ∂torusMeasure) +
          ∫ z, ∫ η, B₃ z η * (n₀ * ϱ z η) ∂volume ∂torusMeasure := by
      rw [show (∫ z, ∫ η, A₁ z η * (n₀ * ϱ z η) ∂volume ∂torusMeasure) =
          ∫ z, ∫ η, ((⟪du z, velGrad A₀ z η⟫_ℝ * (n₀ * ϱ z η) + B₂ z η * (n₀ * ϱ z η)) +
            B₃ z η * (n₀ * ϱ z η)) ∂volume ∂torusMeasure from by simp_rw [hpt],
        integral_phase_add ((hDA₀.mul_isSchwartzPhase hn₀ϱ).add (hB₂.mul_isSchwartzPhase hn₀ϱ))
          (hB₃.mul_isSchwartzPhase hn₀ϱ),
        integral_phase_add (hDA₀.mul_isSchwartzPhase hn₀ϱ) (hB₂.mul_isSchwartzPhase hn₀ϱ)]
    rw [integral_phase_add (hA₀.mul_isSchwartzPhase hn₀v) (hA₁.mul_isSchwartzPhase hn₀ϱ),
      hA₁_int, hT1, hT2, hT3]
    ring
  rw [funext hcurve, ← hd_val]
  simpa using hasDerivAt_poly5_zero (∫ z, ∫ η, P₀ z η ∂volume ∂torusMeasure)
    (∫ z, ∫ η, P₁ z η ∂volume ∂torusMeasure) (∫ z, ∫ η, P₂ z η ∂volume ∂torusMeasure)
    (∫ z, ∫ η, P₃ z η ∂volume ∂torusMeasure) 0 0

/-- Exact directional derivative of $s \mapsto \{X, Y\}_E(m + s v)$ at $s = 0$ along any
constant-density regular variation $v$ with $v.1 = 0$ (`manuscript.tex:238`). -/
theorem hasDerivAt_centeredBracketCovec_constDensity (ε : ℝ) {B : Torus2 → ℝ}
    (hB : IsSmoothTorus B) {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2}
    (hvField : IsSmoothTorusVec vField) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {v : AmbientTriple} (hv : IsRegularAmbient v) (hv1 : v.1 = 0)
    {X Y : SemidirectAlg} (hX : IsRegularCovec X) (hY : IsRegularCovec Y) :
    let m : AmbientTriple := (fun _ ↦ n₀, vField, ϱ)
    HasDerivAt (fun s : ℝ ↦ centeredBracketCovec ε B X Y (m + s • v))
      (sStarPairing (dMomentTransformInv m v)
          (semidirectLieBracket ε B (centeredPullbackCovec m X) (centeredPullbackCovec m Y)) +
        sStarPairing (momentTransformInv m)
          (semidirectLieBracket ε B (dCenteredPullbackCovec m v X) (centeredPullbackCovec m Y)) +
        sStarPairing (momentTransformInv m)
          (semidirectLieBracket ε B (centeredPullbackCovec m X) (dCenteredPullbackCovec m v Y)))
      0 := by
  intro m
  have hm : IsRegularAmbient m := (isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const n₀, hvField, hϱ⟩
  have hv' := (isRegularAmbient_iff v).mp hv
  let du : Torus2 → Vec2 := fun w ↦ n₀⁻¹ • v.2.1 w
  let mk₂ : SemidirectAlg → FluidAlg := fun Z ↦
    (fun z ↦ ⟪du z, velVecMoment (velGrad (fun w η ↦ n₀⁻¹ * Z.2 w η)) v.2.2 z⟫_ℝ, 0)
  have hmk₂ : ∀ {Z}, IsRegularCovec Z → IsSmoothFluid (mk₂ Z) := fun hZ ↦
    (isSmoothFluid_iff _).mpr ⟨(hv'.2.1.const_smul n₀⁻¹).inner_fun (isSmoothTorusVec_velGradMoment
      (((isRegularCovec_iff _).mp hZ).2.2.const_mul n₀⁻¹) hv'.2.2), isSmoothTorusVec_const 0⟩
  have hfl_of : ∀ {Z : SemidirectAlg}, IsRegularCovec Z → IsSmoothFluid Z.1 := fun hZ ↦ by
    have hZ' := (isRegularCovec_iff _).mp hZ; exact (isSmoothFluid_iff _).mpr ⟨hZ'.1, hZ'.2.1⟩
  have hfl := hasDerivAt_sStarPairing_fluid_poly ε hB
    ((isRegularAmbient_iff ((fun _ ↦ n₀), vField, (0 : PhaseFn))).mpr
      ⟨isSmoothTorus_const n₀, hvField, isSchwartzPhase_zero⟩)
    ((isRegularAmbient_iff ((0 : Torus2 → ℝ), v.2.1, (0 : PhaseFn))).mpr
      ⟨isSmoothTorus_const 0, hv'.2.1, isSchwartzPhase_zero⟩)
    (hfl_of (hX.centeredPullbackCovec hm (fun _ ↦ hn₀)))
    (hfl_of (isRegularCovec_dCenteredPullbackCovec hm (fun _ ↦ hn₀) hv hX)) (hmk₂ hX)
    (hfl_of (hY.centeredPullbackCovec hm (fun _ ↦ hn₀)))
    (hfl_of (isRegularCovec_dCenteredPullbackCovec hm (fun _ ↦ hn₀) hv hY)) (hmk₂ hY)
  have hsum := hfl.add (hasDerivAt_kinPairing_curve ε hB hn₀ hvField hϱ hv hv1 hX hY)
  convert hsum using 1
  · ext s
    have hms := hm.add (hv.smul s)
    have hmne : ∀ w, (m + s • v).1 w ≠ 0 := fun w ↦ by simp [m, hv1, hn₀]
    have hX_poly := centeredPullbackCovec_fluid_poly (vField := vField) hn₀ hϱ hv hv1 hX s
    have hY_poly := centeredPullbackCovec_fluid_poly (vField := vField) hn₀ hϱ hv hv1 hY s
    dsimp only [Pi.add_apply, mk₂, du, m]
    rw [centeredBracketCovec_eq_sStarBracketCovec ε hB hms hmne hX hY,
      sStarBracketCovec_eq_sStarPairing_semidirectLieBracket,
      ← hX_poly, ← hY_poly, sStarPairing_def, sStarPairing_def]
    simp only [semidirectLieBracket_def, momentTransformInv_def, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      mul_zero, integral_zero, add_zero, m, hv1]
  · simp only [sStarPairing_def, semidirectLieBracket_def, dMomentTransformInv_def,
      momentTransformInv_def, hv1, Pi.zero_apply, mul_zero, integral_zero, add_zero, zero_add, m]
    ring

/-- Jacobi identity for `centeredBracketCovec` at constant density $n_0 \neq 0$ along
divergence-free covector directions (`manuscript.tex:238`). -/
theorem centeredBracketCovec_constDensity_jacobi (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hvField : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) {X Y W : SemidirectAlg}
    (hX : IsRegularCovec X) (hY : IsRegularCovec Y) (hW : IsRegularCovec W)
    (hdivX : ∀ z, torusDiv X.1.2 z = 0) (hdivY : ∀ z, torusDiv Y.1.2 z = 0)
    (hdivW : ∀ z, torusDiv W.1.2 z = 0) :
    let m : AmbientTriple := (fun _ ↦ n₀, vField, ϱ)
    let vX := centeredPoissonMap ε B m X
    let vY := centeredPoissonMap ε B m Y
    let vW := centeredPoissonMap ε B m W
    deriv (fun s : ℝ ↦ centeredBracketCovec ε B X Y (m + s • vW)) 0 +
      deriv (fun s : ℝ ↦ centeredBracketCovec ε B Y W (m + s • vX)) 0 +
      deriv (fun s : ℝ ↦ centeredBracketCovec ε B W X (m + s • vY)) 0 = 0 := by
  intro m vX vY vW
  have hm : IsRegularAmbient m := (isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const n₀, hvField, hϱ⟩
  have hne : ∀ z, m.1 z ≠ 0 := fun _ ↦ hn₀
  have h1z : ∀ {Z : SemidirectAlg}, (∀ z, torusDiv Z.1.2 z = 0) →
      (centeredPoissonMap ε B m Z).1 = 0 := fun hdiv ↦ by
    ext z; rw [centeredPoissonMap_def]; dsimp only [m]; rw [torusDiv_const_smul, hdiv z]; simp
  have hvX1 := h1z hdivX; have hvY1 := h1z hdivY; have hvW1 := h1z hdivW
  have hvX_r := isRegularAmbient_centeredPoissonMap ε hB hm hne hX
  have hvY_r := isRegularAmbient_centeredPoissonMap ε hB hm hne hY
  have hvW_r := isRegularAmbient_centeredPoissonMap ε hB hm hne hW
  have hXb := hX.centeredPullbackCovec hm hne; have hYb := hY.centeredPullbackCovec hm hne
  have hWb := hW.centeredPullbackCovec hm hne
  have hterm : ∀ {A B' C : SemidirectAlg}, IsRegularCovec A → IsRegularCovec B' →
      IsRegularCovec C → (centeredPoissonMap ε B m A).1 = 0 →
      (centeredPoissonMap ε B m B').1 = 0 → (centeredPoissonMap ε B m C).1 = 0 →
      deriv (fun s : ℝ ↦ centeredBracketCovec ε B A B' (m + s • centeredPoissonMap ε B m C)) 0 =
        sStarPairing (momentTransformInv m)
          (semidirectLieBracket ε B
            (semidirectLieBracket ε B (centeredPullbackCovec m A) (centeredPullbackCovec m B'))
            (centeredPullbackCovec m C)) +
        sStarPairing (dMomentTransformInv m (centeredPoissonMap ε B m B'))
          (dCenteredPullbackCovec m (centeredPoissonMap ε B m C) A) -
        sStarPairing (dMomentTransformInv m (centeredPoissonMap ε B m A))
          (dCenteredPullbackCovec m (centeredPoissonMap ε B m C) B') := by
    intro A B' C hA hB' hC hA1 hB'1 hC1
    have hvC := isRegularAmbient_centeredPoissonMap ε hB hm hne hC
    rw [(hasDerivAt_centeredBracketCovec_constDensity ε hB hn₀ hvField hϱ hvC hC1 hA hB').deriv,
      sStarPairing_dMomentTransformInv_centeredPoissonMap ε hB hm hne hC
        ((hA.centeredPullbackCovec hm hne).semidirectLieBracket ε hB
          (hB'.centeredPullbackCovec hm hne)) hC1,
      ← sStarPairing_dMomentTransformInv_centeredPoissonMap ε hB hm hne hB'
        (isRegularCovec_dCenteredPullbackCovec hm hne hvC hA) hB'1,
      semidirectLieBracket_skew ε B (centeredPullbackCovec m A)
        (dCenteredPullbackCovec m (centeredPoissonMap ε B m C) B'),
      sStarPairing_neg_right,
      ← sStarPairing_dMomentTransformInv_centeredPoissonMap ε hB hm hne hA
        (isRegularCovec_dCenteredPullbackCovec hm hne hvC hB') hA1]; ring
  rw [hterm hX hY hW hvX1 hvY1 hvW1, hterm hY hW hX hvY1 hvW1 hvX1, hterm hW hX hY hvW1 hvX1 hvY1]
  have hm' := hm.momentTransformInv hne
  let T₁ := semidirectLieBracket ε B (semidirectLieBracket ε B
    (centeredPullbackCovec m X) (centeredPullbackCovec m Y)) (centeredPullbackCovec m W)
  let T₂ := semidirectLieBracket ε B (semidirectLieBracket ε B
    (centeredPullbackCovec m Y) (centeredPullbackCovec m W)) (centeredPullbackCovec m X)
  let T₃ := semidirectLieBracket ε B (semidirectLieBracket ε B
    (centeredPullbackCovec m W) (centeredPullbackCovec m X)) (centeredPullbackCovec m Y)
  have hXY := (hXb.semidirectLieBracket ε hB hYb).semidirectLieBracket ε hB hWb
  have hYW := (hYb.semidirectLieBracket ε hB hWb).semidirectLieBracket ε hB hXb
  have hWX := (hWb.semidirectLieBracket ε hB hXb).semidirectLieBracket ε hB hYb
  have hjac : sStarPairing (momentTransformInv m) T₁ + sStarPairing (momentTransformInv m) T₂ +
      sStarPairing (momentTransformInv m) T₃ = 0 := by
    rw [← sStarPairing_add_right hm' hXY hYW, ← sStarPairing_add_right hm' (hXY.add hYW) hWX]
    exact (congrArg (sStarPairing (momentTransformInv m))
      (semidirectLieBracket_jacobi ε hB hXb hYb hWb)).trans (sStarPairing_zero_right _)
  have hsX := sStarPairing_dMomentTransformInv_dCenteredPullbackCovec_symm hm hne
    hvY_r hvW_r hvY1 hvW1 hX
  have hsY := sStarPairing_dMomentTransformInv_dCenteredPullbackCovec_symm hm hne
    hvW_r hvX_r hvW1 hvX1 hY
  have hsW := sStarPairing_dMomentTransformInv_dCenteredPullbackCovec_symm hm hne
    hvX_r hvY_r hvX1 hvY1 hW
  linarith

/-- At constant density $n_0$, `centeredBracketCovec` on divergence-free covectors is independent
of the scalar first components (`manuscript.tex:399`). -/
theorem centeredBracketCovec_eq_of_divFree (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ)
    (vField : Torus2 → Vec2) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δF δG : SemidirectAlg} (hδF : IsRegularCovec δF) (hδG : IsRegularCovec δG)
    (hdivF : ∀ z, torusDiv δF.1.2 z = 0) (hdivG : ∀ z, torusDiv δG.1.2 z = 0)
    {ψF ψG : Torus2 → ℝ} (hψF : IsSmoothTorus ψF) (hψG : IsSmoothTorus ψG) :
    centeredBracketCovec ε B ((ψF, δF.1.2), δF.2) ((ψG, δG.1.2), δG.2)
        (fun _ ↦ n₀, vField, ϱ) =
      centeredBracketCovec ε B δF δG (fun _ ↦ n₀, vField, ϱ) := by
  have hδF' := (isRegularCovec_iff δF).mp hδF; have hδG' := (isRegularCovec_iff δG).mp hδG
  let rOf : SemidirectAlg → Torus2 → Vec2 := fun Z ↦
    -torusGrad (velMoment (fun w ξ ↦ n₀⁻¹ * Z.2 w ξ) ϱ) +
      velVecMoment (phaseSpatialGrad (fun w ξ ↦ n₀⁻¹ * Z.2 w ξ)) ϱ
  have hrOf : ∀ {Z}, IsRegularCovec Z → IsSmoothTorusVec (rOf Z) := fun hZ ↦
    ((((isRegularCovec_iff _).mp hZ).2.2.const_mul n₀⁻¹).isSmoothTorus_velMoment
        hϱ).torusGrad.neg.add
      (hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
        simpa only [phaseSpatialGrad_apply] using
          (((isRegularCovec_iff _).mp hZ).2.2.const_mul n₀⁻¹).phaseSpatialPartial i)
  have hkill : ∀ {u : Torus2 → ℝ} {V : Torus2 → Vec2}, IsSmoothTorus u → IsSmoothTorusVec V →
      (∀ z, torusDiv V z = 0) → (∫ z, ⟪V z, torusGrad u z⟫_ℝ ∂torusMeasure) = 0 :=
    fun {u V} hu hV hdiv ↦ by
      rw [show (fun z ↦ ⟪V z, torusGrad u z⟫_ℝ) = fun z ↦ ⟪torusGrad u z, V z⟫_ℝ from
        funext fun z ↦ real_inner_comm _ _]
      exact integral_torusGrad_inner_eq_zero_of_divFree hu hV hdiv
  have hT1 : ∀ {uF uG : Torus2 → ℝ}, IsSmoothTorus uF → IsSmoothTorus uG →
      (∫ z, (⟪δF.1.2 z, torusGrad uG z + rOf δG z⟫_ℝ -
          ⟪δG.1.2 z, torusGrad uF z + rOf δF z⟫_ℝ) * n₀ ∂torusMeasure) =
        ∫ z, (⟪δF.1.2 z, rOf δG z⟫_ℝ - ⟪δG.1.2 z, rOf δF z⟫_ℝ) * n₀ ∂torusMeasure :=
    fun {uF uG} huF huG ↦ by
      have hrest := ((hδF'.2.1.inner_fun (hrOf hδG)).sub_fun
        (hδG'.2.1.inner_fun (hrOf hδF))).mul_fun (isSmoothTorus_const n₀)
      have h1 := (hδF'.2.1.inner_fun huG.torusGrad).const_mul n₀
      have h2 := (hδG'.2.1.inner_fun huF.torusGrad).const_mul n₀
      rw [show (fun z ↦ (⟪δF.1.2 z, torusGrad uG z + rOf δG z⟫_ℝ -
            ⟪δG.1.2 z, torusGrad uF z + rOf δF z⟫_ℝ) * n₀) =
          fun z ↦ (⟪δF.1.2 z, rOf δG z⟫_ℝ - ⟪δG.1.2 z, rOf δF z⟫_ℝ) * n₀ +
            (n₀ * ⟪δF.1.2 z, torusGrad uG z⟫_ℝ - n₀ * ⟪δG.1.2 z, torusGrad uF z⟫_ℝ) from
          funext fun z ↦ by simp only [inner_add_right]; ring,
        integral_add hrest.integrable (h1.sub_fun h2).integrable,
        integral_sub h1.integrable h2.integrable, integral_const_mul, integral_const_mul,
        hkill huG hδF'.2.1 hdivF, hkill huF hδG'.2.1 hdivG]; ring
  have hT1_F := hT1 hψF hψG; have hT1_0 := hT1 hδF'.1 hδG'.1
  have hr : ∀ a b c : Vec2, a - b + c = a + (-b + c) := fun _ _ _ ↦ by abel
  have hre : ∀ uF uG,
      (fun z ↦ (⟪δF.1.2 z, torusGrad uG z -
          torusGrad (velMoment (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ) ϱ) z +
          velVecMoment (phaseSpatialGrad (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ)) ϱ z⟫_ℝ -
        ⟪δG.1.2 z, torusGrad uF z -
          torusGrad (velMoment (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ) ϱ) z +
          velVecMoment (phaseSpatialGrad (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ)) ϱ z⟫_ℝ) * n₀) =
      fun z ↦ (⟪δF.1.2 z, torusGrad uG z + rOf δG z⟫_ℝ -
        ⟪δG.1.2 z, torusGrad uF z + rOf δF z⟫_ℝ) * n₀ := fun uF uG ↦ by
    ext z; dsimp only [rOf, Pi.add_apply, Pi.neg_apply]; rw [hr, hr]
  have h1_eq : (∫ z, (⟪δF.1.2 z, torusGrad ψG z -
        torusGrad (velMoment (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ) ϱ) z +
        velVecMoment (phaseSpatialGrad (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ)) ϱ z⟫_ℝ -
      ⟪δG.1.2 z, torusGrad ψF z -
        torusGrad (velMoment (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ) ϱ) z +
        velVecMoment (phaseSpatialGrad (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ)) ϱ z⟫_ℝ) * n₀
      ∂torusMeasure) =
      ∫ z, (⟪δF.1.2 z, torusGrad δG.1.1 z -
        torusGrad (velMoment (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ) ϱ) z +
        velVecMoment (phaseSpatialGrad (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ)) ϱ z⟫_ℝ -
      ⟪δG.1.2 z, torusGrad δF.1.1 z -
        torusGrad (velMoment (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ) ϱ) z +
        velVecMoment (phaseSpatialGrad (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ)) ϱ z⟫_ℝ) * n₀
      ∂torusMeasure := by
    rw [hre ψF ψG, hre δF.1.1 δG.1.1, hT1_F, hT1_0]
  simp only [centeredBracketCovec_def]; rw [h1_eq]

/-- Explicit `HasDerivAt` for the induced QNVP bracket `qnvpBracketCovec` along the QNVP
Hamiltonian flow direction `qnvpPoissonMap` (`manuscript.tex:330, 400`). -/
theorem hasDerivAt_qnvpBracketCovec (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hvField : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) {δF δG δH : SemidirectAlg}
    (hδF : IsRegularCovec δF) (hδG : IsRegularCovec δG) (hδH : IsRegularCovec δH)
    (hδF_cov : IsSlowManifoldCovec δF) (hδG_cov : IsSlowManifoldCovec δG)
    (hδH_cov : IsSlowManifoldCovec δH) :
    let m : AmbientTriple := (fun _ ↦ n₀, vField, ϱ)
    let δFtilde := slowManifoldCovecExtension ε B n₀ vField ϱ δF
    let δGtilde := slowManifoldCovecExtension ε B n₀ vField ϱ δG
    let vH := qnvpPoissonMap ε B n₀ vField ϱ δH
    HasDerivAt
      (fun s : ℝ ↦ qnvpBracketCovec ε B δF δG n₀ (vField + s • vH.2.1) (ϱ + s • vH.2.2))
      (sStarPairing (dMomentTransformInv m vH)
          (semidirectLieBracket ε B (centeredPullbackCovec m δFtilde)
            (centeredPullbackCovec m δGtilde)) +
        sStarPairing (momentTransformInv m)
          (semidirectLieBracket ε B (dCenteredPullbackCovec m vH δFtilde)
            (centeredPullbackCovec m δGtilde)) +
        sStarPairing (momentTransformInv m)
          (semidirectLieBracket ε B (centeredPullbackCovec m δFtilde)
            (dCenteredPullbackCovec m vH δGtilde))) 0 := by
  intro m δFtilde δGtilde vH
  have hvH_reg := isRegularAmbient_qnvpPoissonMap ε hB hn₀ hvField hϱ hδH
  have hvH1 := qnvpPoissonMap_density_eq_zero ε B n₀ vField ϱ hδH_cov
  have hFext := hδF.slowManifoldCovecExtension ε hB hn₀ hvField hϱ
  have hGext := hδG.slowManifoldCovecExtension ε hB hn₀ hvField hϱ
  have hdivF := ((isSlowManifoldCovec_iff _).mp hδF_cov).2
  have hdivG := ((isSlowManifoldCovec_iff _).mp hδG_cov).2
  have hcurve : (fun s : ℝ ↦ qnvpBracketCovec ε B δF δG n₀ (vField + s • vH.2.1) (ϱ + s • vH.2.2)) =
      fun s : ℝ ↦ centeredBracketCovec ε B δFtilde δGtilde (m + s • vH) := by
    ext s
    have hms_eq : m + s • vH = (fun _ ↦ n₀, vField + s • vH.2.1, ϱ + s • vH.2.2) := by
      refine Prod.ext ?_ (Prod.ext rfl rfl)
      ext z; dsimp only [m, vH, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
      rw [hvH1]; simp
    have hvs : IsSmoothTorusVec (vField + s • vH.2.1) :=
      hvField.add (((isRegularAmbient_iff _).mp hvH_reg).2.1.const_smul s)
    have hϱs : IsSchwartzPhase (ϱ + s • vH.2.2) :=
      hϱ.add (((isRegularAmbient_iff _).mp hvH_reg).2.2.smul s)
    have hF1_s := ((isRegularCovec_iff _).mp (hδF.slowManifoldCovecExtension ε hB hn₀ hvs hϱs)).1
    have hG1_s := ((isRegularCovec_iff _).mp (hδG.slowManifoldCovecExtension ε hB hn₀ hvs hϱs)).1
    have hF1 := ((isRegularCovec_iff _).mp hFext).1
    have hG1 := ((isRegularCovec_iff _).mp hGext).1
    rw [slowManifoldCovecExtension_def] at hF1_s hG1_s hF1 hG1
    rw [hms_eq, ← qnvpBracketCovec_eq_centeredBracketCovec_extension ε hB hn₀ hvs hϱs hδF hδG
        hδF_cov hδG_cov]
    dsimp only [δFtilde, δGtilde]
    rw [slowManifoldCovecExtension_def, slowManifoldCovecExtension_def,
      slowManifoldCovecExtension_def, slowManifoldCovecExtension_def,
      centeredBracketCovec_eq_of_divFree ε B n₀ _ hϱs hδF hδG hdivF hdivG hF1_s hG1_s,
      centeredBracketCovec_eq_of_divFree ε B n₀ _ hϱs hδF hδG hdivF hdivG hF1 hG1]
  rw [hcurve]
  exact hasDerivAt_centeredBracketCovec_constDensity ε hB hn₀ hvField hϱ hvH_reg hvH1 hFext hGext

/-- **Proposition 1 (Jacobi Identity for $\{\cdot, \cdot\}_\Sigma$)**
(`PD_proposition`, `manuscript.tex:330, 400`): the induced QNVP bracket `qnvpBracketCovec`
satisfies the Jacobi identity along its Hamiltonian vector fields `qnvpPoissonMap`, with each
directional derivative achieved via `hasDerivAt_qnvpBracketCovec`. -/
theorem qnvpBracketCovec_jacobi (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hvField : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) {δF δG δH : SemidirectAlg}
    (hδF : IsRegularCovec δF) (hδG : IsRegularCovec δG) (hδH : IsRegularCovec δH)
    (hδF_cov : IsSlowManifoldCovec δF) (hδG_cov : IsSlowManifoldCovec δG)
    (hδH_cov : IsSlowManifoldCovec δH) :
    let vF := qnvpPoissonMap ε B n₀ vField ϱ δF
    let vG := qnvpPoissonMap ε B n₀ vField ϱ δG
    let vH := qnvpPoissonMap ε B n₀ vField ϱ δH
    deriv (fun s : ℝ ↦ qnvpBracketCovec ε B δF δG n₀ (vField + s • vH.2.1) (ϱ + s • vH.2.2)) 0 +
      deriv (fun s : ℝ ↦ qnvpBracketCovec ε B δG δH n₀ (vField + s • vF.2.1) (ϱ + s • vF.2.2)) 0 +
      deriv (fun s : ℝ ↦ qnvpBracketCovec ε B δH δF n₀ (vField + s • vG.2.1) (ϱ + s • vG.2.2)) 0 =
      0 := by
  intro vF vG vH
  let m : AmbientTriple := (fun _ ↦ n₀, vField, ϱ)
  have hFext := hδF.slowManifoldCovecExtension ε hB hn₀ hvField hϱ
  have hGext := hδG.slowManifoldCovecExtension ε hB hn₀ hvField hϱ
  have hHext := hδH.slowManifoldCovecExtension ε hB hn₀ hvField hϱ
  have heq : ∀ {A B' C : SemidirectAlg}, IsRegularCovec A → IsRegularCovec B' → IsRegularCovec C →
      IsSlowManifoldCovec A → IsSlowManifoldCovec B' → IsSlowManifoldCovec C →
      deriv (fun s : ℝ ↦ qnvpBracketCovec ε B A B' n₀
          (vField + s • (qnvpPoissonMap ε B n₀ vField ϱ C).2.1)
          (ϱ + s • (qnvpPoissonMap ε B n₀ vField ϱ C).2.2)) 0 =
        deriv (fun s : ℝ ↦ centeredBracketCovec ε B
          (slowManifoldCovecExtension ε B n₀ vField ϱ A)
          (slowManifoldCovecExtension ε B n₀ vField ϱ B')
          (m + s • centeredPoissonMap ε B m
            (slowManifoldCovecExtension ε B n₀ vField ϱ C))) 0 := by
    intro A B' C hA hB' hC hAc hBc hCc
    simp_rw [show centeredPoissonMap ε B m (slowManifoldCovecExtension ε B n₀ vField ϱ C) =
        qnvpPoissonMap ε B n₀ vField ϱ C from (qnvpPoissonMap_def _ _ _ _ _ _).symm]
    exact (hasDerivAt_qnvpBracketCovec ε hB hn₀ hvField hϱ hA hB' hC hAc hBc hCc).deriv.trans
      (hasDerivAt_centeredBracketCovec_constDensity ε hB hn₀ hvField hϱ
        (isRegularAmbient_qnvpPoissonMap ε hB hn₀ hvField hϱ hC)
        (qnvpPoissonMap_density_eq_zero ε B n₀ vField ϱ hCc)
        (hA.slowManifoldCovecExtension ε hB hn₀ hvField hϱ)
        (hB'.slowManifoldCovecExtension ε hB hn₀ hvField hϱ)).deriv.symm
  rw [heq hδF hδG hδH hδF_cov hδG_cov hδH_cov, heq hδG hδH hδF hδG_cov hδH_cov hδF_cov,
    heq hδH hδF hδG hδH_cov hδF_cov hδG_cov]
  exact centeredBracketCovec_constDensity_jacobi ε hB hn₀ hvField hϱ hFext hGext hHext
    (by simpa [slowManifoldCovecExtension_def] using ((isSlowManifoldCovec_iff _).mp hδF_cov).2)
    (by simpa [slowManifoldCovecExtension_def] using ((isSlowManifoldCovec_iff _).mp hδG_cov).2)
    (by simpa [slowManifoldCovecExtension_def] using ((isSlowManifoldCovec_iff _).mp hδH_cov).2)

end Papers.arxiv_2506_21415
