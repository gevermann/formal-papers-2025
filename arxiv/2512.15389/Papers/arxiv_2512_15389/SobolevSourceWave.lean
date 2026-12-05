module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fraser Aidan Kelvin Sanders, "Contact
   geometry in infinite dimensions", arXiv:2512.15389, https://arxiv.org/abs/2512.15389.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15389.CosymplecticCocontact
public import Papers.arxiv_2512_15389.SobolevWave

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed

/-!
# Cosymplectic and Cocontact Wave Equations with Source Terms (Sections 6.1.1 and 6.2)

This module formalizes Examples 6.5 and 6.9 of Section 6 (`930_Cosymplectic_structure.tex`,
lines 39–107 and 174–183) of Fraser A.K. Sanders, *Contact geometry in infinite dimensions*
(`arXiv:2512.15389`), on the canonical Banach Sobolev space `W_2^2(ℝ)` under standard Lean axioms:

- **Section 6.1.1 (Example 6.5: Wave Equation with Source Term)**:
  - The cosymplectic structure `(dt, ω)` on `ℝ × W_2^2(ℝ) × W_2^2(ℝ)` and its Reeb vector field
    `R = ∂/∂t`.
  - The general source Hamiltonian `H(t, q, p) = U(t, q, p) + ½ ∫ (q')² + ½ ∫ p²`, exact
    characterization of the evolution vector field `♭_{θ,ω}(E_H) = dH + (1 - R(H)) θ`, and the
    resulting PDE `q_{tt} = q_{xx} - f^U + ∂_t g^U`.
  - Special Case 1: Quadratic source `U(t, q) = ½ ∫ (q - u(t))² dx` yielding
    `q_{tt} = q_{xx} - q + u(t)`.
  - Special Case 2: Linear source `U_s(t, q) = s ∫ q u(t) dx` yielding `q_{tt} = q_{xx} - s u(t)`,
    together with a counterexample (`cosymplectic_linearSource_sign_counterexample`) refuting the
    literal `+ u(t)` sign in Example 6.5 (line 106) for `s = 1`, and the sharp repair `s = -1`.
- **Section 6.2 (Example 6.9: Damped Wave Equation with Source Term)**:
  - The cocontact structure `(dt, dz - ∫ p dq)` on `ℝ × ℝ × W_2^2(ℝ) × W_2^2(ℝ)` and its `t`- and
    `z`-Reeb vector fields `R_t = ∂/∂t`, `R_z = ∂/∂z`.
  - The Hamiltonian `H_s(t, z, q, p) = κ z + s ∫ q u(t) dx + ½ ∫ (q')² + ½ ∫ p²`, exact
    characterization of the cocontact Hamiltonian equation, integral-curve PDE
    `q_{tt} = q_{xx} - κ q_t - s u(t)`, a counterexample
    (`cocontact_dampedWave_sign_counterexample`) refuting the literal `+ u(t)` sign for `s = 1`
    (line 182), and the sharp repair `s = -1`.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Submodule TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2512_15389

/-! ### Helper: Smooth 1-Forms on Normed Model Spaces -/

private def sourceSmoothFormOfContDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (f : V → (V [⋀^Fin k]→L[ℝ] ℝ)) (hf : ContDiff ℝ ∞ f) :
    SmoothForm 𝓘(ℝ, V) V ℝ k := by
  let f' : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin k]→L[ℝ] ℝ :=
    fun x ↦ (f x).compContinuousLinearMap (NormedSpace.fromTangentSpace x).toContinuousLinearMap
  refine ⟨f', (mem_smoothBundleForms (I := 𝓘(ℝ, V)) (M := V) (F := ℝ) (k := k) (φ := f')).2 ?_⟩
  rw [isSmoothBundleForm_def]
  intro x
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  change ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V [⋀^Fin k]→L[ℝ] ℝ) ∞
    (fun y ↦ ContinuousAlternatingMap.inCoordinates V ℝ
      (E₁ := TangentSpace 𝓘(ℝ, V)) (E₂ := Bundle.Trivial V ℝ) x y x y (f' y)) x
  have hcoord : (fun y : V ↦ ContinuousAlternatingMap.inCoordinates V ℝ
      (E₁ := TangentSpace 𝓘(ℝ, V)) (E₂ := Bundle.Trivial V ℝ) x y x y (f' y)) = f := by
    funext y; ext v
    simp only [f', ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization V ℝ (trivializationAt ℝ (Trivial V ℝ) x),
      Bundle.Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space]
    rfl
  rw [hcoord]
  exact hf.contMDiff.contMDiffAt

private theorem source_mextDeriv_smoothFormOfContDiff_pair {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : V → (V [⋀^Fin 1]→L[ℝ] ℝ)) (hf : ContDiff ℝ ∞ f) (x v w : V) :
    mextDeriv (sourceSmoothFormOfContDiff f hf).1 x ![v, w] =
      fderiv ℝ (fun y ↦ f y (fun _ ↦ w)) x v - fderiv ℝ (fun y ↦ f y (fun _ ↦ v)) x w := by
  have heq : (sourceSmoothFormOfContDiff f hf).1 = f := by funext y; ext u; rfl
  rw [mextDeriv_eq_extDeriv, heq]
  exact extDeriv_apply_pair_of_differentiableAt (hf.differentiable (by simp) x) v w

/-! ### Part 1: Section 6.1.1 (Example 6.5) — Cosymplectic Wave Equation with Source Term -/

section CosymplecticWaveEquation

/-- Extended phase space `ℝ × W_2^2(ℝ) × W_2^2(ℝ)` for the cosymplectic wave equation with source
term, with coordinates `(t, q, p)`. -/
abbrev CosymplecticWaveSpace : Type :=
  ℝ × SobolevW22 × SobolevW22

/-- Time 1-form `θ = dt` on `ℝ × W_2^2(ℝ) × W_2^2(ℝ)`. -/
def cosymplecticWaveTheta : SmoothForm 𝓘(ℝ, CosymplecticWaveSpace) CosymplecticWaveSpace ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ CosymplecticWaveSpace ℝ 0
    (ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22)))

theorem cosymplecticWaveTheta_apply (x : CosymplecticWaveSpace)
    (v : TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x) :
    cosymplecticWaveTheta.1 x ![v] = (NormedSpace.fromTangentSpace x v).1 := by
  simp [cosymplecticWaveTheta]

theorem isClosed_cosymplecticWaveTheta : cosymplecticWaveTheta.IsClosed :=
  SmoothForm.isClosed_const _

/-- Constant alternating 2-form `ω((t̂, q̂, p̂), (t̃, q̃, p̃)) = ⟪q̂, p̃⟫_{L²} - ⟪p̂, q̃⟫_{L²}`. -/
private def cosymplecticWaveOmegaAlt : CosymplecticWaveSpace [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.mkContinuous
    { toFun := fun v ↦
        sobolevL2Pairing (v 0).2.1 (v 1).2.2 - sobolevL2Pairing (v 1).2.1 (v 0).2.2
      map_update_add' := fun v i a b ↦ by
        fin_cases i <;> simp [map_add, sub_eq_add_neg] <;> ring
      map_update_smul' := fun v i c a ↦ by
        fin_cases i <;> simp [map_smul] <;> ring
      map_eq_zero_of_eq' := fun v i j hij hne ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · change v 0 = v 1 at hij
          rw [hij, sub_self]
        · change v 1 = v 0 at hij
          rw [hij, sub_self]
        · exact absurd rfl hne }
    (2 * ‖sobolevL2Pairing‖)
    (fun v ↦ by
      have h0 : ‖(v 0).2.1‖ ≤ ‖v 0‖ := le_trans (le_max_left _ _) (le_max_right _ _)
      have h1 : ‖(v 1).2.2‖ ≤ ‖v 1‖ := le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 : ‖(v 1).2.1‖ ≤ ‖v 1‖ := le_trans (le_max_left _ _) (le_max_right _ _)
      have h3 : ‖(v 0).2.2‖ ≤ ‖v 0‖ := le_trans (le_max_right _ _) (le_max_right _ _)
      have b1 : ‖sobolevL2Pairing (v 0).2.1 (v 1).2.2‖ ≤ ‖sobolevL2Pairing‖ * ‖v 0‖ * ‖v 1‖ := by
        calc ‖sobolevL2Pairing (v 0).2.1 (v 1).2.2‖
            ≤ ‖sobolevL2Pairing‖ * ‖(v 0).2.1‖ * ‖(v 1).2.2‖ := sobolevL2Pairing.le_opNorm₂ _ _
          _ ≤ ‖sobolevL2Pairing‖ * ‖v 0‖ * ‖v 1‖ := by gcongr
      have b2 : ‖sobolevL2Pairing (v 1).2.1 (v 0).2.2‖ ≤ ‖sobolevL2Pairing‖ * ‖v 0‖ * ‖v 1‖ := by
        calc ‖sobolevL2Pairing (v 1).2.1 (v 0).2.2‖
            ≤ ‖sobolevL2Pairing‖ * ‖(v 1).2.1‖ * ‖(v 0).2.2‖ := sobolevL2Pairing.le_opNorm₂ _ _
          _ ≤ ‖sobolevL2Pairing‖ * ‖v 1‖ * ‖v 0‖ := by gcongr
          _ = ‖sobolevL2Pairing‖ * ‖v 0‖ * ‖v 1‖ := by ring
      calc ‖sobolevL2Pairing (v 0).2.1 (v 1).2.2 - sobolevL2Pairing (v 1).2.1 (v 0).2.2‖
          ≤ ‖sobolevL2Pairing (v 0).2.1 (v 1).2.2‖ + ‖sobolevL2Pairing (v 1).2.1 (v 0).2.2‖ :=
            norm_sub_le _ _
        _ ≤ ‖sobolevL2Pairing‖ * ‖v 0‖ * ‖v 1‖ + ‖sobolevL2Pairing‖ * ‖v 0‖ * ‖v 1‖ :=
            add_le_add b1 b2
        _ = 2 * ‖sobolevL2Pairing‖ * ∏ i : Fin 2, ‖v i‖ := by
            rw [Fin.prod_univ_two]; ring)

/-- Section 6.1.1: The pullback symplectic 2-form
`ω((t̂, q̂, p̂), (t̃, q̃, p̃)) = ∫_ℝ (p̃ q̂ - p̂ q̃) dx` on `ℝ × W_2^2(ℝ) × W_2^2(ℝ)`. -/
def cosymplecticWaveOmega : SmoothTwoForm 𝓘(ℝ, CosymplecticWaveSpace) CosymplecticWaveSpace :=
  SmoothForm.const cosymplecticWaveOmegaAlt

theorem cosymplecticWaveOmega_eval₂ (x : CosymplecticWaveSpace)
    (v w : TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x) :
    cosymplecticWaveOmega.eval₂ x v w =
      ⟪sobolevValL (NormedSpace.fromTangentSpace x v).2.1,
        sobolevValL (NormedSpace.fromTangentSpace x w).2.2⟫_ℝ -
      ⟪sobolevValL (NormedSpace.fromTangentSpace x v).2.2,
        sobolevValL (NormedSpace.fromTangentSpace x w).2.1⟫_ℝ := by
  rw [SmoothBundleForm.eval₂_apply, cosymplecticWaveOmega, SmoothForm.const_toRoughForm]
  change sobolevL2Pairing (NormedSpace.fromTangentSpace x v).2.1
      (NormedSpace.fromTangentSpace x w).2.2 -
    sobolevL2Pairing (NormedSpace.fromTangentSpace x w).2.1
      (NormedSpace.fromTangentSpace x v).2.2 = _
  rw [sobolevL2Pairing_apply, sobolevL2Pairing_apply,
    real_inner_comm (sobolevValL (NormedSpace.fromTangentSpace x w).2.1)]

theorem isClosed_cosymplecticWaveOmega : cosymplecticWaveOmega.IsClosed :=
  SmoothForm.isClosed_const _

/-- Section 6.1.1: `(cosymplecticWaveTheta, cosymplecticWaveOmega)` is a cosymplectic structure
on `ℝ × W_2^2(ℝ) × W_2^2(ℝ)`. -/
theorem isCosymplectic_cosymplecticWave :
    IsCosymplectic cosymplecticWaveTheta cosymplecticWaveOmega := by
  refine ⟨?_, isClosed_cosymplecticWaveTheta, isClosed_cosymplecticWaveOmega⟩
  rw [isAlmostContact_iff_almostContactFlat_injective]
  refine ⟨?_, ?_⟩
  · rw [isPointwiseDegenerate_iff]
    intro x
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := CosymplecticWaveSpace) x
    refine ⟨e.symm (1, 0, 0), ?_, fun w ↦ ?_⟩
    · intro h0
      have h1 := congrArg (fun u ↦ (e u).1) h0
      simp [e] at h1
    · rw [cosymplecticWaveOmega_eval₂]
      simp [e]
  · intro x v₁ v₂ hflat
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := CosymplecticWaveSpace) x
    have hdiff : ∀ w : CosymplecticWaveSpace,
        almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega x (v₁ - v₂) (e.symm w) =
          0 := fun w ↦ by
      rw [map_sub]
      change almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega x v₁ (e.symm w) -
          almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega x v₂ (e.symm w) = 0
      rw [hflat, sub_self]
    have ht : (e (v₁ - v₂)).1 = 0 := by
      have h1 := hdiff (1, 0, 0)
      rw [almostContactFlat_apply, cosymplecticWaveOmega_eval₂, cosymplecticWaveTheta_apply,
        cosymplecticWaveTheta_apply] at h1
      simpa [e] using h1
    have hq : (e (v₁ - v₂)).2.1 = 0 := by
      apply sobolevValL_injective
      rw [map_zero]
      apply sobolevL2_eq_zero_of_forall_inner_sobolevValL_eq_zero
      intro w₂
      have h1 := hdiff (0, 0, w₂)
      rw [almostContactFlat_apply, cosymplecticWaveOmega_eval₂, cosymplecticWaveTheta_apply,
        cosymplecticWaveTheta_apply] at h1
      simpa [e] using h1
    have hp : (e (v₁ - v₂)).2.2 = 0 := by
      apply sobolevValL_injective
      rw [map_zero]
      apply sobolevL2_eq_zero_of_forall_inner_sobolevValL_eq_zero
      intro w₁
      have h1 := hdiff (0, w₁, 0)
      rw [almostContactFlat_apply, cosymplecticWaveOmega_eval₂, cosymplecticWaveTheta_apply,
        cosymplecticWaveTheta_apply] at h1
      simpa [e] using h1
    exact sub_eq_zero.1 (e.injective (by rw [map_zero]; exact Prod.ext ht (Prod.ext hq hp)))

/-- The Reeb vector field `R = ∂/∂t = (1, 0, 0)` of the cosymplectic wave space. -/
def cosymplecticWaveReeb (x : CosymplecticWaveSpace) :
    TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x :=
  (NormedSpace.fromTangentSpace x).symm (1, 0, 0)

theorem isAlmostContactReeb_cosymplecticWaveReeb :
    IsAlmostContactReeb cosymplecticWaveTheta cosymplecticWaveOmega cosymplecticWaveReeb := by
  rw [isAlmostContactReeb_iff]
  intro x
  refine ⟨by rw [cosymplecticWaveTheta_apply]; simp [cosymplecticWaveReeb], fun w ↦ ?_⟩
  rw [cosymplecticWaveOmega_eval₂]
  simp [cosymplecticWaveReeb]

theorem cosymplecticWaveReeb_eq_almostContactReeb :
    cosymplecticWaveReeb = almostContactReeb cosymplecticWaveTheta cosymplecticWaveOmega :=
  isCosymplectic_cosymplecticWave.toIsAlmostContact.eq_almostContactReeb
    isAlmostContactReeb_cosymplecticWaveReeb

/-- Section 6.1.1: General source Hamiltonian
`H(t, q, p) = U(t, q, p) + ½ ∫ (q')² + ½ ∫ p²`. -/
def cosymplecticWaveHamiltonian (U : CosymplecticWaveSpace → ℝ)
    (x : CosymplecticWaveSpace) : ℝ :=
  U x + waveEnergy x.2

/-- Section 6.1.1: Pointwise equivalence for the cosymplectic evolution equation
`♭_{θ,ω}(E_H) = dH + (1 - R(H)) θ` when `dU^Q` and `dU^P` are represented in `L²(ℝ)` by
`fU` and `gU`. -/
theorem cosymplecticWave_evolution_at_iff (U : CosymplecticWaveSpace → ℝ)
    (x : CosymplecticWaveSpace) (hU : DifferentiableAt ℝ U x)
    (fU gU : SobolevL2)
    (hfU : ∀ dq : SobolevW22, fderiv ℝ U x (0, dq, 0) = ⟪fU, sobolevValL dq⟫_ℝ)
    (hgU : ∀ dp : SobolevW22, fderiv ℝ U x (0, 0, dp) = ⟪gU, sobolevValL dp⟫_ℝ)
    (v : TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x) :
    almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega x v =
        mvfderiv 𝓘(ℝ, CosymplecticWaveSpace) (cosymplecticWaveHamiltonian U) x +
          (1 - mvfderiv 𝓘(ℝ, CosymplecticWaveSpace) (cosymplecticWaveHamiltonian U) x
              (almostContactReeb cosymplecticWaveTheta cosymplecticWaveOmega x)) •
            SmoothForm.degreeOneEquiv cosymplecticWaveTheta x ↔
      (NormedSpace.fromTangentSpace x v).1 = 1 ∧
      sobolevValL (NormedSpace.fromTangentSpace x v).2.1 = sobolevValL x.2.2 + gU ∧
      sobolevValL (NormedSpace.fromTangentSpace x v).2.2 = sobolevDeriv2L x.2.1 - fU := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := CosymplecticWaveSpace) x
  let v' : CosymplecticWaveSpace := e v
  rw [← cosymplecticWaveReeb_eq_almostContactReeb]
  have hdH : ∀ w : CosymplecticWaveSpace,
      fderiv ℝ (cosymplecticWaveHamiltonian U) x w =
        w.1 * fderiv ℝ U x (1, 0, 0) +
          ⟪fU - sobolevDeriv2L x.2.1, sobolevValL w.2.1⟫_ℝ +
          ⟪gU + sobolevValL x.2.2, sobolevValL w.2.2⟫_ℝ := by
    intro w
    have hE : HasFDerivAt (fun y : CosymplecticWaveSpace ↦ waveEnergy y.2)
        ((fderiv ℝ waveEnergy x.2).comp (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))
        x :=
      (contDiff_waveEnergy.differentiable (by simp) x.2).hasFDerivAt.comp x
        (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).hasFDerivAt
    have hsum : HasFDerivAt (cosymplecticWaveHamiltonian U)
        (fderiv ℝ U x +
          (fderiv ℝ waveEnergy x.2).comp (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))
        x := hU.hasFDerivAt.add hE
    rw [hsum.fderiv]
    change fderiv ℝ U x w + fderiv ℝ waveEnergy x.2 w.2 = _
    have hUw : fderiv ℝ U x w =
        w.1 * fderiv ℝ U x (1, 0, 0) + ⟪fU, sobolevValL w.2.1⟫_ℝ + ⟪gU, sobolevValL w.2.2⟫_ℝ := by
      have hw : w = w.1 • (1, 0, 0) + (0, w.2.1, 0) + (0, 0, w.2.2) := by
        ext <;> simp
      conv_lhs => rw [hw]
      simp only [map_add, map_smul, smul_eq_mul, hfU, hgU]
    rw [hUw, fderiv_waveEnergy_apply_ibp, inner_sub_left, inner_add_left]
    ring
  have hRH : mvfderiv 𝓘(ℝ, CosymplecticWaveSpace) (cosymplecticWaveHamiltonian U) x
      (cosymplecticWaveReeb x) = fderiv ℝ U x (1, 0, 0) := by
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (cosymplecticWaveHamiltonian U) x (1, 0, 0) = _
    rw [hdH]
    simp
  rw [hRH]
  have hLHS : ∀ w : CosymplecticWaveSpace,
      almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega x v (e.symm w) =
        v'.1 * w.1 + ⟪sobolevValL v'.2.1, sobolevValL w.2.2⟫_ℝ -
          ⟪sobolevValL v'.2.2, sobolevValL w.2.1⟫_ℝ := by
    intro w
    rw [almostContactFlat_apply, cosymplecticWaveOmega_eval₂, cosymplecticWaveTheta_apply,
      cosymplecticWaveTheta_apply]
    simp only [e, v', ContinuousLinearEquiv.apply_symm_apply]
    ring
  have hRHS : ∀ w : CosymplecticWaveSpace,
      (mvfderiv 𝓘(ℝ, CosymplecticWaveSpace) (cosymplecticWaveHamiltonian U) x +
        (1 - fderiv ℝ U x (1, 0, 0)) •
          SmoothForm.degreeOneEquiv cosymplecticWaveTheta x) (e.symm w) =
        w.1 + ⟪fU - sobolevDeriv2L x.2.1, sobolevValL w.2.1⟫_ℝ +
          ⟪gU + sobolevValL x.2.2, sobolevValL w.2.2⟫_ℝ := by
    intro w
    change mvfderiv 𝓘(ℝ, CosymplecticWaveSpace) (cosymplecticWaveHamiltonian U) x (e.symm w) +
        (1 - fderiv ℝ U x (1, 0, 0)) *
          SmoothForm.degreeOneEquiv cosymplecticWaveTheta x (e.symm w) = _
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, cosymplecticWaveTheta_apply, mvfderiv_eq_fderiv]
    change fderiv ℝ (cosymplecticWaveHamiltonian U) x w +
        (1 - fderiv ℝ U x (1, 0, 0)) * w.1 = _
    rw [hdH w]
    ring
  constructor
  · intro heq
    have hpt : ∀ w : CosymplecticWaveSpace,
        v'.1 * w.1 + ⟪sobolevValL v'.2.1, sobolevValL w.2.2⟫_ℝ -
            ⟪sobolevValL v'.2.2, sobolevValL w.2.1⟫_ℝ =
          w.1 + ⟪fU - sobolevDeriv2L x.2.1, sobolevValL w.2.1⟫_ℝ +
            ⟪gU + sobolevValL x.2.2, sobolevValL w.2.2⟫_ℝ := fun w ↦
      (hLHS w).symm.trans ((congrArg (fun f ↦ f (e.symm w)) heq).trans (hRHS w))
    refine ⟨by simpa using hpt (1, 0, 0), ?_, ?_⟩
    · apply sobolevL2_eq_of_forall_inner_sobolevValL_eq
      intro w₂
      have h1 := hpt (0, 0, w₂)
      rw [add_comm (sobolevValL x.2.2) gU]
      simpa using h1
    · apply sobolevL2_eq_of_forall_inner_sobolevValL_eq
      intro w₁
      have h1 := hpt (0, w₁, 0)
      simp only [mul_zero, map_zero, inner_zero_right, add_zero, zero_sub, zero_add] at h1
      have h2 : ⟪sobolevValL v'.2.2, sobolevValL w₁⟫_ℝ =
          -⟪fU - sobolevDeriv2L x.2.1, sobolevValL w₁⟫_ℝ := by linarith
      rw [h2, ← inner_neg_left, neg_sub]
  · rintro ⟨ht, hq, hp⟩
    apply ContinuousLinearMap.ext
    intro u
    calc almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega x v u
        = almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega x v (e.symm (e u)) :=
            congrArg _ (e.symm_apply_apply u).symm
      _ = v'.1 * (e u).1 + ⟪sobolevValL v'.2.1, sobolevValL (e u).2.2⟫_ℝ -
            ⟪sobolevValL v'.2.2, sobolevValL (e u).2.1⟫_ℝ := hLHS (e u)
      _ = (e u).1 + ⟪fU - sobolevDeriv2L x.2.1, sobolevValL (e u).2.1⟫_ℝ +
            ⟪gU + sobolevValL x.2.2, sobolevValL (e u).2.2⟫_ℝ := by
            rw [show v'.1 = 1 from ht,
              show sobolevValL v'.2.1 = sobolevValL x.2.2 + gU from hq,
              show sobolevValL v'.2.2 = sobolevDeriv2L x.2.1 - fU from hp,
              add_comm (sobolevValL x.2.2) gU, inner_sub_left, inner_sub_left]
            ring
      _ = (mvfderiv 𝓘(ℝ, CosymplecticWaveSpace) (cosymplecticWaveHamiltonian U) x +
            (1 - fderiv ℝ U x (1, 0, 0)) •
              SmoothForm.degreeOneEquiv cosymplecticWaveTheta x) (e.symm (e u)) :=
            (hRHS (e u)).symm
      _ = (mvfderiv 𝓘(ℝ, CosymplecticWaveSpace) (cosymplecticWaveHamiltonian U) x +
            (1 - fderiv ℝ U x (1, 0, 0)) •
              SmoothForm.degreeOneEquiv cosymplecticWaveTheta x) u :=
            congrArg _ (e.symm_apply_apply u)

/-- Section 6.1.1 (General Source Wave Equation along Integral Curves): If `γ(t) = (τ(t), q(t),
p(t))` is an integral curve of the evolution vector field with `L²`-represented source gradients
`fU(t)` and differentiable `gU(t)`, then `q_{tt} = q_{xx} - fU + ∂_t gU` in `L²(ℝ)`. -/
theorem cosymplecticWave_integral_curve_pde (U : CosymplecticWaveSpace → ℝ)
    (γ : ℝ → CosymplecticWaveSpace)
    (X : (x : CosymplecticWaveSpace) → TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x)
    (fU gU : ℝ → SobolevL2) (gU' : ℝ → SobolevL2)
    (hU : ∀ s : ℝ, DifferentiableAt ℝ U (γ s))
    (hfU : ∀ (s : ℝ) (dq : SobolevW22), fderiv ℝ U (γ s) (0, dq, 0) = ⟪fU s, sobolevValL dq⟫_ℝ)
    (hgU : ∀ (s : ℝ) (dp : SobolevW22), fderiv ℝ U (γ s) (0, 0, dp) = ⟪gU s, sobolevValL dp⟫_ℝ)
    (hgU_deriv : ∀ s : ℝ, HasDerivAt gU (gU' s) s)
    (hX : ∀ s : ℝ,
      almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega (γ s) (X (γ s)) =
        mvfderiv 𝓘(ℝ, CosymplecticWaveSpace) (cosymplecticWaveHamiltonian U) (γ s) +
          (1 - mvfderiv 𝓘(ℝ, CosymplecticWaveSpace) (cosymplecticWaveHamiltonian U) (γ s)
              (almostContactReeb cosymplecticWaveTheta cosymplecticWaveOmega (γ s))) •
            SmoothForm.degreeOneEquiv cosymplecticWaveTheta (γ s))
    (hγ : ∀ s : ℝ, HasDerivAt γ (NormedSpace.fromTangentSpace (γ s) (X (γ s))) s)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (γ s).1) 1 t ∧
    HasDerivAt (fun s ↦ deriv (fun u ↦ sobolevValL (γ u).2.1) s)
      (sobolevDeriv2L (γ t).2.1 - fU t + gU' t) t := by
  have hcomp : ∀ s : ℝ,
      (NormedSpace.fromTangentSpace (γ s) (X (γ s))).1 = 1 ∧
      sobolevValL (NormedSpace.fromTangentSpace (γ s) (X (γ s))).2.1 =
        sobolevValL (γ s).2.2 + gU s ∧
      sobolevValL (NormedSpace.fromTangentSpace (γ s) (X (γ s))).2.2 =
        sobolevDeriv2L (γ s).2.1 - fU s := fun s ↦
    (cosymplecticWave_evolution_at_iff U (γ s) (hU s) (fU s) (gU s)
      (hfU s) (hgU s) (X (γ s))).1 (hX s)
  have ht : HasDerivAt (fun s ↦ (γ s).1) 1 t := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22)).hasFDerivAt.comp_hasDerivAt
      t (hγ t)
    have h2 : HasDerivAt (fun s ↦ (γ s).1)
        (NormedSpace.fromTangentSpace (γ t) (X (γ t))).1 t := h1
    rwa [(hcomp t).1] at h2
  have hq : ∀ s : ℝ,
      HasDerivAt (fun u ↦ sobolevValL (γ u).2.1) (sobolevValL (γ s).2.2 + gU s) s := by
    intro s
    have h1 := ((sobolevValL.comp
      ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
        (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))).hasFDerivAt.comp_hasDerivAt s
          (hγ s))
    have h2 : HasDerivAt (fun u ↦ sobolevValL (γ u).2.1)
        (sobolevValL (NormedSpace.fromTangentSpace (γ s) (X (γ s))).2.1) s := h1
    rwa [(hcomp s).2.1] at h2
  have hp : HasDerivAt (fun s ↦ sobolevValL (γ s).2.2)
      (sobolevDeriv2L (γ t).2.1 - fU t) t := by
    have h1 := ((sobolevValL.comp
      ((ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22).comp
        (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))).hasFDerivAt.comp_hasDerivAt t
          (hγ t))
    have h2 : HasDerivAt (fun s ↦ sobolevValL (γ s).2.2)
        (sobolevValL (NormedSpace.fromTangentSpace (γ t) (X (γ t))).2.2) t := h1
    rwa [(hcomp t).2.2] at h2
  have hderiv_eq : (fun s ↦ deriv (fun u ↦ sobolevValL (γ u).2.1) s) =
      fun s ↦ sobolevValL (γ s).2.2 + gU s := funext fun s ↦ (hq s).deriv
  refine ⟨ht, ?_⟩
  rw [hderiv_eq]
  exact hp.add (hgU_deriv t)

/-! #### Special Case 1: Quadratic Source Potential `U(t, q) = ½ ∫ (q - u(t))² dx` -/

/-- Example 6.5 (lines 95–99): Quadratic source potential `U(t, q) = ½ ∫ (q - u(t))² dx`. -/
def quadraticSourcePotential (u : ℝ → SobolevW22) (x : CosymplecticWaveSpace) : ℝ :=
  (1 / 2 : ℝ) * ‖sobolevValL x.2.1 - sobolevValL (u x.1)‖ ^ 2

theorem fderiv_quadraticSourcePotential (u : ℝ → SobolevW22) (x : CosymplecticWaveSpace)
    (hu : DifferentiableAt ℝ u x.1) :
    DifferentiableAt ℝ (quadraticSourcePotential u) x ∧
    (∀ dq : SobolevW22,
      fderiv ℝ (quadraticSourcePotential u) x (0, dq, 0) =
        ⟪sobolevValL x.2.1 - sobolevValL (u x.1), sobolevValL dq⟫_ℝ) ∧
    (∀ dp : SobolevW22, fderiv ℝ (quadraticSourcePotential u) x (0, 0, dp) = 0) := by
  let g : CosymplecticWaveSpace → SobolevL2 := fun w ↦ sobolevValL w.2.1 - sobolevValL (u w.1)
  let L : CosymplecticWaveSpace →L[ℝ] SobolevL2 :=
    sobolevValL.comp ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
      (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22))) -
      (sobolevValL.comp (fderiv ℝ u x.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22))
  have hg1 : HasFDerivAt (fun w : CosymplecticWaveSpace ↦ sobolevValL w.2.1)
      (sobolevValL.comp ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
        (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))) x :=
    (sobolevValL.comp ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
      (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))).hasFDerivAt
  have hg2 : HasFDerivAt (fun w : CosymplecticWaveSpace ↦ sobolevValL (u w.1))
      ((sobolevValL.comp (fderiv ℝ u x.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22))) x :=
    (sobolevValL.hasFDerivAt.comp x.1 hu.hasFDerivAt).comp x
      (ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22)).hasFDerivAt
  have hg : HasFDerivAt g L x := hg1.sub hg2
  have hfun : quadraticSourcePotential u = fun w ↦ (1 / 2 : ℝ) * ⟪g w, g w⟫_ℝ := by
    funext w; simp [quadraticSourcePotential, g]
  have hU : HasFDerivAt (quadraticSourcePotential u) ((innerSL ℝ (g x)).comp L) x := by
    rw [hfun]
    have hraw := (hg.inner ℝ hg).const_mul (1 / 2 : ℝ)
    have hclm : ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (g x, g x)).comp (L.prod L)) =
        (innerSL ℝ (g x)).comp L := by
      apply ContinuousLinearMap.ext
      intro w
      change (1 / 2 : ℝ) * (⟪g x, L w⟫_ℝ + ⟪L w, g x⟫_ℝ) = ⟪g x, L w⟫_ℝ
      rw [real_inner_comm (L w)]
      ring
    exact hclm ▸ hraw
  refine ⟨hU.differentiableAt, fun dq ↦ ?_, fun dp ↦ ?_⟩
  · rw [hU.fderiv]
    simp [L, g, innerSL_apply_apply, inner_sub_left]
  · rw [hU.fderiv]
    simp [L, innerSL_apply_apply]

/-- Example 6.5 (lines 95–99): For `U(t, q) = ½ ∫ (q - u(t))² dx`, integral curves satisfy
`q_{tt} = q_{xx} - q + u(t)`. -/
theorem cosymplecticWave_quadraticSource_pde (u : ℝ → SobolevW22)
    (γ : ℝ → CosymplecticWaveSpace)
    (X : (x : CosymplecticWaveSpace) → TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x)
    (hu : ∀ s : ℝ, DifferentiableAt ℝ u (γ s).1)
    (hX : ∀ s : ℝ,
      almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega (γ s) (X (γ s)) =
        mvfderiv 𝓘(ℝ, CosymplecticWaveSpace)
            (cosymplecticWaveHamiltonian (quadraticSourcePotential u)) (γ s) +
          (1 - mvfderiv 𝓘(ℝ, CosymplecticWaveSpace)
              (cosymplecticWaveHamiltonian (quadraticSourcePotential u)) (γ s)
              (almostContactReeb cosymplecticWaveTheta cosymplecticWaveOmega (γ s))) •
            SmoothForm.degreeOneEquiv cosymplecticWaveTheta (γ s))
    (hγ : ∀ s : ℝ, HasDerivAt γ (NormedSpace.fromTangentSpace (γ s) (X (γ s))) s)
    (t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ sobolevValL (γ r).2.1) s)
      (sobolevDeriv2L (γ t).2.1 - sobolevValL (γ t).2.1 + sobolevValL (u (γ t).1)) t := by
  have h := (cosymplecticWave_integral_curve_pde (quadraticSourcePotential u) γ X
    (fun s ↦ sobolevValL (γ s).2.1 - sobolevValL (u (γ s).1)) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun s ↦ (fderiv_quadraticSourcePotential u (γ s) (hu s)).1)
    (fun s dq ↦ (fderiv_quadraticSourcePotential u (γ s) (hu s)).2.1 dq)
    (fun s dp ↦ by
      rw [(fderiv_quadraticSourcePotential u (γ s) (hu s)).2.2 dp, inner_zero_left])
    (fun s ↦ hasDerivAt_const s (0 : SobolevL2))
    hX hγ t).2
  have heq : sobolevDeriv2L (γ t).2.1 - (sobolevValL (γ t).2.1 - sobolevValL (u (γ t).1)) + 0 =
      sobolevDeriv2L (γ t).2.1 - sobolevValL (γ t).2.1 + sobolevValL (u (γ t).1) := by abel
  rwa [heq] at h

/-! #### Special Case 2: Linear Source Potential `U(t, q) = s ∫ q u(t) dx` (Sign Erratum) -/

/-- Example 6.5 (lines 101–106): Linear source potential `U_s(t, q) = s ∫ q(x) u(t)(x) dx`.
`s = 1` is the literal formula printed in the paper; `s = -1` is the sharp repair yielding
`q_{tt} = q_{xx} + u(t)`. -/
def linearSourcePotential (s : ℝ) (u : ℝ → SobolevW22) (x : CosymplecticWaveSpace) : ℝ :=
  s * ∫ y : ℝ, sobolevValL x.2.1 y * sobolevValL (u x.1) y

theorem fderiv_linearSourcePotential (s : ℝ) (u : ℝ → SobolevW22) (x : CosymplecticWaveSpace)
    (hu : DifferentiableAt ℝ u x.1) :
    DifferentiableAt ℝ (linearSourcePotential s u) x ∧
    (∀ dq : SobolevW22,
      fderiv ℝ (linearSourcePotential s u) x (0, dq, 0) =
        ⟪s • sobolevValL (u x.1), sobolevValL dq⟫_ℝ) ∧
    (∀ dp : SobolevW22, fderiv ℝ (linearSourcePotential s u) x (0, 0, dp) = 0) := by
  have heq : linearSourcePotential s u = fun w ↦ s * ⟪sobolevValL (u w.1), sobolevValL w.2.1⟫_ℝ :=
    funext fun w ↦ by
      rw [linearSourcePotential, real_inner_comm, sobolevL2_inner_eq_integral]
  have hf1 : HasFDerivAt (fun w : CosymplecticWaveSpace ↦ sobolevValL (u w.1))
      ((sobolevValL.comp (fderiv ℝ u x.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22))) x :=
    (sobolevValL.hasFDerivAt.comp x.1 hu.hasFDerivAt).comp x
      (ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22)).hasFDerivAt
  have hf2 : HasFDerivAt (fun w : CosymplecticWaveSpace ↦ sobolevValL w.2.1)
      (sobolevValL.comp ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
        (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))) x :=
    (sobolevValL.comp ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
      (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))).hasFDerivAt
  have hinner := (hf1.inner ℝ hf2).const_mul s
  rw [← heq] at hinner
  refine ⟨hinner.differentiableAt, fun dq ↦ ?_, fun dp ↦ ?_⟩
  · rw [hinner.fderiv]
    simp [fderivInnerCLM_apply, real_inner_smul_left]
  · rw [hinner.fderiv]
    simp [fderivInnerCLM_apply]

/-- Example 6.5 (general sign `s`): For `U_s(t, q) = s ∫ q u(t) dx`, integral curves satisfy
`q_{tt} = q_{xx} - s u(t)`. -/
theorem cosymplecticWave_linearSource_pde (s : ℝ) (u : ℝ → SobolevW22)
    (γ : ℝ → CosymplecticWaveSpace)
    (X : (x : CosymplecticWaveSpace) → TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x)
    (hu : ∀ r : ℝ, DifferentiableAt ℝ u (γ r).1)
    (hX : ∀ r : ℝ,
      almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega (γ r) (X (γ r)) =
        mvfderiv 𝓘(ℝ, CosymplecticWaveSpace)
            (cosymplecticWaveHamiltonian (linearSourcePotential s u)) (γ r) +
          (1 - mvfderiv 𝓘(ℝ, CosymplecticWaveSpace)
              (cosymplecticWaveHamiltonian (linearSourcePotential s u)) (γ r)
              (almostContactReeb cosymplecticWaveTheta cosymplecticWaveOmega (γ r))) •
            SmoothForm.degreeOneEquiv cosymplecticWaveTheta (γ r))
    (hγ : ∀ r : ℝ, HasDerivAt γ (NormedSpace.fromTangentSpace (γ r) (X (γ r))) r)
    (t : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun τ ↦ sobolevValL (γ τ).2.1) r)
      (sobolevDeriv2L (γ t).2.1 - s • sobolevValL (u (γ t).1)) t := by
  have h := (cosymplecticWave_integral_curve_pde (linearSourcePotential s u) γ X
    (fun r ↦ s • sobolevValL (u (γ r).1)) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun r ↦ (fderiv_linearSourcePotential s u (γ r) (hu r)).1)
    (fun r dq ↦ (fderiv_linearSourcePotential s u (γ r) (hu r)).2.1 dq)
    (fun r dp ↦ by
      rw [(fderiv_linearSourcePotential s u (γ r) (hu r)).2.2 dp, inner_zero_left])
    (fun r ↦ hasDerivAt_const r (0 : SobolevL2))
    hX hγ t).2
  simpa using h

/-- Sharp repair for Example 6.5 (line 106): With `U(t, q) = -∫ q u(t) dx` (`s = -1`), integral
curves satisfy `q_{tt} = q_{xx} + u(t)`. -/
theorem cosymplecticWave_linearSource_repaired_pde (u : ℝ → SobolevW22)
    (γ : ℝ → CosymplecticWaveSpace)
    (X : (x : CosymplecticWaveSpace) → TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x)
    (hu : ∀ r : ℝ, DifferentiableAt ℝ u (γ r).1)
    (hX : ∀ r : ℝ,
      almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega (γ r) (X (γ r)) =
        mvfderiv 𝓘(ℝ, CosymplecticWaveSpace)
            (cosymplecticWaveHamiltonian (linearSourcePotential (-1) u)) (γ r) +
          (1 - mvfderiv 𝓘(ℝ, CosymplecticWaveSpace)
              (cosymplecticWaveHamiltonian (linearSourcePotential (-1) u)) (γ r)
              (almostContactReeb cosymplecticWaveTheta cosymplecticWaveOmega (γ r))) •
            SmoothForm.degreeOneEquiv cosymplecticWaveTheta (γ r))
    (hγ : ∀ r : ℝ, HasDerivAt γ (NormedSpace.fromTangentSpace (γ r) (X (γ r))) r)
    (t : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun τ ↦ sobolevValL (γ τ).2.1) r)
      (sobolevDeriv2L (γ t).2.1 + sobolevValL (u (γ t).1)) t := by
  have h := cosymplecticWave_linearSource_pde (-1) u γ X hu hX hγ t
  simpa [sub_neg_eq_add] using h

/-- Erratum counterexample for Example 6.5 (`930_Cosymplectic_structure.tex`, lines 101–106):
With the literal potential `U(t, q) = +∫ q u(t) dx`, for a constant nonzero source `u₀ ≠ 0`, the
exact evolution vector at `(0, 0, 0)` has `p̂ = -u₀ ≠ +u₀`, refuting the literal `+ u(t)` sign in
line 106. -/
theorem cosymplectic_linearSource_sign_counterexample :
    ∃ (u : ℝ → SobolevW22) (x : CosymplecticWaveSpace)
      (v : TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x),
      (ContDiff ℝ ∞ u) ∧
      almostContactFlat cosymplecticWaveTheta cosymplecticWaveOmega x v =
        mvfderiv 𝓘(ℝ, CosymplecticWaveSpace)
            (cosymplecticWaveHamiltonian (linearSourcePotential 1 u)) x +
          (1 - mvfderiv 𝓘(ℝ, CosymplecticWaveSpace)
              (cosymplecticWaveHamiltonian (linearSourcePotential 1 u)) x
              (almostContactReeb cosymplecticWaveTheta cosymplecticWaveOmega x)) •
            SmoothForm.degreeOneEquiv cosymplecticWaveTheta x ∧
      sobolevValL (NormedSpace.fromTangentSpace x v).2.2 =
        sobolevDeriv2L x.2.1 - sobolevValL (u x.1) ∧
      sobolevValL (NormedSpace.fromTangentSpace x v).2.2 ≠
        sobolevDeriv2L x.2.1 + sobolevValL (u x.1) := by
  obtain ⟨u₀, hu₀⟩ := exists_nonzero_sobolevW22
  let u : ℝ → SobolevW22 := fun _ ↦ u₀
  let x : CosymplecticWaveSpace := (0, 0, 0)
  let v : TangentSpace 𝓘(ℝ, CosymplecticWaveSpace) x :=
    (NormedSpace.fromTangentSpace x).symm (1, 0, -u₀)
  refine ⟨u, x, v, contDiff_const, ?_, ?_, ?_⟩
  · rw [cosymplecticWave_evolution_at_iff (linearSourcePotential 1 u) x
      (fderiv_linearSourcePotential 1 u x (differentiableAt_const u₀)).1
      ((1 : ℝ) • sobolevValL (u x.1)) 0
      (fderiv_linearSourcePotential 1 u x (differentiableAt_const u₀)).2.1
      (fun dp ↦ by
        rw [(fderiv_linearSourcePotential 1 u x (differentiableAt_const u₀)).2.2 dp,
          inner_zero_left])]
    simp [x, v, u]
  · simp [x, v, u]
  · simp only [x, v, u, ContinuousLinearEquiv.apply_symm_apply, map_neg, map_zero, zero_add]
    intro heq
    have h2 : (2 : ℝ) • sobolevValL u₀ = 0 := by
      have : sobolevValL u₀ + sobolevValL u₀ = 0 := by
        calc sobolevValL u₀ + sobolevValL u₀
            = -sobolevValL u₀ + sobolevValL u₀ := by rw [heq]
          _ = 0 := neg_add_cancel _
      rwa [two_smul]
    have hval0 : sobolevValL u₀ = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    exact hu₀ (sobolevValL_injective (by rwa [map_zero]))

end CosymplecticWaveEquation

/-! ### Part 2: Section 6.2 (Example 6.9) — Cocontact Damped Wave Equation with Source Term -/

section CocontactWaveEquation

/-- Extended phase space `ℝ × ℝ × W_2^2(ℝ) × W_2^2(ℝ)` for the cocontact damped wave equation with
source term, with coordinates `(t, z, q, p)`. -/
abbrev CocontactWaveSpace : Type :=
  ℝ × ℝ × SobolevW22 × SobolevW22

/-- Time 1-form `θ = dt` on `ℝ × ℝ × W_2^2(ℝ) × W_2^2(ℝ)`. -/
def cocontactWaveTheta : SmoothForm 𝓘(ℝ, CocontactWaveSpace) CocontactWaveSpace ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ CocontactWaveSpace ℝ 0
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × SobolevW22 × SobolevW22)))

theorem cocontactWaveTheta_apply (x : CocontactWaveSpace)
    (v : TangentSpace 𝓘(ℝ, CocontactWaveSpace) x) :
    cocontactWaveTheta.1 x ![v] = (NormedSpace.fromTangentSpace x v).1 := by
  simp [cocontactWaveTheta]

theorem isClosed_cocontactWaveTheta : cocontactWaveTheta.IsClosed :=
  SmoothForm.isClosed_const _

/-- Linear map `x ↦ (v ↦ -⟪p, q̂⟫_{L²})` defining the non-constant part of `η`. -/
private def cocontactWaveEtaPairingCLM :
    CocontactWaveSpace →L[ℝ] (CocontactWaveSpace [⋀^Fin 1]→L[ℝ] ℝ) :=
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := CocontactWaveSpace) (F := ℝ) (0 : Fin 1)
  let projQ : CocontactWaveSpace →L[ℝ] SobolevW22 :=
    (ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
      ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22)))
  let projP : CocontactWaveSpace →L[ℝ] SobolevW22 :=
    (ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22).comp
      ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22)))
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ CocontactWaveSpace SobolevW22 ℝ).flip projQ).comp
      ((-sobolevL2Pairing).flip.comp projP))

private theorem cocontactWaveEtaPairingCLM_apply (x v : CocontactWaveSpace) :
    cocontactWaveEtaPairingCLM x ![v] = -⟪sobolevValL x.2.2.2, sobolevValL v.2.2.1⟫_ℝ := by
  change -(sobolevL2Pairing v.2.2.1 x.2.2.2) = _
  rw [sobolevL2Pairing_apply, real_inner_comm]

private def cocontactWaveDzAlt : CocontactWaveSpace [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ CocontactWaveSpace ℝ (0 : Fin 1)
    ((ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22)))

/-- Section 6.2 (Example 6.9): The contact 1-form
`η_{(t, z, q, p)}(t̂, ẑ, q̂, p̂) = ẑ - ∫_ℝ p q̂ dx` on `ℝ × ℝ × W_2^2(ℝ) × W_2^2(ℝ)`. -/
def cocontactWaveEta : SmoothForm 𝓘(ℝ, CocontactWaveSpace) CocontactWaveSpace ℝ 1 :=
  sourceSmoothFormOfContDiff (fun x ↦ cocontactWaveDzAlt + cocontactWaveEtaPairingCLM x)
    (contDiff_const.add cocontactWaveEtaPairingCLM.contDiff)

theorem cocontactWaveEta_apply (x : CocontactWaveSpace)
    (v : TangentSpace 𝓘(ℝ, CocontactWaveSpace) x) :
    cocontactWaveEta.1 x ![v] =
      (NormedSpace.fromTangentSpace x v).2.1 -
        ⟪sobolevValL x.2.2.2, sobolevValL (NormedSpace.fromTangentSpace x v).2.2.1⟫_ℝ := by
  change cocontactWaveDzAlt ![NormedSpace.fromTangentSpace x v] +
      cocontactWaveEtaPairingCLM x ![NormedSpace.fromTangentSpace x v] = _
  rw [cocontactWaveEtaPairingCLM_apply]
  simp [cocontactWaveDzAlt, sub_eq_add_neg]

theorem mextDeriv_cocontactWaveEta (x : CocontactWaveSpace)
    (v w : TangentSpace 𝓘(ℝ, CocontactWaveSpace) x) :
    mextDeriv cocontactWaveEta.1 x ![v, w] =
      ⟪sobolevValL (NormedSpace.fromTangentSpace x v).2.2.1,
        sobolevValL (NormedSpace.fromTangentSpace x w).2.2.2⟫_ℝ -
      ⟪sobolevValL (NormedSpace.fromTangentSpace x v).2.2.2,
        sobolevValL (NormedSpace.fromTangentSpace x w).2.2.1⟫_ℝ := by
  let v' : CocontactWaveSpace := NormedSpace.fromTangentSpace x v
  let w' : CocontactWaveSpace := NormedSpace.fromTangentSpace x w
  change mextDeriv cocontactWaveEta.1 x ![v', w'] = _
  rw [cocontactWaveEta, source_mextDeriv_smoothFormOfContDiff_pair]
  let projP : CocontactWaveSpace →L[ℝ] SobolevW22 :=
    (ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22).comp
      ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22)))
  have hlin : ∀ u : CocontactWaveSpace,
      HasFDerivAt (fun y : CocontactWaveSpace ↦
        (cocontactWaveDzAlt + cocontactWaveEtaPairingCLM y) (fun _ ↦ u))
        (((-sobolevL2Pairing) u.2.2.1).comp projP) x :=
    fun u ↦ by
      have heq_u : (fun y : CocontactWaveSpace ↦ cocontactWaveEtaPairingCLM y (fun _ ↦ u)) =
          fun y ↦ (((-sobolevL2Pairing) u.2.2.1).comp projP) y := by
        funext y
        have h1 : (fun _ : Fin 1 ↦ u) = ![u] := funext fun i ↦ by fin_cases i; rfl
        rw [h1, cocontactWaveEtaPairingCLM_apply]
        change -⟪sobolevValL y.2.2.2, sobolevValL u.2.2.1⟫_ℝ = -(sobolevL2Pairing u.2.2.1 y.2.2.2)
        rw [sobolevL2Pairing_apply, real_inner_comm]
      have hl : HasFDerivAt (fun y : CocontactWaveSpace ↦
          cocontactWaveEtaPairingCLM y (fun _ ↦ u))
          (((-sobolevL2Pairing) u.2.2.1).comp projP) x := by
        rw [heq_u]
        exact (((-sobolevL2Pairing) u.2.2.1).comp projP).hasFDerivAt
      exact hl.const_add (cocontactWaveDzAlt (fun _ ↦ u))
  rw [(hlin w').fderiv, (hlin v').fderiv]
  change -(sobolevL2Pairing w'.2.2.1 v'.2.2.2) - -(sobolevL2Pairing v'.2.2.1 w'.2.2.2) = _
  rw [sobolevL2Pairing_apply, sobolevL2Pairing_apply, real_inner_comm (sobolevValL w'.2.2.1)]
  ring

/-- Section 6.2 (Example 6.9): `(cocontactWaveTheta, cocontactWaveEta)` is a cocontact structure
on `ℝ × ℝ × W_2^2(ℝ) × W_2^2(ℝ)`. -/
theorem isCocontact_cocontactWave :
    IsCocontact cocontactWaveTheta cocontactWaveEta := by
  rw [isCocontact_iff_cocontactFlat_injective]
  refine ⟨isClosed_cocontactWaveTheta, ?_, ?_, ?_⟩
  · intro x
    rw [Submodule.ne_bot_iff]
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := CocontactWaveSpace) x
    refine ⟨e.symm (1, 0, 0, 0), ?_, ?_⟩
    · rw [mem_cocontactVerT]
      refine ⟨fun w ↦ by rw [mextDeriv_cocontactWaveEta]; simp [e], ?_⟩
      rw [cocontactWaveEta_apply]
      simp [e]
    · intro h0
      have h1 := congrArg (fun u ↦ (e u).1) h0
      simp [e] at h1
  · intro x
    rw [Submodule.ne_bot_iff]
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := CocontactWaveSpace) x
    refine ⟨e.symm (0, 1, 0, 0), ?_, ?_⟩
    · rw [mem_cocontactVerZ]
      refine ⟨fun w ↦ by rw [mextDeriv_cocontactWaveEta]; simp [e], ?_⟩
      rw [cocontactWaveTheta_apply]
      simp [e]
    · intro h0
      have h1 := congrArg (fun u ↦ (e u).2.1) h0
      simp [e] at h1
  · intro x v₁ v₂ hflat
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := CocontactWaveSpace) x
    let v := v₁ - v₂
    have hdiff : ∀ w : CocontactWaveSpace,
        cocontactFlat cocontactWaveTheta cocontactWaveEta x v (e.symm w) = 0 := fun w ↦ by
      rw [map_sub]
      change cocontactFlat cocontactWaveTheta cocontactWaveEta x v₁ (e.symm w) -
          cocontactFlat cocontactWaveTheta cocontactWaveEta x v₂ (e.symm w) = 0
      rw [hflat, sub_self]
    have ht : (e v).1 = 0 := by
      have h1 := hdiff (1, 0, 0, 0)
      rw [cocontactFlat_apply, cocontactWaveTheta_apply, cocontactWaveTheta_apply,
        cocontactWaveEta_apply x (e.symm (1, 0, 0, 0)), mextDeriv_cocontactWaveEta] at h1
      simpa [e] using h1
    have hηv : cocontactWaveEta.1 x ![v] = 0 := by
      have h1 := hdiff (0, 1, 0, 0)
      rw [cocontactFlat_apply, cocontactWaveTheta_apply, cocontactWaveTheta_apply,
        cocontactWaveEta_apply x (e.symm (0, 1, 0, 0)), mextDeriv_cocontactWaveEta] at h1
      simpa [e] using h1
    have hq : (e v).2.2.1 = 0 := by
      apply sobolevValL_injective
      rw [map_zero]
      apply sobolevL2_eq_zero_of_forall_inner_sobolevValL_eq_zero
      intro w₂
      have h1 := hdiff (0, 0, 0, w₂)
      rw [cocontactFlat_apply, hηv, cocontactWaveTheta_apply, cocontactWaveTheta_apply,
        mextDeriv_cocontactWaveEta] at h1
      simpa [e] using h1
    have hp : (e v).2.2.2 = 0 := by
      apply sobolevValL_injective
      rw [map_zero]
      apply sobolevL2_eq_zero_of_forall_inner_sobolevValL_eq_zero
      intro w₁
      have h1 := hdiff (0, 0, w₁, 0)
      rw [cocontactFlat_apply, hηv, cocontactWaveTheta_apply, cocontactWaveTheta_apply,
        mextDeriv_cocontactWaveEta] at h1
      simpa [e] using h1
    have hz : (e v).2.1 = 0 := by
      rw [cocontactWaveEta_apply] at hηv
      have hq' : (NormedSpace.fromTangentSpace x v).2.2.1 = 0 := hq
      simpa [hq'] using hηv
    exact sub_eq_zero.1 (e.injective (by
      rw [map_zero]
      exact Prod.ext ht (Prod.ext hz (Prod.ext hq hp))))

/-- The `t`-Reeb vector field `R_t = ∂/∂t = (1, 0, 0, 0)` on `CocontactWaveSpace`. -/
def cocontactWaveReebT (x : CocontactWaveSpace) : TangentSpace 𝓘(ℝ, CocontactWaveSpace) x :=
  (NormedSpace.fromTangentSpace x).symm (1, 0, 0, 0)

/-- The `z`-Reeb vector field `R_z = ∂/∂z = (0, 1, 0, 0)` on `CocontactWaveSpace`. -/
def cocontactWaveReebZ (x : CocontactWaveSpace) : TangentSpace 𝓘(ℝ, CocontactWaveSpace) x :=
  (NormedSpace.fromTangentSpace x).symm (0, 1, 0, 0)

theorem isCocontactReebT_cocontactWaveReebT :
    IsCocontactReebT cocontactWaveTheta cocontactWaveEta cocontactWaveReebT := by
  rw [isCocontact_cocontactWave.isCocontactReebT_iff]
  intro x
  refine ⟨by rw [cocontactWaveTheta_apply]; simp [cocontactWaveReebT],
    by rw [cocontactWaveEta_apply]; simp [cocontactWaveReebT],
    fun w ↦ by rw [mextDeriv_cocontactWaveEta]; simp [cocontactWaveReebT]⟩

theorem isCocontactReebZ_cocontactWaveReebZ :
    IsCocontactReebZ cocontactWaveTheta cocontactWaveEta cocontactWaveReebZ := by
  rw [isCocontact_cocontactWave.isCocontactReebZ_iff]
  intro x
  refine ⟨by rw [cocontactWaveTheta_apply]; simp [cocontactWaveReebZ],
    by rw [cocontactWaveEta_apply]; simp [cocontactWaveReebZ],
    fun w ↦ by rw [mextDeriv_cocontactWaveEta]; simp [cocontactWaveReebZ]⟩

/-- Section 6.2 (Example 6.9): Cocontact damped wave Hamiltonian
`H_s(t, z, q, p) = κ z + s ∫ q u(t) dx + ½ ∫ (q')² + ½ ∫ p²`.
`s = 1` is the literal formula printed in Example 6.9; `s = -1` is the sharp repair giving
`q_{tt} = q_{xx} - κ q_t + u(t)`. -/
def cocontactWaveHamiltonian (κ s : ℝ) (u : ℝ → SobolevW22) (x : CocontactWaveSpace) : ℝ :=
  κ * x.2.1 + s * (∫ y : ℝ, sobolevValL x.2.2.1 y * sobolevValL (u x.1) y) + waveEnergy x.2.2

theorem fderiv_cocontactWaveHamiltonian (κ s : ℝ) (u : ℝ → SobolevW22)
    (x : CocontactWaveSpace) (hu : DifferentiableAt ℝ u x.1) (w : CocontactWaveSpace) :
    fderiv ℝ (cocontactWaveHamiltonian κ s u) x w =
      κ * w.2.1 +
        s * w.1 * ⟪sobolevValL x.2.2.1, sobolevValL (fderiv ℝ u x.1 1)⟫_ℝ +
        ⟪s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1, sobolevValL w.2.2.1⟫_ℝ +
        ⟪sobolevValL x.2.2.2, sobolevValL w.2.2.2⟫_ℝ := by
  have h1 : HasFDerivAt (fun y : CocontactWaveSpace ↦ κ * y.2.1)
      (κ • ((ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22)))) x := by
    simpa [smul_eq_mul] using
      (((ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22))).hasFDerivAt).const_mul κ
  have h2eq : (fun y : CocontactWaveSpace ↦
      s * ∫ r : ℝ, sobolevValL y.2.2.1 r * sobolevValL (u y.1) r) =
      fun y ↦ s * ⟪sobolevValL (u y.1), sobolevValL y.2.2.1⟫_ℝ :=
    funext fun y ↦ by rw [real_inner_comm, sobolevL2_inner_eq_integral]
  have hf_u : HasFDerivAt (fun y : CocontactWaveSpace ↦ sobolevValL (u y.1))
      ((sobolevValL.comp (fderiv ℝ u x.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × SobolevW22 × SobolevW22))) x :=
    (sobolevValL.hasFDerivAt.comp x.1 hu.hasFDerivAt).comp x
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × SobolevW22 × SobolevW22)).hasFDerivAt
  have hf_q : HasFDerivAt (fun y : CocontactWaveSpace ↦ sobolevValL y.2.2.1)
      (sobolevValL.comp ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
        ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22))))) x :=
    (sobolevValL.comp ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
      ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22))))).hasFDerivAt
  have h2 : HasFDerivAt (fun y : CocontactWaveSpace ↦
      s * ∫ r : ℝ, sobolevValL y.2.2.1 r * sobolevValL (u y.1) r)
      (s • (fderivInnerCLM ℝ (sobolevValL (u x.1), sobolevValL x.2.2.1)).comp
        (((sobolevValL.comp (fderiv ℝ u x.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × SobolevW22 × SobolevW22))).prod
          (sobolevValL.comp ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
            ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22))))))) x := by
    rw [h2eq]
    exact (hf_u.inner ℝ hf_q).const_mul s
  have h3 : HasFDerivAt (fun y : CocontactWaveSpace ↦ waveEnergy y.2.2)
      ((fderiv ℝ waveEnergy x.2.2).comp
        ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22)))) x :=
    (contDiff_waveEnergy.differentiable (by simp) x.2.2).hasFDerivAt.comp x
      ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22))).hasFDerivAt
  have hsum : HasFDerivAt (cocontactWaveHamiltonian κ s u) _ x := (h1.add h2).add h3
  rw [hsum.fderiv]
  change (κ * w.2.1 + s * (⟪sobolevValL (u x.1), sobolevValL w.2.2.1⟫_ℝ +
      ⟪sobolevValL (fderiv ℝ u x.1 w.1), sobolevValL x.2.2.1⟫_ℝ)) +
      fderiv ℝ waveEnergy x.2.2 w.2.2 = _
  rw [fderiv_waveEnergy_apply_ibp, inner_sub_left, real_inner_smul_left]
  have hscale : fderiv ℝ u x.1 w.1 = w.1 • fderiv ℝ u x.1 1 := by
    have : w.1 = w.1 • (1 : ℝ) := by simp
    conv_lhs => rw [this, map_smul]
  rw [hscale, map_smul, real_inner_smul_left, real_inner_comm (sobolevValL (fderiv ℝ u x.1 1))]
  ring

private theorem cocontactWave_flat_eval (x : CocontactWaveSpace)
    (v : TangentSpace 𝓘(ℝ, CocontactWaveSpace) x) (w : CocontactWaveSpace) :
    cocontactFlat cocontactWaveTheta cocontactWaveEta x v
      ((NormedSpace.fromTangentSpace x).symm w) =
      (NormedSpace.fromTangentSpace x v).1 * w.1 + cocontactWaveEta.1 x ![v] * w.2.1 +
        ⟪-sobolevValL (NormedSpace.fromTangentSpace x v).2.2.2 -
            cocontactWaveEta.1 x ![v] • sobolevValL x.2.2.2,
          sobolevValL w.2.2.1⟫_ℝ +
        ⟪sobolevValL (NormedSpace.fromTangentSpace x v).2.2.1, sobolevValL w.2.2.2⟫_ℝ := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := CocontactWaveSpace) x
  have hθv : cocontactWaveTheta.1 x ![v] = (e v).1 := cocontactWaveTheta_apply x v
  have hθw : cocontactWaveTheta.1 x ![e.symm w] = w.1 := by
    rw [cocontactWaveTheta_apply]; simp [e]
  have hηw : cocontactWaveEta.1 x ![e.symm w] =
      w.2.1 - ⟪sobolevValL x.2.2.2, sobolevValL w.2.2.1⟫_ℝ := by
    rw [cocontactWaveEta_apply]; simp [e]
  have hdη : mextDeriv cocontactWaveEta.1 x ![v, e.symm w] =
      ⟪sobolevValL (e v).2.2.1, sobolevValL w.2.2.2⟫_ℝ -
      ⟪sobolevValL (e v).2.2.2, sobolevValL w.2.2.1⟫_ℝ := by
    rw [mextDeriv_cocontactWaveEta]; simp [e]
  rw [cocontactFlat_apply, hθv, hθw, hηw, hdη]
  simp only [e, inner_sub_left, inner_neg_left, real_inner_smul_left]
  ring

private theorem cocontactWave_rhs_eval (κ s : ℝ) (u : ℝ → SobolevW22)
    (x : CocontactWaveSpace) (hu : DifferentiableAt ℝ u x.1) (w : CocontactWaveSpace) :
    (mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) x -
      (κ + cocontactWaveHamiltonian κ s u x) •
        SmoothForm.degreeOneEquiv cocontactWaveEta x +
      (1 - s * ⟪sobolevValL x.2.2.1, sobolevValL (fderiv ℝ u x.1 1)⟫_ℝ) •
        SmoothForm.degreeOneEquiv cocontactWaveTheta x)
      ((NormedSpace.fromTangentSpace x).symm w) =
      w.1 + (-cocontactWaveHamiltonian κ s u x) * w.2.1 +
        ⟪s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1 +
            (κ + cocontactWaveHamiltonian κ s u x) • sobolevValL x.2.2.2,
          sobolevValL w.2.2.1⟫_ℝ +
        ⟪sobolevValL x.2.2.2, sobolevValL w.2.2.2⟫_ℝ := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := CocontactWaveSpace) x
  change mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) x (e.symm w) -
      (κ + cocontactWaveHamiltonian κ s u x) *
        SmoothForm.degreeOneEquiv cocontactWaveEta x (e.symm w) +
      (1 - s * ⟪sobolevValL x.2.2.1, sobolevValL (fderiv ℝ u x.1 1)⟫_ℝ) *
        SmoothForm.degreeOneEquiv cocontactWaveTheta x (e.symm w) = _
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    cocontactWaveTheta_apply, cocontactWaveEta_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ (cocontactWaveHamiltonian κ s u) x w -
      (κ + cocontactWaveHamiltonian κ s u x) *
        (w.2.1 - ⟪sobolevValL x.2.2.2, sobolevValL w.2.2.1⟫_ℝ) +
      (1 - s * ⟪sobolevValL x.2.2.1, sobolevValL (fderiv ℝ u x.1 1)⟫_ℝ) * w.1 = _
  rw [fderiv_cocontactWaveHamiltonian κ s u x hu w, inner_add_left, real_inner_smul_left]
  ring

/-- Section 6.2 (Example 6.9): Pointwise characterization of the cocontact Hamiltonian equation
`♭_{θ,η}(X_H) = dH - (R_z(H) + H) η + (1 - R_t(H)) θ`. -/
theorem cocontactWave_hamiltonian_at_iff (κ s : ℝ) (u : ℝ → SobolevW22)
    (x : CocontactWaveSpace) (hu : DifferentiableAt ℝ u x.1)
    (v : TangentSpace 𝓘(ℝ, CocontactWaveSpace) x) :
    cocontactFlat cocontactWaveTheta cocontactWaveEta x v =
        mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) x -
          (mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) x
              (cocontactWaveReebZ x) +
            cocontactWaveHamiltonian κ s u x) •
            SmoothForm.degreeOneEquiv cocontactWaveEta x +
          (1 - mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) x
              (cocontactWaveReebT x)) •
            SmoothForm.degreeOneEquiv cocontactWaveTheta x ↔
      (NormedSpace.fromTangentSpace x v).1 = 1 ∧
      cocontactWaveEta.1 x ![v] = -cocontactWaveHamiltonian κ s u x ∧
      (NormedSpace.fromTangentSpace x v).2.2.1 = x.2.2.2 ∧
      sobolevValL (NormedSpace.fromTangentSpace x v).2.2.2 =
        sobolevDeriv2L x.2.2.1 - κ • sobolevValL x.2.2.2 - s • sobolevValL (u x.1) := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := CocontactWaveSpace) x
  let v' : CocontactWaveSpace := e v
  have hRt : mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) x
      (cocontactWaveReebT x) =
      s * ⟪sobolevValL x.2.2.1, sobolevValL (fderiv ℝ u x.1 1)⟫_ℝ := by
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (cocontactWaveHamiltonian κ s u) x (1, 0, 0, 0) = _
    rw [fderiv_cocontactWaveHamiltonian κ s u x hu]
    simp
  have hRz : mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) x
      (cocontactWaveReebZ x) = κ := by
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (cocontactWaveHamiltonian κ s u) x (0, 1, 0, 0) = _
    rw [fderiv_cocontactWaveHamiltonian κ s u x hu]
    simp
  rw [hRt, hRz]
  constructor
  · intro heq
    have hpt : ∀ w : CocontactWaveSpace,
        v'.1 * w.1 + cocontactWaveEta.1 x ![v] * w.2.1 +
          ⟪-sobolevValL v'.2.2.2 - cocontactWaveEta.1 x ![v] • sobolevValL x.2.2.2,
            sobolevValL w.2.2.1⟫_ℝ +
          ⟪sobolevValL v'.2.2.1, sobolevValL w.2.2.2⟫_ℝ =
        w.1 + (-cocontactWaveHamiltonian κ s u x) * w.2.1 +
          ⟪s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1 +
              (κ + cocontactWaveHamiltonian κ s u x) • sobolevValL x.2.2.2,
            sobolevValL w.2.2.1⟫_ℝ +
          ⟪sobolevValL x.2.2.2, sobolevValL w.2.2.2⟫_ℝ := fun w ↦
      (cocontactWave_flat_eval x v w).symm.trans
        ((congrArg (fun f ↦ f (e.symm w)) heq).trans
          (cocontactWave_rhs_eval κ s u x hu w))
    have ht : v'.1 = 1 := by simpa using hpt (1, 0, 0, 0)
    have hη : cocontactWaveEta.1 x ![v] = -cocontactWaveHamiltonian κ s u x := by
      simpa using hpt (0, 1, 0, 0)
    have hq : v'.2.2.1 = x.2.2.2 := by
      apply sobolevValL_injective
      apply sobolevL2_eq_of_forall_inner_sobolevValL_eq
      intro w₂
      simpa using hpt (0, 0, 0, w₂)
    have hp : sobolevValL v'.2.2.2 =
        sobolevDeriv2L x.2.2.1 - κ • sobolevValL x.2.2.2 - s • sobolevValL (u x.1) := by
      have hvec : -sobolevValL v'.2.2.2 -
            (-cocontactWaveHamiltonian κ s u x) • sobolevValL x.2.2.2 =
          s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1 +
            (κ + cocontactWaveHamiltonian κ s u x) • sobolevValL x.2.2.2 := by
        apply sobolevL2_eq_of_forall_inner_sobolevValL_eq
        intro w₁
        have h1 := hpt (0, 0, w₁, 0)
        simpa [hη] using h1
      rw [add_smul, neg_smul, sub_neg_eq_add] at hvec
      have h2 :=
        congrArg (fun a ↦ a - cocontactWaveHamiltonian κ s u x • sobolevValL x.2.2.2) hvec
      have hL : -sobolevValL v'.2.2.2 + cocontactWaveHamiltonian κ s u x • sobolevValL x.2.2.2 -
          cocontactWaveHamiltonian κ s u x • sobolevValL x.2.2.2 = -sobolevValL v'.2.2.2 := by
        abel
      have hR : s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1 +
          (κ • sobolevValL x.2.2.2 + cocontactWaveHamiltonian κ s u x • sobolevValL x.2.2.2) -
          cocontactWaveHamiltonian κ s u x • sobolevValL x.2.2.2 =
          s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1 + κ • sobolevValL x.2.2.2 := by abel
      rw [hL, hR] at h2
      calc sobolevValL v'.2.2.2 = -(-sobolevValL v'.2.2.2) := (neg_neg _).symm
        _ = -(s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1 + κ • sobolevValL x.2.2.2) := by
            rw [h2]
        _ = sobolevDeriv2L x.2.2.1 - κ • sobolevValL x.2.2.2 - s • sobolevValL (u x.1) := by abel
    exact ⟨ht, hη, hq, hp⟩
  · rintro ⟨ht, hη, hq, hp⟩
    have hvec : -(sobolevDeriv2L x.2.2.1 - κ • sobolevValL x.2.2.2 - s • sobolevValL (u x.1)) -
        (-cocontactWaveHamiltonian κ s u x) • sobolevValL x.2.2.2 =
        s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1 +
          (κ + cocontactWaveHamiltonian κ s u x) • sobolevValL x.2.2.2 := by
      rw [add_smul, neg_smul]
      abel
    apply ContinuousLinearMap.ext
    intro u_vec
    calc cocontactFlat cocontactWaveTheta cocontactWaveEta x v u_vec
        = cocontactFlat cocontactWaveTheta cocontactWaveEta x v (e.symm (e u_vec)) :=
            congrArg _ (e.symm_apply_apply u_vec).symm
      _ = (NormedSpace.fromTangentSpace x v).1 * (e u_vec).1 +
            cocontactWaveEta.1 x ![v] * (e u_vec).2.1 +
            ⟪-sobolevValL (NormedSpace.fromTangentSpace x v).2.2.2 -
                cocontactWaveEta.1 x ![v] • sobolevValL x.2.2.2,
              sobolevValL (e u_vec).2.2.1⟫_ℝ +
            ⟪sobolevValL (NormedSpace.fromTangentSpace x v).2.2.1,
              sobolevValL (e u_vec).2.2.2⟫_ℝ :=
            cocontactWave_flat_eval x v (e u_vec)
      _ = (e u_vec).1 + (-cocontactWaveHamiltonian κ s u x) * (e u_vec).2.1 +
            ⟪s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1 +
                (κ + cocontactWaveHamiltonian κ s u x) • sobolevValL x.2.2.2,
              sobolevValL (e u_vec).2.2.1⟫_ℝ +
            ⟪sobolevValL x.2.2.2, sobolevValL (e u_vec).2.2.2⟫_ℝ := by
            have h1 : (NormedSpace.fromTangentSpace x v).1 * (e u_vec).1 = (e u_vec).1 := by
              rw [ht, one_mul]
            have h2 : cocontactWaveEta.1 x ![v] * (e u_vec).2.1 =
                (-cocontactWaveHamiltonian κ s u x) * (e u_vec).2.1 :=
              congrArg (· * (e u_vec).2.1) hη
            have h3 : -sobolevValL (NormedSpace.fromTangentSpace x v).2.2.2 -
                cocontactWaveEta.1 x ![v] • sobolevValL x.2.2.2 =
                s • sobolevValL (u x.1) - sobolevDeriv2L x.2.2.1 +
                  (κ + cocontactWaveHamiltonian κ s u x) • sobolevValL x.2.2.2 :=
              (congrArg₂ (· - ·) (congrArg Neg.neg hp)
                (congrArg (· • sobolevValL x.2.2.2) hη)).trans hvec
            have h4 : sobolevValL (NormedSpace.fromTangentSpace x v).2.2.1 =
                sobolevValL x.2.2.2 := congrArg sobolevValL hq
            exact congrArg₂ (· + ·)
              (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2)
                (congrArg (fun a ↦ ⟪a, sobolevValL (e u_vec).2.2.1⟫_ℝ) h3))
              (congrArg (fun a ↦ ⟪a, sobolevValL (e u_vec).2.2.2⟫_ℝ) h4)
      _ = (mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) x -
            (κ + cocontactWaveHamiltonian κ s u x) •
              SmoothForm.degreeOneEquiv cocontactWaveEta x +
            (1 - s * ⟪sobolevValL x.2.2.1, sobolevValL (fderiv ℝ u x.1 1)⟫_ℝ) •
              SmoothForm.degreeOneEquiv cocontactWaveTheta x) (e.symm (e u_vec)) :=
            (cocontactWave_rhs_eval κ s u x hu (e u_vec)).symm
      _ = (mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) x -
            (κ + cocontactWaveHamiltonian κ s u x) •
              SmoothForm.degreeOneEquiv cocontactWaveEta x +
            (1 - s * ⟪sobolevValL x.2.2.1, sobolevValL (fderiv ℝ u x.1 1)⟫_ℝ) •
              SmoothForm.degreeOneEquiv cocontactWaveTheta x) u_vec :=
            congrArg _ (e.symm_apply_apply u_vec)

/-- Section 6.2 (Example 6.9, general sign `s`): Integral curves of the cocontact Hamiltonian
vector field satisfy `q_{tt} = q_{xx} - κ q_t - s u(t)` in `L²(ℝ)`. -/
theorem cocontactWave_integral_curve_pde (κ s : ℝ) (u : ℝ → SobolevW22)
    (γ : ℝ → CocontactWaveSpace)
    (X : (x : CocontactWaveSpace) → TangentSpace 𝓘(ℝ, CocontactWaveSpace) x)
    (hu : ∀ r : ℝ, DifferentiableAt ℝ u (γ r).1)
    (hX : ∀ r : ℝ,
      cocontactFlat cocontactWaveTheta cocontactWaveEta (γ r) (X (γ r)) =
        mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) (γ r) -
          (mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) (γ r)
              (cocontactWaveReebZ (γ r)) +
            cocontactWaveHamiltonian κ s u (γ r)) •
            SmoothForm.degreeOneEquiv cocontactWaveEta (γ r) +
          (1 - mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ s u) (γ r)
              (cocontactWaveReebT (γ r))) •
            SmoothForm.degreeOneEquiv cocontactWaveTheta (γ r))
    (hγ : ∀ r : ℝ, HasDerivAt γ (NormedSpace.fromTangentSpace (γ r) (X (γ r))) r)
    (t : ℝ) :
    HasDerivAt (fun r ↦ (γ r).1) 1 t ∧
    HasDerivAt (fun r ↦ deriv (fun τ ↦ sobolevValL (γ τ).2.2.1) r)
      (sobolevDeriv2L (γ t).2.2.1 - κ • deriv (fun τ ↦ sobolevValL (γ τ).2.2.1) t -
        s • sobolevValL (u (γ t).1)) t := by
  have hcomp : ∀ r : ℝ,
      (NormedSpace.fromTangentSpace (γ r) (X (γ r))).1 = 1 ∧
      (NormedSpace.fromTangentSpace (γ r) (X (γ r))).2.2.1 = (γ r).2.2.2 ∧
      sobolevValL (NormedSpace.fromTangentSpace (γ r) (X (γ r))).2.2.2 =
        sobolevDeriv2L (γ r).2.2.1 - κ • sobolevValL (γ r).2.2.2 - s • sobolevValL (u (γ r).1) :=
    fun r ↦ by
      have h := (cocontactWave_hamiltonian_at_iff κ s u (γ r) (hu r) (X (γ r))).1 (hX r)
      exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  have ht : HasDerivAt (fun r ↦ (γ r).1) 1 t := by
    let p1 := ContinuousLinearMap.fst ℝ ℝ (ℝ × SobolevW22 × SobolevW22)
    have h2 : HasDerivAt (fun r ↦ (γ r).1)
        (NormedSpace.fromTangentSpace (γ t) (X (γ t))).1 t :=
      p1.hasFDerivAt.comp_hasDerivAt t (hγ t)
    rwa [(hcomp t).1] at h2
  have hq : ∀ r : ℝ,
      HasDerivAt (fun τ ↦ sobolevValL (γ τ).2.2.1) (sobolevValL (γ r).2.2.2) r := by
    intro r
    let pq := sobolevValL.comp ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
      ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22))))
    have h2 : HasDerivAt (fun τ ↦ sobolevValL (γ τ).2.2.1)
        (sobolevValL (NormedSpace.fromTangentSpace (γ r) (X (γ r))).2.2.1) r :=
      pq.hasFDerivAt.comp_hasDerivAt r (hγ r)
    rwa [(hcomp r).2.1] at h2
  have hp : HasDerivAt (fun r ↦ sobolevValL (γ r).2.2.2)
      (sobolevDeriv2L (γ t).2.2.1 - κ • sobolevValL (γ t).2.2.2 -
        s • sobolevValL (u (γ t).1)) t := by
    let pp := sobolevValL.comp ((ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22).comp
      ((ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × SobolevW22 × SobolevW22))))
    have h2 : HasDerivAt (fun r ↦ sobolevValL (γ r).2.2.2)
        (sobolevValL (NormedSpace.fromTangentSpace (γ t) (X (γ t))).2.2.2) t :=
      pp.hasFDerivAt.comp_hasDerivAt t (hγ t)
    rwa [(hcomp t).2.2] at h2
  have hderiv_eq : (fun r ↦ deriv (fun τ ↦ sobolevValL (γ τ).2.2.1) r) =
      fun r ↦ sobolevValL (γ r).2.2.2 := funext fun r ↦ (hq r).deriv
  refine ⟨ht, ?_⟩
  rw [hderiv_eq, (hq t).deriv]
  exact hp

/-- Sharp repair for Example 6.9 (`930_Cosymplectic_structure.tex`, lines 178–182): With
`H = κ z - ∫ q u(t) dx + ½ ∫ (q')² + ½ ∫ p²` (`s = -1`), integral curves satisfy the damped wave
equation with positive source `q_{tt} = q_{xx} - κ q_t + u(t)`. -/
theorem cocontactWave_repaired_integral_curve_pde (κ : ℝ) (u : ℝ → SobolevW22)
    (γ : ℝ → CocontactWaveSpace)
    (X : (x : CocontactWaveSpace) → TangentSpace 𝓘(ℝ, CocontactWaveSpace) x)
    (hu : ∀ r : ℝ, DifferentiableAt ℝ u (γ r).1)
    (hX : ∀ r : ℝ,
      cocontactFlat cocontactWaveTheta cocontactWaveEta (γ r) (X (γ r)) =
        mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ (-1) u) (γ r) -
          (mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ (-1) u) (γ r)
              (cocontactWaveReebZ (γ r)) +
            cocontactWaveHamiltonian κ (-1) u (γ r)) •
            SmoothForm.degreeOneEquiv cocontactWaveEta (γ r) +
          (1 - mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ (-1) u) (γ r)
              (cocontactWaveReebT (γ r))) •
            SmoothForm.degreeOneEquiv cocontactWaveTheta (γ r))
    (hγ : ∀ r : ℝ, HasDerivAt γ (NormedSpace.fromTangentSpace (γ r) (X (γ r))) r)
    (t : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun τ ↦ sobolevValL (γ τ).2.2.1) r)
      (sobolevDeriv2L (γ t).2.2.1 - κ • deriv (fun τ ↦ sobolevValL (γ τ).2.2.1) t +
        sobolevValL (u (γ t).1)) t := by
  have h := (cocontactWave_integral_curve_pde κ (-1) u γ X hu hX hγ t).2
  simpa [sub_neg_eq_add] using h

/-- Erratum counterexample for Example 6.9 (`930_Cosymplectic_structure.tex`, lines 178–182):
With the literal Hamiltonian `H = κ z + ∫ q u(t) dx + ½ ∫ (q')² + ½ ∫ p²` (`s = 1`), for a
constant nonzero source `u₀ ≠ 0`, the exact cocontact Hamiltonian vector at `(0, 0, 0, 0)` has
`p̂ = -u₀ ≠ +u₀`, refuting the literal `+ u(t)` sign in line 182. -/
theorem cocontact_dampedWave_sign_counterexample (κ : ℝ) :
    ∃ (u : ℝ → SobolevW22) (x : CocontactWaveSpace)
      (v : TangentSpace 𝓘(ℝ, CocontactWaveSpace) x),
      (ContDiff ℝ ∞ u) ∧
      cocontactFlat cocontactWaveTheta cocontactWaveEta x v =
        mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ 1 u) x -
          (mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ 1 u) x
              (cocontactWaveReebZ x) +
            cocontactWaveHamiltonian κ 1 u x) •
            SmoothForm.degreeOneEquiv cocontactWaveEta x +
          (1 - mvfderiv 𝓘(ℝ, CocontactWaveSpace) (cocontactWaveHamiltonian κ 1 u) x
              (cocontactWaveReebT x)) •
            SmoothForm.degreeOneEquiv cocontactWaveTheta x ∧
      sobolevValL (NormedSpace.fromTangentSpace x v).2.2.2 =
        sobolevDeriv2L x.2.2.1 - κ • sobolevValL x.2.2.2 - sobolevValL (u x.1) ∧
      sobolevValL (NormedSpace.fromTangentSpace x v).2.2.2 ≠
        sobolevDeriv2L x.2.2.1 - κ • sobolevValL x.2.2.2 + sobolevValL (u x.1) := by
  obtain ⟨u₀, hu₀⟩ := exists_nonzero_sobolevW22
  let u : ℝ → SobolevW22 := fun _ ↦ u₀
  let x : CocontactWaveSpace := (0, 0, 0, 0)
  let v : TangentSpace 𝓘(ℝ, CocontactWaveSpace) x :=
    (NormedSpace.fromTangentSpace x).symm (1, 0, 0, -u₀)
  refine ⟨u, x, v, contDiff_const, ?_, ?_, ?_⟩
  · rw [cocontactWave_hamiltonian_at_iff κ 1 u x (differentiableAt_const u₀)]
    refine ⟨by simp [x, v], ?_, by simp [x, v], by simp [x, v, u]⟩
    rw [cocontactWaveEta_apply, cocontactWaveHamiltonian, waveEnergy_eq_integral]
    simp [x, v]
  · simp [x, v, u]
  · simp only [x, v, u, ContinuousLinearEquiv.apply_symm_apply, map_neg, map_zero, smul_zero,
      sub_zero, zero_add]
    intro heq
    have h2 : (2 : ℝ) • sobolevValL u₀ = 0 := by
      have : sobolevValL u₀ + sobolevValL u₀ = 0 := by
        calc sobolevValL u₀ + sobolevValL u₀
            = -sobolevValL u₀ + sobolevValL u₀ := by rw [heq]
          _ = 0 := neg_add_cancel _
      rwa [two_smul]
    have hval0 : sobolevValL u₀ = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    exact hu₀ (sobolevValL_injective (by rwa [map_zero]))

end CocontactWaveEquation

end Papers.arxiv_2512_15389
