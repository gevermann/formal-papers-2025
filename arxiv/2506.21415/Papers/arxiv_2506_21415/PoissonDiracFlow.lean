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

public import Papers.arxiv_2506_21415.CenteredHamiltonianFlows
public import Papers.arxiv_2506_21415.PoissonDirac

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Poisson-Dirac Condition, QNVP Hamiltonian Flow, and Pushforward Identity

This module formalizes the Poisson-Dirac condition in terms of `centeredPoissonMap`, the QNVP
Hamiltonian vector field `qnvpPoissonMap`, the bracket pushforward identity
$\{F, G\}_E = E_*\{E^* F, E^* G\}_{\mathfrak{s}^*}$, and the first-variation intertwining
identities for $E^{-1}$ (`manuscript.tex:238, 325-403`) of `arXiv:2506.21415v2`, under standard
Lean axioms:

1. **Direct Poisson-Dirac condition for $\widehat{\pi}_E$** (`manuscript.tex:348, 369-374`):
   `slowManifoldAnnihilatorImage_eq_centeredPoissonMap` and `slowManifold_poissonDirac_condition`.
2. **QNVP Hamiltonian vector field and tangency** (`manuscript.tex:350-402`):
   `isRegularAmbient_centeredPoissonMap`, `qnvpPoissonMap`, `qnvpPoissonMap_density_eq_zero`,
   `isSlowManifoldTangent_qnvpPoissonMap`, and `qnvpBracketCovec_eq_pairing`.
3. **Exact pushforward identity $\{F, G\}_E = E_*\{E^* F, E^* G\}_{\mathfrak{s}^*}$**
   (`manuscript.tex:238`): `singleParticleBracket_velShift` and
   `centeredBracketCovec_eq_sStarBracketCovec`.
4. **First-variation operators $dE^{-1}_m$ and $(E^*)^{-1}$** (`manuscript.tex:238`):
   `dMomentTransformInv`, `sStarExtensionCovec`, `centeredPullbackCovec_sStarExtensionCovec`,
   `sStarPairing_dMomentTransformInv_centeredPullbackCovec`, and
   `sStarPairing_dMomentTransformInv_centeredPoissonMap`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-- Smoothness of the velocity-gradient moment $\langle \partial_{\bm{\xi}} f \rangle$. -/
theorem isSmoothTorusVec_velGradMoment {f : PhaseFn} (hf : IsPolyGrowthPhase f)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) :
    IsSmoothTorusVec (velVecMoment (velGrad f) ϱ) :=
  hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by simpa only [velGrad_apply] using hf.velPartial i

/-- Polynomial growth closure for $\bm{u}(\bm{q}) \cdot \partial_{\bm{\xi}} f$. -/
theorem isPolyGrowthPhase_inner_velGrad {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u)
    {f : PhaseFn} (hf : IsPolyGrowthPhase f) :
    IsPolyGrowthPhase (fun w η ↦ ⟪u w, velGrad f w η⟫_ℝ) := by
  have hus := (isSmoothTorusVec_iff u).mp hu
  rw [show (fun w η ↦ ⟪u w, velGrad f w η⟫_ℝ) =
      fun w η ↦ u w 0 * velPartial 0 f w η + u w 1 * velPartial 1 f w η from
    funext₂ fun w η ↦ by simp only [inner_vec2_eq, velGrad_apply]]
  exact ((hus 0).isPolyGrowthPhase_spatial.mul (hf.velPartial 0)).add
    ((hus 1).isPolyGrowthPhase_spatial.mul (hf.velPartial 1))

/-- Schwartz-in-velocity closure for $\bm{u}(\bm{q}) \cdot \partial_{\bm{\xi}} f$. -/
theorem isSchwartzPhase_inner_velGrad {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u)
    {f : PhaseFn} (hf : IsSchwartzPhase f) :
    IsSchwartzPhase (fun w η ↦ ⟪u w, velGrad f w η⟫_ℝ) := by
  have hus := (isSmoothTorusVec_iff u).mp hu
  rw [show (fun w η ↦ ⟪u w, velGrad f w η⟫_ℝ) =
      fun w η ↦ u w 0 * velPartial 0 f w η + u w 1 * velPartial 1 f w η from
    funext₂ fun w η ↦ by simp only [inner_vec2_eq, velGrad_apply]]
  exact ((hus 0).mul_isSchwartzPhase (hf.velPartial 0)).add
    ((hus 1).mul_isSchwartzPhase (hf.velPartial 1))

/-- Linearity of phase-space integration over sums of Schwartz functions. -/
theorem integral_phase_add {f g : PhaseFn} (hf : IsSchwartzPhase f) (hg : IsSchwartzPhase g) :
    (∫ z, ∫ η, (f z η + g z η) ∂volume ∂torusMeasure) =
      (∫ z, ∫ η, f z η ∂volume ∂torusMeasure) + ∫ z, ∫ η, g z η ∂volume ∂torusMeasure := by
  simp_rw [fun z ↦ integral_add (hf.integrable_vel z) (hg.integrable_vel z)]
  exact integral_add hf.isSmoothTorus_integral.integrable hg.isSmoothTorus_integral.integrable

/-- Change of variables in velocity $\bm{v} \mapsto \bm{\xi} + \bm{u}(\bm{q})$ under the
phase-space integral. -/
theorem integral_phase_velShift (u : Torus2 → Vec2) {f g : PhaseFn}
    (h : ∀ z ξ, f z ξ = velShift u g z ξ) :
    (∫ z, ∫ ξ, f z ξ ∂volume ∂torusMeasure) = ∫ z, ∫ η, g z η ∂volume ∂torusMeasure := by
  congr 1; ext z
  rw [show (fun ξ ↦ f z ξ) = fun ξ ↦ velShift u g z ξ from funext (h z), integral_velShift]

/-- Directional velocity integration by parts against a polynomial-growth observable. -/
theorem integral_velDirectionalDeriv_mul (w : Vec2)
    {Q : PhaseFn} (hQ : IsPolyGrowthPhase Q) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) (z : Torus2) :
    (∫ η, ⟪w, velGrad Q z η⟫_ℝ * ϱ z η) = ∫ η, Q z η * (-⟪w, velGrad ϱ z η⟫_ℝ) := by
  rw [show (fun η ↦ ⟪w, velGrad Q z η⟫_ℝ * ϱ z η) =
      fun η ↦ w 0 * (velPartial 0 Q z η * ϱ z η) + w 1 * (velPartial 1 Q z η * ϱ z η) from
      funext fun η ↦ by simp only [inner_vec2_eq, velGrad_apply]; ring,
    show (fun η ↦ Q z η * (-⟪w, velGrad ϱ z η⟫_ℝ)) =
      fun η ↦ (-w 0) * (Q z η * velPartial 0 ϱ z η) + (-w 1) * (Q z η * velPartial 1 ϱ z η) from
      funext fun η ↦ by simp only [inner_vec2_eq, velGrad_apply]; ring,
    integral_add (((hQ.velPartial 0).mul_isSchwartzPhase hϱ).integrable_vel z |>.const_mul _)
      (((hQ.velPartial 1).mul_isSchwartzPhase hϱ).integrable_vel z |>.const_mul _),
    integral_add ((hQ.mul_isSchwartzPhase (hϱ.velPartial 0)).integrable_vel z |>.const_mul _)
      ((hQ.mul_isSchwartzPhase (hϱ.velPartial 1)).integrable_vel z |>.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_velPartial_mul hQ hϱ 0 z, integral_velPartial_mul hQ hϱ 1 z]
  ring

/-! ### 1. Linking `slowManifoldAnnihilatorImage` to `centeredPoissonMap` -/

/-- The explicit annihilator image `slowManifoldAnnihilatorImage` coincides with the transformed
Poisson bivector map `centeredPoissonMap` evaluated at $(n_0, \bm{\pi}, \varrho)$ on the
annihilator covector $(\delta n^*, \partial_{\bm{q}}\delta\Phi^*, 0)$
(`manuscript.tex:348, 369-374`). -/
theorem slowManifoldAnnihilatorImage_eq_centeredPoissonMap (ε : ℝ) {n₀ : ℝ} (hn₀ : n₀ ≠ 0)
    (B : Torus2 → ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) (δnStar δΦStar : Torus2 → ℝ) :
    centeredPoissonMap ε B (fun _ ↦ n₀, vField, ϱ) ((δnStar, torusGrad δΦStar), 0) =
      slowManifoldAnnihilatorImage ε B n₀ vField ϱ δnStar δΦStar := by
  rw [centeredPoissonMap_def, slowManifoldAnnihilatorImage_def]
  have h0 : (fun (w : Torus2) (ξ : Vec2) ↦ n₀⁻¹ * (0 : PhaseFn) w ξ) = 0 := by ext w ξ; simp
  have hv0 : velGrad (0 : PhaseFn) = 0 := by ext w η k; simp [velGrad_apply]
  have hq0 : phaseSpatialGrad (0 : PhaseFn) = 0 := by
    ext w η k; simp [phaseSpatialGrad_apply, phaseSpatialPartial_def]
  have hYG : velVecMoment (0 : PhaseVec) ϱ = 0 := by ext w i; simp [velVecMoment_apply]
  have hTG : (fun w ↦ Matrix.of fun i j ↦ n₀ *
      velMoment (fun y ξ ↦ velPartial i (0 : PhaseFn) y ξ * ξ j) ϱ w) = 0 := by
    ext w i j; simp [velMoment_def]
  have hT0 : ∀ w, torusTensorDiv (0 : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) w = 0 := fun w ↦ by
    ext j; simp [torusTensorDiv_apply]
  have hdivΦ : ∀ z, torusDiv (fun w ↦ n₀ • torusGrad δΦStar w) z = n₀ * torusLaplacian δΦStar z :=
    fun z ↦ by
      rw [torusDiv_const_smul, torusLaplacian_def, torusDiv_def]; simp only [torusGrad_apply]
  refine Prod.ext (funext fun z ↦ by dsimp only; rw [hdivΦ z]; ring) (Prod.ext ?_ ?_)
  · ext z i; dsimp only; rw [h0, hq0, hTG, hYG, hdivΦ z, hT0 z]
    rw [show torusGrad (fun w ↦ ⟪torusGrad δΦStar w, n₀⁻¹ • vField w⟫_ℝ) z =
        n₀⁻¹ • torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z from by
        rw [show (fun w ↦ ⟪torusGrad δΦStar w, n₀⁻¹ • vField w⟫_ℝ) =
            fun w ↦ n₀⁻¹ * ⟪vField w, torusGrad δΦStar w⟫_ℝ from
          funext fun w ↦ by rw [inner_smul_right, real_inner_comm], torusGrad_const_mul],
      show velMoment (0 : PhaseFn) ϱ = 0 by ext w; simp [velMoment_def]]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.zero_apply, PiLp.zero_apply,
      smul_eq_mul, torusGrad_apply, torusPartial_zero, sub_zero, add_zero]
    field_simp [hn₀]; ring
  · ext z ξ; dsimp only; rw [h0, hv0, hq0, hYG, hTG]
    rw [show (fun w η ↦ (ε * (n₀ * ϱ w η)) • ((0 : PhaseVec) w η - (0 : Torus2 → Vec2) w)) = 0 by
        ext w η i; simp,
      show phaseSpatialDiv (0 : PhaseVec) z ξ = 0 by simp [phaseSpatialDiv_def],
      show (fun w η ↦ (n₀ * ϱ w η) •
          (-ε • torusGrad (fun y ↦ ⟪η, torusGrad δΦStar y - (0 : Torus2 → Vec2) y⟫_ℝ) w +
            (ε * n₀⁻¹) • torusTensorDiv (0 : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) w -
            ε • (0 : PhaseVec) w η + ε • (0 : Torus2 → Vec2) w +
            (B w - ε * fluidVorticity (fun _ ↦ n₀) vField w) •
              rotJ ((0 : PhaseVec) w η - (0 : Torus2 → Vec2) w))) =
        fun w η ↦ (-n₀) • ((ε * ϱ w η) • torusGrad (fun y ↦ ⟪η, torusGrad δΦStar y⟫_ℝ) w) from by
        ext w η j; rw [hT0 w]
        simp only [Pi.zero_apply, sub_zero, smul_zero, add_zero, map_zero, PiLp.smul_apply,
          smul_eq_mul]; ring,
      show velDiv (fun w η ↦ (-n₀) • ((ε * ϱ w η) •
          torusGrad (fun y ↦ ⟪η, torusGrad δΦStar y⟫_ℝ) w)) z ξ =
        (-n₀) * velDiv (fun w η ↦ (ε * ϱ w η) •
          torusGrad (fun y ↦ ⟪η, torusGrad δΦStar y⟫_ℝ) w) z ξ from by
        simp only [velDiv_def, PiLp.smul_apply, smul_eq_mul, velPartial_spatial_mul]; ring]
    field_simp [hn₀]; ring

/-- **Proposition 1 Part A** (`PD_proposition`, `manuscript.tex:348`): Poisson-Dirac condition
$T_\sigma\Sigma \cap \widehat{\pi}_E(T_\sigma\Sigma^\circ) = \{0\}$ stated directly in terms of
`centeredPoissonMap`. -/
theorem slowManifold_poissonDirac_condition {ε n₀ : ℝ} (hε : ε ≠ 0) (hn₀ : n₀ ≠ 0)
    (B : Torus2 → ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) {α : SemidirectAlg}
    (hα : IsRegularCovec α) (hα_ann : IsSlowManifoldAnnihilator α)
    (htan : IsSlowManifoldTangent (centeredPoissonMap ε B (fun _ ↦ n₀, vField, ϱ) α)) :
    centeredPoissonMap ε B (fun _ ↦ n₀, vField, ϱ) α = 0 := by
  rw [isRegularCovec_iff] at hα; rw [isSlowManifoldAnnihilator_iff] at hα_ann
  obtain ⟨hα1_mean, ⟨δΦ, hδΦ_sm, hδΦ_mean, hα2_eq⟩, hα3_eq⟩ := hα_ann
  have hα_eq : α = ((α.1.1, torusGrad δΦ), 0) := Prod.ext (Prod.ext rfl hα2_eq) hα3_eq
  rw [hα_eq, slowManifoldAnnihilatorImage_eq_centeredPoissonMap ε hn₀ B vField ϱ α.1.1 δΦ]
    at htan ⊢
  exact (slowManifold_poissonDirac_transverse hε hn₀ B vField ϱ hα.1 hα1_mean hδΦ_sm hδΦ_mean
    htan).2.2

/-! ### 2. QNVP Hamiltonian Vector Field `qnvpPoissonMap`, Regularity, and Tangency -/

private lemma isSchwartzPhase_phaseSpatialDiv' {F : PhaseVec}
    (hF : ∀ i : Fin 2, IsSchwartzPhase (fun w ξ ↦ F w ξ i)) :
    IsSchwartzPhase (phaseSpatialDiv F) := by
  rw [show phaseSpatialDiv F = fun w ξ ↦
      phaseSpatialPartial 0 (fun y η ↦ F y η 0) w ξ +
        phaseSpatialPartial 1 (fun y η ↦ F y η 1) w ξ from
    funext₂ fun _ _ ↦ by
      rw [phaseSpatialDiv_def, torusDiv_def, phaseSpatialPartial_def, phaseSpatialPartial_def]]
  exact ((hF 0).phaseSpatialPartial 0).add ((hF 1).phaseSpatialPartial 1)

private lemma isSchwartzPhase_velDiv' {F : PhaseVec}
    (hF : ∀ i : Fin 2, IsSchwartzPhase (fun w ξ ↦ F w ξ i)) :
    IsSchwartzPhase (velDiv F) := by
  rw [show velDiv F = fun w ξ ↦
      velPartial 0 (fun y η ↦ F y η 0) w ξ + velPartial 1 (fun y η ↦ F y η 1) w ξ from
    funext₂ fun _ _ ↦ velDiv_def _ _ _]
  exact ((hF 0).velPartial 0).add ((hF 1).velPartial 1)

/-- Regularity preservation for the transformed Poisson bivector map `centeredPoissonMap`. -/
theorem isRegularAmbient_centeredPoissonMap (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {m : AmbientTriple} (hm : IsRegularAmbient m) (hne : ∀ z, m.1 z ≠ 0)
    {δG : SemidirectAlg} (hδG : IsRegularCovec δG) :
    IsRegularAmbient (centeredPoissonMap ε B m δG) := by
  rw [isRegularAmbient_iff] at hm ⊢; rw [isRegularCovec_iff] at hδG
  let hG : PhaseFn := fun w ξ ↦ (m.1 w)⁻¹ * δG.2 w ξ
  let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
  let YG : Torus2 → Vec2 := velVecMoment (velGrad hG) m.2.2
  let QG : Torus2 → Vec2 := velVecMoment (phaseSpatialGrad hG) m.2.2
  let TG : Torus2 → Matrix (Fin 2) (Fin 2) ℝ := fun w ↦
    Matrix.of fun i j ↦ m.1 w * velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) m.2.2 w
  have hhG : IsPolyGrowthPhase hG := (hm.1.inv hne).isPolyGrowthPhase_spatial.mul hδG.2.2
  have hu : IsSmoothTorusVec u := IsSmoothTorusVec.smul_fun (hm.1.inv hne) hm.2.1
  have hYG : IsSmoothTorusVec YG := isSmoothTorusVec_velGradMoment hhG hm.2.2
  have hQG : IsSmoothTorusVec QG := hm.2.2.isSmoothTorusVec_velVecMoment fun i ↦ by
    simpa only [phaseSpatialGrad_apply] using hhG.phaseSpatialPartial i
  have hTG : IsSmoothTorusMat TG := (isSmoothTorusMat_iff _).mpr fun i j ↦
    hm.1.mul_fun
      (((hhG.velPartial i).mul (isPolyGrowthPhase_velCoord j)).isSmoothTorus_velMoment hm.2.2)
  have hΩ : IsSmoothTorus (fluidVorticity m.1 m.2.1) := hm.1.fluidVorticity hne hm.2.1
  have hXGs := (isSmoothTorusVec_iff _).mp (hδG.2.1.sub hYG)
  have hYGs := (isSmoothTorusVec_iff YG).mp hYG
  have hQGs := (isSmoothTorusVec_iff QG).mp hQG
  have hTGs := (isSmoothTorusVec_iff (torusTensorDiv TG)).mp hTG.torusTensorDiv
  rw [centeredPoissonMap_def]
  refine ⟨((IsSmoothTorusVec.smul_fun hm.1 hδG.2.1).torusDiv).const_mul (-ε), ?_, ?_⟩
  · have ht1 : IsSmoothTorusVec
        (fun z ↦ -(ε * m.1 z) • torusGrad (fun w ↦ ⟪δG.1.2 w, u w⟫_ℝ) z) := by
      rw [show (fun z ↦ -(ε * m.1 z) • torusGrad (fun w ↦ ⟪δG.1.2 w, u w⟫_ℝ) z) =
          fun z ↦ (-(ε * m.1 z)) • torusGrad (fun w ↦ ⟪δG.1.2 w, u w⟫_ℝ) z from
        funext fun z ↦ by ext i; simp [PiLp.smul_apply]]
      exact IsSmoothTorusVec.smul_fun (hm.1.const_mul ε).neg_fun (hδG.2.1.inner_fun hu).torusGrad
    exact ((((ht1.sub (IsSmoothTorusVec.smul_fun
        ((IsSmoothTorusVec.smul_fun hm.1 hδG.2.1).torusDiv.const_mul ε) hu)).sub
      (IsSmoothTorusVec.smul_fun ((hm.1.const_mul ε).mul_fun hΩ) hδG.2.1.rotJ)).sub
      (hTG.torusTensorDiv.const_smul ε)).sub
      (IsSmoothTorusVec.smul_fun (hm.1.const_mul ε)
        ((hδG.1.torusGrad.sub (hhG.isSmoothTorus_velMoment hm.2.2).torusGrad).add hQG))).add
      (IsSmoothTorusVec.smul_fun (hm.1.mul_fun hB) hδG.2.1.rotJ)
  · have hadv : IsSchwartzPhase
        (fun z ξ ↦ -ε * m.1 z * ⟪δG.1.2 z, phaseSpatialGrad m.2.2 z ξ⟫_ℝ) := by
      have hdGs := (isSmoothTorusVec_iff δG.1.2).mp hδG.2.1
      rw [show (fun z ξ ↦ -ε * m.1 z * ⟪δG.1.2 z, phaseSpatialGrad m.2.2 z ξ⟫_ℝ) =
          fun z ξ ↦ (-ε * m.1 z * δG.1.2 z 0) * phaseSpatialPartial 0 m.2.2 z ξ +
            (-ε * m.1 z * δG.1.2 z 1) * phaseSpatialPartial 1 m.2.2 z ξ from
        funext₂ fun z ξ ↦ by simp only [inner_vec2_eq, phaseSpatialGrad_apply]; ring]
      exact (((hm.1.const_mul (-ε)).mul_fun (hdGs 0)).mul_isSchwartzPhase
          (hm.2.2.phaseSpatialPartial 0)).add
        (((hm.1.const_mul (-ε)).mul_fun (hdGs 1)).mul_isSchwartzPhase
          (hm.2.2.phaseSpatialPartial 1))
    have hjS : ∀ i : Fin 2, IsSchwartzPhase
        (fun w ξ ↦ ((ε * (m.1 w * m.2.2 w ξ)) • (velGrad hG w ξ - YG w)) i) := fun i ↦ by
      rw [show (fun w ξ ↦ ((ε * (m.1 w * m.2.2 w ξ)) • (velGrad hG w ξ - YG w)) i) =
          fun w ξ ↦ ε * (velPartial i hG w ξ - YG w i) * (m.1 w * m.2.2 w ξ) from
        funext₂ fun w ξ ↦ by
          simp only [PiLp.smul_apply, PiLp.sub_apply, velGrad_apply, smul_eq_mul]; ring]
      exact (((hhG.velPartial i).sub (hYGs i).isPolyGrowthPhase_spatial).const_mul
        ε).mul_isSchwartzPhase (hm.1.mul_isSchwartzPhase hm.2.2)
    have hjV : ∀ i : Fin 2, IsSchwartzPhase
        (fun w ξ ↦ ((m.1 w * m.2.2 w ξ) •
          (-ε • torusGrad (fun y ↦ ⟪ξ, δG.1.2 y - YG y⟫_ℝ) w +
            (ε * (m.1 w)⁻¹) • torusTensorDiv TG w -
            ε • phaseSpatialGrad hG w ξ + ε • QG w +
            (B w - ε * fluidVorticity m.1 m.2.1 w) • rotJ (velGrad hG w ξ - YG w))) i) :=
      fun i ↦ by
        have hrot : IsPolyGrowthPhase (fun w ξ ↦ rotJ (velGrad hG w ξ - YG w) i) := by
          fin_cases i
          · change IsPolyGrowthPhase (fun w ξ ↦ rotJ (velGrad hG w ξ - YG w) (0 : Fin 2))
            rw [show (fun w ξ ↦ rotJ (velGrad hG w ξ - YG w) (0 : Fin 2)) =
                fun w ξ ↦ -(velPartial 1 hG w ξ - YG w 1) from
              funext₂ fun w ξ ↦ by simp only [velGrad_apply, PiLp.sub_apply, rotJ_apply_zero]]
            exact ((hhG.velPartial 1).sub (hYGs 1).isPolyGrowthPhase_spatial).neg
          · change IsPolyGrowthPhase (fun w ξ ↦ rotJ (velGrad hG w ξ - YG w) (1 : Fin 2))
            rw [show (fun w ξ ↦ rotJ (velGrad hG w ξ - YG w) (1 : Fin 2)) =
                fun w ξ ↦ velPartial 0 hG w ξ - YG w 0 from
              funext₂ fun w ξ ↦ by simp [velGrad_apply]]
            exact (hhG.velPartial 0).sub (hYGs 0).isPolyGrowthPhase_spatial
        have h1 : IsPolyGrowthPhase
            (fun w ξ ↦ (-ε) * torusGrad (fun y ↦ ⟪ξ, δG.1.2 y - YG y⟫_ℝ) w i) := by
          rw [show (fun w ξ ↦ (-ε) * torusGrad (fun y ↦ ⟪ξ, δG.1.2 y - YG y⟫_ℝ) w i) =
              fun w ξ ↦ (-ε) * (ξ 0 * torusPartial i (fun y ↦ (δG.1.2 y - YG y) 0) w +
                ξ 1 * torusPartial i (fun y ↦ (δG.1.2 y - YG y) 1) w) from funext₂ fun w ξ ↦ by
            rw [torusGrad_apply, show (fun y ↦ ⟪ξ, δG.1.2 y - YG y⟫_ℝ) =
                fun y ↦ ξ 0 * (δG.1.2 y - YG y) 0 + ξ 1 * (δG.1.2 y - YG y) 1 from
              funext fun y ↦ inner_vec2_eq _ _,
              torusPartial_add ((hXGs 0).const_mul (ξ 0)) ((hXGs 1).const_mul (ξ 1)) i w,
              torusPartial_const_mul, torusPartial_const_mul]]
          exact (((isPolyGrowthPhase_velCoord 0).mul
                ((hXGs 0).torusPartial i).isPolyGrowthPhase_spatial).add
              ((isPolyGrowthPhase_velCoord 1).mul
                ((hXGs 1).torusPartial i).isPolyGrowthPhase_spatial)).const_mul (-ε)
        rw [show (fun w ξ ↦ ((m.1 w * m.2.2 w ξ) •
            (-ε • torusGrad (fun y ↦ ⟪ξ, δG.1.2 y - YG y⟫_ℝ) w +
              (ε * (m.1 w)⁻¹) • torusTensorDiv TG w -
              ε • phaseSpatialGrad hG w ξ + ε • QG w +
              (B w - ε * fluidVorticity m.1 m.2.1 w) • rotJ (velGrad hG w ξ - YG w))) i) =
            fun w ξ ↦ (((-ε) * torusGrad (fun y ↦ ⟪ξ, δG.1.2 y - YG y⟫_ℝ) w i +
                ((ε * (m.1 w)⁻¹) * torusTensorDiv TG w i) -
                ε * phaseSpatialPartial i hG w ξ + ε * QG w i) +
                (B w - ε * fluidVorticity m.1 m.2.1 w) * rotJ (velGrad hG w ξ - YG w) i) *
              (m.1 w * m.2.2 w ξ) from funext₂ fun w ξ ↦ by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              phaseSpatialGrad_apply]; ring]
        exact ((((h1.add
              (((hm.1.inv hne).const_mul ε).mul_fun (hTGs i)).isPolyGrowthPhase_spatial).sub
            ((hhG.phaseSpatialPartial i).const_mul ε)).add
          ((hQGs i).const_mul ε).isPolyGrowthPhase_spatial).add
          ((hB.sub_fun (hΩ.const_mul ε)).isPolyGrowthPhase_spatial.mul hrot)).mul_isSchwartzPhase
          (hm.1.mul_isSchwartzPhase hm.2.2)
    exact (hm.1.inv hne).mul_isSchwartzPhase
      ((hadv.sub (isSchwartzPhase_phaseSpatialDiv' hjS)).sub (isSchwartzPhase_velDiv' hjV))

/-- QNVP Hamiltonian vector field $X_G = \widehat{\pi}_E(\widetilde{dG_\sigma})$ on the slow
manifold $\Sigma$ (`manuscript.tex:350-402`). -/
def qnvpPoissonMap (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn)
    (δG : SemidirectAlg) : AmbientTriple :=
  centeredPoissonMap ε B (fun _ ↦ n₀, vField, ϱ)
    (slowManifoldCovecExtension ε B n₀ vField ϱ δG)

theorem qnvpPoissonMap_def (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (δG : SemidirectAlg) :
    qnvpPoissonMap ε B n₀ vField ϱ δG =
      centeredPoissonMap ε B (fun _ ↦ n₀, vField, ϱ)
        (slowManifoldCovecExtension ε B n₀ vField ϱ δG) := by rfl

/-- Regularity of the QNVP Hamiltonian vector field `qnvpPoissonMap`. -/
theorem isRegularAmbient_qnvpPoissonMap (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δG : SemidirectAlg} (hδG : IsRegularCovec δG) :
    IsRegularAmbient (qnvpPoissonMap ε B n₀ vField ϱ δG) :=
  isRegularAmbient_centeredPoissonMap ε hB
    ((isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const n₀, hv, hϱ⟩) (fun _ ↦ hn₀)
    (hδG.slowManifoldCovecExtension ε hB hn₀ hv hϱ)

/-- The density evolution component of `qnvpPoissonMap` vanishes identically whenever
$\partial_{\bm{q}} \cdot (\delta G / \delta\bm{\pi}) = 0$. -/
theorem qnvpPoissonMap_density_eq_zero (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ)
    (vField : Torus2 → Vec2) (ϱ : PhaseFn) {δG : SemidirectAlg}
    (hδG_cov : IsSlowManifoldCovec δG) :
    (qnvpPoissonMap ε B n₀ vField ϱ δG).1 = 0 := by
  rw [isSlowManifoldCovec_iff] at hδG_cov; ext z
  rw [qnvpPoissonMap_def, centeredPoissonMap_def, slowManifoldCovecExtension_def]
  dsimp only; rw [torusDiv_const_smul, hδG_cov.2 z]; simp

/-- Tangency of the QNVP Hamiltonian vector field to $T_\sigma\Sigma$ (`manuscript.tex:350-402`):
`qnvpPoissonMap` maps every regular slow-manifold covector into `IsSlowManifoldTangent`. -/
theorem isSlowManifoldTangent_qnvpPoissonMap {ε : ℝ} (hε : ε ≠ 0) {B : Torus2 → ℝ}
    (hB : IsSmoothTorus B) {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2}
    (hv : IsSmoothTorusVec vField) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δG : SemidirectAlg} (hδG : IsRegularCovec δG) (hδG_cov : IsSlowManifoldCovec δG) :
    IsSlowManifoldTangent (qnvpPoissonMap ε B n₀ vField ϱ δG) := by
  have hreg := isRegularAmbient_qnvpPoissonMap ε hB hn₀ hv hϱ hδG
  have hdens := qnvpPoissonMap_density_eq_zero ε B n₀ vField ϱ hδG_cov
  have hm : IsRegularAmbient (fun _ ↦ n₀, vField, ϱ) :=
    (isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const n₀, hv, hϱ⟩
  have hδG_ext := hδG.slowManifoldCovecExtension ε hB hn₀ hv hϱ
  rw [isSlowManifoldTangent_iff]
  refine ⟨fun z ↦ by rw [hdens]; exact congr_fun (torusGrad_const 0) z, fun z ↦ ?_⟩
  refine eq_zero_of_integral_mul_eq_zero ((isRegularAmbient_iff _).mp hreg).2.1.torusDiv
    (fun φ hφ ↦ ?_) z
  let α : SemidirectAlg := ((0, torusGrad φ), 0)
  have hα_reg : IsRegularCovec α :=
    (isRegularCovec_iff _).mpr ⟨isSmoothTorus_const 0, hφ.torusGrad, isPolyGrowthPhase_zero⟩
  have hpair_zero : sStarPairing (qnvpPoissonMap ε B n₀ vField ϱ δG) α = 0 := by
    rw [qnvpPoissonMap_def, ← centeredBracketCovec_eq_pairing ε hB hm (fun _ ↦ hn₀) hα_reg hδG_ext,
      centeredBracketCovec_skew,
      centeredBracketCovec_eq_pairing ε hB hm (fun _ ↦ hn₀) hδG_ext hα_reg,
      slowManifoldAnnihilatorImage_eq_centeredPoissonMap ε hn₀ B vField ϱ 0 φ,
      show sStarPairing (slowManifoldAnnihilatorImage ε B n₀ vField ϱ 0 φ)
          (slowManifoldCovecExtension ε B n₀ vField ϱ δG) = 0 from
        sStarPairing_slowManifoldCovecExtension_annihilator hε hB hn₀ hv hϱ hδG hδG_cov
          (isSmoothTorus_const 0) hφ, neg_zero]
  have hgrad_zero :
      (∫ w, ⟪torusGrad φ w, (qnvpPoissonMap ε B n₀ vField ϱ δG).2.1 w⟫_ℝ ∂torusMeasure) = 0 := by
    simpa [sStarPairing_def, α] using hpair_zero
  have hibp := integral_torusGrad_inner hφ ((isRegularAmbient_iff _).mp hreg).2.1
  have hmul : (∫ w, torusDiv (qnvpPoissonMap ε B n₀ vField ϱ δG).2.1 w * φ w ∂torusMeasure) =
      ∫ w, φ w * torusDiv (qnvpPoissonMap ε B n₀ vField ϱ δG).2.1 w ∂torusMeasure := by
    congr 1; ext w; ring
  linarith

/-- Fundamental pairing identity for the induced QNVP bracket:
$\{F, G\}_\Sigma(\sigma) = \langle X_G(\sigma), \delta F \rangle$ (`manuscript.tex:350-402`). -/
theorem qnvpBracketCovec_eq_pairing {ε : ℝ} (hε : ε ≠ 0) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δF δG : SemidirectAlg} (hδF : IsRegularCovec δF) (hδG : IsRegularCovec δG)
    (hδF_cov : IsSlowManifoldCovec δF) (hδG_cov : IsSlowManifoldCovec δG) :
    qnvpBracketCovec ε B δF δG n₀ vField ϱ =
      sStarPairing (qnvpPoissonMap ε B n₀ vField ϱ δG) δF := by
  have hm : IsRegularAmbient (fun _ ↦ n₀, vField, ϱ) :=
    (isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const n₀, hv, hϱ⟩
  rw [← qnvpBracketCovec_eq_centeredBracketCovec_extension ε hB hn₀ hv hϱ hδF hδG hδF_cov hδG_cov,
    centeredBracketCovec_eq_pairing ε hB hm (fun _ ↦ hn₀)
      (hδF.slowManifoldCovecExtension ε hB hn₀ hv hϱ)
      (hδG.slowManifoldCovecExtension ε hB hn₀ hv hϱ),
    ← qnvpPoissonMap_def,
    sStarPairing_slowManifoldCovecExtension_tangent ε hB hn₀ hv hϱ hδF
      (isRegularAmbient_qnvpPoissonMap ε hB hn₀ hv hϱ hδG)
      (isSlowManifoldTangent_qnvpPoissonMap hε hB hn₀ hv hϱ hδG hδG_cov)]

/-! ### 3. Pushforward Identity $\{F, G\}_E = E_*\{E^* F, E^* G\}_{\mathfrak{s}^*}$ -/

/-- Exact velocity-shift transformation between `singleParticleBracket` and `singleElectronBracket`:
$\{\tau_{n^{-1}\bm{P}}^* h, \tau_{n^{-1}\bm{P}}^* k\}_0(\bm{q}, \bm{v}) =
\{h, k\}_e(\bm{q}, \bm{v} - n(\bm{q})^{-1}\bm{P}(\bm{q}))$ (`manuscript.tex:238, 262`). -/
theorem singleParticleBracket_velShift (ε : ℝ) (B : Torus2 → ℝ)
    {n : Torus2 → ℝ} (hn : IsSmoothTorus n) (hne : ∀ z, n z ≠ 0)
    {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P)
    {h k : PhaseFn} (hh : IsSmoothPhase h) (hk : IsSmoothPhase k) (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B
        (velShift (fun w ↦ (n w)⁻¹ • P w) h)
        (velShift (fun w ↦ (n w)⁻¹ • P w) k) z v =
      singleElectronBracket ε B n P h k z (v - (n z)⁻¹ • P z) := by
  have hu : IsSmoothTorusVec (fun w ↦ (n w)⁻¹ • P w) := IsSmoothTorusVec.smul_fun (hn.inv hne) hP
  rw [singleParticleBracket_eq_partials, singleElectronBracket_eq_singleParticleBracket,
    singleParticleBracket_eq_partials, fluidVorticity_def, torusVorticity_eq_curl]
  simp only [velPartial_velShift, phaseSpatialPartial_velShift hu hh,
    phaseSpatialPartial_velShift hu hk, inner_vec2_eq, velGrad_apply, vec2Mk_zero_apply,
    vec2Mk_one_apply]
  ring

/-- Exact pushforward identity $\{F, G\}_E(m) = \{E^* F, E^* G\}_{\mathfrak{s}^*}(E^{-1}(m))$
(`manuscript.tex:238`): `centeredBracketCovec` equals `sStarBracketCovec` evaluated on the
chain-rule pullback covectors `centeredPullbackCovec` at the inverse image `momentTransformInv`. -/
theorem centeredBracketCovec_eq_sStarBracketCovec (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {m : AmbientTriple} (hm : IsRegularAmbient m) (hne : ∀ z, m.1 z ≠ 0)
    {δF δG : SemidirectAlg} (hδF : IsRegularCovec δF) (hδG : IsRegularCovec δG) :
    centeredBracketCovec ε B δF δG m =
      sStarBracketCovec ε B (centeredPullbackCovec m δF) (centeredPullbackCovec m δG)
        (momentTransformInv m) := by
  rw [← centeredBracketRawCovec_eq_centeredBracketCovec ε hB hm hne hδF hδG]
  rw [isRegularAmbient_iff] at hm
  let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
  let hOf : SemidirectAlg → PhaseFn := fun Z w ξ ↦ (m.1 w)⁻¹ * Z.2 w ξ
  let YOf : SemidirectAlg → Torus2 → Vec2 := fun Z ↦ velVecMoment (velGrad (hOf Z)) m.2.2
  let XOf : SemidirectAlg → Torus2 → Vec2 := fun Z z ↦ Z.1.2 z - YOf Z z
  let ψOf : SemidirectAlg → Torus2 → ℝ := fun Z z ↦
    Z.1.1 z - velMoment (hOf Z) m.2.2 z + ⟪u z, YOf Z z⟫_ℝ
  let ΦOf : SemidirectAlg → PhaseFn := fun Z z ξ ↦
    Z.1.1 z - velMoment (hOf Z) m.2.2 z + ⟪u z, Z.1.2 z⟫_ℝ + ⟪ξ, Z.1.2 z⟫_ℝ - ⟪ξ, YOf Z z⟫_ℝ
  have hu : IsSmoothTorusVec u := IsSmoothTorusVec.smul_fun (hm.1.inv hne) hm.2.1
  have hhOf : ∀ {Z}, IsRegularCovec Z → IsPolyGrowthPhase (hOf Z) := fun hZ ↦
    (hm.1.inv hne).isPolyGrowthPhase_spatial.mul ((isRegularCovec_iff _).mp hZ).2.2
  have hYOf : ∀ {Z}, IsRegularCovec Z → IsSmoothTorusVec (YOf Z) := fun hZ ↦
    isSmoothTorusVec_velGradMoment (hhOf hZ) hm.2.2
  have hXOf : ∀ {Z}, IsRegularCovec Z → IsSmoothTorusVec (XOf Z) := fun hZ ↦
    ((isRegularCovec_iff _).mp hZ).2.1.sub (hYOf hZ)
  have hψOf : ∀ {Z}, IsRegularCovec Z → IsSmoothTorus (ψOf Z) := fun hZ ↦
    (((isRegularCovec_iff _).mp hZ).1.sub_fun ((hhOf hZ).isSmoothTorus_velMoment hm.2.2)).add_fun
      (hu.inner_fun (hYOf hZ))
  have hΦ_eq : ∀ Z : SemidirectAlg, fluidEmbed (centeredPullbackCovec m Z).1 = velShift u (ΦOf Z) :=
    fun Z ↦ by
      ext z v; simp only [fluidEmbed_apply, centeredPullbackCovec_def, velShift_apply, ΦOf, u, hOf,
        YOf, inner_sub_left, inner_sub_right]; ring
  have hΦ_poly : ∀ {Z}, IsRegularCovec Z → IsPolyGrowthPhase (ΦOf Z) := fun {Z} hZ ↦ by
    have hZ' := (isRegularCovec_iff _).mp hZ
    rw [show ΦOf Z = fun z ξ ↦ (Z.1.1 z - velMoment (hOf Z) m.2.2 z + ⟪u z, Z.1.2 z⟫_ℝ) +
        ⟪ξ, XOf Z z⟫_ℝ from funext₂ fun z ξ ↦ by dsimp only [ΦOf, XOf]; rw [inner_sub_right]; ring]
    exact ((hZ'.1.sub_fun ((hhOf hZ).isSmoothTorus_velMoment hm.2.2)).add_fun
      (hu.inner_fun hZ'.2.1)).isPolyGrowthPhase_spatial.add (hXOf hZ).isPolyGrowthPhase_inner
  have hBeff : IsSmoothTorus (fun w ↦ B w - ε * fluidVorticity m.1 m.2.1 w) :=
    hB.sub_fun ((hm.1.fluidVorticity hne hm.2.1).const_mul ε)
  have hp1 : IsSchwartzPhase (fun z ξ ↦ singleElectronBracket ε B m.1 m.2.1 (hOf δF) (hOf δG) z ξ *
      (m.1 z * m.2.2 z ξ)) := by
    rw [singleElectronBracket_eq_singleParticleBracket]
    exact ((hhOf hδF).singleParticleBracket ε hBeff (hhOf hδG)).mul_isSchwartzPhase
      (hm.1.mul_isSchwartzPhase hm.2.2)
  have hp2 : IsSchwartzPhase (fun z ξ ↦ (singleElectronBracket ε B m.1 m.2.1 (ΦOf δF) (hOf δG) z ξ -
      singleElectronBracket ε B m.1 m.2.1 (ΦOf δG) (hOf δF) z ξ) * (m.1 z * m.2.2 z ξ)) := by
    rw [singleElectronBracket_eq_singleParticleBracket,
      singleElectronBracket_eq_singleParticleBracket]
    exact (((hΦ_poly hδF).singleParticleBracket ε hBeff (hhOf hδG)).sub
      ((hΦ_poly hδG).singleParticleBracket ε hBeff (hhOf hδF))).mul_isSchwartzPhase
      (hm.1.mul_isSchwartzPhase hm.2.2)
  have hfluid1 : -(∫ z, (ε * (⟪XOf δF z, torusGrad (ψOf δG) z⟫_ℝ -
        ⟪XOf δG z, torusGrad (ψOf δF) z⟫_ℝ) -
        B z * ⟪XOf δF z, rotJ (XOf δG z)⟫_ℝ) * m.1 z ∂torusMeasure) =
      (-ε * ∫ z, (⟪XOf δF z, torusGrad (ψOf δG) z⟫_ℝ - ⟪XOf δG z, torusGrad (ψOf δF) z⟫_ℝ) *
          m.1 z ∂torusMeasure) +
      ∫ z, B z * ⟪XOf δF z, rotJ (XOf δG z)⟫_ℝ * m.1 z ∂torusMeasure := by
    have hi1 := (((hXOf hδF).inner_fun (hψOf hδG).torusGrad).sub_fun
      ((hXOf hδG).inner_fun (hψOf hδF).torusGrad)).mul_fun hm.1
    have hi2 := (hB.mul_fun ((hXOf hδF).inner_fun (hXOf hδG).rotJ)).mul_fun hm.1
    rw [show (fun z ↦ (ε * (⟪XOf δF z, torusGrad (ψOf δG) z⟫_ℝ -
          ⟪XOf δG z, torusGrad (ψOf δF) z⟫_ℝ) - B z * ⟪XOf δF z, rotJ (XOf δG z)⟫_ℝ) * m.1 z) =
        fun z ↦ ε * ((⟪XOf δF z, torusGrad (ψOf δG) z⟫_ℝ -
          ⟪XOf δG z, torusGrad (ψOf δF) z⟫_ℝ) * m.1 z) -
          B z * ⟪XOf δF z, rotJ (XOf δG z)⟫_ℝ * m.1 z from funext fun _ ↦ by ring,
      integral_sub (hi1.const_mul ε).integrable hi2.integrable, integral_const_mul]
    ring
  have hkin : (∫ z, ∫ v,
      (singleParticleBracket ε B (centeredPullbackCovec m δF).2 (centeredPullbackCovec m δG).2 z v +
        singleParticleBracket ε B (fluidEmbed (centeredPullbackCovec m δF).1)
          (centeredPullbackCovec m δG).2 z v -
        singleParticleBracket ε B (fluidEmbed (centeredPullbackCovec m δG).1)
          (centeredPullbackCovec m δF).2 z v) *
        (momentTransformInv m).2.2 z v ∂volume ∂torusMeasure) =
      (∫ z, ∫ ξ, singleElectronBracket ε B m.1 m.2.1 (hOf δF) (hOf δG) z ξ * (m.1 z * m.2.2 z ξ)
          ∂volume ∂torusMeasure) +
      (∫ z, ∫ ξ, (singleElectronBracket ε B m.1 m.2.1 (ΦOf δF) (hOf δG) z ξ -
          singleElectronBracket ε B m.1 m.2.1 (ΦOf δG) (hOf δF) z ξ) * (m.1 z * m.2.2 z ξ)
          ∂volume ∂torusMeasure) := by
    rw [← integral_phase_add hp1 hp2]
    refine integral_phase_velShift u fun z v ↦ ?_
    rw [hΦ_eq δF, hΦ_eq δG]
    simp only [centeredPullbackCovec_def, momentTransformInv_def, velShift_apply]
    rw [singleParticleBracket_velShift ε B hm.1 hne hm.2.1 (hhOf hδF).isSmoothPhase
        (hhOf hδG).isSmoothPhase,
      singleParticleBracket_velShift ε B hm.1 hne hm.2.1 (hΦ_poly hδF).isSmoothPhase
        (hhOf hδG).isSmoothPhase,
      singleParticleBracket_velShift ε B hm.1 hne hm.2.1 (hΦ_poly hδG).isSmoothPhase
        (hhOf hδF).isSmoothPhase]
    dsimp only [u, hOf]; ring
  rw [sStarBracketCovec_def, centeredBracketRawCovec_def, hkin,
    centeredPullbackCovec_def, centeredPullbackCovec_def, momentTransformInv_def]
  change _ = -(∫ z, (ε * (⟪XOf δF z, torusGrad (ψOf δG) z⟫_ℝ -
        ⟪XOf δG z, torusGrad (ψOf δF) z⟫_ℝ) -
        B z * ⟪XOf δF z, rotJ (XOf δG z)⟫_ℝ) * m.1 z ∂torusMeasure) -
      (∫ z, ε * ⟪vecBracket (XOf δF) (XOf δG) z, m.2.1 z⟫_ℝ ∂torusMeasure) + _
  rw [hfluid1, integral_const_mul]
  dsimp only [XOf, ψOf, ΦOf, YOf, hOf, u]; ring

/-! ### 4. First-Variation Operators $dE^{-1}_m$ and $(E^*)^{-1}$ -/

/-- Directional derivative $dE^{-1}_m(v)$ of the inverse moment-centering map `momentTransformInv`
at $m \in \mathfrak{s}^*$ along a constant-density tangent variation $v$ with $v.1 = 0$. -/
def dMomentTransformInv (m v : AmbientTriple) : AmbientTriple :=
  (v.1, v.2.1, fun z ξ ↦
    m.1 z * (v.2.2 z (ξ - (m.1 z)⁻¹ • m.2.1 z) -
      ⟪(m.1 z)⁻¹ • v.2.1 z, velGrad m.2.2 z (ξ - (m.1 z)⁻¹ • m.2.1 z)⟫_ℝ))

theorem dMomentTransformInv_def (m v : AmbientTriple) :
    dMomentTransformInv m v =
      (v.1, v.2.1, fun z ξ ↦
        m.1 z * (v.2.2 z (ξ - (m.1 z)⁻¹ • m.2.1 z) -
          ⟪(m.1 z)⁻¹ • v.2.1 z, velGrad m.2.2 z (ξ - (m.1 z)⁻¹ • m.2.1 z)⟫_ℝ)) := by rfl

/-- Regularity preservation for `dMomentTransformInv`. -/
theorem isRegularAmbient_dMomentTransformInv {m v : AmbientTriple} (hm : IsRegularAmbient m)
    (hne : ∀ z, m.1 z ≠ 0) (hv : IsRegularAmbient v) :
    IsRegularAmbient (dMomentTransformInv m v) := by
  rw [isRegularAmbient_iff] at hm hv ⊢
  let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
  have hu : IsSmoothTorusVec u := IsSmoothTorusVec.smul_fun (hm.1.inv hne) hm.2.1
  have hdu : IsSmoothTorusVec (fun w ↦ (m.1 w)⁻¹ • v.2.1 w) :=
    IsSmoothTorusVec.smul_fun (hm.1.inv hne) hv.2.1
  rw [dMomentTransformInv_def]
  refine ⟨hv.1, hv.2.1, ?_⟩
  rw [show (fun z ξ ↦ m.1 z * (v.2.2 z (ξ - (m.1 z)⁻¹ • m.2.1 z) -
        ⟪(m.1 z)⁻¹ • v.2.1 z, velGrad m.2.2 z (ξ - (m.1 z)⁻¹ • m.2.1 z)⟫_ℝ)) =
      fun z ξ ↦ m.1 z * (velShift u v.2.2 z ξ -
        velShift u (fun w η ↦ ⟪(m.1 w)⁻¹ • v.2.1 w, velGrad m.2.2 w η⟫_ℝ) z ξ) from
    funext₂ fun z ξ ↦ by simp only [velShift_apply, u]]
  exact hm.1.mul_isSchwartzPhase
    ((hv.2.2.velShift hu).sub ((isSchwartzPhase_inner_velGrad hdu hm.2.2).velShift hu))

/-- Right inverse $(E^*)^{-1}$ of `centeredPullbackCovec m` mapping $\mathfrak{s}$-covectors back
to centered $(n, \bm{P}, \varrho)$-covectors. -/
def sStarExtensionCovec (m : AmbientTriple) (U : SemidirectAlg) : SemidirectAlg :=
  let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
  let h : PhaseFn := velShift (-u) U.2
  let meanGrad : Torus2 → Vec2 := velVecMoment (velGrad h) m.2.2
  ((fun z ↦ U.1.1 z + velMoment h m.2.2 z - ⟪u z, meanGrad z⟫_ℝ,
    fun z ↦ U.1.2 z + meanGrad z),
   fun z η ↦ m.1 z * h z η)

theorem sStarExtensionCovec_def (m : AmbientTriple) (U : SemidirectAlg) :
    sStarExtensionCovec m U =
      let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
      let h : PhaseFn := velShift (-u) U.2
      let meanGrad : Torus2 → Vec2 := velVecMoment (velGrad h) m.2.2
      ((fun z ↦ U.1.1 z + velMoment h m.2.2 z - ⟪u z, meanGrad z⟫_ℝ,
        fun z ↦ U.1.2 z + meanGrad z),
       fun z η ↦ m.1 z * h z η) := by rfl

/-- Exact right-inverse identity `centeredPullbackCovec m (sStarExtensionCovec m U) = U`. -/
theorem centeredPullbackCovec_sStarExtensionCovec {m : AmbientTriple} (hne : ∀ z, m.1 z ≠ 0)
    (U : SemidirectAlg) :
    centeredPullbackCovec m (sStarExtensionCovec m U) = U := by
  let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
  have hh : (fun w ξ ↦ (m.1 w)⁻¹ * (m.1 w * velShift (-u) U.2 w ξ)) = velShift (-u) U.2 := by
    ext w ξ; exact inv_mul_cancel_left₀ (hne w) _
  rw [centeredPullbackCovec_def, sStarExtensionCovec_def]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · ext z; dsimp only; rw [hh]; dsimp only [u]; ring
  · ext z i; dsimp only; rw [hh]; dsimp only [u]; simp
  · ext z ξ; dsimp only; rw [hh, velShift_velShift_neg]

/-- Regularity preservation for `sStarExtensionCovec`. -/
theorem isRegularCovec_sStarExtensionCovec {m : AmbientTriple} (hm : IsRegularAmbient m)
    (hne : ∀ z, m.1 z ≠ 0) {U : SemidirectAlg} (hU : IsRegularCovec U) :
    IsRegularCovec (sStarExtensionCovec m U) := by
  rw [isRegularAmbient_iff] at hm; rw [isRegularCovec_iff] at hU ⊢
  let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
  have hu : IsSmoothTorusVec u := IsSmoothTorusVec.smul_fun (hm.1.inv hne) hm.2.1
  have hh : IsPolyGrowthPhase (velShift (-u) U.2) := hU.2.2.velShift hu.neg
  have hY : IsSmoothTorusVec (velVecMoment (velGrad (velShift (-u) U.2)) m.2.2) :=
    isSmoothTorusVec_velGradMoment hh hm.2.2
  rw [sStarExtensionCovec_def]
  exact ⟨(hU.1.add_fun (hh.isSmoothTorus_velMoment hm.2.2)).sub_fun (hu.inner_fun hY),
    hU.2.1.add hY, hm.1.isPolyGrowthPhase_spatial.mul hh⟩

/-- Exact chain-rule duality identity
$\langle dE^{-1}_m(v), E^* Z \rangle = \langle v, Z \rangle$ for $v.1 = 0$. -/
theorem sStarPairing_dMomentTransformInv_centeredPullbackCovec {m v : AmbientTriple}
    (hm : IsRegularAmbient m) (hne : ∀ z, m.1 z ≠ 0) (hv : IsRegularAmbient v)
    (hv1 : v.1 = 0) {Z : SemidirectAlg} (hZ : IsRegularCovec Z) :
    sStarPairing (dMomentTransformInv m v) (centeredPullbackCovec m Z) = sStarPairing v Z := by
  rw [isRegularAmbient_iff] at hm hv; rw [isRegularCovec_iff] at hZ
  let u : Torus2 → Vec2 := fun w ↦ (m.1 w)⁻¹ • m.2.1 w
  let h : PhaseFn := fun w η ↦ (m.1 w)⁻¹ * Z.2 w η
  let YZ : Torus2 → Vec2 := velVecMoment (velGrad h) m.2.2
  have hh : IsPolyGrowthPhase h := (hm.1.inv hne).isPolyGrowthPhase_spatial.mul hZ.2.2
  have hYZ : IsSmoothTorusVec YZ := isSmoothTorusVec_velGradMoment hh hm.2.2
  have hkin : (∫ z, ∫ ξ, velShift u h z ξ *
        (m.1 z * (v.2.2 z (ξ - u z) - ⟪(m.1 z)⁻¹ • v.2.1 z, velGrad m.2.2 z (ξ - u z)⟫_ℝ))
        ∂volume ∂torusMeasure) =
      (∫ z, ∫ η, Z.2 z η * v.2.2 z η ∂volume ∂torusMeasure) +
      ∫ z, ⟪YZ z, v.2.1 z⟫_ℝ ∂torusMeasure := by
    have hDϱ := (isSchwartzPhase_inner_velGrad hv.2.1 hm.2.2).neg
    have h1 : (∫ z, ∫ ξ, velShift u h z ξ *
          (m.1 z * (v.2.2 z (ξ - u z) - ⟪(m.1 z)⁻¹ • v.2.1 z, velGrad m.2.2 z (ξ - u z)⟫_ℝ))
          ∂volume ∂torusMeasure) =
        ∫ z, ∫ η, (Z.2 z η * v.2.2 z η + h z η * (-⟪v.2.1 z, velGrad m.2.2 z η⟫_ℝ))
          ∂volume ∂torusMeasure :=
      integral_phase_velShift u fun z ξ ↦ by
        simp only [velShift_apply, inner_smul_left, RCLike.conj_to_real, h]
        field_simp [hne z]; ring
    rw [h1, integral_phase_add (hZ.2.2.mul_isSchwartzPhase hv.2.2) (hh.mul_isSchwartzPhase hDϱ)]
    congr 1; congr 1; ext z
    rw [← integral_velDirectionalDeriv_mul (v.2.1 z) hh hm.2.2 z,
      show (fun η ↦ ⟪v.2.1 z, velGrad h z η⟫_ℝ * m.2.2 z η) =
          fun η ↦ v.2.1 z 0 * (velPartial 0 h z η * m.2.2 z η) +
            v.2.1 z 1 * (velPartial 1 h z η * m.2.2 z η) from
        funext fun η ↦ by simp only [inner_vec2_eq, velGrad_apply]; ring,
      integral_add (((hh.velPartial 0).mul_isSchwartzPhase hm.2.2).integrable_vel z |>.const_mul _)
        (((hh.velPartial 1).mul_isSchwartzPhase hm.2.2).integrable_vel z |>.const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [inner_vec2_eq, YZ, velVecMoment_apply, velGrad_apply]; ring
  have hvec : (∫ z, ⟪Z.1.2 z - YZ z, v.2.1 z⟫_ℝ ∂torusMeasure) =
      (∫ z, ⟪Z.1.2 z, v.2.1 z⟫_ℝ ∂torusMeasure) - ∫ z, ⟪YZ z, v.2.1 z⟫_ℝ ∂torusMeasure := by
    rw [show (fun z ↦ ⟪Z.1.2 z - YZ z, v.2.1 z⟫_ℝ) =
        fun z ↦ ⟪Z.1.2 z, v.2.1 z⟫_ℝ - ⟪YZ z, v.2.1 z⟫_ℝ from funext fun z ↦ inner_sub_left _ _ _,
      integral_sub (hZ.2.1.inner_fun hv.2.1).integrable (hYZ.inner_fun hv.2.1).integrable]
  rw [sStarPairing_def, sStarPairing_def, dMomentTransformInv_def, centeredPullbackCovec_def]
  change (∫ z, _ * v.1 z ∂torusMeasure) + (∫ z, ⟪Z.1.2 z - YZ z, v.2.1 z⟫_ℝ ∂torusMeasure) +
      (∫ z, ∫ ξ, velShift u h z ξ *
        (m.1 z * (v.2.2 z (ξ - u z) - ⟪(m.1 z)⁻¹ • v.2.1 z, velGrad m.2.2 z (ξ - u z)⟫_ℝ))
        ∂volume ∂torusMeasure) =
    (∫ z, Z.1.1 z * v.1 z ∂torusMeasure) + (∫ z, ⟪Z.1.2 z, v.2.1 z⟫_ℝ ∂torusMeasure) +
      ∫ z, ∫ η, Z.2 z η * v.2.2 z η ∂volume ∂torusMeasure
  rw [hv1, hvec, hkin]; simp only [Pi.zero_apply, mul_zero, integral_zero]; ring

/-- Intertwining identity for the pushed-forward Hamiltonian vector field:
$\langle dE^{-1}_m(\widehat{\pi}_E(W)), U \rangle =
\langle E^{-1}(m), [U, E^* W]_{\mathfrak{s}} \rangle$ whenever $(\widehat{\pi}_E(W)).1 = 0$. -/
theorem sStarPairing_dMomentTransformInv_centeredPoissonMap (ε : ℝ) {B : Torus2 → ℝ}
    (hB : IsSmoothTorus B) {m : AmbientTriple} (hm : IsRegularAmbient m) (hne : ∀ z, m.1 z ≠ 0)
    {W U : SemidirectAlg} (hW : IsRegularCovec W) (hU : IsRegularCovec U)
    (hv1 : (centeredPoissonMap ε B m W).1 = 0) :
    sStarPairing (dMomentTransformInv m (centeredPoissonMap ε B m W)) U =
      sStarPairing (momentTransformInv m)
        (semidirectLieBracket ε B U (centeredPullbackCovec m W)) := by
  let Z := sStarExtensionCovec m U
  have hZ : IsRegularCovec Z := isRegularCovec_sStarExtensionCovec hm hne hU
  have hZ_eq : centeredPullbackCovec m Z = U := centeredPullbackCovec_sStarExtensionCovec hne U
  have hv_reg := isRegularAmbient_centeredPoissonMap ε hB hm hne hW
  calc sStarPairing (dMomentTransformInv m (centeredPoissonMap ε B m W)) U
      = sStarPairing (dMomentTransformInv m (centeredPoissonMap ε B m W))
          (centeredPullbackCovec m Z) := by rw [hZ_eq]
    _ = sStarPairing (centeredPoissonMap ε B m W) Z :=
          sStarPairing_dMomentTransformInv_centeredPullbackCovec hm hne hv_reg hv1 hZ
    _ = centeredBracketCovec ε B Z W m :=
          (centeredBracketCovec_eq_pairing ε hB hm hne hZ hW).symm
    _ = sStarBracketCovec ε B (centeredPullbackCovec m Z) (centeredPullbackCovec m W)
          (momentTransformInv m) :=
          centeredBracketCovec_eq_sStarBracketCovec ε hB hm hne hZ hW
    _ = sStarPairing (momentTransformInv m)
          (semidirectLieBracket ε B U (centeredPullbackCovec m W)) := by
          rw [hZ_eq, sStarBracketCovec_eq_sStarPairing_semidirectLieBracket]

end Papers.arxiv_2506_21415
