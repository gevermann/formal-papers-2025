module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrushaly Shinglot, John Zweck, "Floquet
   Stability of Periodically Stationary Pulses in a Short-Pulse Fiber Laser", arXiv:2508.02735,
   https://arxiv.org/abs/2508.02735, DOI: https://doi.org/10.1137/23m1598106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02735.Model
public import PaperLib.Analysis.Fredholm.EssentialSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Fredholm.Proper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-! # Spectrum of the Monodromy Operator
Modified round-trip/monodromy operators, phase/translation eigenfunctions at $\lambda = 1$
(`prop:phtr`), $\mathbb{R}/\mathbb{C}$ linear independence, NLSE soliton remark, conjugate
spectral symmetry, and essential spectrum spiral (`arXiv:2508.02735v1`, `sec:Spectrum`). -/
public section
noncomputable section
namespace Papers.arxiv_2508_02735
open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace BesselPotentialSpace
private abbrev μR : Measure ℝ := volume
private abbrev lC {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) :=
  e.toLinearIsometry.toContinuousLinearMap
private abbrev cjC : ℂ →L[ℝ] ℂ := Complex.conjCLE
private abbrev cjLp : ScalarPulseL2 →L[ℝ] ScalarPulseL2 := cjC.compLpL 2 μR
private abbrev aF := angularFourierₗᵢ ℂ
private abbrev s2v := scalarToVecPulse
private abbrev eR := embedRealPulse
private abbrev cP := complexifyPulseCLM
private abbrev sL2 := ScalarPulseL2
private abbrev cPV := ComplexPulseVecL2
private abbrev aM := angularMultiplierCLM ℂ
private abbrev mOp : Lp ℂ ∞ μR → sL2 →L[ℂ] sL2 := Lp.multiplicationOperator
private abbrev mulCLM (m : Lp ℂ ∞ μR) := lC s2v ∘L (aM m).restrictScalars ℝ ∘L lC s2v.symm
private abbrev cI := Complex.I
private abbrev cExp := Complex.exp
private theorem csm {E : Type*} [SMul ℝ E] [MulAction ℂ E] [IsScalarTower ℝ ℂ E] (r : ℝ)
    (x : E) : r • x = (r : ℂ) • x := by rw [← smul_one_smul ℂ r, Complex.real_smul, mul_one]
/-! ### 1. Modified Round-Trip and Monodromy Operators -/
/-- Modified round-trip operator absorbing the constant round-trip phase shift $\theta$. -/
def modifiedRoundTripOp (R : PulseL2 → PulseL2) (θ : ℝ) : PulseL2 → PulseL2 :=
  fun ψ ↦ rotOp (-θ) (R ψ)
theorem modifiedRoundTripOp_def (R : PulseL2 → PulseL2) (θ : ℝ) :
    modifiedRoundTripOp R θ = fun ψ ↦ rotOp (-θ) (R ψ) := by rfl
@[simp] theorem modifiedRoundTripOp_apply (R : PulseL2 → PulseL2) (θ : ℝ) (ψ : PulseL2) :
    modifiedRoundTripOp R θ ψ = rotOp (-θ) (R ψ) := by rfl
/-- Modified real monodromy operator on $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def modifiedMonodromyOp (M : PulseL2 →L[ℝ] PulseL2) (θ : ℝ) : PulseL2 →L[ℝ] PulseL2 :=
  lC (rotOp (-θ)) ∘L M
theorem modifiedMonodromyOp_def (M : PulseL2 →L[ℝ] PulseL2) (θ : ℝ) :
    modifiedMonodromyOp M θ = (rotOp (-θ)).toLinearIsometry.toContinuousLinearMap ∘L M := by rfl
@[simp] theorem modifiedMonodromyOp_apply (M : PulseL2 →L[ℝ] PulseL2) (θ : ℝ) (u : PulseL2) :
    modifiedMonodromyOp M θ u = rotOp (-θ) (M u) := by rfl
@[simp] theorem adjoint_modifiedMonodromyOp (M : PulseL2 →L[ℝ] PulseL2) (θ : ℝ) :
    (modifiedMonodromyOp M θ).adjoint = M.adjoint ∘L
      (rotOp θ).toLinearIsometry.toContinuousLinearMap := by
  rw [modifiedMonodromyOp_def, adjoint_comp, adjoint_rotOp, neg_neg]
/-- Complexified modified monodromy operator on $L^2(\mathbb{R}, \mathbb{C}^2)$. -/
def modifiedMonodromyOpComplex (M : PulseL2 →L[ℝ] PulseL2) (θ : ℝ) :
    ComplexPulseVecL2 →L[ℂ] ComplexPulseVecL2 := complexifyPulseCLM (modifiedMonodromyOp M θ)
theorem modifiedMonodromyOpComplex_def (M : PulseL2 →L[ℝ] PulseL2) (θ : ℝ) :
    modifiedMonodromyOpComplex M θ = complexifyPulseCLM (modifiedMonodromyOp M θ) := by rfl
@[simp] theorem modifiedMonodromyOpComplex_embedRealPulse (M : PulseL2 →L[ℝ] PulseL2) (θ : ℝ)
    (u : PulseL2) : modifiedMonodromyOpComplex M θ (embedRealPulse u) =
      embedRealPulse (modifiedMonodromyOp M θ u) := by
  rw [modifiedMonodromyOpComplex_def, complexifyPulseCLM_embedRealPulse]
theorem isPeriodicallyStationaryPulse_iff_modifiedRoundTripOp (R : PulseL2 → PulseL2)
    (ψ₀ : PulseL2) (θ : ℝ) :
    IsPeriodicallyStationaryPulse R ψ₀ θ ↔ modifiedRoundTripOp R θ ψ₀ = ψ₀ := by
  rw [isPeriodicallyStationaryPulse_iff, modifiedRoundTripOp_apply, ← rotOp_symm]
  exact (rotOp θ).symm_apply_eq.symm
theorem hasFDerivAt_modifiedRoundTripOp {R : PulseL2 → PulseL2} {M : PulseL2 →L[ℝ] PulseL2}
    {ψ₀ : PulseL2} (θ : ℝ) (hR : HasFDerivAt R M ψ₀) : HasFDerivAt (modifiedRoundTripOp R θ)
      (modifiedMonodromyOp M θ) ψ₀ := (lC (rotOp (-θ))).hasFDerivAt.comp ψ₀ hR
theorem hasDerivAt_modifiedRoundTripOp {R : PulseL2 → PulseL2} {M : PulseL2 →L[ℝ] PulseL2}
    (θ : ℝ) {γ : ℝ → PulseL2} {u : PulseL2}
    (hR : HasDerivAt (fun ε : ℝ ↦ R (γ ε)) (M u) 0) :
    HasDerivAt (fun ε : ℝ ↦ modifiedRoundTripOp R θ (γ ε)) (modifiedMonodromyOp M θ u) 0 :=
  (lC (rotOp (-θ))).hasFDerivAt.comp_hasDerivAt 0 hR
/-! ### 2. Phase and Translation Invariance Eigenfunctions -/
/-- Phase invariance eigenfunction $\mathbf{u}_{\mathrm{ph}} = \mathbf{J}\boldsymbol{\psi}$. -/
def phaseEigenfunction (ψ : PulseL2) : PulseL2 := jOp ψ
theorem phaseEigenfunction_def : phaseEigenfunction = jOp := by rfl
@[simp] theorem phaseEigenfunction_apply (ψ : PulseL2) : phaseEigenfunction ψ = jOp ψ := by rfl
/-- Translation invariance eigenfunction $\mathbf{u}_{\mathrm{tr}} = \boldsymbol{\psi}_x$. -/
def translationEigenfunction (ψ : H^{1}(ℝ, ℂ)) : PulseL2 := h1DerivPulse ψ
theorem translationEigenfunction_def : translationEigenfunction = h1DerivPulse := by rfl
@[simp] theorem translationEigenfunction_apply (ψ : H^{1}(ℝ, ℂ)) :
    translationEigenfunction ψ = h1DerivPulse ψ := by rfl
theorem hasDerivAt_translatePulse_h1ToPulse_eq_translationEigenfunction (ψ : H^{1}(ℝ, ℂ)) :
    HasDerivAt (fun ε : ℝ ↦ translatePulse ε (h1ToPulse ψ)) (translationEigenfunction ψ) 0 :=
  hasDerivAt_translatePulse_h1ToPulse_zero ψ
theorem roundTripOp_rotOp {P₁ P₂ P₃ P₄ P₅ P₆ : PulseL2 → PulseL2} {θ : ℝ}
    (h1 : ∀ ψ, P₁ (rotOp θ ψ) = rotOp θ (P₁ ψ)) (h2 : ∀ ψ, P₂ (rotOp θ ψ) = rotOp θ (P₂ ψ))
    (h3 : ∀ ψ, P₃ (rotOp θ ψ) = rotOp θ (P₃ ψ)) (h4 : ∀ ψ, P₄ (rotOp θ ψ) = rotOp θ (P₄ ψ))
    (h5 : ∀ ψ, P₅ (rotOp θ ψ) = rotOp θ (P₅ ψ)) (h6 : ∀ ψ, P₆ (rotOp θ ψ) = rotOp θ (P₆ ψ))
    (ψ : PulseL2) : roundTripOp P₁ P₂ P₃ P₄ P₅ P₆ (rotOp θ ψ) =
      rotOp θ (roundTripOp P₁ P₂ P₃ P₄ P₅ P₆ ψ) := by
  simp only [roundTripOp_apply, h1, h2, h3, h4, h5, h6]
theorem roundTripOp_translatePulse {P₁ P₂ P₃ P₄ P₅ P₆ : PulseL2 → PulseL2} {a : ℝ}
    (h1 : ∀ ψ, P₁ (translatePulse a ψ) = translatePulse a (P₁ ψ))
    (h2 : ∀ ψ, P₂ (translatePulse a ψ) = translatePulse a (P₂ ψ))
    (h3 : ∀ ψ, P₃ (translatePulse a ψ) = translatePulse a (P₃ ψ))
    (h4 : ∀ ψ, P₄ (translatePulse a ψ) = translatePulse a (P₄ ψ))
    (h5 : ∀ ψ, P₅ (translatePulse a ψ) = translatePulse a (P₅ ψ))
    (h6 : ∀ ψ, P₆ (translatePulse a ψ) = translatePulse a (P₆ ψ)) (ψ : PulseL2) :
    roundTripOp P₁ P₂ P₃ P₄ P₅ P₆ (translatePulse a ψ) =
      translatePulse a (roundTripOp P₁ P₂ P₃ P₄ P₅ P₆ ψ) := by
  simp only [roundTripOp_apply, h1, h2, h3, h4, h5, h6]
theorem roundTripOp_kim_rotOp {ℓ₀ P_sat β_DCF ℓ_OC : ℝ} (hP : 0 < P_sat)
    {P_smf1 P_fa P_smf2 : PulseL2 → PulseL2} (θ : ℝ)
    (h2 : ∀ ψ, P_smf1 (rotOp θ ψ) = rotOp θ (P_smf1 ψ))
    (h3 : ∀ ψ, P_fa (rotOp θ ψ) = rotOp θ (P_fa ψ))
    (h4 : ∀ ψ, P_smf2 (rotOp θ ψ) = rotOp θ (P_smf2 ψ)) (ψ : PulseL2) :
    roundTripOp (saturableAbsorber ℓ₀ P_sat) P_smf1 P_fa P_smf2 (dispersionCompensator β_DCF)
      (outputCoupler ℓ_OC) (rotOp θ ψ) = rotOp θ (roundTripOp (saturableAbsorber ℓ₀ P_sat)
      P_smf1 P_fa P_smf2 (dispersionCompensator β_DCF) (outputCoupler ℓ_OC) ψ) :=
  roundTripOp_rotOp (saturableAbsorber_rotOp hP θ) h2 h3 h4 (dispersionCompensator_rotOp β_DCF θ)
    (outputCoupler_rotOp ℓ_OC θ) ψ
theorem roundTripOp_kim_translatePulse {ℓ₀ P_sat β_DCF ℓ_OC : ℝ} (hP : 0 < P_sat)
    {P_smf1 P_fa P_smf2 : PulseL2 → PulseL2} (a : ℝ)
    (h2 : ∀ ψ, P_smf1 (translatePulse a ψ) = translatePulse a (P_smf1 ψ))
    (h3 : ∀ ψ, P_fa (translatePulse a ψ) = translatePulse a (P_fa ψ))
    (h4 : ∀ ψ, P_smf2 (translatePulse a ψ) = translatePulse a (P_smf2 ψ)) (ψ : PulseL2) :
    roundTripOp (saturableAbsorber ℓ₀ P_sat) P_smf1 P_fa P_smf2 (dispersionCompensator β_DCF)
      (outputCoupler ℓ_OC) (translatePulse a ψ) = translatePulse a (roundTripOp
      (saturableAbsorber ℓ₀ P_sat) P_smf1 P_fa P_smf2 (dispersionCompensator β_DCF)
      (outputCoupler ℓ_OC) ψ) :=
  roundTripOp_translatePulse (saturableAbsorber_translatePulse hP a) h2 h3 h4
    (dispersionCompensator_translatePulse β_DCF a) (outputCoupler_translatePulse ℓ_OC a) ψ
theorem planarRot_kerr_comm_planarRot (c θ : ℝ) (y : RealVec2) :
    planarRot (c * ‖planarRot θ y‖ ^ 2) (planarRot θ y) =
      planarRot θ (planarRot (c * ‖y‖ ^ 2) y) := by
  rw [(planarRot θ).norm_map]; change ((planarRot θ).trans _) y = ((planarRot _).trans _) y
  rw [← planarRot_add, ← planarRot_add, add_comm]
theorem angularMultiplier_pulse_comm (m : Lp ℂ ∞ (volume : Measure ℝ)) (θ a : ℝ) (ψ : PulseL2) :
    let T : PulseL2 →L[ℝ] PulseL2 := scalarToVecPulse.toLinearIsometry.toContinuousLinearMap ∘L
      (angularMultiplierCLM ℂ m).restrictScalars ℝ ∘L
      scalarToVecPulse.symm.toLinearIsometry.toContinuousLinearMap
    T (rotOp θ (translatePulse a ψ)) = rotOp θ (translatePulse a (T ψ)) := by
  intro T; obtain ⟨φ, rfl⟩ := s2v.surjective ψ
  simp only [T, comp_apply, LinearIsometry.coe_toContinuousLinearMap, rotOp_scalarToVecPulse,
    LinearIsometryEquiv.coe_toLinearIsometry, translatePulse_scalarToVecPulse,
    LinearIsometryEquiv.symm_apply_apply]
  exact congrArg s2v (((aM m).map_smul _ _).trans
    (congrArg _ (angularMultiplierCLM_translateLp m φ a)))
private theorem mmo_eqv {R : PulseL2 → PulseL2} {M : PulseL2 →L[ℝ] PulseL2} {u : PulseL2}
    {θ : ℝ} {γ : ℝ → PulseL2}
    (hR : HasDerivAt (fun ε : ℝ ↦ R (γ ε)) (M u) 0) (hd : HasDerivAt γ u 0)
    (heq : ∀ ε : ℝ, modifiedRoundTripOp R θ (γ ε) = γ ε) : modifiedMonodromyOp M θ u = u :=
  ((hasDerivAt_modifiedRoundTripOp θ hR).congr_of_eventuallyEq
    (.of_forall fun ε ↦ (heq ε).symm)).unique hd
/-- Phase eigenfunction relation $\widetilde{\mathcal{M}}\mathbf{u}_{\mathrm{ph}} =
\mathbf{u}_{\mathrm{ph}}$ for any phase-equivariant periodically stationary pulse. -/
theorem modifiedMonodromyOp_phaseEigenfunction {R : PulseL2 → PulseL2} {M : PulseL2 →L[ℝ] PulseL2}
    {ψ₀ : PulseL2} {θ : ℝ} (hstat : IsPeriodicallyStationaryPulse R ψ₀ θ)
    (hR : HasDerivAt (fun ε : ℝ ↦ R (rotOp ε ψ₀)) (M (phaseEigenfunction ψ₀)) 0)
    (heq : ∀ ε : ℝ, R (rotOp ε ψ₀) = rotOp ε (R ψ₀)) :
    modifiedMonodromyOp M θ (phaseEigenfunction ψ₀) = phaseEigenfunction ψ₀ :=
  mmo_eqv hR (hasDerivAt_rotOp_apply_zero ψ₀) fun ε ↦ by
    rw [modifiedRoundTripOp_apply, heq, ← LinearIsometryEquiv.trans_apply, ← rotOp_add, add_comm,
      rotOp_add, LinearIsometryEquiv.trans_apply, ← modifiedRoundTripOp_apply R θ ψ₀,
      (isPeriodicallyStationaryPulse_iff_modifiedRoundTripOp R ψ₀ θ).mp hstat]
theorem modifiedMonodromyOpComplex_phaseEigenfunction {R : PulseL2 → PulseL2}
    {M : PulseL2 →L[ℝ] PulseL2} {ψ₀ : PulseL2} {θ : ℝ}
    (hstat : IsPeriodicallyStationaryPulse R ψ₀ θ)
    (hR : HasDerivAt (fun ε : ℝ ↦ R (rotOp ε ψ₀)) (M (phaseEigenfunction ψ₀)) 0)
    (heq : ∀ ε : ℝ, R (rotOp ε ψ₀) = rotOp ε (R ψ₀)) : modifiedMonodromyOpComplex M θ
      (embedRealPulse (phaseEigenfunction ψ₀)) = embedRealPulse (phaseEigenfunction ψ₀) := by
  rw [modifiedMonodromyOpComplex_embedRealPulse,
    modifiedMonodromyOp_phaseEigenfunction hstat hR heq]
/-- Translation eigenfunction relation $\widetilde{\mathcal{M}}\mathbf{u}_{\mathrm{tr}} =
\mathbf{u}_{\mathrm{tr}}$ for any translation-equivariant periodically stationary $H^1$ pulse. -/
theorem modifiedMonodromyOp_translationEigenfunction {R : PulseL2 → PulseL2}
    {M : PulseL2 →L[ℝ] PulseL2} {ψ₀ : H^{1}(ℝ, ℂ)} {θ : ℝ}
    (hstat : IsPeriodicallyStationaryPulse R (h1ToPulse ψ₀) θ)
    (hR : HasDerivAt (fun ε : ℝ ↦ R (translatePulse ε (h1ToPulse ψ₀)))
      (M (translationEigenfunction ψ₀)) 0)
    (heq : ∀ ε : ℝ, R (translatePulse ε (h1ToPulse ψ₀)) = translatePulse ε (R (h1ToPulse ψ₀))) :
    modifiedMonodromyOp M θ (translationEigenfunction ψ₀) = translationEigenfunction ψ₀ :=
  mmo_eqv hR (hasDerivAt_translatePulse_h1ToPulse_zero ψ₀) fun ε ↦ by
    rw [modifiedRoundTripOp_apply, heq, ← translatePulse_rotOp, ← modifiedRoundTripOp_apply R θ
      (h1ToPulse ψ₀), (isPeriodicallyStationaryPulse_iff_modifiedRoundTripOp R (h1ToPulse ψ₀)
      θ).mp hstat]
theorem modifiedMonodromyOpComplex_translationEigenfunction {R : PulseL2 → PulseL2}
    {M : PulseL2 →L[ℝ] PulseL2} {ψ₀ : H^{1}(ℝ, ℂ)} {θ : ℝ}
    (hstat : IsPeriodicallyStationaryPulse R (h1ToPulse ψ₀) θ)
    (hR : HasDerivAt (fun ε : ℝ ↦ R (translatePulse ε (h1ToPulse ψ₀)))
      (M (translationEigenfunction ψ₀)) 0)
    (heq : ∀ ε : ℝ, R (translatePulse ε (h1ToPulse ψ₀)) = translatePulse ε (R (h1ToPulse ψ₀))) :
    modifiedMonodromyOpComplex M θ (embedRealPulse (translationEigenfunction ψ₀)) =
      embedRealPulse (translationEigenfunction ψ₀) := by
  rw [modifiedMonodromyOpComplex_embedRealPulse,
    modifiedMonodromyOp_translationEigenfunction hstat hR heq]
/-- Automatic $\mathbb{R}$-linear independence of `phaseEigenfunction` and
`translationEigenfunction` for every nonzero $\psi \in H^1(\mathbb{R}, \mathbb{C})$. -/
theorem linearIndependent_phase_translation_real {ψ : H^{1}(ℝ, ℂ)} (hψ : h1ToPulse ψ ≠ 0) :
    LinearIndependent ℝ ![phaseEigenfunction (h1ToPulse ψ), translationEigenfunction ψ] := by
  have hlin (a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0)
      (heq : a • phaseEigenfunction (h1ToPulse ψ) + b • translationEigenfunction ψ = 0) :
      False := by
    rw [phaseEigenfunction_apply, translationEigenfunction_apply, h1ToPulse_def, h1DerivPulse_def,
      jOp_scalarToVecPulse, ← s2v.map_smul, ← s2v.map_smul, ← map_add] at heq
    have hs := congrArg aF (s2v.injective (heq.trans (map_zero _).symm))
    rw [map_add, csm a, csm b, aF.map_smul, aF.map_smul, aF.map_smul, smul_smul, map_zero] at hs
    have hω : ∀ᵐ ω ∂μR, a + b * ω ≠ 0 := (eq_or_ne b 0).elim
      (fun hb ↦ .of_forall fun _ ↦ by simp [hb, hne.resolve_right (not_not.mpr hb)])
      fun hb ↦ (ae_iff.mpr (by simp)).mono fun ω (h : ω ≠ -a / b) h0 ↦
        h (by rw [eq_div_iff hb]; linarith)
    have hg0 : aF (h1ToScalar ψ) = 0 := Lp.ext <| by
      filter_upwards [Lp.coeFn_add (((a : ℂ) * cI) • aF (h1ToScalar ψ))
        ((b : ℂ) • aF (h1DerivScalar ψ)), Lp.coeFn_smul ((a : ℂ) * cI) (aF (h1ToScalar ψ)),
        Lp.coeFn_smul (b : ℂ) (aF (h1DerivScalar ψ)), angularFourier_h1DerivScalar ψ,
        Lp.coeFn_zero ℂ 2 μR, hω] with ω ha h1 h2 hd hz hω'
      have h0 := congrArg (fun f : sL2 ↦ f ω) hs
      rw [ha, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hd, hz, Pi.zero_apply] at h0
      rw [hz, Pi.zero_apply]
      exact (mul_eq_zero.mp (show (cI * ((a + b * ω : ℝ) : ℂ)) * aF (h1ToScalar ψ) ω = 0 by
        simp only [smul_eq_mul] at h0; push_cast; linear_combination h0)).resolve_left
        (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω'))
    exact hψ (by rw [h1ToPulse_def, aF.injective (hg0.trans (map_zero _).symm), map_zero])
  exact linearIndependent_fin2.mpr ⟨fun h0 ↦ hlin 0 1 (.inr one_ne_zero) (by simpa using h0),
    fun c hc ↦ hlin (-1) c (.inl (by norm_num))
      (by dsimp at hc; rw [neg_one_smul, add_comm, hc, add_neg_cancel])⟩
/-- Automatic $\mathbb{C}$-linear independence of the complexified phase and translation
eigenfunctions for every nonzero $\psi \in H^1(\mathbb{R}, \mathbb{C})$. -/
theorem linearIndependent_phase_translation_complex {ψ : H^{1}(ℝ, ℂ)} (hψ : h1ToPulse ψ ≠ 0) :
    LinearIndependent ℂ ![embedRealPulse (phaseEigenfunction (h1ToPulse ψ)),
      embedRealPulse (translationEigenfunction ψ)] := by
  have hr := linearIndependent_fin2.mp (linearIndependent_phase_translation_real hψ)
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr
  refine linearIndependent_fin2.mpr ⟨fun h0 ↦ hr.1 (eR.injective (by
    dsimp at h0; exact h0.trans (map_zero _).symm)), fun c hc ↦ ?_⟩
  dsimp at hc
  have hcj : star c • eR (translationEigenfunction ψ) =
      eR (phaseEigenfunction (h1ToPulse ψ)) := by
    simpa [conjPulseVec.map_smulₛₗ] using congrArg conjPulseVec hc
  exact hr.2 c.re (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) (eR.injective <| by
    dsimp only; rw [← mul_smul, eR.map_smul, csm, two_smul ℝ _, eR.map_add,
      show ((2 * c.re : ℝ) : ℂ) = c + star c from Complex.ext (by simp; ring) (by simp),
      add_smul, hc, hcj]))
theorem exists_two_dim_subspace_eigenspace_one_modifiedMonodromyOpComplex {R : PulseL2 → PulseL2}
    {M : PulseL2 →L[ℝ] PulseL2} {ψ₀ : H^{1}(ℝ, ℂ)} {θ : ℝ} (hψ : h1ToPulse ψ₀ ≠ 0)
    (hstat : IsPeriodicallyStationaryPulse R (h1ToPulse ψ₀) θ)
    (hR_ph : HasDerivAt (fun ε : ℝ ↦ R (rotOp ε (h1ToPulse ψ₀)))
      (M (phaseEigenfunction (h1ToPulse ψ₀))) 0)
    (hR_tr : HasDerivAt (fun ε : ℝ ↦ R (translatePulse ε (h1ToPulse ψ₀)))
      (M (translationEigenfunction ψ₀)) 0)
    (hph : ∀ ε : ℝ, R (rotOp ε (h1ToPulse ψ₀)) = rotOp ε (R (h1ToPulse ψ₀)))
    (htr : ∀ ε : ℝ, R (translatePulse ε (h1ToPulse ψ₀)) = translatePulse ε (R (h1ToPulse ψ₀))) :
    let u₁ := embedRealPulse (phaseEigenfunction (h1ToPulse ψ₀))
    let u₂ := embedRealPulse (translationEigenfunction ψ₀)
    Submodule.span ℂ ({u₁, u₂} : Set ComplexPulseVecL2) ≤ Module.End.eigenspace
      (modifiedMonodromyOpComplex M θ).toLinearMap 1 ∧
      Module.finrank ℂ (Submodule.span ℂ ({u₁, u₂} : Set ComplexPulseVecL2)) = 2 := by
  intro u₁ u₂; refine ⟨Submodule.span_le.mpr (Set.pair_subset ?_ ?_), ?_⟩ <;>
    try rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, one_smul]
  · exact modifiedMonodromyOpComplex_phaseEigenfunction hstat hR_ph hph
  · exact modifiedMonodromyOpComplex_translationEigenfunction hstat hR_tr htr
  · rw [show ({u₁, u₂} : Set cPV) = Set.range ![u₁, u₂] by ext x; simp [or_comm],
      finrank_span_eq_card (linearIndependent_phase_translation_complex hψ), Fintype.card_fin]
theorem two_le_finrank_eigenspace_one_modifiedMonodromyOpComplex {R : PulseL2 → PulseL2}
    {M : PulseL2 →L[ℝ] PulseL2} {ψ₀ : H^{1}(ℝ, ℂ)} {θ : ℝ} (hψ : h1ToPulse ψ₀ ≠ 0)
    (hstat : IsPeriodicallyStationaryPulse R (h1ToPulse ψ₀) θ)
    (hR_ph : HasDerivAt (fun ε : ℝ ↦ R (rotOp ε (h1ToPulse ψ₀)))
      (M (phaseEigenfunction (h1ToPulse ψ₀))) 0)
    (hR_tr : HasDerivAt (fun ε : ℝ ↦ R (translatePulse ε (h1ToPulse ψ₀)))
      (M (translationEigenfunction ψ₀)) 0)
    (hph : ∀ ε : ℝ, R (rotOp ε (h1ToPulse ψ₀)) = rotOp ε (R (h1ToPulse ψ₀)))
    (htr : ∀ ε : ℝ, R (translatePulse ε (h1ToPulse ψ₀)) = translatePulse ε (R (h1ToPulse ψ₀)))
    (hess : (1 : ℂ) ∉ ContinuousLinearMap.essentialSpectrum ℂ (modifiedMonodromyOpComplex M θ)) :
    2 ≤ Module.finrank ℂ (Module.End.eigenspace
      (modifiedMonodromyOpComplex M θ).toLinearMap 1) := by
  have : FiniteDimensional ℂ
      (Module.End.eigenspace (modifiedMonodromyOpComplex M θ).toLinearMap 1) :=
    (show Module.End.eigenspace (modifiedMonodromyOpComplex M θ).toLinearMap 1 =
      (modifiedMonodromyOpComplex M θ - (1 : ℂ) • 1).ker from by ext x; simp [sub_eq_zero]) ▸
      (not_not.mp (mem_essentialSpectrum_iff.not.mp hess)).finite_ker
  exact (exists_two_dim_subspace_eigenspace_one_modifiedMonodromyOpComplex hψ hstat hR_ph hR_tr hph
    htr).2.symm.trans_le (Submodule.finrank_mono
      (exists_two_dim_subspace_eigenspace_one_modifiedMonodromyOpComplex hψ hstat hR_ph hR_tr hph
        htr).1)
/-- Without $\boldsymbol{\psi} \neq 0$, an attenuated Kim-type loop with `saturableAbsorber`
satisfies all hypotheses of the phase-translation invariance claim at $\psi = 0$, yet $\lambda = 1$
is not an eigenvalue. -/
theorem exists_counterexample_prop_phtr_zero_pulse (θ β : ℝ) :
    let R := roundTripOp (saturableAbsorber (1 / 5) 50) id id id (dispersionCompensator β)
      (outputCoupler (Real.sqrt (1 / 2)))
    let M : PulseL2 →L[ℝ] PulseL2 :=
      monodromyOp (linearizedSA (1 / 5) 50 0) (.id ℝ PulseL2) (.id ℝ PulseL2) (.id ℝ PulseL2)
        (dispersionCompensator β) (outputCoupler (Real.sqrt (1 / 2)))
    let ψ₀ : H^{1}(ℝ, ℂ) := 0
    IsPeriodicallyStationaryPulse R (h1ToPulse ψ₀) θ ∧
      (∀ u : PulseL2, HasDerivAt (fun ε : ℝ ↦ R (h1ToPulse ψ₀ + ε • u)) (M u) 0) ∧
      HasDerivAt (fun ε : ℝ ↦ R (rotOp ε (h1ToPulse ψ₀)))
        (M (phaseEigenfunction (h1ToPulse ψ₀))) 0 ∧
      HasDerivAt (fun ε : ℝ ↦ R (translatePulse ε (h1ToPulse ψ₀)))
        (M (translationEigenfunction ψ₀)) 0 ∧
      (∀ ε : ℝ, R (rotOp ε (h1ToPulse ψ₀)) = rotOp ε (R (h1ToPulse ψ₀))) ∧
      (∀ ε : ℝ, R (translatePulse ε (h1ToPulse ψ₀)) = translatePulse ε (R (h1ToPulse ψ₀))) ∧
      ¬ Module.End.HasEigenvalue (modifiedMonodromyOpComplex M θ).toLinearMap 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (modifiedMonodromyOpComplex M θ).toLinearMap 1) = 0
    := by
  intro R M ψ₀
  have hP50 : (0 : ℝ) < 50 := by norm_num
  have hψ0 : h1ToPulse ψ₀ = 0 := by
    rw [h1ToPulse_def]; change s2v (BesselPotentialSpace.toLp (BesselPotentialSpace.inclusion _
      0)) = 0; rw [map_zero, BesselPotentialSpace.toLp_zero, map_zero]
  have hR0 : R 0 = 0 := by simp [R, roundTripOp_apply]
  have hlinSA0 : ∀ w : PulseL2, linearizedSA (1 / 5) 50 0 w = (1 - 1 / 5 : ℝ) • w := fun w ↦
    Lp.ext <| by
      filter_upwards [coeFn_linearizedSA (ℓ₀ := 1 / 5) hP50 0 w, Lp.coeFn_zero RealVec2 2 μR,
        Lp.coeFn_smul (1 - 1 / 5 : ℝ) w] with x h1 h2 h3
      rw [h1, h2, Pi.zero_apply, saPointwiseFDeriv_apply, saLoss_def, norm_zero,
        zero_pow two_ne_zero, zero_div, add_zero, div_one, inner_zero_left, smul_zero, smul_zero,
        add_zero, h3, Pi.smul_apply]
  have hMw : ∀ w : PulseL2, M w = (Real.sqrt (1 / 2) * (1 - 1 / 5)) • dispersionCompensator β w :=
    fun w ↦ by
      simp only [M, monodromyOp_apply, id_apply, outputCoupler_apply, hlinSA0, map_smul, smul_smul]
      rw [mul_comm]
  have hnorm_M : ‖modifiedMonodromyOpComplex M θ‖ < 1 := by
    have hsq : Real.sqrt (1 / 2) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
    have hle : ‖modifiedMonodromyOp M θ‖ ≤ Real.sqrt (1 / 2) * (1 - 1 / 5) :=
      opNorm_le_bound _ (by positivity) fun u ↦ by
        rw [modifiedMonodromyOp_apply, (rotOp (-θ)).norm_map, hMw u, norm_smul,
          Real.norm_of_nonneg (by positivity), norm_dispersionCompensator_apply]
    rw [modifiedMonodromyOpComplex_def, norm_complexifyPulseCLM]
    exact hle.trans_lt (by nlinarith [Real.sqrt_nonneg (1 / 2)])
  have hnot : ¬ Module.End.HasEigenvalue (modifiedMonodromyOpComplex M θ).toLinearMap 1 := by
    intro he; obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    have := (congrArg norm (by simpa using hv.apply_eq_smul : (modifiedMonodromyOpComplex M θ) v =
      v)).symm.trans_le (le_opNorm _ v)
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv.2; nlinarith
  have hd_line (u : PulseL2) : HasDerivAt (fun ε : ℝ ↦ h1ToPulse ψ₀ + ε • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (h1ToPulse ψ₀)
  have hR_comp {γ : ℝ → PulseL2} {u : PulseL2} (hγ0 : γ 0 = 0) (hγ : HasDerivAt γ u 0) :
      HasDerivAt (fun ε : ℝ ↦ R (γ ε)) (M u) 0 := by
    have hd := hasDerivAt_roundTripOp_kim_comp (ℓ₀ := 1 / 5) (β_DCF := β)
      (ℓ_OC := Real.sqrt (1 / 2)) (P_smf1 := id) (P_fa := id) (P_smf2 := id)
      (U_smf1 := .id ℝ PulseL2) (U_fa := .id ℝ PulseL2) (U_smf2 := .id ℝ PulseL2)
      hP50 hγ (fun _ _ _ hσ ↦ hσ) (fun _ _ _ hσ ↦ hσ) (fun _ _ _ hσ ↦ hσ)
    rwa [hγ0] at hd
  refine ⟨by rw [isPeriodicallyStationaryPulse_iff, hψ0, hR0, map_zero],
    fun u ↦ hR_comp (by rw [hψ0, zero_smul, add_zero]) (hd_line u),
    hR_comp (by rw [hψ0, map_zero]) (hasDerivAt_rotOp_apply_zero (h1ToPulse ψ₀)),
    hR_comp (by rw [hψ0, map_zero]) (hasDerivAt_translatePulse_h1ToPulse_zero ψ₀),
    fun _ ↦ by rw [hψ0, map_zero, hR0, map_zero],
    fun _ ↦ by rw [hψ0, map_zero, hR0, map_zero], hnot,
    by rw [not_not.mp ((Module.End.hasEigenvalue_iff).not.mp hnot)]; exact finrank_bot ℂ _⟩
/-! ### 3. NLSE Soliton Remark -/
/-- Real sech envelope profile $w(y) = A \mathrm{sech}(A y)$ of the NLSE soliton. -/
def nlseSolitonProfile (A y : ℝ) : ℝ := A * (Real.cosh (A * y))⁻¹
theorem nlseSolitonProfile_def (A y : ℝ) :
    nlseSolitonProfile A y = A * (Real.cosh (A * y))⁻¹ := by rfl
private abbrev wN := nlseSolitonProfile
private theorem cpos (x : ℝ) : 0 < Real.cosh x := zero_lt_one.trans_le (Real.one_le_cosh x)
private theorem cnz (x : ℝ) : Real.cosh x ≠ 0 := (cpos x).ne'
/-- Exact four-parameter NLSE soliton family $\psi(t,x) = A \mathrm{sech}(A(x - x_0 + \Omega t))
\exp(i(\Phi + \tfrac{1}{2}(A^2 - \Omega^2)t - \Omega x))$. -/
def nlseSoliton (A x₀ Ω Φ t x : ℝ) : ℂ := (nlseSolitonProfile A (x - x₀ + Ω * t) : ℝ) *
  Complex.exp (Complex.I * (Φ + (A ^ 2 - Ω ^ 2) / 2 * t - Ω * x))
theorem nlseSoliton_def (A x₀ Ω Φ t x : ℝ) : nlseSoliton A x₀ Ω Φ t x = (nlseSolitonProfile A
    (x - x₀ + Ω * t) : ℝ) * Complex.exp (Complex.I * (Φ + (A ^ 2 - Ω ^ 2) / 2 * t - Ω * x)) := by
  rfl
private theorem norm_nlseSoliton (A x₀ Ω Φ t x : ℝ) :
    ‖nlseSoliton A x₀ Ω Φ t x‖ = |wN A (x - x₀ + Ω * t)| := by
  rw [nlseSoliton_def, norm_mul, Complex.norm_real, show cI * (↑Φ + (↑A ^ 2 - ↑Ω ^ 2) / 2 * ↑t -
    ↑Ω * ↑x) = ((Φ + (A ^ 2 - Ω ^ 2) / 2 * t - Ω * x : ℝ) : ℂ) * cI by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
theorem contDiff_nlseSoliton (A x₀ Ω Φ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ nlseSoliton A x₀ Ω Φ p.1 p.2) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ wN A (p.2 - x₀ + Ω * p.1)) := by
    simp only [nlseSolitonProfile_def]; fun_prop (disch := exact fun _ ↦ cnz _)
  rw [show (fun p : ℝ × ℝ ↦ nlseSoliton A x₀ Ω Φ p.1 p.2) = fun p ↦ Complex.ofRealCLM
    (wN A (p.2 - x₀ + Ω * p.1)) * cExp (cI * Complex.ofRealCLM (Φ + (A ^ 2 - Ω ^ 2) / 2 * p.1 -
    Ω * p.2)) from funext fun _ ↦ by simp [nlseSoliton_def]]
  exact (Complex.ofRealCLM.contDiff.comp h1).mul
    ((contDiff_const (c := cI)).mul (Complex.ofRealCLM.contDiff.comp (by fun_prop))).cexp
theorem memLp_nlseSoliton {A : ℝ} (hA : A ≠ 0) (x₀ Ω Φ t : ℝ) :
    MemLp (nlseSoliton A x₀ Ω Φ t) 2 volume := by
  have hc : Continuous (nlseSoliton A x₀ Ω Φ t) :=
    ((contDiff_nlseSoliton A x₀ Ω Φ).comp (contDiff_const.prodMk contDiff_id)).continuous
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr <|
    ((TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < 2 * |A|)).comp_sub_right
      (x₀ - Ω * t)).const_mul (4 * A ^ 2) |>.mono' (hc.norm.pow 2).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
  set y := x - x₀ + Ω * t
  have hinv : (Real.cosh (A * y))⁻¹ ≤ 2 * Real.exp (-(|A| * |y|)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, ← inv_div _ 2]; refine inv_anti₀ (by positivity) ?_
    rw [Real.cosh_eq, ← abs_mul]; rcases abs_cases (A * y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] <;> linarith [Real.exp_pos (A * y), Real.exp_pos (-(A * y))]
  rw [show x - (x₀ - Ω * t) = y by ring, Real.norm_of_nonneg (sq_nonneg _), norm_nlseSoliton]
  dsimp only [wN]; rw [nlseSolitonProfile_def, abs_mul, abs_inv, abs_of_pos (cpos _)]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hinv (abs_nonneg A))
    2).trans_eq <| by rw [mul_pow, mul_pow, sq_abs, Real.exp_neg, Real.exp_neg, inv_pow,
      ← Real.exp_nat_mul, Nat.cast_ofNat, ← mul_assoc 2 |A| |y|]; ring
private theorem hd_ch (A y : ℝ) : HasDerivAt (fun z ↦ Real.cosh (A * z))
    (Real.sinh (A * y) * A) y :=
  ((Real.hasDerivAt_cosh (A * y)).comp y ((hasDerivAt_id y).const_mul A)).congr_deriv (by ring)
private theorem hd_sh (A y : ℝ) : HasDerivAt (fun z ↦ Real.sinh (A * z))
    (Real.cosh (A * y) * A) y :=
  ((Real.hasDerivAt_sinh (A * y)).comp y ((hasDerivAt_id y).const_mul A)).congr_deriv (by ring)
private theorem hd_ch2 (A y : ℝ) : HasDerivAt (fun z ↦ Real.cosh (A * z) ^ 2)
    (2 * Real.cosh (A * y) * Real.sinh (A * y) * A) y := ((hd_ch A y).pow 2).congr_deriv (by ring)
private theorem hd_w (A y : ℝ) : HasDerivAt (wN A)
    (-A ^ 2 * Real.sinh (A * y) / Real.cosh (A * y) ^ 2) y :=
  (((hd_ch A y).inv (cnz _)).const_mul A).congr_deriv (by ring)
private theorem hd_w' (A z : ℝ) : HasDerivAt (wN A) (deriv (wN A) z) z :=
  (hd_w A z).deriv ▸ hd_w A z
private theorem hd_dw (A y : ℝ) :
    HasDerivAt (deriv (wN A)) (A ^ 2 * wN A y - 2 * wN A y ^ 3) y := by
  rw [show deriv (wN A) = fun z ↦ -A ^ 2 * Real.sinh (A * z) / Real.cosh (A * z) ^ 2 from
    funext fun z ↦ (hd_w A z).deriv]
  refine (((hd_sh A y).const_mul (-A ^ 2)).div (hd_ch2 A y) (pow_ne_zero 2 (cnz _))).congr_deriv
    ?_
  dsimp only [wN]; rw [nlseSolitonProfile_def]; field_simp [cnz _]
  rw [show Real.cosh (A * y) ^ 2 = Real.sinh (A * y) ^ 2 + 1 by
    linarith [Real.cosh_sq_sub_sinh_sq (A * y)]]; ring
private theorem hd_aff {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z) (a b x : ℝ) :
    HasDerivAt (fun z ↦ (f (a * z + b) : ℂ)) ((f' (a * x + b) * a : ℝ) : ℂ) x :=
  (((hf (a * x + b)).comp x (((hasDerivAt_id x).const_mul a).add_const b)).congr_deriv
    (by simp)).ofReal_comp
private theorem hd_cexp {θ : ℝ → ℂ} (a b : ℂ) (x : ℝ) (h : ∀ z, θ z = cI * (b + a * z)) :
    HasDerivAt (fun z : ℝ ↦ cExp (θ z)) (cExp (θ x) * (cI * a)) x :=
  (((((hasDerivAt_id x).ofReal_comp.const_mul a).const_add b).const_mul
    cI).cexp.congr_of_eventuallyEq (.of_forall fun z ↦ congrArg cExp (h z))).congr_deriv
    (by rw [← h]; simp only [id_eq, Complex.ofReal_one, mul_one])
private theorem hd2_eq {f f' : ℝ → ℂ} {f'' : ℂ} {y : ℝ} (h1 : ∀ z, HasDerivAt f (f' z) z)
    (h2 : HasDerivAt f' f'' y) : deriv (deriv f) y = f'' := by
  rw [show deriv f = f' from funext fun z ↦ (h1 z).deriv, h2.deriv]
/-- The soliton solves the focusing cubic NLSE
$\partial_t \psi = \frac{i}{2}\partial_x^2\psi + i|\psi|^2\psi$. -/
theorem nlseSoliton_pde (A x₀ Ω Φ t x : ℝ) : deriv (fun s ↦ nlseSoliton A x₀ Ω Φ s x) t =
    (Complex.I / 2) * deriv (deriv (nlseSoliton A x₀ Ω Φ t)) x +
      Complex.I * (‖nlseSoliton A x₀ Ω Φ t x‖ ^ 2 : ℂ) * nlseSoliton A x₀ Ω Φ t x := by
  let w := wN A; let ξ (s y : ℝ) := y - x₀ + Ω * s
  let θ (s y : ℝ) : ℂ := cI * (Φ + (A ^ 2 - Ω ^ 2) / 2 * s - Ω * y)
  let dw (s y : ℝ) : ℂ := (deriv w (ξ s y) : ℝ); let wc (s y : ℝ) : ℂ := (w (ξ s y) : ℝ)
  have hexp (y : ℝ) : HasDerivAt (fun z ↦ cExp (θ t z)) (cExp (θ t y) * (-cI * Ω)) y := by
    simpa [mul_assoc] using hd_cexp (-↑Ω) (↑Φ + (↑A ^ 2 - ↑Ω ^ 2) / 2 * ↑t) y fun z ↦ by
      dsimp [θ]; ring
  have hw_x (y : ℝ) : HasDerivAt (fun z ↦ wc t z) (dw t y) y := by
    simpa [wc, dw, ξ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hd_aff (hd_w' A) 1 (Ω * t - x₀) y
  have hdw' : HasDerivAt (fun y ↦ dw t y) ((A ^ 2 * w (ξ t x) - 2 * w (ξ t x) ^ 3 : ℝ) : ℂ) x :=
    by simpa [dw, ξ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hd_aff (hd_dw A) 1 (Ω * t - x₀) x
  have h2x := hd2_eq (fun y ↦ (((hw_x y).mul (hexp y)).congr_of_eventuallyEq (.of_forall fun z ↦
    nlseSoliton_def A x₀ Ω Φ t z)).congr_deriv (by ring : _ = (dw t y - cI * Ω * wc t y) *
      cExp (θ t y))) ((hdw'.sub ((hw_x x).const_mul (cI * Ω))).mul (hexp x))
  have ht_w : HasDerivAt (fun s ↦ wc s x) (dw t x * Ω) t := by
    simpa [wc, dw, ξ, add_comm, add_sub_assoc] using hd_aff (hd_w' A) Ω (x - x₀) t
  have ht_e : HasDerivAt (fun s ↦ cExp (θ s x))
      (cExp (θ t x) * (cI * ((A ^ 2 - Ω ^ 2) / 2 : ℝ))) t :=
    hd_cexp (((A ^ 2 - Ω ^ 2) / 2 : ℝ) : ℂ) (↑Φ - ↑Ω * ↑x) t fun s ↦ by
      dsimp [θ]; push_cast; ring
  rw [((ht_w.mul ht_e).congr_of_eventuallyEq (.of_forall fun s ↦
    nlseSoliton_def A x₀ Ω Φ s x)).deriv, h2x, show (‖nlseSoliton A x₀ Ω Φ t x‖ ^ 2 : ℂ) =
    (w (ξ t x) ^ 2 : ℝ) by rw [norm_nlseSoliton]; norm_cast; rw [sq_abs]]
  change _ = _ * _ + _ * (wc t x * cExp (θ t x)); dsimp only [Pi.sub_apply]
  have H : dw t x * Ω + wc t x * (cI * ((A ^ 2 - Ω ^ 2) / 2 : ℝ)) =
      (cI / 2) * (((A ^ 2 * w (ξ t x) - 2 * w (ξ t x) ^ 3 : ℝ) : ℂ) - cI * Ω * dw t x +
        (dw t x - cI * Ω * wc t x) * (-cI * Ω)) + cI * ((w (ξ t x) ^ 2 : ℝ) : ℂ) * wc t x := by
    apply Complex.ext <;> simp [wc, dw, -Complex.ofReal_pow] <;> ring
  linear_combination cExp (θ t x) * H
/-- Co-moving and co-rotating frame linearized NLSE operator $\mathcal{L}$ around
$w(y) = A\mathrm{sech}(Ay)$. -/
def nlseSolitonLinOp (A : ℝ) (v : ℝ → ℂ) (y : ℝ) : ℂ := (Complex.I / 2) * deriv (deriv v) y -
  Complex.I * (A ^ 2 / 2 : ℝ) * v y + (2 * Complex.I * (nlseSolitonProfile A y ^ 2 : ℝ)) * v y +
  Complex.I * (nlseSolitonProfile A y ^ 2 : ℝ) * star (v y)
theorem nlseSolitonLinOp_def (A : ℝ) (v : ℝ → ℂ) (y : ℝ) : nlseSolitonLinOp A v y =
    (Complex.I / 2) * deriv (deriv v) y - Complex.I * (A ^ 2 / 2 : ℝ) * v y + (2 * Complex.I *
    (nlseSolitonProfile A y ^ 2 : ℝ)) * v y + Complex.I * (nlseSolitonProfile A y ^ 2 : ℝ) *
    star (v y) := by rfl
/-- Phase-shift zero mode $\psi_\Phi$ in the co-moving frame. -/
def solitonModePhi (A y : ℝ) : ℂ := Complex.I * nlseSolitonProfile A y
theorem solitonModePhi_def (A y : ℝ) :
    solitonModePhi A y = Complex.I * nlseSolitonProfile A y := by rfl
/-- Translation zero mode $\psi_{x_0}$ in the co-moving frame. -/
def solitonModeX0 (A y : ℝ) : ℂ := -(deriv (nlseSolitonProfile A) y : ℝ)
theorem solitonModeX0_def (A y : ℝ) :
    solitonModeX0 A y = -(deriv (nlseSolitonProfile A) y : ℝ) := by rfl
/-- Amplitude generalized mode $\psi_A$ in the co-moving frame. -/
def solitonModeA (A y : ℝ) : ℂ := ((Real.cosh (A * y))⁻¹ - A * y * Real.sinh (A * y) / Real.cosh
  (A * y) ^ 2 : ℝ)
theorem solitonModeA_def (A y : ℝ) : solitonModeA A y = ((Real.cosh (A * y))⁻¹ - A * y * Real.sinh
    (A * y) / Real.cosh (A * y) ^ 2 : ℝ) := by rfl
/-- Frequency/chirp generalized mode $\psi_\Omega$ in the co-moving frame. -/
def solitonModeOmega (A y : ℝ) : ℂ := -Complex.I * (y : ℂ) * nlseSolitonProfile A y
theorem solitonModeOmega_def (A y : ℝ) :
    solitonModeOmega A y = -Complex.I * (y : ℂ) * nlseSolitonProfile A y := by rfl
theorem nlseSolitonLinOp_solitonModePhi (A y : ℝ) :
    nlseSolitonLinOp A (solitonModePhi A) y = 0 := by
  rw [nlseSolitonLinOp_def, hd2_eq (f := solitonModePhi A)
    (fun z ↦ (hd_w' A z).ofReal_comp.const_mul cI) ((hd_dw A y).ofReal_comp.const_mul cI)]
  apply Complex.ext <;> simp [solitonModePhi, -Complex.ofReal_pow]; ring
theorem nlseSolitonLinOp_solitonModeX0 (A y : ℝ) :
    nlseSolitonLinOp A (solitonModeX0 A) y = 0 := by
  rw [nlseSolitonLinOp_def, hd2_eq (f := solitonModeX0 A) (fun z ↦ (hd_dw A z).ofReal_comp.neg)
    ((((hd_w' A y).const_mul (A ^ 2)).sub (((hd_w' A y).pow 3).const_mul 2)).ofReal_comp.neg)]
  norm_cast; apply Complex.ext <;> simp [solitonModeX0] <;> ring
/-- Jordan-block relation $\mathcal{L}\psi_A = A\psi_\Phi$. -/
theorem nlseSolitonLinOp_solitonModeA (A y : ℝ) :
    nlseSolitonLinOp A (solitonModeA A) y = (A : ℂ) * solitonModePhi A y := by
  let c (z : ℝ) := Real.cosh (A * z); let s (z : ℝ) := Real.sinh (A * z)
  have hc (z : ℝ) : c z ≠ 0 := cnz _; have hid (z : ℝ) : s z ^ 2 = c z ^ 2 - 1 := by
    dsimp only [c, s]; linarith [Real.cosh_sq_sub_sinh_sq (A * z)]
  let d₁ (z : ℝ) : ℝ := -2 * A * s z / c z ^ 2 + A ^ 2 * z / c z - 2 * A ^ 2 * z / c z ^ 3
  let d₂ : ℝ := 3 * A ^ 2 / c y - 6 * A ^ 2 / c y ^ 3 - A ^ 3 * y * s y / c y ^ 2 +
    6 * A ^ 3 * y * s y / c y ^ 4
  have hd2 : HasDerivAt d₁ d₂ y := by
    have hl (k : ℝ) := ((hasDerivAt_id y).const_mul k).congr_deriv (mul_one _)
    refine (((((hd_sh A y).const_mul (-2 * A)).div (hd_ch2 A y) (pow_ne_zero 2 (hc y))).add
      ((hl (A ^ 2)).div (hd_ch A y) (hc y))).sub ((hl (2 * A ^ 2)).div ((hd_ch A y).pow 3)
      (pow_ne_zero 3 (hc y)))).congr_deriv ?_
    dsimp only [d₂, c, s, Pi.pow_apply]; field_simp [hc y]; simp only [id_eq]; rw [hid y]; ring
  rw [nlseSolitonLinOp_def, hd2_eq (f := solitonModeA A) (fun z ↦ by
    have hn : HasDerivAt (fun x ↦ A * x * s x) (A * s z + A * z * (c z * A)) z :=
      (((hasDerivAt_id z).const_mul A).mul (hd_sh A z)).congr_deriv (by simp [c, s, id_eq])
    exact ((((hd_ch A z).inv (hc z)).sub (hn.div (hd_ch2 A z) (pow_ne_zero 2
      (hc z)))).congr_deriv <| by
        dsimp only [d₁, c, s]; field_simp [hc z]; rw [hid z]; ring).ofReal_comp) hd2.ofReal_comp]
  simp only [solitonModeA, solitonModePhi, nlseSolitonProfile_def, Complex.star_def,
    Complex.conj_ofReal]
  have hC := congrArg (fun r : ℝ ↦ cI * (r : ℂ)) (show d₂ / 2 - A ^ 2 / 2 * ((c y)⁻¹ - A * y *
    s y / c y ^ 2) + 3 * (A * (c y)⁻¹) ^ 2 * ((c y)⁻¹ - A * y * s y / c y ^ 2) =
      A * (A * (c y)⁻¹) by dsimp only [d₂, c, s]; field_simp [hc y]; ring)
  dsimp only [c, s] at hC; push_cast at hC ⊢; linear_combination hC
/-- Jordan-block relation $\mathcal{L}\psi_\Omega = -\psi_{x_0}$. -/
theorem nlseSolitonLinOp_solitonModeOmega (A y : ℝ) :
    nlseSolitonLinOp A (solitonModeOmega A) y = -solitonModeX0 A y := by
  rw [nlseSolitonLinOp_def, hd2_eq (f := solitonModeOmega A) (fun z ↦
    ((((hasDerivAt_id z).mul (hd_w' A z)).ofReal_comp.const_mul (-cI)).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp [solitonModeOmega, mul_assoc])).congr_deriv (by
      simp only [Pi.add_apply, Pi.mul_apply, id_eq, one_mul, Complex.ofReal_add,
        Complex.ofReal_mul]))
    (((hd_w' A y).add ((hasDerivAt_id y).mul (hd_dw A y))).ofReal_comp.const_mul (-cI))]
  apply Complex.ext <;> simp [solitonModeOmega, solitonModeX0, -Complex.ofReal_pow]; ring
/-- Concrete witness refuting $\mathcal{L}\psi_\Omega = A\psi_{x_0}$ at $A = 2$, $y = 1$. -/
theorem nlseSolitonLinOp_solitonModeOmega_ne :
    nlseSolitonLinOp 2 (solitonModeOmega 2) 1 ≠ (2 : ℂ) * solitonModeX0 2 1 := by
  rw [nlseSolitonLinOp_solitonModeOmega]; intro heq
  have hx0 : solitonModeX0 2 1 = 0 := (mul_eq_zero.mp (by linear_combination -heq :
    (3 : ℂ) * solitonModeX0 2 1 = 0)).resolve_left (by norm_num)
  rw [solitonModeX0, (hd_w 2 1).deriv] at hx0
  simp only [mul_one, neg_eq_zero, Complex.ofReal_eq_zero] at hx0
  exact absurd hx0 (div_ne_zero (mul_ne_zero (by norm_num)
    (Real.sinh_pos_iff.mpr (by norm_num)).ne') (pow_ne_zero 2 (cpos 2).ne'))
/-! ### 4. Conjugate Symmetry and Essential Spectrum Spiral Formula -/
private theorem star_iff {P : ℂ → Prop} (h : ∀ ν, P ν → P (star ν)) (μ : ℂ) : P (star μ) ↔ P μ :=
  ⟨fun hx ↦ by simpa using h (star μ) hx, h μ⟩
private def conjSLM : cPV →SL[starRingEnd ℂ] cPV :=
  ⟨⟨⟨conjPulseVec, conjPulseVec.map_add⟩, conjPulseVec.map_smulₛₗ⟩, conjPulseVec.continuous⟩
private def cEP (U : cPV →L[ℂ] cPV) : cPV →L[ℂ] cPV :=
  { toFun := fun w ↦ conjPulseVec (U (conjPulseVec w)), map_add' := fun _ _ ↦ by simp,
    map_smul' := fun _ _ ↦ by simp [conjPulseVec.map_smulₛₗ],
    cont := conjPulseVec.continuous.comp (U.continuous.comp conjPulseVec.continuous) }
private theorem cEP_mul (A B : cPV →L[ℂ] cPV) : cEP A * cEP B = cEP (A * B) :=
  ContinuousLinearMap.ext fun w ↦ by simp [cEP, ContinuousLinearMap.mul_def]
private theorem cEP_one : cEP (1 : cPV →L[ℂ] cPV) = 1 :=
  ContinuousLinearMap.ext fun w ↦ by simp [cEP]
/-- Conjugate symmetry of `spectrum ℂ (complexifyPulseCLM T)`. -/
theorem conj_mem_spectrum_complexifyPulseCLM_iff (T : PulseL2 →L[ℝ] PulseL2) (μ : ℂ) :
    star μ ∈ spectrum ℂ (complexifyPulseCLM T) ↔ μ ∈ spectrum ℂ (complexifyPulseCLM T) := by
  rw [← not_iff_not]; refine star_iff (P := fun ν ↦ ν ∉ spectrum ℂ (cP T)) (fun ν hν ↦ ?_) μ
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hν ⊢; obtain ⟨u, hu⟩ := hν
  have hc : cEP (ν • (1 : cPV →L[ℂ] cPV) - cP T) = star ν • 1 - cP T :=
    ContinuousLinearMap.ext fun _ ↦ by
      simp [cEP, conjPulseVec_complexifyPulseCLM, conjPulseVec.map_smulₛₗ]
  refine ⟨⟨star ν • 1 - cP T, cEP ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← hc, ← hu, cEP_mul, Units.mul_inv, cEP_one]
  · rw [← hc, ← hu, cEP_mul, Units.inv_mul, cEP_one]
/-- Conjugate symmetry of `essentialSpectrum ℂ (complexifyPulseCLM T)`. -/
theorem conj_mem_essentialSpectrum_complexifyPulseCLM_iff (T : PulseL2 →L[ℝ] PulseL2) (μ : ℂ) :
    star μ ∈ essentialSpectrum ℂ (complexifyPulseCLM T) ↔
      μ ∈ essentialSpectrum ℂ (complexifyPulseCLM T) := by
  simp only [mem_essentialSpectrum_iff, not_iff_not]
  refine star_iff (P := fun ν ↦ (cP T - ν • 1).IsFredholm) (fun ν hF ↦ ?_) μ
  obtain ⟨u, hu⟩ := isUnit_calkinMk_iff_isFredholm.mpr hF
  obtain ⟨S, hS⟩ := calkinMk_surjective (𝕜 := ℂ) (E := cPV) (↑u⁻¹)
  obtain ⟨h1, h2⟩ := (calkinMk_parametrix_iff (S := S) (T := cP T - ν • 1)).mp
    ⟨by rw [hS, ← hu, Units.inv_mul], by rw [hS, ← hu, Units.mul_inv]⟩
  rw [show cP T - star ν • 1 = cEP (cP T - ν • (1 : cPV →L[ℂ] cPV)) from
    ContinuousLinearMap.ext fun _ ↦ by
      simp [cEP, conjPulseVec_complexifyPulseCLM, conjPulseVec.map_smulₛₗ]]
  refine IsFredholm.of_isCompactOperator_comp_sub_one (S := cEP S) ?_ ?_ <;>
    rw [show ∀ A B : cPV →L[ℂ] cPV, cEP A ∘L cEP B - 1 = cEP (A ∘L B - 1) from fun _ _ ↦
      ContinuousLinearMap.ext fun _ ↦ by simp [cEP]]
  exacts [(h1.comp_clm conjSLM).clm_comp conjSLM, (h2.comp_clm conjSLM).clm_comp conjSLM]
theorem conj_hasEigenvalue_complexifyPulseCLM_iff (T : PulseL2 →L[ℝ] PulseL2) (μ : ℂ) :
    Module.End.HasEigenvalue (complexifyPulseCLM T).toLinearMap (star μ) ↔
      Module.End.HasEigenvalue (complexifyPulseCLM T).toLinearMap μ := by
  refine star_iff (fun ν hν ↦ ?_) μ; obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := conjPulseVec v) ⟨by
    simpa [Module.End.mem_eigenspace_iff, conjPulseVec_complexifyPulseCLM,
      conjPulseVec.map_smulₛₗ, RCLike.star_def] using congrArg conjPulseVec hv.apply_eq_smul,
    fun h0 ↦ hv.2 (by simpa using congrArg conjPulseVec h0)⟩
private theorem memLp_filterExp {Ω_g G_int : ℝ} (hG : 0 ≤ G_int) :
    MemLp (fun ω : ℝ ↦ (Real.exp (G_int * filterSymbolA Ω_g ω) : ℂ)) ∞ volume := by
  by_cases hΩ : Ω_g = 0
  · subst hΩ
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable ?_) (Real.exp (G_int / 2))
      (.of_forall fun ω ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
          filterSymbolA_zero, mul_zero]; linarith)
    exact (continuous_const (y := (1 : ℂ))).congr fun ω ↦ by
      simp [filterSymbolA_zero]
  · refine memLp_top_of_bound (Complex.continuous_ofReal.comp
      (by simp only [filterSymbolA_def hΩ]; fun_prop)).aestronglyMeasurable (Real.exp (G_int / 2))
      (.of_forall fun ω ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
          filterSymbolA_def hΩ]
        nlinarith [div_nonneg (sq_nonneg ω) (sq_nonneg Ω_g)])
/-- Bounded $L^\infty$ frequency symbol of the fiber-amplifier gain filter. -/
def filterExpSymbol (Ω_g G_int : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) := if hG : 0 ≤ G_int then
  (memLp_filterExp hG).toLp (fun ω : ℝ ↦ (Real.exp (G_int * filterSymbolA Ω_g ω) : ℂ)) else 0
theorem coeFn_filterExpSymbol {Ω_g G_int : ℝ} (hG : 0 ≤ G_int) :
    (filterExpSymbol Ω_g G_int : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ (Real.exp (G_int * filterSymbolA Ω_g ω) : ℂ) := by
  simp only [filterExpSymbol, hG, ↓reduceDIte]; exact (memLp_filterExp hG).coeFn_toLp
/-- Fiber-amplifier exponential gain-filtering operator on $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def filterExpOp (Ω_g G_int : ℝ) : PulseL2 →L[ℝ] PulseL2 := mulCLM (filterExpSymbol Ω_g G_int)
theorem filterExpOp_def (Ω_g G_int : ℝ) : filterExpOp Ω_g G_int =
    scalarToVecPulse.toLinearIsometry.toContinuousLinearMap ∘L (angularMultiplierCLM ℂ
    (filterExpSymbol Ω_g G_int)).restrictScalars ℝ ∘L
    scalarToVecPulse.symm.toLinearIsometry.toContinuousLinearMap := by rfl
section EssSpec
variable (ℓ_OC ℓ₀ Ω_g G_int β_RT θ : ℝ)
/-- Essential spectrum spiral branches $\lambda_{\pm}(\omega)$ of the lumped fiber laser model. -/
def essSpecBranch (s ω : ℝ) : ℂ :=
  ((ℓ_OC * (1 - ℓ₀) * Real.exp ((1 / 2 : ℝ) * (1 - ω ^ 2 / Ω_g ^ 2) * G_int) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((s * (β_RT / 2 * ω ^ 2 - θ) : ℝ) : ℂ))
theorem essSpecBranch_def (s ω : ℝ) : essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ s ω =
    ((ℓ_OC * (1 - ℓ₀) * Real.exp ((1 / 2 : ℝ) * (1 - ω ^ 2 / Ω_g ^ 2) * G_int) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((s * (β_RT / 2 * ω ^ 2 - θ) : ℝ) : ℂ)) := by rfl
@[simp] theorem norm_essSpecBranch (s ω : ℝ) : ‖essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ s ω‖ =
    |ℓ_OC * (1 - ℓ₀)| * Real.exp ((1 / 2 : ℝ) * (1 - ω ^ 2 / Ω_g ^ 2) * G_int) := by
  rw [essSpecBranch_def, norm_mul, Complex.norm_real, mul_comm cI, Complex.norm_exp_ofReal_mul_I,
    mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
@[simp] theorem star_essSpecBranch (ω : ℝ) : star (essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ 1 ω) =
    essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ (-1) ω := by
  rw [essSpecBranch_def, essSpecBranch_def, RCLike.star_def, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj]; congr 2
  simp [Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]; ring
@[simp] theorem essSpecBranch_neg (s ω : ℝ) : essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ s (-ω) =
    essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ s ω := by simp [essSpecBranch_def]
/-- Essential spectrum spiral $\{\lambda_\pm(\omega) \mid \omega \in \mathbb{R}\} \cup \{0\}$. -/
def essSpecSpiralSet : Set ℂ := {z : ℂ | ∃ ω : ℝ, z = essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ 1 ω ∨
  z = essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ (-1) ω} ∪ {0}
theorem essSpecSpiralSet_def : essSpecSpiralSet ℓ_OC ℓ₀ Ω_g G_int β_RT θ = {z : ℂ | ∃ ω : ℝ, z =
    essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ 1 ω ∨
    z = essSpecBranch ℓ_OC ℓ₀ Ω_g G_int β_RT θ (-1) ω} ∪ {0} := by rfl
/-- Asymptotic background real monodromy operator on $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def asymptoticRealMonodromy : PulseL2 →L[ℝ] PulseL2 := lC (rotOp (-θ)) ∘L outputCoupler ℓ_OC ∘L
  dispersionCompensator β_RT ∘L filterExpOp Ω_g G_int ∘L
  ((1 - ℓ₀) • ContinuousLinearMap.id ℝ PulseL2)
theorem asymptoticRealMonodromy_def : asymptoticRealMonodromy ℓ_OC ℓ₀ Ω_g G_int β_RT θ =
    (rotOp (-θ)).toLinearIsometry.toContinuousLinearMap ∘L outputCoupler ℓ_OC ∘L
    dispersionCompensator β_RT ∘L filterExpOp Ω_g G_int ∘L ((1 - ℓ₀) • ContinuousLinearMap.id ℝ
    PulseL2) := by rfl
/-- Complexified asymptotic background monodromy operator on $L^2(\mathbb{R}, \mathbb{C}^2)$. -/
def asymptoticModifiedMonodromy : ComplexPulseVecL2 →L[ℂ] ComplexPulseVecL2 :=
  complexifyPulseCLM (asymptoticRealMonodromy ℓ_OC ℓ₀ Ω_g G_int β_RT θ)
theorem asymptoticModifiedMonodromy_def : asymptoticModifiedMonodromy ℓ_OC ℓ₀ Ω_g G_int β_RT θ =
    complexifyPulseCLM (asymptoticRealMonodromy ℓ_OC ℓ₀ Ω_g G_int β_RT θ) := by rfl
end EssSpec
private theorem cont_br (a b c d e f s : ℝ) : Continuous (essSpecBranch a b c d e f s) :=
  (show essSpecBranch a b c d e f s = _ from funext (essSpecBranch_def a b c d e f s)) ▸
    (Complex.continuous_ofReal.comp (by fun_prop)).mul
      ((Complex.continuous_ofReal.comp (by fun_prop)).const_mul cI).cexp
private theorem mem_br (a b c d e f s : ℝ) (hd : 0 ≤ d) :
    MemLp (essSpecBranch a b c d e f s) ∞ μR :=
  memLp_top_of_bound (cont_br a b c d e f s).aestronglyMeasurable
    (|a * (1 - b)| * Real.exp (d / 2)) (.of_forall fun ω ↦ norm_essSpecBranch a b c d e f s ω ▸
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [div_nonneg (sq_nonneg ω) (sq_nonneg c)])) (abs_nonneg _))
private def aSym (a b c d e f : ℝ) (hd : 0 ≤ d) : Lp ℂ ∞ μR :=
  (mem_br a b c d e f 1 hd).toLp (essSpecBranch a b c d e f 1)
private theorem asymp_eq_mul (a b c d e f : ℝ) (hd : 0 ≤ d) (hc : c ≠ 0) :
    asymptoticRealMonodromy a b c d e f = mulCLM (aSym a b c d e f hd) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_; obtain ⟨φ, rfl⟩ := s2v.surjective ψ
  simp only [asymptoticRealMonodromy, filterExpOp, mulCLM, comp_apply, smul_apply, id_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.map_smul, outputCoupler_apply,
    dispersionCompensator_scalarToVecPulse, rotOp_scalarToVecPulse, scalarDCF_def]
  rw [← s2v.map_smul]; congr 1; apply aF.injective
  change aF ((a : ℝ) • cExp (cI * ↑(-f)) • aM (dcfSymbol e)
    (aM (filterExpSymbol c d) ((1 - b : ℝ) • φ))) = aF (aM (aSym a b c d e f hd) φ)
  rw [csm (1 - b), csm a]; simp only [map_smul, aF.map_smul, angularFourier_angularMultiplierCLM,
    smul_smul]; apply Lp.ext
  filter_upwards [Lp.coeFn_smul (↑a * (cExp (cI * ↑(-f)) * ↑(1 - b)))
    (dcfSymbol e • (filterExpSymbol c d • aF φ)),
    Lp.coeFn_lpSMul (r := 2) (dcfSymbol e) (filterExpSymbol c d • aF φ),
    Lp.coeFn_lpSMul (r := 2) (filterExpSymbol c d) (aF φ),
    Lp.coeFn_lpSMul (r := 2) (aSym a b c d e f hd) (aF φ), coeFn_dcfSymbol e,
    coeFn_filterExpSymbol (Ω_g := c) hd, (mem_br a b c d e f 1 hd).coeFn_toLp] with
    ω h1 h2 h3 h4 hd' hf ha
  simp only [h1, Pi.smul_apply, h2, Pi.smul_apply', h3, h4, hd', hf, smul_eq_mul,
    show (aSym a b c d e f hd : ℝ → ℂ) ω = _ from ha, essSpecBranch_def, filterSymbolA_def hc]
  rw [show (1 * (e / 2 * ω ^ 2 - f) : ℝ) = -f + ω ^ 2 * e / 2 by ring]
  push_cast; rw [mul_add, Complex.exp_add]; ring_nf
private def eMV (c : ℂ) : ℂ →L[ℂ] ComplexVec2 := LinearMap.toContinuousLinearMap
  ⟨⟨fun z ↦ WithLp.toLp 2 ![(1 / 2 : ℂ) * z, c * z], fun _ _ ↦ by ext i; fin_cases i <;>
    simp <;> ring⟩, fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩
private abbrev eP : sL2 →L[ℂ] cPV := (eMV (-cI / 2)).compLpL 2 μR
private abbrev eM : sL2 →L[ℂ] cPV := (eMV (cI / 2)).compLpL 2 μR
private def mPV (s : ℂ) : ComplexVec2 →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  ⟨⟨fun w ↦ w.ofLp 0 + s * w.ofLp 1, fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by simp; ring⟩
private abbrev mPL (s : ℂ) : cPV →L[ℂ] sL2 := (mPV s).compLpL 2 μR
private def splitEq : (sL2 × sL2) ≃L[ℂ] cPV where
  toFun p := eP p.1 + eM p.2; invFun w := (mPL cI w, mPL (-cI) w)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' _ _ := by simp [map_smul, smul_add]
  left_inv p := by
    have h (s : ℂ) : (mPL s (eP p.1 + eM p.2) : ℝ → ℂ) =ᵐ[μR] fun x ↦
        (1 / 2 + s * (-cI / 2)) * p.1 x + (1 / 2 + s * (cI / 2)) * p.2 x := by
      filter_upwards [(mPV s).coeFn_compLpL (eP p.1 + eM p.2), Lp.coeFn_add (eP p.1) (eM p.2),
        (eMV (-cI / 2)).coeFn_compLpL p.1, (eMV (cI / 2)).coeFn_compLpL p.2] with x a b c d
      rw [a, b, Pi.add_apply, c, d]; simp [mPV, eMV]; ring
    refine Prod.ext ?_ ?_ <;> exact Lp.ext ((h _).mono fun _ hx ↦ by
      rw [hx]; apply Complex.ext <;> simp <;> ring)
  right_inv w := Lp.ext <| by
    filter_upwards [Lp.coeFn_add (eP (mPL cI w)) (eM (mPL (-cI) w)),
      (eMV (-cI / 2)).coeFn_compLpL (mPL cI w), (eMV (cI / 2)).coeFn_compLpL (mPL (-cI) w),
      (mPV cI).coeFn_compLpL w, (mPV (-cI)).coeFn_compLpL w] with x ha hp hm h1 h2
    rw [ha, Pi.add_apply, hp, hm, h1, h2]
    ext i; fin_cases i <;> (apply Complex.ext <;> simp [mPV, eMV] <;> ring)
  continuous_toFun := (eP.continuous.comp continuous_fst).add (eM.continuous.comp continuous_snd)
  continuous_invFun := (mPL cI).continuous.prodMk (mPL (-cI)).continuous
private def fSplit : (sL2 × sL2) ≃L[ℂ] cPV :=
  (aF.symm.toContinuousLinearEquiv.prodCongr aF.symm.toContinuousLinearEquiv).trans splitEq
private abbrev dE := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
private theorem qmp1 : QuasiMeasurePreserving (fun x : ℝ ↦ (-1 : ℝ) • x) μR μR :=
  Measure.quasiMeasurePreserving_smul μR (by norm_num)
private theorem f_conj (φ : sL2) : aF (cjLp φ) = dE (cjLp (aF φ)) := by
  refine DenseRange.induction_on (p := fun g ↦ aF (cjLp g) = dE (cjLp (aF g)))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) φ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
  let fm := f.memLp 2 μR; let fL := fm.toLp f; have hc := cjC.comp_memLp' fm
  rw [SchwartzMap.toLpCLM_apply, show f.toLp 2 μR = fL from Lp.ext ((f.coeFn_toLp 2 μR).trans
    fm.coeFn_toLp.symm), show cjLp fL = hc.toLp (fun x ↦ cjC (f x)) from Lp.ext <| by
    filter_upwards [cjC.coeFn_compLpL fL, fm.coeFn_toLp, hc.coeFn_toLp] with x a b c
    rw [a, b]; exact c.symm]
  apply Lp.ext
  filter_upwards [(cjC.integrable_comp f.integrable).coeFn_bochnerPlancherelEquiv_toLp hc,
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (cjLp (aF fL)), qmp1.ae_eq_comp
    (cjC.coeFn_compLpL (aF fL)), qmp1.ae_eq_comp (f.integrable.coeFn_bochnerPlancherelEquiv_toLp
    fm)] with ω a1 a2 a3 a4
  simp only [Function.comp_apply, aF, angularFourierₗᵢ_def, Module.finrank_self, abs_neg, abs_one,
    Real.one_rpow, one_smul, smul_eq_mul, neg_one_mul] at a2 a3 a4 ⊢
  rw [a1, a2, a3, a4, bochnerFourier_def, bochnerFourier_def]; simp only [cjC,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, RCLike.inner_apply, conj_trivial,
    Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hint : Integrable (fun x : ℝ ↦ cExp (-↑((-ω) * x) * cI) • f x) μR :=
    f.integrable.norm.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
      f.integrable.aestronglyMeasurable) (.of_forall fun x ↦ by
        rw [norm_smul, show -↑((-ω) * x) * cI = ((-((-ω) * x) : ℝ) : ℂ) * cI by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  congr 1; change ∫ x : ℝ, cExp (-↑(ω * x) * cI) • star (f x) = cjC (∫ x : ℝ, _ • f x)
  rw [← cjC.integral_comp_comm hint]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [smul_eq_mul, RCLike.star_def,
    ← Complex.exp_conj])
private theorem complexify_mul_conj {m₁ m₂ : Lp ℂ ∞ μR}
    (hm : (m₂ : ℝ → ℂ) =ᵐ[μR] fun ω ↦ star (m₁ (-ω))) : (fSplit.symm : cPV →L[ℂ] sL2 × sL2) ∘L
      cP (mulCLM m₁) ∘L (fSplit : sL2 × sL2 →L[ℂ] cPV) = (mOp m₁).prodMap (mOp m₂) := by
  let A := aM m₁; let T : PulseL2 →L[ℝ] PulseL2 := mulCLM m₁
  have hE (φ : sL2) : eR (s2v φ) = eP φ + eM (cjLp φ) := Lp.ext <| by
    filter_upwards [coeFn_embedRealPulse (s2v φ), coeFn_scalarToVecPulse φ, Lp.coeFn_add (eP φ)
      (eM (cjLp φ)), (eMV (-cI / 2)).coeFn_compLpL φ, (eMV (cI / 2)).coeFn_compLpL (cjLp φ),
      cjC.coeFn_compLpL φ] with x a b c d e f; rw [a, b, c, Pi.add_apply, d, e, f]
    ext i; fin_cases i <;> (apply Complex.ext <;> simp [eMV, complexToRealVec_def] <;> ring)
  have hcjI (φ : sL2) : cjLp (cI • φ) = -(cI • cjLp φ) := Lp.ext <| by
    filter_upwards [cjC.coeFn_compLpL (cI • φ), Lp.coeFn_neg (cI • cjLp φ),
      Lp.coeFn_smul cI (cjLp φ), cjC.coeFn_compLpL φ, Lp.coeFn_smul cI φ] with x a b c d e
    rw [a, b, Pi.neg_apply, c, Pi.smul_apply, d, e, Pi.smul_apply]; simp [cjC, smul_eq_mul]
  have hpm (φ : sL2) : eP φ = (1 / 2 : ℂ) • (eR (s2v φ) - cI • eR (s2v (cI • φ))) ∧
      eM (cjLp φ) = (1 / 2 : ℂ) • (eR (s2v φ) + cI • eR (s2v (cI • φ))) := by
    constructor <;> (simp only [hE, hcjI, map_neg, map_smul, smul_add, smul_neg, smul_smul,
      Complex.I_mul_I, neg_one_smul]; module)
  have hTp (φ : sL2) : cP T (eP φ) = eP (A φ) := by
    rw [(hpm φ).1, map_smul, map_sub, map_smul]; simp [T, A, (hpm _).1]
  have hTm (φ : sL2) : cP T (eM φ) = eM (cjLp (A (cjLp φ))) := by
    have hc : cjLp (cjLp φ) = φ := Lp.ext <| (cjC.coeFn_compLpL _).trans
      ((cjC.coeFn_compLpL φ).mono fun x hx ↦ by
        change cjC ((cjLp φ) x) = φ x; rw [hx]; simp [cjC])
    conv_lhs => rw [← hc, (hpm _).2]
    rw [map_smul, map_add, map_smul, (hpm (A (cjLp φ))).2]; simp [T, A]
  refine ContinuousLinearMap.ext fun p ↦ fSplit.symm_apply_eq.mpr ?_
  change cP T (eP (aF.symm p.1) + eM (aF.symm p.2)) =
    eP (aF.symm (mOp m₁ p.1)) + eM (aF.symm (mOp m₂ p.2))
  rw [map_add, hTp, hTm, show A (aF.symm p.1) = aF.symm (mOp m₁ p.1) from aF.injective <| by
    simp [A, angularFourier_angularMultiplierCLM, Lp.multiplicationOperator_apply]]
  congr 2; apply aF.injective; rw [LinearIsometryEquiv.apply_symm_apply, f_conj,
    angularFourier_angularMultiplierCLM, Lp.multiplicationOperator_apply, f_conj,
    LinearIsometryEquiv.apply_symm_apply]; set v := dE (cjLp p.2); apply Lp.ext
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (cjLp (m₁ • v)),
    qmp1.ae_eq_comp (cjC.coeFn_compLpL (m₁ • v)), qmp1.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) m₁ v),
    qmp1.ae_eq_comp (Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (cjLp p.2)),
    cjC.coeFn_compLpL p.2, Lp.coeFn_lpSMul (r := 2) m₂ p.2, hm] with ω a1 a2 a3 a4 a5 a6 hmω
  simp only [Function.comp_apply, Module.finrank_self, abs_neg, abs_one, Real.one_rpow, one_smul]
    at a1 a2 a3 a4 ⊢; rw [a1, a6, Pi.smul_apply', a2, a3, Pi.smul_apply']; dsimp only [v]
  rw [a4, show (-1 : ℝ) • (-1 : ℝ) • ω = ω by simp, a5, show (-1 : ℝ) • ω = -ω by simp, hmω]
  simp [cjC, smul_eq_mul]
private theorem ess_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F) (T : E →L[ℂ] E) :
    essentialSpectrum ℂ (e.conjContinuousAlgEquiv T) = essentialSpectrum ℂ T := by
  ext μ; simp only [mem_essentialSpectrum_iff, not_iff_not]
  rw [show (e.conjContinuousAlgEquiv T : F →L[ℂ] F) - μ • 1 =
    (e : E →L[ℂ] F) ∘L ((T - μ • 1) ∘L (e.symm : F →L[ℂ] E)) from ext fun _ ↦ by simp]
  exact ⟨fun h ↦ by convert (h.comp_equiv e).equiv_comp e.symm; ext; simp,
    fun h ↦ (h.comp_equiv e.symm).equiv_comp e⟩
private theorem spec_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂) :
    spectrum ℂ (T₁.prodMap T₂) = spectrum ℂ T₁ ∪ spectrum ℂ T₂ := by
  ext μ; simp only [mem_union, spectrum.mem_iff, ← not_and_or, not_iff_not,
    Algebra.algebraMap_eq_smul_one]; constructor
  · rintro ⟨u, hu⟩; have hm := DFunLike.congr_fun (hu ▸ u.mul_inv)
    have hi := DFunLike.congr_fun (hu ▸ u.inv_mul)
    exact ⟨⟨⟨_, fst ℂ E₁ E₂ ∘L u.inv ∘L inl ℂ E₁ E₂,
      ext fun x ↦ by simpa using congrArg Prod.fst (hm (x, 0)),
      ext fun x ↦ by simpa using congrArg Prod.fst (hi (x, 0))⟩, rfl⟩,
      ⟨⟨_, snd ℂ E₁ E₂ ∘L u.inv ∘L inr ℂ E₁ E₂,
      ext fun y ↦ by simpa using congrArg Prod.snd (hm (0, y)),
      ext fun y ↦ by simpa using congrArg Prod.snd (hi (0, y))⟩, rfl⟩⟩
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    refine ⟨⟨(μ • 1 - T₁).prodMap (μ • 1 - T₂), u₁.inv.prodMap u₂.inv, ?_, ?_⟩,
      ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)⟩ <;>
      exact ContinuousLinearMap.ext fun p ↦ Prod.ext
        (by first | exact DFunLike.congr_fun (hu₁ ▸ u₁.mul_inv) p.1 |
                    exact DFunLike.congr_fun (hu₁ ▸ u₁.inv_mul) p.1)
        (by first | exact DFunLike.congr_fun (hu₂ ▸ u₂.mul_inv) p.2 |
                    exact DFunLike.congr_fun (hu₂ ▸ u₂.inv_mul) p.2)
private theorem ess_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (T₁ : E₁ →L[ℂ] E₁) (T₂ : E₂ →L[ℂ] E₂) :
    essentialSpectrum ℂ (T₁.prodMap T₂) = essentialSpectrum ℂ T₁ ∪ essentialSpectrum ℂ T₂ := by
  ext μ; simp only [mem_union, mem_essentialSpectrum_iff, ← not_and_or, not_iff_not]
  rw [show T₁.prodMap T₂ - μ • (1 : E₁ × E₂ →L[ℂ] E₁ × E₂) = (T₁ - μ • 1).prodMap (T₂ - μ • 1)
    from ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp), isFredholm_prodMap_iff]
private theorem spec_mulOp {m : Lp ℂ ∞ μR} {f : ℝ → ℂ} (hf : Continuous f)
    (hm : (m : ℝ → ℂ) =ᵐ[μR] f) : essentialSpectrum ℂ (mOp m) = closure (range f) ∧
      spectrum ℂ (mOp m) = closure (range f) := by
  have hsub_spec : spectrum ℂ (mOp m) ⊆ closure (range f) := fun z hz ↦ by_contra fun hn ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hn
    have hbd (ω : ℝ) : δ ≤ ‖z - f ω‖ := by_contra fun h ↦ hb (Metric.mem_ball.mpr <| by
      simpa [dist_eq_norm, norm_sub_rev] using not_le.mp h) (subset_closure ⟨ω, rfl⟩)
    have hnz (ω : ℝ) : z - f ω ≠ 0 := fun h ↦ by linarith [hbd ω, show ‖z - f ω‖ = 0 by simp [h]]
    have hgm : MemLp (fun ω ↦ (z - f ω)⁻¹) ∞ μR := memLp_top_of_bound ((continuous_const.sub
      hf).inv₀ hnz).aestronglyMeasurable δ⁻¹ (.of_forall fun ω ↦ norm_inv (z - f ω) ▸ inv_anti₀
      hδ (hbd ω))
    let aMℂ := algebraMap ℂ (Lp ℂ ∞ μR); let ms := aMℂ z - m; let mg := hgm.toLp _
    have hmul : ms * mg = 1 := Lp.ext <| by
      filter_upwards [Lp.coeFn_mul ms mg, Lp.coeFn_sub (aMℂ z) m, Lp.coeFn_algebraMap (μ := μR)
        (R := ℂ) z, hm, hgm.coeFn_toLp, Lp.coeFn_algebraMap (μ := μR) (R := ℂ) (1 : ℂ)] with
        ω a b c d e g; rw [a, Pi.mul_apply, b, Pi.sub_apply, c, d, e, ← map_one aMℂ, g]
      exact mul_inv_cancel₀ (hnz ω)
    have hsub : algebraMap ℂ (sL2 →L[ℂ] sL2) z - mOp m = mOp ms := by
      dsimp only [ms, mOp, aMℂ]; rw [sub_eq_add_neg _ m, ← neg_one_smul ℂ m,
        Lp.multiplicationOperator_add, Lp.multiplicationOperator_smul,
        Lp.multiplicationOperator_algebraMap, Algebra.algebraMap_eq_smul_one]
      ext; simp [sub_eq_add_neg]
    refine (spectrum.mem_iff.mp hz) (hsub ▸ ⟨⟨_, mOp mg, ?_, ?_⟩, rfl⟩) <;> rw [mul_def,
      Lp.multiplicationOperator_comp_multiplicationOperator] <;> [rw [hmul]; rw [mul_comm, hmul]]
      <;> (rw [← map_one aMℂ, Lp.multiplicationOperator_algebraMap, one_smul]; rfl)
  have hrange_ess : range f ⊆ essentialSpectrum ℂ (mOp m) := by
    rintro _ ⟨ω₀, rfl⟩; rw [mem_essentialSpectrum_iff]; intro hF; set A := mOp m - f ω₀ • 1
    let r (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹; let I (k : ℕ) := Ico (ω₀ + r (k + 1)) (ω₀ + r k)
    have ht (k : ℕ) : μR (I k) ≠ ⊤ := Real.volume_Ico ▸ ENNReal.ofReal_ne_top
    let ψ (k : ℕ) : sL2 :=
      indicatorConstLp 2 measurableSet_Ico (ht k) ((Real.sqrt (r (k + 1)))⁻¹ : ℝ)
    have hi (k : ℕ) : (ψ k : ℝ → ℂ) =ᵐ[μR] (I k).indicator fun _ ↦ _ := indicatorConstLp_coeFn
    have hn (k : ℕ) : ‖ψ k‖ = 1 := by
      have hsub : ω₀ + r k - (ω₀ + r (k + 1)) = r (k + 1) := by dsimp [r]; rw [pow_succ]; ring
      rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Measure.real, Real.volume_Ico, hsub,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hor {j k : ℕ} (hjk : j ≠ k) : 1 ≤ ‖ψ j - ψ k‖ := (hn j).symm.trans_le <|
      Lp.norm_le_norm_of_ae_le <| by
        have hdj {p q : ℕ} (h : p < q) : Disjoint (I p) (I q) := Set.disjoint_left.mpr fun ω
          h1 h2 ↦ by
            have hle : r q ≤ r (p + 1) := inv_anti₀ (by positivity : (0 : ℝ) < 2 ^ (p + 1))
              (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h))
            linarith [h1.1, h2.2, hle]
        have hd := (lt_or_gt_of_ne hjk).elim hdj fun h ↦ (hdj h).symm
        filter_upwards [Lp.coeFn_sub (ψ j) (ψ k), hi j, hi k] with ω hs hj hk
        by_cases hm' : ω ∈ I j
        · rw [hs, Pi.sub_apply, hk, indicator_of_notMem (Set.disjoint_left.mp hd hm'), sub_zero]
        · rw [hj, indicator_of_notMem hm', norm_zero]; exact norm_nonneg _
    have hAtend : Tendsto (fun k ↦ A (ψ k)) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := ω₀)) _ (half_pos hε)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle : ‖A (ψ k)‖ ≤ ‖(ε / 2) • ψ k‖ := Lp.norm_le_norm_of_ae_le <| by
        filter_upwards [Lp.coeFn_sub (mOp m (ψ k)) (f ω₀ • ψ k), Lp.coeFn_smul (f ω₀) (ψ k),
          Lp.multiplicationOperator_ae m (ψ k), hm, Lp.coeFn_smul (ε / 2) (ψ k), hi k] with
          ω a1 a2 a3 a4 a5 a6; change ‖(mOp m (ψ k) - f ω₀ • ψ k) ω‖ ≤ _
        rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, a4, smul_eq_mul, smul_eq_mul, ← sub_mul,
          norm_mul, a5, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
        by_cases hm' : ω ∈ I k
        · have hlt : r k < δ := (inv_anti₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) hk)).trans_lt (by simpa [r] using hN)
          exact mul_le_mul_of_nonneg_right ((dist_eq_norm _ _).symm.trans_lt (hb (Real.dist_eq ω
            ω₀ ▸ abs_lt.mpr ⟨by linarith [hm'.1, (by positivity : 0 < r (k + 1))],
              by linarith [hm'.2, hlt]⟩))).le (norm_nonneg _)
        · rw [a6, indicator_of_notMem hm', norm_zero, mul_zero, mul_zero]
      rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le, hn, mul_one] at hle
      exact dist_zero_right (A (ψ k)) ▸ hle.trans_lt (half_lt_self hε)
    obtain ⟨y, φ, hφm, hφ⟩ := A.tendsto_subseq_of_isBounded hF.isClosed_range hF.finite_ker
      hF.closedComplemented_ker (isBounded_iff_forall_norm_le.mpr
        ⟨1, by rintro _ ⟨k, rfl⟩; exact (hn k).le⟩) hAtend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ (1 / 2) (by norm_num)
    have hlt : ‖ψ (φ N) - ψ (φ (N + 1))‖ < 1 := (dist_eq_norm _ _).symm.trans_lt
      ((dist_triangle _ y _).trans_lt <| by dsimp only [Function.comp_apply] at hN; rw [dist_comm y]
                                            linarith [hN N le_rfl, hN (N + 1) (Nat.le_succ N)])
    linarith [hor (hφm (Nat.lt_succ_self N)).ne]
  have hc := closure_minimal hrange_ess (isClosed_essentialSpectrum (mOp m))
  exact ⟨Subset.antisymm ((essentialSpectrum_subset_spectrum (mOp m)).trans hsub_spec) hc,
    Subset.antisymm hsub_spec (hc.trans (essentialSpectrum_subset_spectrum (mOp m)))⟩
private theorem cl_range {f : ℝ → ℂ} (hf : Continuous f) (htend : Tendsto f (cocompact ℝ) (𝓝 0)) :
    closure (range f) = range f ∪ {0} := by
  refine Subset.antisymm (fun z hz ↦ ?_) (union_subset subset_closure (singleton_subset_iff.mpr <|
    mem_closure_of_tendsto (htend.mono_left atTop_le_cocompact) (.of_forall fun ω ↦ ⟨ω, rfl⟩)))
  by_cases hz0 : z = 0; · exact Or.inr hz0
  obtain ⟨K, hK, hKb⟩ := (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).mp htend
    (‖z‖ / 2) (by positivity)
  have hKs : z ∈ closure (f '' K) := Metric.mem_closure_iff.mpr fun r hr ↦ by
    obtain ⟨_, ⟨ω, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hz (min r (‖z‖ / 2))
      (lt_min hr (by positivity))
    refine ⟨f ω, ⟨ω, by_contra fun hn ↦ ?_, rfl⟩, hy.trans_le (min_le_left _ _)⟩
    have hlt := Metric.mem_ball.mp (hKb ω hn); rw [dist_zero_right] at hlt
    linarith [norm_sub_norm_le z (f ω), dist_eq_norm z (f ω) ▸ hy.trans_le (min_le_right _ _)]
  rw [(hK.image hf).isClosed.closure_eq] at hKs; obtain ⟨ω, _, rfl⟩ := hKs; exact Or.inl ⟨ω, rfl⟩
private theorem tend_br (a b c d e f s : ℝ) (hd : 0 < d) (hc : c ≠ 0) :
    Tendsto (essSpecBranch a b c d e f s) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [norm_essSpecBranch]
  have hsq : Tendsto (fun ω : ℝ ↦ ω ^ 2) (cocompact ℝ) atTop := ((tendsto_pow_atTop
    (by norm_num : 2 ≠ 0)).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr fun ω ↦ by
    simp [Real.norm_eq_abs, sq_abs]
  simpa [sub_eq_add_neg, mul_assoc, mul_zero] using (Real.tendsto_exp_atBot.comp
    (((tendsto_const_nhds (x := (1 : ℝ)).add_atBot (tendsto_neg_atTop_atBot.comp
      (hsq.atTop_div_const (sq_pos_of_ne_zero hc)))).atBot_mul_const hd).const_mul_atBot
      (by norm_num : (0 : ℝ) < 1 / 2))).const_mul |a * (1 - b)|
private theorem spec_asymp (a b c d e f : ℝ) (hd : 0 < d) (hc : c ≠ 0) :
    essentialSpectrum ℂ (asymptoticModifiedMonodromy a b c d e f) = essSpecSpiralSet a b c d e f ∧
      spectrum ℂ (asymptoticModifiedMonodromy a b c d e f) = essSpecSpiralSet a b c d e f := by
  let br s := essSpecBranch a b c d e f s; let m₁ := aSym a b c d e f hd.le
  let m₂ := (mem_br a b c d e f (-1) hd.le).toLp (br (-1))
  have hm₁ : (m₁ : ℝ → ℂ) =ᵐ[μR] br 1 := (mem_br a b c d e f 1 hd.le).coeFn_toLp
  have hm₂ : (m₂ : ℝ → ℂ) =ᵐ[μR] br (-1) := (mem_br a b c d e f (-1) hd.le).coeFn_toLp
  have hm_conj : (m₂ : ℝ → ℂ) =ᵐ[μR] fun ω ↦ star (m₁ (-ω)) := by
    filter_upwards [hm₂, qmp1.ae_eq_comp hm₁] with ω h2 h1; dsimp only [Function.comp_apply] at h1
    rw [h2, show (-ω) = (-1 : ℝ) • ω by simp, h1, show (-1 : ℝ) • ω = -ω by simp]; simp [br]
  have hM : asymptoticModifiedMonodromy a b c d e f = fSplit.conjContinuousAlgEquiv
      ((mOp m₁).prodMap (mOp m₂)) := by
    rw [asymptoticModifiedMonodromy_def, asymp_eq_mul _ _ _ _ _ _ hd.le hc]
    change cP (mulCLM m₁) = _; rw [← complexify_mul_conj hm_conj]
    exact ContinuousLinearMap.ext fun _ ↦ by
      simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, comp_assoc]
  have hset : (range (br 1) ∪ {0}) ∪ (range (br (-1)) ∪ {0}) = essSpecSpiralSet a b c d e f := by
    ext z; simp only [essSpecSpiralSet_def, mem_union, mem_singleton_iff, mem_range,
      mem_ofPred_eq, exists_or]; tauto
  have h1 := spec_mulOp (cont_br a b c d e f 1) hm₁
  have h2 := spec_mulOp (cont_br a b c d e f (-1)) hm₂
  have hc (s : ℝ) : closure (range (br s)) = range (br s) ∪ {0} :=
    cl_range (cont_br a b c d e f s) (tend_br a b c d e f s hd hc)
  exact ⟨by rw [hM, ess_conj, ess_prod, h1.1, h2.1, hc 1, hc (-1), hset],
    by rw [hM, AlgEquiv.spectrum_eq, spec_prod, h1.2, h2.2, hc 1, hc (-1), hset]⟩
section EssSpecResults
variable (ℓ_OC ℓ₀ Ω_g G_int β_RT θ : ℝ)
/-- Spectrum $\sigma(\widetilde{\mathcal{M}}_\infty) = \{\lambda_\pm(\omega)\}\cup\{0\}$. -/
theorem spectrum_asymptoticModifiedMonodromy (hG : 0 < G_int) (hΩ : Ω_g ≠ 0) :
    spectrum ℂ (asymptoticModifiedMonodromy ℓ_OC ℓ₀ Ω_g G_int β_RT θ) =
      essSpecSpiralSet ℓ_OC ℓ₀ Ω_g G_int β_RT θ := (spec_asymp _ _ _ _ _ _ hG hΩ).2
/-- Essential spectrum $\sigma_{\mathrm{ess}}(\widetilde{\mathcal{M}}_\infty)$ formula. -/
theorem essentialSpectrum_asymptoticModifiedMonodromy (hG : 0 < G_int) (hΩ : Ω_g ≠ 0) :
    essentialSpectrum ℂ (asymptoticModifiedMonodromy ℓ_OC ℓ₀ Ω_g G_int β_RT θ) =
      essSpecSpiralSet ℓ_OC ℓ₀ Ω_g G_int β_RT θ := (spec_asymp _ _ _ _ _ _ hG hΩ).1
/-- Weyl stability of the essential spectrum spiral under arbitrary compact perturbations $K$. -/
theorem essentialSpectrum_asymptoticModifiedMonodromy_add_compact (hG : 0 < G_int) (hΩ : Ω_g ≠ 0)
    {K : ComplexPulseVecL2 →L[ℂ] ComplexPulseVecL2} (hK : IsCompactOperator K) :
    essentialSpectrum ℂ (asymptoticModifiedMonodromy ℓ_OC ℓ₀ Ω_g G_int β_RT θ + K) =
      essSpecSpiralSet ℓ_OC ℓ₀ Ω_g G_int β_RT θ :=
  (essentialSpectrum_add_of_isCompactOperator _ hK).trans
    (essentialSpectrum_asymptoticModifiedMonodromy _ _ _ _ _ _ hG hΩ)
/-- Invariance under complexified rank-one nonlocal gain `nonlocalGainOpP g₀ E_sat Ω_g ψ`. -/
theorem essentialSpectrum_asymptoticModifiedMonodromy_add_nonlocalGain (g₀ E_sat : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) (hG : 0 < G_int) (hΩ : Ω_g ≠ 0) :
    essentialSpectrum ℂ (asymptoticModifiedMonodromy ℓ_OC ℓ₀ Ω_g G_int β_RT θ +
        complexifyPulseCLM (nonlocalGainOpP g₀ E_sat Ω_g ψ)) =
      essSpecSpiralSet ℓ_OC ℓ₀ Ω_g G_int β_RT θ := by
  let v := eR (filterOpK Ω_g ψ)
  have hm (r : ℝ) : r • v ∈ Submodule.span ℂ ({v} : Set cPV) :=
    Complex.coe_smul r v ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have : Module.Finite ℂ (Submodule.span ℂ ({v} : Set cPV)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton v)
  have hr : LinearMap.HasNoetherianRange (cP (nonlocalGainOpP g₀ E_sat Ω_g ψ)).toLinearMap :=
    isNoetherian_of_le fun _ ⟨w, hw⟩ ↦ by
      obtain ⟨z, rfl⟩ := complexificationPulseEquiv.surjective w
      rw [← hw, coe_coe, complexificationPulseEquiv_apply, complexifyPulseCLM_decomp,
        nonlocalGainOpP_apply, nonlocalGainOpP_apply, eR.map_smul, eR.map_smul]
      exact Submodule.add_mem _ (hm _) (Submodule.smul_mem _ _ (hm _))
  exact essentialSpectrum_asymptoticModifiedMonodromy_add_compact _ _ _ _ _ _ hG hΩ
    hr.hasFiniteRange.isCompactOperator
end EssSpecResults
end Papers.arxiv_2508_02735
