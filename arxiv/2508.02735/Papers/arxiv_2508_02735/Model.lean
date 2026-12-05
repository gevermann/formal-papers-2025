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

public import Papers.arxiv_2508_02735.Carriers
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-! # Laser Cavity Components, Linearized Operators, Adjoints, and Round-Trip Model
Cavity elements, SA linearization, HME operators/adjoints, and monodromy (`arXiv:2508.02735v1`). -/
public section
noncomputable section
namespace Papers.arxiv_2508_02735
open MeasureTheory Filter Topology ContinuousLinearMap Set
open InnerProductSpace (rankOne rankOne_def rankOne_apply norm_rankOne adjoint_rankOne)
open scoped ENNReal NNReal InnerProductSpace BesselPotentialSpace ZeroAtInfty
private abbrev μR : Measure ℝ := volume
private abbrev lieCLM {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) : E →L[𝕜] F :=
  e.toLinearIsometry.toContinuousLinearMap
private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
  HasDerivAt (fun ε : ℝ ↦ x + ε • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
private theorem memLp_fiber (A : RealVec2 → RealVec2 →L[ℝ] RealVec2) (hc : Continuous fun p :
  RealVec2 × RealVec2 ↦ A p.1 p.2) (ψ : PulseL2) (C : ℝ) (hb : ∀ᵐ x ∂μR, ‖A (ψ x)‖ ≤ C) (u :
  PulseL2) : MemLp (fun x ↦ A (ψ x) (u x)) 2 μR :=
  ((Lp.memLp u).norm.const_mul C).mono' (hc.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable
    ψ).prodMk (Lp.aestronglyMeasurable u))) (hb.mono fun x hx ↦ (le_opNorm (A (ψ x)) (u x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
private def liftFiberCLM (A : RealVec2 → RealVec2 →L[ℝ] RealVec2) (hc : Continuous fun p :
  RealVec2 × RealVec2 ↦ A p.1 p.2) (ψ : PulseL2) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μR, ‖A (ψ x)‖ ≤
  C) : PulseL2 →L[ℝ] PulseL2 := let mf := memLp_fiber A hc ψ C hb; LinearMap.mkContinuous
    { toFun := fun u ↦ (mf u).toLp _
      map_add' := fun u v ↦ ((mf (u + v)).toLp_congr ((mf u).add (mf v)) (by
        filter_upwards [Lp.coeFn_add u v] with x hx; rw [hx, Pi.add_apply, map_add]; rfl)).trans
        ((mf u).toLp_add (mf v))
      map_smul' := fun r u ↦ ((mf (r • u)).toLp_congr ((mf u).const_smul r) (by
        filter_upwards [Lp.coeFn_smul r u] with x hx; rw [hx, Pi.smul_apply, map_smul]; rfl)).trans
        ((mf u).toLp_const_smul r) } C fun u ↦ (show ‖(mf u).toLp _‖ ≤ ‖C • u‖ by
      rw [Lp.norm_def, Lp.norm_def]; refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (C • u))
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ((mf u).coeFn_toLp.mp (hb.mp
          ((Lp.coeFn_smul C u).mono fun x hsm hx h1 ↦ ?_))))
      rw [h1, hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
      exact (le_opNorm (A (ψ x)) (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      ).trans (by rw [norm_smul, Real.norm_of_nonneg hC])
private theorem coeFn_liftFiberCLM (A : RealVec2 → RealVec2 →L[ℝ] RealVec2) (hc : Continuous fun p
  : RealVec2 × RealVec2 ↦ A p.1 p.2) (ψ : PulseL2) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μR, ‖A (ψ x)‖ ≤
  C) (u : PulseL2) : (liftFiberCLM A hc ψ C hC hb u : ℝ → RealVec2) =ᵐ[μR] fun x ↦ A (ψ x) (u x) :=
  (memLp_fiber A hc ψ C hb u).coeFn_toLp
private theorem adjoint_liftFiberCLM (A B : RealVec2 → RealVec2 →L[ℝ] RealVec2) (hA : Continuous
  fun p : RealVec2 × RealVec2 ↦ A p.1 p.2) (hB : Continuous fun p : RealVec2 × RealVec2 ↦ B p.1
  p.2) (ψ : PulseL2) (C : ℝ) (hC : 0 ≤ C) (hbA : ∀ᵐ x ∂μR, ‖A (ψ x)‖ ≤ C) (hbB : ∀ᵐ x ∂μR, ‖B (ψ
  x)‖ ≤ C) (hadj : ∀ y, (A y).adjoint = B y) : (liftFiberCLM A hA ψ C hC hbA).adjoint =
  liftFiberCLM B hB ψ C hC hbB := by
  symm; rw [eq_adjoint_iff]; intro v u; rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae
    ?_; filter_upwards [coeFn_liftFiberCLM B hB ψ C hC hbB v, coeFn_liftFiberCLM A hA ψ C hC hbA u]
    with x hv hu; rw [hv, hu, ← hadj (ψ x), adjoint_inner_left]
/-- Total optical pulse energy $\mathcal{E}(\boldsymbol{\psi}) = \|\boldsymbol{\psi}\|_{L^2}^2$. -/
def pulseEnergy (ψ : PulseL2) : ℝ := ‖ψ‖ ^ 2
theorem pulseEnergy_def (ψ : PulseL2) : pulseEnergy ψ = ‖ψ‖ ^ 2 := by rfl
@[simp] theorem pulseEnergy_zero : pulseEnergy 0 = 0 := by simp [pulseEnergy_def]
theorem pulseEnergy_nonneg (ψ : PulseL2) : 0 ≤ pulseEnergy ψ := sq_nonneg ‖ψ‖
@[simp] theorem pulseEnergy_eq_zero_iff (ψ : PulseL2) :
  pulseEnergy ψ = 0 ↔ ψ = 0 := sq_eq_zero_iff.trans norm_eq_zero
theorem pulseEnergy_eq_integral (ψ : PulseL2) : pulseEnergy ψ = ∫ x, ‖ψ x‖ ^ 2 := by
  rw [pulseEnergy_def, ← real_inner_self_eq_norm_sq, L2.inner_def]; exact integral_congr_ae
    (.of_forall fun x ↦ real_inner_self_eq_norm_sq (ψ x))
@[simp] theorem pulseEnergy_rotOp (θ : ℝ) (ψ : PulseL2) :
  pulseEnergy (rotOp θ ψ) = pulseEnergy ψ := congrArg (· ^ 2) ((rotOp θ).norm_map ψ)
@[simp] theorem pulseEnergy_jOp (ψ : PulseL2) : pulseEnergy (jOp ψ) = pulseEnergy ψ :=
  congrArg (· ^ 2) (norm_jOp_apply ψ)
@[simp] theorem pulseEnergy_translatePulse (a : ℝ) (ψ : PulseL2) : pulseEnergy
  (translatePulse a ψ) = pulseEnergy ψ := congrArg (· ^ 2) ((translatePulse a).norm_map ψ)
@[simp] theorem pulseEnergy_scalarToVecPulse (φ : ScalarPulseL2) :
  pulseEnergy (scalarToVecPulse φ) = ‖φ‖ ^ 2 := by rw [pulseEnergy_def, norm_scalarToVecPulse]
private theorem abs_satScalar_le (a : ℝ) {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) : |a / (1 + x / b)| ≤
  |a| := by
  have hd : 1 ≤ 1 + x / b := le_add_of_nonneg_right (div_nonneg hx hb.le); rw [abs_div, abs_of_pos
    (zero_lt_one.trans_le hd)]; exact div_le_self (abs_nonneg a) hd
private theorem hasDerivAt_satScalar (a b x : ℝ) (hb : 0 < b) (hx : 0 ≤ x) : HasDerivAt (fun s : ℝ
  ↦ a / (1 + s / b)) (-a / (b * (1 + x / b) ^ 2)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s / b) b⁻¹ x := by
    simpa using ((hasDerivAt_id x).div_const b).const_add 1
  exact ((h1.inv (by positivity)).const_mul a).congr_of_eventuallyEq (.of_forall fun _ ↦
    div_eq_mul_inv a _) |>.congr_deriv (by have := hb.ne'; field_simp)
section Gain
variable (g₀ E : ℝ)
/-- Saturable fiber-amplifier gain $g(\boldsymbol{\psi})$ as a function of pulse energy. -/
def saturableGain (ψ : PulseL2) : ℝ := g₀ / (1 + pulseEnergy ψ / E)
theorem saturableGain_def (ψ : PulseL2) :
  saturableGain g₀ E ψ = g₀ / (1 + pulseEnergy ψ / E) := by rfl
@[simp] theorem saturableGain_rotOp (θ : ℝ) (ψ : PulseL2) :
  saturableGain g₀ E (rotOp θ ψ) = saturableGain g₀ E ψ := by simp [saturableGain_def]
@[simp] theorem saturableGain_translatePulse (a : ℝ) (ψ : PulseL2) :
  saturableGain g₀ E (translatePulse a ψ) = saturableGain g₀ E ψ := by simp [saturableGain_def]
/-- Fréchet derivative functional of saturable gain at $\boldsymbol{\psi} \in L^2$. -/
def saturableGainFDerivCLM (ψ : PulseL2) : PulseL2 →L[ℝ] ℝ :=
  (-2 * g₀ / (E * (1 + pulseEnergy ψ / E) ^ 2)) • innerSL ℝ ψ
theorem saturableGainFDerivCLM_def (ψ : PulseL2) : saturableGainFDerivCLM g₀ E ψ =
  (-2 * g₀ / (E * (1 + pulseEnergy ψ / E) ^ 2)) • innerSL ℝ ψ := by rfl
@[simp] theorem saturableGainFDerivCLM_apply (ψ u : PulseL2) : saturableGainFDerivCLM g₀ E ψ u =
  (-2 * g₀ / (E * (1 + pulseEnergy ψ / E) ^ 2)) * ⟪ψ, u⟫_ℝ := by rfl
end Gain
@[simp] theorem saturableGain_zero_gain (E : ℝ) (ψ : PulseL2) : saturableGain 0 E ψ = 0 := by
  simp [saturableGain_def]
theorem saturableGain_pos {g₀ E_sat : ℝ} (hg : 0 < g₀) (hE : 0 < E_sat) (ψ : PulseL2) : 0 <
  saturableGain g₀ E_sat ψ := by rw [saturableGain_def]; have := pulseEnergy_nonneg ψ; positivity
theorem abs_saturableGain_le {g₀ E_sat : ℝ} (hE : 0 < E_sat) (ψ : PulseL2) :
  |saturableGain g₀ E_sat ψ| ≤ |g₀| := abs_satScalar_le g₀ hE (pulseEnergy_nonneg ψ)
theorem saturableGainFDerivCLM_gain_form {g₀ E_sat : ℝ} (hg : g₀ ≠ 0) (hE : 0 < E_sat)
    (ψ : PulseL2) : saturableGainFDerivCLM g₀ E_sat ψ =
    (-2 * (saturableGain g₀ E_sat ψ) ^ 2 / (g₀ * E_sat)) • innerSL ℝ ψ := by
  have h1 : 1 + pulseEnergy ψ / E_sat ≠ 0 := by have := pulseEnergy_nonneg ψ; positivity
  rw [saturableGainFDerivCLM_def, saturableGain_def]; congr 1
  field_simp [hg, hE.ne', h1]
theorem hasFDerivAt_saturableGain {g₀ E_sat : ℝ} (hE : 0 < E_sat) (ψ : PulseL2) : HasFDerivAt
  (saturableGain g₀ E_sat) (saturableGainFDerivCLM g₀ E_sat ψ) ψ := by
  refine (HasDerivAt.comp_hasFDerivAt ψ (hasDerivAt_satScalar g₀ E_sat (pulseEnergy ψ) hE
    (pulseEnergy_nonneg ψ)) (hasStrictFDerivAt_norm_sq ψ).hasFDerivAt).congr_fderiv (ext fun u ↦
    ?_); simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply, smul_eq_mul,
    saturableGainFDerivCLM_apply]
  have h1 : 1 + pulseEnergy ψ / E_sat ≠ 0 := by have := pulseEnergy_nonneg ψ; positivity
  field_simp [hE.ne', h1]; ring
theorem hasDerivAt_saturableGain {g₀ E_sat : ℝ} (hE : 0 < E_sat) (ψ u : PulseL2) : HasDerivAt (fun
  ε : ℝ ↦ saturableGain g₀ E_sat (ψ + ε • u)) ((-2 * g₀ / (E_sat * (1 + pulseEnergy ψ / E_sat) ^
  2)) * ⟪ψ, u⟫_ℝ) 0 := ((hasFDerivAt_saturableGain hE ψ).comp_hasDerivAt_of_eq 0
  (hasDerivAt_line ψ u) (by simp)).congr_deriv (saturableGainFDerivCLM_apply g₀ E_sat ψ u)
section OutputCoupler
variable (ℓ : ℝ)
/-- Linear output coupler transfer operator $\mathcal{P}^{\mathrm{OC}} = \ell_{\mathrm{OC}} I$. -/
def outputCoupler : PulseL2 →L[ℝ] PulseL2 := ℓ • .id ℝ PulseL2
theorem outputCoupler_def : outputCoupler ℓ = ℓ • .id ℝ PulseL2 := by rfl
@[simp] theorem outputCoupler_apply (ψ : PulseL2) : outputCoupler ℓ ψ = ℓ • ψ := by rfl
@[simp] theorem adjoint_outputCoupler : (outputCoupler ℓ).adjoint = outputCoupler ℓ := by
  rw [outputCoupler_def, map_smulₛₗ, RCLike.conj_to_real, adjoint_id]
theorem outputCoupler_rotOp (θ : ℝ) (ψ : PulseL2) :
  outputCoupler ℓ (rotOp θ ψ) = rotOp θ (outputCoupler ℓ ψ) := by simp
theorem outputCoupler_jOp (ψ : PulseL2) :
  outputCoupler ℓ (jOp ψ) = jOp (outputCoupler ℓ ψ) := by simp
theorem outputCoupler_translatePulse (a : ℝ) (ψ : PulseL2) : outputCoupler ℓ (translatePulse a ψ)
  = translatePulse a (outputCoupler ℓ ψ) := by simp
@[simp] theorem complexifyPulseCLM_outputCoupler : complexifyPulseCLM (outputCoupler ℓ) = (ℓ : ℂ) •
  .id ℂ ComplexPulseVecL2 := by
  rw [outputCoupler_def, complexifyPulseCLM_smul, complexifyPulseCLM_id]
end OutputCoupler
section DCF
variable (β : ℝ)
/-- Bounded $L^\infty$ angular-frequency phase symbol $\omega \mapsto e^{i\omega^2\beta/2}$. -/
def dcfSymbol : Lp ℂ ∞ (volume : Measure ℝ) := (memLp_top_of_bound (by fun_prop) 1 (.of_forall fun ω
  : ℝ ↦ by rw [show Complex.I * ((ω : ℂ) ^ 2 * (β : ℂ) / 2) = ((ω ^ 2 * β / 2 : ℝ) : ℂ) * Complex.I
             by push_cast; ring, Complex.norm_exp_ofReal_mul_I])).toLp
  (fun ω : ℝ ↦ Complex.exp (Complex.I * ((ω : ℂ) ^ 2 * (β : ℂ) / 2)))
theorem coeFn_dcfSymbol : (dcfSymbol β : ℝ → ℂ) =ᵐ[volume] fun ω : ℝ ↦ Complex.exp (Complex.I * ((ω
  : ℂ) ^ 2 * (β : ℂ) / 2)) := MemLp.coeFn_toLp _
/-- Scalar dispersion-compensating fiber multiplier on $L^2(\mathbb{R}, \mathbb{C})$. -/
def scalarDCF : ScalarPulseL2 →L[ℂ] ScalarPulseL2 := angularMultiplierCLM ℂ (dcfSymbol β)
theorem scalarDCF_def : scalarDCF β = angularMultiplierCLM ℂ (dcfSymbol β) := by rfl
/-- Real two-component dispersion-compensating fiber operator $\mathcal{P}^{\mathrm{DCF}}$. -/
def dispersionCompensator : PulseL2 →L[ℝ] PulseL2 := lieCLM scalarToVecPulse ∘L (scalarDCF
  β).restrictScalars ℝ ∘L lieCLM scalarToVecPulse.symm
theorem dispersionCompensator_def : dispersionCompensator β =
  scalarToVecPulse.toLinearIsometry.toContinuousLinearMap ∘L (scalarDCF β).restrictScalars ℝ ∘L
  scalarToVecPulse.symm.toLinearIsometry.toContinuousLinearMap := by rfl
@[simp] theorem dispersionCompensator_scalarToVecPulse (φ : ScalarPulseL2) : dispersionCompensator
  β (scalarToVecPulse φ) = scalarToVecPulse (scalarDCF β φ) := by simp [dispersionCompensator_def]
@[simp] theorem norm_dispersionCompensator_apply (ψ : PulseL2) : ‖dispersionCompensator β ψ‖ = ‖ψ‖
  := by
  obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; rw [dispersionCompensator_scalarToVecPulse,
    norm_scalarToVecPulse, norm_scalarToVecPulse, scalarDCF_def]; refine
    norm_angularMultiplierCLM_apply_of_ae_norm_eq_one φ ?_; filter_upwards [coeFn_dcfSymbol β] with
    ω hω; rw [hω, show Complex.I * ((ω : ℂ) ^ 2 * (β : ℂ) / 2) = ((ω ^ 2 * β / 2 : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private theorem star_dcfSymbol : star (dcfSymbol β) = dcfSymbol (-β) := Lp.ext <| by
  filter_upwards [Lp.coeFn_star (dcfSymbol β), coeFn_dcfSymbol β, coeFn_dcfSymbol (-β)] with ω hs
    h1 h2; rw [hs, Pi.star_apply, h1, h2, RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
    [Complex.conj_ofReal, map_ofNat]; ring
@[simp] theorem adjoint_dispersionCompensator : (dispersionCompensator β).adjoint =
  dispersionCompensator (-β) := by
  symm; rw [eq_adjoint_iff]; intro ψ₁ ψ₂; rcases scalarToVecPulse.surjective ψ₁ with ⟨φ₁, rfl⟩
  rcases scalarToVecPulse.surjective ψ₂ with ⟨φ₂, rfl⟩; rw [dispersionCompensator_scalarToVecPulse,
    dispersionCompensator_scalarToVecPulse, inner_scalarToVecPulse, inner_scalarToVecPulse,
    scalarDCF_def, scalarDCF_def, ← star_dcfSymbol, ← adjoint_angularMultiplierCLM (F := ℂ),
    adjoint_inner_left]
theorem dispersionCompensator_jOp (ψ : PulseL2) :
  dispersionCompensator β (jOp ψ) = jOp (dispersionCompensator β ψ) := by
  obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; simp [map_smul]
theorem dispersionCompensator_rotOp (θ : ℝ) (ψ : PulseL2) :
  dispersionCompensator β (rotOp θ ψ) = rotOp θ (dispersionCompensator β ψ) := by
  obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; simp [map_smul]
theorem dispersionCompensator_translatePulse (a : ℝ) (ψ : PulseL2) : dispersionCompensator β
  (translatePulse a ψ) = translatePulse a (dispersionCompensator β ψ) := by
  obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; simp [translatePulse_scalarToVecPulse,
    scalarDCF_def, angularMultiplierCLM_translateLp]
end DCF
@[simp] theorem dispersionCompensator_zero : dispersionCompensator 0 = .id ℝ PulseL2 := ext fun ψ ↦
  by obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; rw [dispersionCompensator_scalarToVecPulse,
    id_apply]; congr 1; refine (angularFourierₗᵢ ℂ).injective (Lp.ext ?_); rw [scalarDCF_def,
    angularFourier_angularMultiplierCLM]; filter_upwards [Lp.coeFn_lpSMul (r := 2) (dcfSymbol 0)
      (angularFourierₗᵢ ℂ φ), coeFn_dcfSymbol 0] with ω h1 h2; rw [h1, Pi.smul_apply', h2]; simp
theorem dispersionCompensator_comp (β₁ β₂ : ℝ) : dispersionCompensator β₁ ∘L dispersionCompensator
  β₂ = dispersionCompensator (β₁ + β₂) := ext fun ψ ↦ by
  obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; simp only [comp_apply,
    dispersionCompensator_scalarToVecPulse]; congr 1; rw [scalarDCF_def, scalarDCF_def,
    scalarDCF_def, ← comp_apply, angularMultiplierCLM_compL]; refine congrArg (fun m ↦
    angularMultiplierCLM ℂ m φ) (Lp.ext ?_); filter_upwards [Lp.coeFn_mul (dcfSymbol β₁) (dcfSymbol
    β₂), coeFn_dcfSymbol β₁, coeFn_dcfSymbol β₂, coeFn_dcfSymbol (β₁ + β₂)] with ω hm h1 h2 h3; rw
    [hm, Pi.mul_apply, h1, h2, h3, ← Complex.exp_add]; congr 1; push_cast; ring
private def eModeCLM (c : ℂ) : ℂ →L[ℂ] ComplexVec2 := LinearMap.toContinuousLinearMap
  { toFun := fun z ↦ WithLp.toLp 2 ![(1 / 2 : ℂ) * z, c * z], map_add' := fun _ _ ↦ by
      ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
private abbrev ePlusCLM : ℂ →L[ℂ] ComplexVec2 := eModeCLM (-Complex.I / 2)
private abbrev eMinusCLM : ℂ →L[ℂ] ComplexVec2 := eModeCLM (Complex.I / 2)
private abbrev conjScalarCLM := (↑Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 μR
private abbrev negConj (g : ScalarPulseL2) : ScalarPulseL2 := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1)
  (by norm_num) (conjScalarCLM g)
private theorem qmp_neg : QuasiMeasurePreserving (fun ω : ℝ ↦ (-1 : ℝ) • ω) μR μR :=
  Measure.quasiMeasurePreserving_smul μR (by norm_num)
private theorem realVec_complex_eq_ePlus_eMinus (z : ℂ) :
  realVecToComplexVec (complexToRealVec z) = ePlusCLM z + eMinusCLM (star z) := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [eModeCLM, complexToRealVec_def] <;> ring)
private theorem complexPlanarRot_ePlus_eMinus (θ : ℝ) (z w : ℂ) : complexPlanarRot θ (ePlusCLM z +
  eMinusCLM w) = ePlusCLM (Complex.exp (Complex.I * θ) * z) + eMinusCLM (Complex.exp (Complex.I *
  (-θ : ℝ)) * w) := by simp only [mul_comm Complex.I, Complex.exp_mul_I]; ext i; fin_cases i <;>
    (apply Complex.ext <;> simp [complexPlanarRot_apply, eModeCLM] <;> ring)
private theorem angularFourier_conjScalar (φ : ScalarPulseL2) : angularFourierₗᵢ ℂ (conjScalarCLM
  φ) = negConj (angularFourierₗᵢ ℂ φ) := by
  refine DenseRange.induction_on (p := fun g ↦ angularFourierₗᵢ ℂ (conjScalarCLM g) = negConj
    (angularFourierₗᵢ ℂ g)) (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    ENNReal.ofNat_ne_top) φ (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
  let cj := Complex.conjCLE.toContinuousLinearMap; let fm := f.memLp 2 μR; let fL := fm.toLp f
  have hfLp : f.toLp 2 μR = fL := Lp.ext ((f.coeFn_toLp 2 μR).trans fm.coeFn_toLp.symm)
  simp only [SchwartzMap.toLpCLM_apply, hfLp, angularFourierₗᵢ_def]
  have hcf2 : MemLp (fun x : ℝ ↦ star (f x)) 2 μR := cj.comp_memLp' fm
  have hcf1 : Integrable (fun x : ℝ ↦ star (f x)) μR := cj.integrable_comp f.integrable
  rw [show conjScalarCLM fL = hcf2.toLp (fun x ↦ star (f x)) from Lp.ext <| by
    filter_upwards [cj.coeFn_compLpL fL, fm.coeFn_toLp, hcf2.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]; rfl]; apply Lp.ext; let Pf := Lp.bochnerPlancherelEquiv ℝ ℂ fL
  filter_upwards [hcf1.coeFn_bochnerPlancherelEquiv_toLp hcf2, Lp.coeFn_dilateLinearIsometryEquiv
    (-1) (by norm_num) (conjScalarCLM Pf), qmp_neg.ae_eq_comp (cj.coeFn_compLpL Pf),
    qmp_neg.ae_eq_comp (f.integrable.coeFn_bochnerPlancherelEquiv_toLp fm)] with ω h1 h2 h3 h4
  dsimp only [Function.comp_apply, negConj] at h2 h3 h4 ⊢; rw [h1, h2]; simp only
    [Module.finrank_self, abs_neg, abs_one, Real.one_rpow, one_smul]; rw [h3, h4]
  change _ = Complex.conjCLE (bochnerFourier f ((-1 : ℝ) • ω)); rw [bochnerFourier_def,
    bochnerFourier_def]; simp only [Complex.conjCLE_apply, RCLike.inner_apply, conj_trivial,
    Complex.real_smul, map_mul]; let e (x : ℝ) : ℂ := Complex.exp (-↑((-1 : ℝ) • ω * x) * Complex.I)
  have hint : Integrable (fun x : ℝ ↦ e x • f x) μR := f.integrable.norm.mono' (((by fun_prop :
    Continuous e).aestronglyMeasurable).smul f.integrable.aestronglyMeasurable) (.of_forall fun x ↦
    by dsimp only [e]; rw [norm_smul, show -↑((-1 : ℝ) • ω * x) * Complex.I = ((-((-1 : ℝ) • ω * x)
      : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [Complex.conj_ofReal]; congr 1; change ∫ x : ℝ, Complex.exp (-↑(ω * x) * Complex.I) • star
    (f x) = cj (∫ x : ℝ, e x • f x); rw [← cj.integral_comp_comm hint]; refine integral_congr_ae
    (.of_forall fun x ↦ ?_); dsimp only [Function.comp_apply, cj, e]
  rw [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, smul_eq_mul,
    RCLike.star_def, map_mul, ← Complex.exp_conj]; congr 2; simp [Complex.conj_I,
    Complex.conj_ofReal]
private theorem negConj_dcfSymbol_smul (β : ℝ) (g : ScalarPulseL2) : negConj (dcfSymbol β • g) =
  dcfSymbol (-β) • negConj g := Lp.ext <| by
  let cj := Complex.conjCLE.toContinuousLinearMap; let d := dcfSymbol β; filter_upwards
    [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (conjScalarCLM (d • g)), Lp.coeFn_lpSMul
    (r := 2) (dcfSymbol (-β)) (negConj g), coeFn_dcfSymbol (-β), Lp.coeFn_dilateLinearIsometryEquiv
    (-1) (by norm_num) (conjScalarCLM g), qmp_neg.ae_eq_comp (cj.coeFn_compLpL (d • g)),
    qmp_neg.ae_eq_comp (cj.coeFn_compLpL g), qmp_neg.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) d g),
    qmp_neg.ae_eq_comp (coeFn_dcfSymbol β)] with ω hd1 hsmR hdcfR hd2 hc1 hc2 hsmL hdcfL
  dsimp only [Function.comp_apply, negConj, cj, d] at hd1 hsmR hd2 hc1 hc2 hsmL hdcfL ⊢; rw [hd1,
    hsmR, Pi.smul_apply', hdcfR, hd2]; simp only [Module.finrank_self, abs_neg, abs_one,
    Real.one_rpow, one_smul]; rw [hc1, hc2, hsmL, Pi.smul_apply', hdcfL]; simp only
    [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_mul, ←
    Complex.exp_conj]; congr 2; simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
theorem angularFourier_complexify_dispersionCompensator (β : ℝ) (w : ComplexPulseVecL2) :
  (angularFourierₗᵢ ComplexVec2 (complexifyPulseCLM (dispersionCompensator β) w) : ℝ → ComplexVec2)
  =ᵐ[volume] fun ω : ℝ ↦ complexPlanarRot (ω ^ 2 * β / 2) ((angularFourierₗᵢ ComplexVec2 w) ω) := by
  let eP := ePlusCLM.compLpL 2 μR; let eM := eMinusCLM.compLpL 2 μR
  let F := angularFourierₗᵢ ComplexVec2; let E := embedRealPulse
  have hembed (φ : ScalarPulseL2) : E (scalarToVecPulse φ) = eP φ + eM (conjScalarCLM φ) := Lp.ext
    <| by filter_upwards [coeFn_embedRealPulse (scalarToVecPulse φ), coeFn_scalarToVecPulse φ,
      Lp.coeFn_add (eP φ) (eM (conjScalarCLM φ)), ePlusCLM.coeFn_compLpL φ,
      eMinusCLM.coeFn_compLpL (conjScalarCLM φ), (↑Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL φ]
      with x h1 h2 h3 h4 h5 h6; dsimp only [eP, eM] at h3 ⊢; rw [h1, h2, h3, Pi.add_apply, h4, h5,
      h6, realVec_complex_eq_ePlus_eMinus]; rfl
  have hreal (u : PulseL2) : (F (E (dispersionCompensator β u)) : ℝ → ComplexVec2) =ᵐ[μR]
      fun ω ↦ complexPlanarRot (ω ^ 2 * β / 2) ((F (E u)) ω) := by
    obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective u; dsimp only [F, E, eP, eM] at hembed ⊢; rw
      [dispersionCompensator_scalarToVecPulse, hembed (scalarDCF β φ), hembed φ]; simp only
      [map_add, angularFourier_compLpL, scalarDCF_def, angularFourier_angularMultiplierCLM,
      angularFourier_conjScalar, negConj_dcfSymbol_smul]; set g := angularFourierₗᵢ ℂ φ; let d₁ :=
      dcfSymbol β; let d₂ := dcfSymbol (-β); filter_upwards [Lp.coeFn_add (eP (d₁ • g)) (eM (d₂ •
      negConj g)), Lp.coeFn_add (eP g) (eM (negConj g)), ePlusCLM.coeFn_compLpL (d₁ • g),
      ePlusCLM.coeFn_compLpL g, eMinusCLM.coeFn_compLpL (d₂ • negConj g), eMinusCLM.coeFn_compLpL
      (negConj g), Lp.coeFn_lpSMul (r := 2) d₁ g, Lp.coeFn_lpSMul (r := 2) d₂ (negConj g),
      coeFn_dcfSymbol β, coeFn_dcfSymbol (-β)] with ω a1 a2 p1 p2 m1 m2 s1 s2 c1 c2; dsimp only
      [eP, eM, d₁, d₂] at a1 a2 p1 m1 s1 s2 ⊢; rw [a1, a2, Pi.add_apply, Pi.add_apply, p1, p2, m1,
      m2, s1, s2, Pi.smul_apply', Pi.smul_apply', c1, c2, smul_eq_mul, smul_eq_mul,
      complexPlanarRot_ePlus_eMinus]; congr 2 <;> congr 2 <;> push_cast <;> ring
  obtain ⟨z, rfl⟩ := complexificationPulseEquiv.surjective w; rw [complexificationPulseEquiv_apply,
    complexifyPulseCLM_decomp, map_add, map_add, F.map_smul, F.map_smul]; set u₁ := z.ofLp.re; set
    u₂ := z.ofLp.im; let v₁ := F (E (dispersionCompensator β u₁)); let v₂ := F (E
    (dispersionCompensator β u₂)); filter_upwards [Lp.coeFn_add v₁ (Complex.I • v₂), Lp.coeFn_smul
    Complex.I v₂, Lp.coeFn_add (F (E u₁)) (Complex.I • F (E u₂)), Lp.coeFn_smul Complex.I (F (E
    u₂)), hreal u₁, hreal u₂] with ω a1 s1 a2 s2 r1 r2
  dsimp only [v₁, v₂] at *; dsimp only [F, E] at a1 s1 a2 s2 r1 r2 ⊢
  rw [a1, Pi.add_apply, s1, Pi.smul_apply, a2, Pi.add_apply, s2, Pi.smul_apply, r1, r2, map_add,
    map_smul]
section SALocal
variable (ℓ₀ P : ℝ)
/-- Pointwise saturable-absorber loss $\ell(\mathbf{y})$ as a function of instantaneous power. -/
def saLoss (y : RealVec2) : ℝ := ℓ₀ / (1 + ‖y‖ ^ 2 / P)
theorem saLoss_def (y : RealVec2) : saLoss ℓ₀ P y = ℓ₀ / (1 + ‖y‖ ^ 2 / P) := by rfl
@[simp] theorem saLoss_zero : saLoss ℓ₀ P 0 = ℓ₀ := by simp [saLoss_def]
@[simp] theorem saLoss_planarRot (θ : ℝ) (y : RealVec2) : saLoss ℓ₀ P (planarRot θ y) = saLoss ℓ₀ P
  y := by rw [saLoss_def, saLoss_def, (planarRot θ).norm_map]
/-- Pointwise saturable-absorber response $\mathbf{y} \mapsto (1 - \ell(\mathbf{y}))\mathbf{y}$. -/
def saPointwise (y : RealVec2) : RealVec2 := (1 - saLoss ℓ₀ P y) • y
theorem saPointwise_def (y : RealVec2) : saPointwise ℓ₀ P y = (1 - saLoss ℓ₀ P y) • y := by rfl
@[simp] theorem saPointwise_zero : saPointwise ℓ₀ P 0 = 0 := by simp [saPointwise_def]
theorem saPointwise_planarRot (θ : ℝ) (y : RealVec2) : saPointwise ℓ₀ P (planarRot θ y) = planarRot
  θ (saPointwise ℓ₀ P y) := by rw [saPointwise_def, saLoss_planarRot, saPointwise_def, map_smul]
/-- Pointwise Fréchet derivative of `saPointwise` (with the repaired `+` sign). -/
def saPointwiseFDeriv (y : RealVec2) : RealVec2 →L[ℝ] RealVec2 := (1 - saLoss ℓ₀ P y) • .id ℝ
  RealVec2 + (2 * ℓ₀ / (P * (1 + ‖y‖ ^ 2 / P) ^ 2)) • rankOne ℝ y y
theorem saPointwiseFDeriv_def (y : RealVec2) : saPointwiseFDeriv ℓ₀ P y = (1 - saLoss ℓ₀ P y) • .id
  ℝ RealVec2 + (2 * ℓ₀ / (P * (1 + ‖y‖ ^ 2 / P) ^ 2)) • rankOne ℝ y y := by rfl
@[simp] theorem saPointwiseFDeriv_apply (y v : RealVec2) : saPointwiseFDeriv ℓ₀ P y v = (1 - saLoss
  ℓ₀ P y) • v + (2 * ℓ₀ / (P * (1 + ‖y‖ ^ 2 / P) ^ 2)) • (⟪y, v⟫_ℝ • y) := by rfl
end SALocal
theorem two_mul_saLoss_sq_div_eq {ℓ₀ P : ℝ} (hℓ : ℓ₀ ≠ 0) (hP : 0 < P) (y : RealVec2) :
    2 * (saLoss ℓ₀ P y) ^ 2 / (ℓ₀ * P) = 2 * ℓ₀ / (P * (1 + ‖y‖ ^ 2 / P) ^ 2) := by
  have h1 : 1 + ‖y‖ ^ 2 / P ≠ 0 := by positivity
  rw [saLoss_def]; field_simp [hℓ, hP.ne', h1]
theorem hasFDerivAt_saPointwise {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) (y : RealVec2) : HasFDerivAt
  (saPointwise ℓ₀ P_sat) (saPointwiseFDeriv ℓ₀ P_sat y) y := by
  have hloss : HasFDerivAt (saLoss ℓ₀ P_sat) ((-ℓ₀ / (P_sat * (1 + ‖y‖ ^ 2 / P_sat) ^ 2)) • (2 •
    innerSL ℝ y)) y := HasDerivAt.comp_hasFDerivAt (f := fun z : RealVec2 ↦ ‖z‖ ^ 2) y
    (hasDerivAt_satScalar ℓ₀ P_sat (‖y‖ ^ 2) hP (sq_nonneg ‖y‖)) (hasStrictFDerivAt_norm_sq
    y).hasFDerivAt; refine (((hasFDerivAt_const (1 : ℝ) y).sub hloss).smul (hasFDerivAt_id
    y)).congr_fderiv <| ext fun v ↦ ?_; simp only [add_apply, smul_apply, id_apply,
    smulRight_apply, two_smul, saPointwiseFDeriv_apply, smul_smul, zero_sub, neg_apply,
    innerSL_apply_apply]; congr 1; congr 1; ring
private def saSignFiber (s ℓ₀ P : ℝ) (y : RealVec2) : RealVec2 →L[ℝ] RealVec2 := (1 - saLoss ℓ₀ P
  y) • .id ℝ RealVec2 + (s * (2 * ℓ₀ / (P * (1 + ‖y‖ ^ 2 / P) ^ 2))) • rankOne ℝ y y
private theorem norm_saSignFiber_le {s ℓ₀ P_sat : ℝ} (hs : |s| ≤ 1) (hP : 0 < P_sat) (y : RealVec2)
  : ‖saSignFiber s ℓ₀ P_sat y‖ ≤ 1 + 2 * |ℓ₀| := by
  set t := ‖y‖ ^ 2 / P_sat; have hd : 1 ≤ 1 + t := le_add_of_nonneg_right (by positivity); have hd2
    : 0 < (1 + t) ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hd); have hsa : |saLoss ℓ₀ P_sat y| ≤
    |ℓ₀| := abs_satScalar_le ℓ₀ hP (sq_nonneg ‖y‖)
  have h1 : ‖(1 - saLoss ℓ₀ P_sat y) • (.id ℝ RealVec2 : RealVec2 →L[ℝ] RealVec2)‖ ≤ 1 + |ℓ₀| := by
    rw [norm_smul, Real.norm_eq_abs]; have htri := norm_sub_le (1 : ℝ) (saLoss ℓ₀ P_sat y); simp
      only [Real.norm_eq_abs, abs_one] at htri; nlinarith [norm_id_le (𝕜 := ℝ) (E := RealVec2),
      abs_nonneg (1 - saLoss ℓ₀ P_sat y)]
  have h2 : ‖(s * (2 * ℓ₀ / (P_sat * (1 + t) ^ 2))) • rankOne ℝ y y‖ ≤ |ℓ₀| := by
    rw [norm_smul, norm_rankOne, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_two, abs_mul,
      abs_of_pos hP, abs_of_pos hd2]
    have hqt : 2 * |ℓ₀| / (P_sat * (1 + t) ^ 2) * (‖y‖ * ‖y‖) ≤ |ℓ₀| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hP hd2), ← sq, show 2 * |ℓ₀| * ‖y‖ ^ 2 = 2 *
        |ℓ₀| * P_sat * t by dsimp [t]; field_simp [hP.ne']]
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg ℓ₀) hP.le) (add_nonneg (by norm_num : (0 : ℝ) ≤
        1) (sq_nonneg t))]
    nlinarith [abs_nonneg s, (by positivity : 0 ≤ 2 * |ℓ₀| / (P_sat * (1 + t) ^ 2) * (‖y‖ * ‖y‖))]
  exact (norm_add_le _ _).trans (by linarith)
theorem norm_saPointwiseFDeriv_le {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) (y : RealVec2) :
  ‖saPointwiseFDeriv ℓ₀ P_sat y‖ ≤ 1 + 2 * |ℓ₀| := by
  simpa [saSignFiber, saPointwiseFDeriv_def] using norm_saSignFiber_le (s := 1) (by simp) hP y
theorem lipschitzWith_saPointwise {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) : LipschitzWith ⟨1 + 2 * |ℓ₀|, by
  positivity⟩ (saPointwise ℓ₀ P_sat) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hasFDerivAt_saPointwise hP
    y).differentiableAt) fun y ↦ show (‖fderiv ℝ (saPointwise ℓ₀ P_sat) y‖₊ : ℝ) ≤ 1 + 2 * |ℓ₀|
    from ?_; rw [coe_nnNorm, (hasFDerivAt_saPointwise hP y).fderiv]; exact
    norm_saPointwiseFDeriv_le hP y
/-- Nonlinear saturable-absorber operator $\mathcal{P}^{\mathrm{SA}}$ on $L^2$. -/
def saturableAbsorber (ℓ₀ P : ℝ) (ψ : PulseL2) : PulseL2 := if hP : 0 < P then
  (lipschitzWith_saPointwise hP).compLp (saPointwise_zero ℓ₀ P) ψ else 0
theorem saturableAbsorber_def (ℓ₀ P : ℝ) (ψ : PulseL2) : saturableAbsorber ℓ₀ P ψ = if hP : 0 < P
  then (lipschitzWith_saPointwise hP).compLp (saPointwise_zero ℓ₀ P) ψ else 0 := by rfl
theorem coeFn_saturableAbsorber {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) (ψ : PulseL2) : (saturableAbsorber
  ℓ₀ P_sat ψ : ℝ → RealVec2) =ᵐ[volume] fun x ↦ saPointwise ℓ₀ P_sat (ψ x) := by
  simp only [saturableAbsorber_def, hP, ↓reduceDIte]; exact (lipschitzWith_saPointwise
    hP).coeFn_compLp (saPointwise_zero ℓ₀ P_sat) ψ
@[simp] theorem saturableAbsorber_zero (ℓ₀ P : ℝ) : saturableAbsorber ℓ₀ P 0 = 0 := by
  rw [saturableAbsorber_def]; split_ifs with hP; exacts [(lipschitzWith_saPointwise hP).compLp_zero
    (saPointwise_zero ℓ₀ P), rfl]
theorem lipschitzWith_saturableAbsorber {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) : LipschitzWith ⟨1 + 2 *
  |ℓ₀|, by positivity⟩ (saturableAbsorber ℓ₀ P_sat) := by
  rw [show saturableAbsorber ℓ₀ P_sat = (lipschitzWith_saPointwise hP).compLp (saPointwise_zero ℓ₀
    P_sat) by ext ψ; simp [saturableAbsorber_def, hP]]
  exact (lipschitzWith_saPointwise hP).lipschitzWith_compLp (saPointwise_zero ℓ₀ P_sat)
theorem saturableAbsorber_rotOp {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) (θ : ℝ) (ψ : PulseL2) :
  saturableAbsorber ℓ₀ P_sat (rotOp θ ψ) = rotOp θ (saturableAbsorber ℓ₀ P_sat ψ) := Lp.ext <| by
  filter_upwards [coeFn_saturableAbsorber hP (rotOp θ ψ), coeFn_rotOp θ ψ, coeFn_rotOp θ
    (saturableAbsorber ℓ₀ P_sat ψ), coeFn_saturableAbsorber hP ψ] with x h1 h2 h3 h4; rw [h1, h2,
    h3, h4, saPointwise_planarRot]
theorem saturableAbsorber_translatePulse {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) (a : ℝ) (ψ : PulseL2) :
  saturableAbsorber ℓ₀ P_sat (translatePulse a ψ) = translatePulse a (saturableAbsorber ℓ₀ P_sat ψ)
  := Lp.ext <| by
  have hqmp := (measurePreserving_add_right μR a).quasiMeasurePreserving; filter_upwards
    [coeFn_saturableAbsorber hP (translatePulse a ψ), coeFn_translatePulse a ψ,
    coeFn_translatePulse a (saturableAbsorber ℓ₀ P_sat ψ), hqmp.ae_eq_comp (coeFn_saturableAbsorber
    hP ψ)] with x h1 h2 h3 h4; dsimp only [Function.comp_apply] at h4; rw [h1, h2, h3, h4]
private theorem continuous_saSignFiber (s : ℝ) {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) : Continuous fun p :
  RealVec2 × RealVec2 ↦ saSignFiber s ℓ₀ P_sat p.1 p.2 := by
  have : ∀ p : RealVec2 × RealVec2, 1 + ‖p.1‖ ^ 2 / P_sat ≠ 0 := fun _ ↦ by positivity
  have : ∀ p : RealVec2 × RealVec2, P_sat * (1 + ‖p.1‖ ^ 2 / P_sat) ^ 2 ≠ 0 := fun _ ↦ by positivity
  simp only [saSignFiber, add_apply, smul_apply, id_apply, rankOne_apply, saLoss_def]
  fun_prop (disch := assumption)
private def saSignOp (s ℓ₀ P : ℝ) (hs : |s| ≤ 1) (ψ : PulseL2) : PulseL2 →L[ℝ] PulseL2 := if hP : 0
  < P then liftFiberCLM (saSignFiber s ℓ₀ P) (continuous_saSignFiber s hP) ψ (1 + 2 * |ℓ₀|)
  (by positivity) (.of_forall fun x ↦ norm_saSignFiber_le hs hP (ψ x)) else 0
/-- Repaired linearized saturable-absorber operator with `+` before the rank-one term. -/
def linearizedSA (ℓ₀ P : ℝ) (ψ : PulseL2) : PulseL2 →L[ℝ] PulseL2 := saSignOp 1 ℓ₀ P (by simp) ψ
theorem coeFn_linearizedSA {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) (ψ u : PulseL2) : (linearizedSA ℓ₀ P_sat
  ψ u : ℝ → RealVec2) =ᵐ[volume] fun x ↦ saPointwiseFDeriv ℓ₀ P_sat (ψ x) (u x) := by
  simp only [linearizedSA, saSignOp, hP, ↓reduceDIte]; filter_upwards [coeFn_liftFiberCLM _ _ ψ _ _
    _ u] with x hx; rw [hx]; simp [saSignFiber, saPointwiseFDeriv_def]
theorem coeFn_linearizedSA_loss_form {ℓ₀ P_sat : ℝ} (hℓ : ℓ₀ ≠ 0) (hP : 0 < P_sat)
    (ψ u : PulseL2) :
  (linearizedSA ℓ₀ P_sat ψ u : ℝ → RealVec2) =ᵐ[volume] fun x ↦ (1 - saLoss ℓ₀ P_sat (ψ x)) • u x +
  (2 * (saLoss ℓ₀ P_sat (ψ x)) ^ 2 / (ℓ₀ * P_sat) * ⟪ψ x, u x⟫_ℝ) • ψ x := by
  filter_upwards [coeFn_linearizedSA hP ψ u] with x hx; rw [hx, saPointwiseFDeriv_apply]
  have h1 : 1 + ‖ψ x‖ ^ 2 / P_sat ≠ 0 := by positivity
  rw [saLoss_def, show 2 * (ℓ₀ / (1 + ‖ψ x‖ ^ 2 / P_sat)) ^ 2 / (ℓ₀ * P_sat) =
    2 * ℓ₀ / (P_sat * (1 + ‖ψ x‖ ^ 2 / P_sat) ^ 2) by field_simp [hℓ, hP.ne', h1], smul_smul]
@[simp] theorem adjoint_linearizedSA (ℓ₀ P : ℝ) (ψ : PulseL2) : (linearizedSA ℓ₀ P ψ).adjoint =
  linearizedSA ℓ₀ P ψ := by
  by_cases hP : 0 < P <;> simp only [linearizedSA, saSignOp, hP, ↓reduceDIte, map_zero]
  refine adjoint_liftFiberCLM _ _ _ _ ψ _ _ _ _ fun y ↦ ?_; rw [saSignFiber, map_add, map_smulₛₗ,
    map_smulₛₗ, RCLike.conj_to_real, RCLike.conj_to_real, adjoint_id, adjoint_rankOne]
theorem hasDerivAt_saturableAbsorber {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) (ψ u : PulseL2) : HasDerivAt
  (fun ε : ℝ ↦ saturableAbsorber ℓ₀ P_sat (ψ + ε • u)) (linearizedSA ℓ₀ P_sat ψ u) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Lp.tendsto_Lp_iff_tendsto_eLpNorm']; simp only [zero_add,
    zero_smul, add_zero]; let S := saturableAbsorber ℓ₀ P_sat; let sp := saPointwise ℓ₀ P_sat
  let q (ε x : ℝ) := ε⁻¹ • (sp (ψ x + ε • u x) - sp (ψ x))
  have hae_q (ε : ℝ) : (↑(ε⁻¹ • (S (ψ + ε • u) - S ψ)) : ℝ → RealVec2) =ᵐ[μR] q ε := by
    filter_upwards [Lp.coeFn_smul ε⁻¹ (S (ψ + ε • u) - S ψ), Lp.coeFn_sub (S (ψ + ε • u)) (S ψ),
      coeFn_saturableAbsorber hP (ψ + ε • u), coeFn_saturableAbsorber hP ψ, Lp.coeFn_add ψ (ε • u),
      Lp.coeFn_smul ε u] with x hsm hsub h1 h2 ha hsu
    rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, h1, h2, ha, Pi.add_apply, hsu, Pi.smul_apply]
  rw [tendsto_congr' (.of_forall fun ε ↦ eLpNorm_congr_ae ((hae_q ε).sub (coeFn_linearizedSA hP ψ
    u)))]; set K : ℝ≥0 := ⟨2 + 4 * |ℓ₀|, by positivity⟩
  have hc : Continuous sp := (lipschitzWith_saPointwise hP).continuous; let mψ :=
    Lp.aestronglyMeasurable ψ; let mu := Lp.aestronglyMeasurable u; refine
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top (.of_forall fun ε ↦
    ((hc.comp_aestronglyMeasurable (mψ.add (mu.const_smul ε))).sub (hc.comp_aestronglyMeasurable
    mψ)).const_smul ε⁻¹) (Lp.memLp u) (C := K) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε; refine .of_forall fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, show (K : ℝ≥0∞) = .ofReal (2 + 4 * |ℓ₀|) from
      ENNReal.ofReal_coe_nnreal.symm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
    have hlip_x : ‖q ε x‖ ≤ (1 + 2 * |ℓ₀|) * ‖u x‖ := by
      dsimp only [q, sp]; rw [norm_smul, Real.norm_eq_abs, abs_inv]; have hd_le :=
        (lipschitzWith_saPointwise (ℓ₀ := ℓ₀) hP).dist_le_mul (ψ x + ε • u x) (ψ x)
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hd_le
      refine (mul_le_mul_of_nonneg_left hd_le (by positivity)).trans_eq ?_
      rw [mul_left_comm |ε|⁻¹, inv_mul_cancel_left₀ (abs_ne_zero.mpr hε)]; rfl
    have hfd_x := (le_opNorm (saPointwiseFDeriv ℓ₀ P_sat (ψ x)) (u x)).trans
      (mul_le_mul_of_nonneg_right (norm_saPointwiseFDeriv_le hP (ψ x)) (norm_nonneg _)); linarith
  · refine .of_forall fun x ↦ ?_; simpa [hasDerivAt_iff_tendsto_slope_zero, q, sp] using
      (hasFDerivAt_saPointwise (ℓ₀ := ℓ₀) hP (ψ x)).comp_hasDerivAt_of_eq 0 (hasDerivAt_line (ψ x)
      (u x)) (by simp)
theorem hasDerivAt_saturableAbsorber_comp {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) {γ : ℝ → PulseL2} {u :
  PulseL2} {t₀ : ℝ} (hγ : HasDerivAt γ u t₀) : HasDerivAt (fun t : ℝ ↦ saturableAbsorber ℓ₀ P_sat
  (γ t)) (linearizedSA ℓ₀ P_sat (γ t₀) u) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hγ ⊢; set S := saturableAbsorber ℓ₀ P_sat; set ψ := γ
    t₀; let d₁ := fun ε : ℝ ↦ ε⁻¹ • (S (γ (t₀ + ε)) - S (ψ + ε • u)); let d₂ := fun ε : ℝ ↦ ε⁻¹ •
    (S (ψ + ε • u) - S ψ)
  have hd₁ : Tendsto d₁ (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg
      _) ?_ (by simpa using (((hγ.sub_const u).norm).const_mul (1 + 2 * |ℓ₀|)))
    filter_upwards [self_mem_nhdsWithin] with ε hε; dsimp only [d₁]; rw [norm_smul,
      Real.norm_eq_abs, abs_inv]; have hlip := (lipschitzWith_saturableAbsorber (ℓ₀ := ℓ₀)
      hP).dist_le_mul (γ (t₀ + ε)) (ψ + ε • u); rw [dist_eq_norm, dist_eq_norm] at hlip; refine
      (mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq ?_; rw [mul_left_comm |ε|⁻¹]; congr
      1; rw [← abs_inv, ← Real.norm_eq_abs ε⁻¹, ← norm_smul, sub_add_eq_sub_sub, smul_sub,
      smul_smul, inv_mul_cancel₀ hε, one_smul]
  refine ((hd₁.add (by simpa [hasDerivAt_iff_tendsto_slope_zero, d₂, S, ψ] using
    hasDerivAt_saturableAbsorber (ℓ₀ := ℓ₀) hP ψ u)).congr fun ε ↦ ?_).trans (by rw [zero_add])
  dsimp only [d₁, d₂]; rw [← smul_add, sub_add_sub_cancel]
/-- Unrepaired `-`-sign linearized saturable-absorber formula printed in the source paper. -/
def paperLinearizedSA (ℓ₀ P : ℝ) (ψ : PulseL2) : PulseL2 →L[ℝ] PulseL2 := saSignOp (-1) ℓ₀ P
  (by simp) ψ
theorem coeFn_paperLinearizedSA {ℓ₀ P_sat : ℝ} (hℓ : ℓ₀ ≠ 0) (hP : 0 < P_sat) (ψ u : PulseL2) :
  (paperLinearizedSA ℓ₀ P_sat ψ u : ℝ → RealVec2) =ᵐ[volume] fun x ↦ (1 - saLoss ℓ₀ P_sat (ψ x)) •
  u x - (2 * (saLoss ℓ₀ P_sat (ψ x)) ^ 2 / (ℓ₀ * P_sat) * ⟪ψ x, u x⟫_ℝ) • ψ x := by
  simp only [paperLinearizedSA, saSignOp, hP, ↓reduceDIte]; filter_upwards [coeFn_liftFiberCLM _ _
    ψ _ _ _ u] with x hx; rw [hx]; simp only [saSignFiber, add_apply, smul_apply, id_apply,
    rankOne_apply]
  have h1 : 1 + ‖ψ x‖ ^ 2 / P_sat ≠ 0 := by positivity
  rw [saLoss_def, show 2 * (ℓ₀ / (1 + ‖ψ x‖ ^ 2 / P_sat)) ^ 2 / (ℓ₀ * P_sat) =
    2 * ℓ₀ / (P_sat * (1 + ‖ψ x‖ ^ 2 / P_sat) ^ 2) by field_simp [hℓ, hP.ne', h1], smul_smul]
  rw [neg_one_mul, neg_mul, neg_smul, ← sub_eq_add_neg]
theorem paperLinearizedSA_ne_linearizedSA {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) (hℓ : ℓ₀ ≠ 0) {ψ :
  PulseL2} (hψ : ψ ≠ 0) : paperLinearizedSA ℓ₀ P_sat ψ ψ ≠ linearizedSA ℓ₀ P_sat ψ ψ := by
  intro heq; refine hψ (Lp.ext ?_); filter_upwards [coeFn_paperLinearizedSA hℓ hP ψ ψ,
    coeFn_linearizedSA hP ψ ψ, Lp.coeFn_zero RealVec2 2 μR] with x h1 h2 hz; rw [heq] at h1; rw
    [hz, Pi.zero_apply]
  have h0 : 2 * ℓ₀ / (P_sat * (1 + ‖ψ x‖ ^ 2 / P_sat) ^ 2) * (‖ψ x‖ ^ 2 * ‖ψ x‖ ^ 2) = 0 := by
    have hip := congrArg (⟪·, ψ x⟫_ℝ) (h2.symm.trans h1); have h1n : 1 + ‖ψ x‖ ^ 2 / P_sat ≠ 0 :=
      by positivity
    rw [saPointwiseFDeriv_apply, saLoss_def, show 2 * (ℓ₀ / (1 + ‖ψ x‖ ^ 2 / P_sat)) ^ 2 / (ℓ₀ *
      P_sat) = 2 * ℓ₀ / (P_sat * (1 + ‖ψ x‖ ^ 2 / P_sat) ^ 2) by field_simp [hℓ, hP.ne', h1n]]
      at hip
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_assoc] at hip; linarith
  have hx0 := (mul_eq_zero.mp h0).resolve_left (div_ne_zero (mul_ne_zero (by norm_num) hℓ)
    (by positivity)); exact norm_eq_zero.mp (sq_eq_zero_iff.mp (mul_self_eq_zero.mp hx0))
theorem not_hasDerivAt_paperLinearizedSA {ℓ₀ P_sat : ℝ} (hP : 0 < P_sat) (hℓ : ℓ₀ ≠ 0) {ψ :
  PulseL2} (hψ : ψ ≠ 0) : ¬ HasDerivAt (fun ε : ℝ ↦ saturableAbsorber ℓ₀ P_sat (ψ + ε • ψ))
  (paperLinearizedSA ℓ₀ P_sat ψ ψ) 0 := fun h ↦ paperLinearizedSA_ne_linearizedSA hP hℓ hψ
  (h.unique (hasDerivAt_saturableAbsorber hP ψ ψ))
/-- Concrete nonzero unit-box $L^2$ pulse witnessing the SA linearization sign discrepancy. -/
def saCounterexamplePulse : PulseL2 := indicatorConstLp 2 measurableSet_Icc (by simp : volume (Icc
  (0 : ℝ) 1) ≠ ∞) (WithLp.toLp 2 ![1, 0])
theorem saCounterexamplePulse_ne_zero : saCounterexamplePulse ≠ 0 := fun h0 ↦ by
  have h1 : ‖(WithLp.toLp 2 ![1, 0] : RealVec2)‖ = 1 := by simp [← sq_eq_sq₀ (norm_nonneg _)
    zero_le_one, PiLp.norm_sq_eq_of_L2]
  have hn := congrArg norm h0; rw [saCounterexamplePulse, norm_indicatorConstLp (by norm_num)
    ENNReal.ofNat_ne_top, h1, show volume.real (Icc (0 : ℝ) 1) = 1 by
    simp [Measure.real, Real.volume_Icc]] at hn; simp at hn
theorem exists_pulse_paperLinearizedSA_ne : ∃ ψ : PulseL2, ψ ≠ 0 ∧ ¬ HasDerivAt (fun ε : ℝ ↦
  saturableAbsorber (1 / 5) 50 (ψ + ε • ψ)) (paperLinearizedSA (1 / 5) 50 ψ ψ) 0 :=
  ⟨saCounterexamplePulse, saCounterexamplePulse_ne_zero, not_hasDerivAt_paperLinearizedSA
  (by norm_num) (by norm_num) saCounterexamplePulse_ne_zero⟩
/-- Parabolic gain-filtering frequency symbol $A(\omega) = (1 - \omega^2 / \Omega_g^2) / 2$. -/
def filterSymbolA (Ω ω : ℝ) : ℝ := if Ω = 0 then 0 else 1 / 2 * (1 - ω ^ 2 / Ω ^ 2)
theorem filterSymbolA_def {Ω : ℝ} (hΩ : Ω ≠ 0) (ω : ℝ) :
  filterSymbolA Ω ω = 1 / 2 * (1 - ω ^ 2 / Ω ^ 2) := by simp [filterSymbolA, hΩ]
@[simp] theorem filterSymbolA_zero (ω : ℝ) : filterSymbolA 0 ω = 0 := by simp [filterSymbolA]
/-- Group-velocity dispersion frequency symbol $B(\omega) = \beta \omega^2 / 2$. -/
def dispSymbolB (β ω : ℝ) : ℝ := 1 / 2 * β * ω ^ 2
theorem dispSymbolB_def (β ω : ℝ) : dispSymbolB β ω = 1 / 2 * β * ω ^ 2 := by rfl
private theorem inner_h2Pulse_eq_fourier (u : PulseL2) (φ : H^{2}(ℝ, ℂ)) : ⟪u, h2ToPulse φ⟫_ℝ = ∫
  ω, (⟪(angularFourierₗᵢ ℂ (scalarToVecPulse.symm u)) ω, (angularFourierₗᵢ ℂ (h2ToScalar φ))
  ω⟫_ℂ).re := by
  conv_lhs => rw [← scalarToVecPulse.apply_symm_apply u]
  rw [h2ToPulse_def φ, inner_scalarToVecPulse, ← (angularFourierₗᵢ ℂ).inner_map_map _ (h2ToScalar
    φ), L2.inner_def]; exact (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm
/-- Gain-filtering differential operator $\mathcal{K}\boldsymbol{\psi}$ on $H^2(\mathbb{R})$. -/
def filterOpK (Ω : ℝ) (ψ : H^{2}(ℝ, ℂ)) : PulseL2 :=
  if Ω = 0 then 0 else (1 / 2 : ℝ) • (h2ToPulse ψ + (Ω ^ 2)⁻¹ • h2SecondDerivPulse ψ)
theorem filterOpK_def {Ω : ℝ} (hΩ : Ω ≠ 0) (ψ : H^{2}(ℝ, ℂ)) :
  filterOpK Ω ψ = (1 / 2 : ℝ) • (h2ToPulse ψ + (Ω ^ 2)⁻¹ • h2SecondDerivPulse ψ) := by
  simp [filterOpK, hΩ]
@[simp] theorem filterOpK_zero (ψ : H^{2}(ℝ, ℂ)) : filterOpK 0 ψ = 0 := by simp [filterOpK]
theorem angularFourier_filterOpK {Ω : ℝ} (hΩ : Ω ≠ 0) (ψ : H^{2}(ℝ, ℂ)) : (angularFourierₗᵢ ℂ
  (scalarToVecPulse.symm (filterOpK Ω ψ)) : ℝ → ℂ) =ᵐ[volume] fun ω : ℝ ↦ (filterSymbolA Ω ω : ℂ) •
  (angularFourierₗᵢ ℂ (h2ToScalar ψ)) ω := by
  have hs : scalarToVecPulse.symm (filterOpK Ω ψ) = ((1 / 2 : ℝ) : ℂ) • (h2ToScalar ψ + ((Ω ^ 2)⁻¹
    : ℂ) • h2SecondDerivScalar ψ) := by
    rw [filterOpK_def hΩ, h2ToPulse_def, h2SecondDerivPulse_def, LinearIsometryEquiv.map_smul,
      map_add, LinearIsometryEquiv.map_smul, scalarToVecPulse.symm_apply_apply,
      scalarToVecPulse.symm_apply_apply, ← smul_one_smul ℂ (1 / 2 : ℝ), ← smul_one_smul ℂ (Ω ^ 2)⁻¹]
    simp [Complex.real_smul]
  rw [hs, (angularFourierₗᵢ ℂ).map_smul, map_add, (angularFourierₗᵢ ℂ).map_smul]; set g :=
    angularFourierₗᵢ ℂ (h2ToScalar ψ); set d2 := angularFourierₗᵢ ℂ (h2SecondDerivScalar ψ)
  filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (g + ((Ω ^ 2)⁻¹ : ℂ) • d2), Lp.coeFn_add g (((Ω ^
    2)⁻¹ : ℂ) • d2), Lp.coeFn_smul ((Ω ^ 2)⁻¹ : ℂ) d2, angularFourier_h2SecondDerivScalar ψ] with ω
    hsm hadd hsm2 hd2; rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, hsm2, Pi.smul_apply, hd2,
    filterSymbolA_def hΩ, smul_eq_mul, smul_eq_mul]; push_cast; ring
theorem inner_filterOpK_eq {Ω : ℝ} (hΩ : Ω ≠ 0) (ψ φ : H^{2}(ℝ, ℂ)) :
    ⟪filterOpK Ω ψ, h2ToPulse φ⟫_ℝ = ⟪h2ToPulse ψ, filterOpK Ω φ⟫_ℝ := by
  rw [real_inner_comm (filterOpK Ω φ), inner_h2Pulse_eq_fourier, inner_h2Pulse_eq_fourier]; refine
    integral_congr_ae ?_; filter_upwards [angularFourier_filterOpK hΩ ψ, angularFourier_filterOpK hΩ
    φ] with ω hψ hφ; rw [hψ, hφ]; simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im]; ring
/-- Dispersion differential operator $\mathcal{L}\boldsymbol{\psi}$ on $H^2(\mathbb{R})$. -/
def dispOpL (β : ℝ) (ψ : H^{2}(ℝ, ℂ)) : PulseL2 := -(β / 2) • jOp (h2SecondDerivPulse ψ)
theorem dispOpL_def (β : ℝ) (ψ : H^{2}(ℝ, ℂ)) : dispOpL β ψ = -(β / 2) • jOp (h2SecondDerivPulse ψ)
  := by rfl
theorem angularFourier_dispOpL (β : ℝ) (ψ : H^{2}(ℝ, ℂ)) : (angularFourierₗᵢ ℂ
  (scalarToVecPulse.symm (dispOpL β ψ)) : ℝ → ℂ) =ᵐ[volume] fun ω : ℝ ↦ (Complex.I * dispSymbolB β
  ω) • (angularFourierₗᵢ ℂ (h2ToScalar ψ)) ω := by
  have hs : scalarToVecPulse.symm (dispOpL β ψ) = (-(β / 2) * Complex.I) • h2SecondDerivScalar ψ :=
    by rw [dispOpL_def, h2SecondDerivPulse_def, jOp_scalarToVecPulse, neg_smul, map_neg,
         LinearIsometryEquiv.map_smul, scalarToVecPulse.symm_apply_apply, ← neg_smul, ←
         smul_one_smul ℂ (-(β / 2)), Complex.real_smul, mul_one, smul_smul]; push_cast; rfl
  rw [hs, (angularFourierₗᵢ ℂ).map_smul]; filter_upwards [Lp.coeFn_smul (-(β / 2) * Complex.I)
    (angularFourierₗᵢ ℂ (h2SecondDerivScalar ψ)), angularFourier_h2SecondDerivScalar ψ] with ω hsm
    hd2; rw [hsm, Pi.smul_apply, hd2]; simp only [dispSymbolB_def, smul_eq_mul]; push_cast; ring
theorem inner_dispOpL_eq_neg (β : ℝ) (ψ φ : H^{2}(ℝ, ℂ)) : ⟪dispOpL β ψ, h2ToPulse φ⟫_ℝ =
  -⟪h2ToPulse ψ, dispOpL β φ⟫_ℝ := by
  rw [real_inner_comm (dispOpL β φ), inner_h2Pulse_eq_fourier, inner_h2Pulse_eq_fourier, ←
    integral_neg]; refine integral_congr_ae ?_; filter_upwards [angularFourier_dispOpL β ψ,
    angularFourier_dispOpL β φ] with ω hψ hφ; rw [hψ, hφ]; simp [RCLike.inner_apply,
    Complex.mul_re, Complex.mul_im]; ring
@[simp] theorem inner_dispOpL_self (β : ℝ) (ψ : H^{2}(ℝ, ℂ)) : ⟪h2ToPulse ψ, dispOpL β ψ⟫_ℝ = 0 :=
  by have h := inner_dispOpL_eq_neg β ψ ψ; rw [real_inner_comm] at h; linarith
private theorem norm_planarJ_apply (y : RealVec2) : ‖planarJ y‖ = ‖y‖ := by
  obtain ⟨z, rfl⟩ := complexToRealVec.surjective y; simp [planarJ_complexToRealVec]
private theorem norm_planarJ_le : ‖planarJ‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun y ↦ by
  rw [norm_planarJ_apply, one_mul]
private def kerrM1Fiber (γ : ℝ) (y : RealVec2) : RealVec2 →L[ℝ] RealVec2 := (γ * ‖y‖ ^ 2) • planarJ
private def kerrRankOne (γ : ℝ) (f g : RealVec2 →L[ℝ] RealVec2) (y : RealVec2) : RealVec2 →L[ℝ]
  RealVec2 := (2 * γ) • rankOne ℝ (f y) (g y)
private abbrev kerrM2Fiber (γ : ℝ) := kerrRankOne γ planarJ (.id ℝ RealVec2)
private abbrev kerrM2AdjFiber (γ : ℝ) := kerrRankOne γ (.id ℝ RealVec2) planarJ
private theorem continuous_kerrM1Fiber (γ : ℝ) : Continuous fun p : RealVec2 × RealVec2 ↦
  kerrM1Fiber γ p.1 p.2 := by simp only [kerrM1Fiber, smul_apply]; fun_prop
private theorem continuous_kerrRankOne (γ : ℝ) (f g : RealVec2 →L[ℝ] RealVec2) : Continuous fun p :
  RealVec2 × RealVec2 ↦ kerrRankOne γ f g p.1 p.2 := by
  simp only [kerrRankOne, smul_apply, rankOne_apply]; fun_prop
private theorem norm_kerrRankOne_ae (γ : ℝ) (f g : RealVec2 →L[ℝ] RealVec2) (hf : ∀ y, ‖f y‖ = ‖y‖)
  (hg : ∀ y, ‖g y‖ = ‖y‖) (ψ : H^{1}(ℝ, ℂ)) : ∀ᵐ x ∂μR, ‖kerrRankOne γ f g (h1ToPulse ψ x)‖ ≤ 2 *
  |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2 := by
  filter_upwards [norm_h1ToPulse_ae_le ψ] with x hx; rw [kerrRankOne, norm_smul, norm_rankOne, hf,
    hg, Real.norm_eq_abs, abs_mul, abs_two, ← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) hx 2) (by positivity)
section Kerr
variable (γ : ℝ) (ψ : H^{1}(ℝ, ℂ))
private theorem norm_kerrM1_ae : ∀ᵐ x ∂μR, ‖kerrM1Fiber γ (h1ToPulse ψ x)‖ ≤ |γ| * ‖h1ToZeroAtInfty
  ψ‖ ^ 2 := (norm_h1ToPulse_ae_le ψ).mono fun x hx ↦ by
  rw [kerrM1Fiber, norm_smul, Real.norm_eq_abs, abs_mul, abs_sq]; exact (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (abs_nonneg _))
    norm_planarJ_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
/-- First local Kerr linearization operator $\mathcal{M}_1(\boldsymbol{\psi})$ on $L^2$. -/
def kerrLinM1 : PulseL2 →L[ℝ] PulseL2 := liftFiberCLM (kerrM1Fiber γ) (continuous_kerrM1Fiber γ)
  (h1ToPulse ψ) (|γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2) (by positivity) (norm_kerrM1_ae γ ψ)
theorem coeFn_kerrLinM1 (u : PulseL2) : (kerrLinM1 γ ψ u : ℝ → RealVec2) =ᵐ[volume] fun x ↦ (γ *
  ‖h1ToPulse ψ x‖ ^ 2) • planarJ (u x) := coeFn_liftFiberCLM _ _ _ _ _ _ u
@[simp] theorem adjoint_kerrLinM1 : (kerrLinM1 γ ψ).adjoint = -kerrLinM1 γ ψ := by
  rw [show -kerrLinM1 γ ψ = kerrLinM1 (-γ) ψ from ext fun u ↦ Lp.ext <| by
    filter_upwards [Lp.coeFn_neg (kerrLinM1 γ ψ u), coeFn_kerrLinM1 γ ψ u, coeFn_kerrLinM1 (-γ) ψ
      u] with x h1 h2 h3; rw [neg_apply, h1, Pi.neg_apply, h2, h3, neg_mul, neg_smul]]
  dsimp only [kerrLinM1]; simp only [abs_neg]; exact adjoint_liftFiberCLM _ _ _ _ _ _ _ _ _ fun y ↦
    by simp [kerrM1Fiber, neg_mul, neg_smul]
/-- Second local Kerr linearization operator $\mathcal{M}_2(\boldsymbol{\psi})$ on $L^2$. -/
def kerrLinM2 : PulseL2 →L[ℝ] PulseL2 := liftFiberCLM (kerrM2Fiber γ) (continuous_kerrRankOne γ
  planarJ (.id ℝ RealVec2)) (h1ToPulse ψ) (2 * |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2) (by positivity)
  (norm_kerrRankOne_ae γ planarJ (.id ℝ RealVec2) norm_planarJ_apply (fun _ ↦ rfl) ψ)
theorem coeFn_kerrLinM2 (u : PulseL2) : (kerrLinM2 γ ψ u : ℝ → RealVec2) =ᵐ[volume] fun x ↦ (2 * γ
  * ⟪h1ToPulse ψ x, u x⟫_ℝ) • planarJ (h1ToPulse ψ x) := by
  dsimp only [kerrLinM2]; filter_upwards [coeFn_liftFiberCLM _ _ (h1ToPulse ψ) _ _ _ u] with x hx
  rw [hx]; simp [kerrRankOne, smul_smul]
theorem coeFn_adjoint_kerrLinM2 (v : PulseL2) : ((kerrLinM2 γ ψ).adjoint v : ℝ → RealVec2)
  =ᵐ[volume] fun x ↦ (-2 * γ * ⟪h1ToPulse ψ x, planarJ (v x)⟫_ℝ) • h1ToPulse ψ x := by
  have hb := norm_kerrRankOne_ae γ (.id ℝ RealVec2) planarJ (fun _ ↦ rfl) norm_planarJ_apply ψ
  rw [show (kerrLinM2 γ ψ).adjoint = liftFiberCLM (kerrM2AdjFiber γ) (continuous_kerrRankOne γ
    (.id ℝ RealVec2) planarJ) (h1ToPulse ψ) _ (by positivity) hb from adjoint_liftFiberCLM _ _ _ _
    _ _ _ _ _ fun y ↦ by rw [kerrM2Fiber, kerrM2AdjFiber, kerrRankOne, kerrRankOne, map_smulₛₗ,
    RCLike.conj_to_real, adjoint_rankOne]]; filter_upwards [coeFn_liftFiberCLM _ _ (h1ToPulse ψ)
    _ _ hb v] with x hx; rw [hx]; simp only [kerrRankOne, smul_apply, id_apply, rankOne_apply,
    smul_smul]; have hJ := adjoint_inner_left planarJ (v x) (h1ToPulse ψ x); rw [adjoint_planarJ,
    neg_apply, inner_neg_left] at hJ; congr 1; rw [← hJ]; ring
end Kerr
section NonlocalGain
variable (g₀ E Ω : ℝ) (ψ : H^{2}(ℝ, ℂ))
/-- Rank-one nonlocal gain saturation operator $\mathcal{P}(\boldsymbol{\psi})$ on $L^2$. -/
def nonlocalGainOpP : PulseL2 →L[ℝ] PulseL2 :=
  (-2 * g₀ / (E * (1 + pulseEnergy (h2ToPulse ψ) / E) ^ 2)) •
    rankOne ℝ (filterOpK Ω ψ) (h2ToPulse ψ)
theorem nonlocalGainOpP_def : nonlocalGainOpP g₀ E Ω ψ =
    (-2 * g₀ / (E * (1 + pulseEnergy (h2ToPulse ψ) / E) ^ 2)) •
      rankOne ℝ (filterOpK Ω ψ) (h2ToPulse ψ) := by rfl
@[simp] theorem nonlocalGainOpP_apply (u : PulseL2) : nonlocalGainOpP g₀ E Ω ψ u =
    ((-2 * g₀ / (E * (1 + pulseEnergy (h2ToPulse ψ) / E) ^ 2)) * ⟪h2ToPulse ψ, u⟫_ℝ) •
      filterOpK Ω ψ := by
  rw [nonlocalGainOpP_def, smul_apply, rankOne_apply, smul_smul]
theorem hasFiniteRange_nonlocalGainOpP :
  LinearMap.HasFiniteRange (nonlocalGainOpP g₀ E Ω ψ).toLinearMap := by
  rw [nonlocalGainOpP_def, rankOne_def]; refine (LinearMap.HasNoetherianRange.smul ?_
    _).hasFiniteRange; change LinearMap.HasNoetherianRange ((LinearMap.toSpanSingleton ℝ PulseL2 _)
    ∘ₗ (innerSL ℝ (h2ToPulse ψ)).toLinearMap); exact
    LinearMap.HasNoetherianRange.of_isNoetherian_rng.comp_left _
theorem isCompactOperator_nonlocalGainOpP : IsCompactOperator (nonlocalGainOpP g₀ E Ω ψ) :=
  (hasFiniteRange_nonlocalGainOpP g₀ E Ω ψ).isCompactOperator
@[simp] theorem adjoint_nonlocalGainOpP_apply (v : PulseL2) : (nonlocalGainOpP g₀ E Ω ψ).adjoint v
  = ((-2 * g₀ / (E * (1 + pulseEnergy (h2ToPulse ψ) / E) ^ 2)) * ⟪filterOpK Ω ψ, v⟫_ℝ) •
  h2ToPulse ψ := by rw [nonlocalGainOpP_def, map_smulₛₗ, RCLike.conj_to_real, adjoint_rankOne,
    smul_apply, rankOne_apply, smul_smul]
end NonlocalGain
theorem nonlocalGainOpP_gain_form {g₀ E Ω : ℝ} (hg : g₀ ≠ 0) (hE : 0 < E) (ψ : H^{2}(ℝ, ℂ)) :
    nonlocalGainOpP g₀ E Ω ψ = (-2 * (saturableGain g₀ E (h2ToPulse ψ)) ^ 2 / (g₀ * E)) •
      rankOne ℝ (filterOpK Ω ψ) (h2ToPulse ψ) := by
  have h1 : 1 + pulseEnergy (h2ToPulse ψ) / E ≠ 0 := by
    have := pulseEnergy_nonneg (h2ToPulse ψ); positivity
  rw [nonlocalGainOpP_def, saturableGain_def]; congr 1
  field_simp [hg, hE.ne', h1]
theorem nonlocalGainOpP_eq_integral_form {g₀ E Ω : ℝ} (hg : g₀ ≠ 0) (hE : 0 < E) (hΩ : Ω ≠ 0)
    (ψ : H^{2}(ℝ, ℂ)) (u : PulseL2) : nonlocalGainOpP g₀ E Ω ψ u =
    (-(saturableGain g₀ E (h2ToPulse ψ)) ^ 2 / (g₀ * E) * ∫ x, ⟪h2ToPulse ψ x, u x⟫_ℝ) •
      (h2ToPulse ψ + (Ω ^ 2)⁻¹ • h2SecondDerivPulse ψ) := by
  rw [nonlocalGainOpP_gain_form hg hE, smul_apply, rankOne_apply, smul_smul, filterOpK_def hΩ,
    ← L2.inner_def, smul_smul]; congr 1; ring
section HME
variable (g₀ E Ω β γ : ℝ) (ψ : H^{2}(ℝ, ℂ))
/-- Full linearized Haus master equation spatial operator on $H^2(\mathbb{R}, \mathbb{C})$. -/
def hmeLinearizedOp (u : H^{2}(ℝ, ℂ)) : PulseL2 := saturableGain g₀ E (h2ToPulse ψ) • filterOpK Ω u
  + dispOpL β u + kerrLinM1 γ (h2ToH1 ψ) (h2ToPulse u) + kerrLinM2 γ (h2ToH1 ψ) (h2ToPulse u) +
  nonlocalGainOpP g₀ E Ω ψ (h2ToPulse u)
theorem hmeLinearizedOp_def (u : H^{2}(ℝ, ℂ)) : hmeLinearizedOp g₀ E Ω β γ ψ u = saturableGain g₀ E
  (h2ToPulse ψ) • filterOpK Ω u + dispOpL β u + kerrLinM1 γ (h2ToH1 ψ) (h2ToPulse u) + kerrLinM2 γ
  (h2ToH1 ψ) (h2ToPulse u) + nonlocalGainOpP g₀ E Ω ψ (h2ToPulse u) := by rfl
/-- Formal $L^2$ adjoint spatial operator of the linearized HME on $H^2(\mathbb{R}, \mathbb{C})$. -/
def hmeAdjointOp (v : H^{2}(ℝ, ℂ)) : PulseL2 := saturableGain g₀ E (h2ToPulse ψ) • filterOpK Ω v -
  dispOpL β v - kerrLinM1 γ (h2ToH1 ψ) (h2ToPulse v) + (kerrLinM2 γ (h2ToH1 ψ)).adjoint
  (h2ToPulse v) + (nonlocalGainOpP g₀ E Ω ψ).adjoint (h2ToPulse v)
theorem hmeAdjointOp_def (v : H^{2}(ℝ, ℂ)) : hmeAdjointOp g₀ E Ω β γ ψ v = saturableGain g₀ E
  (h2ToPulse ψ) • filterOpK Ω v - dispOpL β v - kerrLinM1 γ (h2ToH1 ψ) (h2ToPulse v) + (kerrLinM2 γ
  (h2ToH1 ψ)).adjoint (h2ToPulse v) + (nonlocalGainOpP g₀ E Ω ψ).adjoint (h2ToPulse v) := by rfl
theorem inner_hmeLinearizedOp_eq_hmeAdjointOp (hΩ : Ω ≠ 0) (u v : H^{2}(ℝ, ℂ)) :
    ⟪hmeLinearizedOp g₀ E Ω β γ ψ u, h2ToPulse v⟫_ℝ =
      ⟪h2ToPulse u, hmeAdjointOp g₀ E Ω β γ ψ v⟫_ℝ := by
  rw [hmeLinearizedOp_def, hmeAdjointOp_def]; have hm1 := adjoint_inner_right (kerrLinM1 γ (h2ToH1
    ψ)) (h2ToPulse u) (h2ToPulse v); rw [adjoint_kerrLinM1, neg_apply, inner_neg_right] at hm1; have
    hm2 := adjoint_inner_right (kerrLinM2 γ (h2ToH1 ψ)) (h2ToPulse u) (h2ToPulse v); have hp :=
    adjoint_inner_right (nonlocalGainOpP g₀ E Ω ψ) (h2ToPulse u) (h2ToPulse v); simp only
    [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_filterOpK_eq hΩ, inner_dispOpL_eq_neg]; linarith
end HME
@[simp] theorem hmeLinearizedOp_zero_gain (E Ω β γ : ℝ) (ψ u : H^{2}(ℝ, ℂ)) :
  hmeLinearizedOp 0 E Ω β γ ψ u = dispOpL β u + kerrLinM1 γ (h2ToH1 ψ) (h2ToPulse u) + kerrLinM2
    γ (h2ToH1 ψ) (h2ToPulse u) := by
  have hp : nonlocalGainOpP 0 E Ω ψ (h2ToPulse u) = 0 := by simp [nonlocalGainOpP_apply]
  simp [hmeLinearizedOp_def, hp]
section RoundTrip
variable (P₁ P₂ P₃ P₄ P₅ P₆ : PulseL2 → PulseL2)
/-- Six-stage nonlinear cavity round-trip map $\mathcal{R}$ on $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def roundTripOp : PulseL2 → PulseL2 := P₆ ∘ P₅ ∘ P₄ ∘ P₃ ∘ P₂ ∘ P₁
theorem roundTripOp_def : roundTripOp P₁ P₂ P₃ P₄ P₅ P₆ = P₆ ∘ P₅ ∘ P₄ ∘ P₃ ∘ P₂ ∘ P₁ := by rfl
@[simp] theorem roundTripOp_apply (ψ : PulseL2) : roundTripOp P₁ P₂ P₃ P₄ P₅ P₆ ψ = P₆ (P₅ (P₄ (P₃
  (P₂ (P₁ ψ))))) := by rfl
end RoundTrip
section PSP
variable (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ)
/-- Periodically stationary pulse relation on $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def IsPeriodicallyStationaryPulse : Prop := R ψ₀ = rotOp θ ψ₀
theorem isPeriodicallyStationaryPulse_def : IsPeriodicallyStationaryPulse R ψ₀ θ = (R ψ₀ = rotOp θ
  ψ₀) := by rfl
@[simp] theorem isPeriodicallyStationaryPulse_iff : IsPeriodicallyStationaryPulse R ψ₀ θ ↔ R ψ₀ =
  rotOp θ ψ₀ := Iff.rfl
end PSP
theorem isPeriodicallyStationaryPulse_scalarToVecPulse_iff (R : PulseL2 → PulseL2) (φ₀ :
  ScalarPulseL2) (θ : ℝ) : IsPeriodicallyStationaryPulse R (scalarToVecPulse φ₀) θ ↔ R
  (scalarToVecPulse φ₀) = scalarToVecPulse (Complex.exp (Complex.I * θ) • φ₀) := by
  rw [isPeriodicallyStationaryPulse_iff, rotOp_scalarToVecPulse]
section Monodromy
variable (U₁ U₂ U₃ U₄ U₅ U₆ : PulseL2 →L[ℝ] PulseL2)
/-- Linearized six-stage cavity monodromy operator on $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def monodromyOp : PulseL2 →L[ℝ] PulseL2 := U₆ ∘L U₅ ∘L U₄ ∘L U₃ ∘L U₂ ∘L U₁
theorem monodromyOp_def : monodromyOp U₁ U₂ U₃ U₄ U₅ U₆ = U₆ ∘L U₅ ∘L U₄ ∘L U₃ ∘L U₂ ∘L U₁ := by rfl
@[simp] theorem monodromyOp_apply (u : PulseL2) : monodromyOp U₁ U₂ U₃ U₄ U₅ U₆ u = U₆ (U₅ (U₄ (U₃
  (U₂ (U₁ u))))) := by rfl
theorem adjoint_monodromyOp : (monodromyOp U₁ U₂ U₃ U₄ U₅ U₆).adjoint = U₁.adjoint ∘L U₂.adjoint ∘L
  U₃.adjoint ∘L U₄.adjoint ∘L U₅.adjoint ∘L U₆.adjoint := by simp only [monodromyOp_def,
    adjoint_comp, comp_assoc]
theorem complexifyPulseCLM_monodromyOp : complexifyPulseCLM (monodromyOp U₁ U₂ U₃ U₄ U₅ U₆) =
  complexifyPulseCLM U₆ ∘L complexifyPulseCLM U₅ ∘L complexifyPulseCLM U₄ ∘L complexifyPulseCLM U₃
  ∘L complexifyPulseCLM U₂ ∘L complexifyPulseCLM U₁ := by simp only [monodromyOp_def,
    complexifyPulseCLM_comp]
end Monodromy
section RoundTripDeriv
variable {P₁ P₂ P₃ P₄ P₅ P₆ : PulseL2 → PulseL2} {U₁ U₂ U₃ U₄ U₅ U₆ : PulseL2 →L[ℝ] PulseL2}
  {ψ₀ : PulseL2}
theorem hasFDerivAt_roundTripOp (h1 : HasFDerivAt P₁ U₁ ψ₀) (h2 : HasFDerivAt P₂ U₂ (P₁ ψ₀))
  (h3 : HasFDerivAt P₃ U₃ (P₂ (P₁ ψ₀))) (h4 : HasFDerivAt P₄ U₄ (P₃ (P₂ (P₁ ψ₀)))) (h5 :
  HasFDerivAt P₅ U₅ (P₄ (P₃ (P₂ (P₁ ψ₀))))) (h6 : HasFDerivAt P₆ U₆ (P₅ (P₄ (P₃ (P₂ (P₁ ψ₀)))))) :
  HasFDerivAt (roundTripOp P₁ P₂ P₃ P₄ P₅ P₆) (monodromyOp U₁ U₂ U₃ U₄ U₅ U₆) ψ₀ := by
  rw [roundTripOp_def, monodromyOp_def]; exact h6.comp ψ₀ (h5.comp ψ₀ (h4.comp ψ₀ (h3.comp ψ₀
    (h2.comp ψ₀ h1))))
theorem hasDerivAt_roundTripOp_comp {γ : ℝ → PulseL2} {u : PulseL2}
    (h1 : HasDerivAt (fun t : ℝ ↦ P₁ (γ t)) (U₁ u) 0)
    (h2 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₁ (γ 0) → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P₂ (σ t)) (U₂ w) 0)
    (h3 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₂ (P₁ (γ 0)) → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P₃ (σ t)) (U₃ w) 0)
    (h4 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₃ (P₂ (P₁ (γ 0))) → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P₄ (σ t)) (U₄ w) 0)
    (h5 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₄ (P₃ (P₂ (P₁ (γ 0)))) → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P₅ (σ t)) (U₅ w) 0)
    (h6 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₅ (P₄ (P₃ (P₂ (P₁ (γ 0))))) →
      HasDerivAt σ w 0 → HasDerivAt (fun t : ℝ ↦ P₆ (σ t)) (U₆ w) 0) :
    HasDerivAt (fun t : ℝ ↦ roundTripOp P₁ P₂ P₃ P₄ P₅ P₆ (γ t))
      (monodromyOp U₁ U₂ U₃ U₄ U₅ U₆ u) 0 := by
  rw [roundTripOp_def, monodromyOp_def]
  exact h6 _ _ rfl (h5 _ _ rfl (h4 _ _ rfl (h3 _ _ rfl (h2 _ _ rfl h1))))
theorem hasDerivAt_roundTripOp {u : PulseL2}
    (h1 : HasDerivAt (fun ε : ℝ ↦ P₁ (ψ₀ + ε • u)) (U₁ u) 0)
    (h2 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₁ ψ₀ → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P₂ (σ t)) (U₂ w) 0)
    (h3 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₂ (P₁ ψ₀) → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P₃ (σ t)) (U₃ w) 0)
    (h4 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₃ (P₂ (P₁ ψ₀)) → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P₄ (σ t)) (U₄ w) 0)
    (h5 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₄ (P₃ (P₂ (P₁ ψ₀))) → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P₅ (σ t)) (U₅ w) 0)
    (h6 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = P₅ (P₄ (P₃ (P₂ (P₁ ψ₀)))) →
      HasDerivAt σ w 0 → HasDerivAt (fun t : ℝ ↦ P₆ (σ t)) (U₆ w) 0) :
    HasDerivAt (fun ε : ℝ ↦ roundTripOp P₁ P₂ P₃ P₄ P₅ P₆ (ψ₀ + ε • u))
      (monodromyOp U₁ U₂ U₃ U₄ U₅ U₆ u) 0 := by
  refine hasDerivAt_roundTripOp_comp h1 ?_ ?_ ?_ ?_ ?_
  · intro σ w hσ; exact h2 σ w (by simpa using hσ)
  · intro σ w hσ; exact h3 σ w (by simpa using hσ)
  · intro σ w hσ; exact h4 σ w (by simpa using hσ)
  · intro σ w hσ; exact h5 σ w (by simpa using hσ)
  · intro σ w hσ; exact h6 σ w (by simpa using hσ)
theorem hasDerivAt_roundTripOp_kim_comp {ℓ₀ P_sat β_DCF ℓ_OC : ℝ} (hP : 0 < P_sat)
    {P_smf1 P_fa P_smf2 : PulseL2 → PulseL2} {U_smf1 U_fa U_smf2 : PulseL2 →L[ℝ] PulseL2}
    {γ : ℝ → PulseL2} {u : PulseL2} (hγ : HasDerivAt γ u 0)
    (h2 : ∀ (σ : ℝ → PulseL2) (w : PulseL2), σ 0 = saturableAbsorber ℓ₀ P_sat (γ 0) →
      HasDerivAt σ w 0 → HasDerivAt (fun t : ℝ ↦ P_smf1 (σ t)) (U_smf1 w) 0)
    (h3 : ∀ (σ : ℝ → PulseL2) (w : PulseL2),
      σ 0 = P_smf1 (saturableAbsorber ℓ₀ P_sat (γ 0)) → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P_fa (σ t)) (U_fa w) 0)
    (h4 : ∀ (σ : ℝ → PulseL2) (w : PulseL2),
      σ 0 = P_fa (P_smf1 (saturableAbsorber ℓ₀ P_sat (γ 0))) → HasDerivAt σ w 0 →
      HasDerivAt (fun t : ℝ ↦ P_smf2 (σ t)) (U_smf2 w) 0) :
    HasDerivAt (fun t : ℝ ↦ roundTripOp (saturableAbsorber ℓ₀ P_sat) P_smf1 P_fa P_smf2
        (dispersionCompensator β_DCF) (outputCoupler ℓ_OC) (γ t))
      (monodromyOp (linearizedSA ℓ₀ P_sat (γ 0)) U_smf1 U_fa U_smf2
        (dispersionCompensator β_DCF) (outputCoupler ℓ_OC) u) 0 :=
  hasDerivAt_roundTripOp_comp (hasDerivAt_saturableAbsorber_comp hP hγ) h2 h3 h4
    (fun _ _ _ hσ ↦ (dispersionCompensator β_DCF).hasFDerivAt.comp_hasDerivAt 0 hσ)
    (fun _ _ _ hσ ↦ (outputCoupler ℓ_OC).hasFDerivAt.comp_hasDerivAt 0 hσ)
end RoundTripDeriv
end Papers.arxiv_2508_02735
