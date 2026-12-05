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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-! # Nonlinear Fourier Split-Step Method for the Fiber Amplifier and NLSE
Operator-splitting accuracy, Richardson extrapolation, Kerr propagator, and HME linear-filtering /
dispersion propagator (`arXiv:2508.02735v1`):
- **Source correspondence**: Proposition 5.1 (eqs. (5.1)–(5.20): Magnus splitting, symmetric
  exponential splitting, Lie–Trotter obstruction, half-step Taylor expansions, Richardson
  extrapolation), Proposition 5.2 (`\ref{prop:KerrTerm}`, eqs. (5.21)–(5.24)), and
  Proposition 5.3 (eqs. (5.25)–(5.32), symmetric Strang step).
- **Source discrepancies**: None. -/
public section
noncomputable section
namespace Papers.arxiv_2508_02735
open MeasureTheory Filter Topology ContinuousLinearMap Set intervalIntegral
open scoped ENNReal NNReal InnerProductSpace BesselPotentialSpace Interval

private abbrev lieCLM {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) : E →L[𝕜] F :=
  e.toLinearIsometry.toContinuousLinearMap
private theorem real_smul_eq_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (r : ℝ) (x : E) : r • x = (r : ℂ) • x := by
  rw [← smul_one_smul ℂ r, Complex.real_smul, mul_one]
/-- Composite unitary equivalence between real pulses and scalar angular-Fourier spectra. -/
def pulseToFourier : PulseL2 ≃ₗᵢ[ℝ] ScalarPulseL2 :=
  { toFun := fun ψ ↦ angularFourierₗᵢ ℂ (scalarToVecPulse.symm ψ)
    invFun := fun φ ↦ scalarToVecPulse ((angularFourierₗᵢ ℂ).symm φ)
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
    map_add' := fun _ _ ↦ by simp, norm_map' := fun _ ↦ by simp
    map_smul' := fun r _ ↦ by
      rw [RingHom.id_apply, map_smul, real_smul_eq_ofReal r, map_smul, ← real_smul_eq_ofReal] }
theorem pulseToFourier_def : (pulseToFourier : PulseL2 → ScalarPulseL2) = fun ψ ↦
    angularFourierₗᵢ ℂ (scalarToVecPulse.symm ψ) := funext fun _ ↦ rfl
@[simp] theorem pulseToFourier_apply (ψ : PulseL2) :
    pulseToFourier ψ = angularFourierₗᵢ ℂ (scalarToVecPulse.symm ψ) := by rfl
@[simp] theorem pulseToFourier_symm_apply (φ : ScalarPulseL2) :
    pulseToFourier.symm φ = scalarToVecPulse ((angularFourierₗᵢ ℂ).symm φ) := by rfl
private theorem pulseToFourier_real_smul (r : ℝ) (ψ : PulseL2) : pulseToFourier (r • ψ) =
    (r : ℂ) • pulseToFourier ψ := by rw [pulseToFourier.map_smul, real_smul_eq_ofReal]
/-! ### 1. Section 5.1 (Proposition 5.1, eqs. (5.1)–(5.20)): Splitting & Richardson -/
section OperatorSplitting
open NumericalAnalysis (stepIntegral leftHalfIntegral rightHalfIntegral richardsonExtrapolate23)
/-- Operator-norm form of first-order Magnus accuracy for `C : ℝ → PulseL2 →L[ℝ] PulseL2`. -/
theorem splitStepMagnusAccuracyOp {C : ℝ → PulseL2 →L[ℝ] PulseL2} (hC : ContDiff ℝ 1 C) (t : ℝ)
    {h₀ : ℝ} (hh₀ : 0 ≤ h₀) : ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
    ‖TauCeti.dysonSeriesLeft (fun τ ↦ C (t + τ)) h - NormedSpace.exp (stepIntegral C t h)‖ ≤
      K * |h| ^ 3 := NumericalAnalysis.exists_norm_dysonSeriesLeft_sub_exp_integral_le hC t hh₀
/-- First-order Magnus local `O(|h| ^ 3)` accuracy for `∂_s f(s) = C(s)(f(s))`. -/
theorem splitStepMagnusAccuracy {C : ℝ → PulseL2 →L[ℝ] PulseL2} (hC : ContDiff ℝ 1 C)
    {f : ℝ → PulseL2} (hf : ∀ s : ℝ, HasDerivAt f (C s (f s)) s) (t : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖f (t + h) - NormedSpace.exp (stepIntegral C t h) (f t)‖ ≤ K * |h| ^ 3 * ‖f t‖ := by
  obtain ⟨K, hK0, hK⟩ := splitStepMagnusAccuracyOp hC t hh₀; refine ⟨K, hK0, fun h hh ↦ ?_⟩
  have hs τ : HasDerivAt (fun s ↦ f (t + s)) (C (t + τ) (f (t + τ))) τ := ((hf (t + τ)).scomp τ
    (by simpa using (hasDerivAt_id τ).const_add t)).congr_deriv (one_smul _ _)
  rw [show f (t + h) = TauCeti.dysonSeriesLeft (fun τ ↦ C (t + τ)) h (f t) by
    simpa only [add_zero] using TauCeti.eq_dysonSeriesLeft_apply (by fun_prop) hs h, ← sub_apply]
  exact (le_opNorm _ (f t)).trans (mul_le_mul_of_nonneg_right (hK h hh) (norm_nonneg _))
/-- Non-autonomous symmetric three-exponential split-step `O(|h| ^ 3)` accuracy on `PulseL2`. -/
theorem splitStepSymmetricAccuracy {A_op B_op : ℝ → PulseL2 →L[ℝ] PulseL2}
    (hA : ContDiff ℝ 2 A_op) (hB : ContDiff ℝ 2 B_op) (t : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ K ≥ 0, ∀ h : ℝ, |h| ≤ h₀ → ∀ u₀ : PulseL2,
      ‖(NormedSpace.exp (rightHalfIntegral A_op t h) * NormedSpace.exp (stepIntegral B_op t h) *
        NormedSpace.exp (leftHalfIntegral A_op t h)) u₀ - TauCeti.dysonSeriesLeft (fun τ ↦ (A_op
        + B_op) (t + τ)) h u₀‖ ≤ K * |h| ^ 3 * ‖u₀‖ :=
  NumericalAnalysis.exists_norm_symmetric_integral_splitting_sub_dysonSeriesLeft_le hA hB t hh₀
/-- **Symmetric exponential vs. exact single-step exponential bound** on `PulseL2`. -/
theorem splitStepSymmetricExpAccuracy {A_op B_op : ℝ → PulseL2 →L[ℝ] PulseL2}
    (hA : ContDiff ℝ 2 A_op) (hB : Continuous B_op) (t : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ C_split ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖NormedSpace.exp (rightHalfIntegral A_op t h) * NormedSpace.exp (stepIntegral B_op t h) *
        NormedSpace.exp (leftHalfIntegral A_op t h) - NormedSpace.exp (stepIntegral (A_op + B_op)
        t h)‖ ≤ C_split * |h| ^ 3 :=
  NumericalAnalysis.exists_norm_exp_symmetric_integral_splitting_sub_le hA hB t hh₀
/-- **General noncommuting obstruction to `O(|h| ^ 3)` Lie–Trotter accuracy** on `PulseL2`. -/
theorem splitStepLieTrotterObstruction {X Y : PulseL2 →L[ℝ] PulseL2} (hcomm : X * Y ≠ Y * X) :
    ¬ ∃ C : ℝ, ∃ δ > 0, ∀ h ∈ Ioo (-δ) δ, ‖NormedSpace.exp (h • X) * NormedSpace.exp (h • Y) -
      NormedSpace.exp (h • (X + Y))‖ ≤ C * |h| ^ 3 :=
  NormedSpace.not_exists_norm_exp_mul_exp_sub_exp_add_le_cube hcomm
private theorem ofReal_norm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a b : E} {C : ℝ≥0} {C_r : ℝ} {f : F} (h : ‖a‖ + ‖b‖ ≤ C_r * ‖f‖)
    (hCr : (C : ℝ) = C_r := by rfl) : ‖a - b‖ₑ ≤ (C : ℝ≥0∞) * ‖f‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, hCr, ← ENNReal.ofReal_mul (hCr ▸
    C.2)]; exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans h)
private def projFirstRealVec : RealVec2 →L[ℝ] RealVec2 := LinearMap.toContinuousLinearMap
  { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 0, 0], map_add' := fun _ _ ↦ by ext i; fin_cases i
      <;> simp, map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
/-- First-component projection lifted to `PulseL2`. -/
def projFirstPulseOp : PulseL2 →L[ℝ] PulseL2 := projFirstRealVec.compLpL 2 volume
/-- Concrete noncommuting witness on `PulseL2 →L[ℝ] PulseL2` (`jOp` and `projFirstPulseOp`)
refuting any local `O(|h| ^ 3)` Lie–Trotter splitting bound. -/
theorem splitStepLieTrotterCounterexamplePulse : ¬ ∃ C : ℝ, ∃ δ > 0, ∀ h ∈ Ioo (-δ) δ,
    ‖NormedSpace.exp (h • jOp) * NormedSpace.exp (h • projFirstPulseOp) -
      NormedSpace.exp (h • (jOp + projFirstPulseOp))‖ ≤ C * |h| ^ 3 := by
  refine splitStepLieTrotterObstruction fun hcomm ↦ ?_; let e₀ : RealVec2 := WithLp.toLp 2 ![1, 0]
  let p₀ : PulseL2 := indicatorConstLp 2 measurableSet_Icc (by simp : volume (Icc (0 : ℝ) 1) ≠ ∞)
    e₀; have hs0 : (p₀ : ℝ → RealVec2) =ᵐ[volume] (Icc 0 1).indicator fun _ ↦ e₀ :=
    indicatorConstLp_coeFn
  have h1 : projFirstPulseOp p₀ = p₀ := Lp.ext <| by
    filter_upwards [projFirstRealVec.coeFn_compLpL (p := 2) p₀, hs0] with x hpr hs
    rw [show (projFirstPulseOp p₀) x = _ from hpr, hs]; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;>
      simp [projFirstRealVec, e₀, hx]
  have h2 : projFirstPulseOp (jOp p₀) = 0 := Lp.ext <| by
    filter_upwards [projFirstRealVec.coeFn_compLpL (p := 2) (jOp p₀), coeFn_jOp p₀, hs0,
      Lp.coeFn_zero RealVec2 2 volume] with x hpr hj hs hz
    rw [show (projFirstPulseOp (jOp p₀)) x = _ from hpr, hj, hs, hz, Pi.zero_apply]
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> [ (simp only [Set.indicator_of_mem hx]; ext i; fin_cases i
      <;> simp [projFirstRealVec, ofLp_planarJ, Matrix.mulVec, dotProduct, e₀]);
      simp [Set.indicator_of_notMem hx] ]
  have hp := congrArg (· p₀) hcomm; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    comp_apply, comp_apply, h1, h2] at hp; have hnorm : ‖jOp p₀‖ = 0 := by rw [hp, norm_zero]
  rw [norm_jOp_apply, norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, show ‖e₀‖ = 1 by
    simp [e₀, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2], show volume.real
    (Icc (0 : ℝ) 1) = 1 by simp [Measure.real, Real.volume_Icc] ] at hnorm; simp at hnorm
/-- Left half-step integral Taylor approximation on `PulseL2 →L[ℝ] PulseL2`. -/
theorem splitStepHalfIntegralLeftTaylor {A_op : ℝ → PulseL2 →L[ℝ] PulseL2} (hA : ContDiff ℝ 2
    A_op) {t h M₂ : ℝ} (hM₂ : ∀ s ∈ uIcc t (t + h), ‖deriv (deriv A_op) s‖ ≤ M₂) :
    ‖leftHalfIntegral A_op t h - (h / 2 : ℝ) • (A_op t + (h / 4 : ℝ) • deriv A_op t)‖ ≤
      (M₂ / 48) * |h| ^ 3 := NumericalAnalysis.norm_leftHalfIntegral_sub_taylor_le hA hM₂
/-- Right-minus-left half-step integral second-derivative expansion. -/
theorem splitStepHalfIntegralDiff {A_op : ℝ → PulseL2 →L[ℝ] PulseL2} (hA : ContDiff ℝ 2 A_op)
    {t h M₂ : ℝ} (hM₂ : ∀ s ∈ uIcc t (t + h), ‖deriv (deriv A_op) s‖ ≤ M₂) :
    ‖rightHalfIntegral A_op t h - leftHalfIntegral A_op t h - (h / 2 : ℝ) • ((h / 2 : ℝ) • deriv
      A_op t + (h ^ 2 / 8 : ℝ) • deriv (deriv A_op) t)‖ ≤ (11 * M₂ / 48) * |h| ^ 3 :=
  NumericalAnalysis.norm_rightHalfIntegral_sub_leftHalfIntegral_sub_secondDeriv_le hA hM₂
/-- Three-level `(h, h / 2, h / 4)` Richardson extrapolation on `PulseL2`. -/
def splitStepRichardson (Φ : ℝ → PulseL2) (h : ℝ) : PulseL2 := richardsonExtrapolate23 Φ h
theorem splitStepRichardson_def (Φ : ℝ → PulseL2) (h : ℝ) : splitStepRichardson Φ h =
    (1 / 21 : ℝ) • ((32 : ℝ) • Φ (h / 4) - (12 : ℝ) • Φ (h / 2) + Φ h) :=
  NumericalAnalysis.richardsonExtrapolate23_def Φ h
/-- Fourth-order accuracy `(5 / 56) * M * |h| ^ 4` of three-level Richardson extrapolation. -/
theorem norm_splitStepRichardson_sub_le {Φ : ℝ → PulseL2} {u₀ c₂ c₃ : PulseL2} {M h : ℝ}
    (hΦ : ∀ τ : ℝ, |τ| ≤ |h| → ‖Φ τ - (u₀ + τ ^ 2 • c₂ + τ ^ 3 • c₃)‖ ≤ M * |τ| ^ 4) :
    ‖splitStepRichardson Φ h - u₀‖ ≤ (5 / 56 : ℝ) * M * |h| ^ 4 :=
  NumericalAnalysis.norm_richardsonExtrapolate23_sub_le hΦ
end OperatorSplitting
/-! ### 2. Proposition 5.2 (`\ref{prop:KerrTerm}`, eqs. (5.21)–(5.24)): Nonlinear Kerr Solution -/
section KerrStep
private theorem norm_planarJ_apply (y : RealVec2) : ‖planarJ y‖ = ‖y‖ := by
  obtain ⟨z, rfl⟩ := complexToRealVec.surjective y; simp [planarJ_complexToRealVec]
/-- Pointwise Kerr rotation $\mathbf{R}(\gamma\|\mathbf{y}\|^2 h)\mathbf{y}$ on $\mathbb{R}^2$. -/
def kerrStepPointwise (γ h : ℝ) (y : RealVec2) : RealVec2 := planarRot (γ * ‖y‖ ^ 2 * h) y
theorem kerrStepPointwise_def (γ h : ℝ) (y : RealVec2) :
    kerrStepPointwise γ h y = planarRot (γ * ‖y‖ ^ 2 * h) y := by rfl
@[simp] theorem kerrStepPointwise_zero_step (γ : ℝ) (y : RealVec2) :
    kerrStepPointwise γ 0 y = y := by simp [kerrStepPointwise_def]
@[simp] theorem kerrStepPointwise_zero_vec (γ h : ℝ) :
    kerrStepPointwise γ h 0 = 0 := by simp [kerrStepPointwise_def]
@[simp] theorem norm_kerrStepPointwise (γ h : ℝ) (y : RealVec2) :
    ‖kerrStepPointwise γ h y‖ = ‖y‖ := (planarRot _).norm_map y
theorem kerrStepPointwise_add (γ h₁ h₂ : ℝ) (y : RealVec2) : kerrStepPointwise γ (h₁ + h₂) y =
    kerrStepPointwise γ h₁ (kerrStepPointwise γ h₂ y) := by
  rw [kerrStepPointwise_def, kerrStepPointwise_def, norm_kerrStepPointwise, kerrStepPointwise_def,
    show γ * ‖y‖ ^ 2 * (h₁ + h₂) = γ * ‖y‖ ^ 2 * h₁ + γ * ‖y‖ ^ 2 * h₂ by ring, planarRot_add]
  rfl
theorem kerrStepPointwise_planarRot (γ h θ : ℝ) (y : RealVec2) :
    kerrStepPointwise γ h (planarRot θ y) = planarRot θ (kerrStepPointwise γ h y) := by
  rw [kerrStepPointwise_def, kerrStepPointwise_def, (planarRot θ).norm_map,
    ← LinearIsometryEquiv.trans_apply, ← planarRot_add, add_comm, planarRot_add]; rfl
/-- Symplectic matrix exponential identity `exp(a I + b J) = Real.exp a • R(b)`. -/
theorem exp_realLinearMap_symplectic (a b : ℝ) : NormedSpace.exp (a • .id ℝ RealVec2 + b •
    planarJ) = Real.exp a • (planarRot b).toLinearIsometry.toContinuousLinearMap := by
  let I₂ := ContinuousLinearMap.id ℝ RealVec2; let R s := Real.cos (b * s) • I₂ + Real.sin (b *
    s) • planarJ; let F s := Real.exp (a * s) • R s
  have hF s : HasDerivAt F ((a • I₂ + b • planarJ) * F s) s := by
    have hbs : HasDerivAt (fun τ : ℝ ↦ b * τ) b s := by simpa using (hasDerivAt_id s).const_mul b
    have hR : HasDerivAt R ((b • planarJ) * R s) s := ((((Real.hasDerivAt_cos (b * s)).comp s
      hbs).smul_const I₂).add (((Real.hasDerivAt_sin (b * s)).comp s hbs).smul_const
      planarJ)).congr_deriv (ext fun v ↦ by simp [R, I₂, ContinuousLinearMap.mul_def]; module)
    have ha := (by simpa using (hasDerivAt_id s).const_mul a : HasDerivAt (fun τ : ℝ ↦ a * τ) a
      s).exp.congr_deriv (by ring : Real.exp (a * s) * a = a * Real.exp (a * s))
    refine (ha.smul hR).congr_deriv (ext fun v ↦ by
      simp [F, I₂, ContinuousLinearMap.mul_def]; module)
  have hd := TauCeti.eq_dysonSeriesLeft_mul continuous_const hF 1
  rw [show F 0 = 1 by ext v; simp [F, R, I₂], mul_one, TauCeti.dysonSeriesLeft_const, one_smul]
    at hd; change NormedSpace.exp (a • I₂ + b • planarJ) = _; rw [← hd]; refine ext fun v ↦ ?_
  change Real.exp (a * 1) • (Real.cos (b * 1) • v + Real.sin (b * 1) • planarJ v) = _
  rw [mul_one, mul_one, ← planarRot_apply_eq]; rfl
/-- Exponential formula for `kerrStepPointwise`. -/
theorem kerrStepPointwise_eq_exp (γ h : ℝ) (y : RealVec2) : kerrStepPointwise γ h y =
    NormedSpace.exp ((γ * ‖y‖ ^ 2 * h) • planarJ) y := by
  have heq := congrArg (· y) (exp_realLinearMap_symplectic 0 (γ * ‖y‖ ^ 2 * h))
  simpa [show (0 : ℝ) • ContinuousLinearMap.id ℝ RealVec2 + (γ * ‖y‖ ^ 2 * h) • planarJ =
    (γ * ‖y‖ ^ 2 * h) • planarJ from ext fun _ ↦ by simp, kerrStepPointwise_def] using heq.symm
/-- Exact ODE satisfied by `s ↦ kerrStepPointwise γ s y`. -/
theorem hasDerivAt_kerrStepPointwise (γ s : ℝ) (y : RealVec2) : HasDerivAt (fun τ : ℝ ↦
    kerrStepPointwise γ τ y) ((γ * ‖y‖ ^ 2) • planarJ (kerrStepPointwise γ s y)) s :=
  ((hasDerivAt_planarRot_apply y (γ * ‖y‖ ^ 2 * s)).scomp s (by
    simpa using (hasDerivAt_id s).const_mul (γ * ‖y‖ ^ 2))).congr_deriv rfl
/-- Integrated-generator exponential identity for `kerrStepPointwise`. -/
theorem kerrStepPointwise_eq_exp_integral (γ t h : ℝ) (y : RealVec2) : kerrStepPointwise γ h y =
    NormedSpace.exp (∫ s in t..(t + h), (γ * ‖kerrStepPointwise γ (s - t) y‖ ^ 2) • planarJ) y :=
  by rw [intervalIntegral.integral_congr fun s _ ↦ by rw [norm_kerrStepPointwise],
    intervalIntegral.integral_const, smul_smul, show t + h - t = h by ring,
    show h * (γ * ‖y‖ ^ 2) = γ * ‖y‖ ^ 2 * h by ring, kerrStepPointwise_eq_exp]
private theorem continuous_kerrStepPointwise (γ h : ℝ) : Continuous (kerrStepPointwise γ h) :=
  (by fun_prop : Continuous fun y : RealVec2 ↦ Real.cos (γ * ‖y‖ ^ 2 * h) • y + Real.sin (γ * ‖y‖
    ^ 2 * h) • planarJ y).congr fun y ↦ (planarRot_apply_eq _ y).symm
theorem memLp_kerrStep (γ h : ℝ) (ψ : PulseL2) : MemLp (fun x ↦ kerrStepPointwise γ h (ψ x)) 2
    volume := (Lp.memLp ψ).mono ((continuous_kerrStepPointwise γ h).comp_aestronglyMeasurable
  (Lp.aestronglyMeasurable ψ)) (.of_forall fun x ↦ by rw [norm_kerrStepPointwise])
/-- Nonlinear Kerr split-step operator on $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def kerrStep (γ h : ℝ) (ψ : PulseL2) : PulseL2 := (memLp_kerrStep γ h ψ).toLp (fun x ↦
  kerrStepPointwise γ h (ψ x))
theorem kerrStep_def (γ h : ℝ) (ψ : PulseL2) : kerrStep γ h ψ = (memLp_kerrStep γ h ψ).toLp
    (fun x ↦ kerrStepPointwise γ h (ψ x)) := by rfl
theorem coeFn_kerrStep (γ h : ℝ) (ψ : PulseL2) : (kerrStep γ h ψ : ℝ → RealVec2) =ᵐ[volume]
    fun x ↦ kerrStepPointwise γ h (ψ x) := (memLp_kerrStep γ h ψ).coeFn_toLp
@[simp] theorem norm_kerrStep (γ h : ℝ) (ψ : PulseL2) : ‖kerrStep γ h ψ‖ = ‖ψ‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1; exact (eLpNorm_congr_ae (coeFn_kerrStep γ h ψ)).trans
    (eLpNorm_congr_norm_ae ((continuous_kerrStepPointwise γ h).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable ψ)) (Lp.aestronglyMeasurable ψ) (.of_forall fun x ↦
    norm_kerrStepPointwise γ h (ψ x)))
@[simp] theorem pulseEnergy_kerrStep (γ h : ℝ) (ψ : PulseL2) : pulseEnergy (kerrStep γ h ψ) =
    pulseEnergy ψ := by simp [pulseEnergy_def]
@[simp] theorem kerrStep_zero (γ h : ℝ) : kerrStep γ h 0 = 0 := Lp.ext <| by
  filter_upwards [coeFn_kerrStep γ h 0, Lp.coeFn_zero RealVec2 2 volume] with x h1 h2
  rw [h1, h2, Pi.zero_apply, kerrStepPointwise_zero_vec]
@[simp] theorem kerrStep_zero_step (γ : ℝ) (ψ : PulseL2) : kerrStep γ 0 ψ = ψ := Lp.ext <| by
  filter_upwards [coeFn_kerrStep γ 0 ψ] with x hx; rw [hx, kerrStepPointwise_zero_step]
theorem kerrStep_add (γ h₁ h₂ : ℝ) (ψ : PulseL2) : kerrStep γ (h₁ + h₂) ψ = kerrStep γ h₁
    (kerrStep γ h₂ ψ) := Lp.ext <| by
  filter_upwards [coeFn_kerrStep γ (h₁ + h₂) ψ, coeFn_kerrStep γ h₁ (kerrStep γ h₂ ψ),
    coeFn_kerrStep γ h₂ ψ] with x h12 h1 h2; rw [h12, h1, h2, kerrStepPointwise_add]
theorem kerrStep_rotOp (γ h θ : ℝ) (ψ : PulseL2) : kerrStep γ h (rotOp θ ψ) = rotOp θ (kerrStep
    γ h ψ) := Lp.ext <| by
  filter_upwards [coeFn_kerrStep γ h (rotOp θ ψ), coeFn_rotOp θ ψ, coeFn_rotOp θ (kerrStep γ h ψ),
    coeFn_kerrStep γ h ψ] with x h1 h2 h3 h4; rw [h1, h2, h3, h4, kerrStepPointwise_planarRot]
theorem kerrStep_translatePulse (γ h a : ℝ) (ψ : PulseL2) : kerrStep γ h (translatePulse a ψ) =
    translatePulse a (kerrStep γ h ψ) := Lp.ext <| by
  have hqmp := (measurePreserving_add_right volume a).quasiMeasurePreserving
  filter_upwards [coeFn_kerrStep γ h (translatePulse a ψ), coeFn_translatePulse a ψ,
    coeFn_translatePulse a (kerrStep γ h ψ), hqmp.ae_eq_comp (coeFn_kerrStep γ h ψ)] with x h1 h2
    h3 h4; dsimp only [Function.comp_apply] at h4; rw [h1, h2, h3, h4]
/-- Full $L^2$ ODE satisfaction `∂_s ψ(s) = M₁(ψ₀) ψ(s)` for `kerrStep` on $H^1(\mathbb{R})$. -/
theorem hasDerivAt_kerrStep_h1 (γ s : ℝ) (ψ : H^{1}(ℝ, ℂ)) : HasDerivAt (fun τ : ℝ ↦ kerrStep γ τ
    (h1ToPulse ψ)) (kerrLinM1 γ ψ (kerrStep γ s (h1ToPulse ψ))) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Lp.tendsto_Lp_iff_tendsto_eLpNorm']; let p := h1ToPulse ψ
  let q ε x := ε⁻¹ • (kerrStepPointwise γ (s + ε) (p x) - kerrStepPointwise γ s (p x))
  let rhs x := (γ * ‖p x‖ ^ 2) • planarJ (kerrStepPointwise γ s (p x))
  rw [tendsto_congr' (.of_forall fun ε ↦ eLpNorm_congr_ae <| by
    filter_upwards [Lp.coeFn_smul ε⁻¹ (kerrStep γ (s + ε) p - kerrStep γ s p), Lp.coeFn_sub
      (kerrStep γ (s + ε) p) (kerrStep γ s p), coeFn_kerrStep γ (s + ε) p, coeFn_kerrStep γ s p,
      coeFn_kerrLinM1 γ ψ (kerrStep γ s p)] with x h1 h2 h3 h4 h5
    change (↑(ε⁻¹ • (kerrStep γ (s + ε) p - kerrStep γ s p)) : ℝ → RealVec2) x - _ = q ε x - rhs x
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, h5, h4])]
  set M := |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2; refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto
    ENNReal.ofNat_ne_top (.of_forall fun ε ↦ (((continuous_kerrStepPointwise γ
    (s + ε)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable p)).sub
    ((continuous_kerrStepPointwise γ s).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable p))).const_smul ε⁻¹) (Lp.memLp p) (C := ⟨2 * M, by positivity⟩) ?_
    (.of_forall fun x ↦ by simpa [hasDerivAt_iff_tendsto_slope_zero, q, rhs] using
      hasDerivAt_kerrStepPointwise γ s (p x))
  filter_upwards [self_mem_nhdsWithin] with ε hε; filter_upwards [norm_h1ToPulse_ae_le ψ] with
    x hx; refine ofReal_norm_sub_le (C_r := 2 * M) ?_
  have hr τ : ‖(γ * ‖p x‖ ^ 2) • planarJ (kerrStepPointwise γ τ (p x))‖ ≤ M * ‖p x‖ := by
    rw [norm_smul, norm_planarJ_apply, norm_kerrStepPointwise, Real.norm_eq_abs, abs_mul, abs_sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      (abs_nonneg _)) le_rfl (norm_nonneg _) (by positivity)
  have hmvt := (norm_integral_le_of_norm_le_const fun τ _ ↦ hr τ).trans_eq (by simp : (M * ‖p x‖)
    * |s + ε - s| = M * ‖p x‖ * |ε|)
  rw [integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hasDerivAt_kerrStepPointwise γ τ (p x)) (((by
    fun_prop : Continuous fun τ : ℝ ↦ (γ * ‖p x‖ ^ 2) • planarJ (Real.cos (γ * ‖p x‖ ^ 2 * τ) •
      p x + Real.sin (γ * ‖p x‖ ^ 2 * τ) • planarJ (p x))).congr fun τ ↦ by
      rw [← planarRot_apply_eq, kerrStepPointwise_def]).intervalIntegrable s (s + ε))] at hmvt
  have hq : ‖q ε x‖ ≤ M * ‖p x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_inv]; exact
    (mul_le_mul_of_nonneg_left hmvt (by positivity)).trans_eq (by field_simp [abs_ne_zero.mpr hε])
  linarith [hr s]
end KerrStep
/-! ### 3. Proposition 5.3 (eqs. (5.25)–(5.32)) & Strang Step (eq. (5.19)) -/
section HMELinearStep
/-- Angular-frequency symbol $\exp(G a(\omega) + i \tau b(\omega))$ for `hmeLinearStep`. -/
def hmeLinearStepSymbol (G τ Ω_g β ω : ℝ) : ℂ := Complex.exp (((G * filterSymbolA Ω_g ω : ℝ) :
  ℂ) + Complex.I * (τ * dispSymbolB β ω))
theorem hmeLinearStepSymbol_def (G τ Ω_g β ω : ℝ) : hmeLinearStepSymbol G τ Ω_g β ω = Complex.exp
    (((G * filterSymbolA Ω_g ω : ℝ) : ℂ) + Complex.I * (τ * dispSymbolB β ω)) := by rfl
theorem norm_hmeLinearStepSymbol (G τ Ω_g β ω : ℝ) : ‖hmeLinearStepSymbol G τ Ω_g β ω‖ =
    Real.exp (G * filterSymbolA Ω_g ω) := by rw [hmeLinearStepSymbol_def, Complex.norm_exp]; simp
theorem norm_hmeLinearStepSymbol_le {G : ℝ} (hG : 0 ≤ G) (τ Ω_g β ω : ℝ) : ‖hmeLinearStepSymbol G
    τ Ω_g β ω‖ ≤ Real.exp (G / 2) := by
  by_cases hΩ : Ω_g = 0
  · subst hΩ; simp only [norm_hmeLinearStepSymbol, filterSymbolA_zero, mul_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [norm_hmeLinearStepSymbol, filterSymbolA_def hΩ]
    exact Real.exp_le_exp.mpr <| by nlinarith [mul_nonneg hG (by positivity : 0 ≤ ω ^ 2 / Ω_g ^ 2)]
private theorem hmeSymbol_exp_meas (G τ Ω_g β : ℝ) : AEStronglyMeasurable (hmeLinearStepSymbol G τ
    Ω_g β) volume := by
  by_cases hΩ : Ω_g = 0
  · subst hΩ
    exact Continuous.aestronglyMeasurable <| (by fun_prop : Continuous fun ω : ℝ ↦
      Complex.exp (Complex.I * (τ * (1 / 2 * β * ω ^ 2)))).congr fun ω ↦ by
        simp [hmeLinearStepSymbol_def, dispSymbolB_def]
  · exact Continuous.aestronglyMeasurable <| (by fun_prop : Continuous fun ω : ℝ ↦
      Complex.exp (((G * (1 / 2 * (1 - ω ^ 2 / Ω_g ^ 2)) : ℝ) : ℂ) + Complex.I * (τ * (1 / 2 * β *
      ω ^ 2)))).congr fun ω ↦ by
        rw [hmeLinearStepSymbol_def, filterSymbolA_def hΩ, dispSymbolB_def]; push_cast; rfl
theorem memLp_hmeLinearStepSymbol {G : ℝ} (hG : 0 ≤ G) (τ Ω_g β : ℝ) : MemLp
    (hmeLinearStepSymbol G τ Ω_g β) ∞ volume := memLp_top_of_bound (hmeSymbol_exp_meas G τ Ω_g β)
  (Real.exp (G / 2)) (.of_forall (norm_hmeLinearStepSymbol_le hG τ Ω_g β))
/-- $L^\infty$ symbol wrapper for `hmeLinearStepSymbol`. -/
def hmeLinearStepLpSymbol {G : ℝ} (hG : 0 ≤ G) (τ Ω_g β : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_hmeLinearStepSymbol hG τ Ω_g β).toLp (hmeLinearStepSymbol G τ Ω_g β)
private theorem coeFn_hmeLinearStepLpSymbol {G : ℝ} (hG : 0 ≤ G) (τ Ω_g β : ℝ) :
    (hmeLinearStepLpSymbol hG τ Ω_g β : ℝ → ℂ) =ᵐ[volume] hmeLinearStepSymbol G τ Ω_g β :=
  MemLp.coeFn_toLp _
/-- Exact linear dispersion/filtering propagator $\exp(\tau\mathcal{L} + G\mathcal{K})$ on
$L^2(\mathbb{R}, \mathbb{R}^2)$ (guarded on `0 ≤ G`). -/
def hmeLinearStep (G τ Ω_g β : ℝ) : PulseL2 →L[ℝ] PulseL2 := if hG : 0 ≤ G then
  lieCLM scalarToVecPulse ∘L (angularMultiplierCLM ℂ (hmeLinearStepLpSymbol hG τ Ω_g
    β)).restrictScalars ℝ ∘L lieCLM scalarToVecPulse.symm else 0
theorem hmeLinearStep_def (G τ Ω_g β : ℝ) : hmeLinearStep G τ Ω_g β = if hG : 0 ≤ G then
    scalarToVecPulse.toLinearIsometry.toContinuousLinearMap ∘L (angularMultiplierCLM ℂ
      (hmeLinearStepLpSymbol hG τ Ω_g β)).restrictScalars ℝ ∘L
      scalarToVecPulse.symm.toLinearIsometry.toContinuousLinearMap else 0 := by rfl
theorem angularFourier_hmeLinearStep {G : ℝ} (hG : 0 ≤ G) (τ Ω_g β : ℝ) (ψ : PulseL2) :
    (pulseToFourier (hmeLinearStep G τ Ω_g β ψ) : ℝ → ℂ) =ᵐ[volume] fun ω : ℝ ↦
      hmeLinearStepSymbol G τ Ω_g β ω * (pulseToFourier ψ) ω := by
  simp only [hmeLinearStep_def, hG, ↓reduceDIte, comp_apply, pulseToFourier_apply]
  change (angularFourierₗᵢ ℂ (scalarToVecPulse.symm (scalarToVecPulse (angularMultiplierCLM ℂ
    (hmeLinearStepLpSymbol hG τ Ω_g β) (scalarToVecPulse.symm ψ)))) : ℝ → ℂ) =ᵐ[volume] _
  rw [scalarToVecPulse.symm_apply_apply, angularFourier_angularMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hmeLinearStepLpSymbol hG τ Ω_g β) (angularFourierₗᵢ ℂ
    (scalarToVecPulse.symm ψ)), coeFn_hmeLinearStepLpSymbol hG τ Ω_g β] with ω h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]
theorem norm_hmeLinearStep_apply_le {G : ℝ} (hG : 0 ≤ G) (τ Ω_g β : ℝ) (ψ : PulseL2) :
    ‖hmeLinearStep G τ Ω_g β ψ‖ ≤ Real.exp (G / 2) * ‖ψ‖ := by
  rw [← pulseToFourier.norm_map (hmeLinearStep G τ Ω_g β ψ), ← pulseToFourier.norm_map ψ,
    ← Real.norm_of_nonneg (Real.exp_nonneg (G / 2)), ← norm_smul, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
    ?_)
  filter_upwards [angularFourier_hmeLinearStep hG τ Ω_g β ψ, Lp.coeFn_smul (Real.exp (G / 2))
    (pulseToFourier ψ)] with ω h1 h2; rw [h1, h2, Pi.smul_apply, norm_mul, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (norm_hmeLinearStepSymbol_le hG τ Ω_g β ω) (norm_nonneg _)
theorem norm_hmeLinearStep_le {G : ℝ} (hG : 0 ≤ G) (τ Ω_g β : ℝ) : ‖hmeLinearStep G τ Ω_g β‖ ≤
    Real.exp (G / 2) := opNorm_le_bound _ (by positivity) (norm_hmeLinearStep_apply_le hG τ Ω_g β)
@[simp] theorem hmeLinearStep_zero_step (Ω_g β : ℝ) : hmeLinearStep 0 0 Ω_g β = .id ℝ PulseL2 :=
  ext fun ψ ↦ pulseToFourier.injective <| Lp.ext <| by
    filter_upwards [angularFourier_hmeLinearStep le_rfl 0 Ω_g β ψ] with ω hω
    rw [hω, id_apply, hmeLinearStepSymbol_def]; simp
theorem hmeLinearStep_zero_gain (τ Ω_g β : ℝ) : hmeLinearStep 0 τ Ω_g β = dispersionCompensator
    (τ * β) := ext fun ψ ↦ by
  obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; rw [dispersionCompensator_scalarToVecPulse]
  refine pulseToFourier.injective <| Lp.ext ?_; filter_upwards [angularFourier_hmeLinearStep
    le_rfl τ Ω_g β (scalarToVecPulse φ), coeFn_dcfSymbol (τ * β), Lp.coeFn_lpSMul (r := 2)
    (dcfSymbol (τ * β)) (angularFourierₗᵢ ℂ φ)] with ω h1 h2 h3; simp only [pulseToFourier_apply,
    scalarToVecPulse.symm_apply_apply, scalarDCF_def, angularFourier_angularMultiplierCLM] at h1 ⊢
  rw [h1, h3, Pi.smul_apply', h2, smul_eq_mul, hmeLinearStepSymbol_def, dispSymbolB_def]
  congr 2; push_cast; ring
theorem hmeLinearStep_add {G₁ G₂ : ℝ} (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (τ₁ τ₂ Ω_g β : ℝ) :
    hmeLinearStep G₁ τ₁ Ω_g β ∘L hmeLinearStep G₂ τ₂ Ω_g β = hmeLinearStep (G₁ + G₂) (τ₁ + τ₂)
      Ω_g β := ext fun ψ ↦ pulseToFourier.injective <| Lp.ext <| by
  filter_upwards [angularFourier_hmeLinearStep hG₁ τ₁ Ω_g β (hmeLinearStep G₂ τ₂ Ω_g β ψ),
    angularFourier_hmeLinearStep hG₂ τ₂ Ω_g β ψ, angularFourier_hmeLinearStep (add_nonneg hG₁ hG₂)
    (τ₁ + τ₂) Ω_g β ψ] with ω h1 h2 h3; rw [comp_apply, h1, h2, h3, hmeLinearStepSymbol_def,
    hmeLinearStepSymbol_def, hmeLinearStepSymbol_def, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring
theorem hmeLinearStep_rotOp (G τ Ω_g β θ : ℝ) (ψ : PulseL2) : hmeLinearStep G τ Ω_g β
    (rotOp θ ψ) = rotOp θ (hmeLinearStep G τ Ω_g β ψ) := by
  by_cases hG : 0 ≤ G <;> [obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; skip] <;>
    simp [hmeLinearStep_def, hG, rotOp_scalarToVecPulse, map_smul]
theorem hmeLinearStep_translatePulse (G τ Ω_g β a : ℝ) (ψ : PulseL2) : hmeLinearStep G τ Ω_g β
    (translatePulse a ψ) = translatePulse a (hmeLinearStep G τ Ω_g β ψ) := by
  by_cases hG : 0 ≤ G <;> [obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; skip] <;> simp
    [hmeLinearStep_def, hG, translatePulse_scalarToVecPulse, angularMultiplierCLM_translateLp]
private theorem inner_pulse_eq_fourier (ψ₁ ψ₂ : PulseL2) : ⟪ψ₁, ψ₂⟫_ℝ = (⟪pulseToFourier ψ₁,
    pulseToFourier ψ₂⟫_ℂ).re := by
  conv_lhs => rw [← pulseToFourier.symm_apply_apply ψ₁, ← pulseToFourier.symm_apply_apply ψ₂]
  simp only [pulseToFourier_symm_apply, inner_scalarToVecPulse,
    (angularFourierₗᵢ ℂ).symm.inner_map_map]
@[simp] theorem adjoint_hmeLinearStep (G τ Ω_g β : ℝ) : (hmeLinearStep G τ Ω_g β).adjoint =
    hmeLinearStep G (-τ) Ω_g β := by
  by_cases hG : 0 ≤ G; swap; · simp [hmeLinearStep_def, hG]
  symm; rw [eq_adjoint_iff]; intro ψ₁ ψ₂; rw [inner_pulse_eq_fourier, inner_pulse_eq_fourier,
    L2.inner_def, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner _ _), ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner _ _)]; refine integral_congr_ae ?_
  filter_upwards [angularFourier_hmeLinearStep hG (-τ) Ω_g β ψ₁, angularFourier_hmeLinearStep hG
    τ Ω_g β ψ₂] with ω h1 h2; rw [h1, h2]; simp only [Complex.reCLM_apply, RCLike.inner_apply,
    map_mul, show starRingEnd ℂ (hmeLinearStepSymbol G (-τ) Ω_g β ω) = hmeLinearStepSymbol G τ
      Ω_g β ω by
        rw [hmeLinearStepSymbol_def, hmeLinearStepSymbol_def, ← Complex.exp_conj]
        congr 1; simp [Complex.conj_ofReal, Complex.conj_I] ]
  congr 1; ring
/-! #### ComplexPulseVecL2 Frequency-Domain Identities & Energy Derivative `g₂` -/
private def eModeCLM (c : ℂ) : ℂ →L[ℂ] ComplexVec2 := LinearMap.toContinuousLinearMap
  { toFun := fun z ↦ WithLp.toLp 2 ![(1 / 2 : ℂ) * z, c * z]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
private abbrev ePlusCLM := eModeCLM (-Complex.I / 2)
private abbrev eMinusCLM := eModeCLM (Complex.I / 2)
private abbrev conjScalarCLM := (↑Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure ℝ)
private abbrev negConj (g : ScalarPulseL2) : ScalarPulseL2 :=
  Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) (conjScalarCLM g)
private theorem qmp_neg : QuasiMeasurePreserving (fun ω : ℝ ↦ (-1 : ℝ) • ω) volume volume :=
  Measure.quasiMeasurePreserving_smul volume (by norm_num)
private theorem realVec_complex_eq_ePlus_eMinus (z : ℂ) : realVecToComplexVec (complexToRealVec z)
    = ePlusCLM z + eMinusCLM (star z) := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [eModeCLM, complexToRealVec_def] <;> ring)
private theorem complexPlanarJ_ePlus (z : ℂ) : complexPlanarJ (ePlusCLM z) = Complex.I •
    ePlusCLM z := by ext i; fin_cases i <;> (apply Complex.ext <;> simp [eModeCLM] <;> ring)
private theorem complexPlanarJ_eMinus (z : ℂ) : complexPlanarJ (eMinusCLM z) = (-Complex.I) •
    eMinusCLM z := by ext i; fin_cases i <;> (apply Complex.ext <;> simp [eModeCLM])
private theorem angularFourier_conjScalar_eq (φ : ScalarPulseL2) : angularFourierₗᵢ ℂ
    (conjScalarCLM φ) = negConj (angularFourierₗᵢ ℂ φ) := by
  refine DenseRange.induction_on (p := fun g ↦ angularFourierₗᵢ ℂ (conjScalarCLM g) = negConj
    (angularFourierₗᵢ ℂ g)) (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    ENNReal.ofNat_ne_top) φ (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
  let cj := Complex.conjCLE.toContinuousLinearMap; let fm := f.memLp 2 volume
  let fL := fm.toLp f; have hcf2 : MemLp (fun x : ℝ ↦ cj (f x)) 2 volume := cj.comp_memLp' fm
  simp only [SchwartzMap.toLpCLM_apply, show f.toLp 2 volume = fL from Lp.ext ((f.coeFn_toLp 2
    volume).trans fm.coeFn_toLp.symm), angularFourierₗᵢ_def]
  rw [show conjScalarCLM fL = hcf2.toLp (fun x ↦ cj (f x)) from Lp.ext <| by
    filter_upwards [cj.coeFn_compLpL fL, fm.coeFn_toLp, hcf2.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3] ]; apply Lp.ext; let Pf := Lp.bochnerPlancherelEquiv ℝ ℂ fL
  filter_upwards [(cj.integrable_comp f.integrable).coeFn_bochnerPlancherelEquiv_toLp hcf2,
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (conjScalarCLM Pf), qmp_neg.ae_eq_comp
    (cj.coeFn_compLpL Pf), qmp_neg.ae_eq_comp (f.integrable.coeFn_bochnerPlancherelEquiv_toLp fm)]
    with ω h1 h2 h3 h4; dsimp only [Function.comp_apply, negConj] at h2 h3 h4 ⊢
  rw [h1, h2, Module.finrank_self, abs_neg, abs_one, Real.one_rpow, one_smul, h3, h4]
  change _ = cj (bochnerFourier f ((-1 : ℝ) • ω)); simp only [bochnerFourier_def,
    RCLike.inner_apply, conj_trivial, Complex.real_smul]; let e x : ℂ := Complex.exp (-↑((-1 : ℝ)
    • ω * x) * Complex.I); let c₀ : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2)
  have hint : Integrable (fun x : ℝ ↦ e x • f x) volume := f.integrable.norm.mono' (((by
    fun_prop : Continuous e).aestronglyMeasurable).smul f.integrable.aestronglyMeasurable)
    (.of_forall fun x ↦ by dsimp only [e]; rw [norm_smul, show -↑((-1 : ℝ) • ω * x) * Complex.I =
      ((-((-1 : ℝ) • ω * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul])
  have hcj_mul : cj (↑c₀ * ∫ x : ℝ, Complex.exp (-↑((-1 : ℝ) • ω * x) * Complex.I) • f x) =
      ↑c₀ * cj (∫ x : ℝ, e x • f x) := by
    change (starRingEnd ℂ) (↑c₀ * _) = _; rw [map_mul, Complex.conj_ofReal]; rfl
  rw [hcj_mul, ← cj.integral_comp_comm hint]; congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_); change Complex.exp (-↑(ω * x) * Complex.I) •
    (starRingEnd ℂ) (f x) = (starRingEnd ℂ) (e x • f x); dsimp only [e]; rw [smul_eq_mul,
    smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, map_neg,
    Complex.conj_ofReal, neg_smul, one_smul]; congr 2; push_cast; ring
private abbrev aFour (φ : ScalarPulseL2) : ScalarPulseL2 := angularFourierₗᵢ ℂ φ
private abbrev afV (u : PulseL2) : ComplexPulseVecL2 :=
  angularFourierₗᵢ ComplexVec2 (embedRealPulse u)
private theorem angularFourier_embedReal_decomp (φ : ScalarPulseL2) : (afV (scalarToVecPulse φ) :
    ℝ → ComplexVec2) =ᵐ[volume] fun ω : ℝ ↦ ePlusCLM (aFour φ ω) + eMinusCLM (star (aFour φ
    (-ω))) := by
  have hembed : embedRealPulse (scalarToVecPulse φ) = ePlusCLM.compLpL 2 volume φ +
      eMinusCLM.compLpL 2 volume (conjScalarCLM φ) := Lp.ext <| by
    filter_upwards [coeFn_embedRealPulse (scalarToVecPulse φ), coeFn_scalarToVecPulse φ,
      Lp.coeFn_add (ePlusCLM.compLpL 2 volume φ) (eMinusCLM.compLpL 2 volume (conjScalarCLM φ)),
      ePlusCLM.coeFn_compLpL φ, eMinusCLM.coeFn_compLpL (conjScalarCLM φ), (↑Complex.conjCLE : ℂ
      →L[ℝ] ℂ).coeFn_compLpL φ] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.add_apply, h4, h5, h6, realVec_complex_eq_ePlus_eMinus]; rfl
  rw [afV, hembed, map_add, angularFourier_compLpL, angularFourier_compLpL,
    angularFourier_conjScalar_eq]; set g := aFour φ; filter_upwards [Lp.coeFn_add
    (ePlusCLM.compLpL 2 volume g) (eMinusCLM.compLpL 2 volume (negConj g)),
    ePlusCLM.coeFn_compLpL g, eMinusCLM.coeFn_compLpL (negConj g),
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (conjScalarCLM g), qmp_neg.ae_eq_comp
    ((↑Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL g)] with ω ha hp hm hd hc; dsimp only
    [Function.comp_apply, negConj] at hd hc ⊢; rw [ha, Pi.add_apply, hp, hm, hd, hc, neg_smul,
    one_smul]; simp [Module.finrank_self]
private theorem inner_embedRealPulse_eq (u v : PulseL2) : ⟪embedRealPulse u, embedRealPulse v⟫_ℂ
    = (⟪u, v⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_; filter_upwards [coeFn_embedRealPulse u, coeFn_embedRealPulse v]
    with x h1 h2; rw [h1, h2, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]; simp
/-- Angular Fourier transform of `embedRealPulse (filterOpK Ω ψ)` in `ComplexPulseVecL2`. -/
theorem angularFourier_embedRealPulse_filterOpK {Ω : ℝ} (hΩ : Ω ≠ 0) (ψ : H^{2}(ℝ, ℂ)) :
    (angularFourierₗᵢ ComplexVec2 (embedRealPulse (filterOpK Ω ψ)) : ℝ → ComplexVec2) =ᵐ[volume]
      fun ω : ℝ ↦ (filterSymbolA Ω ω : ℂ) •
        (angularFourierₗᵢ ComplexVec2 (embedRealPulse (h2ToPulse ψ))) ω := by
  rw [← scalarToVecPulse.apply_symm_apply (filterOpK Ω ψ), h2ToPulse_def]
  filter_upwards [angularFourier_embedReal_decomp (scalarToVecPulse.symm (filterOpK Ω ψ)),
    angularFourier_embedReal_decomp (h2ToScalar ψ), angularFourier_filterOpK hΩ ψ,
    qmp_neg.ae_eq_comp (angularFourier_filterOpK hΩ ψ)] with ω h1 h2 hf hfn
  dsimp only [Function.comp_apply, afV] at h1 h2 hfn
  rw [neg_smul, one_smul] at hfn
  rw [h1, h2, hf, hfn, star_smul, RCLike.star_def, Complex.conj_ofReal, filterSymbolA_def hΩ ω,
    filterSymbolA_def hΩ (-ω), neg_sq, ePlusCLM.map_smul, eMinusCLM.map_smul, smul_add]
/-- Angular Fourier transform of `embedRealPulse (dispOpL β ψ)` in `ComplexPulseVecL2`. -/
theorem angularFourier_embedRealPulse_dispOpL (β : ℝ) (ψ : H^{2}(ℝ, ℂ)) : (angularFourierₗᵢ
    ComplexVec2 (embedRealPulse (dispOpL β ψ)) : ℝ → ComplexVec2) =ᵐ[volume] fun ω : ℝ ↦
    (dispSymbolB β ω : ℂ) • complexPlanarJ ((angularFourierₗᵢ ComplexVec2 (embedRealPulse
    (h2ToPulse ψ))) ω) := by
  rw [← scalarToVecPulse.apply_symm_apply (dispOpL β ψ), h2ToPulse_def]; filter_upwards
    [angularFourier_embedReal_decomp (scalarToVecPulse.symm (dispOpL β ψ)),
    angularFourier_embedReal_decomp (h2ToScalar ψ), angularFourier_dispOpL β ψ,
    qmp_neg.ae_eq_comp (angularFourier_dispOpL β ψ)] with ω h1 h2 hl hln; dsimp only
    [Function.comp_apply, afV] at h1 h2 hln; rw [neg_smul, one_smul] at hln; rw [h1, h2, hl, hln,
    map_add, complexPlanarJ_ePlus, complexPlanarJ_eMinus, smul_add, smul_smul, smul_smul,
    star_smul, star_mul', RCLike.star_def, Complex.conj_I, Complex.conj_ofReal, dispSymbolB_def β
    ω, dispSymbolB_def β (-ω), neg_sq, ePlusCLM.map_smul, eMinusCLM.map_smul]
  congr 1 <;> congr 1 <;> ring
/-- Frequency-domain inner product $\langle \mathcal{K}\boldsymbol{\psi}, \mathbf{u}\rangle$ in
`ScalarPulseL2`. -/
theorem inner_filterOpK_eq_freq_integral {Ω : ℝ} (hΩ : Ω ≠ 0) (ψ u : H^{2}(ℝ, ℂ)) :
    ⟪filterOpK Ω ψ, h2ToPulse u⟫_ℝ = ∫ ω : ℝ, filterSymbolA Ω ω *
      (⟪(angularFourierₗᵢ ℂ (h2ToScalar ψ)) ω, (angularFourierₗᵢ ℂ (h2ToScalar u)) ω⟫_ℂ).re := by
  rw [← scalarToVecPulse.apply_symm_apply (filterOpK Ω ψ), h2ToPulse_def, inner_scalarToVecPulse,
    ← (angularFourierₗᵢ ℂ).inner_map_map, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]; refine integral_congr_ae ?_
  filter_upwards [angularFourier_filterOpK hΩ ψ] with ω hω
  rw [hω, Complex.reCLM_apply, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]; ring
/-- Frequency-domain formula $\langle \mathcal{K}\boldsymbol{\psi}, \mathbf{u}\rangle$ in
`ComplexPulseVecL2`. -/
theorem inner_filterOpK_eq_complexVec_freq {Ω : ℝ} (hΩ : Ω ≠ 0) (ψ : H^{2}(ℝ, ℂ)) (u : PulseL2) :
    (⟪filterOpK Ω ψ, u⟫_ℝ : ℂ) = ∫ ω : ℝ, (filterSymbolA Ω ω : ℂ) * ⟪(angularFourierₗᵢ ComplexVec2
      (embedRealPulse (h2ToPulse ψ))) ω, (angularFourierₗᵢ ComplexVec2 (embedRealPulse u)) ω⟫_ℂ :=
  by rw [← inner_embedRealPulse_eq, ← (angularFourierₗᵢ ComplexVec2).inner_map_map, L2.inner_def]
     refine integral_congr_ae ?_; filter_upwards [angularFourier_embedRealPulse_filterOpK hΩ ψ]
       with ω hω; rw [hω, inner_smul_left, Complex.conj_ofReal]
/-- Frequency-domain energy-filtering integral. -/
theorem inner_filterOpK_self_eq_complexVec_freq {Ω : ℝ} (hΩ : Ω ≠ 0) (ψ : H^{2}(ℝ, ℂ)) :
    ⟪h2ToPulse ψ, filterOpK Ω ψ⟫_ℝ = ∫ ω : ℝ, filterSymbolA Ω ω *
      ‖(angularFourierₗᵢ ComplexVec2 (embedRealPulse (h2ToPulse ψ))) ω‖ ^ 2 := by
  rw [real_inner_comm]; have hre := congrArg Complex.re (inner_filterOpK_eq_complexVec_freq hΩ ψ
    (h2ToPulse ψ)); rw [Complex.ofReal_re, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm ((L2.integrable_inner (angularFourierₗᵢ ComplexVec2
      (embedRealPulse (filterOpK Ω ψ))) (angularFourierₗᵢ ComplexVec2 (embedRealPulse (h2ToPulse
      ψ)))).congr ((angularFourier_embedRealPulse_filterOpK hΩ ψ).mono fun ω hω ↦ by dsimp only; rw
      [hω, inner_smul_left, Complex.conj_ofReal]))] at hre
  exact hre.trans (integral_congr_ae (.of_forall fun ω ↦ by
    simp [Complex.reCLM_apply, ← Complex.ofReal_pow]))
theorem inner_filterOpK_self_eq_scalarFreq {Ω : ℝ} (hΩ : Ω ≠ 0) (ψ : H^{2}(ℝ, ℂ)) :
    ⟪h2ToPulse ψ, filterOpK Ω ψ⟫_ℝ =
      ∫ ω : ℝ, filterSymbolA Ω ω * ‖(angularFourierₗᵢ ℂ (h2ToScalar ψ)) ω‖ ^ 2 := by
  rw [real_inner_comm, inner_filterOpK_eq_freq_integral hΩ]
  refine integral_congr_ae (.of_forall fun ω ↦ by simp [← Complex.ofReal_pow])
/-- Time derivative of saturable gain $g_2(\boldsymbol{\psi}) := g'(\boldsymbol{\psi})$ along the
linear-filtering/dispersion step. -/
def gainDeriv (g₀ E_sat Ω_g β : ℝ) (ψ : H^{2}(ℝ, ℂ)) : ℝ :=
  let g := saturableGain g₀ E_sat (h2ToPulse ψ)
  let ψhat := angularFourierₗᵢ ComplexVec2 (embedRealPulse (h2ToPulse ψ))
  (-2 * g₀ / (E_sat * (1 + pulseEnergy (h2ToPulse ψ) / E_sat) ^ 2)) *
    ∫ ω : ℝ, (⟪ψhat ω, (dispSymbolB β ω : ℂ) • complexPlanarJ (ψhat ω) +
      (g * filterSymbolA Ω_g ω : ℂ) • ψhat ω⟫_ℂ).re
theorem gainDeriv_eq_inner {g₀ E_sat Ω_g β : ℝ} (hΩ : Ω_g ≠ 0) (ψ : H^{2}(ℝ, ℂ)) :
    gainDeriv g₀ E_sat Ω_g β ψ =
      (-2 * g₀ / (E_sat * (1 + pulseEnergy (h2ToPulse ψ) / E_sat) ^ 2)) *
        (saturableGain g₀ E_sat (h2ToPulse ψ) * ⟪h2ToPulse ψ, filterOpK Ω_g ψ⟫_ℝ) := by
  dsimp only [gainDeriv]; set g := saturableGain g₀ E_sat (h2ToPulse ψ); congr 1
  rw [show g * ⟪h2ToPulse ψ, filterOpK Ω_g ψ⟫_ℝ = (⟪embedRealPulse (h2ToPulse ψ), embedRealPulse
      (dispOpL β ψ + g • filterOpK Ω_g ψ)⟫_ℂ).re by rw [← zero_add (g * _), ← inner_dispOpL_self β
      ψ, ← real_inner_smul_right, ← inner_add_right, inner_embedRealPulse_eq, Complex.ofReal_re],
    ← (angularFourierₗᵢ ComplexVec2).inner_map_map, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]; refine integral_congr_ae ?_
  let fL := afV (dispOpL β ψ); let fK := afV (filterOpK Ω_g ψ); filter_upwards [Lp.coeFn_add fL
    ((g : ℂ) • fK), Lp.coeFn_smul (g : ℂ) fK, angularFourier_embedRealPulse_dispOpL β ψ,
    angularFourier_embedRealPulse_filterOpK hΩ ψ] with ω ha hsm hL hK
  rw [Complex.reCLM_apply, show angularFourierₗᵢ ComplexVec2 (embedRealPulse (dispOpL β ψ + g •
    filterOpK Ω_g ψ)) = fL + (g : ℂ) • fK by dsimp only [fL, fK]; rw [embedRealPulse.map_add,
    embedRealPulse.map_smul, real_smul_eq_ofReal g, map_add, map_smul, ← real_smul_eq_ofReal], ha,
    Pi.add_apply, hsm, Pi.smul_apply, hL, hK, smul_smul, ← Complex.ofReal_mul]
theorem gainDeriv_eq_inner_gain_form {g₀ E_sat Ω_g β : ℝ} (hg₀ : g₀ ≠ 0) (hE : 0 < E_sat)
    (hΩ : Ω_g ≠ 0) (ψ : H^{2}(ℝ, ℂ)) : gainDeriv g₀ E_sat Ω_g β ψ =
      (-2 * (saturableGain g₀ E_sat (h2ToPulse ψ)) ^ 2 / (g₀ * E_sat)) *
        (saturableGain g₀ E_sat (h2ToPulse ψ) * ⟪h2ToPulse ψ, filterOpK Ω_g ψ⟫_ℝ) := by
  have h1 : 1 + pulseEnergy (h2ToPulse ψ) / E_sat ≠ 0 := by
    have := pulseEnergy_nonneg (h2ToPulse ψ); positivity
  rw [gainDeriv_eq_inner hΩ, saturableGain_def]; congr 1
  field_simp [hg₀, hE.ne', h1]
theorem gainDeriv_eq_scalarFreq {g₀ E_sat Ω_g β : ℝ} (hΩ : Ω_g ≠ 0) (ψ : H^{2}(ℝ, ℂ)) :
    gainDeriv g₀ E_sat Ω_g β ψ =
      (-2 * g₀ / (E_sat * (1 + pulseEnergy (h2ToPulse ψ) / E_sat) ^ 2)) *
        (saturableGain g₀ E_sat (h2ToPulse ψ) *
          ∫ ω : ℝ, filterSymbolA Ω_g ω * ‖(angularFourierₗᵢ ℂ (h2ToScalar ψ)) ω‖ ^ 2) := by
  rw [gainDeriv_eq_inner hΩ, inner_filterOpK_self_eq_scalarFreq hΩ]
/-- Exact time derivative `d/ds g(ψ(s)) = gainDeriv` along the linear HME step ODE. -/
theorem hasDerivAt_saturableGain_hme {g₀ E_sat Ω_g β s₀ : ℝ} (hE : 0 < E_sat) (hΩ : Ω_g ≠ 0)
    {ψ_path : ℝ → H^{2}(ℝ, ℂ)} (hode : HasDerivAt (fun s : ℝ ↦ h2ToPulse (ψ_path s))
      (saturableGain g₀ E_sat (h2ToPulse (ψ_path s₀)) • filterOpK Ω_g (ψ_path s₀) +
        dispOpL β (ψ_path s₀)) s₀) :
    HasDerivAt (fun s : ℝ ↦ saturableGain g₀ E_sat (h2ToPulse (ψ_path s)))
      (gainDeriv g₀ E_sat Ω_g β (ψ_path s₀)) s₀ :=
  ((hasFDerivAt_saturableGain (g₀ := g₀) hE (h2ToPulse (ψ_path s₀))).comp_hasDerivAt s₀
    hode).congr_deriv (by
      rw [saturableGainFDerivCLM_apply, inner_add_right, inner_dispOpL_self, add_zero,
        real_inner_smul_right, gainDeriv_eq_inner hΩ])
/-- Two-term Taylor approximation `(h / 2)(g + (h / 4) g₂)` for half-step gain. -/
def gainStepApprox (g₀ E_sat Ω_g β : ℝ) (ψ : H^{2}(ℝ, ℂ)) (h : ℝ) : ℝ := (h / 2) * (saturableGain
  g₀ E_sat (h2ToPulse ψ) + (h / 4) * gainDeriv g₀ E_sat Ω_g β ψ)
theorem gainStepApprox_def (g₀ E_sat Ω_g β : ℝ) (ψ : H^{2}(ℝ, ℂ)) (h : ℝ) : gainStepApprox g₀
    E_sat Ω_g β ψ h = (h / 2) * (saturableGain g₀ E_sat (h2ToPulse ψ) + (h / 4) * gainDeriv g₀
      E_sat Ω_g β ψ) := by rfl
/-- Third-order accuracy `(M₂ / 48) * |h| ^ 3` of `gainStepApprox`. -/
theorem norm_leftHalfIntegral_saturableGain_sub_gainStepApprox_le {g₀ E_sat Ω_g β t h M₂ : ℝ}
    (hE : 0 < E_sat) (hΩ : Ω_g ≠ 0) {ψ_path : ℝ → H^{2}(ℝ, ℂ)}
    (hC2 : ContDiff ℝ 2 (fun s ↦ saturableGain g₀ E_sat (h2ToPulse (ψ_path s))))
    (hode : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ h2ToPulse (ψ_path τ))
      (saturableGain g₀ E_sat (h2ToPulse (ψ_path s)) • filterOpK Ω_g (ψ_path s) +
        dispOpL β (ψ_path s)) s)
    (hM₂ : ∀ s ∈ uIcc t (t + h),
      ‖deriv (deriv (fun τ ↦ saturableGain g₀ E_sat (h2ToPulse (ψ_path τ)))) s‖ ≤ M₂) :
    |NumericalAnalysis.leftHalfIntegral (fun s ↦ saturableGain g₀ E_sat (h2ToPulse (ψ_path s)))
      t h - gainStepApprox g₀ E_sat Ω_g β (ψ_path t) h| ≤ (M₂ / 48) * |h| ^ 3 := by
  have h1 := NumericalAnalysis.norm_leftHalfIntegral_sub_taylor_le hC2 hM₂
  rwa [Real.norm_eq_abs, smul_eq_mul, smul_eq_mul,
    (hasDerivAt_saturableGain_hme hE hΩ (hode t)).deriv] at h1
private abbrev hmeSym := hmeLinearStepSymbol
private theorem abs_filterSymbolA_le (Ω_g ω : ℝ) : |filterSymbolA Ω_g ω| ≤ (1 / 2 + (Ω_g ^ 2)⁻¹ /
    2) * (1 + ω ^ 2) := by
  by_cases hΩ : Ω_g = 0
  · subst hΩ; simp only [filterSymbolA_zero, abs_zero]; positivity
  · rw [filterSymbolA_def hΩ, abs_mul, abs_of_nonneg (by norm_num), div_eq_mul_inv (ω ^ 2)]
    have := (abs_sub (1 : ℝ) (ω ^ 2 * (Ω_g ^ 2)⁻¹)).trans_eq (by
      rw [abs_one, abs_of_nonneg (by positivity)])
    nlinarith [sq_nonneg ω, inv_nonneg.mpr (sq_nonneg Ω_g)]
private theorem abs_dispSymbolB_le (β ω : ℝ) : |dispSymbolB β ω| ≤ (|β| / 2) * (1 + ω ^ 2) := by
  rw [dispSymbolB_def, show 1 / 2 * β * ω ^ 2 = (β / 2) * ω ^ 2 by ring, abs_mul, abs_sq, abs_div,
    abs_two]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
/-- Continuity of `s ↦ hmeLinearStep (G_fun s) (τ_fun s) Ω_g β u` at `s₀`. -/
theorem continuousAt_hmeLinearStep {G_fun τ_fun : ℝ → ℝ} {s₀ Ω_g β : ℝ}
    (hGc : ContinuousAt G_fun s₀) (hτc : ContinuousAt τ_fun s₀)
    (hGnonneg : ∀ᶠ s in 𝓝 s₀, 0 ≤ G_fun s) (u : PulseL2) :
    ContinuousAt (fun s ↦ hmeLinearStep (G_fun s) (τ_fun s) Ω_g β u) s₀ := by
  rw [ContinuousAt, pulseToFourier.isometry.tendsto_nhds_iff, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  let uhat := pulseToFourier u; let hG0 := hGnonneg.self_of_nhds; dsimp only [Function.comp_apply]
  rw [tendsto_congr' (hGnonneg.mono fun s hs ↦ eLpNorm_congr_ae ((angularFourier_hmeLinearStep hs
    (τ_fun s) Ω_g β u).sub (angularFourier_hmeLinearStep hG0 (τ_fun s₀) Ω_g β u)))]
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top (.of_forall fun s ↦
    (hmeSymbol_exp_meas (G_fun s) (τ_fun s) Ω_g β).mul (Lp.aestronglyMeasurable uhat))
    (Lp.memLp uhat) (C := ⟨2 * Real.exp ((G_fun s₀ + 1) / 2), by positivity⟩) ?_ (.of_forall
    fun ω ↦ (((Complex.continuous_ofReal.continuousAt.comp (hGc.mul_const _)).add
      (continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt.comp hτc).mul_const
      _))).cexp.mul_const (uhat ω)).tendsto)
  filter_upwards [hGnonneg, (hGc.eventually (gt_mem_nhds (lt_add_one (G_fun s₀)))).mono fun _ h ↦
    h.le] with s hs hsb; refine .of_forall fun ω ↦ ofReal_norm_sub_le (C_r := 2 * Real.exp
    ((G_fun s₀ + 1) / 2)) ?_; have hb (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ G_fun s₀ + 1) (τ : ℝ) :
    ‖hmeSym g τ Ω_g β ω‖ ≤ Real.exp ((G_fun s₀ + 1) / 2) := (norm_hmeLinearStepSymbol_le hg0 τ
      Ω_g β ω).trans (Real.exp_le_exp.mpr (by linarith))
  rw [norm_mul, norm_mul]; nlinarith [hb _ hs hsb (τ_fun s), hb _ hG0 (by linarith) (τ_fun s₀),
    norm_nonneg (uhat ω)]
private theorem norm_cexp_sub_le {w₁ w₂ : ℂ} {M : ℝ} (hre : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * w₂.re +
    t * w₁.re ≤ M) : ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ Real.exp M * ‖w₁ - w₂‖ := by
  let f (t : ℝ) := Complex.exp (w₂ + (t : ℂ) * (w₁ - w₂)); rw [← show f 1 - f 0 = Complex.exp w₁ -
    Complex.exp w₂ by simp [f], ← integral_eq_sub_of_hasDerivAt (fun t _ ↦ by simpa [mul_comm, f]
    using (((hasDerivAt_id t).ofReal_comp.mul_const (w₁ - w₂)).const_add w₂).cexp) ((by fun_prop :
    Continuous fun t : ℝ ↦ (w₁ - w₂) * f t).intervalIntegrable 0 1)]
  refine (norm_integral_le_of_norm_le_const (C := ‖w₁ - w₂‖ * Real.exp M) fun t ht ↦ ?_).trans_eq
    (by simp [mul_comm]); rw [uIoc_of_le zero_le_one] at ht; rw [norm_mul, Complex.norm_exp,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, show w₂.re + t * (w₁.re - w₂.re) = (1 - t) * w₂.re + t * w₁.re by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hre t ⟨ht.1.le, ht.2⟩)) (norm_nonneg _)
private theorem hme_pt_dom {G_fun τ_fun : ℝ → ℝ} {g_val τ_val s₀ Ω_g β ε ω : ℝ}
    (hG0 : 0 ≤ G_fun s₀) (hGε : 0 ≤ G_fun (s₀ + ε)) (hGεb : G_fun (s₀ + ε) ≤ G_fun s₀ + 1)
    (hε : ε ≠ 0) (hGd : |G_fun (s₀ + ε) - G_fun s₀| ≤ (|g_val| + 1) * |ε|)
    (hτd : |τ_fun (s₀ + ε) - τ_fun s₀| ≤ (|τ_val| + 1) * |ε|) :
    let z s := ((G_fun s * filterSymbolA Ω_g ω : ℝ) : ℂ) + Complex.I * (τ_fun s * dispSymbolB β ω)
    let K₀ := (|g_val| + 1) * (1 / 2 + (Ω_g ^ 2)⁻¹ / 2) + (|τ_val| + 1) * (|β| / 2)
    ‖(ε : ℂ)⁻¹ * (Complex.exp (z (s₀ + ε)) - Complex.exp (z s₀))‖ + ‖hmeSym (G_fun s₀) (τ_fun s₀)
      Ω_g β ω * (((g_val * filterSymbolA Ω_g ω : ℝ) : ℂ) + Complex.I * (τ_val * dispSymbolB β
      ω))‖ ≤ (Real.exp ((G_fun s₀ + 1) / 2) + Real.exp (G_fun s₀ / 2)) * K₀ * (1 + ω ^ 2) := by
  intro z K₀; have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hlin a b (ha : |a| ≤ |g_val| + 1) (hb : |b| ≤ |τ_val| + 1) : ‖((a * filterSymbolA Ω_g ω :
      ℝ) : ℂ) + Complex.I * ((b * dispSymbolB β ω : ℝ) : ℂ)‖ ≤ K₀ * (1 + ω ^ 2) :=
    (norm_add_le _ _).trans <| by
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
      exact (add_le_add (mul_le_mul ha (abs_filterSymbolA_le Ω_g ω) (abs_nonneg _) (by
        positivity)) (mul_le_mul hb (abs_dispSymbolB_le β ω) (abs_nonneg _) (by
        positivity))).trans_eq (by dsimp only [K₀]; ring)
  have hdz : ‖z (s₀ + ε) - z s₀‖ ≤ K₀ * (1 + ω ^ 2) * |ε| := by
    rw [show z (s₀ + ε) - z s₀ = (ε : ℂ) * (((ε⁻¹ * (G_fun (s₀ + ε) - G_fun s₀) * filterSymbolA
      Ω_g ω : ℝ) : ℂ) + Complex.I * ((ε⁻¹ * (τ_fun (s₀ + ε) - τ_fun s₀) * dispSymbolB β ω : ℝ) :
      ℂ)) by simp only [z]; push_cast; field_simp [hεc]; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hlin _ _ ?_ ?_) (abs_nonneg _)).trans_eq (by ring) <;>
      { rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hε)]; linarith }
  have ht1 : ‖(ε : ℂ)⁻¹ * (Complex.exp (z (s₀ + ε)) - Complex.exp (z s₀))‖ ≤ Real.exp ((G_fun s₀ +
      1) / 2) * (K₀ * (1 + ω ^ 2)) := by
    have hce : ‖Complex.exp (z (s₀ + ε)) - Complex.exp (z s₀)‖ ≤ Real.exp ((G_fun s₀ + 1) / 2) *
        (K₀ * (1 + ω ^ 2) * |ε|) := by
      refine (norm_cexp_sub_le fun t ht ↦ ?_).trans (mul_le_mul_of_nonneg_left hdz (by
        positivity))
      have ha : filterSymbolA Ω_g ω ≤ 1 / 2 := by
        by_cases hΩ : Ω_g = 0
        · subst hΩ; simp only [filterSymbolA_zero]; norm_num
        · rw [filterSymbolA_def hΩ]; linarith [show 0 ≤ ω ^ 2 / Ω_g ^ 2 by positivity]
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.mul_im]
      rw [show (1 - t) * (G_fun s₀ * filterSymbolA Ω_g ω) + t * (G_fun (s₀ + ε) *
        filterSymbolA Ω_g ω) = ((1 - t) * G_fun s₀ + t * G_fun (s₀ + ε)) * filterSymbolA Ω_g ω by
        ring]
      exact (mul_le_mul_of_nonneg_left ha (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hG0)
        (mul_nonneg ht.1 hGε))).trans (by nlinarith [ht.1, ht.2])
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hce (by positivity)).trans_eq (by
      field_simp [abs_ne_zero.mpr hε])
  have ht2 : ‖hmeSym (G_fun s₀) (τ_fun s₀) Ω_g β ω * (((g_val * filterSymbolA Ω_g ω : ℝ) : ℂ) +
      Complex.I * (τ_val * dispSymbolB β ω))‖ ≤ Real.exp (G_fun s₀ / 2) * (K₀ * (1 + ω ^ 2)) := by
    rw [norm_mul, ← Complex.ofReal_mul τ_val]; exact mul_le_mul (norm_hmeLinearStepSymbol_le hG0
      (τ_fun s₀) Ω_g β ω) (hlin g_val τ_val (by linarith [abs_nonneg g_val]) (by
      linarith [abs_nonneg τ_val])) (norm_nonneg _) (by positivity)
  linarith
/-- Exact parameter-differentiation formula for `hmeLinearStep` on
$H^2(\mathbb{R}, \mathbb{C})$. -/
theorem hasDerivAt_hmeLinearStep_h2 {G_fun τ_fun : ℝ → ℝ} {g_val τ_val s₀ Ω_g β : ℝ}
    (hΩ : Ω_g ≠ 0) (hG : HasDerivAt G_fun g_val s₀) (hτ : HasDerivAt τ_fun τ_val s₀)
    (hGnonneg : ∀ᶠ s in 𝓝 s₀, 0 ≤ G_fun s) (ψ : H^{2}(ℝ, ℂ)) :
    HasDerivAt (fun s ↦ hmeLinearStep (G_fun s) (τ_fun s) Ω_g β (h2ToPulse ψ))
      (hmeLinearStep (G_fun s₀) (τ_fun s₀) Ω_g β (g_val • filterOpK Ω_g ψ +
        τ_val • dispOpL β ψ)) s₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, pulseToFourier.isometry.tendsto_nhds_iff,
    Lp.tendsto_Lp_iff_tendsto_eLpNorm']; dsimp only [Function.comp_apply]
  let S s := hmeLinearStep (G_fun s) (τ_fun s) Ω_g β; let ψhat := aFour (h2ToScalar ψ)
  let d2hat := aFour (h2SecondDerivScalar ψ); let z s ω := ((G_fun s * filterSymbolA Ω_g ω : ℝ) :
    ℂ) + Complex.I * (τ_fun s * dispSymbolB β ω); let q (ε ω : ℝ) : ℂ := (ε : ℂ)⁻¹ * (Complex.exp
    (z (s₀ + ε) ω) - Complex.exp (z s₀ ω)) * ψhat ω; let rhs ω := hmeSym (G_fun s₀) (τ_fun s₀) Ω_g
    β ω * (((g_val * filterSymbolA Ω_g ω : ℝ) : ℂ) + Complex.I * (τ_val * dispSymbolB β ω)) *
    ψhat ω; have hG0 : 0 ≤ G_fun s₀ := hGnonneg.self_of_nhds
  have hshift : Tendsto (fun ε : ℝ ↦ s₀ + ε) (𝓝[≠] (0 : ℝ)) (𝓝 s₀) := ((continuousAt_const.add
    continuousAt_id : ContinuousAt (fun ε : ℝ ↦ s₀ + ε) 0).tendsto.mono_left
    nhdsWithin_le_nhds).trans_eq (by simp)
  rw [tendsto_congr' ((hshift.eventually hGnonneg).mono fun ε hGε ↦ eLpNorm_congr_ae <| by
    let fK := pulseToFourier (filterOpK Ω_g ψ); let fL := pulseToFourier (dispOpL β ψ)
    filter_upwards [Lp.coeFn_smul (ε⁻¹ : ℂ) (pulseToFourier (S (s₀ + ε) (h2ToPulse ψ)) -
      pulseToFourier (S s₀ (h2ToPulse ψ))), Lp.coeFn_sub (pulseToFourier (S (s₀ + ε) (h2ToPulse
      ψ))) (pulseToFourier (S s₀ (h2ToPulse ψ))), angularFourier_hmeLinearStep hGε (τ_fun (s₀ +
      ε)) Ω_g β (h2ToPulse ψ), angularFourier_hmeLinearStep hG0 (τ_fun s₀) Ω_g β (h2ToPulse ψ),
      angularFourier_hmeLinearStep hG0 (τ_fun s₀) Ω_g β (g_val • filterOpK Ω_g ψ + τ_val • dispOpL
      β ψ), Lp.coeFn_add ((g_val : ℂ) • fK) ((τ_val : ℂ) • fL), Lp.coeFn_smul (g_val : ℂ) fK,
      Lp.coeFn_smul (τ_val : ℂ) fL, angularFourier_filterOpK hΩ ψ, angularFourier_dispOpL β ψ]
      with ω h1 h2 h3 h4 h0 ha hs1 hs2 hK hL
    have hqω : (pulseToFourier (ε⁻¹ • (S (s₀ + ε) (h2ToPulse ψ) - S s₀ (h2ToPulse ψ)))) ω =
        q ε ω := by
      rw [pulseToFourier_real_smul, map_sub, Complex.ofReal_inv, h1, Pi.smul_apply, h2,
        Pi.sub_apply, h3, h4, show pulseToFourier (h2ToPulse ψ) = ψhat by
          simp [pulseToFourier_apply, h2ToPulse_def, ψhat, aFour], smul_eq_mul]
      simp only [q, z, hmeLinearStepSymbol_def]; ring
    have hrω : (pulseToFourier (S s₀ (g_val • filterOpK Ω_g ψ + τ_val • dispOpL β ψ))) ω = rhs ω
        := by
      rw [h0, show pulseToFourier (g_val • filterOpK Ω_g ψ + τ_val • dispOpL β ψ) = (g_val : ℂ) •
        fK + (τ_val : ℂ) • fL by rw [pulseToFourier.map_add, pulseToFourier_real_smul,
        pulseToFourier_real_smul], ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply]
      dsimp only [fK, fL]; rw [pulseToFourier_apply, pulseToFourier_apply, hK, hL]
      simp only [smul_eq_mul, rhs, ψhat, aFour]; push_cast; ring
    change (pulseToFourier (ε⁻¹ • _)) ω - (pulseToFourier (S s₀ _)) ω = _; rw [hqω, hrω])]
  have hsl {F : ℝ → ℝ} {v : ℝ} (hF : HasDerivAt F v s₀) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |F (s₀ + ε) - F
      s₀| ≤ (|v| + 1) * |ε| := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_zero.mp hF).norm.eventually (gt_mem_nhds
      (lt_add_one ‖v‖)), self_mem_nhdsWithin] with ε hlt hε; rw [norm_smul, Real.norm_eq_abs,
      abs_inv, Real.norm_eq_abs] at hlt
    rw [show |F (s₀ + ε) - F s₀| = |ε| * (|ε|⁻¹ * |F (s₀ + ε) - F s₀|) by
      field_simp [abs_ne_zero.mpr hε], mul_comm (|v| + 1)]
    exact mul_le_mul_of_nonneg_left hlt.le (abs_nonneg ε)
  set K₀ := (|g_val| + 1) * (1 / 2 + (Ω_g ^ 2)⁻¹ / 2) + (|τ_val| + 1) * (|β| / 2)
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top (.of_forall fun ε : ℝ ↦
    (((hmeSymbol_exp_meas (G_fun (s₀ + ε)) (τ_fun (s₀ + ε)) Ω_g β).sub (hmeSymbol_exp_meas
      (G_fun s₀) (τ_fun s₀) Ω_g β)).const_mul _).mul (Lp.aestronglyMeasurable ψhat))
    (Lp.memLp (ψhat - d2hat)) (C := ⟨(Real.exp ((G_fun s₀ + 1) / 2) + Real.exp (G_fun s₀ / 2))
      * K₀, by positivity⟩) ?_ (.of_forall fun ω ↦ by
      have hz : HasDerivAt (fun s ↦ z s ω) (((g_val * filterSymbolA Ω_g ω : ℝ) : ℂ) +
          Complex.I * (τ_val * dispSymbolB β ω)) s₀ := ((hG.mul_const _).ofReal_comp).add (by
        simpa only [Complex.ofReal_mul] using
          ((hτ.mul_const (dispSymbolB β ω)).ofReal_comp).const_mul Complex.I)
      refine (hz.cexp.tendsto_slope_zero.mul_const (ψhat ω)).congr fun ε ↦ ?_
      simp only [q, Complex.real_smul, Complex.ofReal_inv, mul_assoc])
  filter_upwards [self_mem_nhdsWithin, hshift.eventually hGnonneg, hshift.eventually
    (hG.continuousAt.eventually (gt_mem_nhds (lt_add_one (G_fun s₀)))), hsl hG, hsl hτ] with
    ε hε hGε hGεb hGd hτd
  filter_upwards [Lp.coeFn_sub ψhat d2hat, angularFourier_h2SecondDerivScalar ψ] with ω hsub hd2
  refine ofReal_norm_sub_le (C_r := (Real.exp ((G_fun s₀ + 1) / 2) + Real.exp (G_fun s₀ / 2)) *
    K₀) ?_
  have hdom := mul_le_mul_of_nonneg_right (hme_pt_dom (G_fun := G_fun) (τ_fun := τ_fun)
    (g_val := g_val) (τ_val := τ_val) (s₀ := s₀) (Ω_g := Ω_g) (β := β) (ε := ε) (ω := ω)
    hG0 hGε hGεb.le hε hGd hτd) (norm_nonneg (ψhat ω))
  have hd : ψhat ω - d2hat ω = ((1 + ω ^ 2 : ℝ) : ℂ) * ψhat ω := by
    dsimp only [d2hat, ψhat, aFour] at hd2 ⊢; rw [hd2, smul_eq_mul]; push_cast; ring
  rw [hsub, Pi.sub_apply, hd, norm_mul ((1 + ω ^ 2 : ℝ) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc ‖q ε ω‖ + ‖rhs ω‖
      = (‖(ε : ℂ)⁻¹ * (Complex.exp (z (s₀ + ε) ω) - Complex.exp (z s₀ ω))‖ + ‖hmeSym (G_fun s₀)
          (τ_fun s₀) Ω_g β ω * (((g_val * filterSymbolA Ω_g ω : ℝ) : ℂ) + Complex.I * (τ_val *
          dispSymbolB β ω))‖) * ‖ψhat ω‖ := by simp only [q, rhs, norm_mul]; ring
    _ ≤ _ := hdom.trans_eq (by ring)
/-- Symmetric nonlinear Strang split step. -/
def strangStep (G₁ G₂ γ h Ω_g β : ℝ) (ψ : PulseL2) : PulseL2 :=
  hmeLinearStep G₂ (h / 2) Ω_g β (kerrStep γ h (hmeLinearStep G₁ (h / 2) Ω_g β ψ))
theorem strangStep_def (G₁ G₂ γ h Ω_g β : ℝ) (ψ : PulseL2) : strangStep G₁ G₂ γ h Ω_g β ψ =
    hmeLinearStep G₂ (h / 2) Ω_g β (kerrStep γ h (hmeLinearStep G₁ (h / 2) Ω_g β ψ)) := by rfl
theorem strangStep_rotOp (G₁ G₂ γ h Ω_g β θ : ℝ) (ψ : PulseL2) : strangStep G₁ G₂ γ h Ω_g β
    (rotOp θ ψ) = rotOp θ (strangStep G₁ G₂ γ h Ω_g β ψ) := by
  simp only [strangStep_def, hmeLinearStep_rotOp, kerrStep_rotOp]
theorem strangStep_translatePulse (G₁ G₂ γ h Ω_g β a : ℝ) (ψ : PulseL2) : strangStep G₁ G₂ γ h
    Ω_g β (translatePulse a ψ) = translatePulse a (strangStep G₁ G₂ γ h Ω_g β ψ) := by
  simp only [strangStep_def, hmeLinearStep_translatePulse, kerrStep_translatePulse]
end HMELinearStep
end Papers.arxiv_2508_02735
