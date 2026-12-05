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

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.FrequencyEnvelope.BesselMultiplier
public import PaperLib.NumericalAnalysis.TimeIntegration.MagnusSplitting
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-! # Function Space Carriers, Symmetries, Complexification, and Angular Fourier Bridges
Formalizes the Hilbert-space carriers, real-complex pulse isometries, planar rotation and
translation groups, Hilbert complexification, unitary angular Fourier multipliers, and Sobolev
$H^1$/$H^2$ bridges (`VSSIAP23Article.tex`, `arXiv:2508.02735v1`,
`\label{sec:Model}` and `\label{sec:Linearization of the Round Trip Operator}`). -/
public section
noncomputable section
namespace Papers.arxiv_2508_02735
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Matrix BesselPotentialSpace ZeroAtInfty
private abbrev μR : Measure ℝ := volume
private abbrev lieCLM {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) : E →L[𝕜] F :=
  e.toLinearIsometry.toContinuousLinearMap
/-! ### 1. Canonical Pulse Function Spaces and Real-Complex Isometries -/
/-- Two-component real Euclidean vector space $\mathbb{R}^2$ for real-imaginary pulse vectors. -/
abbrev RealVec2 : Type := EuclideanSpace ℝ (Fin 2)
/-- Two-component complex Euclidean vector space $\mathbb{C}^2$ for complexified perturbations. -/
abbrev ComplexVec2 : Type := EuclideanSpace ℂ (Fin 2)
/-- Complex scalar pulse space $L^2(\mathbb{R}, \mathbb{C})$. -/
abbrev ScalarPulseL2 : Type := Lp ℂ 2 (volume : Measure ℝ)
/-- Real two-component pulse space $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
abbrev PulseL2 : Type := Lp RealVec2 2 (volume : Measure ℝ)
/-- Complexified two-component perturbation space $L^2(\mathbb{R}, \mathbb{C}^2)$. -/
abbrev ComplexPulseVecL2 : Type := Lp ComplexVec2 2 (volume : Measure ℝ)
/-- Real-linear isometry $\mathbb{C} \simeq \mathbb{R}^2$ via real and imaginary parts. -/
def complexToRealVec : ℂ ≃ₗᵢ[ℝ] RealVec2 :=
  { toFun := fun z ↦ WithLp.toLp 2 ![z.re, z.im], invFun := fun v ↦ ⟨v.ofLp 0, v.ofLp 1⟩
    left_inv := fun _ ↦ Complex.ext rfl rfl, right_inv := fun v ↦ by ext i; fin_cases i <;> simp
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    norm_map' := fun z ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
      simp [sq] }
theorem complexToRealVec_def (z : ℂ) : complexToRealVec z = WithLp.toLp 2 ![z.re, z.im] := by rfl
@[simp] theorem complexToRealVec_symm_apply (v : RealVec2) :
    complexToRealVec.symm v = ⟨v.ofLp 0, v.ofLp 1⟩ := by rfl
theorem inner_complexToRealVec (z w : ℂ) :
    ⟪complexToRealVec z, complexToRealVec w⟫_ℝ = (starRingEnd ℂ z * w).re := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [Complex.mul_re, mul_comm, complexToRealVec_def]
theorem inner_complexToRealVec_eq_re_inner (z w : ℂ) :
    ⟪complexToRealVec z, complexToRealVec w⟫_ℝ = (⟪z, w⟫_ℂ).re := by
  rw [inner_complexToRealVec]; simp [mul_comm]
section LiftLp
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
private def liftLIToLp (L : E →ₗᵢ[ℝ] F) : Lp E 2 μR →ₗᵢ[ℝ] Lp F 2 μR :=
  { toLinearMap := (L.toContinuousLinearMap.compLpL 2 μR).toLinearMap
    norm_map' := fun f ↦ by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      exact (eLpNorm_congr_ae (L.toContinuousLinearMap.coeFn_compLpL f)).trans
        (eLpNorm_congr_norm_ae (L.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
          (Lp.aestronglyMeasurable f) (.of_forall fun x ↦ L.norm_map (f x))) }
private theorem compLpL_inv (L₁ : F →L[ℝ] E) (L₂ : E →L[ℝ] F) (h : ∀ x, L₁ (L₂ x) = x)
    (f : Lp E 2 μR) : L₁.compLpL 2 μR (L₂.compLpL 2 μR f) = f := Lp.ext <| by
  filter_upwards [L₁.coeFn_compLpL (L₂.compLpL 2 μR f), L₂.coeFn_compLpL f] with x h1 h2
  rw [h1, h2, h]
private def liftLIEToLp (e : E ≃ₗᵢ[ℝ] F) : Lp E 2 μR ≃ₗᵢ[ℝ] Lp F 2 μR :=
  LinearIsometryEquiv.ofLinearIsometry (liftLIToLp e.toLinearIsometry)
    (liftLIToLp e.symm.toLinearIsometry).toLinearMap
    (LinearMap.ext (compLpL_inv _ _ e.apply_symm_apply))
    (LinearMap.ext (compLpL_inv _ _ e.symm_apply_apply))
end LiftLp
private theorem adjoint_lie_toCLM {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    [CompleteSpace H₂] (e : H₁ ≃ₗᵢ[𝕜] H₂) : (lieCLM e).adjoint = lieCLM e.symm :=
  ((eq_adjoint_iff _ _).2 fun y x ↦ by
    change ⟪e.symm y, x⟫_𝕜 = ⟪y, e x⟫_𝕜
    rw [← e.inner_map_map (e.symm y) x, e.apply_symm_apply]).symm
/-- Real-linear isometry $L^2(\mathbb{R}, \mathbb{C}) \simeq L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def scalarToVecPulse : ScalarPulseL2 ≃ₗᵢ[ℝ] PulseL2 := liftLIEToLp complexToRealVec
theorem coeFn_scalarToVecPulse (ψ : ScalarPulseL2) :
    (scalarToVecPulse ψ : ℝ → RealVec2) =ᵐ[volume] fun x ↦ complexToRealVec (ψ x) :=
  (lieCLM complexToRealVec).coeFn_compLpL ψ
theorem coeFn_scalarToVecPulse_symm (ψ : PulseL2) :
    (scalarToVecPulse.symm ψ : ℝ → ℂ) =ᵐ[volume] fun x ↦ complexToRealVec.symm (ψ x) :=
  (lieCLM complexToRealVec.symm).coeFn_compLpL ψ
theorem norm_scalarToVecPulse (ψ : ScalarPulseL2) : ‖scalarToVecPulse ψ‖ = ‖ψ‖ :=
  scalarToVecPulse.norm_map ψ
theorem inner_scalarToVecPulse (ψ φ : ScalarPulseL2) :
    ⟪scalarToVecPulse ψ, scalarToVecPulse φ⟫_ℝ = (⟪ψ, φ⟫_ℂ).re := by
  rw [L2.inner_def, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner ψ φ)]; refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarToVecPulse ψ, coeFn_scalarToVecPulse φ] with x hψ hφ
  rw [hψ, hφ, Complex.reCLM_apply, inner_complexToRealVec_eq_re_inner]
/-! ### 2. Planar Generator `J`, Rotation Group `R(θ)`, and Fast-Time Translation -/
/-- Planar skew-symmetric operator $\mathbf{J}$ on $\mathbb{R}^2$ ($z \mapsto iz$). -/
def planarJ : RealVec2 →L[ℝ] RealVec2 :=
  lieCLM complexToRealVec ∘L (lsmul ℝ ℂ Complex.I).restrictScalars ℝ ∘L lieCLM complexToRealVec.symm
theorem planarJ_def : planarJ = complexToRealVec.toLinearIsometry.toContinuousLinearMap ∘L
    (lsmul ℝ ℂ Complex.I).restrictScalars ℝ ∘L
    complexToRealVec.symm.toLinearIsometry.toContinuousLinearMap := by rfl
@[simp] theorem planarJ_complexToRealVec (z : ℂ) :
    planarJ (complexToRealVec z) = complexToRealVec (Complex.I * z) := by simp [planarJ_def]
theorem ofLp_planarJ (v : RealVec2) : (planarJ v).ofLp = Matrix.symplecticJFinTwo *ᵥ v.ofLp := by
  ext i; fin_cases i <;> simp [planarJ_def, complexToRealVec_def, Matrix.mulVec, dotProduct]
@[simp] theorem planarJ_planarJ (v : RealVec2) : planarJ (planarJ v) = -v := by
  obtain ⟨z, rfl⟩ := complexToRealVec.surjective v; simp [← mul_assoc]
@[simp] theorem adjoint_planarJ : planarJ.adjoint = -planarJ := ((eq_adjoint_iff _ _).2 fun v w ↦ by
  obtain ⟨z, rfl⟩ := complexToRealVec.surjective v; obtain ⟨u, rfl⟩ := complexToRealVec.surjective w
  rw [neg_apply, planarJ_complexToRealVec, planarJ_complexToRealVec, ← map_neg,
    inner_complexToRealVec, inner_complexToRealVec]; simp [Complex.mul_re]; ring).symm
@[simp] theorem inner_planarJ_self (v : RealVec2) : ⟪planarJ v, v⟫_ℝ = 0 := by
  have h := adjoint_inner_left planarJ v v; rw [adjoint_planarJ] at h
  simp [real_inner_comm] at h ⊢; linarith
private def mulExpI (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  { toFun := fun z ↦ .exp (.I * θ) * z, invFun := fun z ↦ .exp (.I * (-θ : ℝ)) * z
    left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, ← Complex.exp_add]; simp
    right_inv := fun z ↦ by dsimp only; rw [← mul_assoc, ← Complex.exp_add]; simp
    map_add' := mul_add _, map_smul' := fun r z ↦ by simp [Complex.real_smul, mul_left_comm]
    norm_map' := fun z ↦ by
      change ‖Complex.exp (Complex.I * θ) * z‖ = ‖z‖
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul] }
/-- Planar rotation $\mathbf{R}(\theta)$ on $\mathbb{R}^2$ ($z \mapsto e^{i\theta}z$). -/
def planarRot (θ : ℝ) : RealVec2 ≃ₗᵢ[ℝ] RealVec2 :=
  complexToRealVec.symm.trans ((mulExpI θ).trans complexToRealVec)
@[simp] theorem planarRot_complexToRealVec (θ : ℝ) (z : ℂ) :
    planarRot θ (complexToRealVec z) = complexToRealVec (Complex.exp (Complex.I * θ) * z) := by
  simp [planarRot, mulExpI]
theorem planarRot_apply_eq (θ : ℝ) (v : RealVec2) :
    planarRot θ v = Real.cos θ • v + Real.sin θ • planarJ v := by
  obtain ⟨z, rfl⟩ := complexToRealVec.surjective v
  rw [planarRot_complexToRealVec, planarJ_complexToRealVec, ← complexToRealVec.map_smul,
    ← complexToRealVec.map_smul, ← complexToRealVec.map_add]; congr 1
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.real_smul, Complex.real_smul]; ring
theorem ofLp_planarRot (θ : ℝ) (v : RealVec2) :
    (planarRot θ v).ofLp = Matrix.rotFinTwo θ *ᵥ v.ofLp := by
  rw [planarRot_apply_eq, Matrix.rotFinTwo_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← ofLp_planarJ]; rfl
@[simp] theorem planarRot_zero : planarRot 0 = LinearIsometryEquiv.refl ℝ RealVec2 :=
  LinearIsometryEquiv.ext fun v ↦ by simp [planarRot_apply_eq]
@[simp] theorem planarRot_symm (θ : ℝ) : (planarRot θ).symm = planarRot (-θ) := by ext; rfl
theorem planarRot_add (θ₁ θ₂ : ℝ) : planarRot (θ₁ + θ₂) = (planarRot θ₂).trans (planarRot θ₁) :=
  LinearIsometryEquiv.ext fun v ↦ by
    obtain ⟨z, rfl⟩ := complexToRealVec.surjective v
    simp only [LinearIsometryEquiv.trans_apply, planarRot_complexToRealVec]; congr 1
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
@[simp] theorem adjoint_planarRot (θ : ℝ) : (planarRot
    θ).toLinearIsometry.toContinuousLinearMap.adjoint =
    (planarRot (-θ)).toLinearIsometry.toContinuousLinearMap := by
  rw [adjoint_lie_toCLM, planarRot_symm]
theorem hasDerivAt_planarRot_apply (v : RealVec2) (θ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ planarRot ε v) (planarJ (planarRot θ v)) θ := by
  rw [show (fun ε : ℝ ↦ planarRot ε v) = fun ε : ℝ ↦ Real.cos ε • v + Real.sin ε • planarJ v from
    funext fun ε ↦ planarRot_apply_eq ε v]
  refine (((Real.hasDerivAt_cos θ).smul_const v).add
    ((Real.hasDerivAt_sin θ).smul_const (planarJ v))).congr_deriv ?_
  rw [planarRot_apply_eq, map_add, map_smul, map_smul, planarJ_planarJ, smul_neg, neg_smul,
    add_comm]
theorem hasDerivAt_planarRot_apply_zero (v : RealVec2) :
    HasDerivAt (fun ε : ℝ ↦ planarRot ε v) (planarJ v) 0 := by
  simpa using hasDerivAt_planarRot_apply v 0
/-- Pointwise multiplication by $\mathbf{J}$ lifted to $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def jOp : PulseL2 →L[ℝ] PulseL2 := planarJ.compLpL 2 (volume : Measure ℝ)
theorem jOp_def : jOp = planarJ.compLpL 2 (volume : Measure ℝ) := by rfl
theorem coeFn_jOp (ψ : PulseL2) : (jOp ψ : ℝ → RealVec2) =ᵐ[volume] fun x ↦ planarJ (ψ x) :=
  planarJ.coeFn_compLpL ψ
@[simp] theorem jOp_scalarToVecPulse (φ : ScalarPulseL2) :
    jOp (scalarToVecPulse φ) = scalarToVecPulse (Complex.I • φ) := Lp.ext <| by
  filter_upwards [coeFn_jOp (scalarToVecPulse φ), coeFn_scalarToVecPulse φ,
    coeFn_scalarToVecPulse (Complex.I • φ), Lp.coeFn_smul Complex.I φ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, planarJ_complexToRealVec]
@[simp] theorem jOp_jOp (ψ : PulseL2) : jOp (jOp ψ) = -ψ := by
  obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ
  rw [jOp_scalarToVecPulse, jOp_scalarToVecPulse, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
@[simp] theorem norm_jOp_apply (ψ : PulseL2) : ‖jOp ψ‖ = ‖ψ‖ := by
  obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ; simp [jOp_scalarToVecPulse, norm_smul]
@[simp] theorem adjoint_jOp : jOp.adjoint = -jOp := ((eq_adjoint_iff _ _).2 fun ψ₁ ψ₂ ↦ by
  rw [neg_apply, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_jOp ψ₁, coeFn_jOp ψ₂, Lp.coeFn_neg (jOp ψ₁)] with x h1 h2 hneg
  rw [hneg, Pi.neg_apply, h1, h2]; have hadj := adjoint_inner_left planarJ (ψ₂ x) (ψ₁ x)
  rw [adjoint_planarJ, neg_apply] at hadj; exact hadj).symm
@[simp] theorem inner_jOp_self (ψ : PulseL2) : ⟪jOp ψ, ψ⟫_ℝ = 0 := by
  have h := adjoint_inner_left jOp ψ ψ
  rw [adjoint_jOp, neg_apply, inner_neg_left, real_inner_comm] at h; rw [real_inner_comm]; linarith
/-- Phase-rotation group $\mathbf{R}(\theta)$ lifted to $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def rotOp (θ : ℝ) : PulseL2 ≃ₗᵢ[ℝ] PulseL2 := liftLIEToLp (planarRot θ)
theorem coeFn_rotOp (θ : ℝ) (ψ : PulseL2) :
    (rotOp θ ψ : ℝ → RealVec2) =ᵐ[volume] fun x ↦ planarRot θ (ψ x) :=
  (lieCLM (planarRot θ)).coeFn_compLpL ψ
theorem rotOp_apply_eq (θ : ℝ) (ψ : PulseL2) :
    rotOp θ ψ = Real.cos θ • ψ + Real.sin θ • jOp ψ := Lp.ext <| by
  filter_upwards [coeFn_rotOp θ ψ, Lp.coeFn_add (Real.cos θ • ψ) (Real.sin θ • jOp ψ),
    Lp.coeFn_smul (Real.cos θ) ψ, Lp.coeFn_smul (Real.sin θ) (jOp ψ), coeFn_jOp ψ]
    with x hrot hadd hc hs hj
  rw [hrot, hadd, Pi.add_apply, hc, hs, Pi.smul_apply, Pi.smul_apply, hj, planarRot_apply_eq]
@[simp] theorem rotOp_scalarToVecPulse (θ : ℝ) (φ : ScalarPulseL2) :
    rotOp θ (scalarToVecPulse φ) = scalarToVecPulse (Complex.exp (Complex.I * θ) • φ) := by
  apply Lp.ext; filter_upwards [coeFn_rotOp θ (scalarToVecPulse φ), coeFn_scalarToVecPulse φ,
    coeFn_scalarToVecPulse (Complex.exp (Complex.I * θ) • φ),
    Lp.coeFn_smul (Complex.exp (Complex.I * θ)) φ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, planarRot_complexToRealVec]
@[simp] theorem rotOp_zero : rotOp 0 = LinearIsometryEquiv.refl ℝ PulseL2 :=
  LinearIsometryEquiv.ext fun ψ ↦ by simp [rotOp_apply_eq]
@[simp] theorem rotOp_symm (θ : ℝ) : (rotOp θ).symm = rotOp (-θ) := by ext; rfl
theorem rotOp_add (θ₁ θ₂ : ℝ) : rotOp (θ₁ + θ₂) = (rotOp θ₂).trans (rotOp θ₁) :=
  LinearIsometryEquiv.ext fun ψ ↦ by
    obtain ⟨φ, rfl⟩ := scalarToVecPulse.surjective ψ
    simp only [LinearIsometryEquiv.trans_apply, rotOp_scalarToVecPulse]; congr 1
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, smul_smul, mul_comm]
@[simp] theorem adjoint_rotOp (θ : ℝ) : (rotOp θ).toLinearIsometry.toContinuousLinearMap.adjoint =
    (rotOp (-θ)).toLinearIsometry.toContinuousLinearMap := by rw [adjoint_lie_toCLM, rotOp_symm]
theorem rotOp_comm_jOp (θ : ℝ) : (rotOp θ).toLinearIsometry.toContinuousLinearMap ∘L jOp =
    jOp ∘L (rotOp θ).toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun ψ ↦ by change rotOp θ (jOp ψ) = jOp (rotOp θ ψ); simp [rotOp_apply_eq]
theorem rotOp_jOp_apply (θ : ℝ) (ψ : PulseL2) : rotOp θ (jOp ψ) = jOp (rotOp θ ψ) :=
  DFunLike.congr_fun (rotOp_comm_jOp θ) ψ
theorem hasDerivAt_rotOp_apply (ψ : PulseL2) (θ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ rotOp ε ψ) (jOp (rotOp θ ψ)) θ := by
  rw [show (fun ε : ℝ ↦ rotOp ε ψ) = fun ε : ℝ ↦ Real.cos ε • ψ + Real.sin ε • jOp ψ from
    funext fun ε ↦ rotOp_apply_eq ε ψ]
  refine (((Real.hasDerivAt_cos θ).smul_const ψ).add
    ((Real.hasDerivAt_sin θ).smul_const (jOp ψ))).congr_deriv ?_
  rw [rotOp_apply_eq, map_add, map_smul, map_smul, jOp_jOp, smul_neg, neg_smul, add_comm]
theorem hasDerivAt_rotOp_apply_zero (ψ : PulseL2) :
    HasDerivAt (fun ε : ℝ ↦ rotOp ε ψ) (jOp ψ) 0 := by simpa using hasDerivAt_rotOp_apply ψ 0
/-- Fast-time shift $(\tau_a \boldsymbol{\psi})(x) = \boldsymbol{\psi}(x + a)$ on $L^2$. -/
def translatePulse (a : ℝ) : PulseL2 ≃ₗᵢ[ℝ] PulseL2 := Measure.translateLp volume 2 a
theorem translatePulse_def (a : ℝ) : translatePulse a = Measure.translateLp volume 2 a := by rfl
theorem coeFn_translatePulse (a : ℝ) (ψ : PulseL2) :
    (translatePulse a ψ : ℝ → RealVec2) =ᵐ[volume] fun x ↦ ψ (x + a) :=
  Measure.coeFn_translateLp _ _
@[simp] theorem translatePulse_zero : translatePulse 0 = LinearIsometryEquiv.refl ℝ PulseL2 :=
  LinearIsometryEquiv.ext fun ψ ↦ by simp [translatePulse_def]
@[simp] theorem translatePulse_symm (a : ℝ) : (translatePulse a).symm = translatePulse (-a) := by
  simp [translatePulse_def]
theorem translatePulse_add (a b : ℝ) :
    translatePulse (a + b) = (translatePulse b).trans (translatePulse a) :=
  Measure.translateLp_add _ _
@[simp] theorem adjoint_translatePulse (a : ℝ) : (translatePulse
    a).toLinearIsometry.toContinuousLinearMap.adjoint =
    (translatePulse (-a)).toLinearIsometry.toContinuousLinearMap := by
  rw [adjoint_lie_toCLM, translatePulse_symm]
theorem translatePulse_jOp (a : ℝ) (ψ : PulseL2) :
    translatePulse a (jOp ψ) = jOp (translatePulse a ψ) := (planarJ.compLpL_translateLp a ψ).symm
theorem translatePulse_rotOp (a θ : ℝ) (ψ : PulseL2) :
    translatePulse a (rotOp θ ψ) = rotOp θ (translatePulse a ψ) :=
  ((lieCLM (planarRot θ)).compLpL_translateLp a ψ).symm
theorem translatePulse_scalarToVecPulse (a : ℝ) (φ : ScalarPulseL2) :
    translatePulse a (scalarToVecPulse φ) = scalarToVecPulse (Measure.translateLp volume 2 a φ) :=
  ((lieCLM complexToRealVec).compLpL_translateLp a φ).symm
/-! ### 3. Complexification $L^2(\mathbb{R}, \mathbb{R}^2) \to L^2(\mathbb{R}, \mathbb{C}^2)$ -/
/-- Canonical real-linear isometric embedding $\mathbb{R}^2 \hookrightarrow \mathbb{C}^2$. -/
def realVecToComplexVec : RealVec2 →ₗᵢ[ℝ] ComplexVec2 :=
  { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ (v.ofLp i : ℂ)
    map_add' := fun _ _ ↦ by ext i; simp, map_smul' := fun _ _ ↦ by ext i; simp
    norm_map' := fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [PiLp.norm_sq_eq_of_L2] }
@[simp] theorem ofLp_realVecToComplexVec (v : RealVec2) (i : Fin 2) :
    (realVecToComplexVec v).ofLp i = (v.ofLp i : ℂ) := by rfl
/-- Complex-linear skew-symmetric matrix $\mathbf{J}_{\mathbb{C}}$ on $\mathbb{C}^2$. -/
def complexPlanarJ : ComplexVec2 →L[ℂ] ComplexVec2 := LinearMap.toContinuousLinearMap
  { toFun := fun w ↦ WithLp.toLp 2 ![-w.ofLp 1, w.ofLp 0]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_neg] }
@[simp] theorem ofLp_complexPlanarJ (w : ComplexVec2) :
    (complexPlanarJ w).ofLp = ![-w.ofLp 1, w.ofLp 0] := by rfl
@[simp] theorem complexPlanarJ_complexPlanarJ (w : ComplexVec2) :
    complexPlanarJ (complexPlanarJ w) = -w := by ext i; fin_cases i <;> simp
@[simp] theorem complexPlanarJ_realVecToComplexVec (v : RealVec2) :
    complexPlanarJ (realVecToComplexVec v) = realVecToComplexVec (planarJ v) := by
  obtain ⟨z, rfl⟩ := complexToRealVec.surjective v; rw [planarJ_complexToRealVec]
  ext i; fin_cases i <;> simp [complexToRealVec_def]
/-- Complex-linear planar rotation $\mathbf{R}_{\mathbb{C}}(\theta)$ on $\mathbb{C}^2$. -/
def complexPlanarRot (θ : ℝ) : ComplexVec2 →L[ℂ] ComplexVec2 :=
  (Real.cos θ : ℂ) • ContinuousLinearMap.id ℂ ComplexVec2 + (Real.sin θ : ℂ) • complexPlanarJ
theorem complexPlanarRot_def (θ : ℝ) : complexPlanarRot θ =
    (Real.cos θ : ℂ) • ContinuousLinearMap.id ℂ ComplexVec2 +
      (Real.sin θ : ℂ) • complexPlanarJ := by rfl
@[simp] theorem complexPlanarRot_apply (θ : ℝ) (w : ComplexVec2) :
    complexPlanarRot θ w = (Real.cos θ : ℂ) • w + (Real.sin θ : ℂ) • complexPlanarJ w := by rfl
theorem complexPlanarRot_realVecToComplexVec (θ : ℝ) (v : RealVec2) :
    complexPlanarRot θ (realVecToComplexVec v) = realVecToComplexVec (planarRot θ v) := by
  rw [planarRot_apply_eq, map_add, realVecToComplexVec.map_smul, realVecToComplexVec.map_smul,
    ← complexPlanarJ_realVecToComplexVec, complexPlanarRot_apply, Complex.coe_smul,
    Complex.coe_smul]
private def projComplexVecCLM (f : ℂ →L[ℝ] ℝ) : ComplexVec2 →L[ℝ] RealVec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ f (w.ofLp i)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp [-Complex.real_smul] }
/-- Real-linear embedding $L^2(\mathbb{R}, \mathbb{R}^2) \to L^2(\mathbb{R}, \mathbb{C}^2)$. -/
def embedRealPulse : PulseL2 →ₗᵢ[ℝ] ComplexPulseVecL2 := liftLIToLp realVecToComplexVec
theorem coeFn_embedRealPulse (u : PulseL2) :
    (embedRealPulse u : ℝ → ComplexVec2) =ᵐ[volume] fun x ↦ realVecToComplexVec (u x) :=
  realVecToComplexVec.toContinuousLinearMap.coeFn_compLpL u
theorem norm_embedRealPulse (u : PulseL2) : ‖embedRealPulse u‖ = ‖u‖ :=
  embedRealPulse.norm_map u
private abbrev rePulseCLM : ComplexPulseVecL2 →L[ℝ] PulseL2 :=
  (projComplexVecCLM Complex.reCLM).compLpL 2 μR
private abbrev imPulseCLM : ComplexPulseVecL2 →L[ℝ] PulseL2 :=
  (projComplexVecCLM Complex.imCLM).compLpL 2 μR
private theorem re_im_decomp (u₁ u₂ : PulseL2) :
    rePulseCLM (embedRealPulse u₁ + Complex.I • embedRealPulse u₂) = u₁ ∧
      imPulseCLM (embedRealPulse u₁ + Complex.I • embedRealPulse u₂) = u₂ := by
  let w := embedRealPulse u₁ + Complex.I • embedRealPulse u₂
  have ha := Lp.coeFn_add (embedRealPulse u₁) (Complex.I • embedRealPulse u₂)
  have hs := Lp.coeFn_smul Complex.I (embedRealPulse u₂); constructor <;> apply Lp.ext
  · filter_upwards [(projComplexVecCLM Complex.reCLM).coeFn_compLpL (p := 2) w, ha, hs,
      coeFn_embedRealPulse u₁, coeFn_embedRealPulse u₂] with x h1 h2 h3 h4 h5
    dsimp only [rePulseCLM, w] at h1 ⊢; rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
    ext i; simp [projComplexVecCLM]
  · filter_upwards [(projComplexVecCLM Complex.imCLM).coeFn_compLpL (p := 2) w, ha, hs,
      coeFn_embedRealPulse u₁, coeFn_embedRealPulse u₂] with x h1 h2 h3 h4 h5
    dsimp only [imPulseCLM, w] at h1 ⊢; rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
    ext i; simp [projComplexVecCLM]
private theorem embedRealPulse_re_add_I_smul_im (u : ComplexPulseVecL2) :
    embedRealPulse (rePulseCLM u) + Complex.I • embedRealPulse (imPulseCLM u) = u := Lp.ext <| by
  filter_upwards [Lp.coeFn_add (embedRealPulse (rePulseCLM u))
      (Complex.I • embedRealPulse (imPulseCLM u)), coeFn_embedRealPulse (rePulseCLM u),
    Lp.coeFn_smul Complex.I (embedRealPulse (imPulseCLM u)), coeFn_embedRealPulse (imPulseCLM u),
    (projComplexVecCLM Complex.reCLM).coeFn_compLpL u,
    (projComplexVecCLM Complex.imCLM).coeFn_compLpL u] with x ha hr hs hi hru hiu
  rw [ha, Pi.add_apply, hr, hs, Pi.smul_apply, hi]; dsimp only [rePulseCLM, imPulseCLM]
  rw [hru, hiu]; ext i; simp [projComplexVecCLM, mul_comm Complex.I, Complex.re_add_im]
theorem norm_sq_embedRealPulse_add_I_smul (u₁ u₂ : PulseL2) :
    ‖embedRealPulse u₁ + Complex.I • embedRealPulse u₂‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
  have horth : RCLike.re ⟪embedRealPulse u₁, Complex.I • embedRealPulse u₂⟫_ℂ = 0 := by
    rw [inner_smul_right, L2.inner_def, show ∫ x, ⟪(embedRealPulse u₁) x, (embedRealPulse u₂) x⟫_ℂ
        = (⟪u₁, u₂⟫_ℝ : ℂ) by
      rw [L2.inner_def, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
        (L2.integrable_inner u₁ u₂)]; refine integral_congr_ae ?_
      filter_upwards [coeFn_embedRealPulse u₁, coeFn_embedRealPulse u₂] with x h1 h2
      rw [h1, h2, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [mul_comm]]; simp
  rw [@norm_add_sq ℂ ComplexPulseVecL2 _ _ _ (embedRealPulse u₁) (Complex.I • embedRealPulse u₂),
    horth, mul_zero, add_zero, norm_smul, Complex.norm_I, one_mul, norm_embedRealPulse,
    norm_embedRealPulse]
/-- Complex-linear isometric equivalence between complexified `PulseL2` and `ComplexPulseVecL2`. -/
def complexificationPulseEquiv :
    WithLp 2 (TauCeti.Complexification PulseL2) ≃ₗᵢ[ℂ] ComplexPulseVecL2 where
  toFun z := embedRealPulse z.ofLp.re + Complex.I • embedRealPulse z.ofLp.im
  invFun u := WithLp.toLp 2 ⟨rePulseCLM u, imPulseCLM u⟩
  left_inv z := congrArg (WithLp.toLp 2) (by
    cases h : z.ofLp; dsimp only; rw [h]
    simpa only [TauCeti.Complexification.mk.injEq] using re_im_decomp _ _)
  right_inv := embedRealPulse_re_add_I_smul_im
  map_add' z w := by
    change embedRealPulse (_ + _) + Complex.I • embedRealPulse (_ + _) = _; simp [smul_add]; abel
  map_smul' c z := by
    change embedRealPulse (c.re • z.ofLp.re - c.im • z.ofLp.im) + Complex.I • embedRealPulse
      (c.im • z.ofLp.re + c.re • z.ofLp.im) = c • (embedRealPulse z.ofLp.re + Complex.I •
      embedRealPulse z.ofLp.im)
    conv_rhs => rw [show c = (c.re : ℂ) + (c.im : ℂ) * Complex.I from (Complex.re_add_im c).symm]
    rw [add_smul, smul_add, smul_add, mul_smul, mul_smul, smul_smul Complex.I Complex.I,
      Complex.I_mul_I, neg_one_smul ℂ, smul_neg (c.im : ℂ), map_sub, map_add, smul_add]
    repeat rw [Complex.coe_smul]; repeat rw [embedRealPulse.map_smul]
    rw [smul_comm Complex.I c.im, smul_comm Complex.I c.re]; abel_nf; ac_rfl
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_sq_embedRealPulse_add_I_smul z.ofLp.re z.ofLp.im).trans
      (WithLp.complexification_norm_sq_eq z).symm)
@[simp] theorem complexificationPulseEquiv_apply (z : WithLp 2 (TauCeti.Complexification PulseL2)) :
    complexificationPulseEquiv z =
      embedRealPulse z.ofLp.re + Complex.I • embedRealPulse z.ofLp.im := by rfl
/-- Complexification of a bounded real-linear operator on $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def complexifyPulseCLM (T : PulseL2 →L[ℝ] PulseL2) : ComplexPulseVecL2 →L[ℂ] ComplexPulseVecL2 :=
  lieCLM complexificationPulseEquiv ∘L T.complexifyL2 ∘L lieCLM complexificationPulseEquiv.symm
theorem complexifyPulseCLM_def (T : PulseL2 →L[ℝ] PulseL2) : complexifyPulseCLM T =
    complexificationPulseEquiv.toLinearIsometry.toContinuousLinearMap ∘L T.complexifyL2 ∘L
      complexificationPulseEquiv.symm.toLinearIsometry.toContinuousLinearMap := by rfl
@[simp] theorem complexifyPulseCLM_embedRealPulse (T : PulseL2 →L[ℝ] PulseL2) (u : PulseL2) :
    complexifyPulseCLM T (embedRealPulse u) = embedRealPulse (T u) := by
  have hs : complexificationPulseEquiv.symm (embedRealPulse u) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal u) :=
    complexificationPulseEquiv.symm_apply_eq.mpr
      (by simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im])
  change complexificationPulseEquiv (T.complexifyL2 (complexificationPulseEquiv.symm _)) = _
  rw [hs, complexifyL2_toLp_ofReal]
  simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]
theorem complexifyPulseCLM_decomp (T : PulseL2 →L[ℝ] PulseL2) (u₁ u₂ : PulseL2) :
    complexifyPulseCLM T (embedRealPulse u₁ + Complex.I • embedRealPulse u₂) =
      embedRealPulse (T u₁) + Complex.I • embedRealPulse (T u₂) := by simp
private theorem complexifyPulseCLM_eq_of_embed (T : PulseL2 →L[ℝ] PulseL2)
    (L : ComplexPulseVecL2 →L[ℂ] ComplexPulseVecL2)
    (h : ∀ u, L (embedRealPulse u) = embedRealPulse (T u)) : complexifyPulseCLM T = L :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [← embedRealPulse_re_add_I_smul_im w, complexifyPulseCLM_decomp, map_add, map_smul, h, h]
@[simp] theorem complexifyPulseCLM_id : complexifyPulseCLM (ContinuousLinearMap.id ℝ PulseL2) =
    ContinuousLinearMap.id ℂ ComplexPulseVecL2 := complexifyPulseCLM_eq_of_embed _ _ fun _ ↦ rfl
@[simp] theorem complexifyPulseCLM_zero : complexifyPulseCLM 0 = 0 := by
  simp [complexifyPulseCLM_def]
theorem complexifyPulseCLM_comp (T S : PulseL2 →L[ℝ] PulseL2) :
    complexifyPulseCLM (T ∘L S) = complexifyPulseCLM T ∘L complexifyPulseCLM S :=
  complexifyPulseCLM_eq_of_embed _ _ fun _ ↦ by simp
theorem complexifyPulseCLM_add (T S : PulseL2 →L[ℝ] PulseL2) :
    complexifyPulseCLM (T + S) = complexifyPulseCLM T + complexifyPulseCLM S :=
  complexifyPulseCLM_eq_of_embed _ _ fun _ ↦ by simp
theorem complexifyPulseCLM_smul (r : ℝ) (T : PulseL2 →L[ℝ] PulseL2) :
    complexifyPulseCLM (r • T) = (r : ℂ) • complexifyPulseCLM T :=
  complexifyPulseCLM_eq_of_embed _ _ fun u ↦ by
    rw [smul_apply, smul_apply, Complex.coe_smul, complexifyPulseCLM_embedRealPulse,
      embedRealPulse.map_smul]; rfl
theorem complexifyPulseCLM_neg (T : PulseL2 →L[ℝ] PulseL2) :
    complexifyPulseCLM (-T) = -complexifyPulseCLM T :=
  complexifyPulseCLM_eq_of_embed _ _ fun _ ↦ by simp
theorem complexifyPulseCLM_sub (T S : PulseL2 →L[ℝ] PulseL2) :
    complexifyPulseCLM (T - S) = complexifyPulseCLM T - complexifyPulseCLM S := by
  simp [sub_eq_add_neg, complexifyPulseCLM_add, complexifyPulseCLM_neg]
@[simp] theorem complexifyPulseCLM_jOp : complexifyPulseCLM jOp = complexPlanarJ.compLpL 2 volume :=
  complexifyPulseCLM_eq_of_embed _ _ fun u ↦ Lp.ext <| by
    filter_upwards [complexPlanarJ.coeFn_compLpL (embedRealPulse u), coeFn_embedRealPulse u,
      coeFn_embedRealPulse (jOp u), coeFn_jOp u] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, complexPlanarJ_realVecToComplexVec]
@[simp] theorem complexifyPulseCLM_rotOp (θ : ℝ) :
    complexifyPulseCLM (rotOp θ).toLinearIsometry.toContinuousLinearMap =
      (complexPlanarRot θ).compLpL 2 volume :=
  complexifyPulseCLM_eq_of_embed _ _ fun u ↦ Lp.ext <| by
    filter_upwards [(complexPlanarRot θ).coeFn_compLpL (embedRealPulse u), coeFn_embedRealPulse u,
      coeFn_embedRealPulse (rotOp θ u), coeFn_rotOp θ u] with x h1 h2 h3 h4
    change (complexPlanarRot θ).compLpL 2 volume (embedRealPulse u) x = embedRealPulse (rotOp θ u) x
    rw [h1, h2, h3, h4, complexPlanarRot_realVecToComplexVec]
@[simp] theorem norm_complexifyPulseCLM (T : PulseL2 →L[ℝ] PulseL2) :
    ‖complexifyPulseCLM T‖ = ‖T‖ := by
  rw [complexifyPulseCLM_def,
    complexificationPulseEquiv.toLinearIsometry.norm_toContinuousLinearMap_comp]
  exact (opNorm_comp_linearIsometryEquiv T.complexifyL2 complexificationPulseEquiv.symm).trans
    (norm_complexifyL2 T)
@[simp] theorem adjoint_complexifyPulseCLM (T : PulseL2 →L[ℝ] PulseL2) :
    (complexifyPulseCLM T).adjoint = complexifyPulseCLM T.adjoint := by
  rw [complexifyPulseCLM_def, complexifyPulseCLM_def, adjoint_comp, adjoint_comp,
    adjoint_complexifyL2, adjoint_lie_toCLM complexificationPulseEquiv,
    adjoint_lie_toCLM complexificationPulseEquiv.symm, LinearIsometryEquiv.symm_symm, comp_assoc]
private def conjHilbertPulse : WithLp 2 (TauCeti.Complexification PulseL2) ≃ₗᵢ⋆[ℂ]
    WithLp 2 (TauCeti.Complexification PulseL2) :=
  let c := TauCeti.Complexification.conj PulseL2
  { toFun := fun z ↦ WithLp.toLp 2 (c z.ofLp), invFun := fun z ↦ WithLp.toLp 2 (c z.ofLp)
    left_inv := fun z ↦ congrArg _ (TauCeti.Complexification.conj_conj z.ofLp)
    right_inv := fun z ↦ congrArg _ (TauCeti.Complexification.conj_conj z.ofLp)
    map_add' := fun z z' ↦ congrArg _ (map_add c z.ofLp z'.ofLp)
    map_smul' := fun r z ↦ congrArg _ (map_smulₛₗ c r z.ofLp)
    norm_map' := fun z ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq]
      change ‖(c z.ofLp).re‖ ^ 2 + ‖(c z.ofLp).im‖ ^ 2 = _
      simp [c, TauCeti.Complexification.conj_re, TauCeti.Complexification.conj_im] }
/-- Coordinatewise complex conjugation on $L^2(\mathbb{R}, \mathbb{C}^2)$. -/
def conjPulseVec : ComplexPulseVecL2 ≃ₗᵢ⋆[ℂ] ComplexPulseVecL2 :=
  complexificationPulseEquiv.symm.trans (conjHilbertPulse.trans complexificationPulseEquiv)
theorem conjPulseVec_decomp (u₁ u₂ : PulseL2) :
    conjPulseVec (embedRealPulse u₁ + Complex.I • embedRealPulse u₂) =
      embedRealPulse u₁ - Complex.I • embedRealPulse u₂ := by
  have hs : complexificationPulseEquiv.symm (embedRealPulse u₁ + Complex.I • embedRealPulse u₂) =
      WithLp.toLp 2 ⟨u₁, u₂⟩ := complexificationPulseEquiv.symm_apply_eq.mpr rfl
  change complexificationPulseEquiv (conjHilbertPulse (complexificationPulseEquiv.symm _)) = _
  rw [hs]; change complexificationPulseEquiv (WithLp.toLp 2
    (TauCeti.Complexification.conj _ ⟨u₁, u₂⟩)) = _
  simp [TauCeti.Complexification.conj_re, TauCeti.Complexification.conj_im, sub_eq_add_neg]
@[simp] theorem conjPulseVec_embedRealPulse (u : PulseL2) :
    conjPulseVec (embedRealPulse u) = embedRealPulse u := by simpa using conjPulseVec_decomp u 0
@[simp] theorem conjPulseVec_conjPulseVec (w : ComplexPulseVecL2) :
    conjPulseVec (conjPulseVec w) = w := conjPulseVec.symm_apply_apply w
theorem conjPulseVec_complexifyPulseCLM (T : PulseL2 →L[ℝ] PulseL2) (w : ComplexPulseVecL2) :
    conjPulseVec (complexifyPulseCLM T w) = complexifyPulseCLM T (conjPulseVec w) := by
  rw [← embedRealPulse_re_add_I_smul_im w, complexifyPulseCLM_decomp, conjPulseVec_decomp,
    conjPulseVec_decomp]; simp
/-! ### 4. Unitary Angular Fourier Transform and Sobolev $H^1$ / $H^2$ Bridges -/
section AngularFourier
variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
/-- Unitary angular-frequency Fourier transform ($\omega = 2\pi\xi$) on $L^2(\mathbb{R}, F)$. -/
def angularFourierₗᵢ : Lp F 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.bochnerPlancherelEquiv ℝ F
theorem angularFourierₗᵢ_def : angularFourierₗᵢ F = Lp.bochnerPlancherelEquiv ℝ F := by rfl
theorem coeFn_angularFourierₗᵢ (f : Lp F 2 (volume : Measure ℝ)) :
    (angularFourierₗᵢ F f : ℝ → F) =ᵐ[volume] fun ω : ℝ ↦
      ((2 * Real.pi)⁻¹ ^ (1 / 2 : ℝ) : ℝ) • (Lp.fourierTransformₗᵢ ℝ F f) (ω / (2 * Real.pi)) := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  rw [angularFourierₗᵢ_def, Lp.bochnerPlancherelEquiv_def]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc
    (Lp.fourierTransformₗᵢ ℝ F f)] with ω hω
  change (Lp.dilateLinearIsometryEquiv ℝ F (2 * Real.pi)⁻¹ hc (Lp.fourierTransformₗᵢ ℝ F f)) ω = _
  rw [hω]; simp [Module.finrank_self, div_eq_inv_mul]
/-- Bounded $L^\infty$ Fourier multiplier in angular frequency $\omega$ on $L^2(\mathbb{R}, F)$. -/
def angularMultiplierCLM (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  lieCLM (angularFourierₗᵢ F).symm ∘L Lp.multiplicationOperator m ∘L lieCLM (angularFourierₗᵢ F)
theorem angularMultiplierCLM_def (m : Lp ℂ ∞ (volume : Measure ℝ)) : angularMultiplierCLM F m =
    (angularFourierₗᵢ F).symm.toLinearIsometry.toContinuousLinearMap ∘L
      Lp.multiplicationOperator m ∘L
      (angularFourierₗᵢ F).toLinearIsometry.toContinuousLinearMap := by rfl
end AngularFourier
private theorem schwartz_ind {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂]
    (T S : Lp F₁ 2 μR → Lp F₂ 2 μR) (hT : Continuous T) (hS : Continuous S)
    (h : ∀ φ : SchwartzMap ℝ F₁, T ((φ.memLp 2 μR).toLp φ) = S ((φ.memLp 2 μR).toLp φ))
    (f : Lp F₁ 2 μR) : T f = S f := DenseRange.induction_on (p := fun g ↦ T g = S g)
  (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := F₁) (p := 2) ENNReal.ofNat_ne_top) f
  (isClosed_eq hT hS) fun φ ↦ by
    simpa only [SchwartzMap.toLpCLM_apply, show φ.toLp 2 μR = (φ.memLp 2 μR).toLp φ from
      Lp.ext ((φ.coeFn_toLp 2 μR).trans (φ.memLp 2 μR).coeFn_toLp.symm)] using h φ
theorem angularFourier_compLpL {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [CompleteSpace F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (L : F₁ →L[ℂ] F₂) (f : Lp F₁ 2 (volume : Measure ℝ)) :
    angularFourierₗᵢ F₂ (L.compLpL 2 volume f) = L.compLpL 2 volume (angularFourierₗᵢ F₁ f) :=
  schwartz_ind (fun g ↦ angularFourierₗᵢ F₂ (L.compLpL 2 μR g))
    (fun g ↦ L.compLpL 2 μR (angularFourierₗᵢ F₁ g)) (by fun_prop) (by fun_prop) (fun φ ↦ by
    have hL2 : MemLp (fun x ↦ L (φ x)) 2 μR := L.comp_memLp' (φ.memLp 2 μR)
    rw [show L.compLpL 2 μR ((φ.memLp 2 μR).toLp φ) = hL2.toLp (fun x ↦ L (φ x)) from Lp.ext <| by
        filter_upwards [L.coeFn_compLpL ((φ.memLp 2 μR).toLp φ), (φ.memLp 2 μR).coeFn_toLp,
          hL2.coeFn_toLp] with x h1 h2 h3; rw [h1, h2, h3],
      angularFourierₗᵢ_def, angularFourierₗᵢ_def]; apply Lp.ext
    filter_upwards [(L.integrable_comp φ.integrable).coeFn_bochnerPlancherelEquiv_toLp hL2,
      L.coeFn_compLpL (Lp.bochnerPlancherelEquiv ℝ F₁ ((φ.memLp 2 μR).toLp φ)),
      φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 μR)] with ω h1 h2 h3
    rw [h1, h2, h3, bochnerFourier_def, bochnerFourier_def]
    have hint : Integrable (fun x : ℝ ↦ Complex.exp (-↑⟪x, ω⟫_ℝ * Complex.I) • φ x) μR :=
      φ.integrable.norm.mono' (((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-↑⟪x, ω⟫_ℝ * Complex.I)).aestronglyMeasurable).smul
        φ.integrable.aestronglyMeasurable) (.of_forall fun x ↦ by
          rw [norm_smul, show -↑⟪x, ω⟫_ℝ * Complex.I = (-⟪x, ω⟫_ℝ : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [L.map_smul_of_tower, ← L.integral_comp_comm hint]
    exact congrArg _ (integral_congr_ae (.of_forall fun x ↦ (L.map_smul _ _).symm))) f
section AngularMultiplier
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (m m₁ m₂ : Lp ℂ ∞ (volume : Measure ℝ)) (f : Lp F 2 (volume : Measure ℝ))
@[simp] theorem angularFourier_angularMultiplierCLM :
    angularFourierₗᵢ F (angularMultiplierCLM F m f) = m • angularFourierₗᵢ F f := by
  rw [angularMultiplierCLM_def]; change angularFourierₗᵢ F ((angularFourierₗᵢ F).symm
    (Lp.multiplicationOperator m (angularFourierₗᵢ F f))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, Lp.multiplicationOperator_apply]
theorem angularMultiplierCLM_compL :
    angularMultiplierCLM F m₁ ∘L angularMultiplierCLM F m₂ = angularMultiplierCLM F (m₁ * m₂) :=
  ContinuousLinearMap.ext fun f ↦ (angularFourierₗᵢ F).injective <| by
    rw [comp_apply, angularFourier_angularMultiplierCLM, angularFourier_angularMultiplierCLM,
      angularFourier_angularMultiplierCLM, ← Lp.multiplicationOperator_apply,
      ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply, ← comp_apply,
      Lp.multiplicationOperator_comp_multiplicationOperator]
@[simp] theorem adjoint_angularMultiplierCLM :
    (angularMultiplierCLM F m).adjoint = angularMultiplierCLM F (star m) := by
  rw [angularMultiplierCLM_def, angularMultiplierCLM_def, adjoint_comp, adjoint_comp,
    Lp.adjoint_multiplicationOperator, adjoint_lie_toCLM (angularFourierₗᵢ F),
    adjoint_lie_toCLM (angularFourierₗᵢ F).symm, LinearIsometryEquiv.symm_symm, comp_assoc]
theorem norm_angularMultiplierCLM_apply_le : ‖angularMultiplierCLM F m f‖ ≤ ‖m‖ * ‖f‖ := by
  rw [← (angularFourierₗᵢ F).norm_map (angularMultiplierCLM F m f),
    angularFourier_angularMultiplierCLM, ← Lp.multiplicationOperator_apply,
    ← (angularFourierₗᵢ F).norm_map f]; exact Lp.norm_multiplicationOperator_apply_le m _
theorem norm_angularMultiplierCLM_le : ‖angularMultiplierCLM F m‖ ≤ ‖m‖ :=
  opNorm_le_bound _ (norm_nonneg m) (norm_angularMultiplierCLM_apply_le m)
theorem norm_angularMultiplierCLM_apply_of_ae_norm_eq_one {m : Lp ℂ ∞ (volume : Measure ℝ)}
    (hm : ∀ᵐ ω ∂volume, ‖m ω‖ = 1) : ‖angularMultiplierCLM F m f‖ = ‖f‖ := by
  rw [← (angularFourierₗᵢ F).norm_map (angularMultiplierCLM F m f),
    angularFourier_angularMultiplierCLM, ← Lp.multiplicationOperator_apply,
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hm, (angularFourierₗᵢ F).norm_map]
/-- Bounded $L^\infty$ modulation symbol $\omega \mapsto e^{ia\omega}$ for spatial shift $a$. -/
def angularTransSymbol (a : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_of_bound (by fun_prop) 1 (.of_forall fun ω : ℝ ↦ by
    rw [show Complex.I * (a : ℂ) * (ω : ℂ) = ((a * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I])).toLp (fun ω : ℝ ↦ Complex.exp (Complex.I * a * ω))
theorem coeFn_angularTransSymbol (a : ℝ) :
    (angularTransSymbol a : ℝ → ℂ) =ᵐ[volume] fun ω ↦ Complex.exp (Complex.I * a * ω) :=
  MemLp.coeFn_toLp _
theorem angularFourier_translateLp (a : ℝ) :
    angularFourierₗᵢ F (Measure.translateLp volume 2 a f) =
      angularTransSymbol a • angularFourierₗᵢ F f :=
  schwartz_ind (fun g ↦ angularFourierₗᵢ F (Measure.translateLp μR 2 a g))
    (fun g ↦ angularTransSymbol a • angularFourierₗᵢ F g) (by fun_prop)
    (((Lp.multiplicationOperator (angularTransSymbol a)).continuous.comp
      (angularFourierₗᵢ F).continuous).congr fun _ ↦ Lp.multiplicationOperator_apply _ _)
    (fun φ ↦ by
      have htr2 : MemLp (fun x : ℝ ↦ (φ : ℝ → F) (x + a)) 2 μR :=
        (φ.memLp 2 μR).comp_measurePreserving (measurePreserving_add_right μR a)
      rw [show Measure.translateLp μR 2 a ((φ.memLp 2 μR).toLp φ) =
          htr2.toLp (fun x : ℝ ↦ φ (x + a)) from
        Lp.ext (((φ.memLp 2 μR).coeFn_translateLp_toLp a).trans htr2.coeFn_toLp.symm),
        angularFourierₗᵢ_def]; apply Lp.ext
      filter_upwards [(φ.integrable.comp_add_right a).coeFn_bochnerPlancherelEquiv_toLp htr2,
        Lp.coeFn_lpSMul (r := 2) (angularTransSymbol a)
          (Lp.bochnerPlancherelEquiv ℝ F ((φ.memLp 2 μR).toLp φ)),
        coeFn_angularTransSymbol a, φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 μR)]
        with ω h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply', h3, h4, bochnerFourier_def, bochnerFourier_def]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [smul_comm]; congr 1; rw [← integral_smul]
      refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
        ((integral_add_right_eq_self (μ := volume)
          (fun y : ℝ ↦ Complex.exp (-↑(ω * (y - a)) * Complex.I) • φ y) a).trans
          (integral_congr_ae (.of_forall fun y ↦ ?_)))
      · change _ = Complex.exp (-↑(ω * (x + a - a)) * Complex.I) • φ (x + a); simp
      · dsimp only; rw [smul_smul, ← Complex.exp_add]
        exact congrArg (· • φ y) (congrArg Complex.exp (by push_cast; ring))) f
theorem angularMultiplierCLM_translateLp (a : ℝ) :
    angularMultiplierCLM F m (Measure.translateLp volume 2 a f) =
      Measure.translateLp volume 2 a (angularMultiplierCLM F m f) :=
  (angularFourierₗᵢ F).injective <| by
    rw [angularFourier_angularMultiplierCLM, angularFourier_translateLp,
      angularFourier_translateLp, angularFourier_angularMultiplierCLM,
      ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
      ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply]
    exact DFunLike.congr_fun (Lp.commute_multiplicationOperator m (angularTransSymbol a)).eq _
end AngularMultiplier
section SobolevBridges
open BesselPotentialSpace
variable (ψ : H^{1}(ℝ, ℂ)) (ψ₂ : H^{2}(ℝ, ℂ))
/-- Scalar $L^2$ inclusion of $\psi \in H^1(\mathbb{R}, \mathbb{C})$. -/
abbrev h1ToScalar : ScalarPulseL2 := (inclusion (by norm_num : (0 : ℝ) ≤ 1) ψ).toLp
/-- Scalar $L^2$ spatial derivative $\partial_x \psi$ of $\psi \in H^1(\mathbb{R}, \mathbb{C})$. -/
abbrev h1DerivScalar : ScalarPulseL2 := (derivCLM 1 ψ).toLp
/-- Real two-component $L^2$ pulse associated to $\psi \in H^1(\mathbb{R}, \mathbb{C})$. -/
def h1ToPulse : PulseL2 := scalarToVecPulse (h1ToScalar ψ)
theorem h1ToPulse_def : h1ToPulse ψ = scalarToVecPulse (h1ToScalar ψ) := by rfl
/-- Real two-component $L^2$ spatial derivative $\partial_x \boldsymbol{\psi}$ of $\psi \in H^1$. -/
def h1DerivPulse : PulseL2 := scalarToVecPulse (h1DerivScalar ψ)
theorem h1DerivPulse_def : h1DerivPulse ψ = scalarToVecPulse (h1DerivScalar ψ) := by rfl
/-- Continuous $C_0(\mathbb{R}, \mathbb{C})$ representative of $\psi \in H^1(\mathbb{R})$. -/
abbrev h1ToZeroAtInfty : C₀(ℝ, ℂ) := toZeroAtInftyCLM (by simp : (Module.finrank ℝ ℝ : ℝ) < 2 * 1) ψ
theorem coeFn_h1ToScalar_ae_eq_toZeroAtInfty :
    (h1ToScalar ψ : ℝ → ℂ) =ᵐ[volume] (h1ToZeroAtInfty ψ : ℝ → ℂ) :=
  inclusion_toLp_ae_eq_toZeroAtInftyCLM (by simp : (Module.finrank ℝ ℝ : ℝ) < 2 * 1)
    (by norm_num : (0 : ℝ) ≤ 1) ψ
theorem norm_h1ToPulse_ae_le : ∀ᵐ x ∂volume, ‖h1ToPulse ψ x‖ ≤ ‖h1ToZeroAtInfty ψ‖ := by
  filter_upwards [coeFn_scalarToVecPulse (h1ToScalar ψ), coeFn_h1ToScalar_ae_eq_toZeroAtInfty ψ]
    with x h1 h2; rw [h1ToPulse_def, h1, complexToRealVec.norm_map, h2]
  exact ZeroAtInftyContinuousMap.norm_coe_le_norm (h1ToZeroAtInfty ψ) x
private theorem lpFourier_eq (g : ScalarPulseL2) :
    Lp.fourierTransformₗᵢ ℝ ℂ g = FourierTransform.fourier g := rfl
theorem angularFourier_h1DerivScalar : (angularFourierₗᵢ ℂ (h1DerivScalar ψ) : ℝ → ℂ) =ᵐ[volume]
    fun ω : ℝ ↦ (Complex.I * ω) • (angularFourierₗᵢ ℂ (h1ToScalar ψ)) ω := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun ω : ℝ ↦ ω / (2 * Real.pi)) μR μR := by
    simpa [div_eq_inv_mul] using Measure.quasiMeasurePreserving_smul μR hc
  filter_upwards [coeFn_angularFourierₗᵢ ℂ (h1DerivScalar ψ),
    coeFn_angularFourierₗᵢ ℂ (h1ToScalar ψ), hqmp.ae_eq_comp (fourier_toLp_derivCLM 1 ψ),
    hqmp.ae_eq_comp (fourier_toLp_inclusion (by norm_num : (0 : ℝ) ≤ 1) ψ)] with ω hd1 hd2 hfd hfi
  dsimp only [Function.comp_apply] at hfd hfi; rw [hd1, hd2, lpFourier_eq, lpFourier_eq]
  dsimp only [h1DerivScalar, h1ToScalar]
  rw [hfd, hfi, Real.norm_eq_abs, sq_abs, show ((0 : ℝ) - 1) / 2 = -1 / 2 by norm_num]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [show (↑(ω / (2 * Real.pi)) : ℂ) = (ω : ℂ) / (2 * Real.pi : ℂ) by push_cast; rfl]
  field_simp [hpi]
theorem hasDerivAt_translateLp_h1ToScalar_zero :
    HasDerivAt (fun ε : ℝ ↦ Measure.translateLp volume 2 ε (h1ToScalar ψ)) (h1DerivScalar ψ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [zero_add, Measure.translateLp_zero]
  refine (angularFourierₗᵢ ℂ).isometry.tendsto_nhds_iff.mpr ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']; dsimp only [Function.comp_apply]
  set g : ScalarPulseL2 := angularFourierₗᵢ ℂ (h1ToScalar ψ)
  set d : ScalarPulseL2 := angularFourierₗᵢ ℂ (h1DerivScalar ψ)
  have hd : (d : ℝ → ℂ) =ᵐ[volume] fun ω ↦ (Complex.I * ω) * g ω := by
    simpa only [smul_eq_mul] using angularFourier_h1DerivScalar ψ
  let q : ℝ → ℝ → ℂ := fun ε ω ↦ (ε : ℂ)⁻¹ * (Complex.exp (Complex.I * ε * ω) - 1) * g ω
  have hae_q (ε : ℝ) : (angularFourierₗᵢ ℂ (ε⁻¹ •
      (Measure.translateLp volume 2 ε (h1ToScalar ψ) - h1ToScalar ψ)) : ℝ → ℂ) =ᵐ[volume] q ε := by
    rw [← smul_one_smul ℂ ε⁻¹, Complex.real_smul, mul_one, (angularFourierₗᵢ ℂ).map_smul,
      map_sub, angularFourier_translateLp]
    filter_upwards [Lp.coeFn_smul ((ε⁻¹ : ℝ) : ℂ) (angularTransSymbol ε • g - g),
      Lp.coeFn_sub (angularTransSymbol ε • g) g, Lp.coeFn_lpSMul (r := 2) (angularTransSymbol ε) g,
      coeFn_angularTransSymbol ε] with ω hsm hsub hmul hsym
    rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hmul, Pi.smul_apply', hsym]; simp [q]; ring
  rw [tendsto_congr' (.of_forall fun ε ↦ eLpNorm_congr_ae ((hae_q ε).sub hd))]
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top (.of_forall fun ε ↦
    ((Continuous.aestronglyMeasurable (by fun_prop : Continuous fun ω : ℝ ↦
      (ε : ℂ)⁻¹ * (Complex.exp (Complex.I * ε * ω) - 1))).mul (Lp.aestronglyMeasurable g)))
    (Lp.memLp d) (C := 2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε; filter_upwards [hd] with ω hdω
    change ‖q ε ω - (Complex.I * ↑ω) * g ω‖ₑ ≤ (2 : ℝ≥0) * ‖d ω‖ₑ
    rw [show q ε ω - (Complex.I * ↑ω) * g ω =
        ((ε : ℂ)⁻¹ * (Complex.exp (Complex.I * ε * ω) - 1) - Complex.I * ω) * g ω from
        (sub_mul _ _ _).symm, ← ofReal_norm, ← ofReal_norm,
      show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, hdω, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    have hq_le : ‖(ε : ℂ)⁻¹ * (Complex.exp (Complex.I * ε * ω) - 1) - Complex.I * ω‖ ≤ 2 * ‖ω‖ :=
      (norm_sub_le _ _).trans <| by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, ← show |ε|⁻¹ * ‖ε * ω‖ + ‖ω‖ = 2 * ‖ω‖ by
            rw [norm_mul, Real.norm_eq_abs ε, inv_mul_cancel_left₀ (abs_ne_zero.mpr hε)]; ring]
        gcongr; simpa [mul_assoc] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := ε * ω)
    nlinarith [norm_nonneg (g ω)]
  · refine .of_forall fun ω ↦ ?_
    have hexp : HasDerivAt (fun ε : ℝ ↦ Complex.exp (Complex.I * ε * ω)) (Complex.I * ω) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).mul_const (ω : ℂ)).cexp
    refine (hexp.tendsto_slope_zero.mul_const (g ω)).congr fun ε ↦ ?_
    simp [Complex.real_smul, Complex.ofReal_inv, q, mul_assoc]
theorem hasDerivAt_translatePulse_h1ToPulse_zero :
    HasDerivAt (fun ε : ℝ ↦ translatePulse ε (h1ToPulse ψ)) (h1DerivPulse ψ) 0 := by
  refine (((lieCLM scalarToVecPulse).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_translateLp_h1ToScalar_zero ψ)).congr_of_eventuallyEq
      (.of_forall fun ε ↦ by simp [h1ToPulse_def, translatePulse_scalarToVecPulse])).congr_deriv rfl
theorem tendsto_translatePulse_diffQuot_h1ToPulse :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ • (translatePulse ε (h1ToPulse ψ) - h1ToPulse ψ))
      (𝓝[≠] 0) (𝓝 (h1DerivPulse ψ)) := by
  simpa [hasDerivAt_iff_tendsto_slope_zero] using hasDerivAt_translatePulse_h1ToPulse_zero ψ
theorem hasDerivAt_translatePulse_h1ToPulse (a : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ translatePulse ε (h1ToPulse ψ))
      (translatePulse a (h1DerivPulse ψ)) a := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (((lieCLM (translatePulse a)).continuous.tendsto _).comp
    (tendsto_translatePulse_diffQuot_h1ToPulse ψ)).congr fun ε ↦ ?_
  change translatePulse a _ = _; rw [(translatePulse a).map_smul, map_sub, translatePulse_add]; rfl
/-- Sobolev inclusion $H^2(\mathbb{R}, \mathbb{C}) \hookrightarrow H^1(\mathbb{R}, \mathbb{C})$. -/
def h2ToH1 : H^{1}(ℝ, ℂ) := inclusion (by norm_num : (1 : ℝ) ≤ 2) ψ₂
theorem h2ToH1_def : h2ToH1 ψ₂ = inclusion (by norm_num : (1 : ℝ) ≤ 2) ψ₂ := by rfl
/-- First spatial derivative $\partial_x \psi \in H^1(\mathbb{R}, \mathbb{C})$. -/
abbrev h2DerivH1 : H^{1}(ℝ, ℂ) := inclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (derivCLM 2 ψ₂)
/-- Scalar $L^2$ inclusion of $\psi \in H^2(\mathbb{R}, \mathbb{C})$. -/
abbrev h2ToScalar : ScalarPulseL2 := (inclusion (by norm_num : (0 : ℝ) ≤ 2) ψ₂).toLp
/-- Scalar $L^2$ second spatial derivative $\partial_x^2 \psi$ for $\psi \in H^2(\mathbb{R})$. -/
abbrev h2SecondDerivScalar : ScalarPulseL2 := h1DerivScalar (h2DerivH1 ψ₂)
/-- Real two-component $L^2$ pulse associated to $\psi \in H^2(\mathbb{R}, \mathbb{C})$. -/
def h2ToPulse : PulseL2 := scalarToVecPulse (h2ToScalar ψ₂)
theorem h2ToPulse_def : h2ToPulse ψ₂ = scalarToVecPulse (h2ToScalar ψ₂) := by rfl
/-- Real two-component $L^2$ second spatial derivative $\partial_x^2 \boldsymbol{\psi}$. -/
def h2SecondDerivPulse : PulseL2 := scalarToVecPulse (h2SecondDerivScalar ψ₂)
theorem h2SecondDerivPulse_def :
    h2SecondDerivPulse ψ₂ = scalarToVecPulse (h2SecondDerivScalar ψ₂) := by rfl
theorem h1ToScalar_h2ToH1 : h1ToScalar (h2ToH1 ψ₂) = h2ToScalar ψ₂ :=
  congrArg BesselPotentialSpace.toLp (inclusion_inclusion _ _ ψ₂)
@[simp] theorem h1ToPulse_h2ToH1 : h1ToPulse (h2ToH1 ψ₂) = h2ToPulse ψ₂ := by
  rw [h1ToPulse_def, h1ToScalar_h2ToH1, h2ToPulse_def]
theorem h1ToScalar_h2DerivH1 : h1ToScalar (h2DerivH1 ψ₂) = h1DerivScalar (h2ToH1 ψ₂) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).injective <| Lp.ext <| by
    dsimp only [h1ToScalar, h2DerivH1]; rw [inclusion_inclusion, h2ToH1_def]
    filter_upwards [fourier_toLp_inclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (derivCLM 2 ψ₂),
      fourier_toLp_derivCLM 2 ψ₂, fourier_toLp_derivCLM 1 (inclusion (by norm_num : (1 : ℝ) ≤ 2)
      ψ₂), fourier_toLp_inclusion (by norm_num : (1 : ℝ) ≤ 2) ψ₂] with ξ h1 h2 h3 h4
    rw [lpFourier_eq, lpFourier_eq]; dsimp only [h1DerivScalar]
    rw [h1, h2, h3, h4, Real.norm_eq_abs, sq_abs, show ((0 : ℝ) - (2 - 1)) / 2 = -1 / 2 by norm_num,
      show ((1 : ℝ) - 2) / 2 = -1 / 2 by norm_num]; simp only [smul_eq_mul]; ring
theorem angularFourier_h2SecondDerivScalar : (angularFourierₗᵢ ℂ (h2SecondDerivScalar ψ₂) : ℝ → ℂ)
    =ᵐ[volume] fun ω : ℝ ↦ (-(ω ^ 2 : ℝ) : ℂ) • (angularFourierₗᵢ ℂ (h2ToScalar ψ₂)) ω := by
  filter_upwards [angularFourier_h1DerivScalar (h2DerivH1 ψ₂),
    angularFourier_h1DerivScalar (h2ToH1 ψ₂)] with ω h1 h2
  rw [h1, h1ToScalar_h2DerivH1, h2, h1ToScalar_h2ToH1, smul_smul]
  congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
end SobolevBridges
end Papers.arxiv_2508_02735
