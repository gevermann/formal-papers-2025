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

public import Papers.arxiv_2508_02735.SplitStep

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-! # Linearizations and Adjoints of the Split-Step Propagator

Directional and $H^1$-Fréchet derivatives of `kerrStep`, `hmeLinearStep`, and `gainStepApprox`
together with their Hilbert-space adjoints (`Props. 5.4, 5.5, 5.6`, `arXiv:2508.02735v1`),
including the $L^2$-Fréchet counterexample for `kerrStep`, Erratum 3 (`VSSIAP23Article.tex:1010`–
`1011`, proof of `\ref{prop:LinKerrTerm}`, missing `\gamma h`), and Erratum 4 (`eq. (5.53)`
missing `h`). -/

public section
noncomputable section
namespace Papers.arxiv_2508_02735
open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace BesselPotentialSpace

section PrivateHelpers

private theorem memLp_fiber {T : ℝ → RealVec2 →L[ℝ] RealVec2} (hTc : Continuous T)
    {M : ℝ} (hM : ∀ x : ℝ, ‖T x‖ ≤ M) (u : PulseL2) : MemLp (fun x ↦ T x (u x)) 2 volume :=
  have hc : Continuous fun p : ℝ × RealVec2 ↦ T p.1 p.2 :=
    (hTc.comp continuous_fst).clm_apply continuous_snd
  (Lp.memLp u).of_le_mul
    (hc.comp_aestronglyMeasurable (measurable_id.aestronglyMeasurable.prodMk
      (Lp.aestronglyMeasurable u)))
    (.of_forall fun x ↦ (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM x)
      (norm_nonneg _)))

private def liftFiberCLM (T : ℝ → RealVec2 →L[ℝ] RealVec2) (hTc : Continuous T) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, ‖T x‖ ≤ M) : PulseL2 →L[ℝ] PulseL2 :=
  let mf := memLp_fiber hTc hM
  LinearMap.mkContinuous {
    toFun := fun u ↦ (mf u).toLp (fun x ↦ T x (u x))
    map_add' := fun u v ↦ ((mf (u + v)).toLp_congr ((mf u).add (mf v)) (by
      filter_upwards [Lp.coeFn_add u v] with x hx; rw [hx, Pi.add_apply, map_add]; rfl)).trans
      ((mf u).toLp_add (mf v))
    map_smul' := fun c u ↦ ((mf (c • u)).toLp_congr ((mf u).const_smul c) (by
      filter_upwards [Lp.coeFn_smul c u] with x hx; rw [hx, Pi.smul_apply, map_smul]; rfl)).trans
      ((mf u).toLp_const_smul c)
  } M fun u ↦ (show ‖(mf u).toLp (fun x ↦ T x (u x))‖ ≤ ‖M • u‖ by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (M • u)) (eLpNorm_mono_ae
      (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [(mf u).coeFn_toLp, Lp.coeFn_smul M u] with x h1 h2
    rw [h1, h2, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM0]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))).trans
    (by rw [norm_smul, Real.norm_of_nonneg hM0])

private theorem coeFn_liftFiberCLM {T : ℝ → RealVec2 →L[ℝ] RealVec2} (hTc : Continuous T)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, ‖T x‖ ≤ M) (u : PulseL2) :
    (liftFiberCLM T hTc hM0 hM u : ℝ → RealVec2) =ᵐ[volume] fun x ↦ T x (u x) :=
  (memLp_fiber hTc hM u).coeFn_toLp

private theorem adjoint_liftFiberCLM {T : ℝ → RealVec2 →L[ℝ] RealVec2} (hTc : Continuous T)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, ‖T x‖ ≤ M) :
    (liftFiberCLM T hTc hM0 hM).adjoint = liftFiberCLM (fun x ↦ (T x).adjoint)
      (ContinuousLinearMap.adjoint.continuous.comp hTc :
        Continuous fun x ↦ (T x).adjoint)
      hM0 (fun x ↦ by
        change ‖(T x).adjoint‖ ≤ M
        rw [LinearIsometryEquiv.norm_map]; exact hM x) := by
  let hTadj : Continuous fun x ↦ (T x).adjoint := ContinuousLinearMap.adjoint.continuous.comp hTc
  symm; rw [eq_adjoint_iff]; intro u v
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_liftFiberCLM hTc hM0 hM v, coeFn_liftFiberCLM
    (T := fun x ↦ (T x).adjoint) hTadj
    hM0 (fun x ↦ by
      change ‖(T x).adjoint‖ ≤ M
      rw [LinearIsometryEquiv.norm_map]; exact hM x) u] with x h1 h2
  rw [h1, h2, adjoint_inner_left]

private theorem coeFn_h1ToPulse_ae_eq_toZeroAtInfty (ψ : H^{1}(ℝ, ℂ)) :
    (h1ToPulse ψ : ℝ → RealVec2) =ᵐ[volume]
      fun x ↦ complexToRealVec (h1ToZeroAtInfty ψ x) := by
  rw [h1ToPulse_def]
  filter_upwards [coeFn_scalarToVecPulse (h1ToScalar ψ),
    coeFn_h1ToScalar_ae_eq_toZeroAtInfty ψ] with x h1 h2
  rw [h1, h2]

private theorem norm_planarJ_vec (y : RealVec2) : ‖planarJ y‖ = ‖y‖ := by
  obtain ⟨z, rfl⟩ := complexToRealVec.surjective y; simp [planarJ_complexToRealVec]

private theorem planarRot_planarJ_comm (θ : ℝ) (y : RealVec2) :
    planarRot θ (planarJ y) = planarJ (planarRot θ y) := by
  rw [planarRot_apply_eq, planarRot_apply_eq, map_add, map_smul, map_smul]

private theorem continuous_kerrStepPointwise (γ h : ℝ) : Continuous (kerrStepPointwise γ h) :=
  (by fun_prop : Continuous fun y : RealVec2 ↦
    Real.cos (γ * ‖y‖ ^ 2 * h) • y + Real.sin (γ * ‖y‖ ^ 2 * h) • planarJ y).congr fun y ↦ by
      rw [kerrStepPointwise_def, planarRot_apply_eq]

private theorem continuous_planarRot_clm {α : Type*} [TopologicalSpace α] {θ : α → ℝ}
    (hθ : Continuous θ) : Continuous fun a ↦
      (planarRot (θ a)).toLinearIsometry.toContinuousLinearMap :=
  continuous_clm_apply.mpr fun w ↦
    (by fun_prop : Continuous fun a ↦
      Real.cos (θ a) • w + Real.sin (θ a) • planarJ w).congr fun a ↦
        (planarRot_apply_eq (θ a) w).symm

private theorem continuous_rankOne_vec {α : Type*} [TopologicalSpace α] {f g : α → RealVec2}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ InnerProductSpace.rankOne ℝ (f a) (g a) :=
  continuous_clm_apply.mpr fun w ↦ by
    simp only [InnerProductSpace.rankOne_apply]; fun_prop

private theorem continuous_clm_comp_vec {α : Type*} [TopologicalSpace α]
    {A B : α → RealVec2 →L[ℝ] RealVec2} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun a ↦ A a ∘L B a :=
  continuous_clm_apply.mpr fun w ↦
    hA.clm_apply (hB.clm_apply (continuous_const : Continuous fun _ : α ↦ w))

private theorem ofReal_norm_sub_le' {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a b : E} {C : ℝ≥0} {C_r : ℝ} {f : F} (h : ‖a‖ + ‖b‖ ≤ C_r * ‖f‖)
    (hCr : (C : ℝ) = C_r := by rfl) : ‖a - b‖ₑ ≤ (C : ℝ≥0∞) * ‖f‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, hCr, ← ENNReal.ofReal_mul
    (hCr ▸ C.2)]
  exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans h)

end PrivateHelpers

/-! ### 1. Proposition 5.4 (`\ref{prop:LinKerrTerm}`, eqs. (5.33)–(5.35)) & Erratum 3:
Linearization of the Kerr Step -/
section LinearKerrStep

/-- Continuous real-linear embedding $H^1(\mathbb{R}, \mathbb{C}) \hookrightarrow
L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def h1ToPulseCLM : H^{1}(ℝ, ℂ) →L[ℝ] PulseL2 :=
  (scalarToVecPulse.toLinearIsometry.toContinuousLinearMap).comp
    ((((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).toContinuousLinearEquiv :
        H^{0}(ℝ, ℂ) →L[ℂ] ScalarPulseL2).comp
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1))).restrictScalars ℝ)

theorem h1ToPulseCLM_def :
    h1ToPulseCLM = (scalarToVecPulse.toLinearIsometry.toContinuousLinearMap).comp
      ((((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).toContinuousLinearEquiv :
          H^{0}(ℝ, ℂ) →L[ℂ] ScalarPulseL2).comp
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1))).restrictScalars ℝ) := by
  rfl

@[simp] theorem h1ToPulseCLM_apply (ψ : H^{1}(ℝ, ℂ)) : h1ToPulseCLM ψ = h1ToPulse ψ := by
  rw [h1ToPulseCLM_def, comp_apply]; change scalarToVecPulse
    ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2) (BesselPotentialSpace.inclusion _ ψ)) = _
  rw [BesselPotentialSpace.toLpₗᵢ_apply, h1ToPulse_def]

private theorem h1ToPulse_add (a b : H^{1}(ℝ, ℂ)) :
    h1ToPulse (a + b) = h1ToPulse a + h1ToPulse b := by
  rw [← h1ToPulseCLM_apply, ← h1ToPulseCLM_apply, ← h1ToPulseCLM_apply, map_add]

private def h2ToPulseCLM : H^{2}(ℝ, ℂ) →L[ℝ] PulseL2 :=
  (scalarToVecPulse.toLinearIsometry.toContinuousLinearMap).comp
    ((((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).toContinuousLinearEquiv :
        H^{0}(ℝ, ℂ) →L[ℂ] ScalarPulseL2).comp
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2))).restrictScalars ℝ)

private theorem h2ToPulseCLM_apply (ψ : H^{2}(ℝ, ℂ)) : h2ToPulseCLM ψ = h2ToPulse ψ := by
  dsimp only [h2ToPulseCLM, comp_apply]
  change scalarToVecPulse
    ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2) (BesselPotentialSpace.inclusion _ ψ)) = _
  rw [BesselPotentialSpace.toLpₗᵢ_apply, h2ToPulse_def]

private def h2SecondDerivPulseCLM : H^{2}(ℝ, ℂ) →L[ℝ] PulseL2 :=
  (scalarToVecPulse.toLinearIsometry.toContinuousLinearMap).comp
    ((((BesselPotentialSpace.toLpₗᵢ ℝ ℂ (1 - 1) 2).toContinuousLinearEquiv :
        H^{1 - 1}(ℝ, ℂ) →L[ℂ] ScalarPulseL2).comp
      ((BesselPotentialSpace.derivCLM 1).comp
        ((BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2 - 1)).comp
          (BesselPotentialSpace.derivCLM 2)))).restrictScalars ℝ)

private theorem h2SecondDerivPulseCLM_apply (ψ : H^{2}(ℝ, ℂ)) :
    h2SecondDerivPulseCLM ψ = h2SecondDerivPulse ψ := by
  dsimp only [h2SecondDerivPulseCLM, comp_apply]
  change scalarToVecPulse ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ (1 - 1) 2)
    (BesselPotentialSpace.derivCLM 1 (BesselPotentialSpace.inclusion _
      (BesselPotentialSpace.derivCLM 2 ψ)))) = _
  rw [BesselPotentialSpace.toLpₗᵢ_apply, h2SecondDerivPulse_def]

/-- Pointwise Fréchet derivative of `kerrStepPointwise γ h` at `y : RealVec2`:
$\mathbf{R}(\gamma \|\mathbf{y}\|^2 h)(\mathbf{u} + 2\gamma h \langle \mathbf{y}, \mathbf{u}
\rangle \mathbf{J}\mathbf{y})$. -/
def linKerrStepPointwise (γ h : ℝ) (y : RealVec2) : RealVec2 →L[ℝ] RealVec2 :=
  (planarRot (γ * ‖y‖ ^ 2 * h)).toLinearIsometry.toContinuousLinearMap ∘L
    (.id ℝ RealVec2 + (2 * γ * h) • InnerProductSpace.rankOne ℝ (planarJ y) y)

theorem linKerrStepPointwise_def (γ h : ℝ) (y : RealVec2) :
    linKerrStepPointwise γ h y =
      (planarRot (γ * ‖y‖ ^ 2 * h)).toLinearIsometry.toContinuousLinearMap ∘L
        (.id ℝ RealVec2 + (2 * γ * h) • InnerProductSpace.rankOne ℝ (planarJ y) y) := by rfl

@[simp] theorem linKerrStepPointwise_zero_step (γ : ℝ) (y : RealVec2) :
    linKerrStepPointwise γ 0 y = .id ℝ RealVec2 := by
  ext v; simp [linKerrStepPointwise_def]

@[simp] theorem linKerrStepPointwise_zero_vec (γ h : ℝ) :
    linKerrStepPointwise γ h 0 = .id ℝ RealVec2 := by
  ext v; simp [linKerrStepPointwise_def]

private theorem linKerrStepPointwise_apply (γ h : ℝ) (y u : RealVec2) :
    linKerrStepPointwise γ h y u = planarRot (γ * ‖y‖ ^ 2 * h)
      (u + (2 * γ * h * ⟪y, u⟫_ℝ) • planarJ y) := by
  simp only [linKerrStepPointwise_def, comp_apply, add_apply, id_apply, smul_apply,
    InnerProductSpace.rankOne_apply, smul_smul, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap]

private theorem continuous_linKerrStepPointwise_vec (γ h : ℝ) :
    Continuous fun z : RealVec2 ↦ linKerrStepPointwise γ h z :=
  continuous_clm_comp_vec
    (continuous_planarRot_clm (by fun_prop : Continuous fun z : RealVec2 ↦ γ * ‖z‖ ^ 2 * h))
    (continuous_const.add ((continuous_rankOne_vec planarJ.continuous continuous_id).const_smul
      (2 * γ * h)))

private theorem continuous_linKerrStepPointwise_of_h1 (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    Continuous fun x : ℝ ↦
      linKerrStepPointwise γ h (complexToRealVec (h1ToZeroAtInfty ψ x)) :=
  (continuous_linKerrStepPointwise_vec γ h).comp
    (complexToRealVec.continuous.comp (h1ToZeroAtInfty ψ).continuous)

private theorem norm_linKerrStepPointwise_le (γ h : ℝ) (y : RealVec2) :
    ‖linKerrStepPointwise γ h y‖ ≤ 1 + 2 * |γ * h| * ‖y‖ ^ 2 := by
  refine opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [linKerrStepPointwise_apply, (planarRot _).norm_map]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, norm_planarJ_vec]
  have hcs := abs_real_inner_le_norm y u
  have hle : |2 * γ * h| * |⟪y, u⟫_ℝ| * ‖y‖ ≤ (2 * |γ * h| * ‖y‖ ^ 2) * ‖u‖ := by
    rw [show |2 * γ * h| = 2 * |γ * h| by rw [mul_assoc, abs_mul, abs_two]]
    calc (2 * |γ * h|) * |⟪y, u⟫_ℝ| * ‖y‖
        ≤ (2 * |γ * h|) * (‖y‖ * ‖u‖) * ‖y‖ := by gcongr
      _ = (2 * |γ * h| * ‖y‖ ^ 2) * ‖u‖ := by ring
  nlinarith [norm_nonneg u]

/-- Linearized Kerr split-step operator $D\mathbf{N}(\boldsymbol{\psi}, h)$ on
$L^2(\mathbb{R}, \mathbb{R}^2)$. -/
def linKerrStep (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) : PulseL2 →L[ℝ] PulseL2 :=
  liftFiberCLM (fun x ↦ linKerrStepPointwise γ h (complexToRealVec (h1ToZeroAtInfty ψ x)))
    (continuous_linKerrStepPointwise_of_h1 γ h ψ)
    (by positivity : 0 ≤ 1 + 2 * |γ * h| * ‖h1ToZeroAtInfty ψ‖ ^ 2)
    (fun x ↦ (norm_linKerrStepPointwise_le γ h _).trans <| by
      gcongr; rw [complexToRealVec.norm_map]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm (h1ToZeroAtInfty ψ) x)

/-- Almost-everywhere evaluation formula for `linKerrStep γ h ψ u`. -/
theorem coeFn_linKerrStep (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) (u : PulseL2) :
    (linKerrStep γ h ψ u : ℝ → RealVec2) =ᵐ[volume]
      fun x ↦ linKerrStepPointwise γ h (h1ToPulse ψ x) (u x) := by
  dsimp only [linKerrStep]
  filter_upwards [coeFn_liftFiberCLM (continuous_linKerrStepPointwise_of_h1 γ h ψ)
    (by positivity : 0 ≤ 1 + 2 * |γ * h| * ‖h1ToZeroAtInfty ψ‖ ^ 2)
    (fun x ↦ (norm_linKerrStepPointwise_le γ h _).trans <| by
      gcongr; rw [complexToRealVec.norm_map]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm (h1ToZeroAtInfty ψ) x) u,
    coeFn_h1ToPulse_ae_eq_toZeroAtInfty ψ] with x h1 h2
  rw [h1, h2]

@[simp] theorem linKerrStep_zero_step (γ : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    linKerrStep γ 0 ψ = .id ℝ PulseL2 :=
  ContinuousLinearMap.ext fun u ↦ Lp.ext <| by
    filter_upwards [coeFn_linKerrStep γ 0 ψ u] with x hx
    rw [hx, linKerrStepPointwise_zero_step, id_apply, id_apply]

@[simp] theorem linKerrStep_zero_pulse (γ h : ℝ) :
    linKerrStep γ h 0 = .id ℝ PulseL2 :=
  ContinuousLinearMap.ext fun u ↦ Lp.ext <| by
    filter_upwards [coeFn_linKerrStep γ h 0 u, coeFn_h1ToPulse_ae_eq_toZeroAtInfty 0]
      with x h1 h2
    simp [h1, h2]

/-- Exact derivative of $\theta(\varepsilon) = \gamma \|y + \varepsilon v\|^2 h$ is
$2 \gamma h \langle y, v\rangle + 2 \varepsilon \gamma h \|v\|^2$, including the $\gamma h$
factor on the quadratic remainder term. -/
theorem hasDerivAt_theta_kerr (γ h ε : ℝ) (y v : RealVec2) :
    HasDerivAt (fun t : ℝ ↦ γ * ‖y + t • v‖ ^ 2 * h)
      (2 * γ * h * ⟪y, v⟫_ℝ + 2 * ε * γ * h * ‖v‖ ^ 2) ε := by
  have hn : HasDerivAt (fun t : ℝ ↦ ‖y + t • v‖ ^ 2) (2 * ⟪y + ε • v, v⟫_ℝ) ε := by
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v ε := by
      simpa using ((hasDerivAt_id ε).smul_const v).const_add y
    simpa [real_inner_comm] using (hline.norm_sq).congr_deriv (by rw [real_inner_comm])
  refine ((hn.const_mul γ).mul_const h).congr_deriv ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring

/-- Refutation of the printed formula $\theta'(\varepsilon) = 2\gamma h\langle y, v\rangle +
2\varepsilon\|v\|^2$ (missing $\gamma h$) whenever $\gamma h \neq 1$, $\varepsilon \neq 0$, and
$v \neq 0$. -/
theorem erratum_theta_deriv_missing_gamma_h {γ h ε : ℝ} (hgh : γ * h ≠ 1) (hε : ε ≠ 0)
    (y : RealVec2) {v : RealVec2} (hv : v ≠ 0) :
    ¬ HasDerivAt (fun t : ℝ ↦ γ * ‖y + t • v‖ ^ 2 * h)
      (2 * γ * h * ⟪y, v⟫_ℝ + 2 * ε * ‖v‖ ^ 2) ε := by
  intro hd
  have heq := hd.unique (hasDerivAt_theta_kerr γ h ε y v)
  have h0 : 2 * ε * (1 - γ * h) * ‖v‖ ^ 2 = 0 := by linarith
  exact absurd (mul_eq_zero.mp h0) (not_or.mpr
    ⟨mul_ne_zero (mul_ne_zero two_ne_zero hε) (sub_ne_zero.mpr hgh.symm),
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)⟩)

/-- Concrete Kim fiber-amplifier witness refuting the missing-$\gamma h$ formula for
$\theta'(\varepsilon)$. -/
theorem exists_witness_theta_deriv_missing_gamma_h :
    ¬ HasDerivAt (fun t : ℝ ↦ (44 / 10000 : ℝ) * ‖(0 : RealVec2) + t • WithLp.toLp 2 ![1, 0]‖ ^ 2 *
        (1 / 100 : ℝ))
      (2 * (44 / 10000 : ℝ) * (1 / 100 : ℝ) * ⟪(0 : RealVec2), WithLp.toLp 2 ![1, 0]⟫_ℝ +
        2 * 1 * ‖(WithLp.toLp 2 ![1, 0] : RealVec2)‖ ^ 2) 1 :=
  erratum_theta_deriv_missing_gamma_h (γ := 44 / 10000) (h := 1 / 100) (ε := 1)
    (by norm_num) one_ne_zero 0 fun h0 ↦ by
      have := congrArg (fun x : RealVec2 ↦ x.ofLp 0) h0; simp at this

/-- Pointwise Fréchet derivative of `kerrStepPointwise γ h` at `y : RealVec2`. -/
theorem hasFDerivAt_kerrStepPointwise (γ h : ℝ) (y : RealVec2) :
    HasFDerivAt (kerrStepPointwise γ h) (linKerrStepPointwise γ h y) y := by
  have hθ : HasFDerivAt (fun z : RealVec2 ↦ γ * ‖z‖ ^ 2 * h) ((2 * γ * h) • innerSL ℝ y) y := by
    refine (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul γ).mul_const h).congr_fderiv
      (ext fun v ↦ ?_)
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have h1 := ((Real.hasDerivAt_cos _).comp_hasFDerivAt y hθ).smul (hasFDerivAt_id y)
  have h2 := ((Real.hasDerivAt_sin _).comp_hasFDerivAt y hθ).smul planarJ.hasFDerivAt
  refine ((h1.add h2).congr_of_eventuallyEq (.of_forall fun z ↦ by
    rw [kerrStepPointwise_def, planarRot_apply_eq]; rfl)).congr_fderiv (ext fun u ↦ ?_)
  simp only [add_apply, smul_apply, smulRight_apply, Function.comp_apply, id_apply, id_eq,
    innerSL_apply_apply, smul_eq_mul, linKerrStepPointwise_apply, planarRot_apply_eq,
    map_add, map_smul, planarJ_planarJ]
  module

private theorem kerr_pointwise_diff_bound (γ h : ℝ) (y v : RealVec2) :
    ‖kerrStepPointwise γ h (y + v) - kerrStepPointwise γ h y - linKerrStepPointwise γ h y v‖ ≤
      (6 * |γ * h| * (‖y‖ + ‖v‖) + 4 * (γ * h) ^ 2 * (‖y‖ + ‖v‖) ^ 3) * ‖v‖ ^ 2 := by
  have hk s : HasDerivAt (fun t : ℝ ↦ kerrStepPointwise γ h (y + t • v))
      (linKerrStepPointwise γ h (y + s • v) v) s :=
    (hasFDerivAt_kerrStepPointwise γ h (y + s • v)).comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const v).const_add y)
  have hcont : Continuous fun s : ℝ ↦
      linKerrStepPointwise γ h (y + s • v) v - linKerrStepPointwise γ h y v :=
    ((continuous_linKerrStepPointwise_vec γ h).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const |>.sub continuous_const
  have hi : (∫ s in (0 : ℝ)..1,
      (linKerrStepPointwise γ h (y + s • v) v - linKerrStepPointwise γ h y v)) =
      kerrStepPointwise γ h (y + v) - kerrStepPointwise γ h y - linKerrStepPointwise γ h y v := by
    have hd s (_ : s ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦
          kerrStepPointwise γ h (y + t • v) - t • linKerrStepPointwise γ h y v)
          (linKerrStepPointwise γ h (y + s • v) v - linKerrStepPointwise γ h y v) s :=
      (hk s).sub (by simpa using (hasDerivAt_id s).smul_const (linKerrStepPointwise γ h y v))
    have him := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
    simpa only [zero_smul, add_zero, sub_zero, one_smul] using him.trans (sub_right_comm _ _ _)
  rw [← hi]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
    (6 * |γ * h| * (‖y‖ + ‖v‖) + 4 * (γ * h) ^ 2 * (‖y‖ + ‖v‖) ^ 3) * ‖v‖ ^ 2)
    fun s hs ↦ ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at hs
  have hs0 : 0 ≤ s := hs.1.le; have hs1 : s ≤ 1 := hs.2
  have hys : ‖y + s • v‖ ≤ ‖y‖ + ‖v‖ := (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; nlinarith [norm_nonneg v])
  set z := y + s • v; set a := γ * ‖z‖ ^ 2 * h; set b := γ * ‖y‖ ^ 2 * h
  have hd_ab : |a - b| ≤ 2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ := by
    have hsq : |‖z‖ ^ 2 - ‖y‖ ^ 2| ≤ (2 * (‖y‖ + ‖v‖)) * ‖v‖ := by
      have hsub : ‖z‖ - ‖y‖ ≤ ‖v‖ := by
        calc ‖z‖ - ‖y‖ ≤ ‖z - y‖ := norm_sub_norm_le z y
          _ = s * ‖v‖ := by simp [z, norm_smul, abs_of_nonneg hs0]
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
      have hsub2 : |‖z‖ - ‖y‖| ≤ ‖v‖ := abs_le.mpr ⟨by
        have h' : ‖y‖ - ‖z‖ ≤ ‖y - z‖ := norm_sub_norm_le y z
        have hn : ‖y - z‖ ≤ ‖v‖ := by
          rw [show y - z = -(s • v) by dsimp only [z]; abel, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg hs0]
          exact mul_le_of_le_one_left (norm_nonneg _) hs1
        linarith, hsub⟩
      rw [show ‖z‖ ^ 2 - ‖y‖ ^ 2 = (‖z‖ + ‖y‖) * (‖z‖ - ‖y‖) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith [hys, norm_nonneg v]) hsub2 (abs_nonneg _) (by positivity)
    rw [show a - b = (γ * h) * (‖z‖ ^ 2 - ‖y‖ ^ 2) by simp only [a, b]; ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)).trans_eq (by ring)
  have hrot (w : RealVec2) : ‖planarRot a w - planarRot b w‖ ≤ |a - b| * ‖w‖ := by
    have hdrv θ (_ : θ ∈ uIcc b a) : HasDerivAt (fun τ ↦ planarRot τ w) (planarJ (planarRot θ w)) θ
        := hasDerivAt_planarRot_apply w θ
    have hcr : Continuous fun θ : ℝ ↦ planarJ (planarRot θ w) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ planarJ (Real.cos θ • w + Real.sin θ • planarJ w)).congr
        fun θ ↦ by rw [← planarRot_apply_eq]
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv (hcr.intervalIntegrable b a)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w‖) fun θ _ ↦ ?_).trans_eq
      (by rw [mul_comm])
    rw [norm_planarJ_vec, (planarRot θ).norm_map]
  have hrank : ‖(2 * γ * h * ⟪z, v⟫_ℝ) • planarJ z - (2 * γ * h * ⟪y, v⟫_ℝ) • planarJ y‖ ≤
      4 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ ^ 2 := by
    have hsplit : (2 * γ * h * ⟪z, v⟫_ℝ) • planarJ z - (2 * γ * h * ⟪y, v⟫_ℝ) • planarJ y =
        (2 * γ * h * (⟪z, v⟫_ℝ - ⟪y, v⟫_ℝ)) • planarJ z + (2 * γ * h * ⟪y, v⟫_ℝ) • planarJ (z - y)
        := by simp only [map_sub]; module
    rw [hsplit]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_planarJ_vec, norm_planarJ_vec, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hzy : ‖z - y‖ ≤ ‖v‖ := by
      simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact mul_le_of_le_one_left (norm_nonneg _) hs1
    have h1 : |2 * γ * h * (⟪z, v⟫_ℝ - ⟪y, v⟫_ℝ)| * ‖z‖ ≤ 2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ ^ 2 := by
      rw [← inner_sub_left, show 2 * γ * h = 2 * (γ * h) by ring, abs_mul, abs_mul, abs_two]
      calc 2 * |γ * h| * |⟪z - y, v⟫_ℝ| * ‖z‖
          ≤ 2 * |γ * h| * (‖z - y‖ * ‖v‖) * (‖y‖ + ‖v‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ 2 * |γ * h| * (‖v‖ * ‖v‖) * (‖y‖ + ‖v‖) := by gcongr
        _ = 2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ ^ 2 := by ring
    have h2 : |2 * γ * h * ⟪y, v⟫_ℝ| * ‖z - y‖ ≤ 2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ ^ 2 := by
      rw [show 2 * γ * h = 2 * (γ * h) by ring, abs_mul, abs_mul, abs_two]
      calc 2 * |γ * h| * |⟪y, v⟫_ℝ| * ‖z - y‖
          ≤ 2 * |γ * h| * (‖y‖ * ‖v‖) * ‖v‖ := by gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ 2 * |γ * h| * ((‖y‖ + ‖v‖) * ‖v‖) * ‖v‖ := by gcongr; linarith [norm_nonneg v]
        _ = 2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ ^ 2 := by ring
    linarith
  have hmain : linKerrStepPointwise γ h z v - linKerrStepPointwise γ h y v =
      (planarRot a v - planarRot b v) + (planarRot a ((2 * γ * h * ⟪z, v⟫_ℝ) • planarJ z -
        (2 * γ * h * ⟪y, v⟫_ℝ) • planarJ y)) + (planarRot a ((2 * γ * h * ⟪y, v⟫_ℝ) • planarJ y) -
        planarRot b ((2 * γ * h * ⟪y, v⟫_ℝ) • planarJ y)) := by
    simp only [linKerrStepPointwise_apply, map_add, map_sub]; module
  rw [hmain]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have ht1 : ‖planarRot a v - planarRot b v‖ ≤ 2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ ^ 2 := by
    calc ‖planarRot a v - planarRot b v‖ ≤ |a - b| * ‖v‖ := hrot v
      _ ≤ (2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hd_ab (norm_nonneg _)
      _ = 2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ ^ 2 := by ring
  have ht2 : ‖planarRot a ((2 * γ * h * ⟪z, v⟫_ℝ) • planarJ z -
      (2 * γ * h * ⟪y, v⟫_ℝ) • planarJ y)‖ ≤ 4 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ ^ 2 := by
    rw [(planarRot a).norm_map]; exact hrank
  have ht3 : ‖planarRot a ((2 * γ * h * ⟪y, v⟫_ℝ) • planarJ y) -
      planarRot b ((2 * γ * h * ⟪y, v⟫_ℝ) • planarJ y)‖ ≤
      4 * (γ * h) ^ 2 * (‖y‖ + ‖v‖) ^ 3 * ‖v‖ ^ 2 := by
    refine (hrot _).trans ?_
    rw [norm_smul, norm_planarJ_vec, Real.norm_eq_abs, show 2 * γ * h = 2 * (γ * h) by ring,
      abs_mul, abs_mul, abs_two]
    have hhy : |a - b| * (2 * |γ * h| * |⟪y, v⟫_ℝ| * ‖y‖) ≤
        (2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖) * (2 * |γ * h| * (‖y‖ * ‖v‖) * ‖y‖) := by
      gcongr; exact abs_real_inner_le_norm _ _
    have hsq : |γ * h| * |γ * h| = (γ * h) ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
    have hyb : ‖y‖ ≤ ‖y‖ + ‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
    calc |a - b| * (2 * |γ * h| * |⟪y, v⟫_ℝ| * ‖y‖)
        ≤ 2 * |γ * h| * (‖y‖ + ‖v‖) * ‖v‖ * (2 * |γ * h| * (‖y‖ * ‖v‖) * ‖y‖) := hhy
      _ = 4 * (|γ * h| * |γ * h|) * (‖y‖ + ‖v‖) * ‖y‖ * ‖y‖ * ‖v‖ ^ 2 := by ring
      _ ≤ 4 * (γ * h) ^ 2 * (‖y‖ + ‖v‖) * (‖y‖ + ‖v‖) * (‖y‖ + ‖v‖) * ‖v‖ ^ 2 := by
          rw [hsq]; gcongr
      _ = 4 * (γ * h) ^ 2 * (‖y‖ + ‖v‖) ^ 3 * ‖v‖ ^ 2 := by ring
  linarith

private theorem kerr_pointwise_lip_bound (γ h Mψ : ℝ) (hMψ : 0 ≤ Mψ) {y : RealVec2}
    (hy : ‖y‖ ≤ Mψ) (v : RealVec2) :
    ‖kerrStepPointwise γ h (y + v) - kerrStepPointwise γ h y‖ ≤
      (1 + 2 * Mψ + 2 * |γ * h| * (Mψ + 1) ^ 2) * ‖v‖ := by
  by_cases hv : ‖v‖ ≤ 1
  · have hk s : HasDerivAt (fun t : ℝ ↦ kerrStepPointwise γ h (y + t • v))
        (linKerrStepPointwise γ h (y + s • v) v) s :=
      (hasFDerivAt_kerrStepPointwise γ h (y + s • v)).comp_hasDerivAt s
        (by simpa using ((hasDerivAt_id s).smul_const v).const_add y)
    have hcont : Continuous fun s : ℝ ↦ linKerrStepPointwise γ h (y + s • v) v :=
      ((continuous_linKerrStepPointwise_vec γ h).comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    rw [← show (∫ s in (0 : ℝ)..1, linKerrStepPointwise γ h (y + s • v) v) =
        kerrStepPointwise γ h (y + v) - kerrStepPointwise γ h y by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hk s)
        (hcont.intervalIntegrable 0 1)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        (1 + 2 * Mψ + 2 * |γ * h| * (Mψ + 1) ^ 2) * ‖v‖) fun s hs ↦ ?_).trans_eq (by simp)
    rw [uIoc_of_le zero_le_one] at hs
    have hys : ‖y + s • v‖ ≤ Mψ + 1 := (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
      nlinarith [hy, hv, hs.2, norm_nonneg v])
    have h1 := (le_opNorm (linKerrStepPointwise γ h (y + s • v)) v).trans
      (mul_le_mul_of_nonneg_right (norm_linKerrStepPointwise_le γ h _) (norm_nonneg v))
    have hsq : ‖y + s • v‖ ^ 2 ≤ (Mψ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hys 2
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    nlinarith [abs_nonneg (γ * h), hMψ, hsq]
  · have hv1 : 1 < ‖v‖ := lt_of_not_ge hv
    have h1 : ‖kerrStepPointwise γ h (y + v)‖ ≤ ‖v‖ + Mψ := by
      rw [norm_kerrStepPointwise]; exact (norm_add_le y v).trans (by linarith)
    have h2 : ‖kerrStepPointwise γ h y‖ ≤ Mψ := by rw [norm_kerrStepPointwise]; exact hy
    have h3 : ‖kerrStepPointwise γ h (y + v) - kerrStepPointwise γ h y‖ ≤ ‖v‖ + 2 * Mψ :=
      (norm_sub_le _ _).trans (by linarith)
    have h2m : 2 * Mψ ≤ 2 * Mψ * ‖v‖ := le_mul_of_one_le_right (by positivity) hv1.le
    have hnn : 0 ≤ 2 * |γ * h| * (Mψ + 1) ^ 2 * ‖v‖ := by positivity
    linarith

/-- Directional (Gâteaux) $L^2$ derivative of `kerrStep γ h` at any $H^1(\mathbb{R}, \mathbb{C})$
pulse in every direction `u : PulseL2`. -/
theorem hasDerivAt_kerrStep (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) (u : PulseL2) :
    HasDerivAt (fun ε : ℝ ↦ kerrStep γ h (h1ToPulse ψ + ε • u)) (linKerrStep γ h ψ u) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  simp only [zero_add, zero_smul, add_zero]
  let p := h1ToPulse ψ
  let q (ε x : ℝ) := ε⁻¹ • (kerrStepPointwise γ h (p x + ε • u x) - kerrStepPointwise γ h (p x))
  let rhs x := linKerrStepPointwise γ h (p x) (u x)
  have hae_q (ε : ℝ) : (↑(ε⁻¹ • (kerrStep γ h (p + ε • u) - kerrStep γ h p)) : ℝ → RealVec2)
      =ᵐ[volume] q ε := by
    filter_upwards [Lp.coeFn_smul ε⁻¹ (kerrStep γ h (p + ε • u) - kerrStep γ h p),
      Lp.coeFn_sub (kerrStep γ h (p + ε • u)) (kerrStep γ h p), coeFn_kerrStep γ h (p + ε • u),
      coeFn_kerrStep γ h p, Lp.coeFn_add p (ε • u), Lp.coeFn_smul ε u] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h5, Pi.add_apply, h6, Pi.smul_apply, h4]
  rw [tendsto_congr' (.of_forall fun ε ↦ eLpNorm_congr_ae ((hae_q ε).sub (coeFn_linKerrStep γ h ψ
    u)))]
  set Mψ := ‖h1ToZeroAtInfty ψ‖
  set C_lip : ℝ := (1 + 2 * Mψ + 2 * |γ * h| * (Mψ + 1) ^ 2) + (1 + 2 * |γ * h| * Mψ ^ 2)
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top (.of_forall fun ε ↦
    ((((continuous_kerrStepPointwise γ h).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable p).add ((Lp.aestronglyMeasurable u).const_smul ε))).sub
      ((continuous_kerrStepPointwise γ h).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable p))).const_smul ε⁻¹)) (Lp.memLp u) (C := ⟨C_lip, by positivity⟩)
      ?_ (.of_forall fun x ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [norm_h1ToPulse_ae_le ψ] with x hx
    refine ofReal_norm_sub_le' (C_r := C_lip) ?_
    have hq : ‖q ε x‖ ≤ (1 + 2 * Mψ + 2 * |γ * h| * (Mψ + 1) ^ 2) * ‖u x‖ := by
      dsimp only [q]; rw [norm_smul, Real.norm_eq_abs, abs_inv]
      refine (mul_le_mul_of_nonneg_left (kerr_pointwise_lip_bound γ h Mψ (norm_nonneg _) hx
        (ε • u x)) (by positivity)).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs, mul_left_comm |ε|⁻¹, ← mul_assoc |ε|⁻¹ |ε|,
        inv_mul_cancel₀ (abs_ne_zero.mpr hε), one_mul]
    have hr : ‖rhs x‖ ≤ (1 + 2 * |γ * h| * Mψ ^ 2) * ‖u x‖ :=
      (le_opNorm (linKerrStepPointwise γ h (p x)) (u x)).trans
        (mul_le_mul_of_nonneg_right ((norm_linKerrStepPointwise_le γ h _).trans
          (by gcongr)) (norm_nonneg _))
    linarith
  · have hline : HasDerivAt (fun t : ℝ ↦ p x + t • u x) (u x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u x)).const_add (p x)
    have hpt := (hasFDerivAt_kerrStepPointwise γ h (p x)).comp_hasDerivAt_of_eq 0 hline
      (by simp)
    rw [hasDerivAt_iff_tendsto_slope_zero] at hpt
    exact hpt.congr fun ε ↦ by simp only [q, Function.comp_apply, zero_add, zero_smul,
      add_zero]

/-- Full Fréchet differentiability of `fun φ : H^{1}(ℝ, ℂ) ↦ kerrStep γ h (h1ToPulse φ)`
on the Sobolev $H^1$ domain. -/
theorem hasFDerivAt_kerrStep_h1 (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    HasFDerivAt (fun φ : H^{1}(ℝ, ℂ) ↦ kerrStep γ h (h1ToPulse φ))
      ((linKerrStep γ h ψ).comp h1ToPulseCLM) ψ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set C_s := ‖BesselPotentialSpace.toZeroAtInftyCLM
    (by simp : (Module.finrank ℝ ℝ : ℝ) < 2 * 1) (F := ℂ)‖
  set C_p := ‖h1ToPulseCLM‖
  set Mψ := ‖h1ToZeroAtInfty ψ‖
  set K₀ : ℝ := (6 * |γ * h| * (Mψ + C_s) + 4 * (γ * h) ^ 2 * (Mψ + C_s) ^ 3) * C_s * C_p
  have hle : ∀ δ ∈ Metric.ball (0 : H^{1}(ℝ, ℂ)) 1,
      ‖kerrStep γ h (h1ToPulse (ψ + δ)) - kerrStep γ h (h1ToPulse ψ) -
        ((linKerrStep γ h ψ).comp h1ToPulseCLM) δ‖ ≤ K₀ * ‖δ‖ ^ 2 := by
    intro δ hδ
    have hδ1 : ‖δ‖ ≤ 1 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hδ).le
    have hMδ : ∀ x : ℝ, ‖complexToRealVec (h1ToZeroAtInfty δ x)‖ ≤ C_s * ‖δ‖ := fun x ↦ by
      rw [complexToRealVec.norm_map]
      exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (h1ToZeroAtInfty δ) x).trans
        ((BesselPotentialSpace.toZeroAtInftyCLM _).le_opNorm δ)
    have hae : ∀ᵐ x ∂volume, ‖(kerrStep γ h (h1ToPulse (ψ + δ)) - kerrStep γ h (h1ToPulse ψ) -
        linKerrStep γ h ψ (h1ToPulse δ)) x‖ ≤
        ((6 * |γ * h| * (Mψ + C_s) + 4 * (γ * h) ^ 2 * (Mψ + C_s) ^ 3) * (C_s * ‖δ‖)) *
          ‖h1ToPulse δ x‖ := by
      rw [h1ToPulse_add]
      filter_upwards [Lp.coeFn_sub (kerrStep γ h (h1ToPulse ψ + h1ToPulse δ) -
          kerrStep γ h (h1ToPulse ψ)) (linKerrStep γ h ψ (h1ToPulse δ)),
        Lp.coeFn_sub (kerrStep γ h (h1ToPulse ψ + h1ToPulse δ)) (kerrStep γ h (h1ToPulse ψ)),
        coeFn_kerrStep γ h (h1ToPulse ψ + h1ToPulse δ), coeFn_kerrStep γ h (h1ToPulse ψ),
        coeFn_linKerrStep γ h ψ (h1ToPulse δ),
        Lp.coeFn_add (h1ToPulse ψ) (h1ToPulse δ),
        coeFn_h1ToPulse_ae_eq_toZeroAtInfty ψ,
        coeFn_h1ToPulse_ae_eq_toZeroAtInfty δ] with x h1 h2 h3 h4 h5 ha h7 h8
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, ha, Pi.add_apply, h4, h5, h7, h8]
      set y := complexToRealVec (h1ToZeroAtInfty ψ x)
      set v := complexToRealVec (h1ToZeroAtInfty δ x)
      have hy : ‖y‖ ≤ Mψ := by
        rw [complexToRealVec.norm_map]
        exact ZeroAtInftyContinuousMap.norm_coe_le_norm (h1ToZeroAtInfty ψ) x
      have hv : ‖v‖ ≤ C_s := (hMδ x).trans (mul_le_of_le_one_right (norm_nonneg _) hδ1)
      have hkb := kerr_pointwise_diff_bound γ h y v
      calc ‖kerrStepPointwise γ h (y + v) - kerrStepPointwise γ h y -
            linKerrStepPointwise γ h y v‖
          ≤ (6 * |γ * h| * (‖y‖ + ‖v‖) + 4 * (γ * h) ^ 2 * (‖y‖ + ‖v‖) ^ 3) *
              (‖v‖ * ‖v‖) := by simpa only [sq] using hkb
        _ ≤ (6 * |γ * h| * (Mψ + C_s) + 4 * (γ * h) ^ 2 * (Mψ + C_s) ^ 3) *
              ((C_s * ‖δ‖) * ‖v‖) := by gcongr; exact hMδ x
        _ = ((6 * |γ * h| * (Mψ + C_s) + 4 * (γ * h) ^ 2 * (Mψ + C_s) ^ 3) * (C_s * ‖δ‖)) *
              ‖v‖ := by ring
    have hn : ‖kerrStep γ h (h1ToPulse (ψ + δ)) - kerrStep γ h (h1ToPulse ψ) -
        ((linKerrStep γ h ψ).comp h1ToPulseCLM) δ‖ ≤
        ‖((6 * |γ * h| * (Mψ + C_s) + 4 * (γ * h) ^ 2 * (Mψ + C_s) ^ 3) * (C_s * ‖δ‖)) •
          h1ToPulse δ‖ := by
      simp only [comp_apply, h1ToPulseCLM_apply]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hae, Lp.coeFn_smul ((6 * |γ * h| * (Mψ + C_s) +
        4 * (γ * h) ^ 2 * (Mψ + C_s) ^ 3) * (C_s * ‖δ‖)) (h1ToPulse δ)] with x hx hs
      rw [hs, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact hx
    refine hn.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← h1ToPulseCLM_apply]
    have hpd : ‖h1ToPulseCLM δ‖ ≤ C_p * ‖δ‖ := h1ToPulseCLM.le_opNorm δ
    calc (6 * |γ * h| * (Mψ + C_s) + 4 * (γ * h) ^ 2 * (Mψ + C_s) ^ 3) * (C_s * ‖δ‖) *
          ‖h1ToPulseCLM δ‖
        ≤ (6 * |γ * h| * (Mψ + C_s) + 4 * (γ * h) ^ 2 * (Mψ + C_s) ^ 3) * (C_s * ‖δ‖) *
            (C_p * ‖δ‖) := by gcongr
      _ = K₀ * ‖δ‖ ^ 2 := by dsimp only [K₀]; ring
  have hsq : (fun δ : H^{1}(ℝ, ℂ) ↦ K₀ * ‖δ‖ ^ 2) =o[𝓝 0] fun δ : H^{1}(ℝ, ℂ) ↦ δ := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hc' : ∀ᶠ δ : H^{1}(ℝ, ℂ) in 𝓝 0, ‖δ‖ * K₀ ≤ c := by
      have h0 : Tendsto (fun δ : H^{1}(ℝ, ℂ) ↦ ‖δ‖ * K₀) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm.tendsto (0 : H^{1}(ℝ, ℂ))).mul_const K₀
      exact h0.eventually (Iic_mem_nhds hc)
    filter_upwards [hc'] with δ hδ
    rw [Real.norm_of_nonneg (by positivity)]
    calc K₀ * ‖δ‖ ^ 2 = (‖δ‖ * K₀) * ‖δ‖ := by ring
      _ ≤ c * ‖δ‖ := by gcongr
  have hbo : (fun δ : H^{1}(ℝ, ℂ) ↦ kerrStep γ h (h1ToPulse (ψ + δ)) -
      kerrStep γ h (h1ToPulse ψ) - ((linKerrStep γ h ψ).comp h1ToPulseCLM) δ)
      =O[𝓝 0] (fun δ : H^{1}(ℝ, ℂ) ↦ K₀ * ‖δ‖ ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : H^{1}(ℝ, ℂ)) zero_lt_one] with δ hδ
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact hle δ hδ
  exact hbo.trans_isLittleO hsq

/-- Failure of $L^2 \to L^2$ Fréchet differentiability of `kerrStep γ h` at `ψ = 0` whenever
$\gamma h \neq 0$ (spike counterexample of amplitude $\sqrt{\pi / |\gamma h|}$ on
$[0, \varepsilon]$). -/
theorem not_hasFDerivAt_kerrStep_L2 {γ h : ℝ} (hγh : γ * h ≠ 0) :
    ¬ HasFDerivAt (kerrStep γ h) (linKerrStep γ h 0) (h1ToPulse 0) := by
  intro hf
  have h0p : h1ToPulse (0 : H^{1}(ℝ, ℂ)) = 0 := by
    rw [h1ToPulse_def]
    change scalarToVecPulse (BesselPotentialSpace.toLp (BesselPotentialSpace.inclusion _ 0)) = 0
    rw [map_zero, BesselPotentialSpace.toLp_zero, map_zero]
  rw [h0p, linKerrStep_zero_pulse, hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds] at hf
  obtain ⟨δ, hδ, hball⟩ := hf 1 zero_lt_one
  let a : ℝ := Real.sqrt (Real.pi / |γ * h|)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos (abs_pos.mpr hγh))
  let e_vec : RealVec2 := WithLp.toLp 2 ![a, 0]
  have he_norm : ‖e_vec‖ = a := by
    rw [← sq_eq_sq₀ (norm_nonneg _) ha.le, PiLp.norm_sq_eq_of_L2]
    simp [e_vec, Fin.sum_univ_two]
  have he_sq : ‖e_vec‖ ^ 2 = Real.pi / |γ * h| := by
    rw [he_norm]; exact Real.sq_sqrt (div_pos Real.pi_pos (abs_pos.mpr hγh)).le
  let ε : ℝ := min 1 ((δ / (2 * a)) ^ 2)
  have hε : 0 < ε := lt_min zero_lt_one (sq_pos_of_pos (div_pos hδ (by positivity)))
  let e : PulseL2 := indicatorConstLp 2 measurableSet_Icc (by simp : volume (Icc (0 : ℝ) ε) ≠ ∞)
    e_vec
  have he_L2 : ‖e‖ = a * Real.sqrt ε := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, he_norm, Measure.real,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofNat,
      ← Real.sqrt_eq_rpow, mul_comm]
  have he_pos : 0 < ‖e‖ := by rw [he_L2]; exact mul_pos ha (Real.sqrt_pos.mpr hε)
  have he_lt : ‖e‖ < δ := by
    rw [he_L2, show δ = a * (δ / a) by field_simp [ha.ne']]
    refine mul_lt_mul_of_pos_left ?_ ha
    rw [Real.sqrt_lt' (div_pos hδ ha)]
    exact (min_le_right _ _).trans_lt (by
      rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hsq : 0 < (δ / a) ^ 2 := by positivity
      calc δ ^ 2 / (4 * a ^ 2) = (δ / a) ^ 2 / 4 := by rw [div_pow]; ring
        _ < (δ / a) ^ 2 := by linarith)
  have hk_neg : kerrStep γ h e = -e := Lp.ext <| by
    have hrot : planarRot (γ * ‖e_vec‖ ^ 2 * h) e_vec = -e_vec := by
      have hθ : γ * ‖e_vec‖ ^ 2 * h = Real.pi ∨ γ * ‖e_vec‖ ^ 2 * h = -Real.pi := by
        rw [he_sq]
        rcases lt_or_gt_of_ne hγh with hlt | hgt
        · right; rw [abs_of_neg hlt]; field_simp [hlt.ne]; rw [div_self hγh]
        · left; rw [abs_of_pos hgt]; field_simp [hgt.ne']; rw [div_self hγh]
      rcases hθ with hθ | hθ <;> rw [hθ, planarRot_apply_eq] <;> simp [Real.cos_pi, Real.sin_pi]
    filter_upwards [coeFn_kerrStep γ h e, Lp.coeFn_neg e,
      (indicatorConstLp_coeFn : (e : ℝ → RealVec2) =ᵐ[volume] _)] with x h1 h2 h3
    rw [h1, h2, Pi.neg_apply, h3]
    by_cases hx : x ∈ Icc (0 : ℝ) ε
    · rw [Set.indicator_of_mem hx, kerrStepPointwise_def, hrot]
    · rw [Set.indicator_of_notMem hx, kerrStepPointwise_zero_vec, neg_zero]
  have hlt := hball (by simpa [dist_zero_right] using he_lt)
  rw [dist_zero_right, sub_zero, kerrStep_zero, sub_zero, id_apply, hk_neg,
    show (-e - e : PulseL2) = (-2 : ℝ) • e by module, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs (-2 : ℝ), abs_neg, abs_two,
    mul_left_comm, inv_mul_cancel₀ he_pos.ne', mul_one] at hlt
  linarith

private theorem continuous_kerrEvolvedLinM2Fiber (γ s : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    Continuous fun x : ℝ ↦
      (2 * γ) • InnerProductSpace.rankOne ℝ
        (planarJ (kerrStepPointwise γ s (complexToRealVec (h1ToZeroAtInfty ψ x))))
        (kerrStepPointwise γ s (complexToRealVec (h1ToZeroAtInfty ψ x))) := by
  have hq : Continuous fun x : ℝ ↦
      kerrStepPointwise γ s (complexToRealVec (h1ToZeroAtInfty ψ x)) :=
    (continuous_kerrStepPointwise γ s).comp
      (complexToRealVec.continuous.comp (h1ToZeroAtInfty ψ).continuous)
  exact (continuous_rankOne_vec (planarJ.continuous.comp hq) hq).const_smul (2 * γ)

private theorem norm_kerrEvolvedLinM2Fiber_le (γ s : ℝ) (ψ : H^{1}(ℝ, ℂ)) (x : ℝ) :
    ‖(2 * γ) • InnerProductSpace.rankOne ℝ
        (planarJ (kerrStepPointwise γ s (complexToRealVec (h1ToZeroAtInfty ψ x))))
        (kerrStepPointwise γ s (complexToRealVec (h1ToZeroAtInfty ψ x)))‖ ≤
      2 * |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2 := by
  rw [norm_smul, InnerProductSpace.norm_rankOne, norm_planarJ_vec,
    norm_kerrStepPointwise, Real.norm_eq_abs, abs_mul, abs_two, ← sq, complexToRealVec.norm_map]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (ZeroAtInftyContinuousMap.norm_coe_le_norm (h1ToZeroAtInfty ψ) x) 2) (by positivity)

/-- Evolved rank-two Kerr linearization operator $\mathcal{M}_2(\boldsymbol{\psi}_s)$ along the
Kerr flow $\boldsymbol{\psi}_s = \mathbf{R}(\gamma \|\boldsymbol{\psi}\|^2 s)\boldsymbol{\psi}$. -/
def kerrEvolvedLinM2 (γ s : ℝ) (ψ : H^{1}(ℝ, ℂ)) : PulseL2 →L[ℝ] PulseL2 :=
  liftFiberCLM (fun x ↦
    (2 * γ) • InnerProductSpace.rankOne ℝ
      (planarJ (kerrStepPointwise γ s (complexToRealVec (h1ToZeroAtInfty ψ x))))
      (kerrStepPointwise γ s (complexToRealVec (h1ToZeroAtInfty ψ x))))
    (continuous_kerrEvolvedLinM2Fiber γ s ψ)
    (by positivity : 0 ≤ 2 * |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2)
    (norm_kerrEvolvedLinM2Fiber_le γ s ψ)

/-- Almost-everywhere evaluation formula for `kerrEvolvedLinM2`. -/
theorem coeFn_kerrEvolvedLinM2 (γ s : ℝ) (ψ : H^{1}(ℝ, ℂ)) (u : PulseL2) :
    (kerrEvolvedLinM2 γ s ψ u : ℝ → RealVec2) =ᵐ[volume]
      fun x ↦ (2 * γ * ⟪kerrStep γ s (h1ToPulse ψ) x, u x⟫_ℝ) •
        planarJ (kerrStep γ s (h1ToPulse ψ) x) := by
  dsimp only [kerrEvolvedLinM2]
  filter_upwards [coeFn_liftFiberCLM (continuous_kerrEvolvedLinM2Fiber γ s ψ)
      (by positivity : 0 ≤ 2 * |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2)
      (norm_kerrEvolvedLinM2Fiber_le γ s ψ) u,
    coeFn_kerrStep γ s (h1ToPulse ψ), coeFn_h1ToPulse_ae_eq_toZeroAtInfty ψ] with x h1 h2 h3
  rw [h1, smul_apply, InnerProductSpace.rankOne_apply, smul_smul, h2, h3]

@[simp] theorem kerrEvolvedLinM2_zero (γ : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    kerrEvolvedLinM2 γ 0 ψ = kerrLinM2 γ ψ := by
  ext1 u; apply Lp.ext
  filter_upwards [coeFn_kerrEvolvedLinM2 γ 0 ψ u, coeFn_kerrLinM2 γ ψ u] with x h1 h2
  rw [h1, h2, kerrStep_zero_step]

/-- Linearized Kerr propagator satisfies `∂_s (linKerrStep γ s ψ u₀) =
kerrLinM1 γ ψ (linKerrStep γ s ψ u₀) + kerrEvolvedLinM2 γ s ψ (linKerrStep γ s ψ u₀)`. -/
theorem hasDerivAt_linKerrStep_ode (γ s : ℝ) (ψ : H^{1}(ℝ, ℂ)) (u₀ : PulseL2) :
    HasDerivAt (fun τ : ℝ ↦ linKerrStep γ τ ψ u₀)
      (kerrLinM1 γ ψ (linKerrStep γ s ψ u₀) +
        kerrEvolvedLinM2 γ s ψ (linKerrStep γ s ψ u₀)) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  let p := h1ToPulse ψ
  let q (ε x : ℝ) := ε⁻¹ • (linKerrStepPointwise γ (s + ε) (p x) (u₀ x) -
    linKerrStepPointwise γ s (p x) (u₀ x))
  let rhs (τ x : ℝ) := (γ * ‖p x‖ ^ 2) • planarJ (linKerrStepPointwise γ τ (p x) (u₀ x)) +
    (2 * γ * ⟪p x, u₀ x⟫_ℝ) • planarJ (kerrStepPointwise γ τ (p x))
  have hae_q (ε : ℝ) : (↑(ε⁻¹ • (linKerrStep γ (s + ε) ψ u₀ - linKerrStep γ s ψ u₀)) :
      ℝ → RealVec2) =ᵐ[volume] q ε := by
    filter_upwards [Lp.coeFn_smul ε⁻¹ (linKerrStep γ (s + ε) ψ u₀ - linKerrStep γ s ψ u₀),
      Lp.coeFn_sub (linKerrStep γ (s + ε) ψ u₀) (linKerrStep γ s ψ u₀),
      coeFn_linKerrStep γ (s + ε) ψ u₀, coeFn_linKerrStep γ s ψ u₀] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4]
  have hae_rhs : (↑(kerrLinM1 γ ψ (linKerrStep γ s ψ u₀) +
      kerrEvolvedLinM2 γ s ψ (linKerrStep γ s ψ u₀)) : ℝ → RealVec2) =ᵐ[volume] rhs s := by
    filter_upwards [Lp.coeFn_add (kerrLinM1 γ ψ (linKerrStep γ s ψ u₀))
        (kerrEvolvedLinM2 γ s ψ (linKerrStep γ s ψ u₀)),
      coeFn_kerrLinM1 γ ψ (linKerrStep γ s ψ u₀), coeFn_linKerrStep γ s ψ u₀,
      coeFn_kerrEvolvedLinM2 γ s ψ (linKerrStep γ s ψ u₀),
      coeFn_kerrStep γ s p] with x ha h1 hl h2 hk
    rw [ha, Pi.add_apply, h1, hl, h2, hl, hk]
    have hin : ⟪kerrStepPointwise γ s (p x), linKerrStepPointwise γ s (p x) (u₀ x)⟫_ℝ =
        ⟪p x, u₀ x⟫_ℝ := by
      rw [kerrStepPointwise_def, linKerrStepPointwise_apply, (planarRot _).inner_map_map,
        inner_add_right, real_inner_smul_right, real_inner_comm (planarJ (p x)) (p x),
        inner_planarJ_self, mul_zero, add_zero]
    rw [hin]
  rw [tendsto_congr' (.of_forall fun ε ↦ eLpNorm_congr_ae ((hae_q ε).sub hae_rhs))]
  set Mψ := ‖h1ToZeroAtInfty ψ‖
  set M_ode : ℝ := |γ| * Mψ ^ 2 * (1 + 2 * |γ| * Mψ ^ 2 * (|s| + 1)) + 2 * |γ| * Mψ ^ 2
  set C_b : ℝ := 2 * M_ode
  have hpt : ∀ x τ, HasDerivAt (fun t : ℝ ↦ linKerrStepPointwise γ t (p x) (u₀ x)) (rhs τ x) τ
      := fun x τ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ u₀ x + (2 * γ * t * ⟪p x, u₀ x⟫_ℝ) • planarJ (p x))
        ((2 * γ * ⟪p x, u₀ x⟫_ℝ) • planarJ (p x)) τ :=
      (((by simpa using (hasDerivAt_id τ).const_mul (2 * γ) :
        HasDerivAt (fun t : ℝ ↦ 2 * γ * t) (2 * γ) τ).mul_const ⟪p x, u₀ x⟫_ℝ).smul_const
        (planarJ (p x))).const_add (u₀ x)
    have hJlin : HasDerivAt (fun t : ℝ ↦ planarJ (u₀ x + (2 * γ * t * ⟪p x, u₀ x⟫_ℝ) •
        planarJ (p x))) (planarJ ((2 * γ * ⟪p x, u₀ x⟫_ℝ) • planarJ (p x))) τ :=
      planarJ.hasFDerivAt.comp_hasDerivAt τ hlin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (γ * ‖p x‖ ^ 2 * t))
        (-Real.sin (γ * ‖p x‖ ^ 2 * τ) * (γ * ‖p x‖ ^ 2)) τ :=
      (Real.hasDerivAt_cos _).comp τ (by simpa using (hasDerivAt_id τ).const_mul (γ * ‖p x‖ ^ 2))
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (γ * ‖p x‖ ^ 2 * t))
        (Real.cos (γ * ‖p x‖ ^ 2 * τ) * (γ * ‖p x‖ ^ 2)) τ :=
      (Real.hasDerivAt_sin _).comp τ (by simpa using (hasDerivAt_id τ).const_mul (γ * ‖p x‖ ^ 2))
    refine (((hcos.smul hlin).add (hsin.smul hJlin)).congr_of_eventuallyEq (.of_forall fun t ↦ by
      rw [linKerrStepPointwise_apply, planarRot_apply_eq]; rfl)).congr_deriv ?_
    simp only [rhs, linKerrStepPointwise_apply, kerrStepPointwise_def, planarRot_apply_eq,
      map_add, map_neg, map_smul, smul_add, smul_neg, planarJ_planarJ]
    module
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top (.of_forall fun ε ↦ by
    have hm (t : ℝ) : AEStronglyMeasurable (fun x ↦ linKerrStepPointwise γ t (p x) (u₀ x)) volume
        := by
      have hc : Continuous fun z : (RealVec2 →L[ℝ] RealVec2) × RealVec2 ↦ z.1 z.2 :=
        continuous_fst.clm_apply continuous_snd
      have hm_op : AEStronglyMeasurable
          (fun x ↦ linKerrStepPointwise γ t (complexToRealVec (h1ToZeroAtInfty ψ x))) volume :=
        (continuous_linKerrStepPointwise_of_h1 γ t ψ).comp_aestronglyMeasurable
          measurable_id.aestronglyMeasurable
      exact (hc.comp_aestronglyMeasurable (hm_op.prodMk (Lp.aestronglyMeasurable u₀))).congr (by
        filter_upwards [coeFn_h1ToPulse_ae_eq_toZeroAtInfty ψ] with x hx; simp [p, hx])
    exact ((hm (s + ε)).sub (hm s)).const_smul ε⁻¹) (Lp.memLp u₀) (C := ⟨C_b, by positivity⟩) ?_
      (.of_forall fun x ↦ by simpa [hasDerivAt_iff_tendsto_slope_zero, q] using hpt x s)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (sub_one_lt 0) (zero_lt_one))] with ε hε hε1
  have hεabs : |ε| ≤ 1 := (abs_lt.mpr ⟨by linarith [hε1.1], hε1.2⟩).le
  filter_upwards [norm_h1ToPulse_ae_le ψ] with x hx
  refine ofReal_norm_sub_le' (C_r := C_b) ?_
  have hr τ (hτ : |τ| ≤ |s| + 1) : ‖rhs τ x‖ ≤ M_ode * ‖u₀ x‖ := by
    dsimp only [rhs]
    refine (norm_add_le _ _).trans ?_
    have hl1 : ‖(γ * ‖p x‖ ^ 2) • planarJ (linKerrStepPointwise γ τ (p x) (u₀ x))‖ ≤
        |γ| * Mψ ^ 2 * (1 + 2 * |γ| * Mψ ^ 2 * (|s| + 1)) * ‖u₀ x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_sq, norm_planarJ_vec]
      have hlp := (le_opNorm (linKerrStepPointwise γ τ (p x)) (u₀ x)).trans
        (mul_le_mul_of_nonneg_right (norm_linKerrStepPointwise_le γ τ (p x)) (norm_nonneg _))
      have hnb : 1 + 2 * |γ * τ| * ‖p x‖ ^ 2 ≤ 1 + 2 * |γ| * Mψ ^ 2 * (|s| + 1) := by
        rw [abs_mul]
        calc 1 + 2 * (|γ| * |τ|) * ‖p x‖ ^ 2
            ≤ 1 + 2 * (|γ| * (|s| + 1)) * Mψ ^ 2 := by gcongr
          _ = 1 + 2 * |γ| * Mψ ^ 2 * (|s| + 1) := by ring
      have hlp2 : ‖linKerrStepPointwise γ τ (p x) (u₀ x)‖ ≤
          (1 + 2 * |γ| * Mψ ^ 2 * (|s| + 1)) * ‖u₀ x‖ :=
        hlp.trans (mul_le_mul_of_nonneg_right hnb (norm_nonneg _))
      calc |γ| * ‖p x‖ ^ 2 * ‖linKerrStepPointwise γ τ (p x) (u₀ x)‖
          ≤ |γ| * Mψ ^ 2 * ((1 + 2 * |γ| * Mψ ^ 2 * (|s| + 1)) * ‖u₀ x‖) := by gcongr
        _ = _ := by ring
    have hl2 : ‖(2 * γ * ⟪p x, u₀ x⟫_ℝ) • planarJ (kerrStepPointwise γ τ (p x))‖ ≤
        2 * |γ| * Mψ ^ 2 * ‖u₀ x‖ := by
      rw [norm_smul, Real.norm_eq_abs, norm_planarJ_vec, norm_kerrStepPointwise,
        show 2 * γ * ⟪p x, u₀ x⟫_ℝ = 2 * γ * ⟪p x, u₀ x⟫_ℝ by rfl, abs_mul, abs_mul, abs_two]
      calc 2 * |γ| * |⟪p x, u₀ x⟫_ℝ| * ‖p x‖
          ≤ 2 * |γ| * (‖p x‖ * ‖u₀ x‖) * ‖p x‖ := by gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ 2 * |γ| * (Mψ * ‖u₀ x‖) * Mψ := by gcongr
        _ = 2 * |γ| * Mψ ^ 2 * ‖u₀ x‖ := by ring
    dsimp only [M_ode]; linarith
  have hcr : Continuous fun τ : ℝ ↦ rhs τ x := by
    have hp1 : Continuous fun τ : ℝ ↦ linKerrStepPointwise γ τ (p x) (u₀ x) := by
      simp only [linKerrStepPointwise_apply]
      exact ((by fun_prop : Continuous fun τ : ℝ ↦ Real.cos (γ * ‖p x‖ ^ 2 * τ) •
        (u₀ x + (2 * γ * τ * ⟪p x, u₀ x⟫_ℝ) • planarJ (p x)) +
        Real.sin (γ * ‖p x‖ ^ 2 * τ) • planarJ (u₀ x + (2 * γ * τ * ⟪p x, u₀ x⟫_ℝ) •
          planarJ (p x))).congr fun τ ↦ (planarRot_apply_eq _ _).symm)
    have hp2 : Continuous fun τ : ℝ ↦ kerrStepPointwise γ τ (p x) := by
      simp only [kerrStepPointwise_def]
      exact (by fun_prop : Continuous fun τ : ℝ ↦ Real.cos (γ * ‖p x‖ ^ 2 * τ) • p x +
        Real.sin (γ * ‖p x‖ ^ 2 * τ) • planarJ (p x)).congr fun τ ↦
          (planarRot_apply_eq _ _).symm
    exact show Continuous fun τ : ℝ ↦ (γ * ‖p x‖ ^ 2) •
        planarJ (linKerrStepPointwise γ τ (p x) (u₀ x)) +
        (2 * γ * ⟪p x, u₀ x⟫_ℝ) • planarJ (kerrStepPointwise γ τ (p x)) from
      ((planarJ.continuous.comp hp1).const_smul (γ * ‖p x‖ ^ 2)).add
        ((planarJ.continuous.comp hp2).const_smul (2 * γ * ⟪p x, u₀ x⟫_ℝ))
  have hmvt := (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_ode * ‖u₀ x‖)
    fun τ hτ ↦ hr τ (by
      have hτ' := uIoc_subset_uIcc hτ
      rcases mem_uIcc.mp hτ' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith [abs_le.mp hεabs, neg_abs_le s, le_abs_self s],
          by linarith [abs_le.mp hεabs, neg_abs_le s, le_abs_self s]⟩)).trans_eq
    (by simp : (M_ode * ‖u₀ x‖) * |s + ε - s| = M_ode * ‖u₀ x‖ * |ε|)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hpt x τ)
    (hcr.intervalIntegrable s (s + ε))] at hmvt
  have hq : ‖q ε x‖ ≤ M_ode * ‖u₀ x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    exact (mul_le_mul_of_nonneg_left hmvt (by positivity)).trans_eq
      (by field_simp [abs_ne_zero.mpr hε])
  have hrs := hr s (by linarith [abs_nonneg s])
  dsimp only [C_b]; linarith

end LinearKerrStep

/-! ### 2. Proposition 5.5 (`\ref{prop:LinHMELinearTerm}`, eqs. (5.36)–(5.40)) & Remark
(eqs. (5.41)–(5.43)): Linearization of the HME Linear Step -/
section LinearHMELinearStep

/-- First gain derivative factor $dg/du = -2 g^2 / (g_0 E_{\mathrm{sat}})$. -/
def dgdu (g₀ E_sat : ℝ) (ψ : H^{2}(ℝ, ℂ)) : ℝ :=
  -2 * g₀ * saturableGain 1 E_sat (h2ToPulse ψ) ^ 2 / E_sat

theorem dgdu_def (g₀ E_sat : ℝ) (ψ : H^{2}(ℝ, ℂ)) :
    dgdu g₀ E_sat ψ =
      -2 * g₀ * saturableGain 1 E_sat (h2ToPulse ψ) ^ 2 / E_sat := by rfl

theorem dgdu_gain_form {g₀ E_sat : ℝ} (hg₀ : g₀ ≠ 0) (hE : 0 < E_sat) (ψ : H^{2}(ℝ, ℂ)) :
    dgdu g₀ E_sat ψ = -2 * (saturableGain g₀ E_sat (h2ToPulse ψ)) ^ 2 / (g₀ * E_sat) := by
  have h1 : 1 + pulseEnergy (h2ToPulse ψ) / E_sat ≠ 0 := by
    have := pulseEnergy_nonneg (h2ToPulse ψ); positivity
  rw [dgdu_def, saturableGain_def, saturableGain_def]; field_simp [hg₀, hE.ne', h1]

/-- Directional inner-product form of the gain-derivative variation $\partial g_2 / \partial u
\cdot \mathbf{u}$. -/
def dg2du (g₀ E_sat Ω_g : ℝ) (ψ : H^{2}(ℝ, ℂ)) (u : PulseL2) : ℝ :=
  let g := saturableGain g₀ E_sat (h2ToPulse ψ)
  let s := saturableGain 1 E_sat (h2ToPulse ψ)
  (-2 * s / E_sat) * (2 * g ^ 2 * ⟪filterOpK Ω_g ψ, u⟫_ℝ +
    3 * g * ⟪filterOpK Ω_g ψ, h2ToPulse ψ⟫_ℝ * (dgdu g₀ E_sat ψ * ⟪h2ToPulse ψ, u⟫_ℝ))

theorem dg2du_def (g₀ E_sat Ω_g : ℝ) (ψ : H^{2}(ℝ, ℂ)) (u : PulseL2) :
    dg2du g₀ E_sat Ω_g ψ u =
      let g := saturableGain g₀ E_sat (h2ToPulse ψ)
      let s := saturableGain 1 E_sat (h2ToPulse ψ)
      (-2 * s / E_sat) * (2 * g ^ 2 * ⟪filterOpK Ω_g ψ, u⟫_ℝ +
        3 * g * ⟪filterOpK Ω_g ψ, h2ToPulse ψ⟫_ℝ *
          (dgdu g₀ E_sat ψ * ⟪h2ToPulse ψ, u⟫_ℝ)) := by rfl

theorem dg2du_gain_form {g₀ E_sat : ℝ} (hg₀ : g₀ ≠ 0) (hE : 0 < E_sat) (Ω_g : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) (u : PulseL2) :
    dg2du g₀ E_sat Ω_g ψ u =
      let g := saturableGain g₀ E_sat (h2ToPulse ψ)
      (-2 * g / (g₀ * E_sat)) * (2 * g ^ 2 * ⟪filterOpK Ω_g ψ, u⟫_ℝ +
        3 * g * ⟪filterOpK Ω_g ψ, h2ToPulse ψ⟫_ℝ *
          (dgdu g₀ E_sat ψ * ⟪h2ToPulse ψ, u⟫_ℝ)) := by
  have h1 : 1 + pulseEnergy (h2ToPulse ψ) / E_sat ≠ 0 := by
    have := pulseEnergy_nonneg (h2ToPulse ψ); positivity
  rw [dg2du_def]; dsimp only
  congr 1; simp only [saturableGain_def]; field_simp [hg₀, hE.ne', h1]

/-- Exact match with the raw second-derivative form including the skew-symmetric
`2 * ⟪ψ, L ψ⟫` term. -/
theorem dg2du_eq_raw (g₀ E_sat Ω_g β : ℝ) (ψ : H^{2}(ℝ, ℂ)) (u : PulseL2) :
    dg2du g₀ E_sat Ω_g ψ u =
      let g := saturableGain g₀ E_sat (h2ToPulse ψ)
      let s := saturableGain 1 E_sat (h2ToPulse ψ)
      (-2 * s / E_sat) * (2 * g ^ 2 * ⟪filterOpK Ω_g ψ, u⟫_ℝ +
        (3 * g * ⟪filterOpK Ω_g ψ, h2ToPulse ψ⟫_ℝ + 2 * ⟪h2ToPulse ψ, dispOpL β ψ⟫_ℝ) *
          (dgdu g₀ E_sat ψ * ⟪h2ToPulse ψ, u⟫_ℝ)) := by
  simp only [dg2du_def, inner_dispOpL_self, mul_zero, add_zero]

/-- Linearized half-step gain functional $dG_{\mathrm{approx}}(u) = \frac{h}{2}\bigl(\frac{dg}{du}
\langle \boldsymbol{\psi}, \mathbf{u}\rangle + \frac{h}{4} \frac{dg_2}{du}\cdot\mathbf{u}\bigr)$.
-/
def dGduApprox (g₀ E_sat Ω_g h : ℝ) (ψ : H^{2}(ℝ, ℂ)) : PulseL2 →L[ℝ] ℝ :=
  let g := saturableGain g₀ E_sat (h2ToPulse ψ)
  let s := saturableGain 1 E_sat (h2ToPulse ψ)
  (h / 2) • (dgdu g₀ E_sat ψ • innerSL ℝ (h2ToPulse ψ) +
    (h / 4) • ((-2 * s / E_sat) •
      ((3 * g * ⟪filterOpK Ω_g ψ, h2ToPulse ψ⟫_ℝ * dgdu g₀ E_sat ψ) • innerSL ℝ (h2ToPulse ψ) +
        (2 * g ^ 2) • innerSL ℝ (filterOpK Ω_g ψ))))

theorem dGduApprox_def (g₀ E_sat Ω_g h : ℝ) (ψ : H^{2}(ℝ, ℂ)) (u : PulseL2) :
    dGduApprox g₀ E_sat Ω_g h ψ u =
      (h / 2) * (dgdu g₀ E_sat ψ * ⟪h2ToPulse ψ, u⟫_ℝ +
        (h / 4) * dg2du g₀ E_sat Ω_g ψ u) := by
  simp only [dGduApprox, dg2du_def, dgdu_def, smul_apply, add_apply, innerSL_apply_apply,
    smul_eq_mul]
  ring

/-- Linearized HME linear-filtering / dispersion propagator:
$\mathbf{P}_G(\mathbf{u}) + \mathrm{rankOne}(\mathbf{P}_G \mathcal{K}\boldsymbol{\psi},
dG/du)$. -/
def linHMELinearStep (G_val τ : ℝ) (dGdu_op : PulseL2 →L[ℝ] ℝ) (Ω_g β : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) : PulseL2 →L[ℝ] PulseL2 :=
  hmeLinearStep G_val τ Ω_g β +
    InnerProductSpace.rankOne ℝ (hmeLinearStep G_val τ Ω_g β (filterOpK Ω_g ψ))
      ((InnerProductSpace.toDual ℝ PulseL2).symm dGdu_op)

theorem linHMELinearStep_def (G_val τ : ℝ) (dGdu_op : PulseL2 →L[ℝ] ℝ) (Ω_g β : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) :
    linHMELinearStep G_val τ dGdu_op Ω_g β ψ =
      hmeLinearStep G_val τ Ω_g β +
        InnerProductSpace.rankOne ℝ (hmeLinearStep G_val τ Ω_g β (filterOpK Ω_g ψ))
          ((InnerProductSpace.toDual ℝ PulseL2).symm dGdu_op) := by rfl

/-- Angular-frequency representation of `linHMELinearStep`. -/
theorem angularFourier_linHMELinearStep {G_val : ℝ} (hG : 0 ≤ G_val) (τ : ℝ)
    (dGdu_op : PulseL2 →L[ℝ] ℝ) {Ω_g : ℝ} (hΩ : Ω_g ≠ 0) (β : ℝ) (ψ : H^{2}(ℝ, ℂ))
    (u : PulseL2) :
    (pulseToFourier (linHMELinearStep G_val τ dGdu_op Ω_g β ψ u) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ hmeLinearStepSymbol G_val τ Ω_g β ω *
        ((pulseToFourier u) ω + (dGdu_op u * filterSymbolA Ω_g ω : ℝ) *
          (angularFourierₗᵢ ℂ (h2ToScalar ψ)) ω) := by
  simp only [linHMELinearStep_def, add_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.toDual_symm_apply, map_add, pulseToFourier.map_smul]
  filter_upwards [Lp.coeFn_add (pulseToFourier (hmeLinearStep G_val τ Ω_g β u))
      (dGdu_op u • pulseToFourier (hmeLinearStep G_val τ Ω_g β (filterOpK Ω_g ψ))),
    Lp.coeFn_smul (dGdu_op u) (pulseToFourier (hmeLinearStep G_val τ Ω_g β (filterOpK Ω_g ψ))),
    angularFourier_hmeLinearStep hG τ Ω_g β u,
    angularFourier_hmeLinearStep hG τ Ω_g β (filterOpK Ω_g ψ),
    angularFourier_filterOpK hΩ ψ] with ω ha hsm hu hk hf
  rw [ha, Pi.add_apply, hsm, Pi.smul_apply, hu, hk, pulseToFourier_apply (filterOpK Ω_g ψ), hf]
  simp only [smul_eq_mul, Complex.real_smul]; push_cast; ring

private theorem h2ToPulse_add (a b : H^{2}(ℝ, ℂ)) :
    h2ToPulse (a + b) = h2ToPulse a + h2ToPulse b := by
  rw [← h2ToPulseCLM_apply, ← h2ToPulseCLM_apply, ← h2ToPulseCLM_apply, map_add]

private theorem h2ToPulse_smul (r : ℝ) (a : H^{2}(ℝ, ℂ)) :
    h2ToPulse (r • a) = r • h2ToPulse a := by
  rw [← h2ToPulseCLM_apply, ← h2ToPulseCLM_apply, map_smul]

private theorem h2SecondDerivPulse_add (a b : H^{2}(ℝ, ℂ)) :
    h2SecondDerivPulse (a + b) = h2SecondDerivPulse a + h2SecondDerivPulse b := by
  rw [← h2SecondDerivPulseCLM_apply, ← h2SecondDerivPulseCLM_apply,
    ← h2SecondDerivPulseCLM_apply, map_add]

private theorem h2SecondDerivPulse_smul (r : ℝ) (a : H^{2}(ℝ, ℂ)) :
    h2SecondDerivPulse (r • a) = r • h2SecondDerivPulse a := by
  rw [← h2SecondDerivPulseCLM_apply, ← h2SecondDerivPulseCLM_apply, map_smul]

/-- Directional derivative of `saturableGain` along `ψ + s • u`. -/
theorem hasDerivAt_saturableGain_dir {g₀ E_sat : ℝ} (hE : 0 < E_sat)
    (ψ : H^{2}(ℝ, ℂ)) (u : PulseL2) :
    HasDerivAt (fun s : ℝ ↦ saturableGain g₀ E_sat (h2ToPulse ψ + s • u))
      (dgdu g₀ E_sat ψ * ⟪h2ToPulse ψ, u⟫_ℝ) 0 := by
  have hl : HasDerivAt (fun s : ℝ ↦ h2ToPulse ψ + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (h2ToPulse ψ)
  refine ((hasFDerivAt_saturableGain (g₀ := g₀) hE (h2ToPulse ψ)).comp_hasDerivAt_of_eq 0
    hl (by simp)).congr_deriv ?_
  have h1 : 1 + pulseEnergy (h2ToPulse ψ) / E_sat ≠ 0 := by
    have := pulseEnergy_nonneg (h2ToPulse ψ); positivity
  rw [saturableGainFDerivCLM_apply, dgdu_def, saturableGain_def]
  field_simp [hE.ne', h1]

/-- Directional derivative of `gainDeriv` along `ψ + s • v`. -/
theorem hasDerivAt_gainDeriv_dir {g₀ E_sat Ω_g β : ℝ} (hE : 0 < E_sat) (hΩ : Ω_g ≠ 0)
    (ψ v : H^{2}(ℝ, ℂ)) :
    HasDerivAt (fun s : ℝ ↦ gainDeriv g₀ E_sat Ω_g β (ψ + s • v))
      (dg2du g₀ E_sat Ω_g ψ (h2ToPulse v)) 0 := by
  have hg : HasDerivAt (fun s : ℝ ↦ saturableGain 1 E_sat (h2ToPulse (ψ + s • v)))
      (dgdu 1 E_sat ψ * ⟪h2ToPulse ψ, h2ToPulse v⟫_ℝ) 0 :=
    (hasDerivAt_saturableGain_dir (g₀ := 1) hE ψ (h2ToPulse v)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by dsimp only; rw [h2ToPulse_add, h2ToPulse_smul])
  have hK : HasDerivAt (fun s : ℝ ↦ ⟪h2ToPulse (ψ + s • v), filterOpK Ω_g (ψ + s • v)⟫_ℝ)
      (2 * ⟪filterOpK Ω_g ψ, h2ToPulse v⟫_ℝ) 0 := by
    have hK_add (a b : H^{2}(ℝ, ℂ)) : filterOpK Ω_g (a + b) = filterOpK Ω_g a + filterOpK Ω_g b :=
      by simp only [filterOpK_def hΩ, h2ToPulse_add, h2SecondDerivPulse_add, smul_add]; module
    have hK_smul (r : ℝ) (a : H^{2}(ℝ, ℂ)) : filterOpK Ω_g (r • a) = r • filterOpK Ω_g a := by
      simp only [filterOpK_def hΩ, h2ToPulse_smul, h2SecondDerivPulse_smul]; module
    have hp : ∀ s : ℝ, ⟪h2ToPulse (ψ + s • v), filterOpK Ω_g (ψ + s • v)⟫_ℝ =
        ⟪h2ToPulse ψ, filterOpK Ω_g ψ⟫_ℝ + (2 * ⟪filterOpK Ω_g ψ, h2ToPulse v⟫_ℝ) * s +
        ⟪h2ToPulse v, filterOpK Ω_g v⟫_ℝ * s ^ 2 := by
      intro s
      have hsym : ⟪h2ToPulse ψ, filterOpK Ω_g v⟫_ℝ = ⟪filterOpK Ω_g ψ, h2ToPulse v⟫_ℝ :=
        (inner_filterOpK_eq hΩ ψ v).symm
      rw [h2ToPulse_add, h2ToPulse_smul, hK_add, hK_smul]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hsym, real_inner_comm (h2ToPulse v) (filterOpK Ω_g ψ)]
      ring
    have hpoly : HasDerivAt (fun s : ℝ ↦ ⟪h2ToPulse ψ, filterOpK Ω_g ψ⟫_ℝ +
        (2 * ⟪filterOpK Ω_g ψ, h2ToPulse v⟫_ℝ) * s + ⟪h2ToPulse v, filterOpK Ω_g v⟫_ℝ * s ^ 2)
        (2 * ⟪filterOpK Ω_g ψ, h2ToPulse v⟫_ℝ) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ⟪h2ToPulse ψ, filterOpK Ω_g ψ⟫_ℝ +
          (2 * ⟪filterOpK Ω_g ψ, h2ToPulse v⟫_ℝ) * s)
          (2 * ⟪filterOpK Ω_g ψ, h2ToPulse v⟫_ℝ) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪filterOpK Ω_g ψ, h2ToPulse v⟫_ℝ)).const_add
          ⟪h2ToPulse ψ, filterOpK Ω_g ψ⟫_ℝ).congr_deriv (by simp)
      have hsq : HasDerivAt (fun s : ℝ ↦ ⟪h2ToPulse v, filterOpK Ω_g v⟫_ℝ * s ^ 2) 0 0 :=
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ⟪h2ToPulse v, filterOpK Ω_g v⟫_ℝ).congr_deriv
          (by simp)
      exact (hlin.add hsq).congr_deriv (add_zero _)
    exact hpoly.congr_of_eventuallyEq (.of_forall hp)
  have heq : ∀ s : ℝ, gainDeriv g₀ E_sat Ω_g β (ψ + s • v) =
      (-2 * g₀ ^ 2 / E_sat) * (saturableGain 1 E_sat (h2ToPulse (ψ + s • v)) ^ 3 *
        ⟪h2ToPulse (ψ + s • v), filterOpK Ω_g (ψ + s • v)⟫_ℝ) := by
    intro s
    have h1 : 1 + pulseEnergy (h2ToPulse (ψ + s • v)) / E_sat ≠ 0 := by
      have := pulseEnergy_nonneg (h2ToPulse (ψ + s • v)); positivity
    rw [gainDeriv_eq_inner hΩ, saturableGain_def, saturableGain_def]
    field_simp [hE.ne', h1]
  have hcub := ((hg.pow 3).mul hK).const_mul (-2 * g₀ ^ 2 / E_sat)
  refine (hcub.congr_of_eventuallyEq (.of_forall fun s ↦ by
    simp only [Pi.mul_apply, Pi.pow_apply]; exact heq s)).congr_deriv ?_
  have h0p : h2ToPulse (ψ + (0 : ℝ) • v) = h2ToPulse ψ := by
    rw [h2ToPulse_add, h2ToPulse_smul, zero_smul, add_zero]
  have h0k : filterOpK Ω_g (ψ + (0 : ℝ) • v) = filterOpK Ω_g ψ := by
    rw [filterOpK_def hΩ, h2ToPulse_add, h2ToPulse_smul, h2SecondDerivPulse_add,
      h2SecondDerivPulse_smul, zero_smul, zero_smul, add_zero, add_zero, ← filterOpK_def hΩ]
  have hg1 : saturableGain g₀ E_sat (h2ToPulse ψ) =
      g₀ * saturableGain 1 E_sat (h2ToPulse ψ) := by
    rw [saturableGain_def, saturableGain_def]; ring
  simp only [Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, h0p, h0k, dg2du_def, dgdu_def, hg1,
    real_inner_comm (h2ToPulse ψ) (filterOpK Ω_g ψ)]
  ring

/-- Exact directional derivative of `gainStepApprox` equals `dGduApprox`. -/
theorem hasDerivAt_gainStepApprox_dir {g₀ E_sat Ω_g β : ℝ} (hE : 0 < E_sat) (hΩ : Ω_g ≠ 0)
    (h : ℝ) (ψ v : H^{2}(ℝ, ℂ)) :
    HasDerivAt (fun s : ℝ ↦ gainStepApprox g₀ E_sat Ω_g β (ψ + s • v) h)
      (dGduApprox g₀ E_sat Ω_g h ψ (h2ToPulse v)) 0 := by
  have hg := hasDerivAt_saturableGain_dir (g₀ := g₀) hE ψ (h2ToPulse v)
  have hg' : HasDerivAt (fun s : ℝ ↦ saturableGain g₀ E_sat (h2ToPulse (ψ + s • v)))
      (dgdu g₀ E_sat ψ * ⟪h2ToPulse ψ, h2ToPulse v⟫_ℝ) 0 :=
    hg.congr_of_eventuallyEq (.of_forall fun s ↦ by dsimp only; rw [h2ToPulse_add, h2ToPulse_smul])
  have hd2 := hasDerivAt_gainDeriv_dir (g₀ := g₀) (β := β) hE hΩ ψ v
  refine (((hg'.add (hd2.const_mul (h / 4))).const_mul (h / 2)).congr_of_eventuallyEq
    (.of_forall fun s ↦ by simp only [Pi.add_apply, gainStepApprox_def])).congr_deriv ?_
  rw [dGduApprox_def]

/-- Directional derivative of `hmeLinearStep (G_fun s) τ Ω_g β (h2ToPulse ψ + (s - s₀) • v)`
at `s₀`. -/
theorem hasDerivAt_hmeLinearStep_wrt_psi {G_fun : ℝ → ℝ} {g_val s₀ τ Ω_g β : ℝ}
    (hΩ : Ω_g ≠ 0) (hG : HasDerivAt G_fun g_val s₀) (hGnonneg : ∀ᶠ s in 𝓝 s₀, 0 ≤ G_fun s)
    (dGdu_op : PulseL2 →L[ℝ] ℝ) (ψ : H^{2}(ℝ, ℂ)) (v : PulseL2)
    (hv : dGdu_op v = g_val) :
    HasDerivAt (fun s ↦ hmeLinearStep (G_fun s) τ Ω_g β (h2ToPulse ψ + (s - s₀) • v))
      (linHMELinearStep (G_fun s₀) τ dGdu_op Ω_g β ψ v) s₀ := by
  have hpath : HasDerivAt (fun s ↦ hmeLinearStep (G_fun s) τ Ω_g β (h2ToPulse ψ))
      (hmeLinearStep (G_fun s₀) τ Ω_g β (g_val • filterOpK Ω_g ψ)) s₀ := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_hmeLinearStep_h2 hΩ hG (hasDerivAt_const s₀ τ) hGnonneg ψ
  have hlin : HasDerivAt (fun s ↦ hmeLinearStep (G_fun s) τ Ω_g β ((s - s₀) • v))
      (hmeLinearStep (G_fun s₀) τ Ω_g β v) s₀ := by
    have hsm : ∀ s : ℝ, hmeLinearStep (G_fun s) τ Ω_g β ((s - s₀) • v) =
        (s - s₀) • hmeLinearStep (G_fun s) τ Ω_g β v := fun s ↦ map_smul _ _ _
    have hc : ContinuousAt (fun s ↦ hmeLinearStep (G_fun s) τ Ω_g β v) s₀ :=
      continuousAt_hmeLinearStep hG.continuousAt continuousAt_const hGnonneg v
    have hder : HasDerivAt (fun s : ℝ ↦ (s - s₀) • hmeLinearStep (G_fun s) τ Ω_g β v)
        (hmeLinearStep (G_fun s₀) τ Ω_g β v) s₀ := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have ht : Tendsto (fun t : ℝ ↦ hmeLinearStep (G_fun (s₀ + t)) τ Ω_g β v)
          (𝓝[≠] (0 : ℝ)) (𝓝 (hmeLinearStep (G_fun s₀) τ Ω_g β v)) :=
        hc.tendsto.comp (((continuousAt_const.add continuousAt_id :
          ContinuousAt (fun t : ℝ ↦ s₀ + t) 0).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
            (by simp))
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht0
      simp only [sub_self, zero_smul, sub_zero, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ ht0, one_smul]
    exact hder.congr_of_eventuallyEq (.of_forall fun s ↦ hsm s)
  refine ((hpath.add hlin).congr_of_eventuallyEq (.of_forall fun s ↦
    map_add _ _ _)).congr_deriv ?_
  simp only [linHMELinearStep_def, add_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.toDual_symm_apply, hv, map_smul, add_comm]

end LinearHMELinearStep

/-! ### 3. Proposition 5.6 (eqs. (5.52)–(5.58)) & Erratum 4: Adjoint Linearized Split-Step
Propagators -/
section AdjointSplitStep

private theorem continuous_adjointLinKerrFiber (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    Continuous fun x : ℝ ↦
      (linKerrStepPointwise γ h (complexToRealVec (h1ToZeroAtInfty ψ x))).adjoint :=
  ContinuousLinearMap.adjoint.continuous.comp (continuous_linKerrStepPointwise_of_h1 γ h ψ)

private theorem norm_adjointLinKerrFiber_le (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) (x : ℝ) :
    ‖(linKerrStepPointwise γ h (complexToRealVec (h1ToZeroAtInfty ψ x))).adjoint‖ ≤
      1 + 2 * |γ * h| * ‖h1ToZeroAtInfty ψ‖ ^ 2 := by
  rw [LinearIsometryEquiv.norm_map]
  exact (norm_linKerrStepPointwise_le γ h _).trans <| by
    gcongr; rw [complexToRealVec.norm_map]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm (h1ToZeroAtInfty ψ) x

/-- Hilbert-space adjoint of `linKerrStep γ h ψ` (repaired with step-size factor `h`). -/
def adjointLinKerrStep (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) : PulseL2 →L[ℝ] PulseL2 :=
  liftFiberCLM (fun x ↦ (linKerrStepPointwise γ h (complexToRealVec (h1ToZeroAtInfty ψ x))).adjoint)
    (continuous_adjointLinKerrFiber γ h ψ)
    (by positivity : 0 ≤ 1 + 2 * |γ * h| * ‖h1ToZeroAtInfty ψ‖ ^ 2)
    (norm_adjointLinKerrFiber_le γ h ψ)

/-- Almost-everywhere evaluation formula for `adjointLinKerrStep`. -/
theorem coeFn_adjointLinKerrStep (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) (u : PulseL2) :
    (adjointLinKerrStep γ h ψ u : ℝ → RealVec2) =ᵐ[volume]
      fun x ↦ (linKerrStepPointwise γ h (h1ToPulse ψ x)).adjoint (u x) := by
  dsimp only [adjointLinKerrStep]
  filter_upwards [coeFn_liftFiberCLM (continuous_adjointLinKerrFiber γ h ψ)
      (by positivity : 0 ≤ 1 + 2 * |γ * h| * ‖h1ToZeroAtInfty ψ‖ ^ 2)
      (norm_adjointLinKerrFiber_le γ h ψ) u,
    coeFn_h1ToPulse_ae_eq_toZeroAtInfty ψ] with x h1 h2
  rw [h1, h2]

@[simp] theorem adjoint_linKerrStep (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    (linKerrStep γ h ψ).adjoint = adjointLinKerrStep γ h ψ :=
  adjoint_liftFiberCLM _ _ _

private theorem adjoint_linKerrStepPointwise_eq (γ h : ℝ) (y : RealVec2) :
    (linKerrStepPointwise γ h y).adjoint =
      (.id ℝ RealVec2 + (2 * γ * h) • InnerProductSpace.rankOne ℝ y (planarJ y)) ∘L
        (planarRot (-(γ * ‖y‖ ^ 2 * h))).toLinearIsometry.toContinuousLinearMap := by
  rw [linKerrStepPointwise_def, adjoint_comp, adjoint_planarRot, map_add, adjoint_id, map_smulₛₗ,
    RCLike.conj_to_real, InnerProductSpace.adjoint_rankOne]

/-- Explicit `(I - 2γ h ψ ψ^T J) R(-γ‖ψ‖² h)` evaluation of `adjointLinKerrStep`. -/
theorem coeFn_adjointLinKerrStep_matrix_form (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) (v : PulseL2) :
    (adjointLinKerrStep γ h ψ v : ℝ → RealVec2) =ᵐ[volume] fun x ↦
      let y := h1ToPulse ψ x
      let w := planarRot (-(γ * ‖y‖ ^ 2 * h)) (v x)
      w + (2 * γ * h * ⟪planarJ y, w⟫_ℝ) • y := by
  filter_upwards [coeFn_adjointLinKerrStep γ h ψ v] with x hx
  rw [hx, adjoint_linKerrStepPointwise_eq]
  simp only [comp_apply, add_apply, id_apply, smul_apply, InnerProductSpace.rankOne_apply,
    smul_smul, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, mul_assoc]

private def paperAdjointLinKerrFiber (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) (x : ℝ) :
    RealVec2 →L[ℝ] RealVec2 :=
  (.id ℝ RealVec2 + (2 * γ) • InnerProductSpace.rankOne ℝ
      (complexToRealVec (h1ToZeroAtInfty ψ x))
      (planarJ (complexToRealVec (h1ToZeroAtInfty ψ x)))) ∘L
    (planarRot (-(γ * ‖complexToRealVec (h1ToZeroAtInfty ψ x)‖ ^ 2 *
      h))).toLinearIsometry.toContinuousLinearMap

private theorem continuous_paperAdjointLinKerrFiber (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    Continuous (paperAdjointLinKerrFiber γ h ψ) := by
  have hy : Continuous fun x : ℝ ↦ complexToRealVec (h1ToZeroAtInfty ψ x) :=
    complexToRealVec.continuous.comp (h1ToZeroAtInfty ψ).continuous
  exact continuous_clm_comp_vec
    (continuous_const.add
      ((continuous_rankOne_vec hy (planarJ.continuous.comp hy)).const_smul (2 * γ)))
    (continuous_planarRot_clm (by fun_prop : Continuous fun x : ℝ ↦
      -(γ * ‖complexToRealVec (h1ToZeroAtInfty ψ x)‖ ^ 2 * h)))

private theorem norm_paperAdjointLinKerrFiber_le (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) (x : ℝ) :
    ‖paperAdjointLinKerrFiber γ h ψ x‖ ≤ 1 + 2 * |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2 := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set y := complexToRealVec (h1ToZeroAtInfty ψ x)
  set w := planarRot (-(γ * ‖y‖ ^ 2 * h)) v
  have hw : ‖w‖ = ‖v‖ := (planarRot _).norm_map v
  have hy : ‖y‖ ≤ ‖h1ToZeroAtInfty ψ‖ := by
    rw [complexToRealVec.norm_map]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm (h1ToZeroAtInfty ψ) x
  change ‖w + (2 * γ) • (⟪planarJ y, w⟫_ℝ • y)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, show |2 * γ| = 2 * |γ| by
    rw [abs_mul, abs_two], hw]
  have hcs : |⟪planarJ y, w⟫_ℝ| ≤ ‖y‖ * ‖v‖ := by
    simpa only [norm_planarJ_vec, hw] using abs_real_inner_le_norm (planarJ y) w
  have hterm : 2 * |γ| * |⟪planarJ y, w⟫_ℝ| * ‖y‖ ≤ (2 * |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2) *
      ‖v‖ := by
    calc 2 * |γ| * |⟪planarJ y, w⟫_ℝ| * ‖y‖
        ≤ 2 * |γ| * (‖y‖ * ‖v‖) * ‖y‖ := by gcongr
      _ ≤ 2 * |γ| * (‖h1ToZeroAtInfty ψ‖ * ‖v‖) * ‖h1ToZeroAtInfty ψ‖ := by gcongr
      _ = 2 * |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2 * ‖v‖ := by ring
  nlinarith [norm_nonneg v]

/-- Unrepaired adjoint formula omitting step size `h` on the rank-one factor. -/
def paperAdjointLinKerrStep (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) : PulseL2 →L[ℝ] PulseL2 :=
  liftFiberCLM (paperAdjointLinKerrFiber γ h ψ)
    (continuous_paperAdjointLinKerrFiber γ h ψ)
    (by positivity : 0 ≤ 1 + 2 * |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2)
    (norm_paperAdjointLinKerrFiber_le γ h ψ)

/-- Almost-everywhere evaluation formula for `paperAdjointLinKerrStep`. -/
theorem coeFn_paperAdjointLinKerrStep (γ h : ℝ) (ψ : H^{1}(ℝ, ℂ)) (v : PulseL2) :
    (paperAdjointLinKerrStep γ h ψ v : ℝ → RealVec2) =ᵐ[volume] fun x ↦
      let y := h1ToPulse ψ x
      let w := planarRot (-(γ * ‖y‖ ^ 2 * h)) (v x)
      w + (2 * γ * ⟪planarJ y, w⟫_ℝ) • y := by
  dsimp only [paperAdjointLinKerrStep]
  filter_upwards [coeFn_liftFiberCLM (continuous_paperAdjointLinKerrFiber γ h ψ)
      (by positivity : 0 ≤ 1 + 2 * |γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2)
      (norm_paperAdjointLinKerrFiber_le γ h ψ) v,
    coeFn_h1ToPulse_ae_eq_toZeroAtInfty ψ] with x hx1 hx2
  rw [hx1, paperAdjointLinKerrFiber, hx2]; simp only [comp_apply, add_apply, id_apply, smul_apply,
    InnerProductSpace.rankOne_apply, smul_smul, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, mul_assoc]

/-- For any nonzero $H^1$ pulse $\psi$ with $\gamma \neq 0$ and $h \neq 1$, the printed adjoint
formula without `h` differs from the true adjoint `(linKerrStep γ h ψ).adjoint`. -/
theorem paperAdjointLinKerrStep_ne_adjointLinKerrStep {γ h : ℝ} (hγ : γ ≠ 0) (hh : h ≠ 1)
    {ψ : H^{1}(ℝ, ℂ)} (hψ : h1ToPulse ψ ≠ 0) :
    paperAdjointLinKerrStep γ h ψ ≠ adjointLinKerrStep γ h ψ := by
  intro heq
  let w : PulseL2 := kerrStep γ h (jOp (h1ToPulse ψ))
  have hw := congrArg (· w) heq
  refine hψ (Lp.ext ?_)
  filter_upwards [coeFn_paperAdjointLinKerrStep γ h ψ w,
    coeFn_adjointLinKerrStep_matrix_form γ h ψ w, coeFn_kerrStep γ h (jOp (h1ToPulse ψ)),
    coeFn_jOp (h1ToPulse ψ), Lp.coeFn_zero RealVec2 2 volume] with x hp ha hk hj hz
  rw [hw] at hp; rw [hz, Pi.zero_apply]
  have hrot : planarRot (-(γ * ‖h1ToPulse ψ x‖ ^ 2 * h)) (w x) = planarJ (h1ToPulse ψ x) := by
    rw [hk, hj, kerrStepPointwise_def, norm_planarJ_vec, ← LinearIsometryEquiv.trans_apply,
      ← planarRot_add, neg_add_cancel, planarRot_zero]
    rfl
  have hsub : (2 * γ * (1 - h) * ‖h1ToPulse ψ x‖ ^ 2) • h1ToPulse ψ x = 0 := by
    have he := hp.symm.trans ha
    dsimp only at he
    rw [hrot, real_inner_self_eq_norm_sq, norm_planarJ_vec] at he
    calc (2 * γ * (1 - h) * ‖h1ToPulse ψ x‖ ^ 2) • h1ToPulse ψ x
        = (planarJ (h1ToPulse ψ x) + (2 * γ * ‖h1ToPulse ψ x‖ ^ 2) • h1ToPulse ψ x) -
            (planarJ (h1ToPulse ψ x) + (2 * γ * h * ‖h1ToPulse ψ x‖ ^ 2) • h1ToPulse ψ x) := by
          module
      _ = 0 := sub_eq_zero.mpr he
  rcases smul_eq_zero.mp hsub with hc | hy0
  · have h2 : 2 * γ * (1 - h) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hγ) (sub_ne_zero.mpr hh.symm)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_left h2))
  · exact hy0

/-- Concrete Kim fiber-amplifier Gaussian $H^1$ witness refuting the missing-`h` adjoint
formula. -/
theorem exists_pulse_paperAdjointLinKerrStep_ne :
    ∃ ψ : H^{1}(ℝ, ℂ), h1ToPulse ψ ≠ 0 ∧
      paperAdjointLinKerrStep (44 / 10000) (1 / 100) ψ ≠
        (linKerrStep (44 / 10000) (1 / 100) ψ).adjoint := by
  let ψ : H^{1}(ℝ, ℂ) :=
    SchwartzMap.toBesselPotentialSpaceCLM 1 2
      (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re))
  have hψ : h1ToPulse ψ ≠ 0 := fun h0 ↦ by
    have hae : (h1ToZeroAtInfty ψ : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
      filter_upwards [coeFn_h1ToPulse_ae_eq_toZeroAtInfty ψ, h0 ▸ Lp.coeFn_zero RealVec2 2 volume]
        with x h1 h2
      exact complexToRealVec.injective (h1.symm.trans (h2.trans (map_zero _).symm))
    have hpt := congrFun ((Continuous.ae_eq_iff_eq volume (h1ToZeroAtInfty ψ).continuous
      continuous_const).1 hae) 0
    have hval := BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM
      (by simp : (Module.finrank ℝ ℝ : ℝ) < 2 * 1)
      (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)) 0
    rw [SchwartzMap.gaussian_apply] at hval
    have hexp0 : Complex.exp (-(1 : ℂ) * (‖(0 : ℝ)‖ : ℂ) ^ 2) = 1 := by simp
    rw [hexp0] at hval
    exact one_ne_zero (hval.symm.trans hpt)
  refine ⟨ψ, hψ, ?_⟩
  rw [adjoint_linKerrStep]
  exact paperAdjointLinKerrStep_ne_adjointLinKerrStep (by norm_num) (by norm_num) hψ

/-- Adjoint gradient component $\alpha_1 = -2 g^2 / (g_0 E_{\mathrm{sat}})$. -/
def gradGAlpha1 (g₀ E_sat : ℝ) (ψ : H^{2}(ℝ, ℂ)) : ℝ :=
  -2 * g₀ * saturableGain 1 E_sat (h2ToPulse ψ) ^ 2 / E_sat

/-- Adjoint gradient component $\alpha_2 = 2 g \alpha_1 = -4 g^3 / (g_0 E_{\mathrm{sat}})$. -/
def gradGAlpha2 (g₀ E_sat : ℝ) (ψ : H^{2}(ℝ, ℂ)) : ℝ :=
  -4 * g₀ ^ 2 * saturableGain 1 E_sat (h2ToPulse ψ) ^ 3 / E_sat

theorem gradGAlpha2_eq (g₀ E_sat : ℝ) (ψ : H^{2}(ℝ, ℂ)) :
    gradGAlpha2 g₀ E_sat ψ =
      2 * saturableGain g₀ E_sat (h2ToPulse ψ) * gradGAlpha1 g₀ E_sat ψ := by
  have hg1 : saturableGain g₀ E_sat (h2ToPulse ψ) =
      g₀ * saturableGain 1 E_sat (h2ToPulse ψ) := by
    rw [saturableGain_def, saturableGain_def]; ring
  rw [gradGAlpha2, gradGAlpha1, hg1]; ring

/-- Adjoint gradient component $\alpha_3 = (12 g^4 / (g_0 E_{\mathrm{sat}})^2)
\langle \boldsymbol{\psi}, \mathcal{K}\boldsymbol{\psi}\rangle$. -/
def gradGAlpha3 (g₀ E_sat Ω_g : ℝ) (ψ : H^{2}(ℝ, ℂ)) : ℝ :=
  (12 * g₀ ^ 2 * saturableGain 1 E_sat (h2ToPulse ψ) ^ 4 / E_sat ^ 2) *
    ⟪h2ToPulse ψ, filterOpK Ω_g ψ⟫_ℝ

theorem gradGAlpha1_gain_form {g₀ E_sat : ℝ} (hg₀ : g₀ ≠ 0) (hE : 0 < E_sat) (ψ : H^{2}(ℝ, ℂ)) :
    gradGAlpha1 g₀ E_sat ψ = -2 * (saturableGain g₀ E_sat (h2ToPulse ψ)) ^ 2 / (g₀ * E_sat) :=
  dgdu_gain_form hg₀ hE ψ

theorem gradGAlpha2_gain_form {g₀ E_sat : ℝ} (hg₀ : g₀ ≠ 0) (hE : 0 < E_sat) (ψ : H^{2}(ℝ, ℂ)) :
    gradGAlpha2 g₀ E_sat ψ = -4 * (saturableGain g₀ E_sat (h2ToPulse ψ)) ^ 3 / (g₀ * E_sat) := by
  rw [gradGAlpha2_eq, gradGAlpha1_gain_form hg₀ hE]; ring

theorem gradGAlpha3_gain_form {g₀ E_sat : ℝ} (hg₀ : g₀ ≠ 0) (hE : 0 < E_sat) (Ω_g : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) :
    gradGAlpha3 g₀ E_sat Ω_g ψ =
      (12 * (saturableGain g₀ E_sat (h2ToPulse ψ)) ^ 4 / (g₀ * E_sat) ^ 2) *
        ⟪h2ToPulse ψ, filterOpK Ω_g ψ⟫_ℝ := by
  have h1 : 1 + pulseEnergy (h2ToPulse ψ) / E_sat ≠ 0 := by
    have := pulseEnergy_nonneg (h2ToPulse ψ); positivity
  rw [gradGAlpha3, saturableGain_def, saturableGain_def]; congr 1
  field_simp [hg₀, hE.ne', h1]

theorem gradGAlpha3_eq_raw (g₀ E_sat Ω_g β : ℝ) (ψ : H^{2}(ℝ, ℂ)) :
    gradGAlpha3 g₀ E_sat Ω_g ψ =
      let g := saturableGain g₀ E_sat (h2ToPulse ψ)
      let s := saturableGain 1 E_sat (h2ToPulse ψ)
      (-2 * s / E_sat) *
        (3 * g * ⟪filterOpK Ω_g ψ, h2ToPulse ψ⟫_ℝ + 2 * ⟪h2ToPulse ψ, dispOpL β ψ⟫_ℝ) *
        gradGAlpha1 g₀ E_sat ψ := by
  have hg1 : saturableGain g₀ E_sat (h2ToPulse ψ) =
      g₀ * saturableGain 1 E_sat (h2ToPulse ψ) := by
    rw [saturableGain_def, saturableGain_def]; ring
  simp only [gradGAlpha3, gradGAlpha1, hg1, inner_dispOpL_self, mul_zero, add_zero,
    real_inner_comm (filterOpK Ω_g ψ) (h2ToPulse ψ)]
  ring

/-- Riesz-gradient vector `gradGApprox` representing `dGduApprox`:
$\nabla G(\boldsymbol{\psi}, h/2) = \frac{h}{2}\bigl[\alpha_1 \boldsymbol{\psi} +
\frac{h}{4}(\alpha_2 \mathcal{K}\boldsymbol{\psi} + \alpha_3 \boldsymbol{\psi})\bigr]$. -/
def gradGApprox (g₀ E_sat Ω_g h : ℝ) (ψ : H^{2}(ℝ, ℂ)) : PulseL2 :=
  (h / 2) • ((gradGAlpha1 g₀ E_sat ψ + (h / 4) * gradGAlpha3 g₀ E_sat Ω_g ψ) • h2ToPulse ψ +
    ((h / 4) * gradGAlpha2 g₀ E_sat ψ) • filterOpK Ω_g ψ)

/-- Inner product with `gradGApprox` equals `dGduApprox`. -/
theorem inner_gradGApprox_eq_dGduApprox (g₀ E_sat Ω_g h : ℝ) (ψ : H^{2}(ℝ, ℂ)) (u : PulseL2) :
    ⟪gradGApprox g₀ E_sat Ω_g h ψ, u⟫_ℝ = dGduApprox g₀ E_sat Ω_g h ψ u := by
  have hg1 : saturableGain g₀ E_sat (h2ToPulse ψ) =
      g₀ * saturableGain 1 E_sat (h2ToPulse ψ) := by
    rw [saturableGain_def, saturableGain_def]; ring
  simp only [gradGApprox, gradGAlpha1, gradGAlpha2, gradGAlpha3, dGduApprox_def, dgdu_def,
    dg2du_def, hg1, real_inner_smul_left, inner_add_left,
    real_inner_comm (h2ToPulse ψ) (filterOpK Ω_g ψ)]
  ring

/-- Exact Riesz dual equality `(InnerProductSpace.toDual ℝ PulseL2) gradGApprox = dGduApprox`. -/
theorem toDual_gradGApprox (g₀ E_sat Ω_g h : ℝ) (ψ : H^{2}(ℝ, ℂ)) :
    InnerProductSpace.toDual ℝ PulseL2 (gradGApprox g₀ E_sat Ω_g h ψ) =
      dGduApprox g₀ E_sat Ω_g h ψ :=
  ContinuousLinearMap.ext fun u ↦ by
    rw [InnerProductSpace.toDual_apply_apply, inner_gradGApprox_eq_dGduApprox]

/-- Hilbert-space adjoint of `linHMELinearStep`. -/
def adjointLinHMELinearStep (G_val τ : ℝ) (gradG : PulseL2) (Ω_g β : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) : PulseL2 →L[ℝ] PulseL2 :=
  hmeLinearStep G_val (-τ) Ω_g β +
    InnerProductSpace.rankOne ℝ gradG (hmeLinearStep G_val τ Ω_g β (filterOpK Ω_g ψ))

theorem adjointLinHMELinearStep_def (G_val τ : ℝ) (gradG : PulseL2) (Ω_g β : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) :
    adjointLinHMELinearStep G_val τ gradG Ω_g β ψ =
      hmeLinearStep G_val (-τ) Ω_g β +
        InnerProductSpace.rankOne ℝ gradG (hmeLinearStep G_val τ Ω_g β (filterOpK Ω_g ψ)) := by rfl

/-- Exact action formula for `adjointLinHMELinearStep`:
$\mathbf{w} + \nabla G \langle \mathcal{K}\boldsymbol{\psi}, \mathbf{w}\rangle$ with
$\mathbf{w} = \exp(-\tau\mathcal{L} + G\mathcal{K})\mathbf{v}$. -/
theorem adjointLinHMELinearStep_apply (G_val τ : ℝ) (gradG : PulseL2) (Ω_g β : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) (v : PulseL2) :
    let w := hmeLinearStep G_val (-τ) Ω_g β v
    adjointLinHMELinearStep G_val τ gradG Ω_g β ψ v =
      w + ⟪filterOpK Ω_g ψ, w⟫_ℝ • gradG := by
  intro w
  rw [adjointLinHMELinearStep_def, add_apply, InnerProductSpace.rankOne_apply]
  congr 2; dsimp only [w]
  rw [← adjoint_hmeLinearStep G_val τ Ω_g β, adjoint_inner_right]

/-- Exact Hilbert-space adjoint of `linHMELinearStep` for an arbitrary dual functional `dGdu_op`. -/
theorem adjoint_linHMELinearStep (G_val τ : ℝ) (dGdu_op : PulseL2 →L[ℝ] ℝ) (Ω_g β : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) :
    (linHMELinearStep G_val τ dGdu_op Ω_g β ψ).adjoint =
      adjointLinHMELinearStep G_val τ ((InnerProductSpace.toDual ℝ PulseL2).symm dGdu_op)
        Ω_g β ψ := by
  simp only [linHMELinearStep_def, adjointLinHMELinearStep_def, map_add, adjoint_hmeLinearStep,
    InnerProductSpace.adjoint_rankOne]

/-- Specialization of `adjoint_linHMELinearStep` to the Taylor-approximated gain gradient
`gradGApprox`. -/
theorem adjoint_linHMELinearStep_dGduApprox (G_val τ g₀ E_sat Ω_g β h : ℝ)
    (ψ : H^{2}(ℝ, ℂ)) :
    (linHMELinearStep G_val τ (dGduApprox g₀ E_sat Ω_g h ψ) Ω_g β ψ).adjoint =
      adjointLinHMELinearStep G_val τ (gradGApprox g₀ E_sat Ω_g h ψ) Ω_g β ψ := by
  rw [adjoint_linHMELinearStep, ← toDual_gradGApprox, LinearIsometryEquiv.symm_apply_apply]

/-- Linearized Strang split-step operator `DΦ`. -/
def linStrangStep (G₁ G₂ γ h Ω_g β : ℝ) (dG₁ dG₂ : PulseL2 →L[ℝ] ℝ)
    (ψ₁ : H^{2}(ℝ, ℂ)) (ψ₂ : H^{1}(ℝ, ℂ)) (ψ₃ : H^{2}(ℝ, ℂ)) : PulseL2 →L[ℝ] PulseL2 :=
  linHMELinearStep G₂ (h / 2) dG₂ Ω_g β ψ₃ ∘L linKerrStep γ h ψ₂ ∘L
    linHMELinearStep G₁ (h / 2) dG₁ Ω_g β ψ₁

theorem linStrangStep_def (G₁ G₂ γ h Ω_g β : ℝ) (dG₁ dG₂ : PulseL2 →L[ℝ] ℝ)
    (ψ₁ : H^{2}(ℝ, ℂ)) (ψ₂ : H^{1}(ℝ, ℂ)) (ψ₃ : H^{2}(ℝ, ℂ)) :
    linStrangStep G₁ G₂ γ h Ω_g β dG₁ dG₂ ψ₁ ψ₂ ψ₃ =
      linHMELinearStep G₂ (h / 2) dG₂ Ω_g β ψ₃ ∘L linKerrStep γ h ψ₂ ∘L
        linHMELinearStep G₁ (h / 2) dG₁ Ω_g β ψ₁ := by rfl

/-- Exact Hilbert-space adjoint of `linStrangStep`. -/
def adjointLinStrangStep (G₁ G₂ γ h Ω_g β : ℝ) (gradG₁ gradG₂ : PulseL2)
    (ψ₁ : H^{2}(ℝ, ℂ)) (ψ₂ : H^{1}(ℝ, ℂ)) (ψ₃ : H^{2}(ℝ, ℂ)) : PulseL2 →L[ℝ] PulseL2 :=
  adjointLinHMELinearStep G₁ (h / 2) gradG₁ Ω_g β ψ₁ ∘L adjointLinKerrStep γ h ψ₂ ∘L
    adjointLinHMELinearStep G₂ (h / 2) gradG₂ Ω_g β ψ₃

theorem adjointLinStrangStep_def (G₁ G₂ γ h Ω_g β : ℝ) (gradG₁ gradG₂ : PulseL2)
    (ψ₁ : H^{2}(ℝ, ℂ)) (ψ₂ : H^{1}(ℝ, ℂ)) (ψ₃ : H^{2}(ℝ, ℂ)) :
    adjointLinStrangStep G₁ G₂ γ h Ω_g β gradG₁ gradG₂ ψ₁ ψ₂ ψ₃ =
      adjointLinHMELinearStep G₁ (h / 2) gradG₁ Ω_g β ψ₁ ∘L adjointLinKerrStep γ h ψ₂ ∘L
        adjointLinHMELinearStep G₂ (h / 2) gradG₂ Ω_g β ψ₃ := by rfl

/-- Exact adjoint identity `(linStrangStep ...).adjoint = adjointLinStrangStep ...`. -/
theorem adjoint_linStrangStep (G₁ G₂ γ h Ω_g β : ℝ) (dG₁ dG₂ : PulseL2 →L[ℝ] ℝ)
    (ψ₁ : H^{2}(ℝ, ℂ)) (ψ₂ : H^{1}(ℝ, ℂ)) (ψ₃ : H^{2}(ℝ, ℂ)) :
    (linStrangStep G₁ G₂ γ h Ω_g β dG₁ dG₂ ψ₁ ψ₂ ψ₃).adjoint =
      adjointLinStrangStep G₁ G₂ γ h Ω_g β
        ((InnerProductSpace.toDual ℝ PulseL2).symm dG₁)
        ((InnerProductSpace.toDual ℝ PulseL2).symm dG₂) ψ₁ ψ₂ ψ₃ := by
  simp only [linStrangStep_def, adjointLinStrangStep_def, adjoint_comp,
    adjoint_linHMELinearStep, adjoint_linKerrStep, comp_assoc]

/-- Specialization of `adjoint_linStrangStep` to the Taylor-approximated gain gradients
`gradGApprox`. -/
theorem adjoint_linStrangStep_dGduApprox (G₁ G₂ γ h g₀ E_sat Ω_g β : ℝ)
    (ψ₁ : H^{2}(ℝ, ℂ)) (ψ₂ : H^{1}(ℝ, ℂ)) (ψ₃ : H^{2}(ℝ, ℂ)) :
    (linStrangStep G₁ G₂ γ h Ω_g β (dGduApprox g₀ E_sat Ω_g h ψ₁)
      (dGduApprox g₀ E_sat Ω_g h ψ₃) ψ₁ ψ₂ ψ₃).adjoint =
      adjointLinStrangStep G₁ G₂ γ h Ω_g β (gradGApprox g₀ E_sat Ω_g h ψ₁)
        (gradGApprox g₀ E_sat Ω_g h ψ₃) ψ₁ ψ₂ ψ₃ := by
  rw [adjoint_linStrangStep, ← toDual_gradGApprox, ← toDual_gradGApprox,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

end AdjointSplitStep
end Papers.arxiv_2508_02735
