module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer F. AlSohaim, Ricardo Ruiz-Baier,
   Segundo Villa-Fuentes, "Analysis of a finite element method for the
   Stokes--Poisson--Boltzmann equations", arXiv:2502.06455v2, https://arxiv.org/abs/2502.06455,
   DOI: https://doi.org/10.21914/anziamproc.v66.19580. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import Papers.arxiv_2502_06455.Spaces
public import Papers.arxiv_2502_06455.ChargeFunctionals
public import Papers.arxiv_2502_06455.WeakFormulation

/-!
# Decoupled Oseen and Poisson–Boltzmann Solution Operators (`arXiv:2502.06455v2`, Section 2)

This module constructs and analyzes the two decoupled solution operators used in the fixed-point
reformulation of the Stokes–Poisson–Boltzmann system (`arXiv:2502.06455v2`, eqs. `(2.2)`–`(2.9)`
and `(2.13)`–`(2.15)`):

1. `potentialBallSet` (`Z`, eq. `(2.2)`) and `velocityBallSet` (`W`, eq. `(2.6)`), parameterized
   over closed subspaces `V ≤ H¹(Ω; ℝ^n)` and `Q_space ≤ L²(Ω)` so the same definitions and
   bounds apply uniformly to the continuous problem and the Galerkin discretization.
2. `flowSolutionOp` (`S^flow`, eq. `(2.3)`): unique saddle-point solver via Babuška–Brezzi
   theory (`ContinuousLinearMap.brezziSolution`), together with velocity stability `(2.5)`,
   pressure stability `(2.13)`, and Lipschitz continuity `(2.15)`.
3. `elecSolutionOp` (`S^elec`, eq. `(2.7)`): unique monotone-advection-diffusion solver via
   Zarantonello's Hilbert-space contraction (`ContractingWith.efixedPoint`), strong monotonicity
   `(2.8)`, stability `(2.9)`, and Lipschitz continuity `(2.14)`.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2502_06455

public section

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-! ### 1. Potential and Velocity Balls `Z` `(2.2)` and `W` `(2.6)` -/

/-- Potential ball `Z := {ψ̂ ∈ H¹(Ω) : ‖ψ̂‖ ≤ μ / (2 C_p^2 C_Sob^2 Ē)}` (`(2.2)`). -/
def potentialBallSet (μ C_p C_Sob E_bar : ℝ) : Set (SobolevH1 Ω) :=
  {ψ_hat | ‖ψ_hat‖ ≤ μ / (2 * C_p ^ 2 * C_Sob ^ 2 * E_bar)}

@[simp]
lemma mem_potentialBallSet_iff {μ C_p C_Sob E_bar : ℝ} {ψ_hat : SobolevH1 Ω} :
    ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar ↔
      ‖ψ_hat‖ ≤ μ / (2 * C_p ^ 2 * C_Sob ^ 2 * E_bar) :=
  Iff.rfl

/-- Velocity ball `W := {û ∈ V : ‖û‖ ≤ ε / (2 C_p^2 C_Sob^2)}` (`(2.6)`), parameterized over any
subspace `V ≤ H¹(Ω; ℝ^n)`. -/
def velocityBallSet (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (ε C_p C_Sob : ℝ) : Set V :=
  {u_hat | ‖(u_hat : TauCeti.PDE.SobolevH1Vec Ω)‖ ≤ ε / (2 * C_p ^ 2 * C_Sob ^ 2)}

@[simp]
lemma mem_velocityBallSet_iff {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {ε C_p C_Sob : ℝ} {u_hat : V} :
    u_hat ∈ velocityBallSet V ε C_p C_Sob ↔
      ‖(u_hat : TauCeti.PDE.SobolevH1Vec Ω)‖ ≤ ε / (2 * C_p ^ 2 * C_Sob ^ 2) :=
  Iff.rfl

lemma zero_mem_velocityBallSet {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {ε C_p C_Sob : ℝ} (hε : 0 ≤ ε) :
    (0 : V) ∈ velocityBallSet V ε C_p C_Sob := by
  simp only [mem_velocityBallSet_iff, ZeroMemClass.coe_zero, norm_zero]
  positivity

lemma isClosed_velocityBallSet (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (ε C_p C_Sob : ℝ) :
    IsClosed (velocityBallSet V ε C_p C_Sob) :=
  isClosed_le continuous_subtype_val.norm continuous_const

lemma isComplete_velocityBallSet {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    [CompleteSpace V] (ε C_p C_Sob : ℝ) :
    IsComplete (velocityBallSet V ε C_p C_Sob) :=
  (isClosed_velocityBallSet V ε C_p C_Sob).isComplete

lemma edist_velocityBallSet_ne_top {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {ε C_p C_Sob : ℝ} {u₁ u₂ : V}
    (hu₁ : u₁ ∈ velocityBallSet V ε C_p C_Sob)
    (hu₂ : u₂ ∈ velocityBallSet V ε C_p C_Sob) :
    edist u₁ u₂ ≠ ⊤ := by
  have _ := hu₁; have _ := hu₂
  exact edist_ne_top u₁ u₂

/-! ### 2. Decoupled Oseen / Stokes Solution Operator `S^flow` (`(2.3)`, `(2.5)`, `(2.13)`,
`(2.15)`) -/

/-- Restricted perturbed viscous bilinear form `(a + A^{ψ̂})|_{V × V}`. -/
def flowBilinSub {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (μ : ℝ) (ψ_hat : SobolevH1 Ω)
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (perturbedViscousBilin hSob hE μ ψ_hat).bilinearComp V.subtypeL V.subtypeL

/-- Restricted divergence–pressure bilinear form `b|_{V × Q_space}`. -/
def divPressureBilinSub (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (Q_space : Submodule ℝ (SobolevL2 Ω)) :
    V →L[ℝ] Q_space →L[ℝ] ℝ :=
  (divPressureBilin (Ω := Ω)).bilinearComp V.subtypeL Q_space.subtypeL

@[simp]
lemma divPressureBilinSub_apply (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (Q_space : Submodule ℝ (SobolevL2 Ω)) (v : V) (q : Q_space) :
    divPressureBilinSub V Q_space v q = divPressureBilin v.1 q.1 := by
  rfl

private def flowRhsSub {E_bar : ℝ} {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (κ : ElectrolyteChargeLaw)
    (f : SobolevL2Vec Ω) (g : SobolevL2 Ω) (ψ_hat : SobolevH1 Ω)
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)) :
    StrongDual ℝ V :=
  (flowRhsFunctional hE κ f g ψ_hat).comp V.subtypeL

private lemma flowBilinSub_ker_coercive {μ C_p C_Sob E_bar : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar)
    (Q_space : Submodule ℝ (SobolevL2 Ω)) :
    ∀ v ∈ (divPressureBilinSub V Q_space).ker,
      (μ / (2 * C_p ^ 2)) * ‖v‖ ^ 2 ≤ flowBilinSub hSob hE μ ψ_hat V v v := by
  intro v _
  have hcoerc :=
    (perturbedViscousBilin_bound_and_coercive hμ hCp hSob hE hpoinV hψ).2 v.1 v.2
  simpa [flowBilinSub, Submodule.norm_coe] using hcoerc

private lemma norm_flowBilinSub_le {μ C_p C_Sob E_bar : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) :
    ‖flowBilinSub hSob hE μ ψ_hat V‖ ≤ μ + μ / (2 * C_p ^ 2) := by
  have hbnd := (perturbedViscousBilin_bound_and_coercive hμ hCp hSob hE hpoinV hψ).1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simpa [flowBilinSub, Real.norm_eq_abs, Submodule.norm_coe] using hbnd u.1 v.1

private lemma norm_flowRhsSub_le {E_bar : ℝ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (κ : ElectrolyteChargeLaw)
    (f : SobolevL2Vec Ω) (g : SobolevL2 Ω) (ψ_hat : SobolevH1 Ω)
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)) :
    ‖flowRhsSub hE κ f g ψ_hat V‖ ≤
      ‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖ := by
  have hnonneg : 0 ≤ ‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖ := by
    have := hE.1.le; have := κ.upperConst_pos.le; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun v ↦ ?_
  simpa [flowRhsSub, Real.norm_eq_abs, Submodule.norm_coe] using
    abs_flowRhsFunctional_le hE κ f g ψ_hat v.1

/-- Decoupled Oseen saddle-point solution operator `S^flow(ψ̂) = (u, p) ∈ V × Q_space` (`(2.3)`),
constructed unconditionally via Babuška–Brezzi theory (`ContinuousLinearMap.brezziSolution`). -/
def flowSolutionOp {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) :
    V × Q_space :=
  ContinuousLinearMap.brezziSolution
    (flowBilinSub hSob hE μ ψ_hat V)
    (divPressureBilinSub V Q_space)
    (by positivity)
    (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
    hb
    (flowRhsSub hE κ f g ψ_hat V)
    0

/-- Velocity component `S^flow_1(ψ̂) ∈ V` of the decoupled Oseen operator (`(2.3)`). -/
def flowVelocityOp {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) : V :=
  (flowSolutionOp hμ hCp hSob hE hpoinV hb κ f g hψ).1

/-- Pressure component `S^flow_2(ψ̂) ∈ Q_space` of the decoupled Oseen operator (`(2.3)`). -/
def flowPressureOp {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) : Q_space :=
  (flowSolutionOp hμ hCp hSob hE hpoinV hb κ f g hψ).2

@[simp]
lemma flowSolutionOp_fst {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) :
    (flowSolutionOp hμ hCp hSob hE hpoinV hb κ f g hψ).1 =
      flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ := by
  rfl

@[simp]
lemma flowSolutionOp_snd {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) :
    (flowSolutionOp hμ hCp hSob hE hpoinV hb κ f g hψ).2 =
      flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψ := by
  rfl

theorem flowSolutionOp_vel_eq {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) (v : V) :
    perturbedViscousBilin hSob hE μ ψ_hat
        (flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ).1 v.1 +
      divPressureBilin v.1 (flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψ).1 =
      flowRhsFunctional hE κ f g ψ_hat v.1 := by
  have h := ContinuousLinearMap.brezziPrimal_eq
    (flowBilinSub hSob hE μ ψ_hat V) (divPressureBilinSub V Q_space)
    (by positivity) (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
    hb (flowRhsSub hE κ f g ψ_hat V) 0 v
  have hp : (flowBilinSub hSob hE μ ψ_hat V).brezziPrimal
      (divPressureBilinSub V Q_space) (by positivity)
      (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
      hb (flowRhsSub hE κ f g ψ_hat V) 0 =
      flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ := by
    rw [ContinuousLinearMap.brezziPrimal_def]; rfl
  have hm : (flowBilinSub hSob hE μ ψ_hat V).brezziMultiplier
      (divPressureBilinSub V Q_space) (by positivity)
      (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
      hb (flowRhsSub hE κ f g ψ_hat V) 0 =
      flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψ := by
    rw [ContinuousLinearMap.brezziMultiplier_def]; rfl
  have h1 : flowBilinSub hSob hE μ ψ_hat V
      (flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ) v =
      flowBilinSub hSob hE μ ψ_hat V
        ((flowBilinSub hSob hE μ ψ_hat V).brezziPrimal
          (divPressureBilinSub V Q_space) (by positivity)
          (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
          hb (flowRhsSub hE κ f g ψ_hat V) 0) v :=
    congrFun (congrArg DFunLike.coe (congrArg (flowBilinSub hSob hE μ ψ_hat V) hp.symm)) v
  have h2 : divPressureBilinSub V Q_space v
      (flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψ) =
      divPressureBilinSub V Q_space v
        ((flowBilinSub hSob hE μ ψ_hat V).brezziMultiplier
          (divPressureBilinSub V Q_space) (by positivity)
          (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
          hb (flowRhsSub hE κ f g ψ_hat V) 0) :=
    congrArg (divPressureBilinSub V Q_space v) hm.symm
  exact (congrArg₂ (· + ·) h1 h2).trans h

theorem flowSolutionOp_div_eq {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) (q : Q_space) :
    divPressureBilin (flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ).1 q.1 = 0 := by
  have h := ContinuousLinearMap.brezziConstraint_eq
    (flowBilinSub hSob hE μ ψ_hat V) (divPressureBilinSub V Q_space)
    (by positivity) (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
    hb (flowRhsSub hE κ f g ψ_hat V) 0 q
  have hp : (flowBilinSub hSob hE μ ψ_hat V).brezziPrimal
      (divPressureBilinSub V Q_space) (by positivity)
      (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
      hb (flowRhsSub hE κ f g ψ_hat V) 0 =
      flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ := by
    rw [ContinuousLinearMap.brezziPrimal_def]; rfl
  have h1 : divPressureBilinSub V Q_space
      (flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ) q =
      divPressureBilinSub V Q_space
        ((flowBilinSub hSob hE μ ψ_hat V).brezziPrimal
          (divPressureBilinSub V Q_space) (by positivity)
          (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
          hb (flowRhsSub hE κ f g ψ_hat V) 0) q :=
    congrFun (congrArg DFunLike.coe (congrArg (divPressureBilinSub V Q_space) hp.symm)) q
  exact h1.trans h

theorem eq_flowSolutionOp {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar)
    {up : V × Q_space}
    (h1 : ∀ v : V,
      perturbedViscousBilin hSob hE μ ψ_hat up.1.1 v.1 + divPressureBilin v.1 up.2.1 =
        flowRhsFunctional hE κ f g ψ_hat v.1)
    (h2 : ∀ q : Q_space, divPressureBilin up.1.1 q.1 = 0) :
    up = flowSolutionOp hμ hCp hSob hE hpoinV hb κ f g hψ :=
  ContinuousLinearMap.eq_brezziSolution _ _ _ h1 h2

/-- Velocity stability estimate `(2.5)`:
`‖S^flow_1(ψ̂)‖ ≤ (2 C_p^2 / μ) (‖f‖ + Ē ‖g‖ + K̄ Ē ‖ψ̂‖)`. -/
theorem norm_flowVelocityOp_le {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) :
    ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ : TauCeti.PDE.SobolevH1Vec Ω)‖ ≤
      (2 * C_p ^ 2 / μ) * (‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖) := by
  have hpr := ContinuousLinearMap.norm_brezziPrimal_le
    (flowBilinSub hSob hE μ ψ_hat V)
    (divPressureBilinSub V Q_space)
    (by positivity)
    (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
    hb
    (flowRhsSub hE κ f g ψ_hat V)
    0
  simp only [norm_zero, mul_zero, add_zero, one_div, inv_div] at hpr
  rw [Submodule.norm_coe, flowVelocityOp, flowSolutionOp, ← ContinuousLinearMap.brezziPrimal_def]
  exact hpr.trans (mul_le_mul_of_nonneg_left (norm_flowRhsSub_le hE κ f g ψ_hat V) (by positivity))

/-- Pressure stability estimate `(2.13)` (`h`-independent):
`‖S^flow_2(ψ̂)‖ ≤ ((2 C_p^2 + 2) / β) (‖f‖ + Ē ‖g‖ + K̄ Ē ‖ψ̂‖)`. -/
theorem norm_flowPressureOp_le {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ_hat : SobolevH1 Ω} (hψ : ψ_hat ∈ potentialBallSet μ C_p C_Sob E_bar) :
    ‖(flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψ : SobolevL2 Ω)‖ ≤
      ((2 * C_p ^ 2 + 2) / β) * (‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖) := by
  have hβ : 0 < β := hb.pos
  have hmul := ContinuousLinearMap.norm_brezziMultiplier_le
    (flowBilinSub hSob hE μ ψ_hat V)
    (divPressureBilinSub V Q_space)
    (by positivity)
    (flowBilinSub_ker_coercive hμ hCp hSob hE hpoinV hψ Q_space)
    hb
    (flowRhsSub hE κ f g ψ_hat V)
    0
  simp only [norm_zero, mul_zero, add_zero] at hmul
  have ha := norm_flowBilinSub_le hμ hCp hSob hE hpoinV hψ
  have hcoef : (1 / β) * (1 + ‖flowBilinSub hSob hE μ ψ_hat V‖ / (μ / (2 * C_p ^ 2))) ≤
      (2 * C_p ^ 2 + 2) / β := by
    have hdiv : ‖flowBilinSub hSob hE μ ψ_hat V‖ / (μ / (2 * C_p ^ 2)) ≤ 2 * C_p ^ 2 + 1 := by
      rw [div_le_iff₀ (by positivity)]
      calc ‖flowBilinSub hSob hE μ ψ_hat V‖ ≤ μ + μ / (2 * C_p ^ 2) := ha
        _ = (2 * C_p ^ 2 + 1) * (μ / (2 * C_p ^ 2)) := by field_simp [hCp.ne']
    calc (1 / β) * (1 + ‖flowBilinSub hSob hE μ ψ_hat V‖ / (μ / (2 * C_p ^ 2)))
        ≤ (1 / β) * (1 + (2 * C_p ^ 2 + 1)) := by gcongr
      _ = (2 * C_p ^ 2 + 2) / β := by ring
  rw [Submodule.norm_coe, flowPressureOp, flowSolutionOp,
    ← ContinuousLinearMap.brezziMultiplier_def]
  have hnonneg : 0 ≤ ‖f‖ + E_bar * ‖g‖ + κ.upperConst * E_bar * ‖ψ_hat‖ := by
    have := hE.1.le; have := κ.upperConst_pos.le; positivity
  exact hmul.trans (mul_le_mul hcoef (norm_flowRhsSub_le hE κ f g ψ_hat V) (norm_nonneg _)
    (by positivity))

/-- Lipschitz continuity `(2.15)` of `S^flow_1` on `Z`:
`‖S^flow_1(ψ̂₁) - S^flow_1(ψ̂₂)‖ ≤ (2 C_p^2 Ē / μ) (C_Sob^2 ‖S^flow_1(ψ̂₂)‖ + K̄) ‖ψ̂₁ - ψ̂₂‖`. -/
theorem norm_flowVelocityOp_sub_le {μ C_p C_Sob E_bar β : ℝ}
    (hμ : 0 < μ) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q_space : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_space]
    (hpoinV : ∀ v ∈ V, ‖v‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v‖)
    (hb : (divPressureBilinSub V Q_space).flip.SatisfiesInfSupWith β)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    {ψ₁ ψ₂ : SobolevH1 Ω}
    (hψ₁ : ψ₁ ∈ potentialBallSet μ C_p C_Sob E_bar)
    (hψ₂ : ψ₂ ∈ potentialBallSet μ C_p C_Sob E_bar) :
    ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₁ : TauCeti.PDE.SobolevH1Vec Ω) -
      (flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₂ : TauCeti.PDE.SobolevH1Vec Ω)‖ ≤
      (2 * C_p ^ 2 * E_bar / μ) *
        (C_Sob ^ 2 *
          ‖(flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₂ : TauCeti.PDE.SobolevH1Vec Ω)‖ +
          κ.upperConst) * ‖ψ₁ - ψ₂‖ := by
  let u₁ := flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₁
  let p₁ := flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψ₁
  let u₂ := flowVelocityOp hμ hCp hSob hE hpoinV hb κ f g hψ₂
  let p₂ := flowPressureOp hμ hCp hSob hE hpoinV hb κ f g hψ₂
  let du : V := u₁ - u₂
  by_cases hdu0 : (du : TauCeti.PDE.SobolevH1Vec Ω) = 0
  · rw [show (u₁ : TauCeti.PDE.SobolevH1Vec Ω) - u₂ = du.1 from rfl, hdu0, norm_zero]
    have := hE.1.le; have := κ.upperConst_pos.le; positivity
  · have hdu_pos : 0 < ‖du.1‖ := norm_pos_iff.mpr hdu0
    have hsub_b : divPressureBilin du.1 p₁.1 - divPressureBilin du.1 p₂.1 = 0 := by
      have hd1 := flowSolutionOp_div_eq hμ hCp hSob hE hpoinV hb κ f g hψ₁ (p₁ - p₂)
      have hd2 := flowSolutionOp_div_eq hμ hCp hSob hE hpoinV hb κ f g hψ₂ (p₁ - p₂)
      have hb1 := map_sub (divPressureBilin du.1) p₁.1 p₂.1
      have hb2 := congrFun (congrArg DFunLike.coe
        (map_sub (divPressureBilin (Ω := Ω)) u₁.1 u₂.1)) (p₁ - p₂).1
      calc divPressureBilin du.1 p₁.1 - divPressureBilin du.1 p₂.1
          = divPressureBilin du.1 (p₁.1 - p₂.1) := hb1.symm
        _ = divPressureBilin u₁.1 (p₁ - p₂).1 - divPressureBilin u₂.1 (p₁ - p₂).1 := hb2
        _ = 0 - 0 := by rw [hd1, hd2]
        _ = 0 := sub_zero 0
    have heq1 := flowSolutionOp_vel_eq hμ hCp hSob hE hpoinV hb κ f g hψ₁ du
    have heq2 := flowSolutionOp_vel_eq hμ hCp hSob hE hpoinV hb κ f g hψ₂ du
    have hva : viscousBilin μ u₁.1 du.1 - viscousBilin μ u₂.1 du.1 =
        viscousBilin μ du.1 du.1 :=
      (congrFun (congrArg DFunLike.coe (map_sub (viscousBilin μ) u₁.1 u₂.1)) du.1).symm
    have hp1 := perturbedViscousBilin_apply hSob hE μ ψ₁ u₁.1 du.1
    have hp2 := perturbedViscousBilin_apply hSob hE μ ψ₂ u₂.1 du.1
    have hpdu := perturbedViscousBilin_apply hSob hE μ ψ₁ du.1 du.1
    have hpot := electricDragForm_sub_pot hSob hE ψ₁ ψ₂ u₂.1 du.1
    have htr : electricDragForm E ψ₁ (u₁.1 - u₂.1) du.1 =
        electricDragForm E ψ₁ u₁.1 du.1 - electricDragForm E ψ₁ u₂.1 du.1 := by
      have hm : electricDragBilin hSob hE ψ₁ (u₁.1 - u₂.1) du.1 =
          electricDragBilin hSob hE ψ₁ u₁.1 du.1 -
            electricDragBilin hSob hE ψ₁ u₂.1 du.1 :=
        congrFun (congrArg DFunLike.coe
          (map_sub (electricDragBilin hSob hE ψ₁) u₁.1 u₂.1)) du.1
      have h0 := electricDragBilin_apply hSob hE ψ₁ (u₁.1 - u₂.1) du.1
      have h1 := electricDragBilin_apply hSob hE ψ₁ u₁.1 du.1
      have h2 := electricDragBilin_apply hSob hE ψ₁ u₂.1 du.1
      linear_combination hm - h0 + h1 - h2
    have hsplit : perturbedViscousBilin hSob hE μ ψ₁ u₁.1 du.1 -
        perturbedViscousBilin hSob hE μ ψ₂ u₂.1 du.1 =
        perturbedViscousBilin hSob hE μ ψ₁ du.1 du.1 +
          electricDragForm E (ψ₁ - ψ₂) u₂.1 du.1 := by
      linear_combination hp1 - hp2 - hpdu + hva - hpot - htr
    have hid : perturbedViscousBilin hSob hE μ ψ₁ du.1 du.1 =
        (flowRhsFunctional hE κ f g ψ₁ du.1 - flowRhsFunctional hE κ f g ψ₂ du.1) -
          electricDragForm E (ψ₁ - ψ₂) u₂.1 du.1 := by
      linear_combination heq1 - heq2 - hsplit - hsub_b
    have hcoerc :=
      (perturbedViscousBilin_bound_and_coercive hμ hCp hSob hE hpoinV hψ₁).2 du.1 du.2
    have hrhs_le := abs_flowRhsFunctional_sub_le hE κ f g ψ₁ ψ₂ du.1
    have hdrag_le := abs_electricDragForm_le hSob hE (ψ₁ - ψ₂) u₂.1 du.1
    have hquad : (μ / (2 * C_p ^ 2)) * ‖du.1‖ ^ 2 ≤
        (E_bar * (C_Sob ^ 2 * ‖u₂.1‖ + κ.upperConst) * ‖ψ₁ - ψ₂‖) * ‖du.1‖ := by
      calc (μ / (2 * C_p ^ 2)) * ‖du.1‖ ^ 2
          ≤ perturbedViscousBilin hSob hE μ ψ₁ du.1 du.1 := hcoerc
        _ = (flowRhsFunctional hE κ f g ψ₁ du.1 - flowRhsFunctional hE κ f g ψ₂ du.1) -
              electricDragForm E (ψ₁ - ψ₂) u₂.1 du.1 := hid
        _ ≤ |flowRhsFunctional hE κ f g ψ₁ du.1 - flowRhsFunctional hE κ f g ψ₂ du.1| +
              |electricDragForm E (ψ₁ - ψ₂) u₂.1 du.1| := by
            linarith [le_abs_self
              (flowRhsFunctional hE κ f g ψ₁ du.1 - flowRhsFunctional hE κ f g ψ₂ du.1),
              neg_le_abs (electricDragForm E (ψ₁ - ψ₂) u₂.1 du.1)]
        _ ≤ κ.upperConst * E_bar * ‖ψ₁ - ψ₂‖ * ‖du.1‖ +
              C_Sob ^ 2 * E_bar * ‖ψ₁ - ψ₂‖ * ‖u₂.1‖ * ‖du.1‖ := add_le_add hrhs_le hdrag_le
        _ = (E_bar * (C_Sob ^ 2 * ‖u₂.1‖ + κ.upperConst) * ‖ψ₁ - ψ₂‖) * ‖du.1‖ := by ring
    have hlin : (μ / (2 * C_p ^ 2)) * ‖du.1‖ ≤
        E_bar * (C_Sob ^ 2 * ‖u₂.1‖ + κ.upperConst) * ‖ψ₁ - ψ₂‖ := by
      refine le_of_mul_le_mul_right ?_ hdu_pos
      simpa [sq, mul_assoc] using hquad
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hlin
    have hgoal : ‖du.1‖ ≤
        (2 * C_p ^ 2 * E_bar / μ) * (C_Sob ^ 2 * ‖u₂.1‖ + κ.upperConst) * ‖ψ₁ - ψ₂‖ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hμ]
      linarith
    exact hgoal

private lemma electricDragForm_sub_trial {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar) (ψ_hat : SobolevH1 Ω)
    (u₁ u₂ v : TauCeti.PDE.SobolevH1Vec Ω) :
    electricDragForm E ψ_hat (u₁ - u₂) v =
      electricDragForm E ψ_hat u₁ v - electricDragForm E ψ_hat u₂ v := by
  rw [← electricDragBilin_apply hSob hE, map_sub, sub_apply,
    electricDragBilin_apply hSob hE, electricDragBilin_apply hSob hE]

/-! ### 3. Decoupled Poisson–Boltzmann Operator `S^elec` (`(2.7)`–`(2.9)`, `(2.14)`) -/

/-- Scalar electrostatic residual form `(κ(ψ), φ) + c(û; ψ, φ) + d(ψ, φ) - G(φ)` (`(2.7)`). -/
def elecResidualForm (κ : ElectrolyteChargeLaw) (ε : ℝ) (g : SobolevL2 Ω)
    (u_hat : TauCeti.PDE.SobolevH1Vec Ω) (ψ φ : SobolevH1 Ω) : ℝ :=
  ⟪chargePotentialL2 κ ψ, TauCeti.W1p.value φ⟫_ℝ +
    advectionForm u_hat ψ φ + diffusionBilin ε ψ φ - potentialRhsFunctional g φ

lemma elecResidualForm_add_test {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (κ : ElectrolyteChargeLaw) (ε : ℝ) (g : SobolevL2 Ω)
    (u_hat : TauCeti.PDE.SobolevH1Vec Ω) (ψ φ₁ φ₂ : SobolevH1 Ω) :
    elecResidualForm κ ε g u_hat ψ (φ₁ + φ₂) =
      elecResidualForm κ ε g u_hat ψ φ₁ + elecResidualForm κ ε g u_hat ψ φ₂ := by
  simp only [elecResidualForm]
  have hv : TauCeti.W1p.value (φ₁ + φ₂) = TauCeti.W1p.value φ₁ + TauCeti.W1p.value φ₂ := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  rw [hv, inner_add_right, advectionForm_add_test hSob u_hat ψ φ₁ φ₂, map_add, map_add]
  ring

lemma elecResidualForm_smul_test
    (κ : ElectrolyteChargeLaw) (ε r : ℝ) (g : SobolevL2 Ω)
    (u_hat : TauCeti.PDE.SobolevH1Vec Ω) (ψ φ : SobolevH1 Ω) :
    elecResidualForm κ ε g u_hat ψ (r • φ) =
      r * elecResidualForm κ ε g u_hat ψ φ := by
  simp only [elecResidualForm]
  have hv : TauCeti.W1p.value (r • φ) = r • TauCeti.W1p.value φ := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  rw [hv, inner_smul_right, advectionForm_smul_test u_hat ψ r φ, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Continuous dual functional `φ ↦ elecResidualForm κ ε g u_hat ψ φ` on `Φ₀`. -/
def elecResidualFunctional {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (κ : ElectrolyteChargeLaw) {ε : ℝ} (hε : 0 ≤ ε) (g : SobolevL2 Ω)
    (u_hat : TauCeti.PDE.SobolevH1Vec Ω) (Φ₀ : Submodule ℝ (SobolevH1 Ω))
    (ψ : Φ₀) : StrongDual ℝ Φ₀ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ elecResidualForm κ ε g u_hat ψ.1 φ.1
      map_add' := fun φ₁ φ₂ ↦ elecResidualForm_add_test hSob κ ε g u_hat ψ.1 φ₁.1 φ₂.1
      map_smul' := fun r φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact elecResidualForm_smul_test κ ε r g u_hat ψ.1 φ.1 }
    ((κ.upperConst + C_Sob ^ 2 * ‖u_hat‖ + ε) * ‖ψ.1‖ + ‖g‖)
    fun φ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, elecResidualForm, Real.norm_eq_abs,
        Submodule.norm_coe]
      have h1 : |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ| ≤
          κ.upperConst * ‖ψ.1‖ * ‖φ.1‖ := by
        calc |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ|
            ≤ ‖chargePotentialL2 κ ψ.1‖ * ‖TauCeti.W1p.value φ.1‖ := abs_real_inner_le_norm _ _
          _ ≤ (κ.upperConst * ‖ψ.1‖) * ‖φ.1‖ :=
              mul_le_mul (norm_chargePotentialL2_le κ ψ.1) (TauCeti.W1p.norm_value_le φ.1)
                (norm_nonneg _) (mul_nonneg κ.upperConst_pos.le (norm_nonneg _))
      have h2 := abs_advectionForm_le hSob u_hat ψ.1 φ.1
      have h3 := abs_diffusionBilin_le (Ω := Ω) hε ψ.1 φ.1
      have h4 := abs_potentialRhsFunctional_le g φ.1
      have htri :
          |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ +
              advectionForm u_hat ψ.1 φ.1 + diffusionBilin ε ψ.1 φ.1 -
              potentialRhsFunctional g φ.1| ≤
            |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ| +
              |advectionForm u_hat ψ.1 φ.1| + |diffusionBilin ε ψ.1 φ.1| +
              |potentialRhsFunctional g φ.1| := by
        calc |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ +
                advectionForm u_hat ψ.1 φ.1 + diffusionBilin ε ψ.1 φ.1 -
                potentialRhsFunctional g φ.1|
            ≤ |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ +
                advectionForm u_hat ψ.1 φ.1 + diffusionBilin ε ψ.1 φ.1| +
              |potentialRhsFunctional g φ.1| := abs_sub _ _
          _ ≤ |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ +
                advectionForm u_hat ψ.1 φ.1| + |diffusionBilin ε ψ.1 φ.1| +
              |potentialRhsFunctional g φ.1| := by
              gcongr; exact abs_add_le _ _
          _ ≤ |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ| +
                |advectionForm u_hat ψ.1 φ.1| + |diffusionBilin ε ψ.1 φ.1| +
              |potentialRhsFunctional g φ.1| := by
              gcongr; exact abs_add_le _ _
      calc |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ +
              advectionForm u_hat ψ.1 φ.1 + diffusionBilin ε ψ.1 φ.1 -
              potentialRhsFunctional g φ.1|
          ≤ |⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ| +
              |advectionForm u_hat ψ.1 φ.1| + |diffusionBilin ε ψ.1 φ.1| +
              |potentialRhsFunctional g φ.1| := htri
        _ ≤ κ.upperConst * ‖ψ.1‖ * ‖φ.1‖ + C_Sob ^ 2 * ‖u_hat‖ * ‖ψ.1‖ * ‖φ.1‖ +
              ε * ‖ψ.1‖ * ‖φ.1‖ + ‖g‖ * ‖φ.1‖ := by linarith
        _ = ((κ.upperConst + C_Sob ^ 2 * ‖u_hat‖ + ε) * ‖ψ.1‖ + ‖g‖) * ‖φ.1‖ := by ring

/-- Riesz-dual electrostatic residual operator `N : Φ₀ → Φ₀` (`(2.7)`). -/
def elecResidualOp {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (κ : ElectrolyteChargeLaw) {ε : ℝ} (hε : 0 ≤ ε) (g : SobolevL2 Ω)
    (u_hat : TauCeti.PDE.SobolevH1Vec Ω) (Φ₀ : Submodule ℝ (SobolevH1 Ω)) [CompleteSpace Φ₀]
    (ψ : Φ₀) : Φ₀ :=
  (InnerProductSpace.toDual ℝ Φ₀).symm (elecResidualFunctional hSob κ hε g u_hat Φ₀ ψ)

lemma inner_elecResidualOp {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (κ : ElectrolyteChargeLaw) {ε : ℝ} (hε : 0 ≤ ε) (g : SobolevL2 Ω)
    (u_hat : TauCeti.PDE.SobolevH1Vec Ω) (Φ₀ : Submodule ℝ (SobolevH1 Ω)) [CompleteSpace Φ₀]
    (ψ φ : Φ₀) :
    ⟪elecResidualOp hSob κ hε g u_hat Φ₀ ψ, φ⟫_ℝ =
      elecResidualForm κ ε g u_hat ψ.1 φ.1 := by
  simp [elecResidualOp, elecResidualFunctional]

private lemma charge_inner_sub_nonneg (κ : ElectrolyteChargeLaw) (ψ₁ ψ₂ : SobolevH1 Ω) :
    0 ≤ ⟪chargePotentialL2 κ ψ₁ - chargePotentialL2 κ ψ₂,
      TauCeti.W1p.value (ψ₁ - ψ₂)⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [Lp.coeFn_sub (chargePotentialL2 κ ψ₁) (chargePotentialL2 κ ψ₂),
    chargePotentialL2_coeFn_ae κ ψ₁, chargePotentialL2_coeFn_ae κ ψ₂,
    TauCeti.W1p.value_sub_ae ψ₁ ψ₂] with x hsub h1 h2 hval
  rw [Pi.zero_apply, RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, h1, h2, hval, mul_comm]
  exact le_trans (mul_nonneg κ.lowerConst_pos.le (sq_nonneg _))
    (κ.stronglyMonotone (TauCeti.W1p.value ψ₁ x) (TauCeti.W1p.value ψ₂ x))

/-- Strong monotonicity `(2.8)` of the electrostatic operator when `û ∈ W`:
`(κ(ψ₁) - κ(ψ₂), ψ₁ - ψ₂) + c(û; ψ₁ - ψ₂, ψ₁ - ψ₂) + d(ψ₁ - ψ₂, ψ₁ - ψ₂)
  ≥ (ε / (2 C_p^2)) ‖ψ₁ - ψ₂‖^2`. -/
theorem strong_monotonicity_elecForm {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)}
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw)
    {u_hat : V} (hu : u_hat ∈ velocityBallSet V ε C_p C_Sob)
    {ψ₁ ψ₂ : Φ₀} :
    (ε / (2 * C_p ^ 2)) * ‖ψ₁ - ψ₂‖ ^ 2 ≤
      ⟪chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1,
          TauCeti.W1p.value (ψ₁.1 - ψ₂.1)⟫_ℝ +
        advectionForm u_hat.1 (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) +
        diffusionBilin ε (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) := by
  have hκ := charge_inner_sub_nonneg κ ψ₁.1 ψ₂.1
  have hd := diffusionBilin_coercive hε.le hCp hpoinΦ (Submodule.sub_mem Φ₀ ψ₁.2 ψ₂.2)
  have hc_abs := abs_advectionForm_le hSob u_hat.1 (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1)
  have hc_coef : C_Sob ^ 2 * ‖u_hat.1‖ ≤ ε / (2 * C_p ^ 2) := by
    calc C_Sob ^ 2 * ‖u_hat.1‖
        ≤ C_Sob ^ 2 * (ε / (2 * C_p ^ 2 * C_Sob ^ 2)) :=
          mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = ε / (2 * C_p ^ 2) := by field_simp [hCp.ne', hSob.1.ne']
  have hc_neg : -((ε / (2 * C_p ^ 2)) * ‖ψ₁.1 - ψ₂.1‖ ^ 2) ≤
      advectionForm u_hat.1 (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) := by
    have h1 := neg_le_of_abs_le hc_abs
    have h2 : C_Sob ^ 2 * ‖u_hat.1‖ * ‖ψ₁.1 - ψ₂.1‖ * ‖ψ₁.1 - ψ₂.1‖ ≤
        (ε / (2 * C_p ^ 2)) * ‖ψ₁.1 - ψ₂.1‖ ^ 2 := by
      calc C_Sob ^ 2 * ‖u_hat.1‖ * ‖ψ₁.1 - ψ₂.1‖ * ‖ψ₁.1 - ψ₂.1‖
          = (C_Sob ^ 2 * ‖u_hat.1‖) * ‖ψ₁.1 - ψ₂.1‖ ^ 2 := by ring
        _ ≤ (ε / (2 * C_p ^ 2)) * ‖ψ₁.1 - ψ₂.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hc_coef (sq_nonneg _)
    linarith
  have hnorm_eq : ‖(ψ₁ - ψ₂ : Φ₀)‖ = ‖ψ₁.1 - ψ₂.1‖ := rfl
  rw [hnorm_eq]
  linarith [show (ε / C_p ^ 2) * ‖ψ₁.1 - ψ₂.1‖ ^ 2 - (ε / (2 * C_p ^ 2)) * ‖ψ₁.1 - ψ₂.1‖ ^ 2 =
    (ε / (2 * C_p ^ 2)) * ‖ψ₁.1 - ψ₂.1‖ ^ 2 by ring]

private lemma norm_elecResidualOp_sub_le {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    (Φ₀ : Submodule ℝ (SobolevH1 Ω)) [CompleteSpace Φ₀]
    (κ : ElectrolyteChargeLaw) (g : SobolevL2 Ω)
    {u_hat : V} (hu : u_hat ∈ velocityBallSet V ε C_p C_Sob)
    (ψ₁ ψ₂ : Φ₀) :
    ‖elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ -
      elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂‖ ≤
      (κ.upperConst + ε / (2 * C_p ^ 2) + ε) * ‖ψ₁ - ψ₂‖ := by
  let r1 := elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁
  let r2 := elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂
  let dN := r1 - r2
  by_cases hdN0 : dN = 0
  · change ‖dN‖ ≤ _; rw [hdN0, norm_zero]
    have := κ.upperConst_pos.le; positivity
  · have hdN_pos : 0 < ‖dN‖ := norm_pos_iff.mpr hdN0
    have hc_coef : C_Sob ^ 2 * ‖u_hat.1‖ ≤ ε / (2 * C_p ^ 2) := by
      calc C_Sob ^ 2 * ‖u_hat.1‖
          ≤ C_Sob ^ 2 * (ε / (2 * C_p ^ 2 * C_Sob ^ 2)) :=
            mul_le_mul_of_nonneg_left hu (sq_nonneg _)
        _ = ε / (2 * C_p ^ 2) := by field_simp [hCp.ne', hSob.1.ne']
    have hinner : ⟪dN, dN⟫_ℝ ≤ (κ.upperConst + ε / (2 * C_p ^ 2) + ε) * ‖ψ₁ - ψ₂‖ * ‖dN‖ := by
      have hadv : advectionForm u_hat.1 ψ₁.1 dN.1 - advectionForm u_hat.1 ψ₂.1 dN.1 =
          advectionForm u_hat.1 (ψ₁.1 - ψ₂.1) dN.1 :=
        (advectionForm_sub_trial hSob u_hat.1 ψ₁.1 ψ₂.1 dN.1).symm
      have hdiff : diffusionBilin ε ψ₁.1 dN.1 - diffusionBilin ε ψ₂.1 dN.1 =
          diffusionBilin ε (ψ₁.1 - ψ₂.1) dN.1 :=
        (congrFun (congrArg DFunLike.coe (map_sub (diffusionBilin ε) ψ₁.1 ψ₂.1)) dN.1).symm
      have h0 : ⟪dN, dN⟫_ℝ = ⟪r1, dN⟫_ℝ - ⟪r2, dN⟫_ℝ := inner_sub_left r1 r2 dN
      have hr1 := inner_elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ dN
      have hr2 := inner_elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂ dN
      have hin : inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1)
          (TauCeti.W1p.value dN.1) =
          inner ℝ (chargePotentialL2 κ ψ₁.1) (TauCeti.W1p.value dN.1) -
            inner ℝ (chargePotentialL2 κ ψ₂.1) (TauCeti.W1p.value dN.1) :=
        inner_sub_left (chargePotentialL2 κ ψ₁.1) (chargePotentialL2 κ ψ₂.1)
          (TauCeti.W1p.value dN.1)
      have hsub : ⟪dN, dN⟫_ℝ =
          inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1) (TauCeti.W1p.value dN.1) +
            advectionForm u_hat.1 (ψ₁.1 - ψ₂.1) dN.1 +
            diffusionBilin ε (ψ₁.1 - ψ₂.1) dN.1 := by
        dsimp only [elecResidualForm] at hr1 hr2
        linear_combination h0 + hr1 - hr2 - hin + hadv + hdiff
      have h1 : |inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1)
          (TauCeti.W1p.value dN.1)| ≤ κ.upperConst * ‖ψ₁ - ψ₂‖ * ‖dN‖ := by
        calc |inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1)
                (TauCeti.W1p.value dN.1)|
            ≤ ‖chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1‖ *
                ‖TauCeti.W1p.value dN.1‖ := abs_real_inner_le_norm _ _
          _ ≤ (κ.upperConst * ‖ψ₁.1 - ψ₂.1‖) * ‖dN.1‖ :=
              mul_le_mul (norm_chargePotentialL2_sub_le κ ψ₁.1 ψ₂.1)
                (TauCeti.W1p.norm_value_le dN.1) (norm_nonneg _)
                (mul_nonneg κ.upperConst_pos.le (norm_nonneg _))
      have h2 : |advectionForm u_hat.1 (ψ₁.1 - ψ₂.1) dN.1| ≤
          (ε / (2 * C_p ^ 2)) * ‖ψ₁ - ψ₂‖ * ‖dN‖ := by
        calc |advectionForm u_hat.1 (ψ₁.1 - ψ₂.1) dN.1|
            ≤ C_Sob ^ 2 * ‖u_hat.1‖ * ‖ψ₁.1 - ψ₂.1‖ * ‖dN.1‖ :=
              abs_advectionForm_le hSob u_hat.1 _ _
          _ = (C_Sob ^ 2 * ‖u_hat.1‖) * ‖ψ₁ - ψ₂‖ * ‖dN‖ := rfl
          _ ≤ (ε / (2 * C_p ^ 2)) * ‖ψ₁ - ψ₂‖ * ‖dN‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc_coef (norm_nonneg _)) (norm_nonneg _)
      have h3 := abs_diffusionBilin_le (Ω := Ω) hε.le (ψ₁.1 - ψ₂.1) dN.1
      let a := inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1)
        (TauCeti.W1p.value dN.1)
      let b := advectionForm u_hat.1 (ψ₁.1 - ψ₂.1) dN.1
      let c := diffusionBilin ε (ψ₁.1 - ψ₂.1) dN.1
      calc inner ℝ dN dN
          = a + b + c := hsub
        _ ≤ |a| + |b| + |c| :=
            add_le_add (add_le_add (le_abs_self a) (le_abs_self b)) (le_abs_self c)
        _ ≤ κ.upperConst * ‖ψ₁ - ψ₂‖ * ‖dN‖ +
              (ε / (2 * C_p ^ 2)) * ‖ψ₁ - ψ₂‖ * ‖dN‖ +
              ε * ‖ψ₁ - ψ₂‖ * ‖dN‖ :=
            add_le_add (add_le_add h1 h2) h3
        _ = (κ.upperConst + ε / (2 * C_p ^ 2) + ε) * ‖ψ₁ - ψ₂‖ * ‖dN‖ := by ring
    have hsq : ‖dN‖ * ‖dN‖ ≤ ((κ.upperConst + ε / (2 * C_p ^ 2) + ε) * ‖ψ₁ - ψ₂‖) * ‖dN‖ := by
      calc ‖dN‖ * ‖dN‖ = ‖dN‖ ^ 2 := (sq ‖dN‖).symm
        _ = inner ℝ dN dN := (real_inner_self_eq_norm_sq dN).symm
        _ ≤ (κ.upperConst + ε / (2 * C_p ^ 2) + ε) * ‖ψ₁ - ψ₂‖ * ‖dN‖ := hinner
    exact le_of_mul_le_mul_right hsq hdN_pos

/-- Zarantonello contractive fixed-point step `ψ ↦ ψ - (m / M²) N(ψ)` for `elecResidualOp`. -/
def zarantonelloStep {C_Sob : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    (κ : ElectrolyteChargeLaw) {ε : ℝ} (hε : 0 < ε) (C_p : ℝ) (g : SobolevL2 Ω)
    (u_hat : TauCeti.PDE.SobolevH1Vec Ω) (Φ₀ : Submodule ℝ (SobolevH1 Ω)) [CompleteSpace Φ₀]
    (ψ : Φ₀) : Φ₀ :=
  let m := ε / (2 * C_p ^ 2)
  let M := κ.upperConst + ε / (2 * C_p ^ 2) + ε
  ψ - (m / M ^ 2) • elecResidualOp hSob κ hε.le g u_hat Φ₀ ψ

private lemma zarantonello_step_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (dψ dN : H) {m M : ℝ} (hm : 0 ≤ m) (hM : 0 < M)
    (hmon : m * ‖dψ‖ ^ 2 ≤ inner ℝ dN dψ) (hlip : ‖dN‖ ≤ M * ‖dψ‖) :
    ‖dψ - (m / M ^ 2) • dN‖ ^ 2 ≤ (1 - m ^ 2 / M ^ 2) * ‖dψ‖ ^ 2 := by
  have hτ_pos : 0 ≤ m / M ^ 2 := by positivity
  have hlip_sq : ‖dN‖ ^ 2 ≤ M ^ 2 * ‖dψ‖ ^ 2 := by
    calc ‖dN‖ ^ 2 ≤ (M * ‖dψ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = M ^ 2 * ‖dψ‖ ^ 2 := mul_pow _ _ 2
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ_pos,
    inner_smul_right, real_inner_comm]
  have halg : 1 - 2 * (m / M ^ 2) * m + (m / M ^ 2) ^ 2 * M ^ 2 = 1 - m ^ 2 / M ^ 2 := by
    field_simp [hM.ne']
    ring
  calc ‖dψ‖ ^ 2 - 2 * ((m / M ^ 2) * ⟪dN, dψ⟫_ℝ) + ((m / M ^ 2) * ‖dN‖) ^ 2
      = ‖dψ‖ ^ 2 - 2 * (m / M ^ 2) * ⟪dN, dψ⟫_ℝ + (m / M ^ 2) ^ 2 * ‖dN‖ ^ 2 := by ring
    _ ≤ ‖dψ‖ ^ 2 - 2 * (m / M ^ 2) * (m * ‖dψ‖ ^ 2) +
          (m / M ^ 2) ^ 2 * (M ^ 2 * ‖dψ‖ ^ 2) := by
        nlinarith [sq_nonneg (m / M ^ 2)]
    _ = (1 - 2 * (m / M ^ 2) * m + (m / M ^ 2) ^ 2 * M ^ 2) * ‖dψ‖ ^ 2 := by ring
    _ = (1 - m ^ 2 / M ^ 2) * ‖dψ‖ ^ 2 := by rw [halg]

private lemma elecResidualOp_stronglyMonotone {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (g : SobolevL2 Ω)
    {u_hat : V} (hu : u_hat ∈ velocityBallSet V ε C_p C_Sob) (ψ₁ ψ₂ : Φ₀) :
    (ε / (2 * C_p ^ 2)) * ‖ψ₁ - ψ₂‖ ^ 2 ≤
      inner ℝ (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ -
        elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂) (ψ₁ - ψ₂) := by
  have h1 := strong_monotonicity_elecForm hε hCp hSob hpoinΦ κ hu (ψ₁ := ψ₁) (ψ₂ := ψ₂)
  have hadv : advectionForm u_hat.1 ψ₁.1 (ψ₁.1 - ψ₂.1) -
      advectionForm u_hat.1 ψ₂.1 (ψ₁.1 - ψ₂.1) =
      advectionForm u_hat.1 (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) :=
    (advectionForm_sub_trial hSob u_hat.1 ψ₁.1 ψ₂.1 (ψ₁.1 - ψ₂.1)).symm
  have hdiff : diffusionBilin ε ψ₁.1 (ψ₁.1 - ψ₂.1) -
      diffusionBilin ε ψ₂.1 (ψ₁.1 - ψ₂.1) =
      diffusionBilin ε (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) :=
    (congrFun (congrArg DFunLike.coe (map_sub (diffusionBilin ε) ψ₁.1 ψ₂.1))
      (ψ₁.1 - ψ₂.1)).symm
  have h0 : inner ℝ (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ -
      elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂) (ψ₁ - ψ₂) =
      inner ℝ (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁) (ψ₁ - ψ₂) -
        inner ℝ (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂) (ψ₁ - ψ₂) :=
    inner_sub_left _ _ _
  have hr1 := inner_elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ (ψ₁ - ψ₂)
  have hr2 := inner_elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂ (ψ₁ - ψ₂)
  have hin : inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1)
      (TauCeti.W1p.value (ψ₁.1 - ψ₂.1)) =
      inner ℝ (chargePotentialL2 κ ψ₁.1) (TauCeti.W1p.value (ψ₁.1 - ψ₂.1)) -
        inner ℝ (chargePotentialL2 κ ψ₂.1) (TauCeti.W1p.value (ψ₁.1 - ψ₂.1)) :=
    inner_sub_left (chargePotentialL2 κ ψ₁.1) (chargePotentialL2 κ ψ₂.1)
      (TauCeti.W1p.value (ψ₁.1 - ψ₂.1))
  have h2 : inner ℝ (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ -
      elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂) (ψ₁ - ψ₂) =
      inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1)
          (TauCeti.W1p.value (ψ₁.1 - ψ₂.1)) +
        advectionForm u_hat.1 (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) +
        diffusionBilin ε (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) := by
    dsimp only [elecResidualForm] at hr1 hr2
    linear_combination h0 + hr1 - hr2 - hin + hadv + hdiff
  linarith

lemma zarantonelloStep_contractingWith {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (g : SobolevL2 Ω)
    {u_hat : V} (hu : u_hat ∈ velocityBallSet V ε C_p C_Sob) :
    ∃ k : NNReal, ContractingWith k (zarantonelloStep hSob κ hε C_p g u_hat.1 Φ₀) := by
  have hm_pos : 0 < ε / (2 * C_p ^ 2) := by positivity
  have hM_pos : 0 < κ.upperConst + ε / (2 * C_p ^ 2) + ε := by
    have := κ.upperConst_pos; positivity
  have hm_lt_M : ε / (2 * C_p ^ 2) < κ.upperConst + ε / (2 * C_p ^ 2) + ε := by
    linarith [κ.upperConst_pos]
  have hratio_pos :
      0 < (ε / (2 * C_p ^ 2)) ^ 2 / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2 := by
    positivity
  have hratio_lt_one :
      (ε / (2 * C_p ^ 2)) ^ 2 / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hM_pos)]
    exact sq_lt_sq' (by linarith) hm_lt_M
  let k : NNReal :=
    ⟨Real.sqrt
      (1 - (ε / (2 * C_p ^ 2)) ^ 2 / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2),
      Real.sqrt_nonneg _⟩
  have hk_lt_one : k < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    change Real.sqrt
      (1 - (ε / (2 * C_p ^ 2)) ^ 2 / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2) < 1
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  refine ⟨k, hk_lt_one, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (mul_nonneg k.coe_nonneg (norm_nonneg _))
  have hdiff_eq : zarantonelloStep hSob κ hε C_p g u_hat.1 Φ₀ ψ₁ -
      zarantonelloStep hSob κ hε C_p g u_hat.1 Φ₀ ψ₂ =
      (ψ₁ - ψ₂) - ((ε / (2 * C_p ^ 2)) / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2) •
        (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ -
          elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂) := by
    have hsmul := smul_sub
      ((ε / (2 * C_p ^ 2)) / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2)
      (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁)
      (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂)
    calc (ψ₁ - ((ε / (2 * C_p ^ 2)) / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2) •
            elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁) -
          (ψ₂ - ((ε / (2 * C_p ^ 2)) / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2) •
            elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂)
        = (ψ₁ - ψ₂) -
            (((ε / (2 * C_p ^ 2)) / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2) •
              elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ -
              ((ε / (2 * C_p ^ 2)) / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2) •
                elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂) :=
          sub_sub_sub_comm _ _ _ _
      _ = (ψ₁ - ψ₂) -
            ((ε / (2 * C_p ^ 2)) / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2) •
              (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ -
                elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂) :=
          congrArg ((ψ₁ - ψ₂) - ·) hsmul.symm
  have hsq_bound := zarantonello_step_norm_sq (ψ₁ - ψ₂)
    (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ -
      elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂)
    hm_pos.le hM_pos
    (elecResidualOp_stronglyMonotone hε hCp hSob hpoinΦ κ g hu ψ₁ ψ₂)
    (norm_elecResidualOp_sub_le hε hCp hSob Φ₀ κ g hu ψ₁ ψ₂)
  have hk_sq : (k : ℝ) ^ 2 =
      1 - (ε / (2 * C_p ^ 2)) ^ 2 / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2 :=
    Real.sq_sqrt (by linarith)
  calc ‖zarantonelloStep hSob κ hε C_p g u_hat.1 Φ₀ ψ₁ -
          zarantonelloStep hSob κ hε C_p g u_hat.1 Φ₀ ψ₂‖ ^ 2
      = ‖(ψ₁ - ψ₂) -
          ((ε / (2 * C_p ^ 2)) / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2) •
            (elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₁ -
              elecResidualOp hSob κ hε.le g u_hat.1 Φ₀ ψ₂)‖ ^ 2 :=
        congrArg (fun x ↦ ‖x‖ ^ 2) hdiff_eq
    _ ≤ (1 - (ε / (2 * C_p ^ 2)) ^ 2 / (κ.upperConst + ε / (2 * C_p ^ 2) + ε) ^ 2) *
          ‖ψ₁ - ψ₂‖ ^ 2 := hsq_bound
    _ = (k : ℝ) ^ 2 * ‖ψ₁ - ψ₂‖ ^ 2 := congrArg (· * ‖ψ₁ - ψ₂‖ ^ 2) hk_sq.symm
    _ = ((k : ℝ) * ‖ψ₁ - ψ₂‖) ^ 2 := (mul_pow _ _ 2).symm

/-- Decoupled electrostatic solution operator `S^elec(û) = ψ ∈ Φ₀` (`(2.7)`), constructed
unconditionally via Zarantonello's contraction on the Hilbert space `Φ₀`. -/
def elecSolutionOp {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (g : SobolevL2 Ω)
    {u_hat : V} (hu : u_hat ∈ velocityBallSet V ε C_p C_Sob) : Φ₀ :=
  (zarantonelloStep_contractingWith hε hCp hSob hpoinΦ κ g hu).choose_spec.efixedPoint
    (zarantonelloStep hSob κ hε C_p g u_hat.1 Φ₀) 0 (edist_ne_top _ _)

theorem elecSolutionOp_eq {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (g : SobolevL2 Ω)
    {u_hat : V} (hu : u_hat ∈ velocityBallSet V ε C_p C_Sob) (φ : Φ₀) :
    ⟪chargePotentialL2 κ (elecSolutionOp hε hCp hSob hpoinΦ κ g hu).1,
        TauCeti.W1p.value φ.1⟫_ℝ +
      advectionForm u_hat.1 (elecSolutionOp hε hCp hSob hpoinΦ κ g hu).1 φ.1 +
      diffusionBilin ε (elecSolutionOp hε hCp hSob hpoinΦ κ g hu).1 φ.1 =
      potentialRhsFunctional g φ.1 := by
  have hcw := zarantonelloStep_contractingWith hε hCp hSob hpoinΦ κ g hu
  have hfp : zarantonelloStep hSob κ hε C_p g u_hat.1 Φ₀
      (elecSolutionOp hε hCp hSob hpoinΦ κ g hu) =
      elecSolutionOp hε hCp hSob hpoinΦ κ g hu :=
    hcw.choose_spec.efixedPoint_isFixedPt (edist_ne_top _ _)
  let m := ε / (2 * C_p ^ 2)
  let M := κ.upperConst + ε / (2 * C_p ^ 2) + ε
  have hm_pos : 0 < m := by positivity
  have hM_pos : 0 < M := by have := κ.upperConst_pos; positivity
  have hτ_ne : m / M ^ 2 ≠ 0 := by positivity
  have hN0 : elecResidualOp hSob κ hε.le g u_hat.1 Φ₀
      (elecSolutionOp hε hCp hSob hpoinΦ κ g hu) = 0 := by
    have hsmul : (m / M ^ 2) • elecResidualOp hSob κ hε.le g u_hat.1 Φ₀
        (elecSolutionOp hε hCp hSob hpoinΦ κ g hu) = 0 := by
      have : elecSolutionOp hε hCp hSob hpoinΦ κ g hu -
          (m / M ^ 2) • elecResidualOp hSob κ hε.le g u_hat.1 Φ₀
            (elecSolutionOp hε hCp hSob hpoinΦ κ g hu) =
          elecSolutionOp hε hCp hSob hpoinΦ κ g hu := hfp
      exact sub_eq_self.mp this
    exact (smul_eq_zero.mp hsmul).resolve_left hτ_ne
  have hinner := inner_elecResidualOp hSob κ hε.le g u_hat.1 Φ₀
    (elecSolutionOp hε hCp hSob hpoinΦ κ g hu) φ
  rw [hN0, inner_zero_left] at hinner
  dsimp only [elecResidualForm] at hinner
  exact sub_eq_zero.mp hinner.symm

theorem eq_elecSolutionOp {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (g : SobolevL2 Ω)
    {u_hat : V} (hu : u_hat ∈ velocityBallSet V ε C_p C_Sob)
    {ψ : Φ₀}
    (hψ : ∀ φ : Φ₀,
      ⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value φ.1⟫_ℝ +
        advectionForm u_hat.1 ψ.1 φ.1 + diffusionBilin ε ψ.1 φ.1 =
        potentialRhsFunctional g φ.1) :
    ψ = elecSolutionOp hε hCp hSob hpoinΦ κ g hu := by
  let ψ₂ := elecSolutionOp hε hCp hSob hpoinΦ κ g hu
  let dψ := ψ - ψ₂
  by_cases hd0 : dψ = 0
  · exact sub_eq_zero.mp hd0
  · have hd_pos : 0 < ‖dψ‖ := norm_pos_iff.mpr hd0
    have hmon := strong_monotonicity_elecForm hε hCp hSob hpoinΦ κ hu (ψ₁ := ψ) (ψ₂ := ψ₂)
    have h1 := hψ dψ
    have h2 := elecSolutionOp_eq hε hCp hSob hpoinΦ κ g hu dψ
    have hadv : advectionForm u_hat.1 (ψ.1 - ψ₂.1) dψ.1 =
        advectionForm u_hat.1 ψ.1 dψ.1 - advectionForm u_hat.1 ψ₂.1 dψ.1 :=
      advectionForm_sub_trial hSob u_hat.1 ψ.1 ψ₂.1 dψ.1
    have hdiff : diffusionBilin ε (ψ.1 - ψ₂.1) dψ.1 =
        diffusionBilin ε ψ.1 dψ.1 - diffusionBilin ε ψ₂.1 dψ.1 :=
      congrFun (congrArg DFunLike.coe (map_sub (diffusionBilin ε) ψ.1 ψ₂.1)) dψ.1
    have hin : inner ℝ (chargePotentialL2 κ ψ.1 - chargePotentialL2 κ ψ₂.1)
        (TauCeti.W1p.value (ψ.1 - ψ₂.1)) =
        inner ℝ (chargePotentialL2 κ ψ.1) (TauCeti.W1p.value dψ.1) -
          inner ℝ (chargePotentialL2 κ ψ₂.1) (TauCeti.W1p.value dψ.1) :=
      inner_sub_left (chargePotentialL2 κ ψ.1) (chargePotentialL2 κ ψ₂.1)
        (TauCeti.W1p.value dψ.1)
    have hsub :
        inner ℝ (chargePotentialL2 κ ψ.1 - chargePotentialL2 κ ψ₂.1)
            (TauCeti.W1p.value (ψ.1 - ψ₂.1)) +
          advectionForm u_hat.1 (ψ.1 - ψ₂.1) (ψ.1 - ψ₂.1) +
          diffusionBilin ε (ψ.1 - ψ₂.1) (ψ.1 - ψ₂.1) = 0 := by
      change inner ℝ (chargePotentialL2 κ ψ.1 - chargePotentialL2 κ ψ₂.1)
          (TauCeti.W1p.value (ψ.1 - ψ₂.1)) +
        advectionForm u_hat.1 (ψ.1 - ψ₂.1) dψ.1 +
        diffusionBilin ε (ψ.1 - ψ₂.1) dψ.1 = 0
      linear_combination h1 - h2 + hin + hadv + hdiff
    have hpos_lhs : 0 < (ε / (2 * C_p ^ 2)) * ‖dψ‖ ^ 2 := by positivity
    linarith

/-- Stability estimate `(2.9)` of `S^elec`:
`‖S^elec(û)‖ ≤ (2 C_p^2 / ε) ‖g‖`. -/
theorem norm_elecSolutionOp_le {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (g : SobolevL2 Ω)
    {u_hat : V} (hu : u_hat ∈ velocityBallSet V ε C_p C_Sob) :
    ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g hu : SobolevH1 Ω)‖ ≤ (2 * C_p ^ 2 / ε) * ‖g‖ := by
  let ψ := elecSolutionOp hε hCp hSob hpoinΦ κ g hu
  by_cases hψ0 : ψ = 0
  · have hval0 : (elecSolutionOp hε hCp hSob hpoinΦ κ g hu : SobolevH1 Ω) = 0 :=
      congrArg Subtype.val hψ0
    rw [hval0, norm_zero]
    positivity
  · have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
    have hmon := strong_monotonicity_elecForm hε hCp hSob hpoinΦ κ hu (ψ₁ := ψ) (ψ₂ := 0)
    have heq := elecSolutionOp_eq hε hCp hSob hpoinΦ κ g hu ψ
    have h0 : chargePotentialL2 κ (0 : SobolevH1 Ω) = 0 := by
      refine Lp.ext ?_
      have hv0 : TauCeti.W1p.value (0 : SobolevH1 Ω) = 0 := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
      filter_upwards [chargePotentialL2_coeFn_ae κ (0 : SobolevH1 Ω),
        Lp.coeFn_zero ℝ 2 (domainMeasure Ω)] with x hx hz
      rw [hx, hz, Pi.zero_apply, hv0, hz, Pi.zero_apply, κ.map_zero]
    simp only [sub_zero, ZeroMemClass.coe_zero, h0] at hmon
    have hrhs := abs_potentialRhsFunctional_le g ψ.1
    have hquad : (ε / (2 * C_p ^ 2)) * ‖ψ‖ ^ 2 ≤ ‖g‖ * ‖ψ‖ := by
      calc (ε / (2 * C_p ^ 2)) * ‖ψ‖ ^ 2
          ≤ ⟪chargePotentialL2 κ ψ.1, TauCeti.W1p.value ψ.1⟫_ℝ +
              advectionForm u_hat.1 ψ.1 ψ.1 + diffusionBilin ε ψ.1 ψ.1 := hmon
        _ = potentialRhsFunctional g ψ.1 := heq
        _ ≤ |potentialRhsFunctional g ψ.1| := le_abs_self _
        _ ≤ ‖g‖ * ‖ψ.1‖ := hrhs
        _ = ‖g‖ * ‖ψ‖ := rfl
    have hlin : (ε / (2 * C_p ^ 2)) * ‖ψ‖ ≤ ‖g‖ := by
      refine le_of_mul_le_mul_right ?_ hψ_pos
      simpa [sq, mul_assoc] using hquad
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hlin
    rw [Submodule.norm_coe, div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith

/-- Lipschitz continuity `(2.14)` of `S^elec` on `W`:
`‖S^elec(û₁) - S^elec(û₂)‖ ≤ (2 C_Sob^2 C_p^2 / ε) ‖S^elec(û₂)‖ ‖û₁ - û₂‖`. -/
theorem norm_elecSolutionOp_sub_le {ε C_p C_Sob : ℝ}
    (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (g : SobolevL2 Ω)
    {u₁ u₂ : V}
    (hu₁ : u₁ ∈ velocityBallSet V ε C_p C_Sob)
    (hu₂ : u₂ ∈ velocityBallSet V ε C_p C_Sob) :
    ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g hu₁ : SobolevH1 Ω) -
      (elecSolutionOp hε hCp hSob hpoinΦ κ g hu₂ : SobolevH1 Ω)‖ ≤
      (2 * C_Sob ^ 2 * C_p ^ 2 / ε) *
        ‖(elecSolutionOp hε hCp hSob hpoinΦ κ g hu₂ : SobolevH1 Ω)‖ *
        ‖(u₁ : TauCeti.PDE.SobolevH1Vec Ω) - u₂‖ := by
  let ψ₁ := elecSolutionOp hε hCp hSob hpoinΦ κ g hu₁
  let ψ₂ := elecSolutionOp hε hCp hSob hpoinΦ κ g hu₂
  let dψ := ψ₁ - ψ₂
  by_cases hd0 : dψ = 0
  · have hsub0 : (ψ₁ : SobolevH1 Ω) - ψ₂ = 0 := congrArg Subtype.val hd0
    rw [hsub0, norm_zero]
    positivity
  · have hd_pos : 0 < ‖dψ‖ := norm_pos_iff.mpr hd0
    have hmon := strong_monotonicity_elecForm hε hCp hSob hpoinΦ κ hu₁ (ψ₁ := ψ₁) (ψ₂ := ψ₂)
    have heq1 := elecSolutionOp_eq hε hCp hSob hpoinΦ κ g hu₁ dψ
    have heq2 := elecSolutionOp_eq hε hCp hSob hpoinΦ κ g hu₂ dψ
    have hadv1 : advectionForm u₁.1 (ψ₁.1 - ψ₂.1) dψ.1 =
        advectionForm u₁.1 ψ₁.1 dψ.1 - advectionForm u₁.1 ψ₂.1 dψ.1 :=
      advectionForm_sub_trial hSob u₁.1 ψ₁.1 ψ₂.1 dψ.1
    have hadv2 : advectionForm (u₁.1 - u₂.1) ψ₂.1 dψ.1 =
        advectionForm u₁.1 ψ₂.1 dψ.1 - advectionForm u₂.1 ψ₂.1 dψ.1 :=
      advectionForm_sub_vel hSob u₁.1 u₂.1 ψ₂.1 dψ.1
    have hdiff : diffusionBilin ε (ψ₁.1 - ψ₂.1) dψ.1 =
        diffusionBilin ε ψ₁.1 dψ.1 - diffusionBilin ε ψ₂.1 dψ.1 :=
      congrFun (congrArg DFunLike.coe (map_sub (diffusionBilin ε) ψ₁.1 ψ₂.1)) dψ.1
    have hin : inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1)
        (TauCeti.W1p.value (ψ₁.1 - ψ₂.1)) =
        inner ℝ (chargePotentialL2 κ ψ₁.1) (TauCeti.W1p.value dψ.1) -
          inner ℝ (chargePotentialL2 κ ψ₂.1) (TauCeti.W1p.value dψ.1) :=
      inner_sub_left (chargePotentialL2 κ ψ₁.1) (chargePotentialL2 κ ψ₂.1)
        (TauCeti.W1p.value dψ.1)
    have hid :
        inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1)
            (TauCeti.W1p.value (ψ₁.1 - ψ₂.1)) +
          advectionForm u₁.1 (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) +
          diffusionBilin ε (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) =
          -advectionForm (u₁.1 - u₂.1) ψ₂.1 dψ.1 := by
      change inner ℝ (chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1)
          (TauCeti.W1p.value (ψ₁.1 - ψ₂.1)) +
        advectionForm u₁.1 (ψ₁.1 - ψ₂.1) dψ.1 +
        diffusionBilin ε (ψ₁.1 - ψ₂.1) dψ.1 =
        -advectionForm (u₁.1 - u₂.1) ψ₂.1 dψ.1
      linear_combination heq1 - heq2 + hin + hadv1 + hadv2 + hdiff
    have hadv_le := abs_advectionForm_le hSob (u₁.1 - u₂.1) ψ₂.1 dψ.1
    have hquad : (ε / (2 * C_p ^ 2)) * ‖dψ‖ ^ 2 ≤
        (C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖) * ‖dψ‖ := by
      calc (ε / (2 * C_p ^ 2)) * ‖dψ‖ ^ 2
          ≤ ⟪chargePotentialL2 κ ψ₁.1 - chargePotentialL2 κ ψ₂.1,
              TauCeti.W1p.value (ψ₁.1 - ψ₂.1)⟫_ℝ +
            advectionForm u₁.1 (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) +
            diffusionBilin ε (ψ₁.1 - ψ₂.1) (ψ₁.1 - ψ₂.1) := hmon
        _ = -advectionForm (u₁.1 - u₂.1) ψ₂.1 dψ.1 := hid
        _ ≤ |advectionForm (u₁.1 - u₂.1) ψ₂.1 dψ.1| := neg_le_abs _
        _ ≤ C_Sob ^ 2 * ‖u₁.1 - u₂.1‖ * ‖ψ₂.1‖ * ‖dψ.1‖ := hadv_le
        _ = (C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖) * ‖dψ‖ := by
            have h1 : C_Sob ^ 2 * ‖u₁.1 - u₂.1‖ * ‖ψ₂.1‖ * ‖dψ.1‖ =
                C_Sob ^ 2 * ‖u₁.1 - u₂.1‖ * ‖ψ₂.1‖ * ‖dψ‖ := rfl
            linarith [h1, show C_Sob ^ 2 * ‖u₁.1 - u₂.1‖ * ‖ψ₂.1‖ * ‖dψ‖ =
              (C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖) * ‖dψ‖ by ring]
    have hlin : (ε / (2 * C_p ^ 2)) * ‖dψ‖ ≤ C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖ := by
      have hsq : ((ε / (2 * C_p ^ 2)) * ‖dψ‖) * ‖dψ‖ ≤
          (C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖) * ‖dψ‖ := by
        calc ((ε / (2 * C_p ^ 2)) * ‖dψ‖) * ‖dψ‖
            = (ε / (2 * C_p ^ 2)) * ‖dψ‖ ^ 2 := by ring
          _ ≤ (C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖) * ‖dψ‖ := hquad
      exact le_of_mul_le_mul_right hsq hd_pos
    change ‖dψ‖ ≤ _
    have hmul : ε * ‖dψ‖ ≤ 2 * C_p ^ 2 * C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖ := by
      have h2Cp : 0 < 2 * C_p ^ 2 := by positivity
      have h1 : ε * ‖dψ‖ ≤ (C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖) * (2 * C_p ^ 2) := by
        have hlin' : (ε * ‖dψ‖) / (2 * C_p ^ 2) ≤ C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖ := by
          linarith [show (ε / (2 * C_p ^ 2)) * ‖dψ‖ = (ε * ‖dψ‖) / (2 * C_p ^ 2) by ring]
        exact (div_le_iff₀ h2Cp).1 hlin'
      linarith [show (C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖) * (2 * C_p ^ 2) =
        2 * C_p ^ 2 * C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖ by ring]
    calc ‖dψ‖
        = (ε * ‖dψ‖) / ε := (mul_div_cancel_left₀ ‖dψ‖ hε.ne').symm
      _ ≤ (2 * C_p ^ 2 * C_Sob ^ 2 * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖) / ε :=
          div_le_div_of_nonneg_right hmul hε.le
      _ = (2 * C_Sob ^ 2 * C_p ^ 2 / ε) * ‖ψ₂.1‖ * ‖u₁.1 - u₂.1‖ := by ring

end

end Papers.arxiv_2502_06455

end
