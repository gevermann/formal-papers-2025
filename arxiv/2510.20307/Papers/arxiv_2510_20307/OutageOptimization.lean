module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris, "Ergodic Mutual Information and Outage
   Probability for SIM-Assisted Holographic MIMO Communications", arXiv:2510.20307 (v1),
   https://arxiv.org/abs/2510.20307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Wirtinger
public import PaperLib.Probability.RandomMatrix.KroneckerCapacity
public import PaperLib.Probability.RandomMatrix.KroneckerFixedPoint
public import Papers.arxiv_2510_20307.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Outage Probability, Joint SIM Optimization, and Implicit Fixed-Point Calculus

Formalizes exact outage probability, Theorem 3 (asymptotic Gaussian outage approximation),
Gaussian-approximated outage objective, compactness of the feasible SIM phase manifold, smooth
implicit differentiation and continuity of `kroneckerFixedPoint`, unconditional global minimizer
existence, projected gradient algorithm feasibility, and master SIM conjugate Wirtinger identities.

## Source correspondence

* `arXiv:2510.20307v1`: `\label{outageProb}`, Theorem 3, optimization problem, and projected
  gradient algorithm.

All results in this module are proved under standard Lean axioms, with
`sim_outageProb_approx_tendsto` and `sim_outageProb_approx_pointwise_sim` invoking
`ProbabilityTheory.hachem_kronecker_outage_prob_approx`.
-/

public section

namespace Papers.arxiv_2510_20307

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Exact Outage Probability, Theorem 3, Objective, and Feasible Manifold -/

section OutageProb
variable {Nr Nt N M : ℕ} (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
  (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ) (β ρ : ℝ)
/-- Exact outage probability `P(C(ρ) < R)` under `rayleighChannelLaw N M β`. -/
noncomputable def outageProb (R : ℝ) : ℝ :=
  (rayleighChannelLaw N M β).real {G_tilde | mutualInfo ρ (totalChannel D RR RT P G_tilde) < R}
/-- Explicit measure-theoretic formula for `outageProb`. -/
theorem outageProb_def (R : ℝ) : outageProb D RR RT P β ρ R = (rayleighChannelLaw N M β).real
    {G_tilde | mutualInfo ρ (totalChannel D RR RT P G_tilde) < R} := by rfl
/-- Exact outage probability is nonnegative. -/
theorem outageProb_nonneg (R : ℝ) : 0 ≤ outageProb D RR RT P β ρ R := by
  rw [outageProb_def]; exact measureReal_nonneg
/-- Exact outage probability is bounded above by `1`. -/
theorem outageProb_le_one (R : ℝ) : outageProb D RR RT P β ρ R ≤ 1 := by
  rw [outageProb_def]; exact measureReal_le_one
/-- Exact outage probability is monotone nondecreasing in the target rate threshold `R`. -/
theorem outageProb_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    outageProb D RR RT P β ρ R₁ ≤ outageProb D RR RT P β ρ R₂ := by
  rw [outageProb_def, outageProb_def]; exact measureReal_mono fun _ hG ↦ lt_of_lt_of_le hG hR
end OutageProb

section SIMObj
variable {Nr Nt M N L K : ℕ} (arch : SIMArchitecture Nr Nt M N L K)
  (RR : Matrix (Fin N) (Fin N) ℂ) (RT : Matrix (Fin M) (Fin M) ℂ) (α ρ : ℝ)
/-- Phase-dependent deterministic ergodic mutual information `C̄(φ, ψ)`. -/
noncomputable def simMeanMI (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) : ℝ :=
  kroneckerDetEquiv (equivRxCorr RR (arch.rxMatrix ψ)) (equivTxCorr RT (arch.txMatrix φ)) α ρ
/-- Explicit formula for `simMeanMI`. -/
theorem simMeanMI_def (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) :
    simMeanMI arch RR RT α ρ φ ψ = kroneckerDetEquiv
      (equivRxCorr RR (arch.rxMatrix ψ)) (equivTxCorr RT (arch.txMatrix φ)) α ρ := by rfl
/-- Phase-dependent asymptotic mutual information fluctuation variance `V(φ, ψ)`. -/
noncomputable def simVarMI (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) : ℝ :=
  kroneckerVariance (equivRxCorr RR (arch.rxMatrix ψ)) (equivTxCorr RT (arch.txMatrix φ)) α ρ
/-- Explicit formula for `simVarMI`. -/
theorem simVarMI_def (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) :
    simVarMI arch RR RT α ρ φ ψ = kroneckerVariance
      (equivRxCorr RR (arch.rxMatrix ψ)) (equivTxCorr RT (arch.txMatrix φ)) α ρ := by rfl
/-- Standardized outage z-score `W(φ, ψ) = (R - C̄(φ, ψ)) / √(V(φ, ψ))`. -/
noncomputable def outageZScore (R : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) : ℝ :=
  (R - simMeanMI arch RR RT α ρ φ ψ) / Real.sqrt (simVarMI arch RR RT α ρ φ ψ)
/-- Explicit formula for `outageZScore`. -/
theorem outageZScore_def (R : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) :
    outageZScore arch RR RT α ρ R φ ψ =
      (R - simMeanMI arch RR RT α ρ φ ψ) / Real.sqrt (simVarMI arch RR RT α ρ φ ψ) := by rfl
/-- Closed-form Gaussian-approximated outage probability `Ξ((R - C̄(φ, ψ)) / √(V(φ, ψ)))`. -/
noncomputable def approxOutageObj (R : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) : ℝ :=
  cdf (gaussianReal 0 1) (outageZScore arch RR RT α ρ R φ ψ)
/-- Explicit formula for `approxOutageObj`. -/
theorem approxOutageObj_def (R : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) :
    approxOutageObj arch RR RT α ρ R φ ψ =
      cdf (gaussianReal 0 1) (outageZScore arch RR RT α ρ R φ ψ) := by rfl
/-- The Gaussian-approximated outage objective takes values strictly inside `(0, 1)`. -/
theorem approxOutageObj_mem_Ioo (R : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) :
    0 < approxOutageObj arch RR RT α ρ R φ ψ ∧ approxOutageObj arch RR RT α ρ R φ ψ < 1 := by
  rw [approxOutageObj_def]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
end SIMObj

/-- **Theorem 3: asymptotic Gaussian outage probability approximation.** -/
theorem sim_outageProb_approx_tendsto {Nr Nt N M : ℕ → ℕ}
    (D : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ) (RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ)
    (RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ) (P : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hRR : ∀ k, (RR k).PosSemidef) (hRT : ∀ k, (RT k).PosSemidef)
    (hSched : IsKroneckerAsymptoticSchedule (K := M)
      (fun k ↦ D k * CFC.sqrt (RR k)) (fun k ↦ CFC.sqrt (RT k) * P k))
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) {R : ℕ → ℝ} {z : ℝ}
    (hR : Tendsto (fun k ↦
      (R k - kroneckerDetEquiv (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
          (1 / (M k : ℝ)) (ρ * β)) /
        Real.sqrt (kroneckerVariance (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
          (1 / (M k : ℝ)) (ρ * β))) atTop (𝓝 z)) :
    Tendsto (fun k ↦ outageProb (D k) (RR k) (RT k) (P k) β ρ (R k) - cdf (gaussianReal 0 1)
      ((R k - kroneckerDetEquiv (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
          (1 / (M k : ℝ)) (ρ * β)) /
        Real.sqrt (kroneckerVariance (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
          (1 / (M k : ℝ)) (ρ * β)))) atTop (𝓝 0) := by
  let A : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ := fun k ↦ D k * CFC.sqrt (RR k)
  let B : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ := fun k ↦ CFC.sqrt (RT k) * P k
  have hA : ∀ k, A k * (A k)ᴴ = equivRxCorr (RR k) (D k) :=
    fun k ↦ mul_sqrt_mul_conjTranspose_self_eq_equivRxCorr (hRR k) (D k)
  have hB : ∀ k, (B k)ᴴ * B k = equivTxCorr (RT k) (P k) :=
    fun k ↦ conjTranspose_sqrt_mul_self_eq_equivTxCorr (hRT k) (P k)
  have hR' : Tendsto (fun k ↦
      (R k - kroneckerDetEquiv (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (M k : ℝ)) (ρ * β)) /
        Real.sqrt (kroneckerVariance (A k * (A k)ᴴ) ((B k)ᴴ * B k) (1 / (M k : ℝ)) (ρ * β)))
      atTop (𝓝 z) := by simpa only [hA, hB] using hR
  refine (hachem_kronecker_outage_prob_approx A B hSched (mul_pos hρ hβ) hR').congr fun k ↦ ?_
  rw [hA k, hB k]; congr 1
  rw [outageProb_def, ← map_smul_stdComplexGaussianMatrix_eq_rayleighChannelLaw (N k) (M k) hβ.le]
  let fScale : Matrix (Fin (N k)) (Fin (M k)) ℂ → Matrix (Fin (N k)) (Fin (M k)) ℂ :=
    fun W ↦ (Real.sqrt (β / (M k : ℝ)) : ℂ) • W
  have hH_cont : Continuous (fun G ↦ totalChannel (D k) (RR k) (RT k) (P k) G) := by
    simp only [totalChannel_def, hmimoChannel_def]
    exact (continuous_const.matrix_mul ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const)).matrix_mul continuous_const
  have hMI_cont : Continuous (fun H : Matrix (Fin (Nr k)) (Fin (Nt k)) ℂ ↦ mutualInfo ρ H) := by
    simp_rw [mutualInfo_def]
    refine (Complex.continuous_re.comp (((continuous_const
      (y := (1 : Matrix (Fin (Nr k)) (Fin (Nr k)) ℂ))).add ((continuous_id.matrix_mul
        continuous_id.matrix_conjTranspose).const_smul (ρ : ℂ))).matrix_det)).log fun H ↦ ?_
    exact (one_le_det_re_one_add_smul_mul_conjTranspose hρ.le H).trans_lt' zero_lt_one |>.ne'
  have hMeas : MeasurableSet
      {G_tilde | mutualInfo ρ (totalChannel (D k) (RR k) (RT k) (P k) G_tilde) < R k} :=
    measurableSet_lt (hMI_cont.comp hH_cont).measurable measurable_const
  have hfScale : Measurable fScale :=
    ((continuous_const (y := (Real.sqrt (β / (M k : ℝ)) : ℂ))).smul continuous_id).measurable
  simp_rw [measureReal_def]; change _ = ((Measure.map fScale _ _)).toReal
  rw [Measure.map_apply hfScale hMeas]; congr 2; ext W
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hsqrt : Real.sqrt (β / (M k : ℝ)) = Real.sqrt β * Real.sqrt (1 / (M k : ℝ)) :=
    by rw [div_eq_mul_inv, Real.sqrt_mul hβ.le, one_div]
  let H₀ : Matrix (Fin (Nr k)) (Fin (Nt k)) ℂ := (Real.sqrt (1 / (M k : ℝ)) : ℂ) • (A k * W * B k)
  have hTot : totalChannel (D k) (RR k) (RT k) (P k) (fScale W) = (Real.sqrt β : ℂ) • H₀ := by
    simp only [totalChannel_def, hmimoChannel_def, fScale, A, B, H₀, hsqrt, Complex.ofReal_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have hGram : (ρ : ℂ) • (((Real.sqrt β : ℂ) • H₀) * ((Real.sqrt β : ℂ) • H₀)ᴴ) =
      ((ρ * β : ℝ) : ℂ) • (H₀ * H₀ᴴ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal]
    congr 1; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le, ← Complex.ofReal_mul]
  rw [hTot, mutualInfo_def, hGram, ← kroneckerLogDetMI_apply]

/-- Dual-SIM specialization of Theorem 3 via `approxOutageObj`. -/
theorem sim_outageProb_approx_pointwise_sim {Nr Nt M N L K : ℕ → ℕ}
    (arch : ∀ k, SIMArchitecture (Nr k) (Nt k) (M k) (N k) (L k) (K k))
    (φ : ∀ k, Fin (L k) → Fin (M k) → ℂ) (ψ : ∀ k, Fin (K k) → Fin (N k) → ℂ)
    (RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ) (RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ)
    (hRR : ∀ k, (RR k).PosSemidef) (hRT : ∀ k, (RT k).PosSemidef)
    (hSched : IsKroneckerAsymptoticSchedule (K := M)
      (fun k ↦ (arch k).rxMatrix (ψ k) * CFC.sqrt (RR k))
      (fun k ↦ CFC.sqrt (RT k) * (arch k).txMatrix (φ k)))
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) {R : ℕ → ℝ} {z : ℝ}
    (hR : Tendsto (fun k ↦
      outageZScore (arch k) (RR k) (RT k) (1 / (M k : ℝ)) (ρ * β) (R k) (φ k) (ψ k))
      atTop (𝓝 z)) :
    Tendsto (fun k ↦
      outageProb ((arch k).rxMatrix (ψ k)) (RR k) (RT k) ((arch k).txMatrix (φ k)) β ρ (R k) -
      approxOutageObj (arch k) (RR k) (RT k) (1 / (M k : ℝ)) (ρ * β) (R k) (φ k) (ψ k))
      atTop (𝓝 0) := by
  have hMain := sim_outageProb_approx_tendsto (fun k ↦ (arch k).rxMatrix (ψ k)) RR RT
    (fun k ↦ (arch k).txMatrix (φ k)) hRR hRT hSched hβ hρ (R := R) (z := z) hR
  simpa only [approxOutageObj_def, outageZScore_def, simMeanMI_def, simVarMI_def] using hMain

/-- Feasibility predicate for transmitter and receiver SIM unit-modulus phase configurations. -/
def IsFeasibleSIMPhases {M N L K : ℕ} (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) : Prop :=
  (∀ l, φ l ∈ unitModulusSet M) ∧ (∀ k, ψ k ∈ unitModulusSet N)
/-- Characterization of `IsFeasibleSIMPhases`. -/
@[simp] theorem isFeasibleSIMPhases_iff {M N L K : ℕ} (φ : Fin L → Fin M → ℂ)
    (ψ : Fin K → Fin N → ℂ) : IsFeasibleSIMPhases φ ψ ↔
    (∀ l, φ l ∈ unitModulusSet M) ∧ (∀ k, ψ k ∈ unitModulusSet N) := Iff.rfl
/-- The feasible SIM phase manifold `{ (φ, ψ) | IsFeasibleSIMPhases φ ψ }`. -/
def feasibleSIMPhases (M N L K : ℕ) : Set ((Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ)) :=
  {p | IsFeasibleSIMPhases p.1 p.2}
/-- Explicit set-builder formula for `feasibleSIMPhases`. -/
theorem feasibleSIMPhases_def (M N L K : ℕ) :
    feasibleSIMPhases M N L K = {p | IsFeasibleSIMPhases p.1 p.2} := by rfl
/-- Membership characterization for `feasibleSIMPhases`. -/
@[simp] theorem mem_feasibleSIMPhases_iff {M N L K : ℕ}
    (p : (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ)) :
    p ∈ feasibleSIMPhases M N L K ↔ IsFeasibleSIMPhases p.1 p.2 := Iff.rfl
/-- The feasible SIM phase manifold is nonempty. -/
theorem feasibleSIMPhases_nonempty (M N L K : ℕ) : (feasibleSIMPhases M N L K).Nonempty :=
  ⟨(fun _ ↦ 1, fun _ ↦ 1), ⟨fun _ ↦ one_mem_unitModulusSet M, fun _ ↦ one_mem_unitModulusSet N⟩⟩
/-- The feasible SIM phase manifold is compact as a finite product of unit-modulus tori. -/
theorem isCompact_feasibleSIMPhases (M N L K : ℕ) : IsCompact (feasibleSIMPhases M N L K) := by
  have hEq : feasibleSIMPhases M N L K = {φ : Fin L → Fin M → ℂ | ∀ l, φ l ∈ unitModulusSet M} ×ˢ
      {ψ : Fin K → Fin N → ℂ | ∀ k, ψ k ∈ unitModulusSet N} := by
    ext ⟨φ, ψ⟩; simp [feasibleSIMPhases_def, isFeasibleSIMPhases_iff]
  rw [hEq]; exact (isCompact_pi_infinite fun _ ↦ isCompact_unitModulusSet M).prod
    (isCompact_pi_infinite fun _ ↦ isCompact_unitModulusSet N)

/-! ### 2. Smooth Implicit Differentiation, Continuity, and Unconditional Minimizers -/

private lemma conjTranspose_trace_re {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Aᴴ.trace.re = A.trace.re := by
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
private noncomputable def clmFst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : E₁ × E₂ →L[ℝ] E₁ := ContinuousLinearMap.fst ℝ E₁ E₂
private noncomputable def clmSnd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : E₁ × E₂ →L[ℝ] E₂ := ContinuousLinearMap.snd ℝ E₁ E₂
/-- Fréchet derivative of `x ↦ (X * A x).trace.re`. -/
theorem hasFDerivAt_trace_re_mul {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {A : E → Matrix ι ι ℂ} {dA : E →L[ℝ] Matrix ι ι ℂ} {x₀ : E}
    (hA : HasFDerivAt A dA x₀) (X : Matrix ι ι ℂ) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun x ↦ (X * A x).trace.re) L x₀ ∧
      ∀ v, L v = (X * dA v).trace.re := by
  classical
  exact ⟨Complex.reCLM.comp ((Matrix.traceCLM ι).comp ((Matrix.mulLeftCLM X).comp dA)),
    Complex.reCLM.hasFDerivAt.comp x₀ (((Matrix.mulLeftCLM X).hasFDerivAt.comp x₀ hA).trace),
    fun v ↦ by simp⟩

/-- Strict Fréchet derivative of `x ↦ kroneckerResolventR (R x) (c x)` at `x₀`. -/
theorem hasStrictFDerivAt_kroneckerResolventR
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {R : E → Matrix ι ι ℂ} {dR : E →L[ℝ] Matrix ι ι ℂ} {c : E → ℝ} {dc : E →L[ℝ] ℝ} {x₀ : E}
    (hR : HasStrictFDerivAt R dR x₀) (hc : HasStrictFDerivAt c dc x₀)
    (hR_psd : (R x₀).PosSemidef) (hc₀ : 0 ≤ c x₀) : ∃ dQ : E →L[ℝ] Matrix ι ι ℂ,
      HasStrictFDerivAt (fun x ↦ kroneckerResolventR (R x) (c x)) dQ x₀ ∧
      ∀ v, dQ v = -(kroneckerResolventR (R x₀) (c x₀) * (c x₀ • dR v + dc v • R x₀) *
        kroneckerResolventR (R x₀) (c x₀)) := by
  have hPosDef := posDef_one_add_smul_of_posSemidef hR_psd hc₀
  have hSmul : HasStrictFDerivAt (fun x ↦ (c x : ℂ) • R x)
      (c x₀ • dR + dc.smulRight (R x₀)) x₀ := by
    rw [show (fun x ↦ (c x : ℂ) • R x) = fun x ↦ c x • R x from by
      ext x i j; simp [Complex.real_smul]]; exact hc.smul hR
  obtain ⟨u, hu⟩ := hPosDef.isUnit
  have hInvBase : HasStrictFDerivAt (Inv.inv : Matrix ι ι ℂ → Matrix ι ι ℂ)
      (-ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ) (↑u⁻¹ : Matrix ι ι ℂ) ↑u⁻¹)
      (1 + (c x₀ : ℂ) • R x₀) := by
    have hfun : (Inv.inv : Matrix ι ι ℂ → Matrix ι ι ℂ) = Ring.inverse :=
      funext Matrix.nonsing_inv_eq_ringInverse
    rw [← hu]
    simpa only [hfun, Ring.inverse_unit] using hasStrictFDerivAt_ringInverse (𝕜 := ℂ) u
  have hu_inv : (↑u⁻¹ : Matrix ι ι ℂ) = (1 + (c x₀ : ℂ) • R x₀)⁻¹ := by
    rw [← Ring.inverse_unit u, ← Matrix.nonsing_inv_eq_ringInverse, hu]
  refine ⟨_, ((hInvBase.restrictScalars ℝ).comp x₀ (hSmul.const_add 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (kroneckerResolventR_def (R x) (c x)).symm),
    fun v ↦ ?_⟩
  change (ContinuousLinearMap.restrictScalars ℝ
    (-ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ) (↑u⁻¹ : Matrix ι ι ℂ) ↑u⁻¹))
      ((c x₀ • dR + dc.smulRight (R x₀)) v) = _
  rw [hu_inv, ContinuousLinearMap.coe_restrictScalars', neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, ← kroneckerResolventR_def]; simp [add_apply, smul_apply]

/-- Closed-form strict Fréchet derivative of `kroneckerFixedPoint` at `(R1₀, R2₀)`. -/
noncomputable def kroneckerFixedPointFDeriv
    {E ιR ιT : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    (R1₀ : Matrix ιR ιR ℂ) (R2₀ : Matrix ιT ιT ℂ) (α ρ : ℝ)
    (dR1 : E →L[ℝ] Matrix ιR ιR ℂ) (dR2 : E →L[ℝ] Matrix ιT ιT ℂ) : E →L[ℝ] ℝ × ℝ :=
  let p := kroneckerFixedPoint R1₀ R2₀ α ρ
  let γ := kroneckerGammaR R1₀ R2₀ α ρ; let γt := kroneckerGammaT R1₀ R2₀ α ρ
  let b1 := α • (Complex.reCLM.comp ((Matrix.traceCLM ιR).comp
    ((Matrix.mulLeftCLM (kroneckerResolventR R1₀ (ρ * p.2) ^ 2)).comp dR1)))
  let b2 := α • (Complex.reCLM.comp ((Matrix.traceCLM ιT).comp
    ((Matrix.mulLeftCLM (kroneckerResolventR R2₀ (ρ * p.1) ^ 2)).comp dR2)))
  ((1 - ρ ^ 2 * γ * γt)⁻¹ • (b1 - (ρ * γ) • b2)).prod
    ((1 - ρ ^ 2 * γ * γt)⁻¹ • (b2 - (ρ * γt) • b1))
/-- Coordinate evaluation of `kroneckerFixedPointFDeriv`. -/
@[simp] theorem kroneckerFixedPointFDeriv_apply
    {E ιR ιT : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    (R1₀ : Matrix ιR ιR ℂ) (R2₀ : Matrix ιT ιT ℂ) (α ρ : ℝ)
    (dR1 : E →L[ℝ] Matrix ιR ιR ℂ) (dR2 : E →L[ℝ] Matrix ιT ιT ℂ) (v : E) :
    kroneckerFixedPointFDeriv R1₀ R2₀ α ρ dR1 dR2 v =
      let p := kroneckerFixedPoint R1₀ R2₀ α ρ
      let S := kroneckerResolventR R1₀ (ρ * p.2); let St := kroneckerResolventR R2₀ (ρ * p.1)
      let γ := kroneckerGammaR R1₀ R2₀ α ρ; let γt := kroneckerGammaT R1₀ R2₀ α ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      let b1 := α * (S ^ 2 * dR1 v).trace.re; let b2 := α * (St ^ 2 * dR2 v).trace.re
      ((b1 - ρ * γ * b2) / Δ, (b2 - ρ * γt * b1) / Δ) := by
  ext <;> simp [kroneckerFixedPointFDeriv, div_eq_inv_mul]

private lemma hasStrictFDerivAt_trace_mul_resolvent
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {R : E → Matrix ι ι ℂ} {dR : E →L[ℝ] Matrix ι ι ℂ} {c : E → ℝ} {dc : E →L[ℝ] ℝ} {x₀ : E}
    (hR : HasStrictFDerivAt R dR x₀) (hc : HasStrictFDerivAt c dc x₀)
    (hR_psd : (R x₀).PosSemidef) (hc₀ : 0 ≤ c x₀) : ∃ L : E →L[ℝ] ℝ,
      HasStrictFDerivAt (fun x ↦ (R x * kroneckerResolventR (R x) (c x)).trace.re) L x₀ ∧
      ∀ v, L v = (kroneckerResolventR (R x₀) (c x₀) ^ 2 * dR v).trace.re -
        ((R x₀ * kroneckerResolventR (R x₀) (c x₀)) ^ 2).trace.re * dc v := by
  set Q := kroneckerResolventR (R x₀) (c x₀)
  have hQ_mul : Q * (1 + (c x₀ : ℂ) • R x₀) = 1 := by
    dsimp only [Q]; rw [kroneckerResolventR_def]
    exact Matrix.nonsing_inv_mul _ (isUnit_det_one_add_smul_of_posSemidef hR_psd hc₀)
  obtain ⟨dQ, hInv, hdQ⟩ := hasStrictFDerivAt_kroneckerResolventR hR hc hR_psd hc₀
  have hProd := (Matrix.isBoundedBilinearMap_matrix_mul.hasStrictFDerivAt (R x₀, Q)).comp x₀
    (hR.prodMk hInv)
  refine ⟨_, (Complex.reCLM.comp (Matrix.traceCLM ι)).hasStrictFDerivAt.comp x₀ hProd,
    fun v ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Matrix.traceCLM_apply,
    IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.prod_apply]
  rw [hdQ v]
  change (R x₀ * -(Q * (c x₀ • dR v + dc v • R x₀) * Q) + dR v * Q).trace.re = _
  have hQ_sub : Q - (c x₀ : ℂ) • (Q * R x₀ * Q) = Q ^ 2 := (eq_sub_of_add_eq (calc
    Q ^ 2 + (c x₀ : ℂ) • (Q * R x₀ * Q) = Q * (1 + (c x₀ : ℂ) • R x₀) * Q := by
      rw [sq]; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Q := by rw [hQ_mul, Matrix.one_mul])).symm
  have h1 : (R x₀ * -(Q * (c x₀ • dR v + dc v • R x₀) * Q) + dR v * Q).trace =
      (dR v * Q).trace - (c x₀ : ℂ) * (R x₀ * Q * dR v * Q).trace -
        (dc v : ℂ) * (R x₀ * Q * R x₀ * Q).trace := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, Complex.real_smul,
      Matrix.mul_assoc]; ring
  have h2 : (Q * dR v).trace - (c x₀ : ℂ) * (Q * (R x₀ * Q * dR v)).trace =
      (Q ^ 2 * dR v).trace := by
    rw [← hQ_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm (dR v) Q, Matrix.trace_mul_comm (R x₀ * Q * dR v) Q, h2,
    show R x₀ * Q * R x₀ * Q = (R x₀ * Q) ^ 2 from by rw [sq, Matrix.mul_assoc],
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm (dc v)]

private lemma exists_strictFDerivAt_kroneckerFixedPoint_matrix
    {ιR ιT : Type*} [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {R1₀ : Matrix ιR ιR ℂ} {R2₀ : Matrix ιT ιT ℂ} (hR1₀ : R1₀.PosSemidef) (hR1₀_ne : R1₀ ≠ 0)
    (hR2₀ : R2₀.PosSemidef) (hR2₀_ne : R2₀ ≠ 0) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ (ψ : Matrix ιR ιR ℂ × Matrix ιT ιT ℂ → ℝ × ℝ)
      (Dψ : Matrix ιR ιR ℂ × Matrix ιT ιT ℂ →L[ℝ] ℝ × ℝ), HasStrictFDerivAt ψ Dψ (R1₀, R2₀) ∧
      (∀ dR1 dR2, Dψ (dR1, dR2) =
        let p := kroneckerFixedPoint R1₀ R2₀ α ρ
        let S := kroneckerResolventR R1₀ (ρ * p.2); let St := kroneckerResolventR R2₀ (ρ * p.1)
        let γ := kroneckerGammaR R1₀ R2₀ α ρ; let γt := kroneckerGammaT R1₀ R2₀ α ρ
        let Δ := 1 - ρ ^ 2 * γ * γt
        let b1 := α * (S ^ 2 * dR1).trace.re; let b2 := α * (St ^ 2 * dR2).trace.re
        ((b1 - ρ * γ * b2) / Δ, (b2 - ρ * γt * b1) / Δ)) ∧
      ∀ᶠ u in 𝓝 (R1₀, R2₀), (u.1.PosSemidef ∧ u.2.PosSemidef) →
        kroneckerFixedPoint u.1 u.2 α ρ = ψ u := by
  set p₀ := kroneckerFixedPoint R1₀ R2₀ α ρ; set f₀ := p₀.1; set ft₀ := p₀.2
  have hf₀_pos := kroneckerFixedPoint_fst_pos hR1₀ hR1₀_ne hR2₀ hR2₀_ne hα hρ
  have hft₀_pos := kroneckerFixedPoint_snd_pos hR1₀ hR1₀_ne hR2₀ hR2₀_ne hα hρ
  set S := kroneckerResolventR R1₀ (ρ * ft₀); set St := kroneckerResolventR R2₀ (ρ * f₀)
  set γ := kroneckerGammaR R1₀ R2₀ α ρ; set γt := kroneckerGammaT R1₀ R2₀ α ρ
  set Δ := 1 - ρ ^ 2 * γ * γt
  have hΔ_pos : 0 < Δ := by
    have := sq_mul_kroneckerGamma_lt_one hR1₀ hR1₀_ne hR2₀ hR2₀_ne hα hρ; linarith
  let F : (Matrix ιR ιR ℂ × Matrix ιT ιT ℂ) × ℝ × ℝ → ℝ × ℝ := fun w ↦
    (w.2.1 - α * (w.1.1 * kroneckerResolventR w.1.1 (ρ * w.2.2)).trace.re,
     w.2.2 - α * (w.1.2 * kroneckerResolventR w.1.2 (ρ * w.2.1)).trace.re)
  let h11 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := Matrix ιR ιR ℂ) (F := Matrix ιT ιT ℂ)).comp
    ((R1₀, R2₀), p₀) (hasStrictFDerivAt_fst (𝕜 := ℝ) (F := ℝ × ℝ))
  let h12 := (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := Matrix ιR ιR ℂ) (F := Matrix ιT ιT ℂ)).comp
    ((R1₀, R2₀), p₀) (hasStrictFDerivAt_fst (𝕜 := ℝ) (F := ℝ × ℝ))
  let h21 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp ((R1₀, R2₀), p₀)
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := Matrix ιR ιR ℂ × Matrix ιT ιT ℂ))
  let h22 := (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp ((R1₀, R2₀), p₀)
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := Matrix ιR ιR ℂ × Matrix ιT ιT ℂ))
  obtain ⟨Lg1, hg1, hLg1⟩ := hasStrictFDerivAt_trace_mul_resolvent h11 (h22.const_mul ρ) hR1₀
    (mul_pos hρ hft₀_pos).le
  obtain ⟨Lg2, hg2, hLg2⟩ := hasStrictFDerivAt_trace_mul_resolvent h12 (h21.const_mul ρ) hR2₀
    (mul_pos hρ hf₀_pos).le
  let L := (clmFst.comp (clmSnd (E₁ := Matrix ιR ιR ℂ × Matrix ιT ιT ℂ) (E₂ := ℝ × ℝ)) -
    α • Lg1).prod (clmSnd.comp (clmSnd (E₁ := Matrix ιR ιR ℂ × Matrix ιT ιT ℂ) (E₂ := ℝ × ℝ)) -
    α • Lg2)
  have hF : HasStrictFDerivAt F L ((R1₀, R2₀), p₀) :=
    (h21.sub (hg1.const_mul α)).prodMk (h22.sub (hg2.const_mul α))
  have hL_eval : ∀ (dR1 : Matrix ιR ιR ℂ) (dR2 : Matrix ιT ιT ℂ) (df dft : ℝ),
      L ((dR1, dR2), (df, dft)) = (df + ρ * γ * dft - α * (S ^ 2 * dR1).trace.re,
        dft + ρ * γt * df - α * (St ^ 2 * dR2).trace.re) := by
    intro dR1 dR2 df dft
    change (df - α * Lg1 ((dR1, dR2), (df, dft)), dft - α * Lg2 ((dR1, dR2), (df, dft))) = _
    rw [hLg1 ((dR1, dR2), (df, dft)), hLg2 ((dR1, dR2), (df, dft))]
    change (df - α * ((S ^ 2 * dR1).trace.re - ((R1₀ * S) ^ 2).trace.re * (ρ * dft)),
      dft - α * ((St ^ 2 * dR2).trace.re - ((R2₀ * St) ^ 2).trace.re * (ρ * df))) = _
    rw [show γ = α * ((R1₀ * S) ^ 2).trace.re from kroneckerGammaR_def R1₀ R2₀ α ρ,
      show γt = α * ((R2₀ * St) ^ 2).trace.re from kroneckerGammaT_def R1₀ R2₀ α ρ]
    ext <;> dsimp only <;> ring
  let M := L.comp (ContinuousLinearMap.inr ℝ (Matrix ιR ιR ℂ × Matrix ιT ιT ℂ) (ℝ × ℝ))
  let Minv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (Δ⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - (ρ * γ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (Δ⁻¹ • (-(ρ * γt) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hM_right : M.comp Minv = ContinuousLinearMap.id ℝ (ℝ × ℝ) := ContinuousLinearMap.ext
    fun v ↦ by change L ((0, 0), Minv v) = v; rw [hL_eval]
               ext <;> simp [Minv] <;> field_simp [hΔ_pos.ne'] <;> ring
  have hM_left : Minv.comp M = ContinuousLinearMap.id ℝ (ℝ × ℝ) := ContinuousLinearMap.ext
    fun v ↦ by change Minv (L ((0, 0), v)) = v; rw [hL_eval]
               ext <;> simp [Minv] <;> field_simp [hΔ_pos.ne'] <;> ring
  have hM_inv := ContinuousLinearMap.IsInvertible.of_inverse hM_right hM_left
  have hMinv_eq : M.inverse = Minv :=
    calc M.inverse = M.inverse.comp (M.comp Minv) := by rw [hM_right, ContinuousLinearMap.comp_id]
      _ = (M.inverse.comp M).comp Minv := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = Minv := by rw [hM_inv.inverse_comp_self, ContinuousLinearMap.id_comp]
  let ψ := hF.implicitFunctionOfProdDomain hM_inv
  have hF_zero : F ((R1₀, R2₀), p₀) = (0, 0) := by
    have h1 := kroneckerFixedPoint_fst_eq hR1₀ hR1₀_ne hR2₀ hR2₀_ne hα hρ
    have h2 := kroneckerFixedPoint_snd_eq hR1₀ hR1₀_ne hR2₀ hR2₀_ne hα hρ
    ext <;> dsimp [F] <;> linarith
  refine ⟨ψ, _, hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hM_inv, fun dR1 dR2 ↦ ?_, ?_⟩
  · change -(M.inverse (L ((dR1, dR2), (0, 0)))) = _; rw [hMinv_eq, hL_eval]
    have hΔ_ne : 1 - ρ ^ 2 * γ * γt ≠ 0 := hΔ_pos.ne'
    dsimp only [S, St, f₀, ft₀, p₀]; ext <;> simp [Minv, Δ] <;> field_simp [hΔ_ne] <;> ring
  · filter_upwards [hF.eventually_apply_implicitFunctionOfProdDomain hM_inv,
      (continuous_fst.continuousAt.tendsto.comp
        (hF.tendsto_implicitFunctionOfProdDomain hM_inv)).eventually (Ioi_mem_nhds hf₀_pos),
      (continuous_snd.continuousAt.tendsto.comp
        (hF.tendsto_implicitFunctionOfProdDomain hM_inv)).eventually (Ioi_mem_nhds hft₀_pos),
      continuous_fst.continuousAt.eventually_ne hR1₀_ne,
      continuous_snd.continuousAt.eventually_ne hR2₀_ne] with u hu h1 h2 hu1 hu2 ⟨hPsd1, hPsd2⟩
    rw [hF_zero] at hu
    have h1eq : (ψ u).1 = α * (u.1 * kroneckerResolventR u.1 (ρ * (ψ u).2)).trace.re :=
      by have := congrArg Prod.fst hu; dsimp [F] at this; linarith
    have h2eq : (ψ u).2 = α * (u.2 * kroneckerResolventR u.2 (ρ * (ψ u).1)).trace.re :=
      by have := congrArg Prod.snd hu; dsimp [F] at this; linarith
    exact (kroneckerFixedPoint_unique hPsd1 hu1 hPsd2 hu2 hα hρ
      ((isKroneckerFixedPoint_iff u.1 u.2 α ρ (ψ u)).mpr ⟨h1, h2, h1eq, h2eq⟩)).symm

/-- **Smooth implicit differentiation of `kroneckerFixedPoint` under PSD hypotheses.** -/
theorem hasStrictFDerivAt_kroneckerFixedPoint_of_posSemidef
    {E ιR ιT : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {R1 : E → Matrix ιR ιR ℂ} {R2 : E → Matrix ιT ιT ℂ}
    {dR1 : E →L[ℝ] Matrix ιR ιR ℂ} {dR2 : E →L[ℝ] Matrix ιT ιT ℂ} {x₀ : E} {α ρ : ℝ}
    (hPos : ∀ x, (R1 x).PosSemidef ∧ (R2 x).PosSemidef)
    (hR1 : HasStrictFDerivAt R1 dR1 x₀) (hR2 : HasStrictFDerivAt R2 dR2 x₀)
    (hR1_ne : R1 x₀ ≠ 0) (hR2_ne : R2 x₀ ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    HasStrictFDerivAt (fun x ↦ kroneckerFixedPoint (R1 x) (R2 x) α ρ)
      (kroneckerFixedPointFDeriv (R1 x₀) (R2 x₀) α ρ dR1 dR2) x₀ := by
  obtain ⟨ψ, Dψ, hψ, hDψ, hEv⟩ := exists_strictFDerivAt_kroneckerFixedPoint_matrix
    (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ
  have hPair := hR1.prodMk hR2
  refine ((hψ.comp x₀ hPair).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    change Dψ (dR1 v, dR2 v) = kroneckerFixedPointFDeriv (R1 x₀) (R2 x₀) α ρ dR1 dR2 v
    rw [hDψ, kroneckerFixedPointFDeriv_apply])).congr_of_eventuallyEq ?_
  filter_upwards [hPair.continuousAt.tendsto.eventually hEv] with x hx; exact (hx (hPos x)).symm

/-- Continuity of `x ↦ kroneckerFixedPoint (R1 x) (R2 x) α ρ` on any topological space `E`. -/
theorem continuousAt_kroneckerFixedPoint_comp {E ιR ιT : Type*} [TopologicalSpace E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {R1 : E → Matrix ιR ιR ℂ} {R2 : E → Matrix ιT ιT ℂ} {x₀ : E} {α ρ : ℝ}
    (hPos : ∀ x, (R1 x).PosSemidef ∧ (R2 x).PosSemidef)
    (hR1 : ContinuousAt R1 x₀) (hR2 : ContinuousAt R2 x₀)
    (hR1_ne : R1 x₀ ≠ 0) (hR2_ne : R2 x₀ ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ContinuousAt (fun x ↦ kroneckerFixedPoint (R1 x) (R2 x) α ρ) x₀ := by
  obtain ⟨ψ, _, hψ, _, hEv⟩ := exists_strictFDerivAt_kroneckerFixedPoint_matrix
    (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ
  have hPair := hR1.prodMk hR2
  refine (hψ.continuousAt.comp (f := fun x ↦ (R1 x, R2 x)) hPair).congr ?_
  filter_upwards [hPair.tendsto.eventually hEv] with x hx; exact (hx (hPos x)).symm

private lemma continuousAt_log_det_one_add {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    [DecidableEq ι] {R : E → Matrix ι ι ℂ} {c : E → ℝ} {x₀ : E} (hR_psd : (R x₀).PosSemidef)
    (hc₀ : 0 ≤ c x₀) (hR : ContinuousAt R x₀) (hc : ContinuousAt c x₀) :
    ContinuousAt (fun x ↦ Real.log (1 + (c x : ℂ) • R x).det.re) x₀ :=
  (Real.continuousAt_log (det_one_add_smul_re_pos hR_psd hc₀).ne').comp
    (f := fun x ↦ (1 + (c x : ℂ) • R x).det.re) (Complex.continuous_re.continuousAt.comp
      (f := fun x ↦ (1 + (c x : ℂ) • R x).det) (continuous_id.matrix_det.continuousAt.comp
        (f := fun x ↦ 1 + (c x : ℂ) • R x)
        (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp hc).smul hR))))

private lemma continuousAt_trace_mul_resolvent_sq {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    [DecidableEq ι] {R : E → Matrix ι ι ℂ} {c : E → ℝ} {x₀ : E} (hR_psd : (R x₀).PosSemidef)
    (hc₀ : 0 ≤ c x₀) (hR : ContinuousAt R x₀) (hc : ContinuousAt c x₀) :
    ContinuousAt (fun x ↦ ((R x * kroneckerResolventR (R x) (c x)) ^ 2).trace.re) x₀ := by
  have hA : ContinuousAt (fun x ↦ (1 : Matrix ι ι ℂ) + (c x : ℂ) • R x) x₀ :=
    continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp hc).smul hR)
  have hInv : ContinuousAt (fun x ↦ kroneckerResolventR (R x) (c x)) x₀ := by
    have h1 : ContinuousAt (fun x ↦ (1 + (c x : ℂ) • R x).det⁻¹ •
        (1 + (c x : ℂ) • R x).adjugate) x₀ :=
      ((continuousAt_inv₀ (isUnit_det_one_add_smul_of_posSemidef hR_psd hc₀).ne_zero).comp
        (f := fun x ↦ (1 + (c x : ℂ) • R x).det) (continuous_id.matrix_det.continuousAt.comp
          (f := fun x ↦ 1 + (c x : ℂ) • R x) hA)).smul
        (continuous_id.matrix_adjugate.continuousAt.comp (f := fun x ↦ 1 + (c x : ℂ) • R x) hA)
    simpa only [kroneckerResolventR_def, Matrix.inv_def, Ring.inverse_eq_inv'] using h1
  exact Complex.continuous_re.continuousAt.comp
    (f := fun x ↦ ((R x * kroneckerResolventR (R x) (c x)) ^ 2).trace)
    ((Continuous.matrix_trace continuous_id).continuousAt.comp
      (f := fun x ↦ (R x * kroneckerResolventR (R x) (c x)) ^ 2)
      (((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
        (f := fun x ↦ (R x, kroneckerResolventR (R x) (c x))) (hR.prodMk hInv)).pow 2))

/-- Continuity of `x ↦ kroneckerDetEquiv (R1 x) (R2 x) α ρ` under positive semidefiniteness. -/
theorem continuousAt_kroneckerDetEquiv_comp {E ιR ιT : Type*} [TopologicalSpace E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {R1 : E → Matrix ιR ιR ℂ} {R2 : E → Matrix ιT ιT ℂ} {x₀ : E} {α ρ : ℝ}
    (hPos : ∀ x, (R1 x).PosSemidef ∧ (R2 x).PosSemidef)
    (hR1 : ContinuousAt R1 x₀) (hR2 : ContinuousAt R2 x₀)
    (hR1_ne : R1 x₀ ≠ 0) (hR2_ne : R2 x₀ ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ContinuousAt (fun x ↦ kroneckerDetEquiv (R1 x) (R2 x) α ρ) x₀ := by
  have hp := continuousAt_kroneckerFixedPoint_comp hPos hR1 hR2 hR1_ne hR2_ne hα hρ
  have hf := continuousAt_fst.comp hp; have hft := continuousAt_snd.comp hp
  have hlogT := continuousAt_log_det_one_add (hPos x₀).2 (mul_nonneg hρ.le
    (kroneckerFixedPoint_fst_pos (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ).le) hR2
    (hf.const_mul ρ)
  have hlogR := continuousAt_log_det_one_add (hPos x₀).1 (mul_nonneg hρ.le
    (kroneckerFixedPoint_snd_pos (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ).le) hR1
    (hft.const_mul ρ)
  rw [show (fun x ↦ kroneckerDetEquiv (R1 x) (R2 x) α ρ) = fun x ↦
      Real.log (1 + ((ρ * (kroneckerFixedPoint (R1 x) (R2 x) α ρ).1 : ℝ) : ℂ) • R2 x).det.re +
        Real.log (1 + ((ρ * (kroneckerFixedPoint (R1 x) (R2 x) α ρ).2 : ℝ) : ℂ) • R1 x).det.re -
        (ρ / α) * (kroneckerFixedPoint (R1 x) (R2 x) α ρ).1 *
          (kroneckerFixedPoint (R1 x) (R2 x) α ρ).2 from funext fun x ↦ kroneckerDetEquiv_def ..]
  exact (hlogT.fun_add hlogR).fun_sub ((hf.const_mul (ρ / α)).fun_mul hft)

/-- Continuity of `x ↦ kroneckerVariance (R1 x) (R2 x) α ρ` under positive semidefiniteness. -/
theorem continuousAt_kroneckerVariance_comp {E ιR ιT : Type*} [TopologicalSpace E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {R1 : E → Matrix ιR ιR ℂ} {R2 : E → Matrix ιT ιT ℂ} {x₀ : E} {α ρ : ℝ}
    (hPos : ∀ x, (R1 x).PosSemidef ∧ (R2 x).PosSemidef)
    (hR1 : ContinuousAt R1 x₀) (hR2 : ContinuousAt R2 x₀)
    (hR1_ne : R1 x₀ ≠ 0) (hR2_ne : R2 x₀ ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ContinuousAt (fun x ↦ kroneckerVariance (R1 x) (R2 x) α ρ) x₀ := by
  have hp := continuousAt_kroneckerFixedPoint_comp hPos hR1 hR2 hR1_ne hR2_ne hα hρ
  have hf := continuousAt_fst.comp hp; have hft := continuousAt_snd.comp hp
  have hγ : ContinuousAt (fun x ↦ kroneckerGammaR (R1 x) (R2 x) α ρ) x₀ := by
    rw [show (fun x ↦ kroneckerGammaR (R1 x) (R2 x) α ρ) = fun x ↦ α * ((R1 x *
        kroneckerResolventR (R1 x) (ρ * (kroneckerFixedPoint (R1 x) (R2 x) α ρ).2)) ^ 2).trace.re
      from funext fun x ↦ kroneckerGammaR_def ..]
    exact (continuousAt_trace_mul_resolvent_sq (hPos x₀).1 (mul_nonneg hρ.le
      (kroneckerFixedPoint_snd_pos (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ).le) hR1
      (hft.const_mul ρ)).const_mul α
  have hγt : ContinuousAt (fun x ↦ kroneckerGammaT (R1 x) (R2 x) α ρ) x₀ := by
    rw [show (fun x ↦ kroneckerGammaT (R1 x) (R2 x) α ρ) = fun x ↦ α * ((R2 x *
        kroneckerResolventR (R2 x) (ρ * (kroneckerFixedPoint (R1 x) (R2 x) α ρ).1)) ^ 2).trace.re
      from funext fun x ↦ kroneckerGammaT_def ..]
    exact (continuousAt_trace_mul_resolvent_sq (hPos x₀).2 (mul_nonneg hρ.le
      (kroneckerFixedPoint_fst_pos (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ).le) hR2
      (hf.const_mul ρ)).const_mul α
  have harg := (continuousAt_const (y := (1 : ℝ))).fun_sub ((hγ.const_mul (ρ ^ 2)).fun_mul hγt)
  have hpos := (sub_pos.mpr (sq_mul_kroneckerGamma_lt_one (hPos x₀).1 hR1_ne (hPos x₀).2
    hR2_ne hα hρ)).ne'
  rw [show (fun x ↦ kroneckerVariance (R1 x) (R2 x) α ρ) = fun x ↦ -Real.log (1 -
      ρ ^ 2 * kroneckerGammaR (R1 x) (R2 x) α ρ * kroneckerGammaT (R1 x) (R2 x) α ρ) from
    funext fun x ↦ kroneckerVariance_def ..]
  exact ((Real.continuousAt_log hpos).comp (f := fun x ↦
    1 - ρ ^ 2 * kroneckerGammaR (R1 x) (R2 x) α ρ * kroneckerGammaT (R1 x) (R2 x) α ρ)
    harg).fun_neg

private lemma layerPhaseMatrix_eq_sum_single {d : ℕ} (v : Fin d → ℂ) :
    layerPhaseMatrix v = ∑ m : Fin d, v m • layerPhaseMatrix (Pi.single m 1) := by
  ext i j; by_cases hij : i = j <;> simp [layerPhaseMatrix_def, Matrix.diagonal, hij,
    Pi.single_apply, Matrix.sum_apply]

private lemma continuous_of_update_linear {L d p q : ℕ}
    (F : (Fin L → Fin d → ℂ) → Matrix (Fin p) (Fin q) ℂ)
    (hLin : ∀ φ l v, F (Function.update φ l v) =
      ∑ m : Fin d, v m • F (Function.update φ l (Pi.single m 1))) : Continuous F := by
  let mix : ∀ k : ℕ, (Fin k → Fin d) → (Fin L → Fin d → ℂ) → (Fin L → Fin d → ℂ) :=
    fun k idx φ l ↦ if h : l.1 < k then Pi.single (idx ⟨l.1, h⟩) 1 else φ l
  have hExpand : ∀ (k : ℕ) (hk : k ≤ L) (φ : Fin L → Fin d → ℂ), F φ = ∑ idx : Fin k → Fin d,
      (∏ j : Fin k, φ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (idx j)) • F (mix k idx φ) := by
    intro k; induction k with
    | zero => intro hk φ; simp [show ∀ idx, mix 0 idx φ = φ from fun _ ↦ by ext l m; simp [mix]]
    | succ k ih =>
      intro hk φ; rw [ih (Nat.le_of_succ_le hk) φ]; let l₀ : Fin L := ⟨k, hk⟩
      let e : (Fin k → Fin d) × Fin d ≃ (Fin (k + 1) → Fin d) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin d) p.1 p.2
          invFun := fun idx' ↦ (Fin.init idx', idx' (Fin.last k))
          left_inv := by rintro ⟨idx, m⟩; simp [Fin.init_snoc, Fin.snoc_last]
          right_inv := fun idx' ↦ Fin.snoc_init_self idx' }
      conv_rhs =>
        rw [← Fintype.sum_equiv e (fun p ↦ (∏ j : Fin (k + 1), φ ⟨j.1, lt_of_lt_of_le j.2 hk⟩
          (e p j)) • F (mix (k + 1) (e p) φ)) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hupd : mix k idx φ = Function.update (mix k idx φ) l₀ (φ l₀) :=
        by ext l m; by_cases hl : l = l₀ <;> simp [mix, hl, l₀]
      have hstep : F (mix k idx φ) =
          ∑ m : Fin d, φ l₀ m • F (Function.update (mix k idx φ) l₀ (Pi.single m 1)) :=
        by conv_lhs => rw [hupd]; exact hLin (mix k idx φ) l₀ (φ l₀)
      rw [hstep, Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      let idx' : Fin (k + 1) → Fin d := Fin.snoc (α := fun _ ↦ Fin d) idx m
      have hmix' : Function.update (mix k idx φ) l₀ (Pi.single m 1) = mix (k + 1) idx' φ := by
        ext l j; dsimp only [mix]
        by_cases hl : l.1 < k
        · have hne : l ≠ l₀ := Fin.ne_of_val_ne (show l.1 ≠ l₀.1 from Nat.ne_of_lt hl)
          have hlt : l.1 < k + 1 := Nat.lt_succ_of_lt hl
          have hidx : idx' ⟨l.1, hlt⟩ = idx ⟨l.1, hl⟩ :=
            @Fin.snoc_castSucc k (fun _ ↦ Fin d) m idx ⟨l.1, hl⟩
          rw [Function.update_of_ne hne]; split_ifs
          exact congrArg (fun x ↦ Pi.single x 1 j) hidx.symm
        · by_cases hlk : l.1 = k
          · have heq : l = l₀ := Fin.ext (show l.1 = l₀.1 from hlk)
            subst heq
            have hlt : l₀.1 < k + 1 := Nat.lt_succ_self k
            have hlast : (⟨l₀.1, hlt⟩ : Fin (k + 1)) = Fin.last k := rfl
            have hidx : idx' ⟨l₀.1, hlt⟩ = m := by
              rw [hlast]; exact @Fin.snoc_last k (fun _ ↦ Fin d) m idx
            rw [Function.update_self]; split_ifs
            exact congrArg (fun x ↦ Pi.single x 1 j) hidx.symm
          · have hne : l ≠ l₀ := Fin.ne_of_val_ne (show l.1 ≠ l₀.1 from hlk)
            have hnlt : ¬ l.1 < k + 1 := by omega
            rw [Function.update_of_ne hne]; split_ifs; rfl
      have hprod : (∏ j : Fin (k + 1), φ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (idx' j)) =
          (∏ j : Fin k, φ ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ (idx j)) * φ l₀ m := by
        rw [Fin.prod_univ_castSucc]; congr 1
        · exact Finset.prod_congr rfl fun j _ ↦ by
            rw [show idx' j.castSucc = idx j from
              @Fin.snoc_castSucc k (fun _ ↦ Fin d) m idx j]; rfl
        · rw [show idx' (Fin.last k) = m from @Fin.snoc_last k (fun _ ↦ Fin d) m idx]; rfl
      change _ = (∏ j : Fin (k + 1), φ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (idx' j)) •
        F (mix (k + 1) idx' φ)
      rw [hmix', hprod, smul_smul]
  have hFinal : F = fun φ ↦ ∑ idx : Fin L → Fin d,
      (∏ j : Fin L, φ j (idx j)) • F (fun l ↦ Pi.single (idx l) 1) := by
    ext φ i j; have hL := hExpand L le_rfl φ
    simp only [show ∀ idx : Fin L → Fin d, mix L idx φ = fun l ↦ Pi.single (idx l) 1 from
      fun idx ↦ by ext l m; simp [mix, l.2]] at hL; rw [hL]
  rw [hFinal]; fun_prop

/-- Unconditional global minimizer existence for `approxOutageObj` over `feasibleSIMPhases` under
PSD correlation matrices, `0 < α`, `0 < ρ`, and nondegeneracy on the feasible manifold. -/
theorem exists_minimizer_approxOutageObj {Nr Nt M N L K : ℕ}
    (arch : SIMArchitecture Nr Nt M N L K)
    {RR : Matrix (Fin N) (Fin N) ℂ} {RT : Matrix (Fin M) (Fin M) ℂ} {α ρ : ℝ} (R : ℝ)
    (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (hα : 0 < α) (hρ : 0 < ρ)
    (hNonDeg : ∀ p ∈ feasibleSIMPhases M N L K,
      equivRxCorr RR (arch.rxMatrix p.2) ≠ 0 ∧ equivTxCorr RT (arch.txMatrix p.1) ≠ 0) :
    ∃ p ∈ feasibleSIMPhases M N L K,
      IsMinOn (fun q : (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        approxOutageObj arch RR RT α ρ R q.1 q.2) (feasibleSIMPhases M N L K) p := by
  let R1 : (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ) → Matrix (Fin Nr) (Fin Nr) ℂ :=
    fun p ↦ equivRxCorr RR (arch.rxMatrix p.2)
  let R2 : (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ) → Matrix (Fin Nt) (Fin Nt) ℂ :=
    fun p ↦ equivTxCorr RT (arch.txMatrix p.1)
  have hTx_cont : Continuous arch.txMatrix := continuous_of_update_linear _ fun φ l v ↦ by
    rw [SIMArchitecture.txMatrix_def, txSIMMatrix_update, layerPhaseMatrix_eq_sum_single]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [SIMArchitecture.txMatrix_def, txSIMMatrix_update]
  have hRx_cont : Continuous arch.rxMatrix := continuous_of_update_linear _ fun ψ k v ↦ by
    rw [SIMArchitecture.rxMatrix_def, rxSIMMatrix_update, layerPhaseMatrix_eq_sum_single]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [SIMArchitecture.rxMatrix_def, rxSIMMatrix_update]
  have hR1_cont : Continuous R1 := by
    change Continuous (fun p : (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
      equivRxCorr RR (arch.rxMatrix p.2)); simp only [equivRxCorr_def]
    exact ((hRx_cont.comp continuous_snd).matrix_mul continuous_const).matrix_mul
      (hRx_cont.comp continuous_snd).matrix_conjTranspose
  have hR2_cont : Continuous R2 := by
    change Continuous (fun p : (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
      equivTxCorr RT (arch.txMatrix p.1)); simp only [equivTxCorr_def]
    exact ((hTx_cont.comp continuous_fst).matrix_conjTranspose.matrix_mul
      continuous_const).matrix_mul (hTx_cont.comp continuous_fst)
  have hPos : ∀ p, (R1 p).PosSemidef ∧ (R2 p).PosSemidef :=
    fun p ↦ ⟨posSemidef_equivRxCorr hRR _, posSemidef_equivTxCorr hRT _⟩
  have hMean : ContinuousOn (fun p ↦ simMeanMI arch RR RT α ρ p.1 p.2)
      (feasibleSIMPhases M N L K) := fun p hp ↦ (continuousAt_kroneckerDetEquiv_comp hPos
        hR1_cont.continuousAt hR2_cont.continuousAt (hNonDeg p hp).1 (hNonDeg p hp).2
        hα hρ).continuousWithinAt
  have hVar : ContinuousOn (fun p ↦ simVarMI arch RR RT α ρ p.1 p.2)
      (feasibleSIMPhases M N L K) := fun p hp ↦ (continuousAt_kroneckerVariance_comp hPos
        hR1_cont.continuousAt hR2_cont.continuousAt (hNonDeg p hp).1 (hNonDeg p hp).2
        hα hρ).continuousWithinAt
  have hZ : ContinuousOn (fun p ↦ outageZScore arch RR RT α ρ R p.1 p.2)
      (feasibleSIMPhases M N L K) :=
    (continuousOn_const.sub hMean).div (Real.continuous_sqrt.comp_continuousOn hVar) fun p hp ↦
      (Real.sqrt_pos.mpr (kroneckerVariance_pos (hPos p).1 (hNonDeg p hp).1 (hPos p).2
        (hNonDeg p hp).2 hα hρ)).ne'
  have hCdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  exact (isCompact_feasibleSIMPhases M N L K).exists_isMinOn
    (feasibleSIMPhases_nonempty M N L K) (hCdf.comp_continuousOn hZ)

/-- Joint non-vacuity witness: a single-layer identity SIM architecture (`n ≥ 1`, `RR = RT = 1`,
`α = 1 / n`, `ρ = 1`) satisfies all hypotheses of `exists_minimizer_approxOutageObj`. -/
theorem approxOutageObj_one_layer_witness (n : ℕ) (hn : 1 ≤ n) (R : ℝ) :
    let arch : SIMArchitecture n n n n 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
    (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef ∧ (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef ∧
    (0 : ℝ) < 1 / (n : ℝ) ∧ (0 : ℝ) < 1 ∧
    (∀ p ∈ feasibleSIMPhases n n 1 1,
      equivRxCorr (1 : Matrix (Fin n) (Fin n) ℂ) (arch.rxMatrix p.2) ≠ 0 ∧
      equivTxCorr (1 : Matrix (Fin n) (Fin n) ℂ) (arch.txMatrix p.1) ≠ 0) ∧
    ∃ p ∈ feasibleSIMPhases n n 1 1,
      IsMinOn (fun q : (Fin 1 → Fin n → ℂ) × (Fin 1 → Fin n → ℂ) ↦
        approxOutageObj arch 1 1 (1 / (n : ℝ)) 1 R q.1 q.2) (feasibleSIMPhases n n 1 1) p := by
  dsimp only; let arch : SIMArchitecture n n n n 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
  have hα : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have h1_ne : (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0 :=
    fun h0 ↦ by have h00 := congr_fun (congr_fun h0 ⟨0, hn⟩) ⟨0, hn⟩; simp at h00
  have hNonDeg : ∀ p ∈ feasibleSIMPhases n n 1 1,
      equivRxCorr (1 : Matrix (Fin n) (Fin n) ℂ) (arch.rxMatrix p.2) ≠ 0 ∧
      equivTxCorr (1 : Matrix (Fin n) (Fin n) ℂ) (arch.txMatrix p.1) ≠ 0 := by
    rintro ⟨φ, ψ⟩ hp; rw [mem_feasibleSIMPhases_iff, isFeasibleSIMPhases_iff] at hp
    rw [equivRxCorr_def, SIMArchitecture.rxMatrix_def, rxSIMMatrix_one_layer, Matrix.one_mul,
      Matrix.mul_one, layerPhaseMatrix_mul_conjTranspose (hp.2 0), equivTxCorr_def,
      SIMArchitecture.txMatrix_def, txSIMMatrix_one_layer, Matrix.mul_one, Matrix.mul_one,
      conjTranspose_mul_layerPhaseMatrix (hp.1 0)]
    exact ⟨h1_ne, h1_ne⟩
  exact ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one, hα, zero_lt_one, hNonDeg,
    exists_minimizer_approxOutageObj arch R Matrix.PosSemidef.one Matrix.PosSemidef.one
      hα zero_lt_one hNonDeg⟩

/-! ### 3. Projected Gradient Algorithm and SIM Sandwiches -/

section ProjGrad
variable {Nr Nt M N L K : ℕ} (arch : SIMArchitecture Nr Nt M N L K)
  (RR : Matrix (Fin N) (Fin N) ℂ) (RT : Matrix (Fin M) (Fin M) ℂ) (α ρ R : ℝ)
/-- Simultaneous projected gradient ascent step (`+ μ` step direction). -/
noncomputable def projGradAscentStep (μ₁ μ₂ : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) :
    (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ) :=
  (fun l i ↦ Complex.unitCircleProj ((φ l + (μ₁ : ℂ) • Matrix.conjWirtingerGrad
      (fun v ↦ approxOutageObj arch RR RT α ρ R (Function.update φ l v) ψ) (φ l)) i),
   fun k i ↦ Complex.unitCircleProj ((ψ k + (μ₂ : ℂ) • Matrix.conjWirtingerGrad
      (fun v ↦ approxOutageObj arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k)) i))
/-- Explicit formula for `projGradAscentStep`. -/
theorem projGradAscentStep_def (μ₁ μ₂ : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) :
    projGradAscentStep arch RR RT α ρ R μ₁ μ₂ φ ψ =
      (fun l i ↦ Complex.unitCircleProj ((φ l + (μ₁ : ℂ) • Matrix.conjWirtingerGrad
          (fun v ↦ approxOutageObj arch RR RT α ρ R (Function.update φ l v) ψ) (φ l)) i),
       fun k i ↦ Complex.unitCircleProj ((ψ k + (μ₂ : ℂ) • Matrix.conjWirtingerGrad
          (fun v ↦ approxOutageObj arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k)) i)) :=
  by rfl
/-- Simultaneous projected gradient descent step for minimizing `approxOutageObj` (`- μ`). -/
noncomputable def projGradDescentStep (μ₁ μ₂ : ℝ) (φ : Fin L → Fin M → ℂ)
    (ψ : Fin K → Fin N → ℂ) : (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ) :=
  (fun l i ↦ Complex.unitCircleProj ((φ l - (μ₁ : ℂ) • Matrix.conjWirtingerGrad
      (fun v ↦ approxOutageObj arch RR RT α ρ R (Function.update φ l v) ψ) (φ l)) i),
   fun k i ↦ Complex.unitCircleProj ((ψ k - (μ₂ : ℂ) • Matrix.conjWirtingerGrad
      (fun v ↦ approxOutageObj arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k)) i))
/-- Explicit formula for `projGradDescentStep`. -/
theorem projGradDescentStep_def (μ₁ μ₂ : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) :
    projGradDescentStep arch RR RT α ρ R μ₁ μ₂ φ ψ =
      (fun l i ↦ Complex.unitCircleProj ((φ l - (μ₁ : ℂ) • Matrix.conjWirtingerGrad
          (fun v ↦ approxOutageObj arch RR RT α ρ R (Function.update φ l v) ψ) (φ l)) i),
       fun k i ↦ Complex.unitCircleProj ((ψ k - (μ₂ : ℂ) • Matrix.conjWirtingerGrad
          (fun v ↦ approxOutageObj arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k)) i)) :=
  by rfl
/-- Every projected gradient ascent step lies in `feasibleSIMPhases`. -/
theorem isFeasibleSIMPhases_projGradAscentStep (μ₁ μ₂ : ℝ) (φ : Fin L → Fin M → ℂ)
    (ψ : Fin K → Fin N → ℂ) :
    let p := projGradAscentStep arch RR RT α ρ R μ₁ μ₂ φ ψ; IsFeasibleSIMPhases p.1 p.2 :=
  ⟨fun _ ↦ mem_unitModulusSet_iff.mpr fun _ ↦ Complex.norm_unitCircleProj _,
   fun _ ↦ mem_unitModulusSet_iff.mpr fun _ ↦ Complex.norm_unitCircleProj _⟩
/-- Every projected gradient descent step lies in `feasibleSIMPhases`. -/
theorem isFeasibleSIMPhases_projGradDescentStep (μ₁ μ₂ : ℝ) (φ : Fin L → Fin M → ℂ)
    (ψ : Fin K → Fin N → ℂ) :
    let p := projGradDescentStep arch RR RT α ρ R μ₁ μ₂ φ ψ; IsFeasibleSIMPhases p.1 p.2 :=
  ⟨fun _ ↦ mem_unitModulusSet_iff.mpr fun _ ↦ Complex.norm_unitCircleProj _,
   fun _ ↦ mem_unitModulusSet_iff.mpr fun _ ↦ Complex.norm_unitCircleProj _⟩
/-- Iterated projected gradient ascent sequence with step-size schedules `μ₁, μ₂ : ℕ → ℝ`. -/
noncomputable def projGradAscentIter (μ₁ μ₂ : ℕ → ℝ) (φ₀ : Fin L → Fin M → ℂ)
    (ψ₀ : Fin K → Fin N → ℂ) : ℕ → (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ)
  | 0 => (φ₀, ψ₀)
  | n + 1 => let p := projGradAscentIter μ₁ μ₂ φ₀ ψ₀ n
      projGradAscentStep arch RR RT α ρ R (μ₁ n) (μ₂ n) p.1 p.2
/-- Iterated projected gradient descent sequence with step-size schedules `μ₁, μ₂ : ℕ → ℝ`. -/
noncomputable def projGradDescentIter (μ₁ μ₂ : ℕ → ℝ) (φ₀ : Fin L → Fin M → ℂ)
    (ψ₀ : Fin K → Fin N → ℂ) : ℕ → (Fin L → Fin M → ℂ) × (Fin K → Fin N → ℂ)
  | 0 => (φ₀, ψ₀)
  | n + 1 => let p := projGradDescentIter μ₁ μ₂ φ₀ ψ₀ n
      projGradDescentStep arch RR RT α ρ R (μ₁ n) (μ₂ n) p.1 p.2
/-- Every iterate `n ≥ 1` of `projGradAscentIter` satisfies the unit-modulus SIM constraints. -/
theorem isFeasibleSIMPhases_projGradAscentIter (μ₁ μ₂ : ℕ → ℝ)
    (φ₀ : Fin L → Fin M → ℂ) (ψ₀ : Fin K → Fin N → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    let p := projGradAscentIter arch RR RT α ρ R μ₁ μ₂ φ₀ ψ₀ n; IsFeasibleSIMPhases p.1 p.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact isFeasibleSIMPhases_projGradAscentStep arch RR RT α ρ R (μ₁ m) (μ₂ m) _ _
/-- Every iterate `n ≥ 1` of `projGradDescentIter` satisfies the unit-modulus SIM constraints. -/
theorem isFeasibleSIMPhases_projGradDescentIter (μ₁ μ₂ : ℕ → ℝ)
    (φ₀ : Fin L → Fin M → ℂ) (ψ₀ : Fin K → Fin N → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    let p := projGradDescentIter arch RR RT α ρ R μ₁ μ₂ φ₀ ψ₀ n; IsFeasibleSIMPhases p.1 p.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact isFeasibleSIMPhases_projGradDescentStep arch RR RT α ρ R (μ₁ m) (μ₂ m) _ _
end ProjGrad

section SandwichAndTrace
variable {Nr Nt M N L K : ℕ} (arch : SIMArchitecture Nr Nt M N L K)

/-- Transmitter layer sandwich operator `A_l(Z) = R_l * Z * L_l`. -/
def txSandwich (φ : Fin L → Fin M → ℂ) (l : Fin L) (Z : Matrix (Fin Nt) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ := txRightFactor arch.W₁ arch.W φ l * Z * txLeftFactor arch.W φ l
/-- Explicit formula for `txSandwich`. -/
theorem txSandwich_def (φ : Fin L → Fin M → ℂ) (l : Fin L) (Z : Matrix (Fin Nt) (Fin M) ℂ) :
    txSandwich arch φ l Z =
      txRightFactor arch.W₁ arch.W φ l * Z * txLeftFactor arch.W φ l := by rfl
/-- Receiver layer sandwich operator `C_k(Z) = R_k * Z * L_k`. -/
def rxSandwich (ψ : Fin K → Fin N → ℂ) (k : Fin K) (Z : Matrix (Fin N) (Fin Nr) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := rxRightFactor arch.U ψ k * Z * rxLeftFactor arch.U₁ arch.U ψ k
/-- Explicit formula for `rxSandwich`. -/
theorem rxSandwich_def (ψ : Fin K → Fin N → ℂ) (k : Fin K) (Z : Matrix (Fin N) (Fin Nr) ℂ) :
    rxSandwich arch ψ k Z =
      rxRightFactor arch.U ψ k * Z * rxLeftFactor arch.U₁ arch.U ψ k := by rfl

/-! ### 4. Master SIM Trace Fréchet and Conjugate Wirtinger Gradient Identities -/

/-- Real-linear differential of `v ↦ equivTxCorr RT (arch.txMatrix (Function.update φ l v))`. -/
noncomputable def equivTxCorrUpdateCLM (RT : Matrix (Fin M) (Fin M) ℂ) (φ : Fin L → Fin M → ℂ)
    (l : Fin L) (v₀ : Fin M → ℂ) : (Fin M → ℂ) →L[ℝ] Matrix (Fin Nt) (Fin Nt) ℂ where
  toFun h :=
    let P := arch.txMatrix (Function.update φ l v₀)
    let dP := txLeftFactor arch.W φ l * layerPhaseMatrix h * txRightFactor arch.W₁ arch.W φ l
    Pᴴ * RT * dP + dPᴴ * RT * P
  map_add' _ _ := by
    simp [layerPhaseMatrix_add, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add]; abel
  map_smul' r h := by
    have hsm : layerPhaseMatrix (r • h) = (r : ℂ) • layerPhaseMatrix h := by
      ext i j; by_cases hij : i = j <;> simp [layerPhaseMatrix_def, hij, Complex.real_smul]
    simp [hsm, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul, smul_add]
  cont := by
    have hdiag : Continuous (layerPhaseMatrix : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ) := by
      rw [show (layerPhaseMatrix : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ) =
        Matrix.diagonalCLM (Fin M) from funext fun u ↦
          (layerPhaseMatrix_def u).trans (Matrix.diagonalCLM_apply u).symm]
      exact (Matrix.diagonalCLM (Fin M)).continuous
    exact (continuous_const.matrix_mul ((continuous_const.matrix_mul hdiag).matrix_mul
      continuous_const)).add ((((continuous_const.matrix_mul hdiag).matrix_mul
        continuous_const).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
          continuous_const)
/-- Coordinate evaluation of `equivTxCorrUpdateCLM`. -/
@[simp] theorem equivTxCorrUpdateCLM_apply (RT : Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) (v₀ h : Fin M → ℂ) :
    equivTxCorrUpdateCLM arch RT φ l v₀ h =
      let P := arch.txMatrix (Function.update φ l v₀)
      let dP := txLeftFactor arch.W φ l * layerPhaseMatrix h * txRightFactor arch.W₁ arch.W φ l
      Pᴴ * RT * dP + dPᴴ * RT * P := by rfl

/-- Real-linear differential of `v ↦ equivRxCorr RR (arch.rxMatrix (Function.update ψ k v))`. -/
noncomputable def equivRxCorrUpdateCLM (RR : Matrix (Fin N) (Fin N) ℂ) (ψ : Fin K → Fin N → ℂ)
    (k : Fin K) (v₀ : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] Matrix (Fin Nr) (Fin Nr) ℂ where
  toFun h :=
    let D := arch.rxMatrix (Function.update ψ k v₀)
    let dD := rxLeftFactor arch.U₁ arch.U ψ k * layerPhaseMatrix h * rxRightFactor arch.U ψ k
    D * RR * dDᴴ + dD * RR * Dᴴ
  map_add' _ _ := by
    simp [layerPhaseMatrix_add, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add]; abel
  map_smul' r h := by
    have hsm : layerPhaseMatrix (r • h) = (r : ℂ) • layerPhaseMatrix h := by
      ext i j; by_cases hij : i = j <;> simp [layerPhaseMatrix_def, hij, Complex.real_smul]
    simp [hsm, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul, smul_add]
  cont := by
    have hdiag : Continuous (layerPhaseMatrix : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) := by
      rw [show (layerPhaseMatrix : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) =
        Matrix.diagonalCLM (Fin N) from funext fun u ↦
          (layerPhaseMatrix_def u).trans (Matrix.diagonalCLM_apply u).symm]
      exact (Matrix.diagonalCLM (Fin N)).continuous
    exact (continuous_const.matrix_mul ((continuous_const.matrix_mul hdiag).matrix_mul
      continuous_const).matrix_conjTranspose).add ((((continuous_const.matrix_mul
        hdiag).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
          continuous_const)
/-- Coordinate evaluation of `equivRxCorrUpdateCLM`. -/
@[simp] theorem equivRxCorrUpdateCLM_apply (RR : Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) (v₀ h : Fin N → ℂ) :
    equivRxCorrUpdateCLM arch RR ψ k v₀ h =
      let D := arch.rxMatrix (Function.update ψ k v₀)
      let dD := rxLeftFactor arch.U₁ arch.U ψ k * layerPhaseMatrix h * rxRightFactor arch.U ψ k
      D * RR * dDᴴ + dD * RR * Dᴴ := by rfl

/-- Strict Fréchet differentiability of `v ↦ equivTxCorr RT (arch.txMatrix (update φ l v))`. -/
theorem hasStrictFDerivAt_equivTxCorr_update (RT : Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) (v₀ : Fin M → ℂ) :
    HasStrictFDerivAt (fun v ↦ equivTxCorr RT (arch.txMatrix (Function.update φ l v)))
      (equivTxCorrUpdateCLM arch RT φ l v₀) v₀ := by
  let txL : (Fin M → ℂ) →L[ℝ] Matrix (Fin M) (Fin Nt) ℂ :=
    (Matrix.mulRightCLM (txRightFactor arch.W₁ arch.W φ l)).comp
      ((Matrix.mulLeftCLM (txLeftFactor arch.W φ l)).comp (Matrix.diagonalCLM (Fin M)))
  have hP : HasStrictFDerivAt (fun v ↦ arch.txMatrix (Function.update φ l v)) txL v₀ :=
    txL.hasStrictFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
      dsimp only [txL]
      simp only [ContinuousLinearMap.comp_apply, Matrix.diagonalCLM_apply,
        Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply, ← layerPhaseMatrix_def,
        SIMArchitecture.txMatrix_def, txSIMMatrix_update])
  have hPH : HasStrictFDerivAt (fun v ↦ (arch.txMatrix (Function.update φ l v))ᴴ)
      ((Matrix.conjTransposeCLM (Fin M) (Fin Nt)).comp txL) v₀ :=
    ((Matrix.conjTransposeCLM (Fin M) (Fin Nt)).hasStrictFDerivAt.comp v₀ hP).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hRTP : HasStrictFDerivAt (fun v ↦ RT * arch.txMatrix (Function.update φ l v))
      ((Matrix.mulLeftCLM RT).comp txL) v₀ :=
    ((Matrix.mulLeftCLM RT).hasStrictFDerivAt.comp v₀ hP).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hprod := (Matrix.isBoundedBilinearMap_matrix_mul.hasStrictFDerivAt
    ((arch.txMatrix (Function.update φ l v₀))ᴴ,
      RT * arch.txMatrix (Function.update φ l v₀))).comp v₀ (hPH.prodMk hRTP)
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [equivTxCorr_def, Matrix.mul_assoc])).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ ?_)
  dsimp only [txL]
  simp only [equivTxCorrUpdateCLM_apply, ContinuousLinearMap.comp_apply,
    IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.prod_apply, Matrix.conjTransposeCLM_apply,
    Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply, Matrix.diagonalCLM_apply,
    ← layerPhaseMatrix_def, Matrix.mul_assoc, add_comm]

/-- Strict Fréchet differentiability of `v ↦ equivRxCorr RR (arch.rxMatrix (update ψ k v))`. -/
theorem hasStrictFDerivAt_equivRxCorr_update (RR : Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) (v₀ : Fin N → ℂ) :
    HasStrictFDerivAt (fun v ↦ equivRxCorr RR (arch.rxMatrix (Function.update ψ k v)))
      (equivRxCorrUpdateCLM arch RR ψ k v₀) v₀ := by
  let rxL : (Fin N → ℂ) →L[ℝ] Matrix (Fin Nr) (Fin N) ℂ :=
    (Matrix.mulRightCLM (rxRightFactor arch.U ψ k)).comp
      ((Matrix.mulLeftCLM (rxLeftFactor arch.U₁ arch.U ψ k)).comp (Matrix.diagonalCLM (Fin N)))
  have hD : HasStrictFDerivAt (fun v ↦ arch.rxMatrix (Function.update ψ k v)) rxL v₀ :=
    rxL.hasStrictFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
      dsimp only [rxL]
      simp only [ContinuousLinearMap.comp_apply, Matrix.diagonalCLM_apply,
        Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply, ← layerPhaseMatrix_def,
        SIMArchitecture.rxMatrix_def, rxSIMMatrix_update])
  have hDH : HasStrictFDerivAt (fun v ↦ (arch.rxMatrix (Function.update ψ k v))ᴴ)
      ((Matrix.conjTransposeCLM (Fin Nr) (Fin N)).comp rxL) v₀ :=
    ((Matrix.conjTransposeCLM (Fin Nr) (Fin N)).hasStrictFDerivAt.comp v₀ hD).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hRRDH : HasStrictFDerivAt (fun v ↦ RR * (arch.rxMatrix (Function.update ψ k v))ᴴ)
      ((Matrix.mulLeftCLM RR).comp
        ((Matrix.conjTransposeCLM (Fin Nr) (Fin N)).comp rxL)) v₀ :=
    ((Matrix.mulLeftCLM RR).hasStrictFDerivAt.comp v₀ hDH).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hprod := (Matrix.isBoundedBilinearMap_matrix_mul.hasStrictFDerivAt
    (arch.rxMatrix (Function.update ψ k v₀),
      RR * (arch.rxMatrix (Function.update ψ k v₀))ᴴ)).comp v₀ (hD.prodMk hRRDH)
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [equivRxCorr_def, Matrix.mul_assoc])).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ ?_)
  dsimp only [rxL]
  simp only [equivRxCorrUpdateCLM_apply, ContinuousLinearMap.comp_apply,
    IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.prod_apply, Matrix.conjTransposeCLM_apply,
    Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply, Matrix.diagonalCLM_apply,
    ← layerPhaseMatrix_def, Matrix.mul_assoc]

private lemma conjWirtingerGrad_diag_of_twice_trace_re {d : ℕ}
    {g : (Fin d → ℂ) → ℝ} {L : (Fin d → ℂ) →L[ℝ] ℝ} {z : Fin d → ℂ}
    (hg : HasFDerivAt g L z) (A : Matrix (Fin d) (Fin d) ℂ)
    (hL : ∀ h : Fin d → ℂ, L h = 2 * (A * layerPhaseMatrix h).trace.re) :
    Matrix.conjWirtingerGrad g z = Matrix.diag Aᴴ := by
  ext m
  rw [Matrix.conjWirtingerGrad_of_hasFDerivAt_real hg m,
    hL (Pi.single m 1), hL (Complex.I • Pi.single m 1)]
  have h1 : (A * layerPhaseMatrix (Pi.single m 1)).trace = A m m := by
    rw [← Matrix.mul_one (A * layerPhaseMatrix (Pi.single m 1)), trace_mul_layerPhaseMatrix_mul]
    simp [Pi.single_apply]
  have hI : (A * layerPhaseMatrix (Complex.I • Pi.single m 1)).trace = Complex.I * A m m := by
    rw [layerPhaseMatrix_smul, Matrix.mul_smul, Matrix.trace_smul, h1, smul_eq_mul]
  rw [h1, hI]; simp only [Matrix.diag_apply, Matrix.conjTranspose_apply, Complex.star_def]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Master transmitter SIM trace conjugate Wirtinger gradient identity: for Hermitian `X` and `RT`,
`∇_{φ_l*} Re Tr(X * R̄_T(φ)) = diag(A_l(X * Pᴴ * R_T)ᴴ)`. -/
theorem conjWirtingerGrad_re_trace_equivTxCorr {RT : Matrix (Fin M) (Fin M) ℂ}
    (hRT : RT.IsHermitian) {X : Matrix (Fin Nt) (Fin Nt) ℂ} (hX : X.IsHermitian)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) :
    Matrix.conjWirtingerGrad
        (fun v ↦ (X * equivTxCorr RT (arch.txMatrix (Function.update φ l v))).trace.re) (φ l) =
      Matrix.diag ((txSandwich arch φ l (X * (arch.txMatrix φ)ᴴ * RT))ᴴ) := by
  obtain ⟨L', hL', hL'_eq⟩ := hasFDerivAt_trace_re_mul
    (hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)).hasFDerivAt X
  refine conjWirtingerGrad_diag_of_twice_trace_re hL' _ fun h ↦ ?_
  set P := arch.txMatrix φ; set Lf := txLeftFactor arch.W φ l
  set Rf := txRightFactor arch.W₁ arch.W φ l; set dP := Lf * layerPhaseMatrix h * Rf
  have hconj : (X * (dPᴴ * RT * P))ᴴ = Pᴴ * RT * dP * X := by
    simp [Matrix.conjTranspose_mul, hX.eq, hRT.eq, Matrix.mul_assoc]
  have htr2 : (X * (dPᴴ * RT * P)).trace.re = (X * (Pᴴ * RT * dP)).trace.re := by
    rw [← conjTranspose_trace_re, hconj, Matrix.trace_mul_comm]
  have hcyc : (X * (Pᴴ * RT * dP)).trace =
      (txSandwich arch φ l (X * Pᴴ * RT) * layerPhaseMatrix h).trace := by
    rw [txSandwich_def, show X * (Pᴴ * RT * (Lf * layerPhaseMatrix h * Rf)) =
      (X * Pᴴ * RT * Lf * layerPhaseMatrix h) * Rf from by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    dsimp only [Lf, Rf]; simp [Matrix.mul_assoc]
  rw [hL'_eq, equivTxCorrUpdateCLM_apply, Function.update_eq_self]
  change (X * (Pᴴ * RT * dP + dPᴴ * RT * P)).trace.re = _
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, htr2, ← two_mul, hcyc]

/-- Master receiver SIM trace conjugate Wirtinger gradient identity: for Hermitian `Y` and `RR`,
`∇_{ψ_k*} Re Tr(Y * R̄_R(ψ)) = diag(C_k(R_R * Dᴴ * Y)ᴴ)`. -/
theorem conjWirtingerGrad_re_trace_equivRxCorr {RR : Matrix (Fin N) (Fin N) ℂ}
    (hRR : RR.IsHermitian) {Y : Matrix (Fin Nr) (Fin Nr) ℂ} (hY : Y.IsHermitian)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) :
    Matrix.conjWirtingerGrad
        (fun v ↦ (Y * equivRxCorr RR (arch.rxMatrix (Function.update ψ k v))).trace.re) (ψ k) =
      Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * Y))ᴴ) := by
  obtain ⟨L', hL', hL'_eq⟩ := hasFDerivAt_trace_re_mul
    (hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k)).hasFDerivAt Y
  refine conjWirtingerGrad_diag_of_twice_trace_re hL' _ fun h ↦ ?_
  set D := arch.rxMatrix ψ; set Lf := rxLeftFactor arch.U₁ arch.U ψ k
  set Rf := rxRightFactor arch.U ψ k; set dD := Lf * layerPhaseMatrix h * Rf
  have hconj : (Y * (D * RR * dDᴴ))ᴴ = dD * RR * Dᴴ * Y := by
    simp [Matrix.conjTranspose_mul, hY.eq, hRR.eq, Matrix.mul_assoc]
  have htr1 : (Y * (D * RR * dDᴴ)).trace.re = (Y * (dD * RR * Dᴴ)).trace.re := by
    rw [← conjTranspose_trace_re, hconj, Matrix.trace_mul_comm]
  have hcyc : (Y * (dD * RR * Dᴴ)).trace =
      (rxSandwich arch ψ k (RR * Dᴴ * Y) * layerPhaseMatrix h).trace := by
    rw [rxSandwich_def, show Y * (Lf * layerPhaseMatrix h * Rf * RR * Dᴴ) =
      (Y * Lf * layerPhaseMatrix h) * (Rf * RR * Dᴴ) from by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    dsimp only [Lf, Rf]; simp [Matrix.mul_assoc]
  rw [hL'_eq, equivRxCorrUpdateCLM_apply, Function.update_eq_self]
  change (Y * (D * RR * dDᴴ + dD * RR * Dᴴ)).trace.re = _
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, htr1, ← two_mul, hcyc]

/-- Bridge theorem converting a two-term trace Fréchet derivative with respect to transmitter
phase vector `φ l` directly into the SIM sandwich conjugate Wirtinger gradient formula. -/
theorem conjWirtingerGrad_eq_of_hasFDerivAt_equivTxCorr {RT : Matrix (Fin M) (Fin M) ℂ}
    (hRT : RT.IsHermitian) {X₁ X₂ : Matrix (Fin Nt) (Fin Nt) ℂ} (hX₁ : X₁.IsHermitian)
    (hX₂ : X₂.IsHermitian) (φ : Fin L → Fin M → ℂ) (l : Fin L) (c₁ c₂ : ℝ)
    {g : (Fin M → ℂ) → ℝ} {L₁ : (Fin M → ℂ) →L[ℝ] ℝ}
    {dR : (Fin M → ℂ) →L[ℝ] Matrix (Fin Nt) (Fin Nt) ℂ}
    (hR : HasFDerivAt (fun v ↦ equivTxCorr RT (arch.txMatrix (Function.update φ l v))) dR (φ l))
    (hg : HasFDerivAt g L₁ (φ l))
    (hL : ∀ h : Fin M → ℂ, L₁ h = c₁ * (X₁ * dR h).trace.re + c₂ * (X₂ * dR h).trace.re) :
    Matrix.conjWirtingerGrad g (φ l) =
      (c₁ : ℂ) • Matrix.diag ((txSandwich arch φ l (X₁ * (arch.txMatrix φ)ᴴ * RT))ᴴ) +
      (c₂ : ℂ) • Matrix.diag ((txSandwich arch φ l (X₂ * (arch.txMatrix φ)ᴴ * RT))ᴴ) := by
  obtain ⟨L₁', hg₁, hL₁'⟩ := hasFDerivAt_trace_re_mul hR X₁
  obtain ⟨L₂', hg₂, hL₂'⟩ := hasFDerivAt_trace_re_mul hR X₂
  have hsum : HasFDerivAt (fun v ↦ c₁ * (X₁ * equivTxCorr RT
      (arch.txMatrix (Function.update φ l v))).trace.re + c₂ * (X₂ * equivTxCorr RT
      (arch.txMatrix (Function.update φ l v))).trace.re) L₁ (φ l) :=
    ((hg₁.const_mul c₁).fun_add (hg₂.const_mul c₂)).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ by simp [hL₁' h, hL₂' h, hL h])
  have hEq : Matrix.conjWirtingerGrad g (φ l) = Matrix.conjWirtingerGrad (fun v ↦
      c₁ * (X₁ * equivTxCorr RT (arch.txMatrix (Function.update φ l v))).trace.re +
      c₂ * (X₂ * equivTxCorr RT (arch.txMatrix (Function.update φ l v))).trace.re) (φ l) := by
    ext m
    rw [Matrix.conjWirtingerGrad_of_hasFDerivAt_real hg m,
      Matrix.conjWirtingerGrad_of_hasFDerivAt_real hsum m]
  rw [hEq,
    Matrix.conjWirtingerGrad_add (hg₁.differentiableAt.const_mul c₁)
      (hg₂.differentiableAt.const_mul c₂),
    Matrix.conjWirtingerGrad_const_smul c₁ _ (φ l),
    Matrix.conjWirtingerGrad_const_smul c₂ _ (φ l),
    conjWirtingerGrad_re_trace_equivTxCorr arch hRT hX₁ φ l,
    conjWirtingerGrad_re_trace_equivTxCorr arch hRT hX₂ φ l]
  ext m; simp [Complex.real_smul]

/-- Single-term transmitter SIM trace-to-sandwich conjugate Wirtinger bridge theorem. -/
theorem conjWirtingerGrad_eq_smul_re_trace_equivTxCorr {RT : Matrix (Fin M) (Fin M) ℂ}
    (hRT : RT.IsHermitian) {X : Matrix (Fin Nt) (Fin Nt) ℂ} (hX : X.IsHermitian)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) (c : ℝ) {g : (Fin M → ℂ) → ℝ}
    {L₁ : (Fin M → ℂ) →L[ℝ] ℝ} {dR : (Fin M → ℂ) →L[ℝ] Matrix (Fin Nt) (Fin Nt) ℂ}
    (hR : HasFDerivAt (fun v ↦ equivTxCorr RT (arch.txMatrix (Function.update φ l v))) dR (φ l))
    (hg : HasFDerivAt g L₁ (φ l)) (hL : ∀ h : Fin M → ℂ, L₁ h = c * (X * dR h).trace.re) :
    Matrix.conjWirtingerGrad g (φ l) =
      (c : ℂ) • Matrix.diag ((txSandwich arch φ l (X * (arch.txMatrix φ)ᴴ * RT))ᴴ) := by
  simpa using conjWirtingerGrad_eq_of_hasFDerivAt_equivTxCorr arch hRT hX Matrix.isHermitian_one
    φ l c 0 hR hg (fun h ↦ by simp [hL h])

/-- Bridge theorem converting a two-term trace Fréchet derivative with respect to receiver
phase vector `ψ k` directly into the SIM sandwich conjugate Wirtinger gradient formula. -/
theorem conjWirtingerGrad_eq_of_hasFDerivAt_equivRxCorr {RR : Matrix (Fin N) (Fin N) ℂ}
    (hRR : RR.IsHermitian) {Y₁ Y₂ : Matrix (Fin Nr) (Fin Nr) ℂ} (hY₁ : Y₁.IsHermitian)
    (hY₂ : Y₂.IsHermitian) (ψ : Fin K → Fin N → ℂ) (k : Fin K) (c₁ c₂ : ℝ)
    {g : (Fin N → ℂ) → ℝ} {L₁ : (Fin N → ℂ) →L[ℝ] ℝ}
    {dR : (Fin N → ℂ) →L[ℝ] Matrix (Fin Nr) (Fin Nr) ℂ}
    (hR : HasFDerivAt (fun v ↦ equivRxCorr RR (arch.rxMatrix (Function.update ψ k v))) dR (ψ k))
    (hg : HasFDerivAt g L₁ (ψ k))
    (hL : ∀ h : Fin N → ℂ, L₁ h = c₁ * (Y₁ * dR h).trace.re + c₂ * (Y₂ * dR h).trace.re) :
    Matrix.conjWirtingerGrad g (ψ k) =
      (c₁ : ℂ) • Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * Y₁))ᴴ) +
      (c₂ : ℂ) • Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * Y₂))ᴴ) := by
  obtain ⟨L₁', hg₁, hL₁'⟩ := hasFDerivAt_trace_re_mul hR Y₁
  obtain ⟨L₂', hg₂, hL₂'⟩ := hasFDerivAt_trace_re_mul hR Y₂
  have hsum : HasFDerivAt (fun v ↦ c₁ * (Y₁ * equivRxCorr RR
      (arch.rxMatrix (Function.update ψ k v))).trace.re + c₂ * (Y₂ * equivRxCorr RR
      (arch.rxMatrix (Function.update ψ k v))).trace.re) L₁ (ψ k) :=
    ((hg₁.const_mul c₁).fun_add (hg₂.const_mul c₂)).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ by simp [hL₁' h, hL₂' h, hL h])
  have hEq : Matrix.conjWirtingerGrad g (ψ k) = Matrix.conjWirtingerGrad (fun v ↦
      c₁ * (Y₁ * equivRxCorr RR (arch.rxMatrix (Function.update ψ k v))).trace.re +
      c₂ * (Y₂ * equivRxCorr RR (arch.rxMatrix (Function.update ψ k v))).trace.re) (ψ k) := by
    ext m
    rw [Matrix.conjWirtingerGrad_of_hasFDerivAt_real hg m,
      Matrix.conjWirtingerGrad_of_hasFDerivAt_real hsum m]
  rw [hEq,
    Matrix.conjWirtingerGrad_add (hg₁.differentiableAt.const_mul c₁)
      (hg₂.differentiableAt.const_mul c₂),
    Matrix.conjWirtingerGrad_const_smul c₁ _ (ψ k),
    Matrix.conjWirtingerGrad_const_smul c₂ _ (ψ k),
    conjWirtingerGrad_re_trace_equivRxCorr arch hRR hY₁ ψ k,
    conjWirtingerGrad_re_trace_equivRxCorr arch hRR hY₂ ψ k]
  ext m; simp [Complex.real_smul]

/-- Single-term receiver SIM trace-to-sandwich conjugate Wirtinger bridge theorem. -/
theorem conjWirtingerGrad_eq_smul_re_trace_equivRxCorr {RR : Matrix (Fin N) (Fin N) ℂ}
    (hRR : RR.IsHermitian) {Y : Matrix (Fin Nr) (Fin Nr) ℂ} (hY : Y.IsHermitian)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) (c : ℝ) {g : (Fin N → ℂ) → ℝ}
    {L₁ : (Fin N → ℂ) →L[ℝ] ℝ} {dR : (Fin N → ℂ) →L[ℝ] Matrix (Fin Nr) (Fin Nr) ℂ}
    (hR : HasFDerivAt (fun v ↦ equivRxCorr RR (arch.rxMatrix (Function.update ψ k v))) dR (ψ k))
    (hg : HasFDerivAt g L₁ (ψ k)) (hL : ∀ h : Fin N → ℂ, L₁ h = c * (Y * dR h).trace.re) :
    Matrix.conjWirtingerGrad g (ψ k) =
      (c : ℂ) • Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * Y))ᴴ) := by
  simpa using conjWirtingerGrad_eq_of_hasFDerivAt_equivRxCorr arch hRR hY Matrix.isHermitian_one
    ψ k c 0 hR hg (fun h ↦ by simp [hL h])

/-- Real-scalar chain rule for `Matrix.conjWirtingerGrad` backed by
`Complex.coordConjWirtingerDeriv_ofReal_comp`. -/
theorem conjWirtingerGrad_comp_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℂ) → ℝ} {φ : ℝ → ℝ} {z : ι → ℂ} {φ' : ℝ}
    (hφ : HasDerivAt φ φ' (g z)) (hg : DifferentiableAt ℝ g z) :
    Matrix.conjWirtingerGrad (fun v ↦ φ (g v)) z =
      (φ' : ℂ) • Matrix.conjWirtingerGrad g z := by
  ext m
  rw [Matrix.conjWirtingerGrad_apply, Pi.smul_apply, smul_eq_mul, Matrix.conjWirtingerGrad_apply,
    ← Complex.coordConjWirtingerDeriv_def, ← Complex.coordConjWirtingerDeriv_def,
    Complex.coordConjWirtingerDeriv_ofReal_comp hg hφ.differentiableAt, hφ.deriv]
end SandwichAndTrace

end Papers.arxiv_2510_20307
