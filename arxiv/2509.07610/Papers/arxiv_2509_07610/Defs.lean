module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Mehmood, Ioannis Krikidis, Ghassan M.
   Kraidy, "Asymmetric Modulation Design for Fluid-Antenna SWIPT Systems", arXiv:2509.07610
   (v1), https://arxiv.org/abs/2509.07610v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import PaperLib.InformationTheory.GaussianChannel
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.EpsilonConstraint

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fluid-Antenna PS-SWIPT Definitions & Optimization Spine (`arXiv:2509.07610v1`)

Core definitions for `arXiv:2509.07610v1` ("Asymmetric Modulation Design for Fluid-Antenna SWIPT
Systems"): PS-SWIPT signals (`Eq. (1)`), FA correlation and port selection, constellation moments
and rectifier DC current (`Eq. (2)`), DIMI (`Eq. (3)`), Bhattacharyya bounds (`Eq. (6)`), and
rate-energy problems $\mathcal{P}_1^S$ (`Eq. (5)`) and $\mathcal{P}_2^S(\epsilon)$ (`Eq. (7)`).
-/

@[expose] public section

namespace Papers.arxiv_2509_07610

open MeasureTheory Finset
open scoped MatrixOrder

/-- Received baseband symbol $y = h_n x + \eta$ (`Eq. (1)`). -/
def psSwiptReceived (h x η : ℂ) : ℂ := h * x + η
lemma psSwiptReceived_def (h x η : ℂ) : psSwiptReceived h x η = h * x + η := rfl
/-- Information-decoding branch signal $y_I = \sqrt{\rho}(h_n x + \eta)$. -/
noncomputable def infoBranchSignal (ρ : ℝ) (h x η : ℂ) : ℂ := (Real.sqrt ρ : ℂ) * (h * x + η)
lemma infoBranchSignal_def (ρ : ℝ) (h x η : ℂ) :
    infoBranchSignal ρ h x η = (Real.sqrt ρ : ℂ) * (h * x + η) := rfl
/-- Energy-harvesting branch signal $y_E = \sqrt{1 - \rho}(h_n x + \eta)$. -/
noncomputable def ehBranchSignal (ρ : ℝ) (h x η : ℂ) : ℂ := (Real.sqrt (1 - ρ) : ℂ) * (h * x + η)
lemma ehBranchSignal_def (ρ : ℝ) (h x η : ℂ) :
    ehBranchSignal ρ h x η = (Real.sqrt (1 - ρ) : ℂ) * (h * x + η) := rfl
/-- Noise-free RF input power $P_R = (1 - \rho)\|h_n x\|^2$ entering the rectifier. -/
noncomputable def ehInputPower (ρ : ℝ) (h x : ℂ) : ℝ := (1 - ρ) * ‖h * x‖ ^ 2
lemma ehInputPower_def (ρ : ℝ) (h x : ℂ) : ehInputPower ρ h x = (1 - ρ) * ‖h * x‖ ^ 2 := rfl
/-- Real-valued $J_0$-Bessel spatial correlation matrix $\mathbf{C} \in \mathbb{R}^{N \times N}$. -/
noncomputable def faCorrelationMatrixReal (N : ℕ) (W : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (Complex.besselJ 0
    ((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (W / ((N : ℝ) - 1)) : ℝ) : ℂ)).re
lemma faCorrelationMatrixReal_apply (N : ℕ) (W : ℝ) (i j : Fin N) :
    faCorrelationMatrixReal N W i j = (Complex.besselJ 0
      ((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (W / ((N : ℝ) - 1)) : ℝ) : ℂ)).re := rfl
/-- Complex $J_0$-Bessel spatial correlation matrix $\mathbf{C} \in \mathbb{C}^{N \times N}$. -/
noncomputable def faCorrelationMatrix (N : ℕ) (W : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ Complex.besselJ 0
    ((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (W / ((N : ℝ) - 1)) : ℝ) : ℂ)
lemma faCorrelationMatrix_apply (N : ℕ) (W : ℝ) (i j : Fin N) :
    faCorrelationMatrix N W i j = Complex.besselJ 0
      ((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (W / ((N : ℝ) - 1)) : ℝ) : ℂ) := rfl
/-- Correlated fluid-antenna channel vector $\mathbf{h} = \mathbf{g}\sqrt{\mathbf{C}}$. -/
noncomputable def faChannelVector (N : ℕ) (W : ℝ) (g : Fin N → ℂ) : Fin N → ℂ :=
  Matrix.vecMul g ((CFC.sqrt (faCorrelationMatrixReal N W)).map Complex.ofReal)
lemma faChannelVector_def (N : ℕ) (W : ℝ) (g : Fin N → ℂ) : faChannelVector N W g =
    Matrix.vecMul g ((CFC.sqrt (faCorrelationMatrixReal N W)).map Complex.ofReal) := rfl
/-- Proper complex Gaussian law $\mathcal{CN}(\mathbf{0}, \mathbf{C})$ of the FA channel. -/
noncomputable def faChannelMeasure (N : ℕ) (W : ℝ) : Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) (faCorrelationMatrix N W)
lemma faChannelMeasure_def (N : ℕ) (W : ℝ) : faChannelMeasure N W =
    TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N → ℂ) (faCorrelationMatrix N W) := rfl
/-- Best-port channel gain $\max_{n \in \mathrm{Fin}\,N} \|h_n\|$ (`0` when `N = 0`). -/
noncomputable def bestPortGain {N : ℕ} (h : Fin N → ℂ) : ℝ :=
  if hN : N = 0 then 0 else Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)))
    (fun n ↦ ‖h n‖)
lemma bestPortGain_def {N : ℕ} (h : Fin N → ℂ) : bestPortGain h =
    if hN : N = 0 then 0 else Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)))
      (fun n ↦ ‖h n‖) := rfl
/-- Port index $b = \arg\max_i \|h_i\|$ achieving maximum channel magnitude. -/
noncomputable def bestPortIndex {N : ℕ} [NeZero N] (h : Fin N → ℂ) : Fin N :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (fun i : Fin N ↦ ‖h i‖) Finset.univ_nonempty)
lemma bestPortIndex_def {N : ℕ} [NeZero N] (h : Fin N → ℂ) :
    bestPortIndex h = Classical.choose
      (Finset.exists_max_image Finset.univ (fun i : Fin N ↦ ‖h i‖) Finset.univ_nonempty) := rfl
/-- Selected best-port complex channel coefficient $h_b$ (`0` when `N = 0`). -/
noncomputable def bestPortChannel {N : ℕ} (h : Fin N → ℂ) : ℂ :=
  if hN : N = 0 then 0 else h (@bestPortIndex N ⟨hN⟩ h)
lemma bestPortChannel_def {N : ℕ} (h : Fin N → ℂ) :
    bestPortChannel h = if hN : N = 0 then 0 else h (@bestPortIndex N ⟨hN⟩ h) := rfl
/-- Uniform distribution over the $N$ antenna ports for random port selection. -/
noncomputable def randomPortMeasure (N : ℕ) : Measure (Fin N) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin N))
lemma randomPortMeasure_def (N : ℕ) :
    randomPortMeasure N = Measure.uniformOfFinset (Finset.univ : Finset (Fin N)) := rfl
/-- Polar constellation symbol $x = r e^{j\theta}$. -/
noncomputable def polarPoint (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
lemma polarPoint_def (r θ : ℝ) :
    polarPoint r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl
/-- Uniform average symbol energy $\mathbb{E}_X\{|x|^2\}$. -/
noncomputable def constellationAvgPower {M : ℕ} (x : Fin M → ℂ) : ℝ :=
  (∑ k : Fin M, ‖x k‖ ^ 2) / (M : ℝ)
lemma constellationAvgPower_def {M : ℕ} (x : Fin M → ℂ) :
    constellationAvgPower x = (∑ k : Fin M, ‖x k‖ ^ 2) / (M : ℝ) := rfl
/-- Uniform fourth-order symbol moment $\mathbb{E}_X\{|x|^4\}$. -/
noncomputable def constellationFourthMoment {M : ℕ} (x : Fin M → ℂ) : ℝ :=
  (∑ k : Fin M, ‖x k‖ ^ 4) / (M : ℝ)
lemma constellationFourthMoment_def {M : ℕ} (x : Fin M → ℂ) :
    constellationFourthMoment x = (∑ k : Fin M, ‖x k‖ ^ 4) / (M : ℝ) := rfl
/-- Peak-to-average power ratio $\mathrm{PAPR}(x)$ (`0` when `M = 0`). -/
noncomputable def constellationPAPR {M : ℕ} (x : Fin M → ℂ) : ℝ :=
  if hM : M = 0 then 0 else Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM)))
    (fun k ↦ ‖x k‖ ^ 2) / constellationAvgPower x
lemma constellationPAPR_def {M : ℕ} (x : Fin M → ℂ) : constellationPAPR x =
    if hM : M = 0 then 0 else Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM)))
      (fun k ↦ ‖x k‖ ^ 2) / constellationAvgPower x := rfl
/-- Diode series resistance $R_s = 1\,\Omega$. -/
def stdDiodeRs : ℝ := 1
/-- Diode second-order Taylor coefficient $k_2 = 0.0034$. -/
def stdDiodeK2 : ℝ := 0.0034
/-- Diode fourth-order Taylor coefficient $k_4 = 0.3829$. -/
def stdDiodeK4 : ℝ := 0.3829
/-- Nonlinear diode DC output $i_{\mathrm{DC}}(h_n)$ (`Eq. (2)`). -/
noncomputable def diodeDC {M : ℕ} (k₀ k₂ k₄ Rₛ ρ δ : ℝ) (h : ℂ) (x : Fin M → ℂ) : ℝ :=
  k₀ + k₂ * Rₛ * (1 - ρ) * (‖h‖ ^ 2 * constellationAvgPower x) +
    (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * (‖h‖ ^ 4 * constellationFourthMoment x) *
      Real.exp (-(2 / 3 : ℝ) * δ)
lemma diodeDC_def {M : ℕ} (k₀ k₂ k₄ Rₛ ρ δ : ℝ) (h : ℂ) (x : Fin M → ℂ) :
    diodeDC k₀ k₂ k₄ Rₛ ρ δ h x = k₀ + k₂ * Rₛ * (1 - ρ) * (‖h‖ ^ 2 * constellationAvgPower x) +
      (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * (‖h‖ ^ 4 * constellationFourthMoment x) *
        Real.exp (-(2 / 3 : ℝ) * δ) := rfl
/-- Instantaneous DIMI $I(X;Y)_{h_n}$ (`Eq. (3)`) with denominator $2\rho N_0$. -/
noncomputable def dimiInstantaneous {M : ℕ} (ρ N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ)
    (μN : Measure ℂ) : ℝ := Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * ∑ k : Fin M, ∫ η : ℂ,
  Real.logb 2 (∑ i : Fin M, Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η -
    (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 - ‖η‖ ^ 2) / (2 * ρ * N₀)))) ∂μN
lemma dimiInstantaneous_def {M : ℕ} (ρ N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ) (μN : Measure ℂ) :
    dimiInstantaneous ρ N₀ h x μN = Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * ∑ k : Fin M, ∫ η : ℂ,
      Real.logb 2 (∑ i : Fin M, Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η -
        (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 - ‖η‖ ^ 2) / (2 * ρ * N₀)))) ∂μN := rfl
/-- Unscaled-denominator instantaneous DIMI (`Appendix_A.tex:19`) with denominator $2 N_0$. -/
noncomputable def dimiInstantaneousUnscaled {M : ℕ} (ρ N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ)
    (μN : Measure ℂ) : ℝ := Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * ∑ k : Fin M, ∫ η : ℂ,
  Real.logb 2 (∑ i : Fin M, Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η -
    (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 - ‖η‖ ^ 2) / (2 * N₀)))) ∂μN
lemma dimiInstantaneousUnscaled_def {M : ℕ} (ρ N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ)
    (μN : Measure ℂ) : dimiInstantaneousUnscaled ρ N₀ h x μN =
    Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * ∑ k : Fin M, ∫ η : ℂ, Real.logb 2 (∑ i : Fin M,
      Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
        ‖η‖ ^ 2) / (2 * N₀)))) ∂μN := rfl
/-- Intermediate Bhattacharyya expression after expectation over noise (`Appendix_A.tex:43`). -/
noncomputable def bhattacharyyaInstantaneousUnscaled {M : ℕ} (ρ N₀ : ℝ) (h : ℂ)
    (x : Fin M → ℂ) : ℝ := Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * ∑ k : Fin M,
  Real.logb 2 (∑ i : Fin M, Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀))))
lemma bhattacharyyaInstantaneousUnscaled_def {M : ℕ} (ρ N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ) :
    bhattacharyyaInstantaneousUnscaled ρ N₀ h x = Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) *
      ∑ k : Fin M, Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀)))) := rfl
/-- Intermediate Bhattacharyya expression in the $2\rho N_0$ normalization of `Eq. (3)`. -/
noncomputable def bhattacharyyaInstantaneous {M : ℕ} (ρ N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ) : ℝ :=
  bhattacharyyaInstantaneousUnscaled ρ (ρ * N₀) h x
lemma bhattacharyyaInstantaneous_def {M : ℕ} (ρ N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ) :
    bhattacharyyaInstantaneous ρ N₀ h x = bhattacharyyaInstantaneousUnscaled ρ (ρ * N₀) h x := rfl
/-- Closed-form analytical Bhattacharyya rate bound (`Eq. (6)`, `Appendix_A.tex:53`). -/
noncomputable def closedFormRateBoundUnscaled {M : ℕ} (ρ N₀ avgChannelSq : ℝ)
    (x : Fin M → ℂ) : ℝ := Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * ∑ k : Fin M,
  Real.logb 2 (∑ i : Fin M, Real.exp (-((ρ * avgChannelSq * ‖x k - x i‖ ^ 2) / (2 * N₀))))
lemma closedFormRateBoundUnscaled_def {M : ℕ} (ρ N₀ avgChannelSq : ℝ) (x : Fin M → ℂ) :
    closedFormRateBoundUnscaled ρ N₀ avgChannelSq x = Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) *
      ∑ k : Fin M, Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * avgChannelSq * ‖x k - x i‖ ^ 2) / (2 * N₀)))) := rfl
/-- Closed-form analytical Bhattacharyya rate bound in the $2\rho N_0$ normalization. -/
noncomputable def closedFormRateBound {M : ℕ} (ρ N₀ avgChannelSq : ℝ) (x : Fin M → ℂ) : ℝ :=
  closedFormRateBoundUnscaled ρ (ρ * N₀) avgChannelSq x
lemma closedFormRateBound_def {M : ℕ} (ρ N₀ avgChannelSq : ℝ) (x : Fin M → ℂ) :
    closedFormRateBound ρ N₀ avgChannelSq x =
      closedFormRateBoundUnscaled ρ (ρ * N₀) avgChannelSq x := rfl
/-- Design signal-to-noise ratio $\gamma_d = \rho / (2 N_0)$ (`System_model.tex:119`). -/
noncomputable def designSNR (ρ N₀ : ℝ) : ℝ := ρ / (2 * N₀)
lemma designSNR_def (ρ N₀ : ℝ) : designSNR ρ N₀ = ρ / (2 * N₀) := rfl
/-- Average fading signal-to-noise ratio $\gamma = \mathbb{E}\{|h_n|^2\}\gamma_d$. -/
noncomputable def avgFadingSNR (avgChannelSq ρ N₀ : ℝ) : ℝ := avgChannelSq * designSNR ρ N₀
lemma avgFadingSNR_def (avgChannelSq ρ N₀ : ℝ) :
    avgFadingSNR avgChannelSq ρ N₀ = avgChannelSq * designSNR ρ N₀ := rfl
/-- Rate-energy region $\{(\mathcal{R},\mathcal{I}) : \mathcal{R} \le \bar{R},\;
\mathcal{I} \le \bar{I}\}$ (`Eq. (4)`). -/
def rateEnergyRegion (avgRate avgCurrent : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | p.1 ≤ avgRate ∧ p.2 ≤ avgCurrent }
@[simp] theorem mem_rateEnergyRegion_iff {avgRate avgCurrent : ℝ} {p : ℝ × ℝ} :
    p ∈ rateEnergyRegion avgRate avgCurrent ↔ p.1 ≤ avgRate ∧ p.2 ≤ avgCurrent := Iff.rfl
/-- Union of rate-energy regions over a family `S` of modulation designs. -/
def achievableRERegion {ι : Type*} (S : Set ι) (avgRate avgCurrent : ι → ℝ) : Set (ℝ × ℝ) :=
  ⋃ i ∈ S, rateEnergyRegion (avgRate i) (avgCurrent i)
theorem mem_achievableRERegion_iff {ι : Type*} {S : Set ι} {avgRate avgCurrent : ι → ℝ}
    {p : ℝ × ℝ} : p ∈ achievableRERegion S avgRate avgCurrent ↔
      ∃ i ∈ S, p.1 ≤ avgRate i ∧ p.2 ≤ avgCurrent i := by
  simp only [achievableRERegion, Set.mem_iUnion, mem_rateEnergyRegion_iff, exists_prop]
/-- Exact PS-SWIPT rate-energy region (`Eq. (4)`) under channel law `μH` and noise law `μN`. -/
noncomputable def swiptRERegion {M : ℕ} (μH μN : Measure ℂ)
    (k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ) (x : Fin M → ℂ) : Set (ℝ × ℝ) :=
  rateEnergyRegion (∫ h : ℂ, dimiInstantaneousUnscaled ρ N₀ h x μN ∂μH)
    (∫ h : ℂ, diodeDC k₀ k₂ k₄ Rₛ ρ δ h x ∂μH)
/-- Closed-form upper-bound PS-SWIPT rate-energy region using `closedFormRateBoundUnscaled`. -/
noncomputable def swiptClosedFormRERegion {M : ℕ} (μH : Measure ℂ)
    (k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ) (x : Fin M → ℂ) : Set (ℝ × ℝ) :=
  rateEnergyRegion (closedFormRateBoundUnscaled ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) x)
    (∫ h : ℂ, diodeDC k₀ k₂ k₄ Rₛ ρ δ h x ∂μH)
/-- Polar constellation vector $x_k = r_k e^{j\theta_k}$ (`System_model.tex:56`). -/
noncomputable def polarConstellation {M : ℕ} (r θ : Fin M → ℝ) : Fin M → ℂ :=
  fun k ↦ polarPoint (r k) (θ k)
lemma polarConstellation_apply {M : ℕ} (r θ : Fin M → ℝ) (k : Fin M) :
    polarConstellation r θ k = polarPoint (r k) (θ k) := rfl
/-- Feasibility predicate for the dual-objective problem $\mathcal{P}_1^S$ (`Eq. (5)`). -/
structure IsFeasibleP1 (M : ℕ) (paprMax δ : ℝ) (r θ : Fin M → ℝ) : Prop where
  amp_nonneg : ∀ k : Fin M, 0 ≤ r k
  delta_nonneg : 0 ≤ δ
  delta_le_half_pi : δ ≤ Real.pi / 2
  phase_bounds : ∀ k : Fin M, -δ ≤ θ k ∧ θ k ≤ δ
  phase_attains_max : ∃ k : Fin M, θ k = δ
  phase_attains_min : ∃ k : Fin M, θ k = -δ
  unit_avg_power : constellationAvgPower (polarConstellation r θ) = 1
  papr_le : constellationPAPR (polarConstellation r θ) ≤ paprMax
/-- Feasibility predicate for $\mathcal{P}_2^S(\epsilon)$ (`Eq. (7)`). -/
def IsFeasibleP2 (M : ℕ) (paprMax ε : ℝ) (avgCurrent : ℝ → (Fin M → ℂ) → ℝ)
    (δ : ℝ) (r θ : Fin M → ℝ) : Prop :=
  IsFeasibleP1 M paprMax δ r θ ∧ ε ≤ avgCurrent δ (polarConstellation r θ)
/-- Feasible design-variable set $\{(\delta, r, \theta) : \mathrm{IsFeasibleP1}\}$ (`Eq. (5)`). -/
def feasibleSetP1 (M : ℕ) (paprMax : ℝ) : Set (ℝ × (Fin M → ℝ) × (Fin M → ℝ)) :=
  { u | IsFeasibleP1 M paprMax u.1 u.2.1 u.2.2 }
/-- Two-objective minimization vector $(-\bar{R}, -\bar{I})$ for $\mathcal{P}_1^S$. -/
noncomputable def reMinObjective (M : ℕ) (objectiveRate avgCurrent : ℝ → (Fin M → ℂ) → ℝ)
    (u : ℝ × (Fin M → ℝ) × (Fin M → ℝ)) : Fin 2 → ℝ :=
  ![-objectiveRate u.1 (polarConstellation u.2.1 u.2.2),
    -avgCurrent u.1 (polarConstellation u.2.1 u.2.2)]
/-- $\epsilon$-constraint feasible set (`Multiobjective.epsilonConstraintSet`) (`Eq. (7)`). -/
noncomputable def epsilonConstraintSetP2 (M : ℕ) (paprMax ε : ℝ)
    (objectiveRate avgCurrent : ℝ → (Fin M → ℂ) → ℝ) : Set (ℝ × (Fin M → ℝ) × (Fin M → ℝ)) :=
  PaperLib.Optimization.Multiobjective.epsilonConstraintSet
    (feasibleSetP1 M paprMax) (reMinObjective M objectiveRate avgCurrent) 0 ![0, -ε]

/-- Zero-mean integrable complex noise distribution on `ℂ`. -/
structure IsZeroMeanComplexNoise (μN : Measure ℂ) : Prop where
  isProb : IsProbabilityMeasure μN
  integrable_id : Integrable id μN
  integral_eq_zero : ∫ η : ℂ, η ∂μN = 0

end Papers.arxiv_2509_07610
