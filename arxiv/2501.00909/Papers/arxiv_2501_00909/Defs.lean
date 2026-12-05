module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnan Xia, Cunhua Pan, Hong Ren, Zhiyuan
   Yu, Yasheng Jin, Jiangzhou Wang, "RIS-Aided Integrated Sensing and Communication Systems
   under Dual-polarized Channels", arXiv:2501.00909 (v1), https://arxiv.org/abs/2501.00909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Dual-Polarized RIS-Aided ISAC System Model Definitions

Core matrix, channel, radar-sensing, communication-rate, and optimization-problem definitions for
the dual-polarized (DP) reconfigurable intelligent surface (RIS)-aided integrated sensing and
communication (ISAC) system.

## Main declarations

* `dpBlockMatrix`, `dpBlockOfMatrix`, `dpRisMatrix`: 2×2 polarization-block matrices and the
  diagonal DP RIS phase-shift matrix `Φ`.
* `vertSelect`, `horizSelect`: DP transmit polarization selection matrices `E₁`, `E₂`.
* `steeringVec`, `targetResponse`: uniform linear array steering vector and point-target response.
* `ricianDpChannelG`, `ricianDpChannelHr`, `effectiveChannel`: Rician DP channels and cascaded
  direct-plus-RIS channel `H_k = H_{d,k} + H_{r,k} Φ G`.
* `totalTransmitPower`, `interferenceNoiseCov`, `sumRateBit`, `sumRateNat`: power,
  interference-plus-noise covariance, and achievable sum-rate metrics.
* `radarSnr₁`, `radarSnr₂`, `IsP1Feasible`: sensing SNR metrics and joint feasibility predicate
  for problem `(P1)`.

## Source correspondence

* `isac_polarization.tex` (`arXiv:2501.00909v1`), Sections II–III (lines 174–393,
  compiled Eqs. (1)–(24e)).
-/

public section

namespace Papers.arxiv_2501_00909

open Complex Matrix
open scoped Matrix ComplexOrder

section BlockMatrices


/-- Assemble a `2 × 2` polarization block matrix from four `m × n` submatrices. -/
def dpBlockMatrix {m n : Type*} (M : Fin 2 → Fin 2 → Matrix m n ℂ) :
    Matrix (Fin 2 × m) (Fin 2 × n) ℂ :=
  Matrix.of fun (p, i) (q, j) ↦ M p q i j

@[simp]
lemma dpBlockMatrix_apply {m n : Type*} (M : Fin 2 → Fin 2 → Matrix m n ℂ)
    (p q : Fin 2) (i : m) (j : n) :
    dpBlockMatrix M (p, i) (q, j) = M p q i j := by
  rfl

/-- Extract the `(p, q)` polarization block from a `2 × 2` block matrix. -/
def dpBlockOfMatrix {m n : Type*} (A : Matrix (Fin 2 × m) (Fin 2 × n) ℂ) (p q : Fin 2) :
    Matrix m n ℂ :=
  Matrix.of fun i j ↦ A (p, i) (q, j)

@[simp]
lemma dpBlockOfMatrix_apply {m n : Type*} (A : Matrix (Fin 2 × m) (Fin 2 × n) ℂ)
    (p q : Fin 2) (i : m) (j : n) :
    dpBlockOfMatrix A p q i j = A (p, i) (q, j) := by
  rfl

@[simp]
lemma dpBlockOfMatrix_dpBlockMatrix {m n : Type*} (M : Fin 2 → Fin 2 → Matrix m n ℂ)
    (p q : Fin 2) : dpBlockOfMatrix (dpBlockMatrix M) p q = M p q := by
  ext i j
  simp

@[simp]
lemma dpBlockMatrix_dpBlockOfMatrix {m n : Type*} (A : Matrix (Fin 2 × m) (Fin 2 × n) ℂ) :
    dpBlockMatrix (dpBlockOfMatrix A) = A := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp

lemma dpBlockMatrix_mul {m k n : Type*} [Fintype k]
    (A : Fin 2 → Fin 2 → Matrix m k ℂ) (B : Fin 2 → Fin 2 → Matrix k n ℂ) :
    dpBlockMatrix A * dpBlockMatrix B =
      dpBlockMatrix fun p r ↦ ∑ q : Fin 2, A p q * B q r := by
  ext ⟨p, i⟩ ⟨r, j⟩
  simp only [Matrix.mul_apply, dpBlockMatrix_apply, Fintype.sum_prod_type, Matrix.sum_apply]

lemma dpBlockMatrix_conjTranspose {m n : Type*} (A : Fin 2 → Fin 2 → Matrix m n ℂ) :
    (dpBlockMatrix A)ᴴ = dpBlockMatrix fun p q ↦ (A q p)ᴴ := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp

lemma dpBlockMatrix_trace {m : Type*} [Fintype m] (A : Fin 2 → Fin 2 → Matrix m m ℂ) :
    (dpBlockMatrix A).trace = ∑ p : Fin 2, (A p p).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, dpBlockMatrix_apply, Fintype.sum_prod_type]

/-- Assemble a `2 × (2 * n)` dual-polarized UE-side channel matrix from `1 × n` row vectors. -/
def dpRowBlock {n : ℕ} (h : Fin 2 → Fin 2 → Fin n → ℂ) :
    Matrix (Fin 2) (Fin 2 × Fin n) ℂ :=
  Matrix.of fun p (q, j) ↦ h p q j

@[simp]
lemma dpRowBlock_apply {n : ℕ} (h : Fin 2 → Fin 2 → Fin n → ℂ)
    (p q : Fin 2) (j : Fin n) :
    dpRowBlock h p (q, j) = h p q j := by
  rfl

/-- DP RIS phase-shift matrix `Φ = [[Φ_vv, Φ_vh], [Φ_hv, Φ_hh]]` with diagonal `L × L` blocks
from the aggregated `4L`-vector `φ : (Fin 2 × Fin 2) × Fin L → ℂ` (Eq. (12), line 296). -/
def dpRisMatrix {L : ℕ} (φ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ :=
  dpBlockMatrix fun p q ↦ Matrix.diagonal fun l ↦ φ ((p, q), l)

@[simp]
lemma dpRisMatrix_apply_same {L : ℕ} (φ : (Fin 2 × Fin 2) × Fin L → ℂ)
    (p q : Fin 2) (l : Fin L) :
    dpRisMatrix φ (p, l) (q, l) = φ ((p, q), l) := by
  simp [dpRisMatrix]

@[simp]
lemma dpRisMatrix_apply {L : ℕ} (φ : (Fin 2 × Fin 2) × Fin L → ℂ)
    (p q : Fin 2) (l₁ l₂ : Fin L) :
    dpRisMatrix φ (p, l₁) (q, l₂) = if l₁ = l₂ then φ ((p, q), l₁) else 0 := by
  simp [dpRisMatrix, Matrix.diagonal_apply]

/-- Unit-modulus feasibility constraint `|φ_j| = 1` for every entry of the DP RIS phase vector
(Eq. (24e), label `P1_d`, line 387). -/
def IsUnitModulus {L : ℕ} (φ : (Fin 2 × Fin 2) × Fin L → ℂ) : Prop :=
  ∀ j, ‖φ j‖ = 1

@[simp]
lemma isUnitModulus_iff {L : ℕ} (φ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    IsUnitModulus φ ↔ ∀ j, ‖φ j‖ = 1 := Iff.rfl

/-- Polar parameterization `a_j exp(i θ_j)` of the DP RIS reflection coefficients. -/
noncomputable def dpRisPolar {L : ℕ} (amp θ : (Fin 2 × Fin 2) × Fin L → ℝ) :
    (Fin 2 × Fin 2) × Fin L → ℂ :=
  fun j ↦ (amp j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))

@[simp]
lemma dpRisPolar_apply {L : ℕ} (amp θ : (Fin 2 × Fin 2) × Fin L → ℝ)
    (j : (Fin 2 × Fin 2) × Fin L) :
    dpRisPolar amp θ j = (amp j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) := by
  rfl

lemma isUnitModulus_dpRisPolar_one {L : ℕ} (θ : (Fin 2 × Fin 2) × Fin L → ℝ) :
    IsUnitModulus (dpRisPolar (fun _ ↦ 1) θ) := by
  intro j
  rw [dpRisPolar_apply, Complex.ofReal_one, one_mul, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ j)

end BlockMatrices

section SensingAndChannels

/-- Vertical polarization extraction matrix `E₁ = [I_{N_t}, 0_{N_t}]`
(Eq. (17), label `EvEh`, line 339). -/
def vertSelect (N_t : ℕ) : Matrix (Fin N_t) (Fin 2 × Fin N_t) ℂ :=
  Matrix.of fun i (p, j) ↦ if p = 0 ∧ i = j then 1 else 0

/-- Horizontal polarization extraction matrix `E₂ = [0_{N_t}, I_{N_t}]` (repaired from the literal
`1_{N_t}` typo in Eq. (17), label `EvEh`, line 339). -/
def horizSelect (N_t : ℕ) : Matrix (Fin N_t) (Fin 2 × Fin N_t) ℂ :=
  Matrix.of fun i (p, j) ↦ if p = 1 ∧ i = j then 1 else 0

@[simp]
lemma vertSelect_apply (N_t : ℕ) (i : Fin N_t) (p : Fin 2) (j : Fin N_t) :
    vertSelect N_t i (p, j) = if p = 0 ∧ i = j then 1 else 0 := by
  rfl

@[simp]
lemma horizSelect_apply (N_t : ℕ) (i : Fin N_t) (p : Fin 2) (j : Fin N_t) :
    horizSelect N_t i (p, j) = if p = 1 ∧ i = j then 1 else 0 := by
  rfl

lemma vertSelect_mul_conjTranspose (N_t : ℕ) :
    vertSelect N_t * (vertSelect N_t)ᴴ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Matrix.conjTranspose_apply, vertSelect_apply, Matrix.one_apply]

lemma horizSelect_mul_conjTranspose (N_t : ℕ) :
    horizSelect N_t * (horizSelect N_t)ᴴ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Matrix.conjTranspose_apply, horizSelect_apply, Matrix.one_apply]

lemma vertSelect_mul_horizSelect_conjTranspose (N_t : ℕ) :
    vertSelect N_t * (horizSelect N_t)ᴴ = 0 := by
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [vertSelect_apply, horizSelect_apply]

lemma vertSelect_proj_add_horizSelect_proj (N_t : ℕ) :
    (vertSelect N_t)ᴴ * vertSelect N_t + (horizSelect N_t)ᴴ * horizSelect N_t = 1 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, vertSelect_apply,
    horizSelect_apply, Matrix.one_apply, Prod.mk.injEq]
  fin_cases p <;> fin_cases q <;> simp
  · simp only [@eq_comm (Fin N_t) j i]
  · simp only [@eq_comm (Fin N_t) j i]

/-- Uniform linear array steering vector `a_N(θ)` with element spacing `d` and wavelength `lam`
(Eq. (19), label `steervector`, line 350). -/
noncomputable def steeringVec (N : ℕ) (d lam θ : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (-Complex.I * (2 * Real.pi * d * (n : ℝ) * Real.sin θ / lam : ℂ))

@[simp]
lemma steeringVec_apply (N : ℕ) (d lam θ : ℝ) (n : Fin N) :
    steeringVec N d lam θ n =
      Complex.exp (-Complex.I * (2 * Real.pi * d * (n : ℝ) * Real.sin θ / lam : ℂ)) := by
  rfl

lemma norm_steeringVec_apply (N : ℕ) (d lam θ : ℝ) (n : Fin N) :
    ‖steeringVec N d lam θ n‖ = 1 := by
  have harg :
      -Complex.I * (2 * Real.pi * d * (n : ℝ) * Real.sin θ / lam : ℂ) =
        ((-(2 * Real.pi * d * (n : ℝ) * Real.sin θ / lam) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [steeringVec_apply, harg, Complex.norm_exp_ofReal_mul_I]

/-- Rank-one point target response matrix `A_m = a_{N_r}(θ) a_{N_t}(θ)ᴴ`
(Eq. (18), lines 342–347). -/
noncomputable def targetResponse (N_r N_t : ℕ) (d lam θ : ℝ) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  Matrix.vecMulVec (steeringVec N_r d lam θ) (star (steeringVec N_t d lam θ))

@[simp]
lemma targetResponse_apply (N_r N_t : ℕ) (d lam θ : ℝ) (i : Fin N_r) (j : Fin N_t) :
    targetResponse N_r N_t d lam θ i j =
      steeringVec N_r d lam θ i * star (steeringVec N_t d lam θ j) := by
  rfl

/-- Rician LoS weight `ω_L = √(ω / (ω + 1))` (Eq. (9), label `Gchannel`, line 261). -/
noncomputable def ricianLosWeight (ω : ℝ) : ℝ := Real.sqrt (ω / (ω + 1))

/-- Rician NLoS weight `ω_N = √(1 / (ω + 1))` (Eq. (9), label `Gchannel`, line 261). -/
noncomputable def ricianNlosWeight (ω : ℝ) : ℝ := Real.sqrt (1 / (ω + 1))

lemma ricianLosWeight_sq_add_nlosWeight_sq {ω : ℝ} (hω : 0 ≤ ω) :
    ricianLosWeight ω ^ 2 + ricianNlosWeight ω ^ 2 = 1 := by
  have hden : 0 < ω + 1 := by linarith
  rw [ricianLosWeight, ricianNlosWeight, Real.sq_sqrt (div_nonneg hω hden.le),
    Real.sq_sqrt (div_nonneg zero_le_one hden.le), ← add_div, div_self hden.ne']

/-- Rician DP BS-to-RIS channel `G` parameterized by XPD parameters `β_LoS, β_NLoS`
(Eq. (9), label `Gchannel`, lines 253–261). -/
noncomputable def ricianDpChannelG {L N_t : ℕ} (ω β_LoS β_NLoS : ℝ)
    (G_LoS G_NLoS : Matrix (Fin L) (Fin N_t) ℂ) : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ :=
  dpBlockMatrix fun p q ↦
    let cL := if p = q then Real.sqrt (1 - β_LoS) else Real.sqrt β_LoS
    let cN := if p = q then Real.sqrt (1 - β_NLoS) else Real.sqrt β_NLoS
    ((ricianLosWeight ω * cL : ℝ) : ℂ) • G_LoS +
      ((ricianNlosWeight ω * cN : ℝ) : ℂ) • G_NLoS

/-- Rician DP RIS-to-UE channel `H_{r,k}` parameterized by XPD parameters
(Eq. (11), label `hchannel`, lines 282–290). -/
noncomputable def ricianDpChannelHr {L : ℕ} (ω β_LoS β_NLoS : ℝ)
    (h_LoS h_NLoS : Fin L → ℂ) : Matrix (Fin 2) (Fin 2 × Fin L) ℂ :=
  dpRowBlock fun p q l ↦
    let cL := if p = q then Real.sqrt (1 - β_LoS) else Real.sqrt β_LoS
    let cN := if p = q then Real.sqrt (1 - β_NLoS) else Real.sqrt β_NLoS
    ((ricianLosWeight ω * cL : ℝ) : ℂ) * h_LoS l +
      ((ricianNlosWeight ω * cN : ℝ) : ℂ) * h_NLoS l

/-- Effective cascaded DP BS-to-UE channel `H_k = H_{d,k} + H_{r,k} Φ G`
(Eq. (3), label `dpchannel`, line 206). -/
def effectiveChannel {N_t L : ℕ} (H_d : Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (Φ : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ) : Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ :=
  H_d + H_r * Φ * G

lemma effectiveChannel_def {N_t L : ℕ} (H_d : Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (Φ : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ) :
    effectiveChannel H_d H_r Φ G = H_d + H_r * Φ * G := by
  rfl

lemma ricianLosWeight_def (ω : ℝ) :
    ricianLosWeight ω = Real.sqrt (ω / (ω + 1)) := by
  rfl

lemma ricianNlosWeight_def (ω : ℝ) :
    ricianNlosWeight ω = Real.sqrt (1 / (ω + 1)) := by
  rfl

lemma ricianDpChannelG_def {L N_t : ℕ} (ω β_LoS β_NLoS : ℝ)
    (G_LoS G_NLoS : Matrix (Fin L) (Fin N_t) ℂ) :
    ricianDpChannelG ω β_LoS β_NLoS G_LoS G_NLoS =
      dpBlockMatrix fun p q ↦
        let cL := if p = q then Real.sqrt (1 - β_LoS) else Real.sqrt β_LoS
        let cN := if p = q then Real.sqrt (1 - β_NLoS) else Real.sqrt β_NLoS
        ((ricianLosWeight ω * cL : ℝ) : ℂ) • G_LoS +
          ((ricianNlosWeight ω * cN : ℝ) : ℂ) • G_NLoS := by
  rfl

lemma ricianDpChannelHr_def {L : ℕ} (ω β_LoS β_NLoS : ℝ)
    (h_LoS h_NLoS : Fin L → ℂ) :
    ricianDpChannelHr ω β_LoS β_NLoS h_LoS h_NLoS =
      dpRowBlock fun p q l ↦
        let cL := if p = q then Real.sqrt (1 - β_LoS) else Real.sqrt β_LoS
        let cN := if p = q then Real.sqrt (1 - β_NLoS) else Real.sqrt β_NLoS
        ((ricianLosWeight ω * cL : ℝ) : ℂ) * h_LoS l +
          ((ricianNlosWeight ω * cN : ℝ) : ℂ) * h_NLoS l := by
  rfl

end SensingAndChannels

section ProblemFormulation

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Total transmit power `∑_k tr(F_k F_kᴴ) = ∑_k ‖F_k‖_F²`
(Eqs. (2) and (24d), label `P1_c`, lines 198 and 386). -/
noncomputable def totalTransmitPower {K N_t : ℕ}
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) : ℝ :=
  ∑ k, ‖F k‖ ^ 2

lemma totalTransmitPower_eq_sum_re_trace {K N_t : ℕ}
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    totalTransmitPower F = ∑ k, (F k * (F k)ᴴ).trace.re := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_mul_comm, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

/-- Interference-plus-noise covariance matrix `J_k = σ_k² I₂ + ∑_{i ≠ k} H_k F_i F_iᴴ H_kᴴ`
for user `k` (Section III-A). -/
def interferenceNoiseCov {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((σ k ^ 2 : ℝ) : ℂ) • 1 +
    ∑ i ∈ Finset.univ.erase k, (H k * F i) * (H k * F i)ᴴ

/-- Total received signal-plus-noise covariance `B_k = σ_k² I₂ + ∑_i H_k F_i F_iᴴ H_kᴴ`
at user `k`. -/
def totalReceivedCov {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((σ k ^ 2 : ℝ) : ℂ) • 1 + ∑ i, (H k * F i) * (H k * F i)ᴴ

lemma totalReceivedCov_eq_interferenceNoiseCov_add {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) :
    totalReceivedCov H F σ k =
      interferenceNoiseCov H F σ k + (H k * F k) * (H k * F k)ᴴ := by
  simp only [totalReceivedCov, interferenceNoiseCov, add_assoc]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (H k * F i) * (H k * F i)ᴴ)
    (Finset.mem_univ k), add_comm]

lemma interferenceNoiseCov_posDef {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    {σ : Fin K → ℝ} {k : Fin K} (hσ : 0 < σ k) :
    (interferenceNoiseCov H F σ k).PosDef := by
  have h1 : (((σ k ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have h2 : (∑ i ∈ Finset.univ.erase k, (H k * F i) * (H k * F i)ᴴ).PosSemidef := by
    refine Finset.sum_induction (fun i ↦ (H k * F i) * (H k * F i)ᴴ)
      (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
      fun i _ ↦ Matrix.posSemidef_self_mul_conjTranspose _
  exact h1.add_posSemidef h2

lemma totalReceivedCov_posDef {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    {σ : Fin K → ℝ} {k : Fin K} (hσ : 0 < σ k) :
    (totalReceivedCov H F σ k).PosDef := by
  rw [totalReceivedCov_eq_interferenceNoiseCov_add]
  exact (interferenceNoiseCov_posDef H F hσ).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose _)

/-- Natural-logarithm achievable rate `ln det(I₂ + H_k F_k F_kᴴ H_kᴴ J_k⁻¹)` for user `k`. -/
noncomputable def userRateNat {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.log
    ((1 + (H k * F k) * (H k * F k)ᴴ * (interferenceNoiseCov H F σ k)⁻¹).det).re

/-- Base-2 achievable rate `log₂ det(I₂ + H_k F_k F_kᴴ H_kᴴ J_k⁻¹)` for user `k`
(Eq. (15), label `sumrate`, line 324). -/
noncomputable def userRateBit {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2
    ((1 + (H k * F k) * (H k * F k)ᴴ * (interferenceNoiseCov H F σ k)⁻¹).det).re

/-- System achievable sum rate in nats/s/Hz. -/
noncomputable def sumRateNat {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) : ℝ :=
  ∑ k, userRateNat H F σ k

/-- System achievable sum rate in bits/s/Hz (Eq. (15), label `sumrate`, line 324). -/
noncomputable def sumRateBit {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) : ℝ :=
  ∑ k, userRateBit H F σ k

lemma sumRateBit_eq_sumRateNat_div_log_two {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) :
    sumRateBit H F σ = sumRateNat H F σ / Real.log 2 := by
  simp only [sumRateBit, userRateBit, sumRateNat, userRateNat, Real.logb, Finset.sum_div]

/-- Radar SNR `γ₁` for target 1 illuminated by vertical polarization
(Eq. (22), lines 364–370). -/
noncomputable def radarSnr₁ {K N_t N_r : ℕ} (V₁ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ_r : ℝ) : ℝ :=
  (∑ k, (((V₁ * vertSelect N_t)ᴴ * (V₁ * vertSelect N_t) * (F k * (F k)ᴴ)).trace).re) /
    σ_r ^ 2

/-- Radar SNR `γ₂` for target 2 illuminated by horizontal polarization (Eq. (23), line 374). -/
noncomputable def radarSnr₂ {K N_t N_r : ℕ} (V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ_r : ℝ) : ℝ :=
  (∑ k, (((V₂ * horizSelect N_t)ᴴ * (V₂ * horizSelect N_t) * (F k * (F k)ᴴ)).trace).re) /
    σ_r ^ 2

lemma radarSnr₁_eq_sum_norm_sq {K N_t N_r : ℕ}
    (V₁ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ_r : ℝ) :
    radarSnr₁ V₁ F σ_r = (∑ k, ‖V₁ * vertSelect N_t * F k‖ ^ 2) / σ_r ^ 2 := by
  unfold radarSnr₁
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let M := V₁ * vertSelect N_t
  have hM : (M * F k)ᴴ = (F k)ᴴ * Mᴴ := Matrix.conjTranspose_mul M (F k)
  have htr : (Mᴴ * M * (F k * (F k)ᴴ)).trace = ((M * F k)ᴴ * (M * F k)).trace := by
    calc
      (Mᴴ * M * (F k * (F k)ᴴ)).trace
          = ((Mᴴ * (M * F k)) * (F k)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((F k)ᴴ * (Mᴴ * (M * F k))).trace := Matrix.trace_mul_comm _ _
      _ = ((M * F k)ᴴ * (M * F k)).trace := by rw [hM, ← Matrix.mul_assoc]
  rw [htr, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq]

lemma radarSnr₂_eq_sum_norm_sq {K N_t N_r : ℕ}
    (V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ_r : ℝ) :
    radarSnr₂ V₂ F σ_r = (∑ k, ‖V₂ * horizSelect N_t * F k‖ ^ 2) / σ_r ^ 2 := by
  unfold radarSnr₂
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let M := V₂ * horizSelect N_t
  have hM : (M * F k)ᴴ = (F k)ᴴ * Mᴴ := Matrix.conjTranspose_mul M (F k)
  have htr : (Mᴴ * M * (F k * (F k)ᴴ)).trace = ((M * F k)ᴴ * (M * F k)).trace := by
    calc
      (Mᴴ * M * (F k * (F k)ᴴ)).trace
          = ((Mᴴ * (M * F k)) * (F k)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((F k)ᴴ * (Mᴴ * (M * F k))).trace := Matrix.trace_mul_comm _ _
      _ = ((M * F k)ᴴ * (M * F k)).trace := by rw [hM, ← Matrix.mul_assoc]
  rw [htr, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq]

/-- Joint feasibility predicate for optimization problem `(P1)`
(Eqs. (24b)–(24e), labels `P1_radar1`–`P1_d`, lines 384–387). -/
def IsP1Feasible {K N_t N_r : ℕ} (L : ℕ)
    (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ) (σ_r P₀ γ₁_th γ₂_th : ℝ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (φ : (Fin 2 × Fin 2) × Fin L → ℂ) : Prop :=
  γ₁_th ≤ radarSnr₁ V₁ F σ_r ∧
    γ₂_th ≤ radarSnr₂ V₂ F σ_r ∧
    totalTransmitPower F ≤ P₀ ∧
    IsUnitModulus φ

lemma isP1Feasible_iff {K N_t N_r : ℕ} (L : ℕ)
    (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ) (σ_r P₀ γ₁_th γ₂_th : ℝ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (φ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    IsP1Feasible L V₁ V₂ σ_r P₀ γ₁_th γ₂_th F φ ↔
      γ₁_th ≤ radarSnr₁ V₁ F σ_r ∧
      γ₂_th ≤ radarSnr₂ V₂ F σ_r ∧
      totalTransmitPower F ≤ P₀ ∧
      IsUnitModulus φ := Iff.rfl

lemma totalTransmitPower_def {K N_t : ℕ} (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    totalTransmitPower F = ∑ k, ‖F k‖ ^ 2 := by
  rfl

lemma interferenceNoiseCov_def {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) :
    interferenceNoiseCov H F σ k = ((σ k ^ 2 : ℝ) : ℂ) • 1 +
      ∑ i ∈ Finset.univ.erase k, (H k * F i) * (H k * F i)ᴴ := by
  rfl

lemma totalReceivedCov_def {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) :
    totalReceivedCov H F σ k =
      ((σ k ^ 2 : ℝ) : ℂ) • 1 + ∑ i, (H k * F i) * (H k * F i)ᴴ := by
  rfl

lemma interferenceNoiseCov_isHermitian {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) : (interferenceNoiseCov H F σ k).IsHermitian := by
  rw [Matrix.IsHermitian, interferenceNoiseCov_def, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma totalReceivedCov_isHermitian {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) : (totalReceivedCov H F σ k).IsHermitian := by
  rw [totalReceivedCov_eq_interferenceNoiseCov_add]
  exact (interferenceNoiseCov_isHermitian H F σ k).add
    (Matrix.isHermitian_mul_conjTranspose_self _)

lemma userRateNat_def {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) :
    userRateNat H F σ k = Real.log
      ((1 + (H k * F k) * (H k * F k)ᴴ * (interferenceNoiseCov H F σ k)⁻¹).det).re := by
  rfl

lemma userRateBit_def {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) :
    userRateBit H F σ k = Real.logb 2
      ((1 + (H k * F k) * (H k * F k)ᴴ * (interferenceNoiseCov H F σ k)⁻¹).det).re := by
  rfl

lemma sumRateNat_def {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) : sumRateNat H F σ = ∑ k, userRateNat H F σ k := by
  rfl

lemma sumRateBit_def {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) : sumRateBit H F σ = ∑ k, userRateBit H F σ k := by
  rfl

lemma radarSnr₁_def {K N_t N_r : ℕ} (V₁ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ_r : ℝ) :
    radarSnr₁ V₁ F σ_r =
      (∑ k, (((V₁ * vertSelect N_t)ᴴ * (V₁ * vertSelect N_t) * (F k * (F k)ᴴ)).trace).re) /
        σ_r ^ 2 := by
  rfl

lemma radarSnr₂_def {K N_t N_r : ℕ} (V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ_r : ℝ) :
    radarSnr₂ V₂ F σ_r =
      (∑ k, (((V₂ * horizSelect N_t)ᴴ * (V₂ * horizSelect N_t) * (F k * (F k)ᴴ)).trace).re) /
        σ_r ^ 2 := by
  rfl

end ProblemFormulation

end Papers.arxiv_2501_00909
