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

public import PaperLib.Probability.RandomMatrix.KroneckerCapacity
public import PaperLib.Probability.RandomMatrix.KroneckerFixedPoint
public import Papers.arxiv_2510_20307.Defs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Ergodic Mutual Information and Central Limit Theorem for SIM-Assisted HMIMO

This module formalizes the channel scaling bridge from the dual-SIM Rayleigh fading model to the
canonical Kronecker random matrix framework, path-loss scaling laws for the coupled Kronecker
fixed-point equations and variance, the large-dimensional deterministic equivalent for ergodic
mutual information, the Gaussian central limit theorem and uniform variance stability bound,
closed-form isotropic unitary specializations, and a joint asymptotic non-vacuity witness.

## Main results

* `Papers.arxiv_2510_20307.mutualInfo_totalChannel_smul_eq_kroneckerLogDetMI`,
  `Papers.arxiv_2510_20307.integrable_mutualInfo_rayleighChannelLaw`,
  `Papers.arxiv_2510_20307.integral_mutualInfo_rayleighChannelLaw_eq`: exact channel scaling
  bridge and unconditional integrability of instantaneous mutual information under the scaled
  Rayleigh fading law `rayleighChannelLaw`.
* `Papers.arxiv_2510_20307.kroneckerFixedPoint_smul_left`,
  `Papers.arxiv_2510_20307.kroneckerGammaR_smul_left`,
  `Papers.arxiv_2510_20307.kroneckerGammaT_smul_left`,
  `Papers.arxiv_2510_20307.kroneckerDetEquiv_smul_left`,
  `Papers.arxiv_2510_20307.kroneckerVariance_smul_left`: exact path-loss scaling laws for the
  canonical Kronecker fixed-point system, squared-resolvent parameters, deterministic equivalent,
  and asymptotic variance.
* `Papers.arxiv_2510_20307.isKroneckerAsymptoticSchedule_sim`: derivation of a regular Kronecker
  asymptotic schedule from the SIM channel assumptions and uniform precoder/combiner norm and
  trace bounds.
* `Papers.arxiv_2510_20307.sim_emi_detEquiv_tendsto`,
  `Papers.arxiv_2510_20307.sim_emi_detEquiv_normalized_tendsto`,
  `Papers.arxiv_2510_20307.sim_emi_detEquiv_resolvent_char`: unnormalized and normalized ergodic
  mutual information convergence to the deterministic equivalent together with its positive
  resolvent characterization.
* `Papers.arxiv_2510_20307.sim_mutualInfo_clt`,
  `Papers.arxiv_2510_20307.sim_variance_uniform_pos`,
  `Papers.arxiv_2510_20307.sim_kroneckerVariance_char`: Gaussian central limit theorem for
  instantaneous mutual information, uniform positivity of the asymptotic variance, and explicit
  squared-resolvent characterization.
* `Papers.arxiv_2510_20307.sim_isotropic_detEquiv_eq`,
  `Papers.arxiv_2510_20307.sim_isotropic_emi_tendsto`,
  `Papers.arxiv_2510_20307.sim_isotropic_variance_eq`,
  `Papers.arxiv_2510_20307.sim_isotropic_clt`: closed-form ergodic mutual information and
  central limit theorem in the equal-dimension isotropic square unitary regime.
* `Papers.arxiv_2510_20307.sim_joint_asymptotic_witness`: unconditional joint non-vacuity
  witness satisfying all asymptotic and isotropic standing assumptions simultaneously.

## Source correspondence

* `arXiv:2510.20307v1`, ergodic mutual information deterministic equivalent, central limit
  theorem (`\label{th2,CLT}` and Appendix
  `\label{th2proof}`), and isotropic unitary specialization (`\label{MeanMIspecial}` and
  special-case CLT).

All definitions and theorems in this module are proved under standard Lean axioms; the asymptotic
EMI convergence and CLT results invoke the Kronecker deterministic equivalent and CLT theorems from
`PaperLib.Probability.RandomMatrix.KroneckerCapacity`.
-/

public section

namespace Papers.arxiv_2510_20307

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Channel Reduction, Integrability, and Path-Loss Scaling Bridge -/

private lemma continuous_mutualInfo_totalChannel {Nr Nt N M : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ) :
    Continuous (fun G_tilde : Matrix (Fin N) (Fin M) ℂ ↦
      mutualInfo ρ (totalChannel D RR RT P G_tilde)) := by
  simp_rw [mutualInfo_def]
  have hH : Continuous (fun G_tilde : Matrix (Fin N) (Fin M) ℂ ↦
      totalChannel D RR RT P G_tilde) := by
    simp_rw [totalChannel_def, hmimoChannel_def]
    exact (continuous_const.matrix_mul
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)).matrix_mul
      continuous_const
  have hdet : Continuous (fun G_tilde : Matrix (Fin N) (Fin M) ℂ ↦
      (1 + (ρ : ℂ) • (totalChannel D RR RT P G_tilde *
        (totalChannel D RR RT P G_tilde)ᴴ)).det.re) :=
    Complex.continuous_re.comp ((continuous_const.add
      ((hH.matrix_mul hH.matrix_conjTranspose).const_smul (ρ : ℂ))).matrix_det)
  refine hdet.log fun G_tilde ↦ ?_
  exact (lt_of_lt_of_le zero_lt_one
    (one_le_det_re_one_add_smul_mul_conjTranspose hρ _)).ne'

private lemma smul_mul_conjTranspose_real_smul {Nr Nt : ℕ} (c : ℝ)
    (X : Matrix (Fin Nr) (Fin Nt) ℂ) :
    ((c : ℂ) • X) * ((c : ℂ) • X)ᴴ = ((c * c : ℝ) : ℂ) • (X * Xᴴ) := by
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]

/-- Exact identification between `mutualInfo` of the scaled end-to-end SIM channel
`totalChannel D RR RT P (√(β / M) • W)` and the canonical Kronecker mutual information functional
`kroneckerLogDetMI (ρ * β) (1 / M) (D * RR^{1/2}) (RT^{1/2} * P) W`. -/
theorem mutualInfo_totalChannel_smul_eq_kroneckerLogDetMI {Nr Nt N M : ℕ}
    {ρ β : ℝ} (hβ : 0 ≤ β) (hM : 1 ≤ M)
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ)
    (W : Matrix (Fin N) (Fin M) ℂ) :
    mutualInfo ρ (totalChannel D RR RT P ((Real.sqrt (β / (M : ℝ)) : ℂ) • W)) =
      kroneckerLogDetMI (ρ * β) (1 / (M : ℝ)) (D * CFC.sqrt RR) (CFC.sqrt RT * P) W := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbm_nn : 0 ≤ β / (M : ℝ) := div_nonneg hβ hM_pos.le
  have him_nn : 0 ≤ 1 / (M : ℝ) := one_div_nonneg.mpr hM_pos.le
  set A : Matrix (Fin Nr) (Fin N) ℂ := D * CFC.sqrt RR
  set B : Matrix (Fin M) (Fin Nt) ℂ := CFC.sqrt RT * P
  set X : Matrix (Fin Nr) (Fin Nt) ℂ := A * W * B
  have hchan : totalChannel D RR RT P ((Real.sqrt (β / (M : ℝ)) : ℂ) • W) =
      (Real.sqrt (β / (M : ℝ)) : ℂ) • X := by
    rw [totalChannel_eq_equivChannel, equivChannel_def]
    simp only [A, B, X, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [mutualInfo_def, hchan, kroneckerLogDetMI_apply, smul_mul_conjTranspose_real_smul,
    smul_mul_conjTranspose_real_smul, Real.mul_self_sqrt hbm_nn, Real.mul_self_sqrt him_nn,
    smul_smul, smul_smul]
  have hcoeff : (ρ : ℂ) * ((β / (M : ℝ) : ℝ) : ℂ) =
      ((ρ * β : ℝ) : ℂ) * ((1 / (M : ℝ) : ℝ) : ℂ) := by
    push_cast; field_simp [hM_pos.ne']
  rw [hcoeff]

/-- Unconditional integrability of `G_tilde ↦ mutualInfo ρ (totalChannel D RR RT P G_tilde)`
under `rayleighChannelLaw N M β` for `0 ≤ ρ`, `0 ≤ β`, and `1 ≤ M`. -/
theorem integrable_mutualInfo_rayleighChannelLaw {Nr Nt N M : ℕ}
    {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hM : 1 ≤ M)
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ) :
    Integrable (fun G_tilde ↦ mutualInfo ρ (totalChannel D RR RT P G_tilde))
      (rayleighChannelLaw N M β) := by
  let g : Matrix (Fin N) (Fin M) ℂ → Matrix (Fin N) (Fin M) ℂ :=
    fun W ↦ (Real.sqrt (β / (M : ℝ)) : ℂ) • W
  have hg_ae : AEMeasurable g (stdComplexGaussianMatrix N M) :=
    (continuous_id.const_smul (Real.sqrt (β / (M : ℝ)) : ℂ)).measurable.aemeasurable
  have hf_cont : Continuous (fun G_tilde : Matrix (Fin N) (Fin M) ℂ ↦
      mutualInfo ρ (totalChannel D RR RT P G_tilde)) :=
    continuous_mutualInfo_totalChannel hρ D RR RT P
  rw [← map_smul_stdComplexGaussianMatrix_eq_rayleighChannelLaw N M hβ]
  refine (integrable_map_measure hf_cont.aestronglyMeasurable hg_ae).mpr ?_
  have hcomp :
      (fun G_tilde ↦ mutualInfo ρ (totalChannel D RR RT P G_tilde)) ∘ g =
        kroneckerLogDetMI (ρ * β) (1 / (M : ℝ)) (D * CFC.sqrt RR) (CFC.sqrt RT * P) := by
    funext W
    exact mutualInfo_totalChannel_smul_eq_kroneckerLogDetMI hβ hM D RR RT P W
  rw [hcomp]
  exact integrable_kroneckerLogDetMI (mul_nonneg hρ hβ) (1 / (M : ℝ))
    (D * CFC.sqrt RR) (CFC.sqrt RT * P)

/-- Exact equality between the ergodic mutual information under `rayleighChannelLaw N M β` and
the canonical Kronecker expectation under `stdComplexGaussianMatrix N M` (`0 ≤ ρ`, `0 ≤ β`,
`1 ≤ M`). -/
theorem integral_mutualInfo_rayleighChannelLaw_eq {Nr Nt N M : ℕ}
    {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hM : 1 ≤ M)
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ) :
    (∫ G_tilde, mutualInfo ρ (totalChannel D RR RT P G_tilde) ∂rayleighChannelLaw N M β) =
      ∫ W, kroneckerLogDetMI (ρ * β) (1 / (M : ℝ)) (D * CFC.sqrt RR) (CFC.sqrt RT * P) W
        ∂stdComplexGaussianMatrix N M := by
  let g : Matrix (Fin N) (Fin M) ℂ → Matrix (Fin N) (Fin M) ℂ :=
    fun W ↦ (Real.sqrt (β / (M : ℝ)) : ℂ) • W
  have hg_ae : AEMeasurable g (stdComplexGaussianMatrix N M) :=
    (continuous_id.const_smul (Real.sqrt (β / (M : ℝ)) : ℂ)).measurable.aemeasurable
  have hf_cont : Continuous (fun G_tilde : Matrix (Fin N) (Fin M) ℂ ↦
      mutualInfo ρ (totalChannel D RR RT P G_tilde)) :=
    continuous_mutualInfo_totalChannel hρ D RR RT P
  rw [← map_smul_stdComplexGaussianMatrix_eq_rayleighChannelLaw N M hβ,
    integral_map hg_ae hf_cont.aestronglyMeasurable]
  simp only [g, mutualInfo_totalChannel_smul_eq_kroneckerLogDetMI hβ hM]

private lemma posSemidef_ofReal_smul {ι : Type*} {R : Matrix ι ι ℂ}
    (hR : R.PosSemidef) {β : ℝ} (hβ : 0 ≤ β) : ((β : ℂ) • R).PosSemidef := by
  have hsmul : (β : ℂ) • R = β • R := by ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact hR.smul hβ

private lemma kroneckerResolventR_smul_left {ιR : Type*} [Fintype ιR] [DecidableEq ιR]
    (RbarR : Matrix ιR ιR ℂ) (β c : ℝ) :
    kroneckerResolventR ((β : ℂ) • RbarR) c = kroneckerResolventR RbarR (c * β) := by
  rw [kroneckerResolventR_def, kroneckerResolventR_def, smul_smul, Complex.ofReal_mul]

/-- Path-loss scaling identity for the canonical Kronecker fixed-point pair: scaling the left
covariance matrix by `β > 0` scales the first fixed-point coordinate by `β` and absorbs `β` into
the effective SNR `ρ * β`. -/
theorem kroneckerFixedPoint_smul_left {ιR ιT : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α ρ β : ℝ}
    (hRR : RbarR.PosSemidef) (hRR_ne : RbarR ≠ 0)
    (hRT : RbarT.PosSemidef) (hRT_ne : RbarT ≠ 0)
    (hα : 0 < α) (hρ : 0 < ρ) (hβ : 0 < β) :
    kroneckerFixedPoint ((β : ℂ) • RbarR) RbarT α ρ =
      (β * (kroneckerFixedPoint RbarR RbarT α (ρ * β)).1,
        (kroneckerFixedPoint RbarR RbarT α (ρ * β)).2) := by
  set p := kroneckerFixedPoint RbarR RbarT α (ρ * β)
  have hRβ : ((β : ℂ) • RbarR).PosSemidef := posSemidef_ofReal_smul hRR hβ.le
  have hRβ_ne : (β : ℂ) • RbarR ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne') hRR_ne
  have hspec := kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα (mul_pos hρ hβ)
  rw [isKroneckerFixedPoint_iff] at hspec
  rcases hspec with ⟨hp1_pos, hp2_pos, hp1_eq, hp2_eq⟩
  refine (kroneckerFixedPoint_unique hRβ hRβ_ne hRT hRT_ne hα hρ ?_).symm
  rw [isKroneckerFixedPoint_iff]
  refine ⟨mul_pos hβ hp1_pos, hp2_pos, ?_, ?_⟩
  · rw [kroneckerResolventR_smul_left, show ρ * p.2 * β = (ρ * β) * p.2 by ring,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hp1_eq]; ring
  · rw [show ρ * (β * p.1) = (ρ * β) * p.1 by ring, ← hp2_eq]

/-- Path-loss scaling identity for `kroneckerGammaR`. -/
theorem kroneckerGammaR_smul_left {ιR ιT : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α ρ β : ℝ}
    (hRR : RbarR.PosSemidef) (hRR_ne : RbarR ≠ 0)
    (hRT : RbarT.PosSemidef) (hRT_ne : RbarT ≠ 0)
    (hα : 0 < α) (hρ : 0 < ρ) (hβ : 0 < β) :
    kroneckerGammaR ((β : ℂ) • RbarR) RbarT α ρ =
      β ^ 2 * kroneckerGammaR RbarR RbarT α (ρ * β) := by
  rw [kroneckerGammaR_def, kroneckerGammaR_def,
    kroneckerFixedPoint_smul_left hRR hRR_ne hRT hRT_ne hα hρ hβ,
    kroneckerResolventR_smul_left,
    show ρ * (kroneckerFixedPoint RbarR RbarT α (ρ * β)).2 * β =
      (ρ * β) * (kroneckerFixedPoint RbarR RbarT α (ρ * β)).2 by ring,
    Matrix.smul_mul]
  conv_lhs =>
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq,
      Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  ring

/-- Path-loss scaling identity for `kroneckerGammaT`. -/
theorem kroneckerGammaT_smul_left {ιR ιT : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α ρ β : ℝ}
    (hRR : RbarR.PosSemidef) (hRR_ne : RbarR ≠ 0)
    (hRT : RbarT.PosSemidef) (hRT_ne : RbarT ≠ 0)
    (hα : 0 < α) (hρ : 0 < ρ) (hβ : 0 < β) :
    kroneckerGammaT ((β : ℂ) • RbarR) RbarT α ρ =
      kroneckerGammaT RbarR RbarT α (ρ * β) := by
  rw [kroneckerGammaT_def, kroneckerGammaT_def,
    kroneckerFixedPoint_smul_left hRR hRR_ne hRT hRT_ne hα hρ hβ,
    show ρ * (β * (kroneckerFixedPoint RbarR RbarT α (ρ * β)).1) =
      (ρ * β) * (kroneckerFixedPoint RbarR RbarT α (ρ * β)).1 by ring]

/-- Path-loss invariance of the deterministic log-determinant equivalent `kroneckerDetEquiv`
when moving `β > 0` between the left covariance matrix and the SNR parameter. -/
theorem kroneckerDetEquiv_smul_left {ιR ιT : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α ρ β : ℝ}
    (hRR : RbarR.PosSemidef) (hRR_ne : RbarR ≠ 0)
    (hRT : RbarT.PosSemidef) (hRT_ne : RbarT ≠ 0)
    (hα : 0 < α) (hρ : 0 < ρ) (hβ : 0 < β) :
    kroneckerDetEquiv ((β : ℂ) • RbarR) RbarT α ρ =
      kroneckerDetEquiv RbarR RbarT α (ρ * β) := by
  rw [kroneckerDetEquiv_def, kroneckerDetEquiv_def,
    kroneckerFixedPoint_smul_left hRR hRR_ne hRT hRT_ne hα hρ hβ]
  set p := kroneckerFixedPoint RbarR RbarT α (ρ * β)
  have h1 : ρ * (β * p.1) = (ρ * β) * p.1 := by ring
  have h2 : ((ρ * p.2 : ℝ) : ℂ) • ((β : ℂ) • RbarR) =
      (((ρ * β) * p.2 : ℝ) : ℂ) • RbarR := by
    rw [smul_smul, ← Complex.ofReal_mul]; congr 1; ring_nf
  have h3 : (ρ / α) * (β * p.1) * p.2 = ((ρ * β) / α) * p.1 * p.2 := by ring
  rw [h1, h2, h3]

/-- Path-loss invariance of `kroneckerVariance` when moving `β > 0` between the left covariance
matrix and the SNR parameter. -/
theorem kroneckerVariance_smul_left {ιR ιT : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α ρ β : ℝ}
    (hRR : RbarR.PosSemidef) (hRR_ne : RbarR ≠ 0)
    (hRT : RbarT.PosSemidef) (hRT_ne : RbarT ≠ 0)
    (hα : 0 < α) (hρ : 0 < ρ) (hβ : 0 < β) :
    kroneckerVariance ((β : ℂ) • RbarR) RbarT α ρ =
      kroneckerVariance RbarR RbarT α (ρ * β) := by
  rw [kroneckerVariance_def, kroneckerVariance_def,
    kroneckerGammaR_smul_left hRR hRR_ne hRT hRT_ne hα hρ hβ,
    kroneckerGammaT_smul_left hRR hRR_ne hRT hRT_ne hα hρ hβ]
  congr 2; ring

/-- Derivation of `IsKroneckerAsymptoticSchedule` for the SIM shaping sequences
`A k = D k * (RR k)^{1/2}` and `B k = (RT k)^{1/2} * P k` normalized by `1 / M k` from the
asymptotic dimension-ratio, spectral-norm, and trace assumptions together with uniform norm and
trace stability bounds on the SIM matrices `D k` and `P k`. -/
theorem isKroneckerAsymptoticSchedule_sim {Nr Nt N M : ℕ → ℕ}
    (D : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ)
    (RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ)
    (P : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hNr : Tendsto Nr atTop atTop)
    (h1 : SatisfiesAssumption1 Nt Nr M N)
    (hPSD : ∀ k, (RR k).PosSemidef ∧ (RT k).PosSemidef)
    (h2 : SatisfiesAssumption2 RR RT)
    (h3 : SatisfiesAssumption3 RR RT)
    (hNorm : ∃ C_D C_P : ℝ, 0 < C_D ∧ 0 < C_P ∧ ∀ k, ‖D k‖ ≤ C_D ∧ ‖P k‖ ≤ C_P)
    (hTr : ∃ c_D c_P : ℝ, 0 < c_D ∧ 0 < c_P ∧ ∀ k,
      c_D * ((RR k).trace.re / (N k : ℝ)) ≤ (equivRxCorr (RR k) (D k)).trace.re / (Nr k : ℝ) ∧
      c_P * ((RT k).trace.re / (M k : ℝ)) ≤
        (equivTxCorr (RT k) (P k)).trace.re / (Nt k : ℝ)) :
    IsKroneckerAsymptoticSchedule (K := M)
      (fun k ↦ D k * CFC.sqrt (RR k)) (fun k ↦ CFC.sqrt (RT k) * P k) := by
  rw [isKroneckerAsymptoticSchedule_iff]
  refine ⟨hNr, ?_, ?_, ?_⟩
  · rw [SatisfiesAssumption1_iff] at h1
    rcases h1 with ⟨a₁, b₁, a₂, b₂, a₃, b₃, ha₁, hab₁, _, _, ha₃, hab₃, hdim⟩
    have hb₃_pos : 0 < b₃ := lt_of_lt_of_le ha₃ hab₃
    refine ⟨a₁ / b₃, b₁ / a₃, a₁, b₁, div_pos ha₁ hb₃_pos, ?_, ha₁, hab₁, fun k ↦ ?_⟩
    · exact (div_le_div_of_nonneg_right hab₁ hb₃_pos.le).trans
        (div_le_div_of_nonneg_left (lt_of_lt_of_le ha₁ hab₁).le ha₃ hab₃)
    · rcases hdim k with ⟨hNt1, hNr1, hM1, _, hNtM_ge, hNtM_le, _, _, hNtNr_ge, hNtNr_le⟩
      have hNt_ne : (Nt k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNt1).ne'
      have hNr_ne : (Nr k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNr1).ne'
      have hM_ne : (M k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM1).ne'
      have hratio : (Nr k : ℝ) / (M k : ℝ) =
          ((Nt k : ℝ) / (M k : ℝ)) / ((Nt k : ℝ) / (Nr k : ℝ)) := by
        field_simp [hNt_ne, hNr_ne, hM_ne]
      refine ⟨hNr1, hNt1, hM1, ?_, ?_, hNtM_ge, hNtM_le⟩
      · rw [hratio]
        exact (div_le_div_of_nonneg_right hNtM_ge hb₃_pos.le).trans
          (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (lt_of_lt_of_le ha₃ hNtNr_ge) hNtNr_le)
      · rw [hratio]
        exact (div_le_div_of_nonneg_right hNtM_le (lt_of_lt_of_le ha₃ hNtNr_ge).le).trans
          (div_le_div_of_nonneg_left (lt_of_lt_of_le ha₁ hab₁).le ha₃ hNtNr_ge)
  · rw [SatisfiesAssumption2_iff] at h2
    rcases h2 with ⟨⟨C_R, hCR_pos, hCR⟩, ⟨C_T, hCT_pos, hCT⟩⟩
    rcases hNorm with ⟨C_D, C_P, hCD_pos, hCP_pos, hDP⟩
    refine ⟨C_D ^ 2 * C_R, C_P ^ 2 * C_T, by positivity, by positivity, fun k ↦ ?_⟩
    rw [mul_sqrt_mul_conjTranspose_self_eq_equivRxCorr (hPSD k).1 (D k),
      conjTranspose_sqrt_mul_self_eq_equivTxCorr (hPSD k).2 (P k), equivRxCorr_def,
      equivTxCorr_def]
    rcases hDP k with ⟨hDk, hPk⟩
    refine ⟨?_, ?_⟩
    · calc
        ‖D k * RR k * (D k)ᴴ‖ ≤ ‖D k * RR k‖ * ‖(D k)ᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖D k‖ * ‖RR k‖) * ‖(D k)ᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖D k‖ * ‖RR k‖ * ‖D k‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ ≤ C_D * C_R * C_D :=
          mul_le_mul (mul_le_mul hDk (hCR k) (norm_nonneg _) hCD_pos.le) hDk
            (norm_nonneg _) (mul_nonneg hCD_pos.le hCR_pos.le)
        _ = C_D ^ 2 * C_R := by ring
    · calc
        ‖(P k)ᴴ * RT k * P k‖ ≤ ‖(P k)ᴴ * RT k‖ * ‖P k‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖(P k)ᴴ‖ * ‖RT k‖) * ‖P k‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖P k‖ * ‖RT k‖ * ‖P k‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ ≤ C_P * C_T * C_P :=
          mul_le_mul (mul_le_mul hPk (hCT k) (norm_nonneg _) hCP_pos.le) hPk
            (norm_nonneg _) (mul_nonneg hCP_pos.le hCT_pos.le)
        _ = C_P ^ 2 * C_T := by ring
  · rw [SatisfiesAssumption3_iff] at h3
    rcases h3 with ⟨⟨c_T, hcT_pos, hcT⟩, ⟨c_R, hcR_pos, hcR⟩⟩
    rcases hTr with ⟨c_D, c_P, hcD_pos, hcP_pos, htr⟩
    refine ⟨c_D * c_R, c_P * c_T, mul_pos hcD_pos hcR_pos, mul_pos hcP_pos hcT_pos, fun k ↦ ?_⟩
    rw [mul_sqrt_mul_conjTranspose_self_eq_equivRxCorr (hPSD k).1 (D k),
      conjTranspose_sqrt_mul_self_eq_equivTxCorr (hPSD k).2 (P k)]
    rcases htr k with ⟨htrR, htrT⟩
    exact ⟨(mul_le_mul_of_nonneg_left (hcR k) hcD_pos.le).trans htrR,
      (mul_le_mul_of_nonneg_left (hcT k) hcP_pos.le).trans htrT⟩

/-! ### 2. Ergodic Mutual Information Deterministic Equivalent and Resolvent System -/

/-- Unnormalized convergence of the ergodic mutual information under `rayleighChannelLaw` to the
Kronecker deterministic equivalent `kroneckerDetEquiv`. -/
theorem sim_emi_detEquiv_tendsto {Nr Nt N M : ℕ → ℕ}
    (D : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ)
    (RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ)
    (P : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hNr : Tendsto Nr atTop atTop)
    (h1 : SatisfiesAssumption1 Nt Nr M N)
    (hPSD : ∀ k, (RR k).PosSemidef ∧ (RT k).PosSemidef)
    (h2 : SatisfiesAssumption2 RR RT)
    (h3 : SatisfiesAssumption3 RR RT)
    (hNorm : ∃ C_D C_P : ℝ, 0 < C_D ∧ 0 < C_P ∧ ∀ k, ‖D k‖ ≤ C_D ∧ ‖P k‖ ≤ C_P)
    (hTr : ∃ c_D c_P : ℝ, 0 < c_D ∧ 0 < c_P ∧ ∀ k,
      c_D * ((RR k).trace.re / (N k : ℝ)) ≤ (equivRxCorr (RR k) (D k)).trace.re / (Nr k : ℝ) ∧
      c_P * ((RT k).trace.re / (M k : ℝ)) ≤
        (equivTxCorr (RT k) (P k)).trace.re / (Nt k : ℝ))
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    Tendsto (fun k ↦
      (∫ G_tilde, mutualInfo ρ (totalChannel (D k) (RR k) (RT k) (P k) G_tilde)
        ∂rayleighChannelLaw (N k) (M k) β) -
      kroneckerDetEquiv (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
        (1 / (M k : ℝ)) (ρ * β)) atTop (𝓝 0) := by
  have hSched := isKroneckerAsymptoticSchedule_sim D RR RT P hNr h1 hPSD h2 h3 hNorm hTr
  have hcds := couillet_debbah_silverstein_kronecker_emi
    (fun k ↦ D k * CFC.sqrt (RR k)) (fun k ↦ CFC.sqrt (RT k) * P k) hSched (mul_pos hρ hβ)
  refine hcds.congr fun k ↦ ?_
  have hM1 := (hSched.one_le_inner_dims k).2
  rw [integral_mutualInfo_rayleighChannelLaw_eq hρ.le hβ.le hM1,
    mul_sqrt_mul_conjTranspose_self_eq_equivRxCorr (hPSD k).1 (D k),
    conjTranspose_sqrt_mul_self_eq_equivTxCorr (hPSD k).2 (P k)]

/-- Per-receive-antenna normalized convergence of the ergodic mutual information to the Kronecker
deterministic equivalent. -/
theorem sim_emi_detEquiv_normalized_tendsto {Nr Nt N M : ℕ → ℕ}
    (D : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ)
    (RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ)
    (P : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hNr : Tendsto Nr atTop atTop)
    (h1 : SatisfiesAssumption1 Nt Nr M N)
    (hPSD : ∀ k, (RR k).PosSemidef ∧ (RT k).PosSemidef)
    (h2 : SatisfiesAssumption2 RR RT)
    (h3 : SatisfiesAssumption3 RR RT)
    (hNorm : ∃ C_D C_P : ℝ, 0 < C_D ∧ 0 < C_P ∧ ∀ k, ‖D k‖ ≤ C_D ∧ ‖P k‖ ≤ C_P)
    (hTr : ∃ c_D c_P : ℝ, 0 < c_D ∧ 0 < c_P ∧ ∀ k,
      c_D * ((RR k).trace.re / (N k : ℝ)) ≤ (equivRxCorr (RR k) (D k)).trace.re / (Nr k : ℝ) ∧
      c_P * ((RT k).trace.re / (M k : ℝ)) ≤
        (equivTxCorr (RT k) (P k)).trace.re / (Nt k : ℝ))
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    Tendsto (fun k ↦
      (1 / (Nr k : ℝ)) *
        (∫ G_tilde, mutualInfo ρ (totalChannel (D k) (RR k) (RT k) (P k) G_tilde)
          ∂rayleighChannelLaw (N k) (M k) β) -
      (1 / (Nr k : ℝ)) *
        kroneckerDetEquiv (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
          (1 / (M k : ℝ)) (ρ * β)) atTop (𝓝 0) := by
  have hSched := isKroneckerAsymptoticSchedule_sim D RR RT P hNr h1 hPSD h2 h3 hNorm hTr
  have hnorm := couillet_debbah_silverstein_kronecker_emi_normalized
    (fun k ↦ D k * CFC.sqrt (RR k)) (fun k ↦ CFC.sqrt (RT k) * P k) hSched (mul_pos hρ hβ)
  refine hnorm.congr fun k ↦ ?_
  have hM1 := (hSched.one_le_inner_dims k).2
  rw [integral_mutualInfo_rayleighChannelLaw_eq hρ.le hβ.le hM1,
    mul_sqrt_mul_conjTranspose_self_eq_equivRxCorr (hPSD k).1 (D k),
    conjTranspose_sqrt_mul_self_eq_equivTxCorr (hPSD k).2 (P k)]

/-- Explicit positive fixed-point resolvent characterization of the deterministic ergodic mutual
information equivalent `kroneckerDetEquiv` on the effective SIM covariance matrices. -/
theorem sim_emi_detEquiv_resolvent_char {Nr Nt N M : ℕ}
    {D : Matrix (Fin Nr) (Fin N) ℂ} {RR : Matrix (Fin N) (Fin N) ℂ}
    {RT : Matrix (Fin M) (Fin M) ℂ} {P : Matrix (Fin M) (Fin Nt) ℂ}
    (hRR : RR.PosSemidef) (hR_ne : equivRxCorr RR D ≠ 0)
    (hRT : RT.PosSemidef) (hT_ne : equivTxCorr RT P ≠ 0)
    (hM : 1 ≤ M) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    let RbarR := equivRxCorr RR D
    let RbarT := equivTxCorr RT P
    let p := kroneckerFixedPoint RbarR RbarT (1 / (M : ℝ)) (ρ * β)
    let Qr := (1 + ((ρ * β * p.2 : ℝ) : ℂ) • RbarR)⁻¹
    let Qt := (1 + ((ρ * β * p.1 : ℝ) : ℂ) • RbarT)⁻¹
    0 < p.1 ∧ 0 < p.2 ∧ Qr.PosDef ∧ Qt.PosDef ∧
      p.1 = (1 / (M : ℝ)) * (RbarR * Qr).trace.re ∧
      p.2 = (1 / (M : ℝ)) * (RbarT * Qt).trace.re ∧
      IsKroneckerFixedPoint RbarR RbarT (1 / (M : ℝ)) (ρ * β) p ∧
      (∀ q, IsKroneckerFixedPoint RbarR RbarT (1 / (M : ℝ)) (ρ * β) q → q = p) ∧
      kroneckerDetEquiv RbarR RbarT (1 / (M : ℝ)) (ρ * β) =
        Real.log (1 + ((ρ * β * p.1 : ℝ) : ℂ) • RbarT).det.re +
          Real.log (1 + ((ρ * β * p.2 : ℝ) : ℂ) • RbarR).det.re -
          (ρ * β * (M : ℝ)) * p.1 * p.2 ∧
      0 < kroneckerDetEquiv RbarR RbarT (1 / (M : ℝ)) (ρ * β) := by
  have hR : (equivRxCorr RR D).PosSemidef := posSemidef_equivRxCorr hRR D
  have hT : (equivTxCorr RT P).PosSemidef := posSemidef_equivTxCorr hRT P
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hα : 0 < 1 / (M : ℝ) := one_div_pos.mpr hM_pos
  have hρβ : 0 < ρ * β := mul_pos hρ hβ
  have hf := kroneckerFixedPoint_fst_pos hR hR_ne hT hT_ne hα hρβ
  have hft := kroneckerFixedPoint_snd_pos hR hR_ne hT hT_ne hα hρβ
  have hspec := kroneckerFixedPoint_spec hR hR_ne hT hT_ne hα hρβ
  have hfst := kroneckerFixedPoint_fst_eq hR hR_ne hT hT_ne hα hρβ
  have hsnd := kroneckerFixedPoint_snd_eq hR hR_ne hT hT_ne hα hρβ
  have hQr : (kroneckerResolventR (equivRxCorr RR D)
      ((ρ * β) * (kroneckerFixedPoint (equivRxCorr RR D) (equivTxCorr RT P)
        (1 / (M : ℝ)) (ρ * β)).2)).PosDef :=
    posDef_kroneckerResolventR hR (mul_pos hρβ hft).le
  have hQt : (kroneckerResolventR (equivTxCorr RT P)
      ((ρ * β) * (kroneckerFixedPoint (equivRxCorr RR D) (equivTxCorr RT P)
        (1 / (M : ℝ)) (ρ * β)).1)).PosDef :=
    posDef_kroneckerResolventR hT (mul_pos hρβ hf).le
  rw [kroneckerResolventR_def] at hfst hsnd hQr hQt
  refine ⟨hf, hft, hQr, hQt, hfst, hsnd, hspec, fun q hq ↦
    kroneckerFixedPoint_unique hR hR_ne hT hT_ne hα hρβ hq, ?_,
    kroneckerDetEquiv_pos hR hR_ne hT hT_ne hα hρβ⟩
  rw [kroneckerDetEquiv_def]
  have hdiv : (ρ * β) / (1 / (M : ℝ)) = ρ * β * (M : ℝ) := by field_simp [hM_pos.ne']
  rw [hdiv]

/-! ### 3. Gaussian Central Limit Theorem and Variance Stability -/

/-- Gaussian central limit theorem for the standardized instantaneous mutual information of the
dual-SIM HMIMO channel under `rayleighChannelLaw`. -/
theorem sim_mutualInfo_clt {Nr Nt N M : ℕ → ℕ}
    (D : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ)
    (RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ)
    (P : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hNr : Tendsto Nr atTop atTop)
    (h1 : SatisfiesAssumption1 Nt Nr M N)
    (hPSD : ∀ k, (RR k).PosSemidef ∧ (RT k).PosSemidef)
    (h2 : SatisfiesAssumption2 RR RT)
    (h3 : SatisfiesAssumption3 RR RT)
    (hNorm : ∃ C_D C_P : ℝ, 0 < C_D ∧ 0 < C_P ∧ ∀ k, ‖D k‖ ≤ C_D ∧ ‖P k‖ ≤ C_P)
    (hTr : ∃ c_D c_P : ℝ, 0 < c_D ∧ 0 < c_P ∧ ∀ k,
      c_D * ((RR k).trace.re / (N k : ℝ)) ≤ (equivRxCorr (RR k) (D k)).trace.re / (Nr k : ℝ) ∧
      c_P * ((RT k).trace.re / (M k : ℝ)) ≤
        (equivTxCorr (RT k) (P k)).trace.re / (Nt k : ℝ))
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    TendstoInDistribution
      (fun k G_tilde ↦
        (mutualInfo ρ (totalChannel (D k) (RR k) (RT k) (P k) G_tilde) -
          kroneckerDetEquiv (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
            (1 / (M k : ℝ)) (ρ * β)) /
          Real.sqrt (kroneckerVariance (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
            (1 / (M k : ℝ)) (ρ * β)))
      atTop id
      (fun k ↦ rayleighChannelLaw (N k) (M k) β)
      (gaussianReal 0 1) := by
  have hSched := isKroneckerAsymptoticSchedule_sim D RR RT P hNr h1 hPSD h2 h3 hNorm hTr
  have hclt := hachem_kronecker_mutual_info_clt
    (fun k ↦ D k * CFC.sqrt (RR k)) (fun k ↦ CFC.sqrt (RT k) * P k) hSched (mul_pos hρ hβ)
  let Y : ∀ k, Matrix (Fin (N k)) (Fin (M k)) ℂ → ℝ := fun k G_tilde ↦
    (mutualInfo ρ (totalChannel (D k) (RR k) (RT k) (P k) G_tilde) -
      kroneckerDetEquiv (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
        (1 / (M k : ℝ)) (ρ * β)) /
      Real.sqrt (kroneckerVariance (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
        (1 / (M k : ℝ)) (ρ * β))
  have hY_cont : ∀ k, Continuous (Y k) := fun k ↦
    ((continuous_mutualInfo_totalChannel hρ.le (D k) (RR k) (RT k) (P k)).sub
      continuous_const).div_const _
  refine ⟨fun k ↦ (hY_cont k).measurable.aemeasurable, hclt.aemeasurable_limit, ?_⟩
  refine hclt.tendsto.congr fun k ↦ Subtype.ext ?_
  dsimp only
  let g : Matrix (Fin (N k)) (Fin (M k)) ℂ → Matrix (Fin (N k)) (Fin (M k)) ℂ :=
    fun W ↦ (Real.sqrt (β / (M k : ℝ)) : ℂ) • W
  have hg_meas : Measurable g :=
    (continuous_id.const_smul (Real.sqrt (β / (M k : ℝ)) : ℂ)).measurable
  have hM1 := (hSched.one_le_inner_dims k).2
  rw [← map_smul_stdComplexGaussianMatrix_eq_rayleighChannelLaw (N k) (M k) hβ.le,
    Measure.map_map (hY_cont k).measurable hg_meas]
  congr 1
  funext W
  simp only [Function.comp_apply, Y, g,
    mutualInfo_totalChannel_smul_eq_kroneckerLogDetMI hβ.le hM1,
    mul_sqrt_mul_conjTranspose_self_eq_equivRxCorr (hPSD k).1 (D k),
    conjTranspose_sqrt_mul_self_eq_equivTxCorr (hPSD k).2 (P k)]

/-- Uniform strict positivity of the asymptotic mutual information fluctuation variance along any
regular dual-SIM schedule. -/
theorem sim_variance_uniform_pos {Nr Nt N M : ℕ → ℕ}
    (D : ∀ k, Matrix (Fin (Nr k)) (Fin (N k)) ℂ)
    (RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ)
    (RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ)
    (P : ∀ k, Matrix (Fin (M k)) (Fin (Nt k)) ℂ)
    (hNr : Tendsto Nr atTop atTop)
    (h1 : SatisfiesAssumption1 Nt Nr M N)
    (hPSD : ∀ k, (RR k).PosSemidef ∧ (RT k).PosSemidef)
    (h2 : SatisfiesAssumption2 RR RT)
    (h3 : SatisfiesAssumption3 RR RT)
    (hNorm : ∃ C_D C_P : ℝ, 0 < C_D ∧ 0 < C_P ∧ ∀ k, ‖D k‖ ≤ C_D ∧ ‖P k‖ ≤ C_P)
    (hTr : ∃ c_D c_P : ℝ, 0 < c_D ∧ 0 < c_P ∧ ∀ k,
      c_D * ((RR k).trace.re / (N k : ℝ)) ≤ (equivRxCorr (RR k) (D k)).trace.re / (Nr k : ℝ) ∧
      c_P * ((RT k).trace.re / (M k : ℝ)) ≤
        (equivTxCorr (RT k) (P k)).trace.re / (Nt k : ℝ))
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ k : ℕ,
      v₀ ≤ kroneckerVariance (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
        (1 / (M k : ℝ)) (ρ * β) := by
  have hSched := isKroneckerAsymptoticSchedule_sim D RR RT P hNr h1 hPSD h2 h3 hNorm hTr
  obtain ⟨v₀, hv₀, hle⟩ := hSched.exists_pos_le_kroneckerVariance (mul_pos hρ hβ)
  refine ⟨v₀, hv₀, fun k ↦ ?_⟩
  have hspec := hle k
  rwa [mul_sqrt_mul_conjTranspose_self_eq_equivRxCorr (hPSD k).1 (D k),
    conjTranspose_sqrt_mul_self_eq_equivTxCorr (hPSD k).2 (P k)] at hspec

/-- Explicit squared-resolvent characterization of the asymptotic variance
`-log (1 - (ρ β)² γ γ̃)` at the unique positive Kronecker fixed point. -/
theorem sim_kroneckerVariance_char {Nr Nt N M : ℕ}
    {D : Matrix (Fin Nr) (Fin N) ℂ} {RR : Matrix (Fin N) (Fin N) ℂ}
    {RT : Matrix (Fin M) (Fin M) ℂ} {P : Matrix (Fin M) (Fin Nt) ℂ}
    (hRR : RR.PosSemidef) (hR_ne : equivRxCorr RR D ≠ 0)
    (hRT : RT.PosSemidef) (hT_ne : equivTxCorr RT P ≠ 0)
    (hM : 1 ≤ M) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    let RbarR := equivRxCorr RR D
    let RbarT := equivTxCorr RT P
    let p := kroneckerFixedPoint RbarR RbarT (1 / (M : ℝ)) (ρ * β)
    let S := (1 + ((ρ * β * p.2 : ℝ) : ℂ) • RbarR)⁻¹
    let St := (1 + ((ρ * β * p.1 : ℝ) : ℂ) • RbarT)⁻¹
    let γ := (1 / (M : ℝ)) * ((RbarR * S) ^ 2).trace.re
    let γt := (1 / (M : ℝ)) * ((RbarT * St) ^ 2).trace.re
    IsKroneckerFixedPoint RbarR RbarT (1 / (M : ℝ)) (ρ * β) p ∧
      (∀ q, IsKroneckerFixedPoint RbarR RbarT (1 / (M : ℝ)) (ρ * β) q → q = p) ∧
      0 < γ ∧ 0 < γt ∧ (ρ * β) ^ 2 * γ * γt < 1 ∧
      kroneckerVariance RbarR RbarT (1 / (M : ℝ)) (ρ * β) =
        -Real.log (1 - (ρ * β) ^ 2 * γ * γt) ∧
      0 < kroneckerVariance RbarR RbarT (1 / (M : ℝ)) (ρ * β) := by
  have hR : (equivRxCorr RR D).PosSemidef := posSemidef_equivRxCorr hRR D
  have hT : (equivTxCorr RT P).PosSemidef := posSemidef_equivTxCorr hRT P
  have hα : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hρβ : 0 < ρ * β := mul_pos hρ hβ
  have hspec := kroneckerFixedPoint_spec hR hR_ne hT hT_ne hα hρβ
  have hγR_pos := kroneckerGammaR_pos hR hR_ne hT hT_ne hα hρβ
  have hγT_pos := kroneckerGammaT_pos hR hR_ne hT hT_ne hα hρβ
  have hlt1 := sq_mul_kroneckerGamma_lt_one hR hR_ne hT hT_ne hα hρβ
  have hV_pos := kroneckerVariance_pos hR hR_ne hT hT_ne hα hρβ
  rw [kroneckerGammaR_def, kroneckerResolventR_def] at hγR_pos hlt1
  rw [kroneckerGammaT_def, kroneckerResolventR_def] at hγT_pos hlt1
  refine ⟨hspec, fun q hq ↦ kroneckerFixedPoint_unique hR hR_ne hT hT_ne hα hρβ hq,
    hγR_pos, hγT_pos, hlt1, ?_, hV_pos⟩
  rw [kroneckerVariance_def, kroneckerGammaR_def, kroneckerGammaT_def,
    kroneckerResolventR_def, kroneckerResolventR_def]

/-! ### 4. Equal-Dimension Isotropic Unitary Regime -/

private lemma norm_le_one_of_mul_conjTranspose_eq_one {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (hD : D * Dᴴ = 1) : ‖D‖ ≤ 1 := by
  have hsq : ‖D‖ * ‖D‖ ≤ 1 := by
    calc
      ‖D‖ * ‖D‖ = ‖Dᴴ‖ * ‖Dᴴ‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ = ‖(Dᴴ)ᴴ * Dᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self Dᴴ).symm
      _ = ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by rw [Matrix.conjTranspose_conjTranspose, hD]
      _ ≤ 1 := Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg D]

private lemma norm_le_one_of_conjTranspose_mul_eq_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : Pᴴ * P = 1) : ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ ≤ 1 := by
    calc
      ‖P‖ * ‖P‖ = ‖Pᴴ * P‖ := (Matrix.l2_opNorm_conjTranspose_mul_self P).symm
      _ = ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by rw [hP]
      _ ≤ 1 := Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg P]

/-- Closed-form deterministic ergodic mutual information equivalent in the equal-dimension
isotropic square unitary regime (`RR = RT = 1`, `D * Dᴴ = 1`, `Pᴴ * P = 1`). -/
theorem sim_isotropic_detEquiv_eq {n : ℕ} (hn : 1 ≤ n)
    {D P : Matrix (Fin n) (Fin n) ℂ} (hD : D * Dᴴ = 1) (hP : Pᴴ * P = 1)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    let f₀ := (-1 + Real.sqrt (1 + 4 * (ρ * β))) / (2 * (ρ * β))
    kroneckerDetEquiv (equivRxCorr 1 D) (equivTxCorr 1 P) (1 / (n : ℝ)) (ρ * β) =
      2 * (n : ℝ) * Real.log (1 + (ρ * β) * f₀) - (n : ℝ) * (ρ * β) * f₀ ^ 2 := by
  rw [equivRxCorr_def, Matrix.mul_one, hD, equivTxCorr_def, Matrix.mul_one, hP,
    kroneckerDetEquiv_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn (mul_pos hρ hβ),
    isotropicKroneckerFactor_def]

/-- Closed-form asymptotic variance in the equal-dimension isotropic square unitary regime
(`RR = RT = 1`, `D * Dᴴ = 1`, `Pᴴ * P = 1`). -/
theorem sim_isotropic_variance_eq {n : ℕ} (hn : 1 ≤ n)
    {D P : Matrix (Fin n) (Fin n) ℂ} (hD : D * Dᴴ = 1) (hP : Pᴴ * P = 1)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    let f₀ := (-1 + Real.sqrt (1 + 4 * (ρ * β))) / (2 * (ρ * β))
    kroneckerVariance (equivRxCorr 1 D) (equivTxCorr 1 P) (1 / (n : ℝ)) (ρ * β) =
      -Real.log (1 - (ρ * β) ^ 2 * f₀ ^ 4) := by
  rw [equivRxCorr_def, Matrix.mul_one, hD, equivTxCorr_def, Matrix.mul_one, hP,
    kroneckerVariance_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn (mul_pos hρ hβ),
    isotropicKroneckerFactor_def]

private lemma isotropic_sim_assumptions {n : ℕ → ℕ}
    (D P : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (hn_pos : ∀ k, 1 ≤ n k) (hD : ∀ k, D k * (D k)ᴴ = 1) (hP : ∀ k, (P k)ᴴ * P k = 1) :
    SatisfiesAssumption1 n n n n ∧
      (∀ k, (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).PosSemidef ∧
        (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).PosSemidef) ∧
      SatisfiesAssumption2 (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ))
        (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ)) ∧
      SatisfiesAssumption3 (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ))
        (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ)) ∧
      (∃ C_D C_P : ℝ, 0 < C_D ∧ 0 < C_P ∧ ∀ k, ‖D k‖ ≤ C_D ∧ ‖P k‖ ≤ C_P) ∧
      (∃ c_D c_P : ℝ, 0 < c_D ∧ 0 < c_P ∧ ∀ k,
        c_D * ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).trace.re / (n k : ℝ)) ≤
          (equivRxCorr 1 (D k)).trace.re / (n k : ℝ) ∧
        c_P * ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).trace.re / (n k : ℝ)) ≤
          (equivTxCorr 1 (P k)).trace.re / (n k : ℝ)) := by
  refine ⟨?_, fun _ ↦ ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩, ?_, ?_, ?_, ?_⟩
  · rw [SatisfiesAssumption1_iff]
    refine ⟨1, 1, 1, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, le_rfl,
      zero_lt_one, le_rfl, fun k ↦ ?_⟩
    have hk_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn_pos k)).ne'
    simp [hn_pos k, div_self hk_ne]
  · rw [SatisfiesAssumption2_iff]
    exact ⟨⟨1, zero_lt_one, fun _ ↦ Matrix.l2_opNorm_one_le⟩,
      ⟨1, zero_lt_one, fun _ ↦ Matrix.l2_opNorm_one_le⟩⟩
  · rw [SatisfiesAssumption3_iff]
    refine ⟨⟨1, zero_lt_one, fun k ↦ ?_⟩, ⟨1, zero_lt_one, fun k ↦ ?_⟩⟩
    · have hk_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn_pos k)).ne'
      simp [Matrix.trace_one, div_self hk_ne]
    · have hk_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn_pos k)).ne'
      simp [Matrix.trace_one, div_self hk_ne]
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun k ↦
      ⟨norm_le_one_of_mul_conjTranspose_eq_one (D k) (hD k),
        norm_le_one_of_conjTranspose_mul_eq_one (P k) (hP k)⟩⟩
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun k ↦ ?_⟩
    rw [equivRxCorr_def, Matrix.mul_one, hD k, equivTxCorr_def, Matrix.mul_one, hP k]
    simp

/-- Convergence of the ergodic mutual information to the closed-form deterministic equivalent in
the equal-dimension isotropic square unitary regime. -/
theorem sim_isotropic_emi_tendsto {n : ℕ → ℕ}
    (D : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (P : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (hn_top : Tendsto n atTop atTop) (hn_pos : ∀ k, 1 ≤ n k)
    (hD : ∀ k, D k * (D k)ᴴ = 1) (hP : ∀ k, (P k)ᴴ * P k = 1)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    let f₀ := (-1 + Real.sqrt (1 + 4 * (ρ * β))) / (2 * (ρ * β))
    Tendsto (fun k ↦
      (∫ G_tilde, mutualInfo ρ (totalChannel (D k) 1 1 (P k) G_tilde)
        ∂rayleighChannelLaw (n k) (n k) β) -
      (2 * (n k : ℝ) * Real.log (1 + (ρ * β) * f₀) - (n k : ℝ) * (ρ * β) * f₀ ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨h1, hPSD, h2, h3, hNorm, hTr⟩ := isotropic_sim_assumptions D P hn_pos hD hP
  have hmain := sim_emi_detEquiv_tendsto D (fun _ ↦ 1) (fun _ ↦ 1) P
    hn_top h1 hPSD h2 h3 hNorm hTr hρ hβ
  refine hmain.congr fun k ↦ ?_
  rw [sim_isotropic_detEquiv_eq (hn_pos k) (hD k) (hP k) hρ hβ]

/-- Gaussian central limit theorem with explicit closed-form mean and variance in the
equal-dimension isotropic square unitary regime. -/
theorem sim_isotropic_clt {n : ℕ → ℕ}
    (D : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (P : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (hn_top : Tendsto n atTop atTop) (hn_pos : ∀ k, 1 ≤ n k)
    (hD : ∀ k, D k * (D k)ᴴ = 1) (hP : ∀ k, (P k)ᴴ * P k = 1)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    let f₀ := (-1 + Real.sqrt (1 + 4 * (ρ * β))) / (2 * (ρ * β))
    TendstoInDistribution
      (fun k G_tilde ↦
        (mutualInfo ρ (totalChannel (D k) 1 1 (P k) G_tilde) -
          (2 * (n k : ℝ) * Real.log (1 + (ρ * β) * f₀) - (n k : ℝ) * (ρ * β) * f₀ ^ 2)) /
          Real.sqrt (-Real.log (1 - (ρ * β) ^ 2 * f₀ ^ 4)))
      atTop id
      (fun k ↦ rayleighChannelLaw (n k) (n k) β)
      (gaussianReal 0 1) := by
  obtain ⟨h1, hPSD, h2, h3, hNorm, hTr⟩ := isotropic_sim_assumptions D P hn_pos hD hP
  have hclt := sim_mutualInfo_clt D (fun _ ↦ 1) (fun _ ↦ 1) P
    hn_top h1 hPSD h2 h3 hNorm hTr hρ hβ
  have heq : ∀ k,
      (fun G_tilde ↦
        (mutualInfo ρ (totalChannel (D k) 1 1 (P k) G_tilde) -
          kroneckerDetEquiv (equivRxCorr 1 (D k)) (equivTxCorr 1 (P k))
            (1 / (n k : ℝ)) (ρ * β)) /
          Real.sqrt (kroneckerVariance (equivRxCorr 1 (D k)) (equivTxCorr 1 (P k))
            (1 / (n k : ℝ)) (ρ * β))) =
      (fun G_tilde ↦
        (mutualInfo ρ (totalChannel (D k) 1 1 (P k) G_tilde) -
          (2 * (n k : ℝ) * Real.log (1 + (ρ * β) *
            ((-1 + Real.sqrt (1 + 4 * (ρ * β))) / (2 * (ρ * β)))) -
            (n k : ℝ) * (ρ * β) *
              ((-1 + Real.sqrt (1 + 4 * (ρ * β))) / (2 * (ρ * β))) ^ 2)) /
          Real.sqrt (-Real.log (1 - (ρ * β) ^ 2 *
            ((-1 + Real.sqrt (1 + 4 * (ρ * β))) / (2 * (ρ * β))) ^ 4))) := by
    intro k
    funext G_tilde
    rw [sim_isotropic_detEquiv_eq (hn_pos k) (hD k) (hP k) hρ hβ,
      sim_isotropic_variance_eq (hn_pos k) (hD k) (hP k) hρ hβ]
  exact hclt.congr (fun k ↦ Filter.Eventually.of_forall (congrFun (heq k)))
    Filter.EventuallyEq.rfl

/-! ### 5. Joint Asymptotic Non-Vacuity Witness -/

/-- Joint non-vacuity witness under standard Lean axioms: a single-layer identity SIM
architecture with unit-modulus phases, proportional growing dimensions `n k = k + 1`, identity
correlation matrices `RR = RT = 1`, unit path loss `β = 1`, and arbitrary `ρ > 0` simultaneously
satisfies every hypothesis of the asymptotic EMI, CLT, and isotropic unitary theorems. -/
theorem sim_joint_asymptotic_witness {ρ : ℝ} (hρ : 0 < ρ) :
    let n : ℕ → ℕ := fun k ↦ k + 1
    let arch : ∀ k, SIMArchitecture (n k) (n k) (n k) (n k) 1 1 :=
      fun _ ↦ ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
    let φ : ∀ k, Fin 1 → Fin (n k) → ℂ := fun _ _ ↦ 1
    let ψ : ∀ k, Fin 1 → Fin (n k) → ℂ := fun _ _ ↦ 1
    let D : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (arch k).rxMatrix (ψ k)
    let P : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (arch k).txMatrix (φ k)
    let RR : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun _ ↦ 1
    let RT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun _ ↦ 1
    (∀ k, (∀ l, φ k l ∈ unitModulusSet (n k)) ∧ (∀ j, ψ k j ∈ unitModulusSet (n k))) ∧
    Tendsto n atTop atTop ∧
    (∀ k, 1 ≤ n k) ∧
    SatisfiesAssumption1 n n n n ∧
    (∀ k, (RR k).PosSemidef ∧ (RT k).PosSemidef) ∧
    SatisfiesAssumption2 RR RT ∧
    SatisfiesAssumption3 RR RT ∧
    (∃ C_D C_P : ℝ, 0 < C_D ∧ 0 < C_P ∧ ∀ k, ‖D k‖ ≤ C_D ∧ ‖P k‖ ≤ C_P) ∧
    (∃ c_D c_P : ℝ, 0 < c_D ∧ 0 < c_P ∧ ∀ k,
      c_D * ((RR k).trace.re / (n k : ℝ)) ≤ (equivRxCorr (RR k) (D k)).trace.re / (n k : ℝ) ∧
      c_P * ((RT k).trace.re / (n k : ℝ)) ≤
        (equivTxCorr (RT k) (P k)).trace.re / (n k : ℝ)) ∧
    (∀ k, equivRxCorr (RR k) (D k) ≠ 0 ∧ equivTxCorr (RT k) (P k) ≠ 0) ∧
    (∀ k, D k * (D k)ᴴ = 1 ∧ (P k)ᴴ * P k = 1) ∧
    IsKroneckerAsymptoticSchedule (K := n)
      (fun k ↦ D k * CFC.sqrt (RR k)) (fun k ↦ CFC.sqrt (RT k) * P k) ∧
    (∀ k, 0 < kroneckerDetEquiv (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
      (1 / (n k : ℝ)) (ρ * 1)) ∧
    (∃ v₀ : ℝ, 0 < v₀ ∧ ∀ k,
      v₀ ≤ kroneckerVariance (equivRxCorr (RR k) (D k)) (equivTxCorr (RT k) (P k))
        (1 / (n k : ℝ)) (ρ * 1)) := by
  dsimp only
  let n : ℕ → ℕ := fun k ↦ k + 1
  let arch : ∀ k, SIMArchitecture (n k) (n k) (n k) (n k) 1 1 :=
    fun _ ↦ ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
  let φ : ∀ k, Fin 1 → Fin (n k) → ℂ := fun _ _ ↦ 1
  let ψ : ∀ k, Fin 1 → Fin (n k) → ℂ := fun _ _ ↦ 1
  let D : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (arch k).rxMatrix (ψ k)
  let P : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (arch k).txMatrix (φ k)
  have hD_one : ∀ k, D k = 1 := fun k ↦ by
    simp [D, arch, SIMArchitecture.rxMatrix_def, ψ]
  have hP_one : ∀ k, P k = 1 := fun k ↦ by
    simp [P, arch, SIMArchitecture.txMatrix_def, φ]
  have hD : ∀ k, D k * (D k)ᴴ = 1 := fun k ↦ by simp [hD_one k]
  have hP : ∀ k, (P k)ᴴ * P k = 1 := fun k ↦ by simp [hP_one k]
  have hn_top : Tendsto n atTop atTop := tendsto_add_atTop_nat 1
  have hn_pos : ∀ k, 1 ≤ n k := fun k ↦ Nat.succ_pos k
  obtain ⟨h1, hPSD, h2, h3, hNorm, hTr⟩ := isotropic_sim_assumptions D P hn_pos hD hP
  have hSched := isKroneckerAsymptoticSchedule_sim D (fun _ ↦ 1) (fun _ ↦ 1) P
    hn_top h1 hPSD h2 h3 hNorm hTr
  have hne : ∀ k, equivRxCorr (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) (D k) ≠ 0 ∧
      equivTxCorr (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) (P k) ≠ 0 := by
    intro k
    rw [equivRxCorr_def, Matrix.mul_one, hD k, equivTxCorr_def, Matrix.mul_one, hP k]
    constructor <;>
    · intro h0
      have h10 := congrFun (congrFun h0 ⟨0, hn_pos k⟩) ⟨0, hn_pos k⟩
      simp at h10
  have hdet : ∀ k, 0 < kroneckerDetEquiv
      (equivRxCorr (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) (D k))
      (equivTxCorr (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) (P k))
      (1 / (n k : ℝ)) (ρ * 1) := fun k ↦ by
    have hα : 0 < 1 / (n k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (hn_pos k))
    exact kroneckerDetEquiv_pos (posSemidef_equivRxCorr (hPSD k).1 (D k)) (hne k).1
      (posSemidef_equivTxCorr (hPSD k).2 (P k)) (hne k).2 hα (mul_pos hρ zero_lt_one)
  have hvar := sim_variance_uniform_pos D (fun _ ↦ 1) (fun _ ↦ 1) P
    hn_top h1 hPSD h2 h3 hNorm hTr hρ zero_lt_one
  refine ⟨fun k ↦ ⟨fun _ ↦ one_mem_unitModulusSet (n k),
      fun _ ↦ one_mem_unitModulusSet (n k)⟩,
    hn_top, hn_pos, h1, hPSD, h2, h3, hNorm, hTr, hne, fun k ↦ ⟨hD k, hP k⟩,
    hSched, hdet, hvar⟩

end Papers.arxiv_2510_20307
