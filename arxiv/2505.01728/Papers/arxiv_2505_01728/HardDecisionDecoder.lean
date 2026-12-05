module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjie Yang, Pingzhi Fan, Zhiguo Ding,
   Jingqiu Gao, "Improved ALOHA-based URA with Index Modulation: Efficient Decoding and
   Analysis", arXiv:2505.01728 (v1), https://arxiv.org/abs/2505.01728. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_01728/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_01728.SystemModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hard-Decision-Based Decoder, SIC, and Energy Detection Termination

This module formalizes Section III (Eqs. (9)–(19), Fig. 2), Algorithm 1, and the FER and NSE
metrics from Section VI of Yang, Fan, Ding, and Gao, *Improved ALOHA-based URA with Index
Modulation: Efficient Decoding and Analysis* (`arXiv:2505.01728v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **CS pilot & CB-ML (Section III.A, Eqs. (9)–(10))**: `pilotSlice`,
  `pilotSlice_mimoReceivedSignal`, `samplePilotCov`, `cbmlCovariance`, `cbmlCovariance_posDef`,
  `cbmlCovariance_isUnit`, `cbmlOptimalStep`, `cbmlOptimalStep_nonneg_add`,
  `cbmlCovariance_update_eq`, `cbmlCovariance_update_inv`, `detectedPilotSet`.
- **CE & pilot decoding (Eqs. (11)–(12))**: `activePilotSubmatrix`, `mmseChannelEstimate`,
  `mmseChannelEstimate_noiseless`, `mmseChannelEstimateHermitian`,
  `mmseChannelEstimateHermitian_noiseless`, `decodedPilotBits`, `decodedPilotBits_pilotIndex`.
- **ML-SCD (Section III.B, Eqs. (13)–(14))**: `dataBitCol`, `dataBitCol_mimoReceivedSignal`,
  `mlScdObjective`, `mlScdOptimal`, `mlScdObjective_optimal_le`,
  `mlScdOptimal_noiseless_eq_zero`, `mlScdOptimal_noiseless_eq`.
- **IM demodulator, SIC & Algorithm 1 (Section III.C–D, Eqs. (15)–(16))**: `matchedSubslots`,
  `matchedSubslots_unique_recovery`, `sicSubtractSignal`, `subSlotSlice_sicSubtractSignal`,
  `sicSubtractSignal_exact`, `nonemptySubslots`, `selectMinLoadSubslot`, `hdShouldStop`,
  `hdDecoderStep`, `remainingUsers_strictly_decreasing`, `hdDecoder_terminates`.
- **Energy detection & Section VI metrics (Eqs. (17)–(19))**: `frobeniusNormSq`,
  `slotEnergyStat`, `idleDetectionProbApprox`, `idleFalseAlarmBoundApprox`,
  `idleFalseAlarm_sum_le_first`, `frameErrorRate`, `channelEstNSE`.

## Formalization Notes

* Section III.A prints $\hat{\mathcal{U}}_{n_s}^a = \{i \mid \xi_i \ge 0\}$; since CB-ML
  updates keep $\xi_i \ge 0$ for all $i$, active pilots require $\xi_i > 0$ (`detectedPilotSet`).
* Eq. (9) writes $\mathbf{a}_{i_{u'}} \mathbf{g}_{u'}^T \in \mathbb{C}^{M \times L_p}$ (the
  transpose of $\mathbf{g}_{u'} \mathbf{a}_{i_{u'}}^T$ matching $\mathbf{Y}_{n_s}[:, 1:L_p]$), and
  Eq. (11) acts on $(\mathbf{Y}_{n_s}^p)^T \in \mathbb{C}^{L_p \times M}$.
* Eq. (16) omits $\hat{\mathbf{g}}_u$ shown explicitly in Fig. 2.
* Algorithm 1 line 8 checks $|\hat{\mathcal{U}}_{n_s}^a| = 0$ on the global $\arg\min$ over all
  sub-slots; `selectMinLoadSubslot` restricts to nonempty sub-slots (`nonemptySubslots`).
-/

public section

namespace Papers.arxiv_2505_01728

open scoped ComplexOrder Matrix

/-! ### Section III.A: CS Pilot Signal, CB-ML Rank-One Update & Sherman–Morrison (Eqs. (9)–(10)) -/

/-- The `Lp`-column compressed-sensing pilot slice `Y_{n_s}^p = Y_{n_s}[:, 1:L_p]` on sub-slot
`ns`. -/
def pilotSlice {M nSlot Lp Lbd : ℕ} (Y : Matrix (Fin M) (Fin (nSlot * (Lp + Lbd))) ℂ)
    (ns : Fin nSlot) : Matrix (Fin M) (Fin Lp) ℂ :=
  Matrix.of fun m l ↦ subSlotSlice Y ns m (Fin.castAdd Lbd l)

theorem pilotSlice_def {M nSlot Lp Lbd : ℕ}
    (Y : Matrix (Fin M) (Fin (nSlot * (Lp + Lbd))) ℂ) (ns : Fin nSlot) :
    pilotSlice Y ns = Matrix.of fun m l ↦ subSlotSlice Y ns m (Fin.castAdd Lbd l) := by rfl

@[simp]
theorem pilotSlice_apply {M nSlot Lp Lbd : ℕ}
    (Y : Matrix (Fin M) (Fin (nSlot * (Lp + Lbd))) ℂ) (ns : Fin nSlot) (m : Fin M)
    (l : Fin Lp) : pilotSlice Y ns m l = subSlotSlice Y ns m (Fin.castAdd Lbd l) := by rfl

/-- Decomposition of the CS pilot slice of `mimoReceivedSignal` on sub-slot `ns` when each user
transmits `concatCodeword (A.col (idx u)) (sBPSK u)`. -/
theorem pilotSlice_mimoReceivedSignal {M Na nSlot Lp Lbd Np : ℕ}
    (g : Fin Na → Fin M → ℂ) (sAP : Fin Na → Fin nSlot → ℂ)
    (A : Matrix (Fin Lp) (Fin Np) ℂ) (idx : Fin Na → Fin Np) (sBPSK : Fin Na → Fin Lbd → ℝ)
    (noise : Matrix (Fin M) (Fin (nSlot * (Lp + Lbd))) ℂ) (ns : Fin nSlot) :
    pilotSlice (mimoReceivedSignal g
        (fun u ↦ spreadSignal (sAP u) (concatCodeword (A.col (idx u)) (sBPSK u))) noise) ns =
      (∑ u : Fin Na, sAP u ns • Matrix.vecMulVec (g u) (A.col (idx u))) +
        pilotSlice noise ns := by
  ext m l
  have hml := congrFun₂ (subSlotSlice_mimoReceivedSignal g sAP
    (fun u ↦ concatCodeword (A.col (idx u)) (sBPSK u)) noise ns) m (Fin.castAdd Lbd l)
  simp only [pilotSlice_apply, hml, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, concatCodeword_castAdd, Matrix.col_apply]

/-- Transposed pilot slice matching the `a_{i_u} g_u^T` orientation written in Eq. (9). -/
theorem pilotSlice_transpose_mimoReceivedSignal {M Na nSlot Lp Lbd Np : ℕ}
    (g : Fin Na → Fin M → ℂ) (sAP : Fin Na → Fin nSlot → ℂ)
    (A : Matrix (Fin Lp) (Fin Np) ℂ) (idx : Fin Na → Fin Np) (sBPSK : Fin Na → Fin Lbd → ℝ)
    (noise : Matrix (Fin M) (Fin (nSlot * (Lp + Lbd))) ℂ) (ns : Fin nSlot) :
    (pilotSlice (mimoReceivedSignal g
        (fun u ↦ spreadSignal (sAP u) (concatCodeword (A.col (idx u)) (sBPSK u))) noise) ns)ᵀ =
      (∑ u : Fin Na, sAP u ns • Matrix.vecMulVec (A.col (idx u)) (g u)) +
        (pilotSlice noise ns)ᵀ := by
  rw [pilotSlice_mimoReceivedSignal]
  ext l m
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Sample pilot covariance matrix `(1 / M) • (Ypᴴ * Yp)` from Eq. (10). -/
noncomputable def samplePilotCov {M Lp : ℕ} (Yp : Matrix (Fin M) (Fin Lp) ℂ) :
    Matrix (Fin Lp) (Fin Lp) ℂ :=
  (1 / (M : ℂ)) • (Ypᴴ * Yp)

theorem samplePilotCov_def {M Lp : ℕ} (Yp : Matrix (Fin M) (Fin Lp) ℂ) :
    samplePilotCov Yp = (1 / (M : ℂ)) • (Ypᴴ * Yp) := by rfl

/-- The sample pilot covariance matrix is positive semidefinite for every `M` and `Yp`. -/
theorem samplePilotCov_posSemidef {M Lp : ℕ} (Yp : Matrix (Fin M) (Fin Lp) ℂ) :
    (samplePilotCov Yp).PosSemidef := by
  rw [samplePilotCov_def]
  have hreal : (1 / (M : ℂ)) = ((1 / (M : ℝ) : ℝ) : ℂ) := by simp
  have hnonneg : (0 : ℂ) ≤ ((1 / (M : ℝ) : ℝ) : ℂ) :=
    RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩
  rw [hreal]
  exact (Matrix.posSemidef_conjTranspose_mul_self Yp).smul hnonneg

/-- CB-ML model covariance matrix `Σ = A * diag(ξ) * Aᴴ + σ² I` from Eq. (10). -/
def cbmlCovariance {Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ) (xi : Fin Np → ℝ)
    (sigmaSq : ℝ) : Matrix (Fin Lp) (Fin Lp) ℂ :=
  A * Matrix.diagonal (fun i ↦ (xi i : ℂ)) * Aᴴ +
    (sigmaSq : ℂ) • (1 : Matrix (Fin Lp) (Fin Lp) ℂ)

theorem cbmlCovariance_def {Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ) (xi : Fin Np → ℝ)
    (sigmaSq : ℝ) :
    cbmlCovariance A xi sigmaSq = A * Matrix.diagonal (fun i ↦ (xi i : ℂ)) * Aᴴ +
      (sigmaSq : ℂ) • (1 : Matrix (Fin Lp) (Fin Lp) ℂ) := by rfl

/-- `cbmlCovariance` is positive definite whenever `0 < sigmaSq` and `∀ i, 0 ≤ xi i`. -/
theorem cbmlCovariance_posDef {Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ) (xi : Fin Np → ℝ)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) (hxi : ∀ i, 0 ≤ xi i) :
    (cbmlCovariance A xi sigmaSq).PosDef := by
  rw [cbmlCovariance_def, add_comm]
  have hP : ((sigmaSq : ℂ) • (1 : Matrix (Fin Lp) (Fin Lp) ℂ)).PosDef :=
    (Matrix.PosDef.one (n := Fin Lp) (R := ℂ)).smul (RCLike.pos_iff.mpr ⟨hsigma, by simp⟩)
  have hQ : (Matrix.diagonal (fun i ↦ (xi i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨hxi i, by simp⟩
  exact hP.add_mul_posSemidef_mul_conjTranspose hQ A

/-- `cbmlCovariance` is automatically invertible when `0 < sigmaSq` and `∀ i, 0 ≤ xi i`. -/
theorem cbmlCovariance_isUnit {Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ) (xi : Fin Np → ℝ)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) (hxi : ∀ i, 0 ≤ xi i) :
    IsUnit (cbmlCovariance A xi sigmaSq) :=
  (cbmlCovariance_posDef A xi hsigma hxi).isUnit

/-- Optimal CB-ML coordinate update step `d₀` at pilot vector `a` from Eq. (10). -/
noncomputable def cbmlOptimalStep {Lp : ℕ} (SigmaInv SigmaHatY : Matrix (Fin Lp) (Fin Lp) ℂ)
    (a : Fin Lp → ℂ) (xi : ℝ) : ℝ :=
  max (((star a ⬝ᵥ (SigmaInv *ᵥ (SigmaHatY *ᵥ (SigmaInv *ᵥ a)))).re -
        (star a ⬝ᵥ (SigmaInv *ᵥ a)).re) /
      ((star a ⬝ᵥ (SigmaInv *ᵥ a)).re) ^ 2) (-xi)

theorem cbmlOptimalStep_def {Lp : ℕ} (SigmaInv SigmaHatY : Matrix (Fin Lp) (Fin Lp) ℂ)
    (a : Fin Lp → ℂ) (xi : ℝ) :
    cbmlOptimalStep SigmaInv SigmaHatY a xi =
      max (((star a ⬝ᵥ (SigmaInv *ᵥ (SigmaHatY *ᵥ (SigmaInv *ᵥ a)))).re -
            (star a ⬝ᵥ (SigmaInv *ᵥ a)).re) /
          ((star a ⬝ᵥ (SigmaInv *ᵥ a)).re) ^ 2) (-xi) := by rfl

/-- The CB-ML coordinate update preserves nonnegativity: `0 ≤ xi + cbmlOptimalStep ...`. -/
theorem cbmlOptimalStep_nonneg_add {Lp : ℕ} (SigmaInv SigmaHatY : Matrix (Fin Lp) (Fin Lp) ℂ)
    (a : Fin Lp → ℂ) (xi : ℝ) :
    0 ≤ xi + cbmlOptimalStep SigmaInv SigmaHatY a xi := by
  rw [cbmlOptimalStep_def]
  linarith [le_max_right
    (((star a ⬝ᵥ (SigmaInv *ᵥ (SigmaHatY *ᵥ (SigmaInv *ᵥ a)))).re -
      (star a ⬝ᵥ (SigmaInv *ᵥ a)).re) / ((star a ⬝ᵥ (SigmaInv *ᵥ a)).re) ^ 2) (-xi)]

/-- When `Sigma.PosDef` and `a ≠ 0`, `star a ⬝ᵥ (Sigma⁻¹ *ᵥ a)` has strictly positive real
part. -/
theorem cbmlQuadDenom_pos {Lp : ℕ} {Sigma : Matrix (Fin Lp) (Fin Lp) ℂ} (hSigma : Sigma.PosDef)
    {a : Fin Lp → ℂ} (ha : a ≠ 0) :
    0 < (star a ⬝ᵥ (Sigma⁻¹ *ᵥ a)).re :=
  (RCLike.pos_iff.mp (hSigma.inv.dotProduct_mulVec_pos ha)).1

/-- Rank-one covariance update identity for `cbmlCovariance` upon updating coordinate `t` of `xi`
by `d₀` (Eq. (10)). -/
theorem cbmlCovariance_update_eq {Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ) (xi : Fin Np → ℝ)
    (sigmaSq : ℝ) (t : Fin Np) (d₀ : ℝ) :
    cbmlCovariance A (Function.update xi t (xi t + d₀)) sigmaSq =
      cbmlCovariance A xi sigmaSq +
        (d₀ : ℂ) • Matrix.vecMulVec (A.col t) (star (A.col t)) := by
  have hdiag : Matrix.diagonal (fun k ↦ (Function.update xi t (xi t + d₀) k : ℂ)) =
      Matrix.diagonal (fun k ↦ (xi k : ℂ)) +
        Matrix.diagonal (fun k ↦ if k = t then (d₀ : ℂ) else 0) := by
    ext a b
    by_cases hab : a = b
    · subst hab; by_cases hat : a = t <;> simp [hat, Function.update_apply]
    · simp [hab]
  rw [cbmlCovariance_def, cbmlCovariance_def, hdiag, Matrix.mul_add, Matrix.add_mul,
    add_right_comm]
  congr 1; ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.col_apply, Pi.star_apply]
  rw [Finset.sum_eq_single t
    (fun k _ hkt ↦ by
      have h0 : (∑ x : Fin Np, A i x * (if x = k then if x = t then (d₀ : ℂ) else 0 else 0)) =
          0 := Finset.sum_eq_zero fun x _ ↦ by
        by_cases hxk : x = k
        · subst hxk; simp [hkt]
        · simp [hxk]
      rw [h0, zero_mul])
    (fun ht ↦ absurd (Finset.mem_univ t) ht)]
  rw [Finset.sum_eq_single t (fun x _ hxt ↦ by simp [hxt]) (fun ht ↦ absurd (Finset.mem_univ t) ht)]
  simp [mul_left_comm, mul_assoc]

private theorem vecMulVec_mulVec_conj_eq {Lp : ℕ} (B : Matrix (Fin Lp) (Fin Lp) ℂ)
    (a : Fin Lp → ℂ) :
    Matrix.vecMulVec (B *ᵥ a) (star a ᵥ* B) = B * Matrix.vecMulVec a (star a) * B := by
  ext i j
  calc ((B *ᵥ a) i) * ((star a ᵥ* B) j)
      = (∑ k : Fin Lp, B i k * a k) * (∑ l : Fin Lp, star a l * B l j) := rfl
    _ = ∑ k : Fin Lp, B i k * a k * (∑ l : Fin Lp, star a l * B l j) := Finset.sum_mul _ _ _
    _ = ∑ k : Fin Lp, ∑ l : Fin Lp, B i k * (a k * star a l) * B l j :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : Fin Lp, ∑ k : Fin Lp, (B i k * (a k * star a l)) * B l j := Finset.sum_comm
    _ = (B * Matrix.vecMulVec a (star a) * B) i j := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]

/-- **CB-ML Sherman–Morrison inverse update (Eq. (10))**: updating coordinate `t` of `xi` by `d₀`
while maintaining `0 ≤ xi t + d₀` updates `(cbmlCovariance A xi sigmaSq)⁻¹` via the exact
rank-one Sherman–Morrison formula. -/
theorem cbmlCovariance_update_inv {Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ) (xi : Fin Np → ℝ)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) (hxi : ∀ i, 0 ≤ xi i) (t : Fin Np) {d₀ : ℝ}
    (hd₀ : 0 ≤ xi t + d₀) :
    (cbmlCovariance A (Function.update xi t (xi t + d₀)) sigmaSq)⁻¹ =
      (cbmlCovariance A xi sigmaSq)⁻¹ -
        ((d₀ : ℂ) / (1 + (d₀ : ℂ) *
            (star (A.col t) ⬝ᵥ ((cbmlCovariance A xi sigmaSq)⁻¹ *ᵥ A.col t)))) •
          ((cbmlCovariance A xi sigmaSq)⁻¹ *
            Matrix.vecMulVec (A.col t) (star (A.col t)) *
            (cbmlCovariance A xi sigmaSq)⁻¹) := by
  have hSig := cbmlCovariance_posDef A xi hsigma hxi
  have hxi' : ∀ i, 0 ≤ Function.update xi t (xi t + d₀) i := fun i ↦ by
    rw [Function.update_apply]; split_ifs with h <;> [exact hd₀; exact hxi i]
  have hSig' := (cbmlCovariance_posDef A (Function.update xi t (xi t + d₀)) hsigma hxi').isUnit
  rw [cbmlCovariance_update_eq] at hSig' ⊢
  have hden := (Matrix.sherman_morrison_isUnit_add_smul_iff hSig.isUnit (d₀ : ℂ)
    (A.col t) (star (A.col t))).mp hSig'
  rw [Matrix.sherman_morrison_inv_add_smul_vecMulVec hSig.isUnit (d₀ : ℂ) hden,
    vecMulVec_mulVec_conj_eq]

/-- Detected active CS pilot index set `Û_{n_s}^a = {i | 0 < ξ_i}` (strict positivity
corresponding to Section III.A). -/
noncomputable def detectedPilotSet {Np : ℕ} (xi : Fin Np → ℝ) : Finset (Fin Np) :=
  Finset.univ.filter fun i ↦ 0 < xi i

theorem detectedPilotSet_def {Np : ℕ} (xi : Fin Np → ℝ) :
    detectedPilotSet xi = Finset.univ.filter fun i ↦ 0 < xi i := by rfl

@[simp]
theorem mem_detectedPilotSet {Np : ℕ} {xi : Fin Np → ℝ} {i : Fin Np} :
    i ∈ detectedPilotSet xi ↔ 0 < xi i := by simp [detectedPilotSet_def]

/-! ### Section III.A (cont.): MMSE / Least-Squares CE and Pilot Bit Decoding (Eqs. (11)–(12)) -/

/-- Active pilot submatrix `A[:, U] : Matrix (Fin Lp) U ℂ` formed from columns indexed by `U`. -/
def activePilotSubmatrix {Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ) (U : Finset (Fin Np)) :
    Matrix (Fin Lp) U ℂ :=
  Matrix.of fun l u ↦ A l u.1

theorem activePilotSubmatrix_def {Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) : activePilotSubmatrix A U = Matrix.of fun l u ↦ A l u.1 := by rfl

@[simp]
theorem activePilotSubmatrix_apply {Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) (l : Fin Lp) (u : U) :
    activePilotSubmatrix A U l u = A l u.1 := by rfl

/-- Channel estimate `((A_Uᵀ * A_U)⁻¹ * A_Uᵀ * Ypᵀ)` matching the transpose normal equations in
Eq. (11). -/
noncomputable def mmseChannelEstimate {M Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) (Yp : Matrix (Fin M) (Fin Lp) ℂ) : U → Fin M → ℂ :=
  fun u m ↦
    (((activePilotSubmatrix A U)ᵀ * activePilotSubmatrix A U)⁻¹ *
      (activePilotSubmatrix A U)ᵀ * Ypᵀ) u m

theorem mmseChannelEstimate_def {M Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) (Yp : Matrix (Fin M) (Fin Lp) ℂ) :
    mmseChannelEstimate A U Yp = fun u m ↦
      (((activePilotSubmatrix A U)ᵀ * activePilotSubmatrix A U)⁻¹ *
        (activePilotSubmatrix A U)ᵀ * Ypᵀ) u m := by rfl

@[simp]
theorem mmseChannelEstimate_apply {M Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) (Yp : Matrix (Fin M) (Fin Lp) ℂ) (u : U) (m : Fin M) :
    mmseChannelEstimate A U Yp u m =
      (((activePilotSubmatrix A U)ᵀ * activePilotSubmatrix A U)⁻¹ *
        (activePilotSubmatrix A U)ᵀ * Ypᵀ) u m := by rfl

private theorem pilot_sum_transpose_eq {M Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) (g : U → Fin M → ℂ) :
    (∑ u : U, Matrix.vecMulVec (g u) (A.col u.1))ᵀ =
      activePilotSubmatrix A U * Matrix.of fun u m ↦ g u m := by
  ext l m
  simp [Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
    mul_comm]

/-- Noiseless exact channel recovery for `mmseChannelEstimate`: if
`Yp = ∑ u : U, Matrix.vecMulVec (g u) (A.col u.1)` and `A_Uᵀ * A_U` is invertible, then
`mmseChannelEstimate A U Yp = g`. -/
theorem mmseChannelEstimate_noiseless {M Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) (g : U → Fin M → ℂ) {Yp : Matrix (Fin M) (Fin Lp) ℂ}
    (hYp : Yp = ∑ u : U, Matrix.vecMulVec (g u) (A.col u.1))
    (hGram : IsUnit ((activePilotSubmatrix A U)ᵀ * activePilotSubmatrix A U)) :
    mmseChannelEstimate A U Yp = g := by
  ext u m
  rw [mmseChannelEstimate_apply, hYp, pilot_sum_transpose_eq]
  set AU := activePilotSubmatrix A U
  set Gmat : Matrix U (Fin M) ℂ := Matrix.of fun v k ↦ g v k
  have hmul : (AUᵀ * AU)⁻¹ * AUᵀ * (AU * Gmat) = Gmat := by
    rw [Matrix.mul_assoc ((AUᵀ * AU)⁻¹) (AUᵀ) (AU * Gmat), ← Matrix.mul_assoc (AUᵀ) AU Gmat,
      ← Matrix.mul_assoc ((AUᵀ * AU)⁻¹) (AUᵀ * AU) Gmat,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hGram), Matrix.one_mul]
  rw [hmul]; rfl

/-- Hermitian least-squares channel estimate `((A_Uᴴ * A_U)⁻¹ * A_Uᴴ * Ypᵀ)`, guaranteed
nonsingular whenever `A_U` has full column rank over `ℂ`. -/
noncomputable def mmseChannelEstimateHermitian {M Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) (Yp : Matrix (Fin M) (Fin Lp) ℂ) : U → Fin M → ℂ :=
  fun u m ↦
    (((activePilotSubmatrix A U)ᴴ * activePilotSubmatrix A U)⁻¹ *
      (activePilotSubmatrix A U)ᴴ * Ypᵀ) u m

theorem mmseChannelEstimateHermitian_def {M Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) (Yp : Matrix (Fin M) (Fin Lp) ℂ) :
    mmseChannelEstimateHermitian A U Yp = fun u m ↦
      (((activePilotSubmatrix A U)ᴴ * activePilotSubmatrix A U)⁻¹ *
        (activePilotSubmatrix A U)ᴴ * Ypᵀ) u m := by rfl

/-- Noiseless exact channel recovery for `mmseChannelEstimateHermitian` whenever
`activePilotSubmatrix A U` has injective `mulVec`. -/
theorem mmseChannelEstimateHermitian_noiseless {M Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (U : Finset (Fin Np)) (g : U → Fin M → ℂ) {Yp : Matrix (Fin M) (Fin Lp) ℂ}
    (hYp : Yp = ∑ u : U, Matrix.vecMulVec (g u) (A.col u.1))
    (hAU : Function.Injective (activePilotSubmatrix A U).mulVec) :
    mmseChannelEstimateHermitian A U Yp = g := by
  ext u m
  rw [mmseChannelEstimateHermitian_def, hYp, pilot_sum_transpose_eq]
  set AU := activePilotSubmatrix A U
  set Gmat : Matrix U (Fin M) ℂ := Matrix.of fun v k ↦ g v k
  have hGram : IsUnit (AUᴴ * AU) := (Matrix.PosDef.conjTranspose_mul_self AU hAU).isUnit
  have hmul : (AUᴴ * AU)⁻¹ * AUᴴ * (AU * Gmat) = Gmat := by
    rw [Matrix.mul_assoc ((AUᴴ * AU)⁻¹) (AUᴴ) (AU * Gmat), ← Matrix.mul_assoc (AUᴴ) AU Gmat,
      ← Matrix.mul_assoc ((AUᴴ * AU)⁻¹) (AUᴴ * AU) Gmat,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hGram), Matrix.one_mul]
  rw [hmul]; rfl

/-- On real pilot codebooks (such as partial Hadamard matrices), the transpose and Hermitian
normal-equation channel estimators coincide. -/
theorem mmseChannelEstimateHermitian_eq_of_real {M Lp Np : ℕ} (A : Matrix (Fin Lp) (Fin Np) ℂ)
    (hAreal : ∀ l i, (A l i).im = 0) (U : Finset (Fin Np))
    (Yp : Matrix (Fin M) (Fin Lp) ℂ) :
    mmseChannelEstimateHermitian A U Yp = mmseChannelEstimate A U Yp := by
  have hH : (activePilotSubmatrix A U)ᴴ = (activePilotSubmatrix A U)ᵀ := by
    ext u l
    apply Complex.ext <;> simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, hAreal l u.1]
  ext u m
  rw [mmseChannelEstimateHermitian_def, mmseChannelEstimate_apply, hH]

/-- Pilot bit decoding `b̂^p = bin(idx)` from Eq. (12) (0-indexed matching `pilotIndex`). -/
def decodedPilotBits (Lbp : ℕ) (idx : Fin (2 ^ Lbp)) : Fin Lbp → Fin 2 :=
  natToBits Lbp idx.val

theorem decodedPilotBits_def (Lbp : ℕ) (idx : Fin (2 ^ Lbp)) :
    decodedPilotBits Lbp idx = natToBits Lbp idx.val := by rfl

@[simp]
theorem decodedPilotBits_apply (Lbp : ℕ) (idx : Fin (2 ^ Lbp)) (i : Fin Lbp) :
    decodedPilotBits Lbp idx i = natToBits Lbp idx.val i := by rfl

/-- Decoding a CS pilot index produced by `pilotIndex bp` recovers `bp` exactly. -/
@[simp]
theorem decodedPilotBits_pilotIndex {Lbp : ℕ} (bp : Fin Lbp → Fin 2) :
    decodedPilotBits Lbp (pilotIndex bp) = bp := by
  rw [decodedPilotBits_def, pilotIndex_def]
  exact natToBits_bitsToNat bp

/-! ### Section III.B: ML Superposed Codeword Decomposer (Eqs. (13)–(14)) -/

/-- The `lb`-th BPSK data column `Y_{n_s}[:, Lp + lb]` on sub-slot `ns` (Eq. (13)). -/
def dataBitCol {M nSlot Lp Lbd : ℕ} (Y : Matrix (Fin M) (Fin (nSlot * (Lp + Lbd))) ℂ)
    (ns : Fin nSlot) (lb : Fin Lbd) : Fin M → ℂ :=
  fun m ↦ subSlotSlice Y ns m (Fin.natAdd Lp lb)

theorem dataBitCol_def {M nSlot Lp Lbd : ℕ}
    (Y : Matrix (Fin M) (Fin (nSlot * (Lp + Lbd))) ℂ) (ns : Fin nSlot) (lb : Fin Lbd) :
    dataBitCol Y ns lb = fun m ↦ subSlotSlice Y ns m (Fin.natAdd Lp lb) := by rfl

@[simp]
theorem dataBitCol_apply {M nSlot Lp Lbd : ℕ}
    (Y : Matrix (Fin M) (Fin (nSlot * (Lp + Lbd))) ℂ) (ns : Fin nSlot) (lb : Fin Lbd)
    (m : Fin M) : dataBitCol Y ns lb m = subSlotSlice Y ns m (Fin.natAdd Lp lb) := by rfl

/-- Decomposition of the `lb`-th data bit column of `mimoReceivedSignal` on sub-slot `ns`
(Eq. (13)). -/
theorem dataBitCol_mimoReceivedSignal {M Na nSlot Lp Lbd : ℕ}
    (g : Fin Na → Fin M → ℂ) (sAP : Fin Na → Fin nSlot → ℂ)
    (a : Fin Na → Fin Lp → ℂ) (bd : Fin Na → Fin Lbd → Fin 2)
    (noise : Matrix (Fin M) (Fin (nSlot * (Lp + Lbd))) ℂ) (ns : Fin nSlot) (lb : Fin Lbd) :
    dataBitCol (mimoReceivedSignal g
        (fun u ↦ spreadSignal (sAP u) (concatCodeword (a u) (bpskMod (bd u)))) noise) ns lb =
      (fun m ↦ ∑ u : Fin Na, sAP u ns * (bpskMod (bd u) lb : ℂ) * g u m) +
        dataBitCol noise ns lb := by
  ext m
  have hml := congrFun₂ (subSlotSlice_mimoReceivedSignal g sAP
    (fun u ↦ concatCodeword (a u) (bpskMod (bd u))) noise ns) m (Fin.natAdd Lp lb)
  simp only [dataBitCol_apply, Pi.add_apply, hml, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, concatCodeword_natAdd]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Maximum-likelihood superposed codeword decomposition objective (Eq. (14)):
`‖yBit - ∑ u, bpskMod c u • gHat u‖₂²`. -/
noncomputable def mlScdObjective {M Na : ℕ} (yBit : Fin M → ℂ) (gHat : Fin Na → Fin M → ℂ)
    (c : Fin Na → Fin 2) : ℝ :=
  ∑ m : Fin M, ‖yBit m - ∑ u : Fin Na, (bpskMod c u : ℂ) * gHat u m‖ ^ 2

theorem mlScdObjective_def {M Na : ℕ} (yBit : Fin M → ℂ) (gHat : Fin Na → Fin M → ℂ)
    (c : Fin Na → Fin 2) :
    mlScdObjective yBit gHat c =
      ∑ m : Fin M, ‖yBit m - ∑ u : Fin Na, (bpskMod c u : ℂ) * gHat u m‖ ^ 2 := by rfl

/-- The ML-SCD objective is always nonnegative. -/
theorem mlScdObjective_nonneg {M Na : ℕ} (yBit : Fin M → ℂ) (gHat : Fin Na → Fin M → ℂ)
    (c : Fin Na → Fin 2) : 0 ≤ mlScdObjective yBit gHat c := by
  rw [mlScdObjective_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `mlScdObjective yBit gHat c = 0` iff `yBit` matches the noiseless superposition for `c`. -/
theorem mlScdObjective_eq_zero_iff {M Na : ℕ} (yBit : Fin M → ℂ) (gHat : Fin Na → Fin M → ℂ)
    (c : Fin Na → Fin 2) :
    mlScdObjective yBit gHat c = 0 ↔
      yBit = fun m ↦ ∑ u : Fin Na, (bpskMod c u : ℂ) * gHat u m := by
  rw [mlScdObjective_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨funext, fun h m ↦ congrFun h m⟩

private theorem exists_mlScd_minimizer {M Na : ℕ} (yBit : Fin M → ℂ)
    (gHat : Fin Na → Fin M → ℂ) :
    ∃ c : Fin Na → Fin 2, ∀ c' : Fin Na → Fin 2,
      mlScdObjective yBit gHat c ≤ mlScdObjective yBit gHat c' := by
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image Finset.univ (mlScdObjective yBit gHat)
    Finset.univ_nonempty
  exact ⟨c, fun c' ↦ hc c' (Finset.mem_univ c')⟩

/-- Exact ML superposed codeword decomposer `ĉ[l_B]` minimizing `mlScdObjective` over
`Fin Na → Fin 2` (Eq. (14)). -/
noncomputable def mlScdOptimal {M Na : ℕ} (yBit : Fin M → ℂ) (gHat : Fin Na → Fin M → ℂ) :
    Fin Na → Fin 2 :=
  Classical.choose (exists_mlScd_minimizer yBit gHat)

/-- Optimality of `mlScdOptimal`: its objective value is at most that of every candidate `c`. -/
theorem mlScdObjective_optimal_le {M Na : ℕ} (yBit : Fin M → ℂ) (gHat : Fin Na → Fin M → ℂ)
    (c : Fin Na → Fin 2) :
    mlScdObjective yBit gHat (mlScdOptimal yBit gHat) ≤ mlScdObjective yBit gHat c :=
  Classical.choose_spec (exists_mlScd_minimizer yBit gHat) c

/-- In the noiseless case with exact CSI, `mlScdOptimal` achieves zero ML objective. -/
theorem mlScdOptimal_noiseless_eq_zero {M Na : ℕ} (gHat : Fin Na → Fin M → ℂ)
    (cTrue : Fin Na → Fin 2) :
    mlScdObjective (fun m ↦ ∑ u : Fin Na, (bpskMod cTrue u : ℂ) * gHat u m) gHat
        (mlScdOptimal (fun m ↦ ∑ u : Fin Na, (bpskMod cTrue u : ℂ) * gHat u m) gHat) = 0 := by
  set yBit := fun m : Fin M ↦ ∑ u : Fin Na, (bpskMod cTrue u : ℂ) * gHat u m
  have hle := mlScdObjective_optimal_le yBit gHat cTrue
  have hzero : mlScdObjective yBit gHat cTrue = 0 :=
    (mlScdObjective_eq_zero_iff yBit gHat cTrue).mpr rfl
  linarith [mlScdObjective_nonneg yBit gHat (mlScdOptimal yBit gHat)]

/-- **Unique noiseless exact recovery of ML-SCD**: when the active channel vectors `{gHat u}` are
linearly independent over `ℂ`, `mlScdOptimal` recovers `cTrue` uniquely. -/
theorem mlScdOptimal_noiseless_eq {M Na : ℕ} {gHat : Fin Na → Fin M → ℂ}
    (hli : LinearIndependent ℂ gHat) (cTrue : Fin Na → Fin 2) :
    mlScdOptimal (fun m ↦ ∑ u : Fin Na, (bpskMod cTrue u : ℂ) * gHat u m) gHat = cTrue := by
  set yBit := fun m : Fin M ↦ ∑ u : Fin Na, (bpskMod cTrue u : ℂ) * gHat u m
  have heq := (mlScdObjective_eq_zero_iff yBit gHat (mlScdOptimal yBit gHat)).mp
    (mlScdOptimal_noiseless_eq_zero gHat cTrue)
  have hsum : (∑ u : Fin Na, (bpskMod cTrue u : ℂ) • gHat u) =
      ∑ u : Fin Na, (bpskMod (mlScdOptimal yBit gHat) u : ℂ) • gHat u := by
    ext m; simpa [yBit, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun heq m
  have hcoeff := (Fintype.linearIndependent_iffₛ.mp hli) _ _ hsum
  exact bpskMod_injective (funext fun u ↦ Complex.ofReal_injective (hcoeff u).symm)

/-! ### Section III.C–D: Pilot-Matching IM Demodulation, SIC, and Algorithm 1 (Eqs. (15)–(16)) -/

/-- Set of sub-slots in which CS pilot `p` is detected: `{ns | p ∈ Uhat ns}` (Eq. (15)). -/
def matchedSubslots {nSlot Np : ℕ} (Uhat : Fin nSlot → Finset (Fin Np)) (p : Fin Np) :
    Finset (Fin nSlot) :=
  Finset.univ.filter fun ns ↦ p ∈ Uhat ns

theorem matchedSubslots_def {nSlot Np : ℕ} (Uhat : Fin nSlot → Finset (Fin Np)) (p : Fin Np) :
    matchedSubslots Uhat p = Finset.univ.filter fun ns ↦ p ∈ Uhat ns := by rfl

@[simp]
theorem mem_matchedSubslots {nSlot Np : ℕ} {Uhat : Fin nSlot → Finset (Fin Np)} {p : Fin Np}
    {ns : Fin nSlot} : ns ∈ matchedSubslots Uhat p ↔ p ∈ Uhat ns := by simp [matchedSubslots_def]

/-- **Unique IM access-pattern recovery**: if pilot `p` is detected on sub-slot `ns` iff `ns ∈ S`
(no pilot collision and exact pilot detection), then `matchedSubslots Uhat p = S`. -/
theorem matchedSubslots_unique_recovery {nSlot Np : ℕ} {Uhat : Fin nSlot → Finset (Fin Np)}
    {p : Fin Np} {S : Finset (Fin nSlot)} (hmatch : ∀ ns, p ∈ Uhat ns ↔ ns ∈ S) :
    matchedSubslots Uhat p = S := by
  ext ns; rw [mem_matchedSubslots, hmatch]

/-- Under accurate collision-free pilot matching for a `k`-sparse access pattern `S`, the indicator
vector of `matchedSubslots Uhat p` satisfies `IsAccessPattern nSlot k`. -/
theorem matchedSubslots_isAccessPattern {nSlot k Np : ℕ} {Uhat : Fin nSlot → Finset (Fin Np)}
    {p : Fin Np} {S : Finset (Fin nSlot)} (hS : S.card = k)
    (hmatch : ∀ ns, p ∈ Uhat ns ↔ ns ∈ S) :
    IsAccessPattern nSlot k (accessPatternVec (matchedSubslots Uhat p)) := by
  rw [matchedSubslots_unique_recovery hmatch]; exact isAccessPattern_accessPatternVec hS

/-- Successive interference cancellation (SIC) update `Y - gHat ⊗ (sAPHat ⊗ cHat)` (Eq. (16),
with `gHat` as shown in Fig. 2). -/
def sicSubtractSignal {M nSlot Lc : ℕ} (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ)
    (gHat : Fin M → ℂ) (sAPHat : Fin nSlot → ℂ) (cHat : Fin Lc → ℂ) :
    Matrix (Fin M) (Fin (nSlot * Lc)) ℂ :=
  Y - Matrix.vecMulVec gHat (spreadSignal sAPHat cHat)

theorem sicSubtractSignal_def {M nSlot Lc : ℕ} (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ)
    (gHat : Fin M → ℂ) (sAPHat : Fin nSlot → ℂ) (cHat : Fin Lc → ℂ) :
    sicSubtractSignal Y gHat sAPHat cHat =
      Y - Matrix.vecMulVec gHat (spreadSignal sAPHat cHat) := by rfl

/-- Sub-slot slice decomposition of `sicSubtractSignal`. -/
theorem subSlotSlice_sicSubtractSignal {M nSlot Lc : ℕ}
    (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ) (gHat : Fin M → ℂ) (sAPHat : Fin nSlot → ℂ)
    (cHat : Fin Lc → ℂ) (ns : Fin nSlot) :
    subSlotSlice (sicSubtractSignal Y gHat sAPHat cHat) ns =
      subSlotSlice Y ns - sAPHat ns • Matrix.vecMulVec gHat cHat := by
  ext m l
  simp only [subSlotSlice_apply, sicSubtractSignal_def, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, spreadSignal_apply]
  ring

/-- **Exact SIC cancellation**: on a superposition of active users `u ∈ S` plus `noise`,
subtracting a decoded user `u₀ ∈ S` removes `u₀`'s contribution across every sub-slot while
leaving all remaining users `u ∈ S.erase u₀` intact. -/
theorem sicSubtractSignal_exact {ι : Type*} [DecidableEq ι] {M nSlot Lc : ℕ}
    (S : Finset ι) {u₀ : ι} (hu₀ : u₀ ∈ S) (g : ι → Fin M → ℂ)
    (sAP : ι → Fin nSlot → ℂ) (c : ι → Fin Lc → ℂ)
    (noise : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ) :
    sicSubtractSignal
        ((∑ u ∈ S, Matrix.vecMulVec (g u) (spreadSignal (sAP u) (c u))) + noise)
        (g u₀) (sAP u₀) (c u₀) =
      (∑ u ∈ S.erase u₀, Matrix.vecMulVec (g u) (spreadSignal (sAP u) (c u))) + noise := by
  rw [sicSubtractSignal_def, ← Finset.add_sum_erase S
    (fun u ↦ Matrix.vecMulVec (g u) (spreadSignal (sAP u) (c u))) hu₀]
  ext m k; simp only [Matrix.add_apply, Matrix.sub_apply]; ring

/-- Sub-slots with at least one detected active CS pilot (`0 < |Uhat ns|`). -/
def nonemptySubslots {nSlot Np : ℕ} (Uhat : Fin nSlot → Finset (Fin Np)) :
    Finset (Fin nSlot) :=
  Finset.univ.filter fun ns ↦ (Uhat ns).Nonempty

theorem nonemptySubslots_def {nSlot Np : ℕ} (Uhat : Fin nSlot → Finset (Fin Np)) :
    nonemptySubslots Uhat = Finset.univ.filter fun ns ↦ (Uhat ns).Nonempty := by rfl

@[simp]
theorem mem_nonemptySubslots {nSlot Np : ℕ} {Uhat : Fin nSlot → Finset (Fin Np)}
    {ns : Fin nSlot} : ns ∈ nonemptySubslots Uhat ↔ (Uhat ns).Nonempty := by
  simp [nonemptySubslots_def]

/-- Sub-slot selected in line 7 of Algorithm 1: a nonempty sub-slot with minimum active user
cardinality. -/
noncomputable def selectMinLoadSubslot {nSlot Np : ℕ} (Uhat : Fin nSlot → Finset (Fin Np))
    (hne : (nonemptySubslots Uhat).Nonempty) : Fin nSlot :=
  Classical.choose (Finset.exists_min_image (nonemptySubslots Uhat) (fun ns ↦ (Uhat ns).card) hne)

theorem selectMinLoadSubslot_mem {nSlot Np : ℕ} (Uhat : Fin nSlot → Finset (Fin Np))
    (hne : (nonemptySubslots Uhat).Nonempty) :
    selectMinLoadSubslot Uhat hne ∈ nonemptySubslots Uhat :=
  (Classical.choose_spec
    (Finset.exists_min_image (nonemptySubslots Uhat) (fun ns ↦ (Uhat ns).card) hne)).1

theorem selectMinLoadSubslot_card_le {nSlot Np : ℕ} (Uhat : Fin nSlot → Finset (Fin Np))
    (hne : (nonemptySubslots Uhat).Nonempty) {ns : Fin nSlot}
    (hns : ns ∈ nonemptySubslots Uhat) :
    (Uhat (selectMinLoadSubslot Uhat hne)).card ≤ (Uhat ns).card :=
  (Classical.choose_spec
    (Finset.exists_min_image (nonemptySubslots Uhat) (fun ns ↦ (Uhat ns).card) hne)).2 ns hns

/-- Algorithm 1 stopping condition (lines 8–10): either all sub-slots are idle or every nonempty
sub-slot exceeds the spatial antenna threshold `M`. -/
def hdShouldStop {nSlot Np : ℕ} (M : ℕ) (Uhat : Fin nSlot → Finset (Fin Np)) : Prop :=
  ∀ hne : (nonemptySubslots Uhat).Nonempty, M < (Uhat (selectMinLoadSubslot Uhat hne)).card

theorem hdShouldStop_iff {nSlot Np : ℕ} (M : ℕ) (Uhat : Fin nSlot → Finset (Fin Np)) :
    hdShouldStop M Uhat ↔ ∀ ns : Fin nSlot, (Uhat ns).card = 0 ∨ M < (Uhat ns).card := by
  constructor
  · intro h ns
    by_cases hns : (Uhat ns).Nonempty
    · right
      have hne : (nonemptySubslots Uhat).Nonempty := ⟨ns, mem_nonemptySubslots.mpr hns⟩
      exact lt_of_lt_of_le (h hne)
        (selectMinLoadSubslot_card_le Uhat hne (mem_nonemptySubslots.mpr hns))
    · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hns))
  · intro h hne
    have hmem := mem_nonemptySubslots.mp (selectMinLoadSubslot_mem Uhat hne)
    rcases h (selectMinLoadSubslot Uhat hne) with hc | hgt
    · exact absurd (Finset.card_eq_zero.mp hc) hmem.ne_empty
    · exact hgt

/-- One SIC iteration of Algorithm 1 updating both the residual received signal `Y` and the
per-sub-slot detected pilot sets `Uhat` by erasing pilot `p`. -/
def hdDecoderStep {M nSlot Lc Np : ℕ} (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ)
    (Uhat : Fin nSlot → Finset (Fin Np)) (p : Fin Np) (gHat : Fin M → ℂ)
    (sAPHat : Fin nSlot → ℂ) (cHat : Fin Lc → ℂ) :
    Matrix (Fin M) (Fin (nSlot * Lc)) ℂ × (Fin nSlot → Finset (Fin Np)) :=
  (sicSubtractSignal Y gHat sAPHat cHat, fun ns ↦ (Uhat ns).erase p)

theorem hdDecoderStep_def {M nSlot Lc Np : ℕ} (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ)
    (Uhat : Fin nSlot → Finset (Fin Np)) (p : Fin Np) (gHat : Fin M → ℂ)
    (sAPHat : Fin nSlot → ℂ) (cHat : Fin Lc → ℂ) :
    hdDecoderStep Y Uhat p gHat sAPHat cHat =
      (sicSubtractSignal Y gHat sAPHat cHat, fun ns ↦ (Uhat ns).erase p) := by rfl

@[simp]
theorem hdDecoderStep_fst {M nSlot Lc Np : ℕ} (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ)
    (Uhat : Fin nSlot → Finset (Fin Np)) (p : Fin Np) (gHat : Fin M → ℂ)
    (sAPHat : Fin nSlot → ℂ) (cHat : Fin Lc → ℂ) :
    (hdDecoderStep Y Uhat p gHat sAPHat cHat).1 = sicSubtractSignal Y gHat sAPHat cHat := by rfl

@[simp]
theorem hdDecoderStep_snd {M nSlot Lc Np : ℕ} (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ)
    (Uhat : Fin nSlot → Finset (Fin Np)) (p : Fin Np) (gHat : Fin M → ℂ)
    (sAPHat : Fin nSlot → ℂ) (cHat : Fin Lc → ℂ) :
    (hdDecoderStep Y Uhat p gHat sAPHat cHat).2 = fun ns ↦ (Uhat ns).erase p := by rfl

/-- On every valid SIC step canceling active user `u₀ ∈ S` with detected pilot `p ∈ Uhat ns₀`,
both `S.card` and total sub-slot pilot load `∑ ns, (Uhat ns).card` strictly decrease. -/
theorem remainingUsers_strictly_decreasing {ι : Type*} [DecidableEq ι] {M nSlot Lc Np : ℕ}
    (S : Finset ι) {u₀ : ι} (hu₀ : u₀ ∈ S) (Y : Matrix (Fin M) (Fin (nSlot * Lc)) ℂ)
    (Uhat : Fin nSlot → Finset (Fin Np)) {ns₀ : Fin nSlot} {p : Fin Np} (hp : p ∈ Uhat ns₀)
    (gHat : Fin M → ℂ) (sAPHat : Fin nSlot → ℂ) (cHat : Fin Lc → ℂ) :
    (S.erase u₀).card < S.card ∧
      ∑ ns : Fin nSlot, ((hdDecoderStep Y Uhat p gHat sAPHat cHat).2 ns).card <
        ∑ ns : Fin nSlot, (Uhat ns).card :=
  ⟨Finset.card_erase_lt_of_mem hu₀,
    Finset.sum_lt_sum (fun _ _ ↦ Finset.card_erase_le)
      ⟨ns₀, Finset.mem_univ ns₀, Finset.card_erase_lt_of_mem hp⟩⟩

/-- **Algorithm 1 termination theorem**: any execution trace
`Useq : ℕ → Fin nSlot → Finset (Fin Np)` strictly decreasing `∑ ns, (Useq t ns).card` while
`¬ hdShouldStop M (Useq t)` reaches `hdShouldStop M (Useq t)` within `∑ ns, (Useq 0 ns).card`
steps. -/
theorem hdDecoder_terminates {nSlot Np : ℕ} (M : ℕ)
    (Useq : ℕ → Fin nSlot → Finset (Fin Np))
    (hstep : ∀ t, ¬ hdShouldStop M (Useq t) →
      ∑ ns : Fin nSlot, (Useq (t + 1) ns).card < ∑ ns : Fin nSlot, (Useq t ns).card) :
    ∃ t ≤ ∑ ns : Fin nSlot, (Useq 0 ns).card, hdShouldStop M (Useq t) := by
  suffices hgen : ∀ bound t, ∑ ns : Fin nSlot, (Useq t ns).card ≤ bound →
      ∃ s ≤ bound, hdShouldStop M (Useq (t + s)) by
    simpa using hgen (∑ ns : Fin nSlot, (Useq 0 ns).card) 0 le_rfl
  intro bound
  induction bound with
  | zero =>
    intro t ht
    refine ⟨0, le_rfl, ?_⟩
    rw [add_zero, hdShouldStop_iff]
    intro ns; left
    have hns : (Useq t ns).card ≤ ∑ k : Fin nSlot, (Useq t k).card :=
      Finset.single_le_sum (fun k _ ↦ Nat.zero_le ((Useq t k).card)) (Finset.mem_univ ns)
    omega
  | succ b ih =>
    intro t ht
    by_cases hstop : hdShouldStop M (Useq t)
    · exact ⟨0, Nat.zero_le _, by simpa using hstop⟩
    · have hlt := hstep t hstop
      have hle : ∑ ns : Fin nSlot, (Useq (t + 1) ns).card ≤ b := by omega
      obtain ⟨s, hs, hdone⟩ := ih (t + 1) hle
      exact ⟨s + 1, Nat.succ_le_succ hs, by simpa [add_assoc, add_comm 1 s] using hdone⟩

/-! ### Section III.D & Section VI: Energy Detection Termination, FER, and NSE (Eqs. (17)–(19)) -/

/-- Squared Frobenius norm `‖G‖_F^2 = ∑ m, ∑ n, ‖G m n‖^2`. -/
noncomputable def frobeniusNormSq {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  ∑ m : Fin M, ∑ n : Fin N, ‖G m n‖ ^ 2

theorem frobeniusNormSq_def {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) :
    frobeniusNormSq G = ∑ m : Fin M, ∑ n : Fin N, ‖G m n‖ ^ 2 := by rfl

theorem frobeniusNormSq_nonneg {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) :
    0 ≤ frobeniusNormSq G := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusNormSq_eq_zero_iff {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) :
    frobeniusNormSq G = 0 ↔ G = 0 := by
  rw [frobeniusNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ sq_nonneg _, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ Matrix.ext h, fun h m n ↦ by simp [h]⟩

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- Equivalence between `frobeniusNormSq` and the squared Frobenius norm in Mathlib. -/
theorem frobeniusNormSq_eq_frobenius_norm_sq {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) :
    ‖G‖ ^ 2 = frobeniusNormSq G := by
  rw [Matrix.frobenius_norm_def, frobeniusNormSq_def]
  have hsum_nn : 0 ≤ ∑ m : Fin M, ∑ n : Fin N, ‖G m n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : ∀ m n, ‖G m n‖ ^ (2 : ℝ) = ‖G m n‖ ^ 2 := fun m n ↦ Real.rpow_two _
  simp_rw [h2, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt hsum_nn

end FrobeniusNorm

/-- Sub-slot energy detection statistic `v = (2 / σ²) * ‖Y_{n_s}‖_F^2` from Eq. (17). -/
noncomputable def slotEnergyStat {M Lc : ℕ} (Yns : Matrix (Fin M) (Fin Lc) ℂ)
    (sigmaSq : ℝ) : ℝ :=
  (2 / sigmaSq) * frobeniusNormSq Yns

theorem slotEnergyStat_def {M Lc : ℕ} (Yns : Matrix (Fin M) (Fin Lc) ℂ) (sigmaSq : ℝ) :
    slotEnergyStat Yns sigmaSq = (2 / sigmaSq) * ∑ m : Fin M, ∑ l : Fin Lc, ‖Yns m l‖ ^ 2 := by
  rfl

theorem slotEnergyStat_nonneg {M Lc : ℕ} (Yns : Matrix (Fin M) (Fin Lc) ℂ) {sigmaSq : ℝ}
    (hsigma : 0 ≤ sigmaSq) : 0 ≤ slotEnergyStat Yns sigmaSq := by
  rw [slotEnergyStat_def]
  have hsum : 0 ≤ ∑ m : Fin M, ∑ l : Fin Lc, ‖Yns m l‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_nonneg (div_nonneg (by norm_num) hsigma) hsum

/-- Gaussian CLT approximation of the idle-sub-slot detection probability `P_D^I` from Eq. (18). -/
noncomputable def idleDetectionProbApprox (lbs : ℕ) (tauE : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    ((tauE - 2 * ((lbs : ℝ) + 1)) / (2 * Real.sqrt ((lbs : ℝ) + 1)))

theorem idleDetectionProbApprox_def (lbs : ℕ) (tauE : ℝ) :
    idleDetectionProbApprox lbs tauE =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((tauE - 2 * ((lbs : ℝ) + 1)) / (2 * Real.sqrt ((lbs : ℝ) + 1))) := by rfl

theorem idleDetectionProbApprox_mem_Icc (lbs : ℕ) (tauE : ℝ) :
    idleDetectionProbApprox lbs tauE ∈ Set.Icc 0 1 := by
  rw [idleDetectionProbApprox_def]
  exact ⟨ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩

/-- `idleDetectionProbApprox lbs` is monotonically nondecreasing in threshold `tauE`. -/
theorem idleDetectionProbApprox_mono_tauE (lbs : ℕ) :
    Monotone (idleDetectionProbApprox lbs) := by
  intro t₁ t₂ ht
  rw [idleDetectionProbApprox_def, idleDetectionProbApprox_def]
  apply ProbabilityTheory.monotone_cdf
  have hden : 0 < 2 * Real.sqrt ((lbs : ℝ) + 1) := by positivity
  exact div_le_div_of_nonneg_right (sub_le_sub_right ht _) hden.le

/-- Gaussian CLT upper-bound approximation for the idle-sub-slot false alarm probability
`P_FA^I` from Eq. (19). -/
noncomputable def idleFalseAlarmBoundApprox (lbs : ℕ) (tauE snr : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    ((tauE - 2 * ((lbs : ℝ) + 1) * (1 + snr)) /
      (2 * (1 + snr * Real.sqrt ((lbs : ℝ) + 1))))

theorem idleFalseAlarmBoundApprox_def (lbs : ℕ) (tauE snr : ℝ) :
    idleFalseAlarmBoundApprox lbs tauE snr =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((tauE - 2 * ((lbs : ℝ) + 1) * (1 + snr)) /
          (2 * (1 + snr * Real.sqrt ((lbs : ℝ) + 1)))) := by rfl

theorem idleFalseAlarmBoundApprox_mem_Icc (lbs : ℕ) (tauE snr : ℝ) :
    idleFalseAlarmBoundApprox lbs tauE snr ∈ Set.Icc 0 1 := by
  rw [idleFalseAlarmBoundApprox_def]
  exact ⟨ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩

/-- For nonnegative `snr`, `idleFalseAlarmBoundApprox` is monotonically nondecreasing in
threshold `tauE`. -/
theorem idleFalseAlarmBoundApprox_mono_tauE (lbs : ℕ) {snr : ℝ} (hsnr : 0 ≤ snr) :
    Monotone (fun tauE ↦ idleFalseAlarmBoundApprox lbs tauE snr) := by
  intro t₁ t₂ ht
  dsimp only
  rw [idleFalseAlarmBoundApprox_def, idleFalseAlarmBoundApprox_def]
  apply ProbabilityTheory.monotone_cdf
  have hden : 0 < 2 * (1 + snr * Real.sqrt ((lbs : ℝ) + 1)) := by positivity
  exact div_le_div_of_nonneg_right (sub_le_sub_right ht _) hden.le

/-- Exact finite-mixture upper bound of Eq. (19):
`∑ n ∈ Icc 1 na, P n * P' n ≤ P' 1` whenever `0 ≤ P n`, `∑ P n ≤ 1`, `P' n ≤ P' 1`, and
`0 ≤ P' 1`. -/
theorem idleFalseAlarm_sum_le_first (na : ℕ) (P P' : ℕ → ℝ)
    (hPnonneg : ∀ n ∈ Finset.Icc 1 na, 0 ≤ P n) (hPsum : ∑ n ∈ Finset.Icc 1 na, P n ≤ 1)
    (hP'1 : 0 ≤ P' 1) (hP'le : ∀ n ∈ Finset.Icc 1 na, P' n ≤ P' 1) :
    ∑ n ∈ Finset.Icc 1 na, P n * P' n ≤ P' 1 := by
  calc ∑ n ∈ Finset.Icc 1 na, P n * P' n
      ≤ ∑ n ∈ Finset.Icc 1 na, P n * P' 1 :=
        Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hP'le n hn) (hPnonneg n hn)
    _ = (∑ n ∈ Finset.Icc 1 na, P n) * P' 1 := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * P' 1 := mul_le_mul_of_nonneg_right hPsum hP'1
    _ = P' 1 := one_mul _

/-- Frame error rate (FER) from Section VI: ratio `(sent \ decoded).card / sent.card` of
unrecovered transmitted frames to total transmitted frames. -/
noncomputable def frameErrorRate {Lbs : ℕ} (sent decoded : Finset (Fin Lbs → Fin 2)) : ℝ :=
  ((sent \ decoded).card : ℝ) / (sent.card : ℝ)

theorem frameErrorRate_def {Lbs : ℕ} (sent decoded : Finset (Fin Lbs → Fin 2)) :
    frameErrorRate sent decoded = ((sent \ decoded).card : ℝ) / (sent.card : ℝ) := by rfl

theorem frameErrorRate_nonneg {Lbs : ℕ} (sent decoded : Finset (Fin Lbs → Fin 2)) :
    0 ≤ frameErrorRate sent decoded := by rw [frameErrorRate_def]; positivity

theorem frameErrorRate_le_one {Lbs : ℕ} (sent decoded : Finset (Fin Lbs → Fin 2)) :
    frameErrorRate sent decoded ≤ 1 := by
  rw [frameErrorRate_def]
  by_cases h : sent.card = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)

@[simp]
theorem frameErrorRate_self {Lbs : ℕ} (sent : Finset (Fin Lbs → Fin 2)) :
    frameErrorRate sent sent = 0 := by simp [frameErrorRate_def]

theorem frameErrorRate_eq_zero_iff {Lbs : ℕ} {sent decoded : Finset (Fin Lbs → Fin 2)}
    (hsent : sent.Nonempty) : frameErrorRate sent decoded = 0 ↔ sent ⊆ decoded := by
  rw [frameErrorRate_def, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero]
  simp [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, hsent.ne_empty]

/-- When `decoded` outputs the same number of distinct codewords as `sent`, `frameErrorRate`
coincides with the false-decoded fraction `(decoded \ sent).card / sent.card` in Section VI. -/
theorem frameErrorRate_eq_falseDecode_of_card_eq {Lbs : ℕ}
    {sent decoded : Finset (Fin Lbs → Fin 2)} (hcard : decoded.card = sent.card) :
    frameErrorRate sent decoded = ((decoded \ sent).card : ℝ) / (sent.card : ℝ) := by
  rw [frameErrorRate_def]
  have hs := Finset.card_sdiff_add_card_inter sent decoded
  have hd := Finset.card_sdiff_add_card_inter decoded sent
  rw [Finset.inter_comm] at hd
  have hdiff : (sent \ decoded).card = (decoded \ sent).card := by omega
  rw [hdiff]

/-- Normalized squared error (NSE) of channel estimation from Section VI:
`‖Ghat - G‖_F^2 / ‖G‖_F^2`. -/
noncomputable def channelEstNSE {M Na : ℕ} (Ghat G : Matrix (Fin M) (Fin Na) ℂ) : ℝ :=
  frobeniusNormSq (Ghat - G) / frobeniusNormSq G

theorem channelEstNSE_def {M Na : ℕ} (Ghat G : Matrix (Fin M) (Fin Na) ℂ) :
    channelEstNSE Ghat G = frobeniusNormSq (Ghat - G) / frobeniusNormSq G := by rfl

theorem channelEstNSE_nonneg {M Na : ℕ} (Ghat G : Matrix (Fin M) (Fin Na) ℂ) :
    0 ≤ channelEstNSE Ghat G :=
  div_nonneg (frobeniusNormSq_nonneg _) (frobeniusNormSq_nonneg _)

@[simp]
theorem channelEstNSE_self {M Na : ℕ} (G : Matrix (Fin M) (Fin Na) ℂ) :
    channelEstNSE G G = 0 := by simp [channelEstNSE_def, frobeniusNormSq_eq_zero_iff]

theorem channelEstNSE_eq_zero_iff {M Na : ℕ} {Ghat G : Matrix (Fin M) (Fin Na) ℂ} (hG : G ≠ 0) :
    channelEstNSE Ghat G = 0 ↔ Ghat = G := by
  have hden : frobeniusNormSq G ≠ 0 := mt (frobeniusNormSq_eq_zero_iff G).mp hG
  rw [channelEstNSE_def, div_eq_zero_iff, or_iff_left hden, frobeniusNormSq_eq_zero_iff,
    sub_eq_zero]

end Papers.arxiv_2505_01728
