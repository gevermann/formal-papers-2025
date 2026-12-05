module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangjun Ma, Ali Arshad Nasir, Daniel
   Benevides da Costa, "Beamfocusing and Power Allocation for AN-Based PLS in Multiuser XL-MIMO
   with Multiple Eavesdroppers", arXiv:2503.14100 (v1), https://arxiv.org/abs/2503.14100v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2503_14100.ChannelModel

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Precoding Architecture, Null-Space AN Projection, Spectral Efficiency, and Problem P0

This module formalizes the downlink precoding and received signal model, signal and artificial
noise (AN) power allocation factors, the null-space AN projection matrix $\mathbf{V}$ (including
its exact trace and Frobenius norm identity $\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) =
N_{\mathrm{b}} - K$), raw and normalized spectral efficiencies, secrecy rates, and the max-min
secrecy rate problem $\mathcal{P}_0$ of Section II of `arXiv:2503.14100v1`, together with
compactness of the beamfocusing feasible set and continuity of the secrecy rate objective.

## Main declarations

* `Papers.arxiv_2503_14100.signalPowerFactor`, `Papers.arxiv_2503_14100.anPowerFactor`:
  per-LUE signal power factor $\epsilon_{\mathrm{s}} = \epsilon P_{\mathrm{b}} / K$ and per-antenna
  AN power factor $\epsilon_{\mathrm{a}} = (1 - \epsilon) P_{\mathrm{b}} / N_{\mathrm{b}}$.
* `Papers.arxiv_2503_14100.precodedSignal`, `Papers.arxiv_2503_14100.receivedSignal`:
  precoded transmit vector $\mathbf{x} = \sqrt{\epsilon_{\mathrm{s}}}\mathbf{W}\mathbf{s} +
  \sqrt{\epsilon_{\mathrm{a}}}\mathbf{V}\mathbf{z}_{\mathrm{a}}$ and received signal
  $y_u = \mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{x} + n_u$, with exact LUE AN cancellation.
* `Papers.arxiv_2503_14100.nullSpaceANMatrix`: null-space projection matrix
  $\mathbf{V} = \mathbf{I}_{N_{\mathrm{b}}} -
  \mathbf{H}_{\mathrm{b}}(\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}})^{-1}
  \mathbf{H}_{\mathrm{b}}^{\mathrm{H}}$, its Hermitian/idempotent/orthogonality properties, and
  `trace_conjTranspose_mul_nullSpaceANMatrix` proving
  $\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = N_{\mathrm{b}} - K$.
* `Papers.arxiv_2503_14100.spectralEfficiencyRaw`,
  `Papers.arxiv_2503_14100.spectralEfficiency`: raw and normalized spectral efficiency
  $R_{u,k}(\mathbf{W}, \epsilon)$ with proofs of their equivalence and LUE AN cancellation.
* `Papers.arxiv_2503_14100.lueRate`, `Papers.arxiv_2503_14100.eveRate`,
  `Papers.arxiv_2503_14100.secrecyRate`, `Papers.arxiv_2503_14100.minSecrecyRate`,
  `Papers.arxiv_2503_14100.IsFeasibleP0`, `Papers.arxiv_2503_14100.IsOptimalP0`:
  secrecy rate $S_{e,k}(\mathbf{W}, \epsilon)$, feasibility, optimality of Problem $\mathcal{P}_0$,
  compactness of the beamfocusing feasible set, and continuity of `minSecrecyRate`.

## Source correspondence

* Precoding, received signal, power allocation, and null-space AN matrix: Section II-A,
  Eqs. (5a)–(6), `journal.tex`, lines 228–244.
* Spectral efficiency and effective noise variance: Section II-A, Eq. (7), `journal.tex`,
  lines 245–258.
* Secrecy rate and Problem $\mathcal{P}_0$: Section II-B, Eq. (8), `journal.tex`, lines 262–275.

## Formalization Notes

* Section II-A, `journal.tex`, line 236 vs. Eq. (6) (line 243): line 236 states the normalization
  $\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = N_{\mathrm{b}}$, whereas the adopted
  null-space projection matrix $\mathbf{V}$ of Eq. (6) satisfies
  $\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = N_{\mathrm{b}} - K \ne N_{\mathrm{b}}$
  whenever $K \ge 1$ and $\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}$ is
  invertible (proved in `trace_conjTranspose_mul_nullSpaceANMatrix` and
  `trace_conjTranspose_mul_nullSpaceANMatrix_ne`; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14100

open scoped Matrix ComplexConjugate

/-! ### Power Allocation Factors, Precoded Signal, and Null-Space AN Projection -/

/-- Per-LUE signal power factor $\epsilon_{\mathrm{s}} = \epsilon P_{\mathrm{b}} / K$. -/
noncomputable def signalPowerFactor (eps Pb : ℝ) (K : ℕ) : ℝ := eps * Pb / (K : ℝ)

/-- Per-antenna AN factor $\epsilon_{\mathrm{a}} = (1-\epsilon)P_{\mathrm{b}}/N_{\mathrm{b}}$. -/
noncomputable def anPowerFactor (eps Pb : ℝ) (Nb : ℕ) : ℝ := (1 - eps) * Pb / (Nb : ℝ)

theorem signalPowerFactor_def (eps Pb : ℝ) (K : ℕ) :
    signalPowerFactor eps Pb K = eps * Pb / (K : ℝ) := rfl
theorem anPowerFactor_def (eps Pb : ℝ) (Nb : ℕ) :
    anPowerFactor eps Pb Nb = (1 - eps) * Pb / (Nb : ℝ) := rfl
theorem signalPowerFactor_pos {eps Pb : ℝ} {K : ℕ} (heps : 0 < eps) (hPb : 0 < Pb) (hK : 0 < K) :
    0 < signalPowerFactor eps Pb K := div_pos (mul_pos heps hPb) (Nat.cast_pos.mpr hK)
theorem signalPowerFactor_nonneg {eps Pb : ℝ} (K : ℕ) (heps : 0 ≤ eps) (hPb : 0 ≤ Pb) :
    0 ≤ signalPowerFactor eps Pb K := div_nonneg (mul_nonneg heps hPb) (Nat.cast_nonneg K)
theorem anPowerFactor_nonneg {eps Pb : ℝ} (Nb : ℕ) (heps : eps ≤ 1) (hPb : 0 ≤ Pb) :
    0 ≤ anPowerFactor eps Pb Nb :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr heps) hPb) (Nat.cast_nonneg Nb)
theorem anPowerFactor_pos {eps Pb : ℝ} {Nb : ℕ} (heps : eps < 1) (hPb : 0 < Pb) (hNb : 0 < Nb) :
    0 < anPowerFactor eps Pb Nb :=
  div_pos (mul_pos (sub_pos.mpr heps) hPb) (Nat.cast_pos.mpr hNb)

/-- Under full power normalization ($\mathrm{tr}(\mathbf{W}^{\mathrm{H}}\mathbf{W}) = K$ and
$\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = N_{\mathrm{b}}$),
$K\epsilon_{\mathrm{s}} + N_{\mathrm{b}}\epsilon_{\mathrm{a}} = P_{\mathrm{b}}$. -/
theorem signalPowerFactor_mul_add_anPowerFactor_mul (eps Pb : ℝ) {K Nb : ℕ}
    (hK : K ≠ 0) (hNb : Nb ≠ 0) :
    signalPowerFactor eps Pb K * (K : ℝ) + anPowerFactor eps Pb Nb * (Nb : ℝ) = Pb := by
  unfold signalPowerFactor anPowerFactor
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hNbr : (Nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNb
  rw [div_mul_cancel₀ _ hKr, div_mul_cancel₀ _ hNbr]; ring

/-- When $\|\mathbf{W}\|_{\mathrm{F}}^2 \le K$, the total allocated signal and AN power is bounded
above by the BS transmit power budget $P_{\mathrm{b}}$. -/
theorem signalPowerFactor_mul_frobeniusNormSq_add_anPowerFactor_mul_le
    {Nb K : ℕ} (W : Matrix (Fin Nb) (Fin K) ℂ) (eps Pb : ℝ)
    (hNb : Nb ≠ 0) (heps : 0 ≤ eps) (hPb : 0 ≤ Pb) (hW : frobeniusNormSq W ≤ (K : ℝ)) :
    signalPowerFactor eps Pb K * frobeniusNormSq W +
      anPowerFactor eps Pb Nb * (Nb : ℝ) ≤ Pb := by
  have hNbr : (Nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNb
  have han : anPowerFactor eps Pb Nb * (Nb : ℝ) = (1 - eps) * Pb := div_mul_cancel₀ _ hNbr
  by_cases hK : K = 0
  · subst hK
    have hW0 : frobeniusNormSq W = 0 := le_antisymm (by simpa using hW) (frobeniusNormSq_nonneg W)
    rw [hW0, mul_zero, zero_add, han]; nlinarith
  · have hsig :
      signalPowerFactor eps Pb K * frobeniusNormSq W ≤ signalPowerFactor eps Pb K * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hW (signalPowerFactor_nonneg K heps hPb)
    linarith [signalPowerFactor_mul_add_anPowerFactor_mul eps Pb hK hNb]

/-- Precoded BS transmit signal vector
$\mathbf{x} = \sqrt{\epsilon_{\mathrm{s}}}\mathbf{W}\mathbf{s} +
\sqrt{\epsilon_{\mathrm{a}}}\mathbf{V}\mathbf{z}_{\mathrm{a}} \in \mathbb{C}^{N_{\mathrm{b}}}$. -/
noncomputable def precodedSignal {Nb K : ℕ} (W : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (eps Pb : ℝ)
    (s : Fin K → ℂ) (za : Fin Nb → ℂ) : Fin Nb → ℂ :=
  ((Real.sqrt (signalPowerFactor eps Pb K) : ℝ) : ℂ) • W.mulVec s +
    ((Real.sqrt (anPowerFactor eps Pb Nb) : ℝ) : ℂ) • V.mulVec za

/-- Received scalar signal $y_u = \mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{x} + n_u$ at
single-antenna UE-$u$ with channel vector $\mathbf{h}_{u\mathrm{b}}$ and AWGN sample $n_u$. -/
noncomputable def receivedSignal {Nb : ℕ} (hu x : Fin Nb → ℂ) (nu : ℂ) : ℂ :=
  channelInner hu x + nu

theorem precodedSignal_def {Nb K : ℕ} (W : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (eps Pb : ℝ) (s : Fin K → ℂ) (za : Fin Nb → ℂ) :
    precodedSignal W V eps Pb s za =
      ((Real.sqrt (signalPowerFactor eps Pb K) : ℝ) : ℂ) • W.mulVec s +
        ((Real.sqrt (anPowerFactor eps Pb Nb) : ℝ) : ℂ) • V.mulVec za := rfl

theorem receivedSignal_def {Nb : ℕ} (hu x : Fin Nb → ℂ) (nu : ℂ) :
    receivedSignal hu x nu = channelInner hu x + nu := rfl

/-- Null-space artificial noise projection matrix
$\mathbf{V} = \mathbf{I}_{N_{\mathrm{b}}} -
\mathbf{H}_{\mathrm{b}}(\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}})^{-1}
\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}$. -/
noncomputable def nullSpaceANMatrix {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  1 - Hb * (Hbᴴ * Hb)⁻¹ * Hbᴴ
theorem nullSpaceANMatrix_def {Nb K : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ) :
    nullSpaceANMatrix Hb = 1 - Hb * (Hbᴴ * Hb)⁻¹ * Hbᴴ := rfl

/-- The null-space AN matrix $\mathbf{V}$ is Hermitian ($\mathbf{V}^{\mathrm{H}} = \mathbf{V}$). -/
@[simp, grind =] theorem nullSpaceANMatrix_conjTranspose {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) : (nullSpaceANMatrix Hb)ᴴ = nullSpaceANMatrix Hb := by
  unfold nullSpaceANMatrix
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Left multiplication of $\mathbf{V}$ by $\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}$ vanishes
($\mathbf{H}_{\mathrm{b}}^{\mathrm{H}} \mathbf{V} = \mathbf{0}$) whenever
$\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}$ is invertible. -/
theorem conjTranspose_mul_nullSpaceANMatrix {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb)) :
    Hbᴴ * nullSpaceANMatrix Hb = 0 := by
  unfold nullSpaceANMatrix
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (Hbᴴ * Hb) ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.one_mul, sub_self]

/-- Right multiplication of $\mathbf{V}$ by $\mathbf{H}_{\mathrm{b}}$ vanishes
($\mathbf{V}\mathbf{H}_{\mathrm{b}} = \mathbf{0}$) whenever
$\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}$ is invertible. -/
theorem nullSpaceANMatrix_mul_channel {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb)) :
    nullSpaceANMatrix Hb * Hb = 0 := by
  unfold nullSpaceANMatrix
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (Hb * (Hbᴴ * Hb)⁻¹),
    Matrix.mul_assoc Hb,
    Matrix.nonsing_inv_mul (Hbᴴ * Hb) ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.mul_one, sub_self]

/-- The null-space AN matrix $\mathbf{V}$ is an idempotent projection ($\mathbf{V}^2 = \mathbf{V}$)
whenever $\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}$ is invertible. -/
theorem nullSpaceANMatrix_mul_self {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb)) :
    nullSpaceANMatrix Hb * nullSpaceANMatrix Hb = nullSpaceANMatrix Hb := by
  calc
    nullSpaceANMatrix Hb * nullSpaceANMatrix Hb
      = nullSpaceANMatrix Hb * 1 - (nullSpaceANMatrix Hb * Hb) * (Hbᴴ * Hb)⁻¹ * Hbᴴ := by
        change nullSpaceANMatrix Hb * (1 - Hb * (Hbᴴ * Hb)⁻¹ * Hbᴴ) = _
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = nullSpaceANMatrix Hb := by
        rw [Matrix.mul_one, nullSpaceANMatrix_mul_channel Hb h, Matrix.zero_mul,
          Matrix.zero_mul, sub_zero]

/-- Every column $\mathbf{v}_n$ of the null-space AN matrix $\mathbf{V}$ is orthogonal to every LUE
channel column $\mathbf{h}_{k\mathrm{b}}$. -/
theorem channelInner_lue_nullSpaceANMatrix_eq_zero {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb)) (k : Fin K) (n : Fin Nb) :
    channelInner (fun m ↦ Hb m k) (fun m ↦ nullSpaceANMatrix Hb m n) = 0 := by
  have hmul : (Hbᴴ * nullSpaceANMatrix Hb) k n = 0 := by
    rw [conjTranspose_mul_nullSpaceANMatrix Hb h, Matrix.zero_apply]
  rw [channelInner_def]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hmul

/-- Signal-level null-space AN cancellation at every legitimate user $k$: the AN component
$\sqrt{\epsilon_{\mathrm{a}}}\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}}\mathbf{V}\mathbf{z}_{\mathrm{a}}$
vanishes identically for every AN vector $\mathbf{z}_{\mathrm{a}}$, so $y_k$ equals the AN-free
received signal. -/
theorem receivedSignal_lue_nullSpaceAN_eq {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb))
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps Pb : ℝ)
    (s : Fin K → ℂ) (za : Fin Nb → ℂ) (nk : ℂ) (k : Fin K) :
    receivedSignal (fun m ↦ Hb m k)
        (precodedSignal W (nullSpaceANMatrix Hb) eps Pb s za) nk =
      receivedSignal (fun m ↦ Hb m k)
        (precodedSignal W (nullSpaceANMatrix Hb) eps Pb s 0) nk := by
  rw [receivedSignal_def, receivedSignal_def, precodedSignal_def, precodedSignal_def]
  congr 1
  rw [channelInner_def, channelInner_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero]
  suffices hzero :
      ∑ n : Fin Nb, star (Hb n k) *
        (((Real.sqrt (anPowerFactor eps Pb Nb) : ℝ) : ℂ) *
          (nullSpaceANMatrix Hb).mulVec za n) = 0 by
    rw [hzero, add_zero]
  have hmul : ((Hbᴴ * nullSpaceANMatrix Hb).mulVec za) k = 0 := by
    rw [conjTranspose_mul_nullSpaceANMatrix Hb h, Matrix.zero_mulVec, Pi.zero_apply]
  have hinner : ∑ n : Fin Nb, star (Hb n k) * (nullSpaceANMatrix Hb).mulVec za n = 0 := by
    rw [← Matrix.mulVec_mulVec] at hmul
    simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using hmul
  calc
    ∑ n : Fin Nb, star (Hb n k) *
        (((Real.sqrt (anPowerFactor eps Pb Nb) : ℝ) : ℂ) *
          (nullSpaceANMatrix Hb).mulVec za n)
      = ((Real.sqrt (anPowerFactor eps Pb Nb) : ℝ) : ℂ) *
          ∑ n : Fin Nb, star (Hb n k) * (nullSpaceANMatrix Hb).mulVec za n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
    _ = 0 := by rw [hinner, mul_zero]

/-- Exact trace of the null-space AN projection matrix:
$\mathrm{tr}(\mathbf{V}) = N_{\mathrm{b}} - K$ whenever
$\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}$ is invertible. -/
theorem trace_nullSpaceANMatrix {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb)) :
    Matrix.trace (nullSpaceANMatrix Hb) = (Nb : ℂ) - (K : ℂ) := by
  rw [nullSpaceANMatrix_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have htr : Matrix.trace (Hb * (Hbᴴ * Hb)⁻¹ * Hbᴴ) = (K : ℂ) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc ((Hbᴴ * Hb)⁻¹),
      Matrix.nonsing_inv_mul (Hbᴴ * Hb) ((Matrix.isUnit_iff_isUnit_det _).mp h),
      Matrix.trace_one, Fintype.card_fin]
  rw [htr]

/-- Exact trace of $\mathbf{V}^{\mathrm{H}}\mathbf{V}$ for the null-space AN projection matrix:
$\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = N_{\mathrm{b}} - K$ whenever
$\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}$ is invertible. -/
theorem trace_conjTranspose_mul_nullSpaceANMatrix {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb)) :
    Matrix.trace ((nullSpaceANMatrix Hb)ᴴ * nullSpaceANMatrix Hb) = (Nb : ℂ) - (K : ℂ) := by
  rw [nullSpaceANMatrix_conjTranspose, nullSpaceANMatrix_mul_self Hb h,
    trace_nullSpaceANMatrix Hb h]

/-- Exact squared Frobenius norm of the null-space AN projection matrix:
$\|\mathbf{V}\|_{\mathrm{F}}^2 = N_{\mathrm{b}} - K$ whenever
$\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}$ is invertible. -/
theorem frobeniusNormSq_nullSpaceANMatrix {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb)) :
    frobeniusNormSq (nullSpaceANMatrix Hb) = (Nb : ℝ) - (K : ℝ) := by
  rw [← trace_conjTranspose_mul_self_re, trace_conjTranspose_mul_nullSpaceANMatrix Hb h]
  simp

/-- Discrepancy witness for Section II-A (`journal.tex`, line 236 vs. Eq. (6)): whenever $K \ge 1$
and $\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}$ is invertible, the null-space AN
projection matrix $\mathbf{V}$ of Eq. (6) has trace $\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V})
= N_{\mathrm{b}} - K \ne N_{\mathrm{b}}$, so it does not satisfy the unit-antenna normalization
$\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = N_{\mathrm{b}}$ stated in line 236. -/
theorem trace_conjTranspose_mul_nullSpaceANMatrix_ne {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb)) (hK : 0 < K) :
    Matrix.trace ((nullSpaceANMatrix Hb)ᴴ * nullSpaceANMatrix Hb) ≠ (Nb : ℂ) := by
  rw [trace_conjTranspose_mul_nullSpaceANMatrix Hb h]
  intro heq
  have hK0 : (K : ℂ) = 0 := sub_eq_self.mp heq
  exact Nat.ne_of_gt hK (Nat.cast_eq_zero.mp hK0)

/-- Repaired power-budget inequality for the adopted null-space AN projection matrix $\mathbf{V}$
of Eq. (6): when $\|\mathbf{W}\|_{\mathrm{F}}^2 \le K$, the actual combined signal and AN transmit
power $\epsilon_{\mathrm{s}}\|\mathbf{W}\|_{\mathrm{F}}^2 +
\epsilon_{\mathrm{a}}\|\mathbf{V}\|_{\mathrm{F}}^2$ remains within the BS transmit power budget
$P_{\mathrm{b}}$ (with slack $(1 - \epsilon) P_{\mathrm{b}} K / N_{\mathrm{b}}$). -/
theorem signalPowerFactor_mul_frobeniusNormSq_add_anPowerFactor_mul_nullSpaceANMatrix_le
    {Nb K : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb))
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps Pb : ℝ)
    (hNb : Nb ≠ 0) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (hPb : 0 ≤ Pb)
    (hW : frobeniusNormSq W ≤ (K : ℝ)) :
    signalPowerFactor eps Pb K * frobeniusNormSq W +
      anPowerFactor eps Pb Nb * frobeniusNormSq (nullSpaceANMatrix Hb) ≤ Pb := by
  rw [frobeniusNormSq_nullSpaceANMatrix Hb h]
  have hle : (Nb : ℝ) - (K : ℝ) ≤ (Nb : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have han : anPowerFactor eps Pb Nb * ((Nb : ℝ) - (K : ℝ)) ≤
      anPowerFactor eps Pb Nb * (Nb : ℝ) :=
    mul_le_mul_of_nonneg_left hle (anPowerFactor_nonneg Nb heps1 hPb)
  linarith [signalPowerFactor_mul_frobeniusNormSq_add_anPowerFactor_mul_le W eps Pb hNb heps0 hPb
    hW]

/-! ### Spectral Efficiency, Secrecy Rate, and Problem P0 -/

/-- Desired confidential signal power gain $|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{w}_k|^2$
at UE-$u$ for LUE-$k$'s stream. -/
noncomputable def signalGainSq {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) : ℝ :=
  ‖channelInner hu (fun n ↦ W n k)‖ ^ 2

/-- Multiuser interference power
$\|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{W}_k\|^2 =
\sum_{j \in \mathcal{K} \setminus \{k\}} |\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{w}_j|^2$
at UE-$u$ when decoding LUE-$k$'s stream. -/
noncomputable def interfererPower {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, ‖channelInner hu (fun n ↦ W n j)‖ ^ 2

/-- Total precoded signal power
$\|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{W}\|^2 =
\sum_{j \in \mathcal{K}} |\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{w}_j|^2$
received at UE-$u$ across all $K$ data streams. -/
noncomputable def totalPrecodedPower {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) : ℝ :=
  ∑ j : Fin K, ‖channelInner hu (fun n ↦ W n j)‖ ^ 2

theorem signalGainSq_def {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    signalGainSq hu W k = ‖channelInner hu (fun n ↦ W n k)‖ ^ 2 := rfl
theorem interfererPower_def {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    interfererPower hu W k =
      ∑ j ∈ Finset.univ.erase k, ‖channelInner hu (fun n ↦ W n j)‖ ^ 2 := rfl
theorem totalPrecodedPower_def {Nb K : ℕ} (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) :
    totalPrecodedPower hu W = ∑ j : Fin K, ‖channelInner hu (fun n ↦ W n j)‖ ^ 2 := rfl
theorem signalGainSq_nonneg {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) : 0 ≤ signalGainSq hu W k :=
  sq_nonneg _
theorem interfererPower_nonneg {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) : 0 ≤ interfererPower hu W k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem totalPrecodedPower_nonneg {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) : 0 ≤ totalPrecodedPower hu W :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The desired signal gain $|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{w}_k|^2$ and the
multiuser interference power $\|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{W}_k\|^2$ sum to the
total precoded power $\|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{W}\|^2$. -/
theorem signalGainSq_add_interfererPower {Nb K : ℕ}
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    signalGainSq hu W k + interfererPower hu W k = totalPrecodedPower hu W :=
  Finset.add_sum_erase Finset.univ (fun j ↦ ‖channelInner hu (fun n ↦ W n j)‖ ^ 2)
    (Finset.mem_univ k)

/-- In a single-LUE system ($K \le 1$), the multiuser interference power
$\|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{W}_k\|^2$ is identically zero. -/
theorem interfererPower_eq_zero_of_subsingleton {Nb K : ℕ} [Subsingleton (Fin K)]
    (hu : Fin Nb → ℂ) (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    interfererPower hu W k = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  exfalso; exact (Finset.mem_erase.mp hj).1 (Subsingleton.elim j k)

/-- Artificial noise jamming power
$\|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{V}\|^2 =
\sum_{n=1}^{N_{\mathrm{b}}} |\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}} \mathbf{v}_n|^2$
received at UE-$u$ from the AN precoding matrix $\mathbf{V}$. -/
noncomputable def anJammingPower {Nb : ℕ}
    (hu : Fin Nb → ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) : ℝ :=
  ∑ n : Fin Nb, ‖channelInner hu (fun m ↦ V m n)‖ ^ 2

theorem anJammingPower_def {Nb : ℕ} (hu : Fin Nb → ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) :
    anJammingPower hu V = ∑ n : Fin Nb, ‖channelInner hu (fun m ↦ V m n)‖ ^ 2 := rfl
theorem anJammingPower_nonneg {Nb : ℕ} (hu : Fin Nb → ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) :
    0 ≤ anJammingPower hu V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Because $\mathbf{V}$ projects onto the null space of $\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}$,
the AN jamming power $\|\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}} \mathbf{V}\|^2$ at every legitimate
user $k$ vanishes. -/
theorem anJammingPower_lue_eq_zero {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb)) (k : Fin K) :
    anJammingPower (fun m ↦ Hb m k) (nullSpaceANMatrix Hb) = 0 := by
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [channelInner_lue_nullSpaceANMatrix_eq_zero Hb h k n, norm_zero, sq, zero_mul]

/-- Normalized effective noise variance
$\sigma_\epsilon^2 = \epsilon_{\mathrm{s}}^{-1}
(\mathds{1}_{\mathcal{E}}(u)\epsilon_{\mathrm{a}}
\|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{V}\|^2 + \sigma^2)$
at UE-$u$ (`isEve = false` for LUEs, `isEve = true` for EUEs). -/
noncomputable def effectiveNoiseVar {Nb : ℕ} (isEve : Bool) (eps Pb : ℝ) (K : ℕ)
    (hu : Fin Nb → ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (sigmaSq : ℝ) : ℝ :=
  (signalPowerFactor eps Pb K)⁻¹ *
    ((if isEve then anPowerFactor eps Pb Nb * anJammingPower hu V else 0) + sigmaSq)

theorem effectiveNoiseVar_def {Nb : ℕ} (isEve : Bool) (eps Pb : ℝ) (K : ℕ)
    (hu : Fin Nb → ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (sigmaSq : ℝ) :
    effectiveNoiseVar isEve eps Pb K hu V sigmaSq =
      (signalPowerFactor eps Pb K)⁻¹ *
        ((if isEve then anPowerFactor eps Pb Nb * anJammingPower hu V else 0) + sigmaSq) := rfl

@[simp, grind =] theorem effectiveNoiseVar_lue_eq {Nb : ℕ}
    (eps Pb : ℝ) (K : ℕ) (hu : Fin Nb → ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (sigmaSq : ℝ) :
    effectiveNoiseVar false eps Pb K hu V sigmaSq =
      (signalPowerFactor eps Pb K)⁻¹ * sigmaSq := by simp [effectiveNoiseVar]
@[simp, grind =] theorem effectiveNoiseVar_eve_eq {Nb : ℕ}
    (eps Pb : ℝ) (K : ℕ) (hu : Fin Nb → ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (sigmaSq : ℝ) :
    effectiveNoiseVar true eps Pb K hu V sigmaSq =
      (signalPowerFactor eps Pb K)⁻¹ *
        (anPowerFactor eps Pb Nb * anJammingPower hu V + sigmaSq) := by simp [effectiveNoiseVar]

theorem effectiveNoiseVar_pos {Nb : ℕ} (isEve : Bool) {eps Pb : ℝ} {K : ℕ}
    (hu : Fin Nb → ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) {sigmaSq : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    0 < effectiveNoiseVar isEve eps Pb K hu V sigmaSq := by
  unfold effectiveNoiseVar
  have hsig : 0 < (signalPowerFactor eps Pb K)⁻¹ :=
    inv_pos.mpr (signalPowerFactor_pos heps0 hPb hK)
  have han : 0 ≤ if isEve then anPowerFactor eps Pb Nb * anJammingPower hu V else 0 := by
    split_ifs
    · exact mul_nonneg (anPowerFactor_nonneg Nb heps1 (le_of_lt hPb)) (anJammingPower_nonneg hu V)
    · exact le_rfl
  exact mul_pos hsig (add_pos_of_nonneg_of_pos han hsigma)

/-- Raw (unnormalized) spectral efficiency
$R_{u,k}(\mathbf{W}, \epsilon) = \ln\left(1 +
\frac{\epsilon_{\mathrm{s}}|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k|^2}
{\epsilon_{\mathrm{s}}\sum_{j \in \mathcal{K}\setminus\{k\}}
|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{w}_j|^2 +
\mathds{1}_{\mathcal{E}}(u)\epsilon_{\mathrm{a}}\sum_{n=1}^{N_{\mathrm{b}}}
|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{v}_n|^2 + \sigma^2}\right)$
for UE-$u$ decoding LUE-$k$'s signal. -/
noncomputable def spectralEfficiencyRaw {Nb K : ℕ} (isEve : Bool) (hu : Fin Nb → ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (k : Fin K) : ℝ :=
  Real.log (1 + (signalPowerFactor eps Pb K * signalGainSq hu W k) /
    (signalPowerFactor eps Pb K * interfererPower hu W k +
      (if isEve then anPowerFactor eps Pb Nb * anJammingPower hu V else 0) + sigmaSq))

/-- Normalized spectral efficiency
$R_{u,k}(\mathbf{W}, \epsilon) = \ln\left(1 +
\frac{|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k|^2}
{\|\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{W}_k\|^2 + \sigma_\epsilon^2}\right)$
expressed in terms of the effective noise variance $\sigma_\epsilon^2$. -/
noncomputable def spectralEfficiency {Nb K : ℕ} (isEve : Bool) (hu : Fin Nb → ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (k : Fin K) : ℝ :=
  Real.log (1 + signalGainSq hu W k /
    (interfererPower hu W k + effectiveNoiseVar isEve eps Pb K hu V sigmaSq))

theorem spectralEfficiencyRaw_def {Nb K : ℕ} (isEve : Bool) (hu : Fin Nb → ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (k : Fin K) :
    spectralEfficiencyRaw isEve hu V Pb sigmaSq W eps k =
      Real.log (1 + (signalPowerFactor eps Pb K * signalGainSq hu W k) /
        (signalPowerFactor eps Pb K * interfererPower hu W k +
          (if isEve then anPowerFactor eps Pb Nb * anJammingPower hu V else 0) + sigmaSq)) := rfl
theorem spectralEfficiency_def {Nb K : ℕ} (isEve : Bool) (hu : Fin Nb → ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (k : Fin K) :
    spectralEfficiency isEve hu V Pb sigmaSq W eps k =
      Real.log (1 + signalGainSq hu W k /
        (interfererPower hu W k + effectiveNoiseVar isEve eps Pb K hu V sigmaSq)) := rfl

/-- Dividing numerator and denominator of the SINR by $\epsilon_{\mathrm{s}} > 0$ shows that the
raw spectral efficiency `spectralEfficiencyRaw` equals the normalized expression
`spectralEfficiency`. -/
theorem spectralEfficiencyRaw_eq_spectralEfficiency {Nb K : ℕ} (isEve : Bool) (hu : Fin Nb → ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb : ℝ} (sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    {eps : ℝ} (k : Fin K) (heps : 0 < eps) (hPb : 0 < Pb) (hK : 0 < K) :
    spectralEfficiencyRaw isEve hu V Pb sigmaSq W eps k =
      spectralEfficiency isEve hu V Pb sigmaSq W eps k := by
  unfold spectralEfficiencyRaw spectralEfficiency effectiveNoiseVar
  have hsig : signalPowerFactor eps Pb K ≠ 0 := ne_of_gt (signalPowerFactor_pos heps hPb hK)
  congr 2
  have hdenom :
      signalPowerFactor eps Pb K * interfererPower hu W k +
        (if isEve then anPowerFactor eps Pb Nb * anJammingPower hu V else 0) + sigmaSq =
      signalPowerFactor eps Pb K *
        (interfererPower hu W k +
          (signalPowerFactor eps Pb K)⁻¹ *
            ((if isEve then anPowerFactor eps Pb Nb * anJammingPower hu V else 0) + sigmaSq)) := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsig, one_mul, add_assoc]
  rw [hdenom, mul_div_mul_left _ _ hsig]

/-- Physical null-space AN cancellation at legitimate users: because
$\mathbf{h}_{k\mathrm{b}}^{\mathrm{H}} \mathbf{V} = \mathbf{0}$, including or omitting the AN term
in the raw SINR denominator yields the exact same spectral efficiency for every LUE $k$. -/
theorem spectralEfficiencyRaw_lue_nullSpaceAN_eq {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb))
    (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (k : Fin K) :
    spectralEfficiencyRaw true (fun m ↦ Hb m k) (nullSpaceANMatrix Hb) Pb sigmaSq W eps k =
      spectralEfficiencyRaw false (fun m ↦ Hb m k) (nullSpaceANMatrix Hb) Pb sigmaSq W eps k := by
  simp [spectralEfficiencyRaw, anJammingPower_lue_eq_zero Hb h k]

/-- Physical null-space AN cancellation for the normalized spectral efficiency at every LUE $k$. -/
theorem spectralEfficiency_lue_nullSpaceAN_eq {Nb K : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (h : IsUnit (Hbᴴ * Hb))
    (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (k : Fin K) :
    spectralEfficiency true (fun m ↦ Hb m k) (nullSpaceANMatrix Hb) Pb sigmaSq W eps k =
      spectralEfficiency false (fun m ↦ Hb m k) (nullSpaceANMatrix Hb) Pb sigmaSq W eps k := by
  simp [spectralEfficiency, effectiveNoiseVar, anJammingPower_lue_eq_zero Hb h k]

theorem spectralEfficiency_nonneg {Nb K : ℕ} (isEve : Bool) (hu : Fin Nb → ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ} (W : Matrix (Fin Nb) (Fin K) ℂ)
    {eps : ℝ} (k : Fin K) (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K)
    (hsigma : 0 < sigmaSq) : 0 ≤ spectralEfficiency isEve hu V Pb sigmaSq W eps k := by
  unfold spectralEfficiency; apply Real.log_nonneg
  have hdenom : 0 < interfererPower hu W k + effectiveNoiseVar isEve eps Pb K hu V sigmaSq :=
    add_pos_of_nonneg_of_pos (interfererPower_nonneg hu W k)
      (effectiveNoiseVar_pos isEve hu V heps0 heps1 hPb hK hsigma)
  have hfrac : 0 ≤ signalGainSq hu W k /
      (interfererPower hu W k + effectiveNoiseVar isEve eps Pb K hu V sigmaSq) :=
    div_nonneg (signalGainSq_nonneg hu W k) (le_of_lt hdenom)
  linarith

/-- Achievable spectral efficiency $R_{k,k}(\mathbf{W}, \epsilon)$ of legitimate user $k$ decoding
its own confidential message. -/
noncomputable def lueRate {Nb K : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (k : Fin K) : ℝ :=
  spectralEfficiency false (fun m ↦ Hb m k) V Pb sigmaSq W eps k

/-- Wiretap spectral efficiency $R_{e,k}(\mathbf{W}, \epsilon)$ of eavesdropper $e$ attempting to
decode legitimate user $k$'s confidential message. -/
noncomputable def eveRate {Nb K E : ℕ} (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (e : Fin E) (k : Fin K) : ℝ :=
  spectralEfficiency true (fun m ↦ He m e) V Pb sigmaSq W eps k

/-- Signed secrecy rate difference $R_{k,k}(\mathbf{W}, \epsilon) - R_{e,k}(\mathbf{W}, \epsilon)$
between legitimate user $k$ and eavesdropper $e$. -/
noncomputable def secrecyRateDiff {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) : ℝ :=
  lueRate Hb V Pb sigmaSq W eps k - eveRate He V Pb sigmaSq W eps e k

/-- Secrecy rate
$S_{e,k}(\mathbf{W}, \epsilon) = [R_{k,k}(\mathbf{W}, \epsilon) - R_{e,k}(\mathbf{W}, \epsilon)]^+$
for legitimate user $k$ against eavesdropper $e$. -/
noncomputable def secrecyRate {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) : ℝ :=
  posPart (secrecyRateDiff Hb He V Pb sigmaSq W eps e k)

theorem lueRate_def {Nb K : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (k : Fin K) :
    lueRate Hb V Pb sigmaSq W eps k =
      spectralEfficiency false (fun m ↦ Hb m k) V Pb sigmaSq W eps k := rfl
theorem eveRate_def {Nb K E : ℕ} (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) :
    eveRate He V Pb sigmaSq W eps e k =
      spectralEfficiency true (fun m ↦ He m e) V Pb sigmaSq W eps k := rfl
theorem secrecyRateDiff_def {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) :
    secrecyRateDiff Hb He V Pb sigmaSq W eps e k =
      lueRate Hb V Pb sigmaSq W eps k - eveRate He V Pb sigmaSq W eps e k := rfl
theorem secrecyRate_def {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) :
    secrecyRate Hb He V Pb sigmaSq W eps e k =
      posPart (secrecyRateDiff Hb He V Pb sigmaSq W eps e k) := rfl
theorem lueRate_nonneg {Nb K : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ)
    {Pb sigmaSq : ℝ} (W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ} (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    0 ≤ lueRate Hb V Pb sigmaSq W eps k :=
  spectralEfficiency_nonneg false (fun m ↦ Hb m k) V W k heps0 heps1 hPb hK hsigma
theorem eveRate_nonneg {Nb K E : ℕ} (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ} (W : Matrix (Fin Nb) (Fin K) ℂ)
    {eps : ℝ} (e : Fin E) (k : Fin K) (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb)
    (hK : 0 < K) (hsigma : 0 < sigmaSq) : 0 ≤ eveRate He V Pb sigmaSq W eps e k :=
  spectralEfficiency_nonneg true (fun m ↦ He m e) V W k heps0 heps1 hPb hK hsigma
theorem secrecyRate_nonneg {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) :
    0 ≤ secrecyRate Hb He V Pb sigmaSq W eps e k := posPart_nonneg _
theorem le_secrecyRate {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) :
    secrecyRateDiff Hb He V Pb sigmaSq W eps e k ≤
      secrecyRate Hb He V Pb sigmaSq W eps e k := le_posPart _

/-- The secrecy rate $S_{e,k}(\mathbf{W}, \epsilon)$ never exceeds the legitimate user's achievable
rate $R_{k,k}(\mathbf{W}, \epsilon)$ whenever $R_{k,k} \ge 0$ and $R_{e,k} \ge 0$. -/
theorem secrecyRate_le_lueRate {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K)
    (hlue : 0 ≤ lueRate Hb V Pb sigmaSq W eps k) (heve : 0 ≤ eveRate He V Pb sigmaSq W eps e k) :
    secrecyRate Hb He V Pb sigmaSq W eps e k ≤ lueRate Hb V Pb sigmaSq W eps k :=
  posPart_sub_le hlue heve

/-- Transmit power constraint $\mathcal{C}_1 : \|\mathbf{W}\|_{\mathrm{F}}^2 \le K$ on the
normalized beamfocusing matrix $\mathbf{W}$. -/
def IsFeasibleBeamfocusing {Nb K : ℕ} (W : Matrix (Fin Nb) (Fin K) ℂ) : Prop :=
  frobeniusNormSq W ≤ (K : ℝ)

/-- Power allocation constraint $\mathcal{C}_2 : 0 < \epsilon \le 1$ on the fraction $\epsilon$ of
BS power allocated to confidential signals. -/
def IsFeasiblePowerAlloc (eps : ℝ) : Prop := 0 < eps ∧ eps ≤ 1

/-- Joint feasibility predicate $\mathcal{C}_1 \wedge \mathcal{C}_2$ for the max-min secrecy rate
optimization problem $\mathcal{P}_0$. -/
def IsFeasibleP0 {Nb K : ℕ} (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) : Prop :=
  IsFeasibleBeamfocusing W ∧ IsFeasiblePowerAlloc eps

@[simp, grind =] theorem isFeasibleBeamfocusing_iff {Nb K : ℕ} (W : Matrix (Fin Nb) (Fin K) ℂ) :
    IsFeasibleBeamfocusing W ↔ frobeniusNormSq W ≤ (K : ℝ) := Iff.rfl
@[simp, grind =] theorem isFeasiblePowerAlloc_iff (eps : ℝ) :
    IsFeasiblePowerAlloc eps ↔ 0 < eps ∧ eps ≤ 1 := Iff.rfl
@[simp, grind =] theorem isFeasibleP0_iff {Nb K : ℕ} (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) :
    IsFeasibleP0 W eps ↔ IsFeasibleBeamfocusing W ∧ IsFeasiblePowerAlloc eps := Iff.rfl

/-- The zero beamfocusing matrix $\mathbf{W} = \mathbf{0}$ satisfies the Frobenius power constraint
$\mathcal{C}_1 : \|\mathbf{W}\|_{\mathrm{F}}^2 \le K$. -/
theorem isFeasibleBeamfocusing_zero (Nb K : ℕ) :
    IsFeasibleBeamfocusing (0 : Matrix (Fin Nb) (Fin K) ℂ) := by
  rw [isFeasibleBeamfocusing_iff, frobeniusNormSq_def]
  simp

/-- The zero beamfocusing matrix $\mathbf{W} = \mathbf{0}$ and full-signal power allocation
$\epsilon = 1$ satisfy the joint feasibility constraints of Problem $\mathcal{P}_0$. -/
theorem isFeasibleP0_zero_one (Nb K : ℕ) :
    IsFeasibleP0 (0 : Matrix (Fin Nb) (Fin K) ℂ) 1 :=
  ⟨isFeasibleBeamfocusing_zero Nb K, zero_lt_one, le_rfl⟩

/-- Worst-case (minimum) secrecy rate
$\min_{k \in \mathcal{K}, e \in \mathcal{E}} S_{e,k}(\mathbf{W}, \epsilon)$ across all LUE-EUE
pairs, serving as the objective function of Problem $\mathcal{P}_0$. -/
noncomputable def minSecrecyRate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin E × Fin K ↦ secrecyRate Hb He V Pb sigmaSq W eps p.1 p.2)

theorem minSecrecyRate_def {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) :
    minSecrecyRate Hb He V Pb sigmaSq W eps =
      Finset.univ.inf' Finset.univ_nonempty
        (fun p : Fin E × Fin K ↦ secrecyRate Hb He V Pb sigmaSq W eps p.1 p.2) := rfl

theorem minSecrecyRate_le {Nb K E : ℕ} [NeZero K] [NeZero E] (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (e : Fin E) (k : Fin K) :
    minSecrecyRate Hb He V Pb sigmaSq W eps ≤ secrecyRate Hb He V Pb sigmaSq W eps e k :=
  Finset.inf'_le (fun p : Fin E × Fin K ↦ secrecyRate Hb He V Pb sigmaSq W eps p.1 p.2)
    (Finset.mem_univ (e, k))
theorem le_minSecrecyRate_iff {Nb K E : ℕ} [NeZero K] [NeZero E] (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) (t : ℝ) :
    t ≤ minSecrecyRate Hb He V Pb sigmaSq W eps ↔
      ∀ (e : Fin E) (k : Fin K), t ≤ secrecyRate Hb He V Pb sigmaSq W eps e k := by
  unfold minSecrecyRate; rw [Finset.le_inf'_iff]
  exact ⟨fun h e k ↦ h (e, k) (Finset.mem_univ (e, k)), fun h p _ ↦ h p.1 p.2⟩
theorem minSecrecyRate_nonneg {Nb K E : ℕ} [NeZero K] [NeZero E] (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) :
    0 ≤ minSecrecyRate Hb He V Pb sigmaSq W eps := by
  rw [le_minSecrecyRate_iff]; exact fun e k ↦ secrecyRate_nonneg Hb He V Pb sigmaSq W eps e k

/-- Global optimality predicate for Problem $\mathcal{P}_0$: a pair $(\mathbf{W}^\star,
\epsilon^\star)$ is jointly feasible and maximizes the worst-case secrecy rate
$\min_{k, e} S_{e,k}(\mathbf{W}, \epsilon)$ over all feasible $(\mathbf{W}, \epsilon)$. -/
def IsOptimalP0 {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wstar : Matrix (Fin Nb) (Fin K) ℂ) (epsStar : ℝ) : Prop :=
  IsFeasibleP0 Wstar epsStar ∧
    ∀ (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ),
      IsFeasibleP0 W eps →
        minSecrecyRate Hb He V Pb sigmaSq W eps ≤
          minSecrecyRate Hb He V Pb sigmaSq Wstar epsStar

@[simp, grind =] theorem isOptimalP0_iff {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wstar : Matrix (Fin Nb) (Fin K) ℂ) (epsStar : ℝ) :
    IsOptimalP0 Hb He V Pb sigmaSq Wstar epsStar ↔
      IsFeasibleP0 Wstar epsStar ∧
        ∀ (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ),
          IsFeasibleP0 W eps →
            minSecrecyRate Hb He V Pb sigmaSq W eps ≤
              minSecrecyRate Hb He V Pb sigmaSq Wstar epsStar := Iff.rfl

/-! ### Compactness of the Beamfocusing Feasible Set and Continuity of Objectives -/

private theorem continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have h2 : Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hmin : (fun x ↦ (Finset.cons a s has).inf' (Finset.cons_nonempty has) (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) := by
      ext x
      exact Finset.inf'_cons (f := fun i ↦ f i x) hs
    rw [hmin]
    exact h1.min h2

/-- The squared Frobenius norm `frobeniusNormSq` is continuous on `Matrix m n ℂ`. -/
theorem continuous_frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (frobeniusNormSq (m := m) (n := n)) := by
  have h : (frobeniusNormSq (m := m) (n := n)) = fun A ↦ ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
    funext frobeniusNormSq_def
  rw [h]
  fun_prop

/-- The beamfocusing feasible set $\{\mathbf{W} \in \mathbb{C}^{N_{\mathrm{b}} \times K} \mid
\|\mathbf{W}\|_{\mathrm{F}}^2 \le K\}$ is compact. -/
theorem isCompact_isFeasibleBeamfocusing (Nb K : ℕ) :
    IsCompact {W : Matrix (Fin Nb) (Fin K) ℂ | IsFeasibleBeamfocusing W} := by
  have hclosed : IsClosed {W : Matrix (Fin Nb) (Fin K) ℂ | IsFeasibleBeamfocusing W} :=
    isClosed_le continuous_frobeniusNormSq continuous_const
  have hsub : {W : Matrix (Fin Nb) (Fin K) ℂ | IsFeasibleBeamfocusing W} ⊆
      Set.pi Set.univ fun _ : Fin Nb ↦ Set.pi Set.univ fun _ : Fin K ↦
        Metric.closedBall (0 : ℂ) (Real.sqrt (K : ℝ)) := by
    intro W hW i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖W i j‖ ^ 2 ≤ (K : ℝ) := by
      have h1 : ‖W i j‖ ^ 2 ≤ ∑ j' : Fin K, ‖W i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' ↦ ‖W i j'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin K, ‖W i j'‖ ^ 2 ≤ frobeniusNormSq W :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin K, ‖W i' j'‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact h1.trans (h2.trans hW)
    exact Real.le_sqrt_of_sq_le hle
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin Nb ↦ Set.pi Set.univ fun _ : Fin K ↦
      Metric.closedBall (0 : ℂ) (Real.sqrt (K : ℝ))) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  exact hbox.of_isClosed_subset hclosed hsub

/-- Continuity of the complex channel inner product $\mathbf{W} \mapsto
\mathbf{h}_{u\mathrm{b}}^{\mathrm{H}}\mathbf{w}_k$ in the beamfocusing matrix $\mathbf{W}$. -/
theorem continuous_channelInner_col {Nb K : ℕ} (hu : Fin Nb → ℂ) (k : Fin K) :
    Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦ channelInner hu (fun n ↦ W n k)) := by
  simp_rw [channelInner_def]
  fun_prop

theorem continuous_signalGainSq {Nb K : ℕ} (hu : Fin Nb → ℂ) (k : Fin K) :
    Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦ signalGainSq hu W k) :=
  (continuous_channelInner_col hu k).norm.pow 2

theorem continuous_interfererPower {Nb K : ℕ} (hu : Fin Nb → ℂ) (k : Fin K) :
    Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦ interfererPower hu W k) := by
  unfold interfererPower
  simp_rw [channelInner_def]
  fun_prop

theorem continuous_totalPrecodedPower {Nb K : ℕ} (hu : Fin Nb → ℂ) :
    Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦ totalPrecodedPower hu W) := by
  unfold totalPrecodedPower
  simp_rw [channelInner_def]
  fun_prop

theorem continuous_spectralEfficiency {Nb K : ℕ} (isEve : Bool) (hu : Fin Nb → ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq eps : ℝ} (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦
      spectralEfficiency isEve hu V Pb sigmaSq W eps k) := by
  unfold spectralEfficiency
  have hsig : 0 < effectiveNoiseVar isEve eps Pb K hu V sigmaSq :=
    effectiveNoiseVar_pos isEve hu V heps0 heps1 hPb hK hsigma
  refine Real.continuousOn_log.comp_continuous ?_ fun W ↦ ?_
  · refine continuous_const.add ((continuous_signalGainSq hu k).div
      ((continuous_interfererPower hu k).add continuous_const) fun W ↦ ?_)
    exact ne_of_gt (add_pos_of_nonneg_of_pos (interfererPower_nonneg hu W k) hsig)
  · have hden : 0 < interfererPower hu W k + effectiveNoiseVar isEve eps Pb K hu V sigmaSq :=
      add_pos_of_nonneg_of_pos (interfererPower_nonneg hu W k) hsig
    have hpos : 0 < 1 + signalGainSq hu W k /
        (interfererPower hu W k + effectiveNoiseVar isEve eps Pb K hu V sigmaSq) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (signalGainSq_nonneg hu W k) hden.le)
    exact ne_of_gt hpos

theorem continuous_lueRate {Nb K : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq eps : ℝ} (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦ lueRate Hb V Pb sigmaSq W eps k) :=
  continuous_spectralEfficiency false (fun m ↦ Hb m k) V k heps0 heps1 hPb hK hsigma

theorem continuous_eveRate {Nb K E : ℕ} (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦ eveRate He V Pb sigmaSq W eps e k) :=
  continuous_spectralEfficiency true (fun m ↦ He m e) V k heps0 heps1 hPb hK hsigma

theorem continuous_secrecyRate {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (He : Matrix (Fin Nb) (Fin E) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq eps : ℝ}
    (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦ secrecyRate Hb He V Pb sigmaSq W eps e k) :=
  continuous_const.max
    ((continuous_lueRate Hb V k heps0 heps1 hPb hK hsigma).sub
      (continuous_eveRate He V e k heps0 heps1 hPb hK hsigma))

/-- The worst-case secrecy rate $\mathbf{W} \mapsto \min_{k, e} S_{e,k}(\mathbf{W}, \epsilon)$ is
continuous in the beamfocusing matrix $\mathbf{W}$. -/
theorem continuous_minSecrecyRate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    Continuous (fun W : Matrix (Fin Nb) (Fin K) ℂ ↦ minSecrecyRate Hb He V Pb sigmaSq W eps) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  unfold minSecrecyRate
  exact continuous_finset_inf' Finset.univ_nonempty fun p _ ↦
    continuous_secrecyRate Hb He V p.1 p.2 heps0 heps1 hPb hK hsigma

end Papers.arxiv_2503_14100
