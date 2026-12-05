module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Minze Chen,
   Zhanwei Wang, Tianqi Mao, Dezhi Zheng, Kaibin Huang, "Rydberg Atomic Receivers for Multi-Band
   Communications and Sensing", arXiv:2505.24168 (v3), https://arxiv.org/abs/2505.24168. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_24168/README.md.
-/

public import PaperLib.InformationTheory.Entropy.ComplexGaussian
public import PaperLib.Optimization.NonlinearProgramming.RationalLogWaterfilling
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2505_24168.SensitivityMax
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Band Communications with Rydberg Atomic Receivers

Multi-band wireless communication model, ML QAM detection, spectral efficiency concavity, optimal
water-filling Rabi attention (Theorem 3), joint reference Rabi frequencies, and Section VI-B/C
Cesium
benchmark from Sections V-A, VI-B, VI-C, and Appendix D of Mingyao Cui, Qunsong Zeng, Minze Chen,
Zhanwei Wang, Tianqi Mao, Dezhi Zheng, and Kaibin Huang, *Rydberg Atomic Receivers for Multi-Band
Communications and Sensing* (`arXiv:2505.24168v3`, `manuscript_arxiv.tex`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24168.commReceivedSignal`, `Papers.arxiv_2505_24168.complexGaussianPdf`,
  `Papers.arxiv_2505_24168.complexGaussianPdf_eq_properComplexGaussianPDFReal`,
  `Papers.arxiv_2505_24168.digitalBasebandSignal_eq_commReceivedSignal`,
  `Papers.arxiv_2505_24168.isMaxOn_complexGaussianPdf_comm_iff_isMinOn_dist`,
  `Papers.arxiv_2505_24168.exists_mlQamDetector`,
  `Papers.arxiv_2505_24168.mlQamDetector_noiseless_unique`
- `Papers.arxiv_2505_24168.bandwidthShare`, `Papers.arxiv_2505_24168.spectralEfficiencyFromSNR`,
  `Papers.arxiv_2505_24168.commBeta`, `Papers.arxiv_2505_24168.commEpsilon`,
  `Papers.arxiv_2505_24168.spectralEfficiency`,
  `Papers.arxiv_2505_24168.spectralEfficiency_eq_rationalLogSum`,
  `Papers.arxiv_2505_24168.spectralEfficiencyFromSNR_eq_spectralEfficiency`
- `Papers.arxiv_2505_24168.hasDerivAt_spectralEfficiency_coord`,
  `Papers.arxiv_2505_24168.hasDerivAt_spectralEfficiency_secondCoord`,
  `Papers.arxiv_2505_24168.spectralEfficiency_secondCoord_neg`,
  `Papers.arxiv_2505_24168.hasDerivAt_spectralEfficiency_mixedCoord`,
  `Papers.arxiv_2505_24168.strictConcaveOn_spectralEfficiency`,
  `Papers.arxiv_2505_24168.exists_commKKT_log2_counterexample`
- `Papers.arxiv_2505_24168.optimalCommRabiAttention`,
  `Papers.arxiv_2505_24168.optimalCommRabiAttention_eq_rationalLogAlloc`,
  `Papers.arxiv_2505_24168.theorem3_optimalCommRabiAttention`,
  `Papers.arxiv_2505_24168.optimalCommRefRabiFreq`,
  `Papers.arxiv_2505_24168.optimalCommRefRabiFreq_properties`,
  `Papers.arxiv_2505_24168.cesiumDualBand_comm_benchmark`,
  `Papers.arxiv_2505_24168.cesiumDualBand_comm_benchmark_los`

## Source correspondence

- Section V-A, Eqs.,, and
  (`manuscript_arxiv.tex:773-792`): `commReceivedSignal`, `complexGaussianPdf`,
  `complexGaussianPdf_eq_properComplexGaussianPDFReal`,
  `digitalBasebandSignal_eq_commReceivedSignal`,
  `isMaxOn_complexGaussianPdf_comm_iff_isMinOn_dist`, `exists_mlQamDetector`,
  `mlQamDetector_noiseless_unique`, `bandwidthShare`, `spectralEfficiencyFromSNR`, `commBeta`,
  `commEpsilon`, `spectralEfficiency`, `spectralEfficiency_eq_rationalLogSum`,
  `spectralEfficiencyFromSNR_eq_spectralEfficiency`.
- Section V-A, Eq. (`\label{eq:H1}`, `manuscript_arxiv.tex:795-800`):
  `hasDerivAt_spectralEfficiency_coord`, `hasDerivAt_spectralEfficiency_secondCoord`,
  `spectralEfficiency_secondCoord_neg`, `hasDerivAt_spectralEfficiency_mixedCoord`,
  `strictConcaveOn_spectralEfficiency`.
- Section V-A, Theorem 3 (`manuscript_arxiv.tex:801-812`) and Appendix D
  (`\label{app:proof_rabiattention}`, Eq. `\label{eq:C1}`, `manuscript_arxiv.tex:1292-1311`):
  `exists_commKKT_log2_counterexample`, `optimalCommRabiAttention`,
  `optimalCommRabiAttention_eq_rationalLogAlloc`, `theorem3_optimalCommRabiAttention`,
  `optimalCommRefRabiFreq`, `optimalCommRefRabiFreq_properties`.
- Section VI-B/C, Table I (`\label{tab2}`, `manuscript_arxiv.tex:963-984, 1079-1084`):
  `cesiumDualBand_comm_benchmark`, `cesiumDualBand_comm_benchmark_los`.

## Formalization notes

- In Appendix D (`\label{app:proof_rabiattention}`, `manuscript_arxiv.tex:1299`,
  `arXiv:2505.24168v3`), Eq. omits $1 / \ln 2$ in
  $\partial \mathcal{L} / \partial \alpha_n$. Theorem `hasDerivAt_spectralEfficiency_coord` proves
  the exact partial derivative `Optimization.rationalLogDeriv` (with `Real.log 2` in the
  denominator), `exists_commKKT_log2_counterexample` witnesses both the discrepancy with
  `\eqref{eq:C1}` and the exact agreement between `hasDerivAt_spectralEfficiency_secondCoord` and
  `\eqref{eq:H1}` (`manuscript_arxiv.tex:798`), and `theorem3_optimalCommRabiAttention` establishes
  Theorem 3 globally via `Optimization.existsUnique_rationalLogSimplexMax`. See
  `Papers/arxiv_2505_24168/README.md` `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2505_24168

open scoped BigOperators

/-! ### Received Communication Signal and Maximum-Likelihood QAM Detector -/

/-- Received digital baseband communication signal
`((ρg * √αn * μn : ℝ) : ℂ) * commDataSignal h s + z`. -/
noncomputable def commReceivedSignal (ρg αn μn : ℝ) (h s z : ℂ) : ℂ :=
  ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * commDataSignal h s + z
/-- Definitional unfolding of `commReceivedSignal`. -/
theorem commReceivedSignal_def (ρg αn μn : ℝ) (h s z : ℂ) :
    commReceivedSignal ρg αn μn h s z =
      ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * (h * s) + z := by
  rw [commReceivedSignal, commDataSignal_def]

/-- At `optimalRabiSumSquare χ₀ Γ`, `digitalBasebandSignal` equals `commReceivedSignal` with
global gain `optimalGlobalGain Iin χ₀ Γ ħ` and Rabi attention `rabiAttention Ωr n`. -/
theorem digitalBasebandSignal_eq_commReceivedSignal {N : ℕ} (Iin χ₀ Γ ħ : ℝ)
    (μ Ωr : Fin N → ℝ) (h s z : Fin N → ℂ)
    (hΩr : ∀ m, 0 ≤ Ωr m) (hSum : rabiSumSquare Ωr = optimalRabiSumSquare χ₀ Γ)
    (hOptPos : 0 < optimalRabiSumSquare χ₀ Γ) (n : Fin N) :
    digitalBasebandSignal (bandGain Iin χ₀ Γ ħ μ Ωr n) (commDataSignal (h n) (s n))
        (z n) =
      commReceivedSignal (optimalGlobalGain Iin χ₀ Γ ħ) (rabiAttention Ωr n) (μ n)
        (h n) (s n) (z n) := by
  have hA_ne : rabiSumSquare Ωr ≠ 0 := hSum ▸ hOptPos.ne'
  rw [digitalBasebandSignal_def, commReceivedSignal,
    bandGain_eq_decoupled Iin χ₀ Γ ħ μ hΩr hA_ne n, hSum, ← optimalGlobalGain_def]

/-- Circularly symmetric complex Gaussian density
`InformationTheory.complexGaussianPDF σSq (y - m)` =
`(1 / (π * σSq)) * exp (-‖y - m‖ ^ 2 / σSq)`. -/
noncomputable def complexGaussianPdf (σSq : ℝ) (m y : ℂ) : ℝ :=
  InformationTheory.complexGaussianPDF σSq (y - m)
/-- Definitional unfolding of `complexGaussianPdf`. -/
theorem complexGaussianPdf_def (σSq : ℝ) (m y : ℂ) :
    complexGaussianPdf σSq m y = (1 / (Real.pi * σSq)) * Real.exp (-‖y - m‖ ^ 2 / σSq) := by
  rw [complexGaussianPdf, InformationTheory.complexGaussianPDF_def, ← one_div,
    Complex.normSq_eq_norm_sq, neg_div]
open scoped ComplexOrder in
/-- Identification of `complexGaussianPdf` with the one-coordinate canonical proper complex
Gaussian density `TauCeti.Probability.properComplexGaussianPDFReal` on `Unit → ℂ`. -/
theorem complexGaussianPdf_eq_properComplexGaussianPDFReal {σSq : ℝ} (hσ : 0 < σSq) (m y : ℂ) :
    complexGaussianPdf σSq m y =
      TauCeti.Probability.properComplexGaussianPDFReal (fun _ : Unit ↦ m)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)) (fun _ ↦ y) := by
  let C : Matrix Unit Unit ℂ := Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)
  have hC : C.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun _ ↦ Complex.zero_lt_real.mpr hσ
  rw [complexGaussianPdf, InformationTheory.complexGaussianPDF_eq_properComplexGaussianPDFReal hσ,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC, sub_zero]
  rfl

/-- Maximum-likelihood QAM detection equivalence: maximizing the complex Gaussian likelihood over
`S` is equivalent to minimizing `‖y - ((ρg * √αn * μn : ℝ) : ℂ) * h * s‖` on `S`. -/
theorem isMaxOn_complexGaussianPdf_comm_iff_isMinOn_dist (S : Set ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h y s₀ : ℂ) :
    IsMaxOn (fun s ↦ complexGaussianPdf σSq (commReceivedSignal ρg αn μn h s 0) y) S s₀ ↔
      IsMinOn (fun s ↦ ‖y - ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h * s‖) S s₀ := by
  let c : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
  have hmean : ∀ s : ℂ, commReceivedSignal ρg αn μn h s 0 = c * s := fun s ↦ by
    rw [commReceivedSignal_def, add_zero]; dsimp only [c]; ring
  have hpref : 0 < 1 / (Real.pi * σSq) := one_div_pos.mpr (mul_pos Real.pi_pos hσ)
  have hiff : ∀ s : ℂ, complexGaussianPdf σSq (c * s) y ≤ complexGaussianPdf σSq (c * s₀) y ↔
      ‖y - c * s₀‖ ≤ ‖y - c * s‖ := fun s ↦ by
    rw [complexGaussianPdf_def, complexGaussianPdf_def, mul_le_mul_iff_right₀ hpref,
      Real.exp_le_exp, div_le_div_iff_of_pos_right hσ, neg_le_neg_iff]
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)
  simp only [isMaxOn_iff, isMinOn_iff, hmean]
  exact ⟨fun hmax s hs ↦ (hiff s).mp (hmax s hs), fun hmin s hs ↦ (hiff s).mpr (hmin s hs)⟩

/-- Existence of a maximum-likelihood QAM symbol `sHat ∈ S` on any nonempty finite `S`. -/
theorem exists_mlQamDetector {S : Finset ℂ} (hS : S.Nonempty) (ρg αn μn : ℝ) (h y : ℂ) :
    ∃ sHat ∈ S,
      IsMinOn (fun s ↦ ‖y - ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h * s‖) (S : Set ℂ) sHat := by
  obtain ⟨sHat, hsHat, hmin⟩ := Set.exists_min_image (S : Set ℂ)
    (fun s ↦ ‖y - ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h * s‖) S.finite_toSet hS
  exact ⟨sHat, hsHat, fun s hs ↦ hmin s hs⟩

/-- In the noiseless limit `y = commReceivedSignal ρg αn μn h sTrue 0`, `sTrue` is the unique
ML minimizer on `S`. -/
theorem mlQamDetector_noiseless_unique (S : Set ℂ) {ρg αn μn : ℝ} {h : ℂ}
    (hρ : ρg ≠ 0) (hα : 0 < αn) (hμ : μn ≠ 0) (hh : h ≠ 0)
    {sTrue : ℂ} (hsTrue : sTrue ∈ S) :
    let y : ℂ := commReceivedSignal ρg αn μn h sTrue 0
    let c : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
    IsMinOn (fun s ↦ ‖y - c * s‖) S sTrue ∧
      ∀ sHat ∈ S, IsMinOn (fun s ↦ ‖y - c * s‖) S sHat → sHat = sTrue := by
  intro y c
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero hρ (Real.sqrt_pos.mpr hα).ne') hμ)) hh
  have hy : y = c * sTrue := by
    dsimp only [y, c]; rw [commReceivedSignal_def, add_zero]; ring
  refine ⟨fun s _ ↦ by change ‖y - c * sTrue‖ ≤ ‖y - c * s‖; simp [hy], fun sHat _ hsHat ↦ ?_⟩
  have hle : ‖y - c * sHat‖ ≤ 0 := by simpa [hy] using hsHat hsTrue
  rw [hy, ← mul_sub] at hle
  have hzero : c * (sTrue - sHat) = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hc_ne)).symm

/-! ### Spectral Efficiency and Problem `\eqref{eq:ASE}` -/

/-- Bandwidth proportion `B n / ∑ m, B m` occupied by band `n`. -/
noncomputable def bandwidthShare {N : ℕ} (B : Fin N → ℝ) (n : Fin N) : ℝ :=
  B n / ∑ m : Fin N, B m
/-- Function-level unfolding of `bandwidthShare`. -/
theorem bandwidthShare_def {N : ℕ} (B : Fin N → ℝ) :
    bandwidthShare B = fun n ↦ B n / ∑ m : Fin N, B m := by rfl
/-- Coordinatewise evaluation of `bandwidthShare`. -/
@[simp, grind =]
theorem bandwidthShare_apply {N : ℕ} (B : Fin N → ℝ) (n : Fin N) :
    bandwidthShare B n = B n / ∑ m : Fin N, B m := by rfl

/-- Strict positivity of `bandwidthShare B n` when every band has positive bandwidth. -/
theorem bandwidthShare_pos {N : ℕ} {B : Fin N → ℝ} (hB : ∀ m, 0 < B m) (n : Fin N) :
    0 < bandwidthShare B n :=
  div_pos (hB n) (lt_of_lt_of_le (hB n)
    (Finset.single_le_sum (fun m _ ↦ (hB m).le) (Finset.mem_univ n)))

/-- The bandwidth shares sum to `1` when `0 < N` and every band has positive bandwidth. -/
theorem sum_bandwidthShare_eq_one {N : ℕ} (hN : 0 < N) {B : Fin N → ℝ} (hB : ∀ m, 0 < B m) :
    ∑ n : Fin N, bandwidthShare B n = 1 := by
  have hsum : 0 < ∑ m : Fin N, B m :=
    Finset.sum_pos (fun m _ ↦ hB m) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  simp only [bandwidthShare_apply, ← Finset.sum_div]; exact div_self hsum.ne'

/-- Bandwidth-weighted multi-band spectral efficiency `(∑ n, B n * logb 2 (1 + snr n)) / ∑ n, B n`.
-/
noncomputable def spectralEfficiencyFromSNR {N : ℕ} (B snr : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, B n * Real.logb 2 (1 + snr n)) / ∑ n : Fin N, B n
/-- Definitional unfolding of `spectralEfficiencyFromSNR`. -/
theorem spectralEfficiencyFromSNR_def {N : ℕ} (B snr : Fin N → ℝ) :
    spectralEfficiencyFromSNR B snr =
      (∑ n : Fin N, B n * Real.logb 2 (1 + snr n)) / ∑ n : Fin N, B n := by rfl

/-- Dimensionless communication SNR saturation scale `‖h‖ ^ 2 / (B * Sn)`. -/
noncomputable def commBeta (h : ℂ) (B Sn : ℝ) : ℝ := ‖h‖ ^ 2 / (B * Sn)
/-- Definitional unfolding of `commBeta`. -/
theorem commBeta_def (h : ℂ) (B Sn : ℝ) : commBeta h B Sn = ‖h‖ ^ 2 / (B * Sn) := by rfl
/-- Strict positivity of `commBeta h B Sn` for nonzero `h` and positive `B, Sn`. -/
theorem commBeta_pos {h : ℂ} (hh : h ≠ 0) {B Sn : ℝ}
    (hB : 0 < B) (hSn : 0 < Sn) : 0 < commBeta h B Sn :=
  div_pos (pow_pos (norm_pos_iff.mpr hh) 2) (mul_pos hB hSn)

/-- Effective quantum-to-thermal noise ratio `q * Ir / (μn ^ 2 * ρg ^ 2 * Sn)`. -/
noncomputable def commEpsilon (q Ir μn ρg Sn : ℝ) : ℝ := q * Ir / (μn ^ 2 * ρg ^ 2 * Sn)
/-- Definitional unfolding of `commEpsilon`. -/
theorem commEpsilon_def (q Ir μn ρg Sn : ℝ) :
    commEpsilon q Ir μn ρg Sn = q * Ir / (μn ^ 2 * ρg ^ 2 * Sn) := by rfl
/-- Strict positivity of `commEpsilon q Ir μn ρg Sn` for positive `q, Ir, Sn` and nonzero
`μn, ρg`. -/
theorem commEpsilon_pos {q Ir μn ρg Sn : ℝ} (hq : 0 < q) (hIr : 0 < Ir) (hμ : μn ≠ 0)
    (hρ : ρg ≠ 0) (hSn : 0 < Sn) : 0 < commEpsilon q Ir μn ρg Sn :=
  div_pos (mul_pos hq hIr) (mul_pos (mul_pos (sq_pos_of_ne_zero hμ) (sq_pos_of_ne_zero hρ)) hSn)

/-- Multi-band spectral efficiency `∑ n, γ n * logb 2 (1 + β n * α n / (α n + ε n))`. -/
noncomputable def spectralEfficiency {N : ℕ} (γ β ε α : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, γ n * Real.logb 2 (1 + β n * α n / (α n + ε n))
/-- Definitional unfolding of `spectralEfficiency`. -/
theorem spectralEfficiency_def {N : ℕ} (γ β ε α : Fin N → ℝ) :
    spectralEfficiency γ β ε α =
      ∑ n : Fin N, γ n * Real.logb 2 (1 + β n * α n / (α n + ε n)) := by rfl
/-- Identification of `spectralEfficiency` with `∑ n, Optimization.rationalLogUtility`. -/
theorem spectralEfficiency_eq_rationalLogSum {N : ℕ} (γ β ε α : Fin N → ℝ) :
    spectralEfficiency γ β ε α =
      ∑ n : Fin N, Optimization.rationalLogUtility (γ n) (β n) (ε n) (α n) := by
  rw [spectralEfficiency_def]
  exact Finset.sum_congr rfl fun n _ ↦ (Optimization.rationalLogUtility_def _ _ _ _).symm

/-- Exact equivalence between `spectralEfficiencyFromSNR` at `decoupledBandSNR` and
`spectralEfficiency (bandwidthShare B) (commBeta ...) (commEpsilon ...) α` under physical
positivity `0 < q`, `0 < Ir` and nonnegative attention weights `0 ≤ α n`. -/
theorem spectralEfficiencyFromSNR_eq_spectralEfficiency {N : ℕ} (hN : 0 < N)
    (B : Fin N → ℝ) (h s : Fin N → ℂ) (μ α : Fin N → ℝ) (q : ℝ) (Sn : Fin N → ℝ) (Ir ρg : ℝ)
    (hB : ∀ n, 0 < B n) (hs : ∀ n, ‖s n‖ = 1) (hSn : ∀ n, 0 < Sn n)
    (hμ : ∀ n, μ n ≠ 0) (hρ : ρg ≠ 0) (hq : 0 < q) (hIr : 0 < Ir) (hα : ∀ n, 0 ≤ α n) :
    spectralEfficiencyFromSNR B
        (fun n ↦ decoupledBandSNR (α n) (μ n) (commDataSignal (h n) (s n))
          (B n) q (Sn n) Ir ρg) =
      spectralEfficiency (bandwidthShare B) (fun n ↦ commBeta (h n) (B n) (Sn n))
        (fun n ↦ commEpsilon q Ir (μ n) ρg (Sn n)) α := by
  have hsumB : 0 < ∑ m : Fin N, B m :=
    Finset.sum_pos (fun m _ ↦ hB m) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [spectralEfficiencyFromSNR_def, spectralEfficiency_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [bandwidthShare_apply, mul_div_right_comm]; congr 2
  rw [decoupledBandSNR_def, commBeta_def, commEpsilon_def, norm_commDataSignal (h n) (s n),
    hs n, mul_one]
  have hden_pos : 0 < α n * μ n ^ 2 * B n * Sn n + Ir / ρg ^ 2 * q * B n := by
    have h1 : 0 ≤ α n * μ n ^ 2 * B n * Sn n :=
      mul_nonneg (mul_nonneg (mul_nonneg (hα n) (sq_nonneg (μ n))) (hB n).le) (hSn n).le
    have h2 : 0 < Ir / ρg ^ 2 * q * B n :=
      mul_pos (mul_pos (div_pos hIr (sq_pos_of_ne_zero hρ)) hq) (hB n)
    exact add_pos_of_nonneg_of_pos h1 h2
  have heps_pos : 0 < α n + q * Ir / (μ n ^ 2 * ρg ^ 2 * Sn n) :=
    add_pos_of_nonneg_of_pos (hα n)
      (div_pos (mul_pos hq hIr)
        (mul_pos (mul_pos (sq_pos_of_ne_zero (hμ n)) (sq_pos_of_ne_zero hρ)) (hSn n)))
  congr 1
  rw [div_eq_div_iff hden_pos.ne' heps_pos.ne']
  field_simp [(hB n).ne', (hSn n).ne', hμ n, hρ]

/-! ### Exact Partial Derivatives, Concavity, and KKT Logarithm Witness -/

/-- Exact first coordinate partial derivative of `spectralEfficiency γ β ε` along band `n` on
`[0, ∞)`. -/
theorem hasDerivAt_spectralEfficiency_coord {N : ℕ} (γ β ε α : Fin N → ℝ) (n : Fin N)
    (hβ : 0 < β n) (hε : 0 < ε n) (hα : 0 ≤ α n) :
    HasDerivAt (fun x : ℝ ↦ spectralEfficiency γ β ε (Function.update α n x))
      (Optimization.rationalLogDeriv (γ n) (β n) (ε n) (α n)) (α n) := by
  have hsplit : (fun x : ℝ ↦ spectralEfficiency γ β ε (Function.update α n x)) =
      fun x : ℝ ↦ Optimization.rationalLogUtility (γ n) (β n) (ε n) x +
        ∑ m ∈ Finset.univ.erase n, Optimization.rationalLogUtility (γ m) (β m) (ε m) (α m) := by
    ext x; rw [spectralEfficiency_eq_rationalLogSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ n),
      Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)])
  rw [hsplit]
  simpa using (Optimization.hasDerivAt_rationalLogUtility hβ hε hα).add_const
    (∑ m ∈ Finset.univ.erase n, Optimization.rationalLogUtility (γ m) (β m) (ε m) (α m))

/-- Exact second coordinate partial derivative of `spectralEfficiency γ β ε` along band `n` on
`[0, ∞)`, including `1 / Real.log 2` in the denominator. -/
theorem hasDerivAt_spectralEfficiency_secondCoord {N : ℕ} (γ β ε α : Fin N → ℝ) (n : Fin N)
    (hβ : 0 < β n) (hε : 0 < ε n) (hα : 0 ≤ α n) :
    HasDerivAt (Optimization.rationalLogDeriv (γ n) (β n) (ε n))
      (-(γ n * β n * ε n * (2 * (1 + β n) * α n + (2 + β n) * ε n)) /
        (Real.log 2 * ((1 + β n) * α n + ε n) ^ 2 * (α n + ε n) ^ 2)) (α n) :=
  Optimization.hasDerivAt_rationalLogDeriv hβ hε hα

/-- Strict negativity of the diagonal second partial derivative of `spectralEfficiency`. -/
theorem spectralEfficiency_secondCoord_neg {N : ℕ} {γ β ε α : Fin N → ℝ} {n : Fin N}
    (hγ : 0 < γ n) (hβ : 0 < β n) (hε : 0 < ε n) (hα : 0 ≤ α n) :
    -(γ n * β n * ε n * (2 * (1 + β n) * α n + (2 + β n) * ε n)) /
        (Real.log 2 * ((1 + β n) * α n + ε n) ^ 2 * (α n + ε n) ^ 2) < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

/-- Vanishing of every off-diagonal mixed second partial derivative (`m ≠ n`) of
`spectralEfficiency`. -/
theorem hasDerivAt_spectralEfficiency_mixedCoord {N : ℕ} (γ β ε α : Fin N → ℝ)
    {m n : Fin N} (hmn : m ≠ n) :
    HasDerivAt (fun x : ℝ ↦ Optimization.rationalLogDeriv (γ m) (β m) (ε m)
        (Function.update α n x m)) 0 (α n) := by
  have hconst : (fun x : ℝ ↦ Optimization.rationalLogDeriv (γ m) (β m) (ε m)
      (Function.update α n x m)) =
      fun _ : ℝ ↦ Optimization.rationalLogDeriv (γ m) (β m) (ε m) (α m) :=
    funext fun x ↦ by rw [Function.update_of_ne hmn]
  rw [hconst]; exact hasDerivAt_const (α n) _

private lemma strictConcave_coord {w β ε : ℝ} (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε)
    {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≠ v)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * Optimization.rationalLogUtility w β ε u +
      b * Optimization.rationalLogUtility w β ε v <
      Optimization.rationalLogUtility w β ε (a * u + b * v) := by
  let f := Optimization.rationalLogUtility w β ε
  let f' := Optimization.rationalLogDeriv w β ε
  have hderiv : ∀ t ≥ 0, HasDerivAt f (f' t) t :=
    fun t ht ↦ Optimization.hasDerivAt_rationalLogUtility hβ hε ht
  have hcont : ContinuousOn f (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hstrict : StrictAntiOn f' (Set.Ici 0) :=
    Optimization.strictAntiOn_rationalLogDeriv hw hβ hε
  set z : ℝ := a * u + b * v
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha.le hu) (mul_nonneg hb.le hv)
  have htan : ∀ t : ℝ, 0 ≤ t → t ≠ z → f t - f z < f' z * (t - z) := by
    intro t ht htz
    rcases lt_or_gt_of_ne htz with hlt | hgt
    · have hsub : Set.Icc t z ⊆ Set.Ici 0 := fun q hq ↦ ht.trans hq.1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt (hcont.mono hsub)
        fun q hq ↦ hderiv q (hsub (Set.Ioo_subset_Icc_self hq))
      have hd : f z - f t = f' c * (z - t) :=
        ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm
      have hfc : f' z < f' c := hstrict (ht.trans hc.1.le) hz hc.2
      linarith [mul_lt_mul_of_pos_right hfc (sub_pos.mpr hlt)]
    · have hsub : Set.Icc z t ⊆ Set.Ici 0 := fun q hq ↦ hz.trans hq.1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt (hcont.mono hsub)
        fun q hq ↦ hderiv q (hsub (Set.Ioo_subset_Icc_self hq))
      have hd : f t - f z = f' c * (t - z) :=
        ((eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope).symm
      have hfc : f' c < f' z := hstrict hz (hz.trans hc.1.le) hc.1
      rw [hd]; exact mul_lt_mul_of_pos_right hfc (sub_pos.mpr hgt)
  have huz : u ≠ z := fun heq ↦ huv (by
    have : b * (u - v) = 0 := by dsimp only [z] at heq; nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb.ne'))
  have hvz : v ≠ z := fun heq ↦ huv (by
    have : a * (v - u) = 0 := by dsimp only [z] at heq; nlinarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha.ne')).symm)
  have h1 := mul_lt_mul_of_pos_left (htan u hu huz) ha
  have h2 := mul_lt_mul_of_pos_left (htan v hv hvz) hb
  have hb_eq : b = 1 - a := by linarith
  have hlin : a * (f' z * (u - z)) + b * (f' z * (v - z)) = 0 := by
    dsimp only [z]; rw [hb_eq]; ring
  have hfz : a * f z + b * f z = f z := by rw [hb_eq]; ring
  linarith

/-- Convexity of the simplex constraint set `Optimization.simplexBudgetSet Finset.univ 1` and
strict concavity of `spectralEfficiency γ β ε` over it for positive `γ, β, ε`. -/
theorem strictConcaveOn_spectralEfficiency {N : ℕ} {γ β ε : Fin N → ℝ}
    (hγ : ∀ n, 0 < γ n) (hβ : ∀ n, 0 < β n) (hε : ∀ n, 0 < ε n) :
    StrictConcaveOn ℝ (Optimization.simplexBudgetSet (Finset.univ : Finset (Fin N)) 1)
      (spectralEfficiency γ β ε) := by
  have hconv : Convex ℝ (Optimization.simplexBudgetSet (Finset.univ : Finset (Fin N)) 1) := by
    intro x hx y hy a b ha hb hab
    rw [Optimization.mem_simplexBudgetSet_iff] at hx hy ⊢
    refine ⟨fun n _ ↦ add_nonneg (mul_nonneg ha (hx.1 n (Finset.mem_univ n)))
      (mul_nonneg hb (hy.1 n (Finset.mem_univ n))), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [Optimization.mem_simplexBudgetSet_iff] at hx hy
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hxy
  simp only [spectralEfficiency_eq_rationalLogSum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨n₀, Finset.mem_univ n₀,
    strictConcave_coord (hγ n₀) (hβ n₀) (hε n₀) (hx.1 n₀ (Finset.mem_univ n₀))
      (hy.1 n₀ (Finset.mem_univ n₀)) hn₀ ha hb hab⟩
  by_cases hneq : x n = y n
  · rw [hneq]
    have hb_eq : b = 1 - a := by linarith
    rw [show a * y n + b * y n = y n by rw [hb_eq]; ring]
    exact (show a * Optimization.rationalLogUtility (γ n) (β n) (ε n) (y n) +
        b * Optimization.rationalLogUtility (γ n) (β n) (ε n) (y n) =
        Optimization.rationalLogUtility (γ n) (β n) (ε n) (y n) by rw [hb_eq]; ring).le
  · exact (strictConcave_coord (hγ n) (hβ n) (hε n) (hx.1 n (Finset.mem_univ n))
      (hy.1 n (Finset.mem_univ n)) hneq ha hb hab).le

/-- Concrete `N = 2` simplex witness confirming that Appendix D Eq. omits
`1 / ln 2` in `∂ℒ / ∂α_n`, while `hasDerivAt_spectralEfficiency_secondCoord` matches the exact
`arXiv:2505.24168v3` Eq. formula with `ln 2` in the denominator. -/
theorem exists_commKKT_log2_counterexample :
    let γ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let β : Fin 2 → ℝ := ![1, 1]
    let ε : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    γ ∈ Optimization.simplexBudgetSet Finset.univ 1 ∧
      α ∈ Optimization.simplexBudgetSet Finset.univ 1 ∧
      (∀ n, 0 < γ n ∧ 0 < β n ∧ 0 < ε n ∧ 0 < α n) ∧
      (HasDerivAt (fun x : ℝ ↦ spectralEfficiency γ β ε (Function.update α 0 x))
          (Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0) (α 0)) (α 0) ∧
        Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0) (α 0) ≠
          γ 0 * β 0 * ε 0 / (((1 + β 0) * α 0 + ε 0) * (α 0 + ε 0))) ∧
      HasDerivAt (Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0))
        (-(γ 0 * β 0 * ε 0 * (2 * (1 + β 0) * α 0 + (2 + β 0) * ε 0)) /
          ((α 0 + ε 0) ^ 2 * ((1 + β 0) * α 0 + ε 0) ^ 2 * Real.log 2)) (α 0) := by
  intro γ β ε α
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hγ_mem : γ ∈ Optimization.simplexBudgetSet Finset.univ 1 :=
    (Optimization.mem_simplexBudgetSet_iff).mpr
      ⟨fun i _ ↦ by fin_cases i <;> simp [γ], by simp [γ, Fin.sum_univ_two]; norm_num⟩
  have hα_mem : α ∈ Optimization.simplexBudgetSet Finset.univ 1 :=
    (Optimization.mem_simplexBudgetSet_iff).mpr
      ⟨fun i _ ↦ by fin_cases i <;> simp [α], by simp [α, Fin.sum_univ_two]; norm_num⟩
  have hpos : ∀ n, 0 < γ n ∧ 0 < β n ∧ 0 < ε n ∧ 0 < α n := fun n ↦ by
    fin_cases n <;> simp [γ, β, ε, α]
  have h0 := hpos 0
  have hd1 := hasDerivAt_spectralEfficiency_coord γ β ε α 0 h0.2.1 h0.2.2.1 h0.2.2.2.le
  have hd2 : HasDerivAt (Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0))
      (-(γ 0 * β 0 * ε 0 * (2 * (1 + β 0) * α 0 + (2 + β 0) * ε 0)) /
        ((α 0 + ε 0) ^ 2 * ((1 + β 0) * α 0 + ε 0) ^ 2 * Real.log 2)) (α 0) :=
    (hasDerivAt_spectralEfficiency_secondCoord γ β ε α 0 h0.2.1 h0.2.2.1
      h0.2.2.2.le).congr_deriv (by ring)
  have hne1 : Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0) (α 0) ≠
      γ 0 * β 0 * ε 0 / (((1 + β 0) * α 0 + ε 0) * (α 0 + ε 0)) := by
    rw [Optimization.rationalLogDeriv_def]
    simp only [γ, β, ε, α, Matrix.cons_val_zero]; intro heq
    have hmul := (div_eq_div_iff (by positivity) (by positivity)).mp heq; linarith
  exact ⟨hγ_mem, hα_mem, hpos, ⟨hd1, hne1⟩, hd2⟩

/-! ### Optimal Communication Rabi Attention (Theorem 3) and Cesium Benchmark -/

/-- Closed-form KKT water-filling Rabi attention
`max 0 ((-(2 + β n) * ε n + √(β n ^ 2 * ε n ^ 2 + 4 * ν * γ n * β n * (1 + β n) * ε n)) /
(2 * (1 + β n)))`. -/
noncomputable def optimalCommRabiAttention {N : ℕ} (γ β ε : Fin N → ℝ) (ν : ℝ) (n : Fin N) : ℝ :=
  max 0 ((-(2 + β n) * ε n +
    Real.sqrt (β n ^ 2 * ε n ^ 2 + 4 * ν * γ n * β n * (1 + β n) * ε n)) / (2 * (1 + β n)))
/-- Function-level unfolding of `optimalCommRabiAttention`. -/
theorem optimalCommRabiAttention_def {N : ℕ} (γ β ε : Fin N → ℝ) (ν : ℝ) :
    optimalCommRabiAttention γ β ε ν = fun n ↦
      max 0 ((-(2 + β n) * ε n +
        Real.sqrt (β n ^ 2 * ε n ^ 2 + 4 * ν * γ n * β n * (1 + β n) * ε n)) /
          (2 * (1 + β n))) := by rfl
/-- Coordinatewise evaluation of `optimalCommRabiAttention`. -/
@[simp, grind =]
theorem optimalCommRabiAttention_apply {N : ℕ} (γ β ε : Fin N → ℝ) (ν : ℝ) (n : Fin N) :
    optimalCommRabiAttention γ β ε ν n =
      max 0 ((-(2 + β n) * ε n +
        Real.sqrt (β n ^ 2 * ε n ^ 2 + 4 * ν * γ n * β n * (1 + β n) * ε n)) /
          (2 * (1 + β n))) := by rfl

/-- Coordinatewise identification of `optimalCommRabiAttention` with
`Optimization.rationalLogAlloc`. -/
theorem optimalCommRabiAttention_eq_rationalLogAlloc {N : ℕ} (γ β ε : Fin N → ℝ) (ν : ℝ) :
    optimalCommRabiAttention γ β ε ν =
      fun n ↦ Optimization.rationalLogAlloc (γ n) (β n) (ε n) ν := by
  ext n; rw [optimalCommRabiAttention_apply, Optimization.rationalLogAlloc_def]

/-- Theorem 3 (Optimal communication Rabi attentions): existence and uniqueness among all
nonnegative multipliers `0 ≤ ν'` of `νStar > 0` satisfying the simplex budget constraint, and
uniqueness of `optimalCommRabiAttention γ β ε νStar` as the global maximizer of
`spectralEfficiency` over `Optimization.simplexBudgetSet Finset.univ 1`. -/
theorem theorem3_optimalCommRabiAttention {N : ℕ} (hN : 0 < N) {γ β ε : Fin N → ℝ}
    (hγ : ∀ n, 0 < γ n) (hβ : ∀ n, 0 < β n) (hε : ∀ n, 0 < ε n) :
    ∃ νStar : ℝ, 0 < νStar ∧
      (∀ ν' : ℝ, 0 ≤ ν' → ∑ n : Fin N, optimalCommRabiAttention γ β ε ν' n = 1 → ν' = νStar) ∧
      optimalCommRabiAttention γ β ε νStar ∈ Optimization.simplexBudgetSet Finset.univ 1 ∧
      IsMaxOn (spectralEfficiency γ β ε) (Optimization.simplexBudgetSet Finset.univ 1)
        (optimalCommRabiAttention γ β ε νStar) ∧
      ∀ α ∈ Optimization.simplexBudgetSet Finset.univ 1,
        IsMaxOn (spectralEfficiency γ β ε) (Optimization.simplexBudgetSet Finset.univ 1) α →
        α = optimalCommRabiAttention γ β ε νStar := by
  obtain ⟨νStar, hν_pos, hν_uniq, hmem, hmax, huniq⟩ :=
    Optimization.existsUnique_rationalLogSimplexMax (s := (Finset.univ : Finset (Fin N))) (P := 1)
      (w := γ) (β := β) (ε := ε) ⟨⟨0, hN⟩, Finset.mem_univ _⟩ one_pos
      (fun n _ ↦ hγ n) (fun n _ ↦ hβ n) (fun n _ ↦ hε n)
  have hobj : (fun y : Fin N → ℝ ↦
      ∑ n : Fin N, Optimization.rationalLogUtility (γ n) (β n) (ε n) (y n)) =
      spectralEfficiency γ β ε :=
    funext fun y ↦ (spectralEfficiency_eq_rationalLogSum γ β ε y).symm
  rw [hobj] at hmax huniq
  refine ⟨νStar, hν_pos, fun ν' hν'_nn hsum ↦ ?_, ?_, ?_, fun α hα hα_max ↦ ?_⟩
  · rcases eq_or_lt_of_le hν'_nn with rfl | hν'_pos
    · exfalso
      have hzero : ∀ n : Fin N, optimalCommRabiAttention γ β ε 0 n = 0 := fun n ↦ by
        rw [optimalCommRabiAttention_eq_rationalLogAlloc]
        exact (Optimization.rationalLogAlloc_eq_zero_iff (hγ n) (hβ n) (hε n) le_rfl).mpr
          (div_nonneg (hε n).le (mul_pos (hγ n) (hβ n)).le)
      simp only [hzero, Finset.sum_const_zero] at hsum
      exact zero_ne_one hsum
    · refine hν_uniq ν' hν'_pos ?_
      simpa only [← optimalCommRabiAttention_apply, optimalCommRabiAttention_eq_rationalLogAlloc]
        using hsum
  · simpa only [← optimalCommRabiAttention_eq_rationalLogAlloc] using hmem
  · simpa only [← optimalCommRabiAttention_eq_rationalLogAlloc] using hmax
  · ext n; rw [optimalCommRabiAttention_eq_rationalLogAlloc]
    exact huniq α hα hα_max (Finset.mem_univ n)

/-- Jointly optimal reference Rabi frequencies `√(optimalRabiSumSquare χ₀ Γ * α⋆ n)`. -/
noncomputable def optimalCommRefRabiFreq {N : ℕ} (χ₀ Γ : ℝ) (γ β ε : Fin N → ℝ)
    (νStar : ℝ) : Fin N → ℝ :=
  reconstructRabiFreq (optimalRabiSumSquare χ₀ Γ) (optimalCommRabiAttention γ β ε νStar)
/-- Definitional unfolding of `optimalCommRefRabiFreq`. -/
theorem optimalCommRefRabiFreq_def {N : ℕ} (χ₀ Γ : ℝ) (γ β ε : Fin N → ℝ) (νStar : ℝ) :
    optimalCommRefRabiFreq χ₀ Γ γ β ε νStar =
      reconstructRabiFreq (optimalRabiSumSquare χ₀ Γ) (optimalCommRabiAttention γ β ε νStar) := by
  rfl
/-- `optimalCommRefRabiFreq` realizes `optimalRabiSumSquare χ₀ Γ` and
`optimalCommRabiAttention γ β ε νStar`. -/
theorem optimalCommRefRabiFreq_properties {N : ℕ} {χ₀ Γ : ℝ} (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ)
    {γ β ε : Fin N → ℝ} {νStar : ℝ}
    (hmem : optimalCommRabiAttention γ β ε νStar ∈ Optimization.simplexBudgetSet Finset.univ 1) :
    rabiSumSquare (optimalCommRefRabiFreq χ₀ Γ γ β ε νStar) = optimalRabiSumSquare χ₀ Γ ∧
      rabiAttention (optimalCommRefRabiFreq χ₀ Γ γ β ε νStar) =
        optimalCommRabiAttention γ β ε νStar := by
  have hA_pos : 0 < optimalRabiSumSquare χ₀ Γ := optimalRabiSumSquare_pos hχ₀ hΓ
  rw [optimalCommRefRabiFreq_def]
  exact ⟨rabiSumSquare_reconstructRabiFreq hA_pos.le hmem,
    rabiAttention_reconstructRabiFreq hA_pos hmem⟩

private lemma twoBand_comm_alpha_lt_of_deriv_lt {γ β ε : Fin 2 → ℝ}
    (hγ₀ : 0 < γ 0) (hγ₁ : 0 < γ 1)
    (hβ₀ : 0 < β 0) (hβ₁ : 0 < β 1) (hε₀ : 0 < ε 0) (hε₁ : 0 < ε 1)
    {νStar : ℝ} (hν : 0 < νStar)
    (hmem : optimalCommRabiAttention γ β ε νStar ∈ Optimization.simplexBudgetSet Finset.univ 1)
    (hderiv : Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0) (1 / 2) <
      Optimization.rationalLogDeriv (γ 1) (β 1) (ε 1) (1 / 2)) :
    optimalCommRabiAttention γ β ε νStar 0 < optimalCommRabiAttention γ β ε νStar 1 := by
  have hmem' := (Optimization.mem_simplexBudgetSet_iff).mp hmem
  rw [Fin.sum_univ_two] at hmem'
  let α₀ := optimalCommRabiAttention γ β ε νStar 0
  let α₁ := optimalCommRabiAttention γ β ε νStar 1
  change α₀ < α₁
  have hα₁_nn : 0 ≤ α₁ := hmem'.1 1 (Finset.mem_univ 1)
  rcases eq_or_lt_of_le (hmem'.1 0 (Finset.mem_univ 0)) with h0_zero | h0_pos
  · linarith [hmem'.2]
  · by_contra hnot
    have hle10 : α₁ ≤ α₀ := not_lt.mp hnot
    have hhalf0 : (1 / 2 : ℝ) ≤ α₀ := by linarith [hmem'.2]
    have hhalf1 : α₁ ≤ (1 / 2 : ℝ) := by linarith [hmem'.2]
    have hkkt₀ := Optimization.rationalLogAlloc_kkt hγ₀ hβ₀ hε₀ hν
    have hkkt₁ := Optimization.rationalLogAlloc_kkt hγ₁ hβ₁ hε₁ hν
    have hα₀_eq : α₀ = Optimization.rationalLogAlloc (γ 0) (β 0) (ε 0) νStar :=
      congrFun (optimalCommRabiAttention_eq_rationalLogAlloc γ β ε νStar) 0
    have hα₁_eq : α₁ = Optimization.rationalLogAlloc (γ 1) (β 1) (ε 1) νStar :=
      congrFun (optimalCommRabiAttention_eq_rationalLogAlloc γ β ε νStar) 1
    have hd₀ : Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0) α₀ = 1 / (νStar * Real.log 2) := by
      have hpos0 : 0 < Optimization.rationalLogAlloc (γ 0) (β 0) (ε 0) νStar := hα₀_eq ▸ h0_pos
      rw [hα₀_eq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hkkt₀.2.2).resolve_left hpos0.ne')
    have hd₁_le : Optimization.rationalLogDeriv (γ 1) (β 1) (ε 1) α₁ ≤
        1 / (νStar * Real.log 2) := hα₁_eq ▸ hkkt₁.2.1
    have hanti₀ := (Optimization.strictAntiOn_rationalLogDeriv hγ₀ hβ₀ hε₀).antitoneOn
      (by norm_num : (0 : ℝ) ≤ 1 / 2) h0_pos.le hhalf0
    have hanti₁ := (Optimization.strictAntiOn_rationalLogDeriv hγ₁ hβ₁ hε₁).antitoneOn
      hα₁_nn (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf1
    have hmid : Optimization.rationalLogDeriv (γ 1) (β 1) (ε 1) (1 / 2) ≤
        Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0) (1 / 2) :=
      hanti₁.trans (hd₁_le.trans (hd₀ ▸ hanti₀))
    linarith

private lemma cesium_deriv_lt_of_five_le_beta1 {γ β ε : Fin 2 → ℝ}
    (hγ₀ : γ 0 = 1 / 2) (hγ₁ : γ 1 = 1 / 2)
    (hβ₀ : 0 < β 0) (hβ₁ : 5 ≤ β 1)
    (hε₀ : 0 < ε 0) (hε₁ : 0 < ε 1) (hε₁_lt : ε 1 < 1 / 20) (hrat : 10 * ε 0 < 7 * ε 1) :
    Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0) (1 / 2) <
      Optimization.rationalLogDeriv (γ 1) (β 1) (ε 1) (1 / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hγ₀, hγ₁, Optimization.rationalLogDeriv_def, Optimization.rationalLogDeriv_def]
  have h0_ub :
      (1 / 2 : ℝ) * β 0 * ε 0 /
          (Real.log 2 * ((1 + β 0) * (1 / 2) + ε 0) * (1 / 2 + ε 0)) <
        2 * ε 0 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by positivity) hlog2]
    have hnum_lt : (1 / 2 : ℝ) * β 0 * ε 0 < (1 / 2 : ℝ) * (1 + β 0) * ε 0 := by nlinarith
    have hden_gt : (1 / 2 : ℝ) * ((1 + β 0) * (1 / 2)) <
        ((1 + β 0) * (1 / 2) + ε 0) * (1 / 2 + ε 0) := by nlinarith
    have hprod : (1 / 2 : ℝ) * β 0 * ε 0 <
        2 * ε 0 * (((1 + β 0) * (1 / 2) + ε 0) * (1 / 2 + ε 0)) := by
      have h1 : (1 / 2 : ℝ) * (1 + β 0) * ε 0 =
          2 * ε 0 * ((1 / 2 : ℝ) * ((1 + β 0) * (1 / 2))) := by ring
      have h2 := mul_lt_mul_of_pos_left hden_gt (by positivity : 0 < 2 * ε 0)
      linarith
    calc (1 / 2 : ℝ) * β 0 * ε 0 * Real.log 2
        < 2 * ε 0 * (((1 + β 0) * (1 / 2) + ε 0) * (1 / 2 + ε 0)) * Real.log 2 :=
          mul_lt_mul_of_pos_right hprod hlog2
      _ = 2 * ε 0 * (Real.log 2 * ((1 + β 0) * (1 / 2) + ε 0) * (1 / 2 + ε 0)) := by ring
  have h1_lb :
      (25 / 17 : ℝ) * ε 1 / Real.log 2 <
        (1 / 2 : ℝ) * β 1 * ε 1 /
          (Real.log 2 * ((1 + β 1) * (1 / 2) + ε 1) * (1 / 2 + ε 1)) := by
    rw [div_lt_div_iff₀ hlog2 (by positivity)]
    have hfac : 5 * ((1 + β 1) * (1 / 2) + ε 1) ≤ β 1 * (3 + ε 1) := by nlinarith
    have h1 : (3 + ε 1) * (1 / 2 + ε 1) < 17 / 10 := by nlinarith
    have h2 : ((1 + β 1) * (1 / 2) + ε 1) * (1 / 2 + ε 1) * 5 < (17 / 10) * β 1 := by
      have hmul := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ 1 / 2 + ε 1)
      have hlt := mul_lt_mul_of_pos_left h1 (by linarith : 0 < β 1)
      linarith
    have hgoal : (25 / 17 : ℝ) * ε 1 * (((1 + β 1) * (1 / 2) + ε 1) * (1 / 2 + ε 1)) <
        (1 / 2 : ℝ) * β 1 * ε 1 := by nlinarith
    calc (25 / 17 : ℝ) * ε 1 * (Real.log 2 * ((1 + β 1) * (1 / 2) + ε 1) * (1 / 2 + ε 1))
        = (25 / 17 : ℝ) * ε 1 * (((1 + β 1) * (1 / 2) + ε 1) * (1 / 2 + ε 1)) * Real.log 2 := by
          ring
      _ < (1 / 2 : ℝ) * β 1 * ε 1 * Real.log 2 := mul_lt_mul_of_pos_right hgoal hlog2
  have hmid : (2 * ε 0 / Real.log 2) < (25 / 17 : ℝ) * ε 1 / Real.log 2 := by
    rw [div_lt_div_iff_of_pos_right hlog2]
    linarith
  exact h0_ub.trans (hmid.trans h1_lb)

private lemma two_mul_boseEinstein_add_one_bounds {x : ℝ} (hx : 0 < x) :
    2 / x - 1 < 2 * (1 / (Real.exp x - 1)) + 1 ∧
      2 * (1 / (Real.exp x - 1)) + 1 < 2 / x + 1 := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_gt : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
  have hexp_sub_pos : 0 < Real.exp x - 1 := by linarith
  have hneg_exp : -x + 1 < (Real.exp x)⁻¹ := by
    simpa [Real.exp_neg] using Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  have hexp_neg_mul : (1 - x) * Real.exp x < 1 := by
    have hmul := mul_lt_mul_of_pos_right hneg_exp hexp_pos
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have h1 : 2 / x - 1 = (2 - x) / x := by field_simp [hx.ne']
  have h2 : 2 * (1 / (Real.exp x - 1)) + 1 = (Real.exp x + 1) / (Real.exp x - 1) := by
    field_simp [hexp_sub_pos.ne']; ring
  have h3 : 2 / x + 1 = (2 + x) / x := by field_simp [hx.ne']
  refine ⟨?_, ?_⟩
  · rw [h1, h2, div_lt_div_iff₀ hx hexp_sub_pos]
    have hdiff : (Real.exp x + 1) * x - (2 - x) * (Real.exp x - 1) =
        2 * (1 - (1 - x) * Real.exp x) := by ring
    linarith
  · rw [h2, h3, div_lt_div_iff₀ hexp_sub_pos hx]
    have hdiff : (2 + x) * (Real.exp x - 1) - (Real.exp x + 1) * x =
        2 * (Real.exp x - (x + 1)) := by ring
    linarith

private lemma extrinsicFieldSpectralDensity_bounds {ħ ω ε₀ c kB Ta : ℝ}
    (hħ : 0 < ħ) (hω : 0 < ω) (hε₀ : 0 < ε₀) (hc : 0 < c) (hkB : 0 < kB) (hTa : 0 < Ta) :
    ω ^ 2 * (2 * kB * Ta - ħ * ω) / (Real.pi * ε₀ * c ^ 3) <
        extrinsicFieldSpectralDensity ħ ω ε₀ c kB Ta ∧
      extrinsicFieldSpectralDensity ħ ω ε₀ c kB Ta <
        ω ^ 2 * (2 * kB * Ta + ħ * ω) / (Real.pi * ε₀ * c ^ 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx : 0 < ħ * ω / (kB * Ta) := div_pos (mul_pos hħ hω) (mul_pos hkB hTa)
  obtain ⟨hlo, hhi⟩ := two_mul_boseEinstein_add_one_bounds hx
  have hfac_pos : 0 < ħ * ω ^ 3 / (Real.pi * ε₀ * c ^ 3) := by positivity
  have hden_ne : Real.pi * ε₀ * c ^ 3 ≠ 0 := by positivity
  have hlo_eq : (ħ * ω ^ 3 / (Real.pi * ε₀ * c ^ 3)) * (2 / (ħ * ω / (kB * Ta)) - 1) =
      ω ^ 2 * (2 * kB * Ta - ħ * ω) / (Real.pi * ε₀ * c ^ 3) := by
    field_simp [hħ.ne', hω.ne', hden_ne]
  have hhi_eq : (ħ * ω ^ 3 / (Real.pi * ε₀ * c ^ 3)) * (2 / (ħ * ω / (kB * Ta)) + 1) =
      ω ^ 2 * (2 * kB * Ta + ħ * ω) / (Real.pi * ε₀ * c ^ 3) := by
    field_simp [hħ.ne', hω.ne', hden_ne]
  have hSn_eq : extrinsicFieldSpectralDensity ħ ω ε₀ c kB Ta =
      (ħ * ω ^ 3 / (Real.pi * ε₀ * c ^ 3)) *
        (2 * (1 / (Real.exp (ħ * ω / (kB * Ta)) - 1)) + 1) := by
    rw [extrinsicFieldSpectralDensity_def, boseEinsteinOccupation_def]; ring
  rw [hSn_eq]
  exact ⟨hlo_eq ▸ mul_lt_mul_of_pos_left hlo hfac_pos, hhi_eq ▸ mul_lt_mul_of_pos_left hhi hfac_pos⟩

private lemma cesium_spectral_summary {q a₀ : ℝ} (hq : 0 < q) (ha₀ : 0 < a₀) :
    let ħ : ℝ := 1.054571817e-34
    let ε₀ : ℝ := 8.8541878128e-12
    let c : ℝ := 3e8
    let kB : ℝ := 1.380649e-23
    let Ta : ℝ := 300
    0 < ħ ∧ 0 < ε₀ ∧ 0 < c ∧ 0 < kB ∧ 0 < Ta ∧
      0 < 2 * Real.pi * 14.791e9 ∧ 0 < 2 * Real.pi * 30.618e9 ∧
      extrinsicFieldSpectralDensity ħ (2 * Real.pi * 14.791e9) ε₀ c kB Ta <
        extrinsicFieldSpectralDensity ħ (2 * Real.pi * 30.618e9) ε₀ c kB Ta ∧
      (736 * q * a₀) ^ 2 *
          extrinsicFieldSpectralDensity ħ (2 * Real.pi * 30.618e9) ε₀ c kB Ta <
        (2013 * q * a₀) ^ 2 *
          extrinsicFieldSpectralDensity ħ (2 * Real.pi * 14.791e9) ε₀ c kB Ta ∧
      10 * ((736 * q * a₀) ^ 2 *
          extrinsicFieldSpectralDensity ħ (2 * Real.pi * 30.618e9) ε₀ c kB Ta) <
        7 * ((2013 * q * a₀) ^ 2 *
          extrinsicFieldSpectralDensity ħ (2 * Real.pi * 14.791e9) ε₀ c kB Ta) := by
  intro ħ ε₀ c kB Ta
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hħ : 0 < ħ := by dsimp only [ħ]; norm_num
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; norm_num
  have hc : 0 < c := by dsimp only [c]; norm_num
  have hkB : 0 < kB := by dsimp only [kB]; norm_num
  have hTa : 0 < Ta := by dsimp only [Ta]; norm_num
  have hω0 : 0 < 2 * Real.pi * 14.791e9 := by positivity
  have hω1 : 0 < 2 * Real.pi * 30.618e9 := by positivity
  have hfac_pos : 0 < (2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3) := by positivity
  have hqa_pos : 0 < (q * a₀) ^ 2 * (2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3) := by positivity
  obtain ⟨h0_lo, h0_hi⟩ := extrinsicFieldSpectralDensity_bounds hħ hω0 hε₀ hc hkB hTa
  obtain ⟨h1_lo, h1_hi⟩ := extrinsicFieldSpectralDensity_bounds hħ hω1 hε₀ hc hkB hTa
  have hmul0 : ħ * (2 * Real.pi * 14.791e9) < ħ * (2 * 4 * 14.791e9) := by nlinarith
  have hmul1 : ħ * (2 * Real.pi * 30.618e9) < ħ * (2 * 4 * 30.618e9) := by nlinarith
  have hsn_lt : extrinsicFieldSpectralDensity ħ (2 * Real.pi * 14.791e9) ε₀ c kB Ta <
      extrinsicFieldSpectralDensity ħ (2 * Real.pi * 30.618e9) ε₀ c kB Ta := by
    have h0_ub :
        (2 * Real.pi * 14.791e9) ^ 2 * (2 * kB * Ta + ħ * (2 * Real.pi * 14.791e9)) /
            (Real.pi * ε₀ * c ^ 3) <
          ((2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
            ((14.791e9 : ℝ) ^ 2 * (2 * kB * Ta + ħ * (2 * 4 * 14.791e9))) :=
      calc (2 * Real.pi * 14.791e9) ^ 2 * (2 * kB * Ta + ħ * (2 * Real.pi * 14.791e9)) /
              (Real.pi * ε₀ * c ^ 3)
          = ((2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
              ((14.791e9 : ℝ) ^ 2 * (2 * kB * Ta + ħ * (2 * Real.pi * 14.791e9))) := by ring
        _ < ((2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
              ((14.791e9 : ℝ) ^ 2 * (2 * kB * Ta + ħ * (2 * 4 * 14.791e9))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) (by norm_num)) hfac_pos
    have h1_lb :
        ((2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
            ((30.618e9 : ℝ) ^ 2 * (2 * kB * Ta - ħ * (2 * 4 * 30.618e9))) <
          (2 * Real.pi * 30.618e9) ^ 2 * (2 * kB * Ta - ħ * (2 * Real.pi * 30.618e9)) /
            (Real.pi * ε₀ * c ^ 3) :=
      calc ((2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
              ((30.618e9 : ℝ) ^ 2 * (2 * kB * Ta - ħ * (2 * 4 * 30.618e9)))
          < ((2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
              ((30.618e9 : ℝ) ^ 2 * (2 * kB * Ta - ħ * (2 * Real.pi * 30.618e9))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) (by norm_num)) hfac_pos
        _ = (2 * Real.pi * 30.618e9) ^ 2 * (2 * kB * Ta - ħ * (2 * Real.pi * 30.618e9)) /
              (Real.pi * ε₀ * c ^ 3) := by ring
    have hmid : (14.791e9 : ℝ) ^ 2 * (2 * kB * Ta + ħ * (2 * 4 * 14.791e9)) <
        (30.618e9 : ℝ) ^ 2 * (2 * kB * Ta - ħ * (2 * 4 * 30.618e9)) := by
      dsimp only [kB, Ta, ħ]; norm_num
    exact h0_hi.trans
      (h0_ub.trans ((mul_lt_mul_of_pos_left hmid hfac_pos).trans (h1_lb.trans h1_lo)))
  have h1_ub : (736 * q * a₀) ^ 2 *
        extrinsicFieldSpectralDensity ħ (2 * Real.pi * 30.618e9) ε₀ c kB Ta <
      ((q * a₀) ^ 2 * (2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
        ((736 : ℝ) ^ 2 * (30.618e9 : ℝ) ^ 2 * (2 * kB * Ta + ħ * (2 * 4 * 30.618e9))) :=
    calc (736 * q * a₀) ^ 2 *
            extrinsicFieldSpectralDensity ħ (2 * Real.pi * 30.618e9) ε₀ c kB Ta
        < (736 * q * a₀) ^ 2 * ((2 * Real.pi * 30.618e9) ^ 2 *
            (2 * kB * Ta + ħ * (2 * Real.pi * 30.618e9)) / (Real.pi * ε₀ * c ^ 3)) :=
          mul_lt_mul_of_pos_left h1_hi (by positivity)
      _ = ((q * a₀) ^ 2 * (2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
            ((736 : ℝ) ^ 2 * (30.618e9 : ℝ) ^ 2 *
              (2 * kB * Ta + ħ * (2 * Real.pi * 30.618e9))) := by ring
      _ < ((q * a₀) ^ 2 * (2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
            ((736 : ℝ) ^ 2 * (30.618e9 : ℝ) ^ 2 * (2 * kB * Ta + ħ * (2 * 4 * 30.618e9))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) (by norm_num)) hqa_pos
  have h0_lb :
      ((q * a₀) ^ 2 * (2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
          ((2013 : ℝ) ^ 2 * (14.791e9 : ℝ) ^ 2 * (2 * kB * Ta - ħ * (2 * 4 * 14.791e9))) <
        (2013 * q * a₀) ^ 2 *
          extrinsicFieldSpectralDensity ħ (2 * Real.pi * 14.791e9) ε₀ c kB Ta :=
    calc ((q * a₀) ^ 2 * (2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
            ((2013 : ℝ) ^ 2 * (14.791e9 : ℝ) ^ 2 * (2 * kB * Ta - ħ * (2 * 4 * 14.791e9)))
        < ((q * a₀) ^ 2 * (2 * Real.pi) ^ 2 / (Real.pi * ε₀ * c ^ 3)) *
            ((2013 : ℝ) ^ 2 * (14.791e9 : ℝ) ^ 2 *
              (2 * kB * Ta - ħ * (2 * Real.pi * 14.791e9))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) (by norm_num)) hqa_pos
      _ = (2013 * q * a₀) ^ 2 * ((2 * Real.pi * 14.791e9) ^ 2 *
            (2 * kB * Ta - ħ * (2 * Real.pi * 14.791e9)) / (Real.pi * ε₀ * c ^ 3)) := by ring
      _ < (2013 * q * a₀) ^ 2 *
            extrinsicFieldSpectralDensity ħ (2 * Real.pi * 14.791e9) ε₀ c kB Ta :=
          mul_lt_mul_of_pos_left h0_lo (by positivity)
  have hmid_rat :
      10 * ((736 : ℝ) ^ 2 * (30.618e9 : ℝ) ^ 2 * (2 * kB * Ta + ħ * (2 * 4 * 30.618e9))) <
        7 * ((2013 : ℝ) ^ 2 * (14.791e9 : ℝ) ^ 2 * (2 * kB * Ta - ħ * (2 * 4 * 14.791e9))) := by
    dsimp only [kB, Ta, ħ]; norm_num
  have hrat_lt : 10 * ((736 * q * a₀) ^ 2 *
        extrinsicFieldSpectralDensity ħ (2 * Real.pi * 30.618e9) ε₀ c kB Ta) <
      7 * ((2013 * q * a₀) ^ 2 *
        extrinsicFieldSpectralDensity ħ (2 * Real.pi * 14.791e9) ε₀ c kB Ta) := by
    have h1_scaled := mul_lt_mul_of_pos_left h1_ub (by norm_num : (0 : ℝ) < 10)
    have h0_scaled := mul_lt_mul_of_pos_left h0_lb (by norm_num : (0 : ℝ) < 7)
    have hmid_scaled := mul_lt_mul_of_pos_left hmid_rat hqa_pos
    linarith
  have hprod_pos : 0 < (2013 * q * a₀) ^ 2 *
      extrinsicFieldSpectralDensity ħ (2 * Real.pi * 14.791e9) ε₀ c kB Ta := by
    have hsn0 := extrinsicFieldSpectralDensity_pos hħ hω0 hε₀ hc hkB hTa
    positivity
  have hprod_lt : (736 * q * a₀) ^ 2 *
        extrinsicFieldSpectralDensity ħ (2 * Real.pi * 30.618e9) ε₀ c kB Ta <
      (2013 * q * a₀) ^ 2 *
        extrinsicFieldSpectralDensity ħ (2 * Real.pi * 14.791e9) ε₀ c kB Ta := by
    linarith
  exact ⟨hħ, hε₀, hc, hkB, hTa, hω0, hω1, hsn_lt, hprod_lt, hrat_lt⟩

private lemma cesium_eps1_lt_and_sn1_lt
    {q a₀ ħ ε₀ c kB Ta L N₀ lamP kp Pin η Ωp Ωc γ₂ μg0g1 χ₀ Γ Iin Ir ρg Sn1 : ℝ}
    (hq_eq : q = 1.602e-19) (ha₀_eq : a₀ = 52.9e-12) (hħ_eq : ħ = 1.054571817e-34)
    (hε₀_eq : ε₀ = 8.8541878128e-12) (hc_eq : c = 3e8) (hkB_eq : kB = 1.380649e-23)
    (hTa_eq : Ta = 300) (hL_eq : L = 0.05) (hN₀_eq : N₀ = 5e14) (hlamP_eq : lamP = 852e-9)
    (hkp_eq : kp = 2 * Real.pi / lamP) (hPin_eq : Pin = 100e-6) (hη_eq : η = 0.8)
    (hΩp_eq : Ωp = 2 * Real.pi * 6e6) (hΩc_eq : Ωc = 2 * Real.pi * 10e6)
    (hγ₂_eq : γ₂ = 2 * Real.pi * 5e6) (hμg_eq : μg0g1 = 2.586 * q * a₀)
    (hχ₀_def : χ₀ = chi0 (rho0 Ωp γ₂) (absorptionCoeff N₀ μg0g1 kp L ε₀ ħ Ωp))
    (hΓ_def : Γ = saturationGamma Ωp Ωc γ₂)
    (hIin_def : Iin = equivInputPhotocurrent q η Pin ħ (2 * Real.pi * c / lamP))
    (hIr_def : Ir = optimalDcBias Iin χ₀ Γ)
    (hρg_def : ρg = optimalGlobalGain Iin χ₀ Γ ħ)
    (hSn1_def : Sn1 = extrinsicFieldSpectralDensity ħ (2 * Real.pi * 30.618e9) ε₀ c kB Ta) :
    commEpsilon q Ir (736 * q * a₀) ρg Sn1 < 1 / 20 ∧
      Sn1 < (2 * (3.15 : ℝ) * 30.618e9) ^ 2 * (2 * kB * Ta + ħ * (2 * (3.15 : ℝ) * 30.618e9)) /
        ((3.14 : ℝ) * ε₀ * c ^ 3) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hq : 0 < q := by rw [hq_eq]; norm_num
  have ha₀ : 0 < a₀ := by rw [ha₀_eq]; norm_num
  have hħ : 0 < ħ := by rw [hħ_eq]; norm_num
  have hε₀ : 0 < ε₀ := by rw [hε₀_eq]; norm_num
  have hc : 0 < c := by rw [hc_eq]; norm_num
  have hkB : 0 < kB := by rw [hkB_eq]; norm_num
  have hTa : 0 < Ta := by rw [hTa_eq]; norm_num
  have hlamP : 0 < lamP := by rw [hlamP_eq]; norm_num
  have hPin : 0 < Pin := by rw [hPin_eq]; norm_num
  have hη : 0 < η := by rw [hη_eq]; norm_num
  have hΩp : 0 < Ωp := by rw [hΩp_eq]; positivity
  have hγ₂ : 0 < γ₂ := by rw [hγ₂_eq]; positivity
  have hχ₀_eq : χ₀ =
      (30 / 97 : ℝ) * (2 * N₀ * μg0g1 ^ 2 * L / (ε₀ * ħ * lamP * 6e6)) := by
    rw [hχ₀_def, hΩp_eq, hγ₂_eq, hkp_eq, chi0_def, rho0_def, absorptionCoeff_def]
    field_simp [hpi_ne, hε₀.ne', hħ.ne', hlamP.ne']
    ring
  have hχ₀_lo : (1.5 : ℝ) < χ₀ := by
    rw [hχ₀_eq, hN₀_eq, hμg_eq, hq_eq, ha₀_eq, hL_eq, hε₀_eq, hħ_eq, hlamP_eq]; norm_num
  have hχ₀_hi : χ₀ < (1.6 : ℝ) := by
    rw [hχ₀_eq, hN₀_eq, hμg_eq, hq_eq, ha₀_eq, hL_eq, hε₀_eq, hħ_eq, hlamP_eq]; norm_num
  have hχ₀ : 0 < χ₀ := by linarith only [hχ₀_lo]
  have hΓ : 0 < Γ := by rw [hΓ_def]; exact saturationGamma_pos hΩp hγ₂
  have hΓ2_eq : Γ ^ 2 = (2 * Real.pi) ^ 2 * (9792e12 / 97 : ℝ) := by
    rw [hΓ_def, saturationGamma_sq hΩp hγ₂, hΩp_eq, hΩc_eq, hγ₂_eq]
    field_simp [hpi_ne]
    ring
  have hΓ2_pos : 0 < Γ ^ 2 := pow_pos hΓ 2
  have hΓ2_hi : Γ ^ 2 < (2 * (3.15 : ℝ)) ^ 2 * (9792e12 / 97 : ℝ) := by
    rw [hΓ2_eq]
    have hsq : (2 * Real.pi) ^ 2 < (2 * (3.15 : ℝ)) ^ 2 := by nlinarith only [hpi_hi, Real.pi_pos]
    nlinarith only [hsq]
  let s : ℝ := Real.sqrt (χ₀ ^ 2 + 4 * χ₀ + 16)
  have hs_lo : (4.92 : ℝ) < s := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith only [hχ₀_lo]
  have hs_hi : s < (5 : ℝ) := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    nlinarith only [hχ₀, hχ₀_hi]
  let xstar : ℝ := optimalSensitivityX χ₀
  have hxstar_eq : xstar = (χ₀ + 4 - s) / (2 * χ₀) := optimalSensitivityX_def χ₀
  have hxstar_lo : (0.156 : ℝ) < xstar := by
    rw [hxstar_eq, lt_div_iff₀ (mul_pos two_pos hχ₀)]
    linarith only [hχ₀_lo, hs_hi]
  have hxstar_hi : xstar < (0.23 : ℝ) := by
    rw [hxstar_eq, div_lt_iff₀ (mul_pos two_pos hχ₀)]
    linarith only [hχ₀_hi, hs_lo]
  have hxstar_mem := optimalSensitivityX_mem_Ioo hχ₀
  let u : ℝ := xstar / (1 - xstar)
  have hu_lo : (0.18 : ℝ) < u := by
    have h1x : 0 < 1 - xstar := sub_pos.mpr hxstar_mem.2
    rw [show u = xstar / (1 - xstar) from rfl, lt_div_iff₀ h1x]
    linarith only [hxstar_lo]
  have hu_hi : u < (0.30 : ℝ) := by
    have h1x : 0 < 1 - xstar := sub_pos.mpr hxstar_mem.2
    rw [show u = xstar / (1 - xstar) from rfl, div_lt_iff₀ h1x]
    linarith only [hxstar_hi]
  let Astar : ℝ := optimalRabiSumSquare χ₀ Γ
  have hA_eq : Astar = u * Γ ^ 2 := by
    dsimp only [Astar, u, xstar]
    rw [optimalRabiSumSquare_eq_sumSquareOfX hχ₀ Γ, sumSquareOfX_def]
  have hexp_lo : (0.632 : ℝ) < Real.exp (-(χ₀ * Astar / (Astar + Γ ^ 2))) := by
    have hfrac : Astar / (Astar + Γ ^ 2) = xstar := by
      dsimp only [Astar, xstar]
      rw [optimalRabiSumSquare_eq_sumSquareOfX hχ₀ Γ, ← xOfSumSquare_def,
        xOfSumSquare_sumSquareOfX hΓ hxstar_mem.2]
    rw [show -(χ₀ * Astar / (Astar + Γ ^ 2)) = -(χ₀ * (Astar / (Astar + Γ ^ 2))) by ring, hfrac]
    have hexp := Real.add_one_lt_exp (neg_ne_zero.mpr (mul_pos hχ₀ hxstar_mem.1).ne')
    have hmul : χ₀ * xstar < (1.6 : ℝ) * (0.23 : ℝ) := by
      nlinarith only [hχ₀_hi, hxstar_hi, hχ₀, hxstar_mem.1]
    linarith only [hexp, hmul]
  have hIin_pos : 0 < Iin := by
    rw [hIin_def]
    exact equivInputPhotocurrent_pos hq hη hPin hħ (by positivity)
  have hIin_lo : q * η * Pin / (ħ * (2 * (3.15 : ℝ) * c / lamP)) < Iin := by
    rw [hIin_def, equivInputPhotocurrent_def]
    refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
    have h1 : 2 * Real.pi * c / lamP < 2 * (3.15 : ℝ) * c / lamP :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith only [hpi_hi]) hc) hlamP
    exact mul_lt_mul_of_pos_left h1 hħ
  have hIr_lo : (0.632 : ℝ) * (q * η * Pin / (ħ * (2 * (3.15 : ℝ) * c / lamP))) < Ir := by
    rw [hIr_def, optimalDcBias_def, dcBiasFromSumSquare_def]
    calc (0.632 : ℝ) * (q * η * Pin / (ħ * (2 * (3.15 : ℝ) * c / lamP)))
        < (0.632 : ℝ) * Iin := mul_lt_mul_of_pos_left hIin_lo (by norm_num)
      _ < Real.exp (-(χ₀ * Astar / (Astar + Γ ^ 2))) * Iin :=
          mul_lt_mul_of_pos_right hexp_lo hIin_pos
      _ = Iin * Real.exp (-(χ₀ * Astar / (Astar + Γ ^ 2))) := by ring
  have hIr_pos : 0 < Ir := by rw [hIr_def]; exact optimalDcBias_pos hIin_pos χ₀ Γ
  have hω1 : 0 < 2 * Real.pi * 30.618e9 := by positivity
  obtain ⟨hSn1_lo_raw, hSn1_hi_raw⟩ := extrinsicFieldSpectralDensity_bounds hħ hω1 hε₀ hc hkB hTa
  have hSn1_lo :
      (2 * (3.14 : ℝ) * 30.618e9) ^ 2 * (2 * kB * Ta - ħ * (2 * (3.15 : ℝ) * 30.618e9)) /
          ((3.15 : ℝ) * ε₀ * c ^ 3) <
        Sn1 := by
    have hnum_pos : 0 < 2 * kB * Ta - ħ * (2 * (3.15 : ℝ) * 30.618e9) := by
      rw [hkB_eq, hTa_eq, hħ_eq]; norm_num
    have h1 : (2 * (3.14 : ℝ) * 30.618e9) ^ 2 * (2 * kB * Ta - ħ * (2 * (3.15 : ℝ) * 30.618e9)) <
        (2 * Real.pi * 30.618e9) ^ 2 * (2 * kB * Ta - ħ * (2 * Real.pi * 30.618e9)) := by
      have hsq : (2 * (3.14 : ℝ) * 30.618e9) ^ 2 < (2 * Real.pi * 30.618e9) ^ 2 := by
        nlinarith only [hpi_lo]
      have hfac : 2 * kB * Ta - ħ * (2 * (3.15 : ℝ) * 30.618e9) <
          2 * kB * Ta - ħ * (2 * Real.pi * 30.618e9) := by
        nlinarith only [hpi_hi, hħ]
      exact mul_lt_mul'' hsq hfac (by positivity) hnum_pos.le
    have h2 :
        (2 * (3.14 : ℝ) * 30.618e9) ^ 2 * (2 * kB * Ta - ħ * (2 * (3.15 : ℝ) * 30.618e9)) /
            ((3.15 : ℝ) * ε₀ * c ^ 3) <
          (2 * Real.pi * 30.618e9) ^ 2 * (2 * kB * Ta - ħ * (2 * Real.pi * 30.618e9)) /
            (Real.pi * ε₀ * c ^ 3) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hden_le : Real.pi * ε₀ * c ^ 3 < (3.15 : ℝ) * ε₀ * c ^ 3 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hpi_hi hε₀) (pow_pos hc 3)
      exact mul_lt_mul'' h1 hden_le (by positivity) (by positivity)
    rw [hSn1_def]
    exact h2.trans hSn1_lo_raw
  have hSn1_hi :
      Sn1 <
        (2 * (3.15 : ℝ) * 30.618e9) ^ 2 * (2 * kB * Ta + ħ * (2 * (3.15 : ℝ) * 30.618e9)) /
          ((3.14 : ℝ) * ε₀ * c ^ 3) := by
    have hnum_pos : 0 < 2 * kB * Ta + ħ * (2 * Real.pi * 30.618e9) := by positivity
    have h1 : (2 * Real.pi * 30.618e9) ^ 2 * (2 * kB * Ta + ħ * (2 * Real.pi * 30.618e9)) <
        (2 * (3.15 : ℝ) * 30.618e9) ^ 2 * (2 * kB * Ta + ħ * (2 * (3.15 : ℝ) * 30.618e9)) := by
      have hsq : (2 * Real.pi * 30.618e9) ^ 2 < (2 * (3.15 : ℝ) * 30.618e9) ^ 2 := by
        nlinarith only [hpi_hi, Real.pi_pos]
      have hfac : 2 * kB * Ta + ħ * (2 * Real.pi * 30.618e9) <
          2 * kB * Ta + ħ * (2 * (3.15 : ℝ) * 30.618e9) := by
        nlinarith only [hpi_hi, hħ]
      exact mul_lt_mul'' hsq hfac (by positivity) hnum_pos.le
    have h2 :
        (2 * Real.pi * 30.618e9) ^ 2 * (2 * kB * Ta + ħ * (2 * Real.pi * 30.618e9)) /
            (Real.pi * ε₀ * c ^ 3) <
          (2 * (3.15 : ℝ) * 30.618e9) ^ 2 * (2 * kB * Ta + ħ * (2 * (3.15 : ℝ) * 30.618e9)) /
            ((3.14 : ℝ) * ε₀ * c ^ 3) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hden_lt : (3.14 : ℝ) * ε₀ * c ^ 3 < Real.pi * ε₀ * c ^ 3 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hpi_lo hε₀) (pow_pos hc 3)
      exact mul_lt_mul'' h1 hden_lt (by positivity) (by positivity)
    rw [hSn1_def]
    exact hSn1_hi_raw.trans h2
  have hSn1_pos : 0 < Sn1 := by
    rw [hSn1_def]
    exact extrinsicFieldSpectralDensity_pos hħ hω1 hε₀ hc hkB hTa
  let μ1 : ℝ := 736 * q * a₀
  have hμ1_pos : 0 < μ1 := by positivity
  have heps1_eq : commEpsilon q Ir μ1 ρg Sn1 =
      q * ħ ^ 2 * ((u + 1) ^ 4 / u * Γ ^ 2) / (4 * χ₀ ^ 2 * Ir * μ1 ^ 2 * Sn1) := by
    rw [commEpsilon_def]
    have hρg_eq : ρg = (2 * χ₀ * Γ ^ 2 / ħ) * Ir * (Real.sqrt Astar / (Astar + Γ ^ 2) ^ 2) := by
      rw [hρg_def, optimalGlobalGain_def, globalGain_def, hIr_def, optimalDcBias_def]
    rw [hρg_eq, hA_eq]
    have hsqrt_sq : Real.sqrt (u * Γ ^ 2) ^ 2 = u * Γ ^ 2 := Real.sq_sqrt (by positivity)
    have hpow4 : ((u * Γ ^ 2 + Γ ^ 2) ^ 2) ^ 2 = (u + 1) ^ 4 * (Γ ^ 2) ^ 4 := by ring
    simp only [mul_pow, div_pow, hsqrt_sq, hpow4]
    have hu1 : u + 1 ≠ 0 := by linarith only [hu_lo]
    field_simp [hχ₀.ne', hΓ2_pos.ne', hħ.ne', hIr_pos.ne', hq.ne', ha₀.ne', hSn1_pos.ne',
      hu_lo.ne', hu1]
    ring
  have hnum_ub : q * ħ ^ 2 * ((u + 1) ^ 4 / u * Γ ^ 2) <
      q * ħ ^ 2 * (((1.3 : ℝ) ^ 4 / (0.18 : ℝ)) * ((2 * (3.15 : ℝ)) ^ 2 * (9792e12 / 97 : ℝ))) := by
    have hu4 : (u + 1) ^ 4 / u < (1.3 : ℝ) ^ 4 / (0.18 : ℝ) := by
      have hnum : (u + 1) ^ 4 < (1.3 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ (by linarith only [hu_hi]) (by linarith only [hu_lo]) (by norm_num)
      rw [div_lt_div_iff₀ (by linarith only [hu_lo]) (by norm_num)]
      exact mul_lt_mul'' hnum hu_lo (by positivity) (by norm_num)
    have hprod : (u + 1) ^ 4 / u * Γ ^ 2 <
        ((1.3 : ℝ) ^ 4 / (0.18 : ℝ)) * ((2 * (3.15 : ℝ)) ^ 2 * (9792e12 / 97 : ℝ)) :=
      mul_lt_mul'' hu4 hΓ2_hi (by positivity) hΓ2_pos.le
    exact mul_lt_mul_of_pos_left hprod (by positivity)
  let Ir_lo : ℝ := (0.632 : ℝ) * (q * η * Pin / (ħ * (2 * (3.15 : ℝ) * c / lamP)))
  let Sn1_lo_val : ℝ :=
    (2 * (3.14 : ℝ) * 30.618e9) ^ 2 * (2 * kB * Ta - ħ * (2 * (3.15 : ℝ) * 30.618e9)) /
      ((3.15 : ℝ) * ε₀ * c ^ 3)
  have hIr_lo_pos : 0 < Ir_lo := by dsimp only [Ir_lo]; positivity
  have hSn1_lo_pos : 0 < Sn1_lo_val := by
    dsimp only [Sn1_lo_val]; rw [hkB_eq, hTa_eq, hħ_eq, hε₀_eq, hc_eq]; norm_num
  have hden_lb : 4 * (1.5 : ℝ) ^ 2 * Ir_lo * μ1 ^ 2 * Sn1_lo_val <
      4 * χ₀ ^ 2 * Ir * μ1 ^ 2 * Sn1 := by
    have h1 : 4 * (1.5 : ℝ) ^ 2 * Ir_lo < 4 * χ₀ ^ 2 * Ir := by
      have hχ2 : (1.5 : ℝ) ^ 2 < χ₀ ^ 2 := by nlinarith only [hχ₀_lo]
      exact mul_lt_mul'' (by linarith only [hχ2]) hIr_lo (by norm_num) hIr_lo_pos.le
    have h2 : 4 * (1.5 : ℝ) ^ 2 * Ir_lo * μ1 ^ 2 < 4 * χ₀ ^ 2 * Ir * μ1 ^ 2 :=
      mul_lt_mul_of_pos_right h1 (sq_pos_of_ne_zero hμ1_pos.ne')
    exact mul_lt_mul'' h2 hSn1_lo (by positivity) hSn1_lo_pos.le
  have hrat_bound :
      q * ħ ^ 2 * (((1.3 : ℝ) ^ 4 / (0.18 : ℝ)) * ((2 * (3.15 : ℝ)) ^ 2 * (9792e12 / 97 : ℝ))) /
          (4 * (1.5 : ℝ) ^ 2 * Ir_lo * μ1 ^ 2 * Sn1_lo_val) < 1 / 20 := by
    dsimp only [Ir_lo, Sn1_lo_val, μ1]
    rw [hq_eq, ha₀_eq, hħ_eq, hε₀_eq, hc_eq, hkB_eq, hTa_eq, hlamP_eq, hPin_eq, hη_eq]
    norm_num
  have heps1_lt : commEpsilon q Ir μ1 ρg Sn1 < 1 / 20 := by
    rw [heps1_eq]
    have hdiv :
        q * ħ ^ 2 * ((u + 1) ^ 4 / u * Γ ^ 2) / (4 * χ₀ ^ 2 * Ir * μ1 ^ 2 * Sn1) <
          q * ħ ^ 2 *
              (((1.3 : ℝ) ^ 4 / (0.18 : ℝ)) * ((2 * (3.15 : ℝ)) ^ 2 * (9792e12 / 97 : ℝ))) /
            (4 * (1.5 : ℝ) ^ 2 * Ir_lo * μ1 ^ 2 * Sn1_lo_val) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact mul_lt_mul'' hnum_ub hden_lb (by positivity) (by positivity)
    exact hdiv.trans hrat_bound
  exact ⟨heps1_lt, hSn1_hi⟩

/-- Section VI-B/C Cesium `N = 2` dual-band communication benchmark (`14.791 GHz`,
`μ₀ = 2013 * q * a₀`, and `30.618 GHz`, `μ₁ = 736 * q * a₀`, Table I; equal bandwidths `50 kHz`,
`Ta = 300 K`, equal `‖h₀‖ = ‖h₁‖`): `0 < Sn 0 < Sn 1`, `β 1 < β 0`, `ε 0 < ε 1`,
`4 * ε 0 * ε 1 < 1`, and whenever the midpoint marginal utility satisfies
`rationalLogDeriv (γ 0) (β 0) (ε 0) (1 / 2) < rationalLogDeriv (γ 1) (β 1) (ε 1) (1 / 2)` (in
particular whenever `5 ≤ β 1`, as holds in Section VI-C's `0 dBm`, `50–1000 m` LoS regime),
Theorem 3 assigns strictly greater attention `α⋆ 0 < α⋆ 1` to the weaker band. -/
theorem cesiumDualBand_comm_benchmark {h₀ h₁ : ℂ} (hh₀ : h₀ ≠ 0) (hh_norm : ‖h₀‖ = ‖h₁‖) :
    let q : ℝ := 1.602e-19
    let a₀ : ℝ := 52.9e-12
    let ħ : ℝ := 1.054571817e-34
    let ε₀ : ℝ := 8.8541878128e-12
    let c : ℝ := 3e8
    let kB : ℝ := 1.380649e-23
    let Ta : ℝ := 300
    let L : ℝ := 0.05
    let N₀ : ℝ := 5e14
    let lamP : ℝ := 852e-9
    let kp : ℝ := 2 * Real.pi / lamP
    let Pin : ℝ := 100e-6
    let η : ℝ := 0.8
    let Ωp : ℝ := 2 * Real.pi * 6e6
    let Ωc : ℝ := 2 * Real.pi * 10e6
    let γ₂ : ℝ := 2 * Real.pi * 5e6
    let μg0g1 : ℝ := 2.586 * q * a₀
    let χ₀ : ℝ := chi0 (rho0 Ωp γ₂) (absorptionCoeff N₀ μg0g1 kp L ε₀ ħ Ωp)
    let Γ : ℝ := saturationGamma Ωp Ωc γ₂
    let ω : Fin 2 → ℝ := ![2 * Real.pi * 14.791e9, 2 * Real.pi * 30.618e9]
    let μ : Fin 2 → ℝ := ![2013 * q * a₀, 736 * q * a₀]
    let Bvec : Fin 2 → ℝ := ![50e3, 50e3]
    let Sn : Fin 2 → ℝ := fun n ↦ extrinsicFieldSpectralDensity ħ (ω n) ε₀ c kB Ta
    let Iin : ℝ := equivInputPhotocurrent q η Pin ħ (2 * Real.pi * c / lamP)
    let Ir : ℝ := optimalDcBias Iin χ₀ Γ
    let ρg : ℝ := optimalGlobalGain Iin χ₀ Γ ħ
    let γ : Fin 2 → ℝ := bandwidthShare Bvec
    let β : Fin 2 → ℝ := ![commBeta h₀ (Bvec 0) (Sn 0), commBeta h₁ (Bvec 1) (Sn 1)]
    let ε : Fin 2 → ℝ := ![commEpsilon q Ir (μ 0) ρg (Sn 0), commEpsilon q Ir (μ 1) ρg (Sn 1)]
    0 < Sn 0 ∧ 0 < Sn 1 ∧ Sn 0 < Sn 1 ∧ γ 0 = 1 / 2 ∧ γ 1 = 1 / 2 ∧ β 1 < β 0 ∧ ε 0 < ε 1 ∧
      4 * ε 0 * ε 1 < 1 ∧
      ∃ νStar : ℝ, 0 < νStar ∧
        optimalCommRabiAttention γ β ε νStar ∈ Optimization.simplexBudgetSet Finset.univ 1 ∧
        IsMaxOn (spectralEfficiency γ β ε) (Optimization.simplexBudgetSet Finset.univ 1)
          (optimalCommRabiAttention γ β ε νStar) ∧
        (Optimization.rationalLogDeriv (γ 0) (β 0) (ε 0) (1 / 2) <
            Optimization.rationalLogDeriv (γ 1) (β 1) (ε 1) (1 / 2) →
          optimalCommRabiAttention γ β ε νStar 0 < optimalCommRabiAttention γ β ε νStar 1) ∧
        (5 ≤ β 1 →
          optimalCommRabiAttention γ β ε νStar 0 < optimalCommRabiAttention γ β ε νStar 1) := by
  intro q a₀ ħ ε₀ c kB Ta L N₀ lamP kp Pin η Ωp Ωc γ₂ μg0g1 χ₀ Γ ω μ Bvec Sn Iin Ir ρg γ β ε
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 < q := by dsimp only [q]; norm_num
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; norm_num
  obtain ⟨hħ, hε₀, hc, hkB, hTa, hω0, hω1, hSn_lt_raw, hprod_lt_raw, hrat_raw⟩ :=
    cesium_spectral_summary hq ha₀
  obtain ⟨heps1_lt_raw, _⟩ :=
    cesium_eps1_lt_and_sn1_lt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl
  have hL : 0 < L := by dsimp only [L]; norm_num
  have hN₀ : 0 < N₀ := by dsimp only [N₀]; norm_num
  have hlamP : 0 < lamP := by dsimp only [lamP]; norm_num
  have hkp : 0 < kp := div_pos (mul_pos zero_lt_two hpi) hlamP
  have hPin : 0 < Pin := by dsimp only [Pin]; norm_num
  have hη : 0 < η := by dsimp only [η]; norm_num
  have hΩp : 0 < Ωp := by dsimp only [Ωp]; positivity
  have hγ₂ : 0 < γ₂ := by dsimp only [γ₂]; positivity
  have hμg : μg0g1 ≠ 0 := by dsimp only [μg0g1, q, a₀]; norm_num
  have hχ₀ : 0 < χ₀ := chi0_pos (rho0_pos hΩp hγ₂)
    (absorptionCoeff_pos hN₀ hμg hkp hL hε₀ hħ hΩp)
  have hΓ : 0 < Γ := saturationGamma_pos hΩp hγ₂
  have hωp : 0 < 2 * Real.pi * c / lamP := by positivity
  have hIin : 0 < Iin := equivInputPhotocurrent_pos hq hη hPin hħ hωp
  have hIr : 0 < Ir := optimalDcBias_pos hIin χ₀ Γ
  have hρg : 0 < ρg := optimalGlobalGain_pos hIin hχ₀ hΓ hħ
  have hSn0 : 0 < Sn 0 := extrinsicFieldSpectralDensity_pos hħ hω0 hε₀ hc hkB hTa
  have hSn1 : 0 < Sn 1 := extrinsicFieldSpectralDensity_pos hħ hω1 hε₀ hc hkB hTa
  have hSn_lt : Sn 0 < Sn 1 := by
    simp only [Sn, ω, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hSn_lt_raw
  have hsumB : ∑ m : Fin 2, Bvec m = 2 * 50e3 := by
    rw [Fin.sum_univ_two]; simp only [Bvec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hγ0 : γ 0 = 1 / 2 := by
    dsimp only [γ]; rw [bandwidthShare_apply, hsumB]
    simp only [Bvec, Matrix.cons_val_zero]; norm_num
  have hγ1 : γ 1 = 1 / 2 := by
    dsimp only [γ]; rw [bandwidthShare_apply, hsumB]
    simp only [Bvec, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have hh₁ : h₁ ≠ 0 := norm_pos_iff.mp (hh_norm ▸ norm_pos_iff.mpr hh₀)
  have hB0 : 0 < Bvec 0 := by simp only [Bvec, Matrix.cons_val_zero]; norm_num
  have hB1 : 0 < Bvec 1 := by simp only [Bvec, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have hβ0_pos : 0 < β 0 := by
    simp only [β, Matrix.cons_val_zero]; exact commBeta_pos hh₀ hB0 hSn0
  have hβ1_pos : 0 < β 1 := by
    simp only [β, Matrix.cons_val_one, Matrix.cons_val_zero]; exact commBeta_pos hh₁ hB1 hSn1
  have hβ_lt : β 1 < β 0 := by
    simp only [β, Bvec, Matrix.cons_val_zero, Matrix.cons_val_one, commBeta_def, hh_norm]
    exact div_lt_div_of_pos_left (pow_pos (norm_pos_iff.mpr hh₁) 2)
      (mul_pos (by norm_num) hSn0) (mul_lt_mul_of_pos_left hSn_lt (by norm_num))
  have hμ0_pos : 0 < μ 0 := by simp only [μ, Matrix.cons_val_zero]; positivity
  have hμ1_pos : 0 < μ 1 := by simp only [μ, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
  have hε0_pos : 0 < ε 0 := by
    simp only [ε, Matrix.cons_val_zero]; exact commEpsilon_pos hq hIr hμ0_pos.ne' hρg.ne' hSn0
  have hε1_pos : 0 < ε 1 := by
    simp only [ε, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact commEpsilon_pos hq hIr hμ1_pos.ne' hρg.ne' hSn1
  have hprod_lt : μ 1 ^ 2 * Sn 1 < μ 0 ^ 2 * Sn 0 := by
    simp only [μ, Sn, ω, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hprod_lt_raw
  have hε_lt : ε 0 < ε 1 := by
    simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one, commEpsilon_def]
    rw [show μ 0 ^ 2 * ρg ^ 2 * Sn 0 = (μ 0 ^ 2 * Sn 0) * ρg ^ 2 by ring,
      show μ 1 ^ 2 * ρg ^ 2 * Sn 1 = (μ 1 ^ 2 * Sn 1) * ρg ^ 2 by ring]
    exact div_lt_div_of_pos_left (mul_pos hq hIr)
      (mul_pos (mul_pos (pow_pos hμ1_pos 2) hSn1) (sq_pos_of_ne_zero hρg.ne'))
      (mul_lt_mul_of_pos_right hprod_lt (sq_pos_of_ne_zero hρg.ne'))
  have heps1_lt : ε 1 < 1 / 20 := by
    simp only [ε, Matrix.cons_val_one, Matrix.cons_val_zero, μ, Sn, ω]
    exact heps1_lt_raw
  have heps_prod : 4 * ε 0 * ε 1 < 1 := by nlinarith
  have hrat_eps : 10 * ε 0 < 7 * ε 1 := by
    simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one, commEpsilon_def]
    have hfac : 0 < q * Ir / ρg ^ 2 := by positivity
    have h10 : 10 * (q * Ir / (μ 0 ^ 2 * ρg ^ 2 * Sn 0)) =
        (q * Ir / ρg ^ 2) * (10 / (μ 0 ^ 2 * Sn 0)) := by ring
    have h7 : 7 * (q * Ir / (μ 1 ^ 2 * ρg ^ 2 * Sn 1)) =
        (q * Ir / ρg ^ 2) * (7 / (μ 1 ^ 2 * Sn 1)) := by ring
    rw [h10, h7]
    refine mul_lt_mul_of_pos_left ?_ hfac
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    simpa [μ, Sn, ω, Matrix.cons_val_zero, Matrix.cons_val_one] using hrat_raw
  have hγ_pos : ∀ n : Fin 2, 0 < γ n := fun n ↦ by
    fin_cases n; · exact hγ0 ▸ by norm_num
    · exact hγ1 ▸ by norm_num
  have hβ_pos : ∀ n : Fin 2, 0 < β n := fun n ↦ by fin_cases n <;> [exact hβ0_pos; exact hβ1_pos]
  have hε_pos : ∀ n : Fin 2, 0 < ε n := fun n ↦ by fin_cases n <;> [exact hε0_pos; exact hε1_pos]
  obtain ⟨νStar, hν_pos, _, hmem, hmax, _⟩ :=
    theorem3_optimalCommRabiAttention (by norm_num) hγ_pos hβ_pos hε_pos
  refine ⟨hSn0, hSn1, hSn_lt, hγ0, hγ1, hβ_lt, hε_lt, heps_prod, νStar, hν_pos, hmem, hmax,
    fun hderiv ↦ twoBand_comm_alpha_lt_of_deriv_lt (hγ_pos 0) (hγ_pos 1)
      hβ0_pos hβ1_pos hε0_pos hε1_pos hν_pos hmem hderiv,
    fun h5 ↦ twoBand_comm_alpha_lt_of_deriv_lt (hγ_pos 0) (hγ_pos 1)
      hβ0_pos hβ1_pos hε0_pos hε1_pos hν_pos hmem
      (cesium_deriv_lt_of_five_le_beta1 hγ0 hγ1 hβ0_pos h5 hε0_pos hε1_pos heps1_lt hrat_eps)⟩

/-- Unconditional Section VI-C line-of-sight witness (`Z₀ = 376.73`, `P_s = 1 mW` = `0 dBm`,
`r = 500 m`) verifying non-vacuity of `5 ≤ β 1`, the midpoint marginal-utility inequality, and
strictly greater optimal attention `α⋆ 0 < α⋆ 1` on the weaker high-frequency band. -/
theorem cesiumDualBand_comm_benchmark_los :
    let q : ℝ := 1.602e-19
    let a₀ : ℝ := 52.9e-12
    let ħ : ℝ := 1.054571817e-34
    let ε₀ : ℝ := 8.8541878128e-12
    let c : ℝ := 3e8
    let kB : ℝ := 1.380649e-23
    let Ta : ℝ := 300
    let L : ℝ := 0.05
    let N₀ : ℝ := 5e14
    let lamP : ℝ := 852e-9
    let kp : ℝ := 2 * Real.pi / lamP
    let Pin : ℝ := 100e-6
    let η : ℝ := 0.8
    let Ωp : ℝ := 2 * Real.pi * 6e6
    let Ωc : ℝ := 2 * Real.pi * 10e6
    let γ₂ : ℝ := 2 * Real.pi * 5e6
    let μg0g1 : ℝ := 2.586 * q * a₀
    let χ₀ : ℝ := chi0 (rho0 Ωp γ₂) (absorptionCoeff N₀ μg0g1 kp L ε₀ ħ Ωp)
    let Γ : ℝ := saturationGamma Ωp Ωc γ₂
    let ω : Fin 2 → ℝ := ![2 * Real.pi * 14.791e9, 2 * Real.pi * 30.618e9]
    let μ : Fin 2 → ℝ := ![2013 * q * a₀, 736 * q * a₀]
    let Bvec : Fin 2 → ℝ := ![50e3, 50e3]
    let Z₀ : ℝ := 376.73
    let Ps : ℝ := 1e-3
    let r : ℝ := 500
    let h₀ : ℂ := losChannelCoeff Z₀ Ps r (ω 0) (2 * Real.pi * 100e3) 0
    let h₁ : ℂ := losChannelCoeff Z₀ Ps r (ω 1) (2 * Real.pi * 200e3) 0
    let Sn : Fin 2 → ℝ := fun n ↦ extrinsicFieldSpectralDensity ħ (ω n) ε₀ c kB Ta
    let Iin : ℝ := equivInputPhotocurrent q η Pin ħ (2 * Real.pi * c / lamP)
    let Ir : ℝ := optimalDcBias Iin χ₀ Γ
    let ρg : ℝ := optimalGlobalGain Iin χ₀ Γ ħ
    let γ : Fin 2 → ℝ := bandwidthShare Bvec
    let β : Fin 2 → ℝ := ![commBeta h₀ (Bvec 0) (Sn 0), commBeta h₁ (Bvec 1) (Sn 1)]
    let ε : Fin 2 → ℝ := ![commEpsilon q Ir (μ 0) ρg (Sn 0), commEpsilon q Ir (μ 1) ρg (Sn 1)]
    h₀ ≠ 0 ∧ ‖h₀‖ = ‖h₁‖ ∧ 5 ≤ β 1 ∧
      ∃ νStar : ℝ, 0 < νStar ∧
        optimalCommRabiAttention γ β ε νStar ∈ Optimization.simplexBudgetSet Finset.univ 1 ∧
        IsMaxOn (spectralEfficiency γ β ε) (Optimization.simplexBudgetSet Finset.univ 1)
          (optimalCommRabiAttention γ β ε νStar) ∧
        optimalCommRabiAttention γ β ε νStar 0 < optimalCommRabiAttention γ β ε νStar 1 := by
  intro q a₀ ħ ε₀ c kB Ta L N₀ lamP kp Pin η Ωp Ωc γ₂ μg0g1 χ₀ Γ ω μ Bvec Z₀ Ps r h₀ h₁
    Sn Iin Ir ρg γ β ε
  have hnorm_pos : 0 < Z₀ * Ps / (2 * Real.pi * r ^ 2) := by
    have := Real.pi_pos; dsimp only [Z₀, Ps, r]; positivity
  have hh₀_norm : ‖h₀‖ = Real.sqrt (Z₀ * Ps / (2 * Real.pi * r ^ 2)) :=
    norm_losChannelCoeff Z₀ Ps r (ω 0) (2 * Real.pi * 100e3) 0
  have hh₁_norm : ‖h₁‖ = Real.sqrt (Z₀ * Ps / (2 * Real.pi * r ^ 2)) :=
    norm_losChannelCoeff Z₀ Ps r (ω 1) (2 * Real.pi * 200e3) 0
  have hh₀ : h₀ ≠ 0 := norm_pos_iff.mp (hh₀_norm ▸ Real.sqrt_pos.mpr hnorm_pos)
  have hh_norm : ‖h₀‖ = ‖h₁‖ := hh₀_norm.trans hh₁_norm.symm
  obtain ⟨_, _, _, _, _, _, _, _, νStar, hν_pos, hmem, hmax, _, hfive⟩ :=
    cesiumDualBand_comm_benchmark hh₀ hh_norm
  obtain ⟨_, hSn1_hi⟩ :=
    cesium_eps1_lt_and_sn1_lt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hh1_sq : ‖h₁‖ ^ 2 = Z₀ * Ps / (2 * Real.pi * r ^ 2) := by
    rw [hh₁_norm, Real.sq_sqrt hnorm_pos.le]
  have hh1_lo : Z₀ * Ps / (2 * (3.15 : ℝ) * r ^ 2) < ‖h₁‖ ^ 2 := by
    rw [hh1_sq]
    exact div_lt_div_of_pos_left (by dsimp only [Z₀, Ps]; norm_num) (by positivity)
      (by nlinarith only [hpi_lt, show (0 : ℝ) < r ^ 2 by dsimp only [r]; norm_num])
  have hω1 : 0 < 2 * Real.pi * 30.618e9 := by positivity
  have hSn1_pos : 0 < Sn 1 := by
    refine extrinsicFieldSpectralDensity_pos (by dsimp only [ħ]; norm_num) hω1
      (by dsimp only [ε₀]; norm_num) (by dsimp only [c]; norm_num)
      (by dsimp only [kB]; norm_num) (by dsimp only [Ta]; norm_num)
  let Sn1_hi_val : ℝ :=
    (2 * (3.15 : ℝ) * 30.618e9) ^ 2 * (2 * kB * Ta + ħ * (2 * (3.15 : ℝ) * 30.618e9)) /
      ((3.14 : ℝ) * ε₀ * c ^ 3)
  have h5 : 5 ≤ β 1 := by
    simp only [β, Matrix.cons_val_one, Matrix.cons_val_zero, commBeta_def]
    have hnum_lo : Z₀ * Ps / (2 * (3.15 : ℝ) * r ^ 2) < ‖h₁‖ ^ 2 := hh1_lo
    have hden_hi : Bvec 1 * Sn 1 < 50e3 * Sn1_hi_val := by
      have hB1 : Bvec 1 = 50e3 := by simp only [Bvec, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hB1]
      exact mul_lt_mul_of_pos_left (by simpa [Sn, ω, Sn1_hi_val] using hSn1_hi) (by norm_num)
    have hrat : (5 : ℝ) < (Z₀ * Ps / (2 * (3.15 : ℝ) * r ^ 2)) / (50e3 * Sn1_hi_val) := by
      dsimp only [Sn1_hi_val, Z₀, Ps, r, kB, Ta, ħ, ε₀, c]
      norm_num
    have hdiv : (Z₀ * Ps / (2 * (3.15 : ℝ) * r ^ 2)) / (50e3 * Sn1_hi_val) <
        ‖h₁‖ ^ 2 / (Bvec 1 * Sn 1) := by
      have hB1_pos : 0 < Bvec 1 := by
        simp only [Bvec, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
      rw [div_lt_div_iff₀ (by positivity) (mul_pos hB1_pos hSn1_pos)]
      exact mul_lt_mul'' hnum_lo hden_hi (by positivity) (mul_pos hB1_pos hSn1_pos).le
    exact (hrat.trans hdiv).le
  exact ⟨hh₀, hh_norm, h5, νStar, hν_pos, hmem, hmax, hfive h5⟩

end Papers.arxiv_2505_24168
