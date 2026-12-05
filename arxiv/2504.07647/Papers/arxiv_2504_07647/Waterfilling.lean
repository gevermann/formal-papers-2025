module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Jesus Gutierrez,
   Mohammad Soleymani, Eduard Jorswieck, "Rate Analysis and Optimization of LoS Beyond Diagonal
   RIS-assisted MIMO Systems", arXiv:2504.07647 (v1), https://arxiv.org/abs/2504.07647v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2504_07647.RankOneDeterminant

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.TakagiFactorization.Alignment
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Waterfilling Transmit Covariance Optimization and Algorithm 1 Convergence

Formalizes transmit covariance waterfilling and Algorithm 1 from
Santamaria, Gutierrez, Soleymani, and Jorswieck (`arXiv:2504.07647v1`, Section 3):
- `txCovarianceSet`, `isotropicCovariance`, `isotropicCovariance_mem_txCovarianceSet`: transmit
  power budget and isotropic initialization `(Pt / N_T) I`.
- `mimoAchievableRate_le_sum_log`, `mimoAchievableRate_eigenBasis_eq`: Hadamard eigenmode bound
  reusing `Matrix.PosSemidef.re_det_le_prod_re_diag`.
- `waterfillingSum`, `waterLevel`, `waterfillingPower`, `sum_log_le_sum_log_waterfillingPower`,
  `waterfillingCovariance`, `waterfillingCovariance_optimal`: IVT water level, KKT optimality,
  and closed-form optimal transmit covariance.
- `mimoAchievableRate_phase_le_optBdRisPhase`, `mimoAchievableRate_pureLoS_le_uniform`,
  `algBDRISStep`, `algBDRISIter`, `algBDRISIter_feasible_and_converges`,
  `waterfilling_alg1_witness`: alternating phase / waterfilling optimization and monotone rate
  convergence.

## Source correspondence

- `Main.tex`, Section 3:
  - Eq. (9): `mimoAchievableRate_phase_le_optBdRisPhase`.
  - Algorithm 1: `txCovarianceSet`, `isotropicCovariance`,
    `waterfillingCovariance`, `waterfillingCovariance_optimal`, `algBDRISStep`, `algBDRISIter`,
    `algBDRISIter_feasible_and_converges`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Topology

namespace Papers.arxiv_2504_07647

section TransmitConstraint
/-- Transmit covariance feasible set `{Rxx | Rxx.PosSemidef ∧ Re(tr(Rxx)) ≤ Pt}`. -/
def txCovarianceSet (nT : Type*) [Fintype nT] (Pt : ℝ) : Set (Matrix nT nT ℂ) :=
  {Rxx | Rxx.PosSemidef ∧ RCLike.re Rxx.trace ≤ Pt}
/-- Definitional expansion of `txCovarianceSet`. -/
theorem txCovarianceSet_def (nT : Type*) [Fintype nT] (Pt : ℝ) :
    txCovarianceSet nT Pt = {Rxx | Rxx.PosSemidef ∧ RCLike.re Rxx.trace ≤ Pt} := rfl
/-- Membership characterization for `txCovarianceSet`. -/
@[simp, grind =] theorem mem_txCovarianceSet_iff {nT : Type*} [Fintype nT] {Pt : ℝ}
    (Rxx : Matrix nT nT ℂ) :
    Rxx ∈ txCovarianceSet nT Pt ↔ Rxx.PosSemidef ∧ RCLike.re Rxx.trace ≤ Pt := Iff.rfl
/-- Zero covariance is feasible for any nonnegative power budget `Pt`. -/
theorem zero_mem_txCovarianceSet {nT : Type*} [Fintype nT] {Pt : ℝ} (hPt : 0 ≤ Pt) :
    (0 : Matrix nT nT ℂ) ∈ txCovarianceSet nT Pt := ⟨Matrix.PosSemidef.zero, by simpa using hPt⟩
/-- Isotropic transmit covariance initialization `(Pt / N_T) • I`. -/
noncomputable def isotropicCovariance (nT : Type*) [Fintype nT] [DecidableEq nT] (Pt : ℝ) :
    Matrix nT nT ℂ := ((Pt / (Fintype.card nT : ℝ) : ℝ) : ℂ) • (1 : Matrix nT nT ℂ)
/-- Definitional expansion of `isotropicCovariance`. -/
theorem isotropicCovariance_def (nT : Type*) [Fintype nT] [DecidableEq nT] (Pt : ℝ) :
    isotropicCovariance nT Pt =
      ((Pt / (Fintype.card nT : ℝ) : ℝ) : ℂ) • (1 : Matrix nT nT ℂ) := rfl
/-- For nonempty transmit arrays, the trace of `isotropicCovariance nT Pt` equals `Pt`. -/
theorem trace_isotropicCovariance {nT : Type*} [Fintype nT] [DecidableEq nT] [Nonempty nT]
    (Pt : ℝ) : RCLike.re (isotropicCovariance nT Pt).trace = Pt := by
  rw [isotropicCovariance_def, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
/-- For a nonempty transmit array and `0 ≤ Pt`, isotropic initialization `(Pt / N_T) • I` belongs
to `txCovarianceSet nT Pt`. -/
theorem isotropicCovariance_mem_txCovarianceSet {nT : Type*} [Fintype nT] [DecidableEq nT]
    [Nonempty nT] {Pt : ℝ} (hPt : 0 ≤ Pt) :
    isotropicCovariance nT Pt ∈ txCovarianceSet nT Pt := by
  have hsmul : isotropicCovariance nT Pt = (Pt / (Fintype.card nT : ℝ)) • (1 : Matrix nT nT ℂ) :=
    by ext i j; simp [isotropicCovariance_def, Algebra.smul_def]
  exact ⟨hsmul ▸ Matrix.PosSemidef.one.smul (div_nonneg hPt (Nat.cast_nonneg _)),
    (trace_isotropicCovariance Pt).le⟩
end TransmitConstraint

section EigenmodeBound
private lemma diag_sqrt_herm {nT : Type*} [DecidableEq nT] (c : nT → ℝ) :
    (Matrix.diagonal fun i ↦ (Real.sqrt (c i) : ℂ))ᴴ =
      Matrix.diagonal fun i ↦ (Real.sqrt (c i) : ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
private lemma diag_sqrt_mul_self {nT : Type*} [Fintype nT] [DecidableEq nT]
    {c : nT → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (Matrix.diagonal fun i ↦ (Real.sqrt (c i) : ℂ)) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (c i) : ℂ)) = Matrix.diagonal fun i ↦ (c i : ℂ) := by
  rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc i)]
private lemma det_mimoReceiveGram_eigenBasis {nR nT : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq nT] {σ : ℝ} (hσ : 0 < σ)
    (H : Matrix nR nT ℂ) (Rxx : Matrix nT nT ℂ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self H
    let V : Matrix nT nT ℂ := hG.eigenvectorUnitary
    let Dhalf := Matrix.diagonal fun i ↦ (Real.sqrt (hG.eigenvalues i / σ ^ 2) : ℂ)
    (mimoReceiveGram σ H Rxx).det = (1 + Dhalf * (Vᴴ * Rxx * V) * Dhalf).det := by
  intro hG V Dhalf; let Hs : Matrix nR nT ℂ := ((σ⁻¹ : ℝ) : ℂ) • H
  have hgram : mimoReceiveGram σ H Rxx = 1 + Hs * Rxx * Hsᴴ := by
    rw [mimoReceiveGram_def]; congr 1
    simp only [Hs, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 2; ring
  have hspec : Hsᴴ * Hs = V * (Dhalf * Dhalf) * Vᴴ := by
    have hs : Hᴴ * H = V * Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) * Vᴴ := by
      have h := hG.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h
    have hc : ∀ i, 0 ≤ hG.eigenvalues i / σ ^ 2 := fun i ↦
      div_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg H i) (sq_pos_of_pos hσ).le
    have hHs : Hsᴴ * Hs = ((1 / σ ^ 2 : ℝ) : ℂ) • (Hᴴ * H) := by
      simp only [Hs, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 2; ring
    rw [hHs, hs, diag_sqrt_mul_self hc, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul]
    congr 2; apply congrArg Matrix.diagonal; ext i
    simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]; congr 1; ring
  rw [hgram, Matrix.det_one_add_mul_comm (Hs * Rxx) Hsᴴ, ← Matrix.mul_assoc, hspec,
    show V * (Dhalf * Dhalf) * Vᴴ * Rxx = (V * Dhalf) * (Dhalf * (Vᴴ * Rxx)) by
      simp only [Matrix.mul_assoc], Matrix.det_one_add_mul_comm]
  simp only [Matrix.mul_assoc]
/-- **Eigenmode rate upper bound via Hadamard's inequality**: for `0 < σ`, `p i =
Re((Vᴴ Rxx V)_{ii}) ≥ 0` sums to `Re(tr(Rxx))`, and
`mimoAchievableRate σ H Rxx ≤ ∑ i, log(1 + (λ_i / σ²) p_i)`. -/
theorem mimoAchievableRate_le_sum_log {nR nT : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq nT] {σ : ℝ} (hσ : 0 < σ) (H : Matrix nR nT ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self H
    let V : Matrix nT nT ℂ := hG.eigenvectorUnitary
    let p : nT → ℝ := fun i ↦ RCLike.re ((Vᴴ * Rxx * V) i i)
    (∀ i, 0 ≤ p i) ∧ (∑ i : nT, p i = RCLike.re Rxx.trace) ∧
      mimoAchievableRate σ H Rxx ≤ ∑ i : nT, Real.log (1 + (hG.eigenvalues i / σ ^ 2) * p i) := by
  intro hG V p; let Q := Vᴴ * Rxx * V
  have hQ_psd : Q.PosSemidef := hRxx.conjTranspose_mul_mul_same V
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (RCLike.nonneg_iff.mp (hQ_psd.diag_nonneg (i := i))).1
  have hp_sum : ∑ i : nT, p i = RCLike.re Rxx.trace := by
    have hV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.prop
    rw [← show Q.trace = Rxx.trace by
      rw [Matrix.trace_mul_comm (Vᴴ * Rxx) V, ← Matrix.mul_assoc, hV, Matrix.one_mul]]
    simp [p, Q, Matrix.trace]
  let c : nT → ℝ := fun i ↦ hG.eigenvalues i / σ ^ 2
  let Dhalf : Matrix nT nT ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (c i) : ℂ)
  let M : Matrix nT nT ℂ := 1 + Dhalf * Q * Dhalf
  have hM_pd : M.PosDef := Matrix.PosDef.one.add_posSemidef (by
    have := hQ_psd.mul_mul_conjTranspose_same Dhalf
    rwa [show Dhalfᴴ = Dhalf from diag_sqrt_herm c] at this)
  have hdiag_pos : ∀ i : nT, 0 < RCLike.re (M i i) := fun i ↦
    (RCLike.pos_iff.mp (hM_pd.diag_pos (i := i))).1
  have hhad : RCLike.re M.det ≤ ∏ i : nT, RCLike.re (M i i) :=
    hM_pd.posSemidef.re_det_le_prod_re_diag
  have hM_diag : ∀ i : nT, RCLike.re (M i i) = 1 + c i * p i := fun i ↦ by
    have hQii : Q i i = (p i : ℂ) :=
      Complex.ext rfl (by simpa using (RCLike.nonneg_iff.mp (hQ_psd.diag_nonneg (i := i))).2)
    have hMii : M i i = 1 + (c i : ℂ) * Q i i := by
      simp only [M, Dhalf, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [mul_comm (Q i i), ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt
        (div_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg H i) (sq_pos_of_pos hσ).le)]
    rw [hMii, hQii, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      RCLike.re_eq_complex_re, Complex.ofReal_re]
  refine ⟨hp_nn, hp_sum, ?_⟩
  have hdet_pos : 0 < RCLike.re (mimoReceiveGram σ H Rxx).det :=
    (mimoReceiveGram_det_re_pos hσ H hRxx).1
  rw [mimoAchievableRate_def, ← RCLike.re_eq_complex_re]
  have hdet_eq := congrArg RCLike.re (det_mimoReceiveGram_eigenBasis hσ H Rxx)
  refine (Real.log_le_log hdet_pos (hdet_eq.le.trans hhad)).trans_eq ?_
  rw [Finset.prod_congr rfl fun i _ ↦ hM_diag i,
    Real.log_prod fun i _ ↦ (hM_diag i ▸ hdiag_pos i).ne']
/-- **Eigenmode rate equality**: for `0 < σ`, `Rxx = V * diagonal p * Vᴴ` (`0 ≤ p`) is
`PosSemidef`, has trace `∑ i, p i`, and achieves
`mimoAchievableRate σ H Rxx = ∑ i, log(1 + (λ_i / σ²) p_i)`. -/
theorem mimoAchievableRate_eigenBasis_eq {nR nT : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq nT] {σ : ℝ} (hσ : 0 < σ) (H : Matrix nR nT ℂ)
    {p : nT → ℝ} (hp : ∀ i, 0 ≤ p i) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self H
    let V : Matrix nT nT ℂ := hG.eigenvectorUnitary
    let Rxx : Matrix nT nT ℂ := V * Matrix.diagonal (fun i ↦ (p i : ℂ)) * Vᴴ
    Rxx.PosSemidef ∧ RCLike.re Rxx.trace = ∑ i : nT, p i ∧
      mimoAchievableRate σ H Rxx = ∑ i : nT, Real.log (1 + (hG.eigenvalues i / σ ^ 2) * p i) := by
  intro hG V Rxx; let Dp : Matrix nT nT ℂ := Matrix.diagonal fun i ↦ (p i : ℂ)
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.prop
  have htr : RCLike.re Rxx.trace = ∑ i : nT, p i := by
    rw [show Rxx.trace = ∑ i : nT, (p i : ℂ) by
      rw [Matrix.trace_mul_comm (V * Dp) Vᴴ, ← Matrix.mul_assoc, hVV, Matrix.one_mul,
        Matrix.trace_diagonal], map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.re_eq_complex_re, Complex.ofReal_re]
  let c : nT → ℝ := fun i ↦ hG.eigenvalues i / σ ^ 2
  let Dhalf : Matrix nT nT ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (c i) : ℂ)
  have hc : ∀ i, 0 ≤ c i := fun i ↦
    div_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg H i) (sq_pos_of_pos hσ).le
  have hQ : Vᴴ * Rxx * V = Dp := by
    rw [show Vᴴ * Rxx * V = (Vᴴ * V) * Dp * (Vᴴ * V) by simp only [Rxx, Dp, Matrix.mul_assoc],
      hVV, Matrix.one_mul, Matrix.mul_one]
  have hdet_eq : (mimoReceiveGram σ H Rxx).det = ((∏ i : nT, (1 + c i * p i) : ℝ) : ℂ) := by
    rw [det_mimoReceiveGram_eigenBasis hσ H Rxx, hQ,
      show (1 : Matrix nT nT ℂ) + Dhalf * Dp * Dhalf =
          Matrix.diagonal fun i ↦ ((1 + c i * p i : ℝ) : ℂ) by
        rw [← Matrix.diagonal_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_add]; congr 1; ext i; push_cast
        rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc i)],
      Matrix.det_diagonal]; push_cast; rfl
  refine ⟨(Matrix.PosSemidef.diagonal
    fun i ↦ RCLike.nonneg_iff.mpr ⟨hp i, rfl⟩).mul_mul_conjTranspose_same V, htr, ?_⟩
  rw [mimoAchievableRate_def, hdet_eq, Complex.ofReal_re,
    Real.log_prod fun i _ ↦ by linarith [mul_nonneg (hc i) (hp i)]]
end EigenmodeBound

section WaterfillingSolver
/-- Total waterfilling power `∑ i, [μ - 1 / c_i]_+` over `c_i > 0` at water level `μ`. -/
noncomputable def waterfillingSum {nT : Type*} [Fintype nT] (c : nT → ℝ) (μ : ℝ) : ℝ :=
  ∑ i : nT, if 0 < c i then max 0 (μ - (c i)⁻¹) else 0
/-- Definitional expansion of `waterfillingSum`. -/
theorem waterfillingSum_def {nT : Type*} [Fintype nT] (c : nT → ℝ) (μ : ℝ) :
    waterfillingSum c μ = ∑ i : nT, if 0 < c i then max 0 (μ - (c i)⁻¹) else 0 := rfl
/-- At water level `μ = 0`, the total waterfilling power vanishes. -/
@[simp] theorem waterfillingSum_zero {nT : Type*} [Fintype nT] (c : nT → ℝ) :
    waterfillingSum c 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
  split_ifs with hc <;> [exact max_eq_left (by linarith [inv_pos.mpr hc]); rfl]
/-- `waterfillingSum c` is continuous on `ℝ`. -/
theorem continuous_waterfillingSum {nT : Type*} [Fintype nT] (c : nT → ℝ) :
    Continuous (waterfillingSum c) := continuous_finsetSum _ fun i _ ↦ by
  split_ifs
  · exact continuous_const.max (continuous_id.sub continuous_const)
  · exact continuous_const
/-- Existence of a positive water level `μ > 0` meeting `Pt > 0` when some `0 < c i`. -/
theorem exists_waterLevel_eq {nT : Type*} [Fintype nT] (c : nT → ℝ) {Pt : ℝ}
    (hPt : 0 < Pt) (hc : ∃ i, 0 < c i) : ∃ μ : ℝ, 0 < μ ∧ waterfillingSum c μ = Pt := by
  obtain ⟨i₀, hi₀⟩ := hc; let M : ℝ := Pt + (c i₀)⁻¹
  have hM_ge : Pt ≤ waterfillingSum c M := by
    refine LE.le.trans ?_ (Finset.single_le_sum (f := fun i ↦ if 0 < c i then
        max 0 (M - (c i)⁻¹) else 0) (fun i _ ↦ by split_ifs <;> positivity)
      (Finset.mem_univ i₀))
    split_ifs; rw [show M - (c i₀)⁻¹ = Pt by simp [M]]; exact le_max_right 0 Pt
  obtain ⟨μ, hμ_Icc, hμ_eq⟩ := intermediate_value_Icc (add_pos hPt (inv_pos.mpr hi₀)).le
    (continuous_waterfillingSum c).continuousOn
    (by rw [waterfillingSum_zero]; exact ⟨hPt.le, hM_ge⟩)
  exact ⟨μ, lt_of_le_of_ne hμ_Icc.1
    (fun h0 ↦ by rw [← h0, waterfillingSum_zero] at hμ_eq; linarith), hμ_eq⟩
/-- Waterfilling water level `μ` (`0` if `Pt ≤ 0` or no `c i > 0`). -/
noncomputable def waterLevel {nT : Type*} [Fintype nT] (c : nT → ℝ) (Pt : ℝ) : ℝ :=
  if h : 0 < Pt ∧ ∃ i, 0 < c i then Classical.choose (exists_waterLevel_eq c h.1 h.2) else 0
/-- Definitional expansion of `waterLevel`. -/
theorem waterLevel_def {nT : Type*} [Fintype nT] (c : nT → ℝ) (Pt : ℝ) :
    waterLevel c Pt = if h : 0 < Pt ∧ ∃ i, 0 < c i then
      Classical.choose (exists_waterLevel_eq c h.1 h.2) else 0 := rfl
/-- `waterLevel c Pt` is always nonnegative. -/
theorem waterLevel_nonneg {nT : Type*} [Fintype nT] (c : nT → ℝ) (Pt : ℝ) :
    0 ≤ waterLevel c Pt := by
  rw [waterLevel_def]; split_ifs with h
  · exact (Classical.choose_spec (exists_waterLevel_eq c h.1 h.2)).1.le
  · exact le_rfl
/-- When `0 < Pt` and some `c i > 0`, `0 < waterLevel c Pt` and `waterfillingSum = Pt`. -/
theorem waterLevel_pos_and_sum_eq {nT : Type*} [Fintype nT] (c : nT → ℝ) {Pt : ℝ}
    (hPt : 0 < Pt) (hc : ∃ i, 0 < c i) :
    0 < waterLevel c Pt ∧ waterfillingSum c (waterLevel c Pt) = Pt := by
  rw [waterLevel_def]; split_ifs with h
  · exact Classical.choose_spec (exists_waterLevel_eq c h.1 h.2)
  · exact absurd ⟨hPt, hc⟩ h
/-- Optimal waterfilling power allocation `[μ - 1 / c_i]_+` on positive modes (`0` otherwise). -/
noncomputable def waterfillingPower {nT : Type*} [Fintype nT] (c : nT → ℝ) (Pt : ℝ) (i : nT) :
    ℝ := if 0 < c i ∧ 0 < Pt then max 0 (waterLevel c Pt - (c i)⁻¹) else 0
/-- Definitional expansion of `waterfillingPower`. -/
theorem waterfillingPower_def {nT : Type*} [Fintype nT] (c : nT → ℝ) (Pt : ℝ) :
    waterfillingPower c Pt =
      fun i ↦ if 0 < c i ∧ 0 < Pt then max 0 (waterLevel c Pt - (c i)⁻¹) else 0 := rfl
/-- Entrywise evaluation of `waterfillingPower`. -/
@[simp, grind =] theorem waterfillingPower_apply {nT : Type*} [Fintype nT] (c : nT → ℝ)
    (Pt : ℝ) (i : nT) : waterfillingPower c Pt i =
      if 0 < c i ∧ 0 < Pt then max 0 (waterLevel c Pt - (c i)⁻¹) else 0 := rfl
/-- Waterfilling power allocations are nonnegative. -/
theorem waterfillingPower_nonneg {nT : Type*} [Fintype nT] (c : nT → ℝ) (Pt : ℝ) (i : nT) :
    0 ≤ waterfillingPower c Pt i := by rw [waterfillingPower_apply]; split_ifs <;> positivity
/-- Total allocated waterfilling power never exceeds a nonnegative budget `Pt`. -/
theorem sum_waterfillingPower_le {nT : Type*} [Fintype nT] (c : nT → ℝ) {Pt : ℝ}
    (hPt : 0 ≤ Pt) : ∑ i : nT, waterfillingPower c Pt i ≤ Pt := by
  by_cases hPt_pos : 0 < Pt
  · by_cases hc : ∃ i, 0 < c i
    · exact le_of_eq ((Finset.sum_congr rfl fun i _ ↦ by
        simp [waterfillingPower_apply, hPt_pos]).trans (waterLevel_pos_and_sum_eq c hPt_pos hc).2)
    · rw [Finset.sum_eq_zero fun i _ ↦ by
        simp [waterfillingPower_apply, show ¬ 0 < c i from fun hi ↦ hc ⟨i, hi⟩]]; exact hPt
  · obtain rfl := le_antisymm (not_lt.mp hPt_pos) hPt; simp [waterfillingPower_apply]
/-- **KKT optimality of waterfilling**: for `c ≥ 0` and `Pt ≥ 0`, `waterfillingPower c Pt`
maximizes `∑ i, log(1 + c_i p_i)` over `p ≥ 0` with `∑ i, p_i ≤ Pt`. -/
theorem sum_log_le_sum_log_waterfillingPower {nT : Type*} [Fintype nT]
    {c : nT → ℝ} (hc : ∀ i, 0 ≤ c i) {Pt : ℝ} (hPt : 0 ≤ Pt)
    {p : nT → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : nT, p i ≤ Pt) :
    ∑ i : nT, Real.log (1 + c i * p i) ≤
      ∑ i : nT, Real.log (1 + c i * waterfillingPower c Pt i) := by
  let q := waterfillingPower c Pt
  by_cases hPt_pos : 0 < Pt
  · by_cases hpos : ∃ i, 0 < c i
    · obtain ⟨hμ_pos, hμ_sum⟩ := waterLevel_pos_and_sum_eq c hPt_pos hpos
      let μ := waterLevel c Pt
      have hq_sum : ∑ i : nT, q i = Pt := (Finset.sum_congr rfl fun i _ ↦ by
        simp [q, waterfillingPower_apply, hPt_pos]).trans hμ_sum
      have hterm : ∀ i : nT,
          Real.log (1 + c i * p i) - Real.log (1 + c i * q i) ≤ μ⁻¹ * (p i - q i) := fun i ↦ by
        by_cases hci : 0 < c i
        · have hqi : q i = max 0 (μ - (c i)⁻¹) := by
            simp [q, μ, waterfillingPower_apply, hci, hPt_pos]
          by_cases hact : (c i)⁻¹ < μ
          · have hqi_eq : q i = μ - (c i)⁻¹ := by rw [hqi, max_eq_right (sub_nonneg.mpr hact.le)]
            have h1cp_pos : 0 < 1 + c i * p i := by linarith [mul_nonneg hci.le (hp_nn i)]
            rw [show 1 + c i * q i = c i * μ by
              rw [hqi_eq, mul_sub, mul_inv_cancel₀ hci.ne']; ring,
              ← Real.log_div h1cp_pos.ne' (mul_pos hci hμ_pos).ne']
            refine (Real.log_le_sub_one_of_pos
              (div_pos h1cp_pos (mul_pos hci hμ_pos))).trans_eq ?_
            rw [hqi_eq, div_sub_one (mul_ne_zero hci.ne' hμ_pos.ne'),
              show 1 + c i * p i - c i * μ = c i * (p i - (μ - (c i)⁻¹)) by
                rw [mul_sub, mul_sub, mul_inv_cancel₀ hci.ne']; ring,
              mul_div_mul_left _ _ hci.ne', div_eq_inv_mul]
          · have hμ_le : μ ≤ (c i)⁻¹ := not_lt.mp hact
            have hci_le_inv : c i ≤ μ⁻¹ := by simpa [inv_inv] using inv_anti₀ hμ_pos hμ_le
            rw [show q i = 0 by rw [hqi, max_eq_left (sub_nonpos.mpr hμ_le)], mul_zero, add_zero,
              Real.log_one, sub_zero, sub_zero]
            exact (Real.log_le_sub_one_of_pos (by linarith [mul_nonneg hci.le (hp_nn i)])).trans
              (by nlinarith [mul_le_mul_of_nonneg_right hci_le_inv (hp_nn i)])
        · rw [le_antisymm (not_lt.mp hci) (hc i),
            show q i = 0 by simp [q, waterfillingPower_apply, hci]]
          simp only [zero_mul, add_zero, Real.log_one, sub_self, sub_zero]
          exact mul_nonneg (inv_nonneg.mpr hμ_pos.le) (hp_nn i)
      refine sub_nonpos.mp ?_; rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans
        (by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hq_sum]; exact
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hμ_pos.le) (sub_nonpos.mpr hp_sum))
    · simp [show ∀ i, c i = 0 from fun i ↦ le_antisymm (not_lt.mp fun hi ↦ hpos ⟨i, hi⟩) (hc i)]
  · obtain rfl := le_antisymm (not_lt.mp hPt_pos) hPt
    have hp0 : ∀ i : nT, p i = 0 := fun i ↦ le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ i)).trans hp_sum) (hp_nn i)
    simp [hp0, waterfillingPower_apply]
/-- Optimal waterfilling transmit covariance `V * diag(waterfillingPower (λ / σ²) Pt) * Vᴴ`. -/
noncomputable def waterfillingCovariance {nR nT : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nT] (σ : ℝ) (H : Matrix nR nT ℂ) (Pt : ℝ) : Matrix nT nT ℂ :=
  let hG := Matrix.isHermitian_conjTranspose_mul_self H
  hG.eigenvectorUnitary * Matrix.diagonal
    (fun i ↦ (waterfillingPower (fun j ↦ hG.eigenvalues j / σ ^ 2) Pt i : ℂ)) *
    (hG.eigenvectorUnitary : Matrix nT nT ℂ)ᴴ
/-- Definitional expansion of `waterfillingCovariance`. -/
theorem waterfillingCovariance_def {nR nT : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nT] (σ : ℝ) (H : Matrix nR nT ℂ) (Pt : ℝ) :
    waterfillingCovariance σ H Pt =
      let hG := Matrix.isHermitian_conjTranspose_mul_self H
      hG.eigenvectorUnitary * Matrix.diagonal
        (fun i ↦ (waterfillingPower (fun j ↦ hG.eigenvalues j / σ ^ 2) Pt i : ℂ)) *
        (hG.eigenvectorUnitary : Matrix nT nT ℂ)ᴴ := rfl
/-- For `0 < σ` and `0 ≤ Pt`, `waterfillingCovariance σ H Pt` belongs to `txCovarianceSet nT Pt`. -/
theorem waterfillingCovariance_mem_txCovarianceSet {nR nT : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nT] {σ : ℝ} (hσ : 0 < σ) (H : Matrix nR nT ℂ) {Pt : ℝ} (hPt : 0 ≤ Pt) :
    waterfillingCovariance σ H Pt ∈ txCovarianceSet nT Pt := by
  classical
  let c : nT → ℝ := fun i ↦ (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues i / σ ^ 2
  obtain ⟨hpsd, htr, _⟩ :=
    mimoAchievableRate_eigenBasis_eq hσ H (fun i ↦ waterfillingPower_nonneg c Pt i)
  rw [← waterfillingCovariance_def] at hpsd htr
  exact ⟨hpsd, htr.le.trans (sum_waterfillingPower_le c hPt)⟩
/-- **Global optimality of waterfilling transmit covariance** over `txCovarianceSet nT Pt`
for `0 < σ` and `0 ≤ Pt`. -/
theorem waterfillingCovariance_optimal {nR nT : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq nT] {σ : ℝ} (hσ : 0 < σ) (H : Matrix nR nT ℂ)
    {Pt : ℝ} (hPt : 0 ≤ Pt) :
    waterfillingCovariance σ H Pt ∈ txCovarianceSet nT Pt ∧
      ∀ Rxx ∈ txCovarianceSet nT Pt,
        mimoAchievableRate σ H Rxx ≤ mimoAchievableRate σ H (waterfillingCovariance σ H Pt) := by
  refine ⟨waterfillingCovariance_mem_txCovarianceSet hσ H hPt, fun Rxx hRxx ↦ ?_⟩
  rw [mem_txCovarianceSet_iff] at hRxx
  let c : nT → ℝ := fun i ↦ (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues i / σ ^ 2
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦
    div_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg H i) (sq_pos_of_pos hσ).le
  obtain ⟨hp_nn, hp_sum, hle⟩ := mimoAchievableRate_le_sum_log hσ H hRxx.1
  have hkkt := sum_log_le_sum_log_waterfillingPower hc_nn hPt hp_nn (hp_sum.le.trans hRxx.2)
  obtain ⟨_, _, heq⟩ :=
    mimoAchievableRate_eigenBasis_eq hσ H (fun i ↦ waterfillingPower_nonneg c Pt i)
  rw [← waterfillingCovariance_def] at heq; exact hle.trans (hkkt.trans heq.symm.le)
end WaterfillingSolver

section Algorithm1
/-- **Phase-update optimality**: for `0 < σ`, `Rxx.PosSemidef`, and
`star fd ⬝ᵥ (Θtilde *ᵥ ga) = α ≥ 0`, `optBdRisPhase σ Hd fa gd Rxx` maximizes
`mimoAchievableRate σ (H(exp(j θ) • Θtilde)) Rxx` over all `θ : ℝ`. -/
theorem mimoAchievableRate_phase_le_optBdRisPhase {nR nT M : Type*}
    [Fintype nR] [Fintype nT] [Fintype M] [DecidableEq nR]
    {σ : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef)
    {Θtilde : Matrix M M ℂ} {α : ℝ} (hα : 0 ≤ α)
    (hΘtilde : star fd ⬝ᵥ (Θtilde *ᵥ ga) = (α : ℂ)) (θ : ℝ) :
    mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
        (Complex.exp (Complex.I * θ) • Θtilde) (pureLoSForwardChannel gd ga)) Rxx ≤
      mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
        (Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd Rxx) • Θtilde)
        (pureLoSForwardChannel gd ga)) Rxx := by
  classical
  let A := absorpMatrix σ Hd Rxx
  let g := absorpTxVec σ gd Rxx
  let θopt := optBdRisPhase σ Hd fa gd Rxx
  have hpol_θ := mimoAchievableRate_pureLoS_polar hσ Hd fa fd ga gd hRxx
    (rfl : Complex.exp (Complex.I * θ) • Θtilde = Complex.exp (Complex.I * θ) • Θtilde) hΘtilde
  have hpol_opt := mimoAchievableRate_pureLoS_polar hσ Hd fa fd ga gd hRxx
    (rfl : Complex.exp (Complex.I * θopt) • Θtilde = Complex.exp (Complex.I * θopt) • Θtilde)
    hΘtilde
  dsimp only at hpol_θ hpol_opt
  obtain ⟨_, _, halign⟩ := optBdRisPhase_eq_neg_arg_gamma3 hσ Hd fa gd hRxx
  have h1Δ_pos : 0 < 1 + rankOneDelta A fa g α θ :=
    (prop1_rankOneDetExpansion A fa g α θ).2.2.2.1
  have hre_le : RCLike.re (Complex.exp (Complex.I * θ) * rankOneGamma3 A fa g) ≤
      RCLike.re (Complex.exp (Complex.I * θopt) * rankOneGamma3 A fa g) := by
    rw [halign]
    exact (RCLike.re_le_norm _).trans_eq
      (by rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hΔ_le : rankOneDelta A fa g α θ ≤ rankOneDelta A fa g α θopt := by
    rw [rankOneDelta_def, rankOneDelta_def]
    linarith [mul_le_mul_of_nonneg_left hre_le (mul_nonneg zero_le_two hα)]
  rw [hpol_θ, hpol_opt]
  exact add_le_add_right (Real.log_le_log h1Δ_pos (by linarith)) _

/-- Uniform Frobenius-energy upper bound on `tr(Hᴴ H)` over `Θ ∈ bdRisFeasibleSet M`. -/
noncomputable def loSChannelEnergyBound {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ) : ℝ :=
  2 * (∑ r : nR, ∑ c : nT, ‖Hd r c‖ ^ 2) +
    2 * (‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ *
      ‖WithLp.toLp 2 fa‖ * ‖WithLp.toLp 2 gd‖) ^ 2
/-- Definitional expansion of `loSChannelEnergyBound`. -/
theorem loSChannelEnergyBound_def {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ) :
    loSChannelEnergyBound Hd fa fd ga gd =
      2 * (∑ r : nR, ∑ c : nT, ‖Hd r c‖ ^ 2) +
        2 * (‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ *
          ‖WithLp.toLp 2 fa‖ * ‖WithLp.toLp 2 gd‖) ^ 2 := rfl
/-- `loSChannelEnergyBound` is always nonnegative. -/
theorem loSChannelEnergyBound_nonneg {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ) :
    0 ≤ loSChannelEnergyBound Hd fa fd ga gd := by rw [loSChannelEnergyBound_def]; positivity
/-- **Uniform achievable-rate upper bound** over `Θ ∈ bdRisFeasibleSet M` and
`Rxx ∈ txCovarianceSet nT Pt` for `0 < σ`. -/
theorem mimoAchievableRate_pureLoS_le_uniform {nR nT M : Type*}
    [Fintype nR] [Fintype nT] [Fintype M] [DecidableEq nR] [DecidableEq M]
    {σ : ℝ} (hσ : 0 < σ) {Pt : ℝ} (Hd : Matrix nR nT ℂ) (fa : nR → ℂ)
    (fd ga : M → ℂ) (gd : nT → ℂ)
    {Θ : Matrix M M ℂ} (hΘ : Θ ∈ bdRisFeasibleSet M)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx ∈ txCovarianceSet nT Pt) :
    mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
        (pureLoSForwardChannel gd ga)) Rxx ≤
      (Fintype.card nT : ℝ) *
        Real.log (1 + (Pt / σ ^ 2) * loSChannelEnergyBound Hd fa fd ga gd) := by
  classical
  rw [mem_txCovarianceSet_iff] at hRxx
  let H := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ (pureLoSForwardChannel gd ga)
  obtain ⟨hp_nn, hp_sum, hrate⟩ := mimoAchievableRate_le_sum_log hσ H hRxx.1
  let hG := Matrix.isHermitian_conjTranspose_mul_self H; let z : ℂ := star fd ⬝ᵥ (Θ *ᵥ ga)
  have hz_le := norm_dotProduct_mulVec_le_of_mem_bdRisFeasibleSet fd ga hΘ
  have hH_eq : H = Hd + z • Matrix.colOuterProduct fa gd :=
    mimoEquivalentChannel_pureLoS Hd fa fd ga gd Θ
  have htr_eq : RCLike.re (Hᴴ * H).trace = ∑ r : nR, ∑ c : nT, ‖H r c‖ ^ 2 := by
    have htrC : (Hᴴ * H).trace = ∑ c : nT, ∑ r : nR, ((‖H r c‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
    rw [htrC, map_sum]; simp only [map_sum, RCLike.re_eq_complex_re, Complex.ofReal_re]
    exact Finset.sum_comm
  have htr_le : RCLike.re (Hᴴ * H).trace ≤ loSChannelEnergyBound Hd fa fd ga gd := by
    rw [htr_eq, loSChannelEnergyBound_def]; let α₀ := ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖
    have hpt_le : ∀ r c, ‖H r c‖ ^ 2 ≤
        2 * ‖Hd r c‖ ^ 2 + 2 * α₀ ^ 2 * ‖fa r‖ ^ 2 * ‖gd c‖ ^ 2 := fun r c ↦ by
      have htri : ‖H r c‖ ≤ ‖Hd r c‖ + α₀ * (‖fa r‖ * ‖gd c‖) := by
        rw [show H r c = Hd r c + z * (fa r * star (gd c)) by simp [hH_eq]]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right hz_le (by positivity)
      nlinarith [norm_nonneg (H r c), norm_nonneg (Hd r c),
        sq_nonneg (‖Hd r c‖ - α₀ * (‖fa r‖ * ‖gd c‖)),
        show (α₀ * (‖fa r‖ * ‖gd c‖)) ^ 2 = α₀ ^ 2 * ‖fa r‖ ^ 2 * ‖gd c‖ ^ 2 by ring]
    have hsum_prod : (∑ r : nR, ∑ c : nT, 2 * α₀ ^ 2 * ‖fa r‖ ^ 2 * ‖gd c‖ ^ 2) =
        2 * (α₀ * ‖WithLp.toLp 2 fa‖ * ‖WithLp.toLp 2 gd‖) ^ 2 := by
      rw [show (∑ r : nR, ∑ c : nT, 2 * α₀ ^ 2 * ‖fa r‖ ^ 2 * ‖gd c‖ ^ 2) =
          (∑ r : nR, 2 * α₀ ^ 2 * ‖fa r‖ ^ 2) * ∑ c : nT, ‖gd c‖ ^ 2 from
        (Finset.sum_mul_sum _ _ _ _).symm, ← Finset.mul_sum,
        ← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fa),
        ← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 gd)]; ring
    refine (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ hpt_le r c).trans_eq ?_
    simp only [Finset.sum_add_distrib]; rw [hsum_prod]; simp only [← Finset.mul_sum]; rfl
  have heig_le : ∀ i : nT, hG.eigenvalues i ≤ loSChannelEnergyBound Hd fa fd ga gd := fun i ↦ by
    have hsum_eig : ∑ j : nT, hG.eigenvalues j = RCLike.re (Hᴴ * H).trace := by
      have htc := congrArg RCLike.re hG.trace_eq_sum_eigenvalues
      rw [map_sum] at htc; simpa [RCLike.re_eq_complex_re] using htc.symm
    exact (Finset.single_le_sum (fun j _ ↦ Matrix.eigenvalues_conjTranspose_mul_self_nonneg H j)
      (Finset.mem_univ i)).trans (hsum_eig ▸ htr_le)
  refine hrate.trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have harg_pos : 0 < 1 + (hG.eigenvalues i / σ ^ 2) * RCLike.re ((hG.eigenvectorUnitary.1ᴴ *
      Rxx * hG.eigenvectorUnitary.1) i i) := by
    linarith [mul_nonneg (div_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg H i)
      (sq_pos_of_pos hσ).le) (hp_nn i)]
  have h1 := mul_le_mul (div_le_div_of_nonneg_right (heig_le i) (sq_pos_of_pos hσ).le)
    ((Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ i)).trans
      (hp_sum.le.trans hRxx.2)) (hp_nn i)
    (div_nonneg (loSChannelEnergyBound_nonneg Hd fa fd ga gd) (sq_pos_of_pos hσ).le)
  exact Real.log_le_log harg_pos (by linarith [show (loSChannelEnergyBound Hd fa fd ga gd /
    σ ^ 2) * Pt = (Pt / σ ^ 2) * loSChannelEnergyBound Hd fa fd ga gd by ring])
private lemma monotone_rate_converges {nR nT M : Type*}
    [Fintype nR] [Fintype nT] [Fintype M] [DecidableEq nR] [DecidableEq M]
    {σ Pt : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    (seq : ℕ → Matrix M M ℂ × Matrix nT nT ℂ)
    (hseq_feas : ∀ k, (seq k).1 ∈ bdRisFeasibleSet M ∧ (seq k).2 ∈ txCovarianceSet nT Pt)
    (hstep_le : ∀ k,
      mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
        (seq k).1 (pureLoSForwardChannel gd ga)) (seq k).2 ≤
      mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
        (seq (k + 1)).1 (pureLoSForwardChannel gd ga)) (seq (k + 1)).2) :
    let rate : ℕ → ℝ := fun k ↦ mimoAchievableRate σ (mimoEquivalentChannel Hd
      (pureLoSBackwardChannel fa fd) (seq k).1 (pureLoSForwardChannel gd ga)) (seq k).2
    Monotone rate ∧
      ∃ R_lim : ℝ, (∀ k, rate k ≤ R_lim) ∧ Filter.Tendsto rate Filter.atTop (𝓝 R_lim) := by
  intro rate; have hmono : Monotone rate := monotone_nat_of_le_succ hstep_le
  have hbdd : BddAbove (Set.range rate) :=
    ⟨(Fintype.card nT : ℝ) * Real.log (1 + (Pt / σ ^ 2) *
      loSChannelEnergyBound Hd fa fd ga gd), fun _ ⟨k, hk⟩ ↦ hk ▸
        mimoAchievableRate_pureLoS_le_uniform hσ Hd fa fd ga gd (hseq_feas k).1 (hseq_feas k).2⟩
  exact ⟨hmono, ⨆ k, rate k, fun k ↦ le_ciSup hbdd k, tendsto_atTop_ciSup hmono hbdd⟩
/-- One alternating step updating common phase via `optBdRisPhase` and covariance via
`waterfillingCovariance`. -/
noncomputable def algBDRISStep {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    [DecidableEq nR] [DecidableEq nT]
    (σ Pt : ℝ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    (Θtilde : Matrix M M ℂ) (state : Matrix M M ℂ × Matrix nT nT ℂ) :
    Matrix M M ℂ × Matrix nT nT ℂ :=
  let Θ := Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd state.2) • Θtilde
  (Θ, waterfillingCovariance σ
    (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ (pureLoSForwardChannel gd ga)) Pt)
/-- Definitional expansion of `algBDRISStep`. -/
theorem algBDRISStep_def {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    [DecidableEq nR] [DecidableEq nT]
    (σ Pt : ℝ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    (Θtilde : Matrix M M ℂ) (state : Matrix M M ℂ × Matrix nT nT ℂ) :
    algBDRISStep σ Pt Hd fa fd ga gd Θtilde state =
      let Θ := Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd state.2) • Θtilde
      (Θ, waterfillingCovariance σ
        (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
          (pureLoSForwardChannel gd ga)) Pt) := rfl
/-- BD-RIS + waterfilling iterate sequence initialized with `(Θtilde, (Pt / N_T) I)`. -/
noncomputable def algBDRISIter {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    [DecidableEq nR] [DecidableEq nT]
    (σ Pt : ℝ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    (Θtilde : Matrix M M ℂ) : ℕ → Matrix M M ℂ × Matrix nT nT ℂ
  | 0 => (Θtilde, isotropicCovariance nT Pt)
  | k + 1 => algBDRISStep σ Pt Hd fa fd ga gd Θtilde (algBDRISIter σ Pt Hd fa fd ga gd Θtilde k)
/-- **Feasibility, monotonicity, and convergence of `algBDRISIter`**. -/
theorem algBDRISIter_feasible_and_converges {nR nT M : Type*}
    [Fintype nR] [Fintype nT] [Fintype M] [DecidableEq nR] [DecidableEq nT] [DecidableEq M]
    [Nonempty nT] {σ Pt : ℝ} (hσ : 0 < σ) (hPt : 0 ≤ Pt)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Θtilde : Matrix M M ℂ} (hΘtilde_feas : Θtilde ∈ bdRisFeasibleSet M)
    {α : ℝ} (hα : 0 ≤ α) (hΘtilde : star fd ⬝ᵥ (Θtilde *ᵥ ga) = (α : ℂ)) :
    let seq := algBDRISIter σ Pt Hd fa fd ga gd Θtilde
    let rate : ℕ → ℝ := fun k ↦ mimoAchievableRate σ (mimoEquivalentChannel Hd
      (pureLoSBackwardChannel fa fd) (seq k).1 (pureLoSForwardChannel gd ga)) (seq k).2
    (∀ k, (seq k).1 ∈ bdRisFeasibleSet M ∧ (seq k).2 ∈ txCovarianceSet nT Pt) ∧
      Monotone rate ∧
      ∃ R_lim : ℝ, (∀ k, rate k ≤ R_lim) ∧ Filter.Tendsto rate Filter.atTop (𝓝 R_lim) := by
  intro seq rate
  have hphase : ∀ k : ℕ, ∃ θ : ℝ, (seq k).1 = Complex.exp (Complex.I * θ) • Θtilde := fun k ↦ by
    cases k with
    | zero => exact ⟨0, by simp [seq, algBDRISIter]⟩
    | succ k => exact ⟨optBdRisPhase σ Hd fa gd (seq k).2, rfl⟩
  have hseq_feas : ∀ k, (seq k).1 ∈ bdRisFeasibleSet M ∧ (seq k).2 ∈ txCovarianceSet nT Pt :=
    fun k ↦ by cases k with
    | zero => exact ⟨hΘtilde_feas, isotropicCovariance_mem_txCovarianceSet hPt⟩
    | succ k => exact ⟨exp_smul_mem_bdRisFeasibleSet hΘtilde_feas _,
        waterfillingCovariance_mem_txCovarianceSet hσ _ hPt⟩
  refine ⟨hseq_feas, monotone_rate_converges hσ Hd fa fd ga gd seq hseq_feas fun k ↦ ?_⟩
  obtain ⟨θk, hθk⟩ := hphase k
  exact ((hθk ▸ mimoAchievableRate_phase_le_optBdRisPhase hσ Hd fa fd ga gd (hseq_feas k).2.1 hα
    hΘtilde θk) : mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
      (seq k).1 (pureLoSForwardChannel gd ga)) (seq k).2 ≤ _).trans
    ((waterfillingCovariance_optimal hσ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
      (seq (k + 1)).1 (pureLoSForwardChannel gd ga)) hPt).2 (seq k).2 (hseq_feas k).2)
end Algorithm1

section Witnesses
/-- Non-degenerate `2 × 2` MIMO and `4`-element ULA BD-RIS witness verifying waterfilling
optimality over isotropic initialization and monotone convergence of `algBDRISIter`. -/
theorem waterfilling_alg1_witness :
    let H0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let fd := ulaSteeringVector 4 0; let ga := ulaSteeringVector 4 (Real.pi / 6)
    let fa : Fin 2 → ℂ := ![1, Complex.I]; let gd : Fin 2 → ℂ := ![1, 1]
    isotropicCovariance (Fin 2) 2 ∈ txCovarianceSet (Fin 2) 2 ∧
      waterfillingCovariance 1 H0 2 ∈ txCovarianceSet (Fin 2) 2 ∧
      mimoAchievableRate 1 H0 (isotropicCovariance (Fin 2) 2) ≤
        mimoAchievableRate 1 H0 (waterfillingCovariance 1 H0 2) ∧
      ∃ Θtilde ∈ bdRisFeasibleSet (Fin 4),
        let seq := algBDRISIter 1 2 H0 fa fd ga gd Θtilde
        let rate : ℕ → ℝ := fun k ↦ mimoAchievableRate 1 (mimoEquivalentChannel H0
          (pureLoSBackwardChannel fa fd) (seq k).1 (pureLoSForwardChannel gd ga)) (seq k).2
        (∀ k, (seq k).1 ∈ bdRisFeasibleSet (Fin 4) ∧ (seq k).2 ∈ txCovarianceSet (Fin 2) 2) ∧
          Monotone rate ∧
          ∃ R_lim : ℝ, (∀ k, rate k ≤ R_lim) ∧ Filter.Tendsto rate Filter.atTop (𝓝 R_lim) := by
  intro H0 fd ga fa gd
  obtain ⟨Θtilde, hΘ_feas, hΘ_eq⟩ :=
    Matrix.exists_mem_complexSymmetricUnitarySet_dotProduct_mulVec_eq fd ga
  rw [← bdRisFeasibleSet_def] at hΘ_feas
  exact ⟨isotropicCovariance_mem_txCovarianceSet zero_le_two,
    waterfillingCovariance_mem_txCovarianceSet zero_lt_one H0 zero_le_two,
    (waterfillingCovariance_optimal zero_lt_one H0 zero_le_two).2 _
      (isotropicCovariance_mem_txCovarianceSet zero_le_two),
    Θtilde, hΘ_feas, algBDRISIter_feasible_and_converges zero_lt_one zero_le_two H0 fa fd ga gd
      hΘ_feas (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hΘ_eq⟩
end Witnesses

end Papers.arxiv_2504_07647
