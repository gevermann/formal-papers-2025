module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Hierarchical Functionality Prioritization in Multicast ISAC: Optimal Admission Control and
   Discrete-Phase Beamforming", arXiv:2501.00201 (v1), https://arxiv.org/abs/2501.00201v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multicast ISAC System Model and Hierarchical Prioritization

Formalization of the system model, constraints, problem formulation, and hierarchical
functionality prioritization for joint admission control and constant-modulus discrete-phase
beamforming in multicast integrated sensing and communications (ISAC).

## Main declarations

- **Discrete constant-modulus beamforming**: `phaseMagnitude`, `phaseMagnitude_nonneg`,
  `sq_phaseMagnitude`, `constellationVec`, `normSq_constellationVec`, `norm_constellationVec`,
  `constellationSet`, `normSq_eq_of_mem_constellationSet`, `ConstraintC1`,
  `sum_normSq_of_constraintC1`, `normSq_toLp_of_constraintC1`.
- **Admission control and communications model**: `ConstraintC2`, `commObj`,
  `commObj_eq_natCast_of_constraintC2`, `commObj_nonneg_of_constraintC2`,
  `commObj_le_of_constraintC2`, `commChannelMatrix`, `commSNR`, `commSNR_eq_normSq_div`,
  `commSNR_im_eq_zero`, `commSNR_nonneg`, `commSNR_le_cauchySchwarz`, `ConstraintC3`.
- **Sensing model and angular uncertainty**: `steeringVec`, `norm_steeringVec_entry`,
  `sum_normSq_steeringVec`, `normSq_toLp_steeringVec`, `targetResponseMatrix`,
  `normTargetResponseMatrix`, `sensingSNR`, `sensingSNR_eq_mul_normSq`, `sensingSNR_im_eq_zero`,
  `sensingSNR_nonneg`, `angleGridPoint`, `angleUncertaintySet`, `angleUncertaintySet_nonempty`,
  `angleUncertaintySet_finite`, `angleUncertaintySet_subset_Icc`, `angleUncertaintySet_zero_delta`,
  `ConstraintC4`, `ConstraintC5`.
- **Tradeoff objective, problem formulation, and hierarchical prioritization**: `senObj`,
  `tradeoffObj`, `IsFeasibleP`, `IsOptimalP`, `hierarchicalCommWeight`, `hierarchicalSenWeight`,
  `sensingSNR_le_of_constraintC1`, `tau_le_of_constraintC5`,
  `hierarchical_weights_interval_separation`, `weights_interval_separation_of_lt`,
  `tradeoffObj_le_iff_lex`, `tradeoffObj_lt_iff_lex`, `tradeoffObj_le_iff_lex_of_lt`,
  `tradeoffObj_lt_iff_lex_of_lt`, `isOptimalP_hierarchical_iff_lex`, `isOptimalP_iff_lex_of_lt`,
  `exists_isOptimalP`, `exists_isOptimalP_benchmark_witness`.

## Source correspondence

Corresponds to `sections/system-model.tex` in `arXiv:2501.00201v1`:
- `\label{sec:system-model-problem-formulation}`: system model, constraints `C_1`–`C_5`,
  communication SNR, sensing SNR, discrete angle uncertainty set `\Theta`,
  tradeoff objective `f(\mu, \tau)`, and optimization problem `\mathcal{P}`.
- `\label{lem:lemma-1}`: hierarchical weight choice `\rho_{\mathrm{com}} = 1`,
  `\rho_{\mathrm{sen}} = \sigma_{\mathrm{sen}}^2 / (2 \alpha N P_{\mathrm{tx}})`, interval
  separation, and equivalence with two-tier lexicographic optimization.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00201

open scoped Matrix

/-! ### Discrete constant-modulus beamforming (`C_1`) -/

section DiscreteBeamforming

/-- Constant-modulus beamforming amplitude `δ = √(P_tx / N)` for transmit power `P_tx` and `N`
transmit antennas. -/
noncomputable def phaseMagnitude (Ptx : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (Ptx / (N : ℝ))

lemma phaseMagnitude_def (Ptx : ℝ) (N : ℕ) :
    phaseMagnitude Ptx N = Real.sqrt (Ptx / (N : ℝ)) := rfl

/-- The constant-modulus beamforming amplitude is nonnegative. -/
theorem phaseMagnitude_nonneg (Ptx : ℝ) (N : ℕ) : 0 ≤ phaseMagnitude Ptx N :=
  Real.sqrt_nonneg _

/-- When `0 ≤ P_tx` and `0 < N`, the squared amplitude `δ^2` equals `P_tx / N`. -/
theorem sq_phaseMagnitude {Ptx : ℝ} {N : ℕ} (hPtx : 0 ≤ Ptx) (hN : 0 < N) :
    phaseMagnitude Ptx N ^ 2 = Ptx / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [phaseMagnitude_def]
  exact Real.sq_sqrt (div_nonneg hPtx hNpos.le)

/-- Discrete constant-modulus constellation vector `l ↦ δ * exp(I * φ l)` for amplitude `δ`
and phase vector `φ : Fin L → ℝ`. -/
noncomputable def constellationVec (δ : ℝ) {L : ℕ} (φ : Fin L → ℝ) : Fin L → ℂ :=
  fun l ↦ (δ : ℂ) * Complex.exp (Complex.I * (φ l : ℂ))

lemma constellationVec_def (δ : ℝ) {L : ℕ} (φ : Fin L → ℝ) :
    constellationVec δ φ = fun l ↦ (δ : ℂ) * Complex.exp (Complex.I * (φ l : ℂ)) := rfl

@[simp, grind =]
lemma constellationVec_apply (δ : ℝ) {L : ℕ} (φ : Fin L → ℝ) (l : Fin L) :
    constellationVec δ φ l = (δ : ℂ) * Complex.exp (Complex.I * (φ l : ℂ)) := rfl

private lemma norm_exp_eq_one_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    ‖Complex.exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

/-- Every entry of `constellationVec δ φ` has squared norm `δ^2`. -/
theorem normSq_constellationVec (δ : ℝ) {L : ℕ} (φ : Fin L → ℝ) (l : Fin L) :
    ‖constellationVec δ φ l‖ ^ 2 = δ ^ 2 := by
  rw [constellationVec_apply, norm_mul, norm_exp_eq_one_of_re_eq_zero (by simp), mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- When `0 ≤ δ`, every entry of `constellationVec δ φ` has norm `δ`. -/
theorem norm_constellationVec {δ : ℝ} (hδ : 0 ≤ δ) {L : ℕ} (φ : Fin L → ℝ) (l : Fin L) :
    ‖constellationVec δ φ l‖ = δ := by
  rw [constellationVec_apply, norm_mul, norm_exp_eq_one_of_re_eq_zero (by simp), mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]

/-- Admissible constant-modulus discrete-phase constellation set `{δ * exp(I * φ l) | l}`. -/
noncomputable def constellationSet (δ : ℝ) {L : ℕ} (φ : Fin L → ℝ) : Set ℂ :=
  Set.range (constellationVec δ φ)

lemma constellationSet_def (δ : ℝ) {L : ℕ} (φ : Fin L → ℝ) :
    constellationSet δ φ = Set.range (constellationVec δ φ) := rfl

@[simp, grind =]
lemma mem_constellationSet_iff (δ : ℝ) {L : ℕ} (φ : Fin L → ℝ) (z : ℂ) :
    z ∈ constellationSet δ φ ↔ ∃ l : Fin L, constellationVec δ φ l = z :=
  Iff.rfl

/-- Every element of `constellationSet δ φ` has squared norm `δ^2`. -/
theorem normSq_eq_of_mem_constellationSet {δ : ℝ} {L : ℕ} {φ : Fin L → ℝ} {z : ℂ}
    (hz : z ∈ constellationSet δ φ) : ‖z‖ ^ 2 = δ ^ 2 := by
  rcases hz with ⟨l, rfl⟩
  exact normSq_constellationVec δ φ l

/-- Constant-modulus discrete-phase constraint requiring every antenna weight `w n` to lie in
`constellationSet δ φ`. -/
def ConstraintC1 {N L : ℕ} (δ : ℝ) (φ : Fin L → ℝ) (w : Fin N → ℂ) : Prop :=
  ∀ n : Fin N, w n ∈ constellationSet δ φ

lemma constraintC1_def {N L : ℕ} (δ : ℝ) (φ : Fin L → ℝ) (w : Fin N → ℂ) :
    ConstraintC1 δ φ w = ∀ n : Fin N, w n ∈ constellationSet δ φ := rfl

@[simp, grind =]
lemma constraintC1_iff {N L : ℕ} (δ : ℝ) (φ : Fin L → ℝ) (w : Fin N → ℂ) :
    ConstraintC1 δ φ w ↔ ∀ n : Fin N, w n ∈ constellationSet δ φ :=
  Iff.rfl

/-- Under `ConstraintC1 (phaseMagnitude P_tx N) φ w`, `0 ≤ P_tx`, and `0 < N`, the total radiated
beamforming power `∑ n, ‖w n‖^2` equals `P_tx`. -/
theorem sum_normSq_of_constraintC1 {N L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ} {w : Fin N → ℂ}
    (hw : ConstraintC1 (phaseMagnitude Ptx N) φ w) (hPtx : 0 ≤ Ptx) (hN : 0 < N) :
    ∑ n : Fin N, ‖w n‖ ^ 2 = Ptx := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hTerm : ∀ n : Fin N, ‖w n‖ ^ 2 = Ptx / (N : ℝ) := fun n ↦ by
    rw [normSq_eq_of_mem_constellationSet (hw n), sq_phaseMagnitude hPtx hN]
  rw [Finset.sum_congr rfl fun n _ ↦ hTerm n, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ Ptx hNne]

/-- Euclidean `ℓ^2` norm squared of `WithLp.toLp 2 w` under `ConstraintC1`. -/
theorem normSq_toLp_of_constraintC1 {N L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ} {w : Fin N → ℂ}
    (hw : ConstraintC1 (phaseMagnitude Ptx N) φ w) (hPtx : 0 ≤ Ptx) (hN : 0 < N) :
    ‖WithLp.toLp 2 w‖ ^ 2 = Ptx := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa using sum_normSq_of_constraintC1 hw hPtx hN

end DiscreteBeamforming

/-! ### Admission control (`C_2`) and communications model (`C_3`) -/

section CommunicationsModel

/-- Binary user-admission constraint `μ u ∈ {0, 1}` for all users `u : Fin U`. -/
def ConstraintC2 {U : ℕ} (μ : Fin U → ℝ) : Prop :=
  Optimization.IsBinaryVec μ

lemma constraintC2_def {U : ℕ} (μ : Fin U → ℝ) :
    ConstraintC2 μ = Optimization.IsBinaryVec μ := rfl

@[simp, grind =]
lemma constraintC2_iff {U : ℕ} (μ : Fin U → ℝ) :
    ConstraintC2 μ ↔ ∀ u : Fin U, μ u = 0 ∨ μ u = 1 := by
  rw [constraintC2_def, Optimization.isBinaryVec_iff]
  simp only [Optimization.isBinary_iff]

/-- Communications objective `f_com(μ) = ∑ u, μ u`, counting the number of admitted users. -/
def commObj {U : ℕ} (μ : Fin U → ℝ) : ℝ :=
  ∑ u : Fin U, μ u

lemma commObj_def {U : ℕ} (μ : Fin U → ℝ) :
    commObj μ = ∑ u : Fin U, μ u := rfl

@[simp, grind =]
lemma commObj_eq {U : ℕ} (μ : Fin U → ℝ) :
    commObj μ = ∑ u : Fin U, μ u := rfl

private lemma sum_natCast_of_isBinaryVec :
    ∀ {U : ℕ} {μ : Fin U → ℝ}, Optimization.IsBinaryVec μ → ∃ k : ℕ, ∑ u : Fin U, μ u = (k : ℝ)
  | 0, _, _ => ⟨0, by simp⟩
  | U + 1, μ, hμ => by
    have hTail : Optimization.IsBinaryVec (fun u : Fin U ↦ μ u.succ) :=
      Optimization.isBinaryVec_comp Fin.succ hμ
    obtain ⟨k, hk⟩ := sum_natCast_of_isBinaryVec hTail
    rw [Fin.sum_univ_succ, hk]
    rcases (Optimization.isBinaryVec_iff.mp hμ) 0 with h0 | h1
    · exact ⟨k, by rw [h0, zero_add]⟩
    · exact ⟨k + 1, by rw [h1, Nat.cast_add, Nat.cast_one, add_comm]⟩

/-- For any binary admission vector `μ`, `commObj μ` equals the cast of a natural number. -/
theorem commObj_eq_natCast_of_constraintC2 {U : ℕ} {μ : Fin U → ℝ} (hμ : ConstraintC2 μ) :
    ∃ k : ℕ, commObj μ = (k : ℝ) :=
  sum_natCast_of_isBinaryVec ((constraintC2_def μ).mp hμ)

/-- For any binary admission vector `μ`, `0 ≤ commObj μ`. -/
theorem commObj_nonneg_of_constraintC2 {U : ℕ} {μ : Fin U → ℝ} (hμ : ConstraintC2 μ) :
    0 ≤ commObj μ := by
  obtain ⟨k, hk⟩ := commObj_eq_natCast_of_constraintC2 hμ
  rw [hk]
  exact Nat.cast_nonneg k

/-- For any binary admission vector `μ : Fin U → ℝ`, `commObj μ ≤ U`. -/
theorem commObj_le_of_constraintC2 {U : ℕ} {μ : Fin U → ℝ} (hμ : ConstraintC2 μ) :
    commObj μ ≤ (U : ℝ) := by
  rw [commObj_eq]
  have hle : ∀ u ∈ (Finset.univ : Finset (Fin U)), μ u ≤ (1 : ℝ) := fun u _ ↦
    ((Optimization.isBinaryVec_iff.mp ((constraintC2_def μ).mp hμ)) u).le_one
  calc ∑ u : Fin U, μ u
      ≤ ∑ _u : Fin U, (1 : ℝ) := Finset.sum_le_sum hle
    _ = (U : ℝ) := by simp

private lemma rankOneHermitian_quadForm {N : ℕ} (c : ℝ) (v w : Fin N → ℂ) :
    star w ⬝ᵥ (((c : ℂ) • Matrix.of fun i j ↦ v i * star (v j)) *ᵥ w) =
      ((c * ‖star v ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
  have hsum :
      star w ⬝ᵥ (((c : ℂ) • Matrix.of fun i j ↦ v i * star (v j)) *ᵥ w) =
        (c : ℂ) * ((∑ i : Fin N, star (w i) * v i) * (∑ j : Fin N, star (v j) * w j)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hconj : star (star v ⬝ᵥ w) = ∑ i : Fin N, star (w i) * v i := by
    simp [dotProduct, mul_comm]
  have hnorm :
      (∑ i : Fin N, star (w i) * v i) * (∑ j : Fin N, star (v j) * w j) =
        ((‖star v ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hconj]
    change star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) = _
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hsum, hnorm, Complex.ofReal_mul]

private lemma normSq_dotProduct_le {N : ℕ} (u v : Fin N → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ n : Fin N, ‖u n‖ ^ 2) * (∑ n : Fin N, ‖v n‖ ^ 2) := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ n : Fin N, ‖u n‖ * ‖v n‖ := by
    calc ‖star u ⬝ᵥ v‖
        = ‖∑ n : Fin N, star (u n) * v n‖ := rfl
      _ ≤ ∑ n : Fin N, ‖star (u n) * v n‖ := norm_sum_le _ _
      _ = ∑ n : Fin N, ‖u n‖ * ‖v n‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_star]
  have h2 : (∑ n : Fin N, ‖u n‖ * ‖v n‖) ^ 2 ≤
      (∑ n : Fin N, ‖u n‖ ^ 2) * (∑ n : Fin N, ‖v n‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖u n‖) (fun n ↦ ‖v n‖)
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2

/-- Noise-normalized user channel matrix `H̃_u = (h_u h_u^H) / σ_com^2`. -/
noncomputable def commChannelMatrix {N : ℕ} (h : Fin N → ℂ) (σComSq : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 / (σComSq : ℂ)) • Matrix.of fun i j ↦ h i * star (h j)

lemma commChannelMatrix_def {N : ℕ} (h : Fin N → ℂ) (σComSq : ℝ) :
    commChannelMatrix h σComSq = (1 / (σComSq : ℂ)) • Matrix.of fun i j ↦ h i * star (h j) := rfl

@[simp, grind =]
lemma commChannelMatrix_apply {N : ℕ} (h : Fin N → ℂ) (σComSq : ℝ) (i j : Fin N) :
    commChannelMatrix h σComSq i j = (1 / (σComSq : ℂ)) * (h i * star (h j)) := rfl

private lemma commChannelMatrix_eq_real_smul {N : ℕ} (h : Fin N → ℂ) (σComSq : ℝ) :
    commChannelMatrix h σComSq =
      ((1 / σComSq : ℝ) : ℂ) • Matrix.of fun i j ↦ h i * star (h j) := by
  rw [commChannelMatrix_def, Complex.ofReal_div, Complex.ofReal_one]

/-- Communication SNR `Re(w^H H̃_u w)` for user channel `h`, beamformer `w`, and noise variance
`σ_com^2`. -/
noncomputable def commSNR {N : ℕ} (h w : Fin N → ℂ) (σComSq : ℝ) : ℝ :=
  (star w ⬝ᵥ (commChannelMatrix h σComSq *ᵥ w)).re

lemma commSNR_def {N : ℕ} (h w : Fin N → ℂ) (σComSq : ℝ) :
    commSNR h w σComSq = (star w ⬝ᵥ (commChannelMatrix h σComSq *ᵥ w)).re := rfl

/-- Closed-form identity `commSNR h w σ_com^2 = ‖h^H w‖^2 / σ_com^2`. -/
theorem commSNR_eq_normSq_div {N : ℕ} (h w : Fin N → ℂ) (σComSq : ℝ) :
    commSNR h w σComSq = ‖star h ⬝ᵥ w‖ ^ 2 / σComSq := by
  rw [commSNR_def, commChannelMatrix_eq_real_smul, rankOneHermitian_quadForm, Complex.ofReal_re,
    one_div_mul_eq_div]

/-- The Hermitian quadratic form `w^H H̃_u w` has zero imaginary part. -/
theorem commSNR_im_eq_zero {N : ℕ} (h w : Fin N → ℂ) (σComSq : ℝ) :
    (star w ⬝ᵥ (commChannelMatrix h σComSq *ᵥ w)).im = 0 := by
  rw [commChannelMatrix_eq_real_smul, rankOneHermitian_quadForm, Complex.ofReal_im]

/-- When `0 ≤ σ_com^2`, the communication SNR is nonnegative. -/
theorem commSNR_nonneg {N : ℕ} (h w : Fin N → ℂ) {σComSq : ℝ} (hσ : 0 ≤ σComSq) :
    0 ≤ commSNR h w σComSq := by
  rw [commSNR_eq_normSq_div]
  exact div_nonneg (sq_nonneg _) hσ

/-- Cauchy-Schwarz upper bound on communication SNR:
`commSNR h w σ_com^2 ≤ (∑ n, ‖h n‖^2) * (∑ n, ‖w n‖^2) / σ_com^2`. -/
theorem commSNR_le_cauchySchwarz {N : ℕ} (h w : Fin N → ℂ) {σComSq : ℝ} (hσ : 0 ≤ σComSq) :
    commSNR h w σComSq ≤
      (∑ n : Fin N, ‖h n‖ ^ 2) * (∑ n : Fin N, ‖w n‖ ^ 2) / σComSq := by
  rw [commSNR_eq_normSq_div]
  exact div_le_div_of_nonneg_right (normSq_dotProduct_le h w) hσ

/-- Communication SNR threshold constraint `μ u * Γ_th ≤ commSNR (h u) w σ_com^2` for all
users `u : Fin U`. -/
def ConstraintC3 {N U : ℕ} (h : Fin U → Fin N → ℂ) (σComSq Γth : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) : Prop :=
  ∀ u : Fin U, μ u * Γth ≤ commSNR (h u) w σComSq

lemma constraintC3_def {N U : ℕ} (h : Fin U → Fin N → ℂ) (σComSq Γth : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) :
    ConstraintC3 h σComSq Γth w μ = ∀ u : Fin U, μ u * Γth ≤ commSNR (h u) w σComSq := rfl

@[simp, grind =]
lemma constraintC3_iff {N U : ℕ} (h : Fin U → Fin N → ℂ) (σComSq Γth : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) :
    ConstraintC3 h σComSq Γth w μ ↔ ∀ u : Fin U, μ u * Γth ≤ commSNR (h u) w σComSq :=
  Iff.rfl

end CommunicationsModel

/-! ### Sensing model and discrete angular uncertainty (`C_4`, `C_5`) -/

section SensingModel

/-- Half-wavelength uniform linear array steering vector `a(θ)` in direction `θ` for `N`
antennas. -/
noncomputable def steeringVec (N : ℕ) (θ : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (Complex.I * (Real.pi * ((n.1 : ℝ) - ((N : ℝ) - 1) / 2) * Real.cos θ))

lemma steeringVec_def (N : ℕ) (θ : ℝ) :
    steeringVec N θ =
      fun n ↦ Complex.exp (Complex.I * (Real.pi * ((n.1 : ℝ) - ((N : ℝ) - 1) / 2) * Real.cos θ)) :=
  rfl

@[simp, grind =]
lemma steeringVec_apply (N : ℕ) (θ : ℝ) (n : Fin N) :
    steeringVec N θ n =
      Complex.exp (Complex.I * (Real.pi * ((n.1 : ℝ) - ((N : ℝ) - 1) / 2) * Real.cos θ)) :=
  rfl

/-- Every entry of the steering vector `a(θ)` has unit modulus. -/
theorem norm_steeringVec_entry (N : ℕ) (θ : ℝ) (n : Fin N) :
    ‖steeringVec N θ n‖ = 1 := by
  rw [steeringVec_apply]
  exact norm_exp_eq_one_of_re_eq_zero (by simp)

/-- The squared Euclidean norm `∑ n, ‖a(θ)_n‖^2` of the steering vector equals `N`. -/
theorem sum_normSq_steeringVec (N : ℕ) (θ : ℝ) :
    ∑ n : Fin N, ‖steeringVec N θ n‖ ^ 2 = (N : ℝ) := by
  have hTerm : ∀ n : Fin N, ‖steeringVec N θ n‖ ^ 2 = 1 := fun n ↦ by
    rw [norm_steeringVec_entry, one_pow]
  rw [Finset.sum_congr rfl fun n _ ↦ hTerm n, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]

/-- Euclidean `ℓ^2` norm squared of `WithLp.toLp 2 (steeringVec N θ)`. -/
theorem normSq_toLp_steeringVec (N : ℕ) (θ : ℝ) :
    ‖WithLp.toLp 2 (steeringVec N θ)‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa using sum_normSq_steeringVec N θ

/-- Target response matrix `G(θ) = α a(θ) a(θ)^H` for reflection coefficient `α` and angle
`θ`. -/
noncomputable def targetResponseMatrix (N : ℕ) (α θ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (α : ℂ) • Matrix.of fun i j ↦ steeringVec N θ i * star (steeringVec N θ j)

lemma targetResponseMatrix_def (N : ℕ) (α θ : ℝ) :
    targetResponseMatrix N α θ =
      (α : ℂ) • Matrix.of fun i j ↦ steeringVec N θ i * star (steeringVec N θ j) := rfl

@[simp, grind =]
lemma targetResponseMatrix_apply (N : ℕ) (α θ : ℝ) (i j : Fin N) :
    targetResponseMatrix N α θ i j = (α : ℂ) * (steeringVec N θ i * star (steeringVec N θ j)) :=
  rfl

/-- Noise-normalized target response matrix `G̃(θ) = G(θ) / σ_sen^2`. -/
noncomputable def normTargetResponseMatrix (N : ℕ) (α σSenSq θ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 / (σSenSq : ℂ)) • targetResponseMatrix N α θ

lemma normTargetResponseMatrix_def (N : ℕ) (α σSenSq θ : ℝ) :
    normTargetResponseMatrix N α σSenSq θ =
      (1 / (σSenSq : ℂ)) • targetResponseMatrix N α θ := rfl

@[simp, grind =]
lemma normTargetResponseMatrix_apply (N : ℕ) (α σSenSq θ : ℝ) (i j : Fin N) :
    normTargetResponseMatrix N α σSenSq θ i j =
      (1 / (σSenSq : ℂ)) * ((α : ℂ) * (steeringVec N θ i * star (steeringVec N θ j))) := rfl

private lemma normTargetResponseMatrix_eq_real_smul (N : ℕ) (α σSenSq θ : ℝ) :
    normTargetResponseMatrix N α σSenSq θ =
      ((α / σSenSq : ℝ) : ℂ) •
        Matrix.of fun i j ↦ steeringVec N θ i * star (steeringVec N θ j) := by
  rw [normTargetResponseMatrix_def, targetResponseMatrix_def, smul_smul, Complex.ofReal_div,
    one_div_mul_eq_div]

/-- Sensing SNR `Re(w^H G̃(θ) w)` in target direction `θ`. -/
noncomputable def sensingSNR {N : ℕ} (α σSenSq θ : ℝ) (w : Fin N → ℂ) : ℝ :=
  (star w ⬝ᵥ (normTargetResponseMatrix N α σSenSq θ *ᵥ w)).re

lemma sensingSNR_def {N : ℕ} (α σSenSq θ : ℝ) (w : Fin N → ℂ) :
    sensingSNR α σSenSq θ w = (star w ⬝ᵥ (normTargetResponseMatrix N α σSenSq θ *ᵥ w)).re := rfl

/-- Closed-form identity `sensingSNR α σ_sen^2 θ w = (α / σ_sen^2) * ‖a(θ)^H w‖^2`. -/
theorem sensingSNR_eq_mul_normSq {N : ℕ} (α σSenSq θ : ℝ) (w : Fin N → ℂ) :
    sensingSNR α σSenSq θ w = (α / σSenSq) * ‖star (steeringVec N θ) ⬝ᵥ w‖ ^ 2 := by
  rw [sensingSNR_def, normTargetResponseMatrix_eq_real_smul, rankOneHermitian_quadForm,
    Complex.ofReal_re]

/-- The Hermitian quadratic form `w^H G̃(θ) w` has zero imaginary part. -/
theorem sensingSNR_im_eq_zero {N : ℕ} (α σSenSq θ : ℝ) (w : Fin N → ℂ) :
    (star w ⬝ᵥ (normTargetResponseMatrix N α σSenSq θ *ᵥ w)).im = 0 := by
  rw [normTargetResponseMatrix_eq_real_smul, rankOneHermitian_quadForm, Complex.ofReal_im]

/-- When `0 ≤ α` and `0 ≤ σ_sen^2`, the sensing SNR is nonnegative. -/
theorem sensingSNR_nonneg {N : ℕ} {α σSenSq : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σSenSq)
    (θ : ℝ) (w : Fin N → ℂ) : 0 ≤ sensingSNR α σSenSq θ w := by
  rw [sensingSNR_eq_mul_normSq]
  exact mul_nonneg (div_nonneg hα hσ) (sq_nonneg _)

/-- Uniformly discretized sample angle `θ - Δ + (2Δ / (C - 1)) * c` in `[θ - Δ, θ + Δ]`. -/
noncomputable def angleGridPoint (θ Δ : ℝ) (C : ℕ) (c : Fin C) : ℝ :=
  θ - Δ + (2 * Δ / ((C : ℝ) - 1)) * (c.1 : ℝ)

lemma angleGridPoint_def (θ Δ : ℝ) (C : ℕ) (c : Fin C) :
    angleGridPoint θ Δ C c = θ - Δ + (2 * Δ / ((C : ℝ) - 1)) * (c.1 : ℝ) := rfl

@[simp, grind =]
lemma angleGridPoint_apply (θ Δ : ℝ) (C : ℕ) (c : Fin C) :
    angleGridPoint θ Δ C c = θ - Δ + (2 * Δ / ((C : ℝ) - 1)) * (c.1 : ℝ) := rfl

/-- Discrete angular uncertainty set `Θ = {θ - Δ + (2Δ / (C - 1)) * c | c : Fin C}`. -/
noncomputable def angleUncertaintySet (θ Δ : ℝ) (C : ℕ) : Set ℝ :=
  Set.range (angleGridPoint θ Δ C)

lemma angleUncertaintySet_def (θ Δ : ℝ) (C : ℕ) :
    angleUncertaintySet θ Δ C = Set.range (angleGridPoint θ Δ C) := rfl

@[simp, grind =]
lemma mem_angleUncertaintySet_iff (θ Δ : ℝ) (C : ℕ) (x : ℝ) :
    x ∈ angleUncertaintySet θ Δ C ↔ ∃ c : Fin C, angleGridPoint θ Δ C c = x :=
  Iff.rfl

/-- For `0 < C`, the discrete angular uncertainty set `angleUncertaintySet θ Δ C` is nonempty. -/
theorem angleUncertaintySet_nonempty (θ Δ : ℝ) {C : ℕ} (hC : 0 < C) :
    (angleUncertaintySet θ Δ C).Nonempty :=
  ⟨angleGridPoint θ Δ C ⟨0, hC⟩, ⟨⟨0, hC⟩, rfl⟩⟩

/-- The discrete angular uncertainty set `angleUncertaintySet θ Δ C` is finite. -/
theorem angleUncertaintySet_finite (θ Δ : ℝ) (C : ℕ) :
    (angleUncertaintySet θ Δ C).Finite :=
  Set.finite_range _

/-- When `0 ≤ Δ`, every point in `angleUncertaintySet θ Δ C` lies in `[θ - Δ, θ + Δ]`. -/
theorem angleUncertaintySet_subset_Icc (θ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (C : ℕ) :
    angleUncertaintySet θ Δ C ⊆ Set.Icc (θ - Δ) (θ + Δ) := by
  rintro x ⟨c, rfl⟩
  rw [angleGridPoint_apply, Set.mem_Icc]
  rcases Nat.lt_trichotomy C 1 with hC0 | rfl | hC1
  · exact Fin.elim0 ⟨c.1, by omega⟩
  · have hc0 : c.1 = 0 := by omega
    simp only [hc0, Nat.cast_zero, mul_zero, add_zero, le_refl, true_and]
    linarith
  · have hDen : (0 : ℝ) < (C : ℝ) - 1 := by
      have : (1 : ℝ) < (C : ℝ) := Nat.one_lt_cast.mpr hC1
      linarith
    have hcLe : (c.1 : ℝ) ≤ (C : ℝ) - 1 := by
      have : c.1 + 1 ≤ C := c.isLt
      have : (c.1 : ℝ) + 1 ≤ (C : ℝ) := by exact_mod_cast this
      linarith
    have hNonneg : 0 ≤ (2 * Δ / ((C : ℝ) - 1)) * (c.1 : ℝ) :=
      mul_nonneg (div_nonneg (by linarith) hDen.le) (Nat.cast_nonneg _)
    have hUpper : (2 * Δ / ((C : ℝ) - 1)) * (c.1 : ℝ) ≤ 2 * Δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hDen]
      exact mul_le_mul_of_nonneg_left hcLe (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- When `Δ = 0` and `0 < C`, the discrete angular uncertainty set collapses to `{θ}`. -/
theorem angleUncertaintySet_zero_delta (θ : ℝ) {C : ℕ} (hC : 0 < C) :
    angleUncertaintySet θ 0 C = {θ} := by
  ext x
  simp only [mem_angleUncertaintySet_iff, angleGridPoint_apply, sub_zero, mul_zero, zero_div,
    zero_mul, add_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hC⟩, h.symm⟩⟩

/-- Nonnegativity constraint `0 ≤ τ` on the worst-case sensing SNR threshold `τ`. -/
def ConstraintC4 (τ : ℝ) : Prop :=
  0 ≤ τ

lemma constraintC4_def (τ : ℝ) : ConstraintC4 τ = (0 ≤ τ) := rfl

@[simp, grind =]
lemma constraintC4_iff (τ : ℝ) : ConstraintC4 τ ↔ 0 ≤ τ := Iff.rfl

/-- Worst-case sensing SNR constraint `τ ≤ sensingSNR α σ_sen^2 θ w` across all `θ ∈ Θ`. -/
def ConstraintC5 {N : ℕ} (α σSenSq : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) : Prop :=
  ∀ θ ∈ Θ, τ ≤ sensingSNR α σSenSq θ w

lemma constraintC5_def {N : ℕ} (α σSenSq : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) :
    ConstraintC5 α σSenSq Θ w τ = ∀ θ ∈ Θ, τ ≤ sensingSNR α σSenSq θ w := rfl

@[simp, grind =]
lemma constraintC5_iff {N : ℕ} (α σSenSq : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) :
    ConstraintC5 α σSenSq Θ w τ ↔ ∀ θ ∈ Θ, τ ≤ sensingSNR α σSenSq θ w :=
  Iff.rfl

end SensingModel

/-! ### Tradeoff objective, Problem `\mathcal{P}`, and hierarchical prioritization -/

section ProblemFormulationAndHierarchy

/-- Sensing objective `f_sen(τ) = τ`, representing the guaranteed minimum sensing SNR over `Θ`. -/
def senObj (τ : ℝ) : ℝ :=
  τ

lemma senObj_def (τ : ℝ) : senObj τ = τ := rfl

@[simp, grind =]
lemma senObj_eq (τ : ℝ) : senObj τ = τ := rfl

/-- Weighted ISAC tradeoff objective `f(μ, τ) = ρ_com * f_com(μ) + ρ_sen * f_sen(τ)`. -/
def tradeoffObj {U : ℕ} (ρCom ρSen : ℝ) (μ : Fin U → ℝ) (τ : ℝ) : ℝ :=
  ρCom * commObj μ + ρSen * senObj τ

lemma tradeoffObj_def {U : ℕ} (ρCom ρSen : ℝ) (μ : Fin U → ℝ) (τ : ℝ) :
    tradeoffObj ρCom ρSen μ τ = ρCom * commObj μ + ρSen * senObj τ := rfl

@[simp, grind =]
lemma tradeoffObj_eq {U : ℕ} (ρCom ρSen : ℝ) (μ : Fin U → ℝ) (τ : ℝ) :
    tradeoffObj ρCom ρSen μ τ = ρCom * commObj μ + ρSen * senObj τ := rfl

/-- Feasibility of `(w, μ, τ)` for the joint multicast ISAC problem subject to `C_1`–`C_5`. -/
def IsFeasibleP {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) : Prop :=
  ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
  ConstraintC2 μ ∧
  ConstraintC3 h σComSq Γth w μ ∧
  ConstraintC4 τ ∧
  ConstraintC5 α σSenSq Θ w τ

lemma isFeasibleP_def {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ =
      (ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
      ConstraintC2 μ ∧
      ConstraintC3 h σComSq Γth w μ ∧
      ConstraintC4 τ ∧
      ConstraintC5 α σSenSq Θ w τ) := rfl

@[simp, grind =]
lemma isFeasibleP_iff {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ ↔
      ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
      ConstraintC2 μ ∧
      ConstraintC3 h σComSq Γth w μ ∧
      ConstraintC4 τ ∧
      ConstraintC5 α σSenSq Θ w τ :=
  Iff.rfl

/-- Global optimality of `(w, μ, τ)` for maximizing `tradeoffObj ρ_com ρ_sen` over feasible
solutions of the multicast ISAC problem. -/
def IsOptimalP {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) : Prop :=
  IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ ∧
  ∀ w' μ' τ', IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w' μ' τ' →
    tradeoffObj ρCom ρSen μ' τ' ≤ tradeoffObj ρCom ρSen μ τ

lemma isOptimalP_def {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ =
      (IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ ∧
      ∀ w' μ' τ', IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w' μ' τ' →
        tradeoffObj ρCom ρSen μ' τ' ≤ tradeoffObj ρCom ρSen μ τ) := rfl

@[simp, grind =]
lemma isOptimalP_iff {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ ↔
      IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ ∧
      ∀ w' μ' τ', IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w' μ' τ' →
        tradeoffObj ρCom ρSen μ' τ' ≤ tradeoffObj ρCom ρSen μ τ :=
  Iff.rfl

/-- Canonical hierarchical communication weight `ρ_com = 1`. -/
def hierarchicalCommWeight : ℝ :=
  1

lemma hierarchicalCommWeight_def : hierarchicalCommWeight = 1 := rfl

@[simp, grind =]
lemma hierarchicalCommWeight_eq : hierarchicalCommWeight = 1 := rfl

/-- Canonical hierarchical sensing weight `ρ_sen = σ_sen^2 / (2 α N P_tx)`. -/
noncomputable def hierarchicalSenWeight (σSenSq α : ℝ) (N : ℕ) (Ptx : ℝ) : ℝ :=
  σSenSq / (2 * α * (N : ℝ) * Ptx)

lemma hierarchicalSenWeight_def (σSenSq α : ℝ) (N : ℕ) (Ptx : ℝ) :
    hierarchicalSenWeight σSenSq α N Ptx = σSenSq / (2 * α * (N : ℝ) * Ptx) := rfl

@[simp, grind =]
lemma hierarchicalSenWeight_apply (σSenSq α : ℝ) (N : ℕ) (Ptx : ℝ) :
    hierarchicalSenWeight σSenSq α N Ptx = σSenSq / (2 * α * (N : ℝ) * Ptx) := rfl

/-- Sensing SNR upper bound under constant-modulus constraint `C_1`:
`sensingSNR α σ_sen^2 θ w ≤ α * N * P_tx / σ_sen^2`. -/
theorem sensingSNR_le_of_constraintC1 {N L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {w : Fin N → ℂ} (hw : ConstraintC1 (phaseMagnitude Ptx N) φ w)
    (hPtx : 0 ≤ Ptx) (hN : 0 < N) {α σSenSq : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σSenSq)
    (θ : ℝ) :
    sensingSNR α σSenSq θ w ≤ α * (N : ℝ) * Ptx / σSenSq := by
  rw [sensingSNR_eq_mul_normSq]
  have hcs : ‖star (steeringVec N θ) ⬝ᵥ w‖ ^ 2 ≤ (N : ℝ) * Ptx := by
    calc ‖star (steeringVec N θ) ⬝ᵥ w‖ ^ 2
        ≤ (∑ n : Fin N, ‖steeringVec N θ n‖ ^ 2) * (∑ n : Fin N, ‖w n‖ ^ 2) :=
          normSq_dotProduct_le _ _
      _ = (N : ℝ) * Ptx := by
          rw [sum_normSq_steeringVec, sum_normSq_of_constraintC1 hw hPtx hN]
  calc (α / σSenSq) * ‖star (steeringVec N θ) ⬝ᵥ w‖ ^ 2
      ≤ (α / σSenSq) * ((N : ℝ) * Ptx) :=
        mul_le_mul_of_nonneg_left hcs (div_nonneg hα hσ)
    _ = α * (N : ℝ) * Ptx / σSenSq := by ring

/-- Upper bound `τ ≤ α * N * P_tx / σ_sen^2` on the guaranteed sensing SNR threshold under `C_1`
and `C_5` on a nonempty angle set `Θ`. -/
theorem tau_le_of_constraintC5 {N L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {w : Fin N → ℂ} (hw : ConstraintC1 (phaseMagnitude Ptx N) φ w)
    (hPtx : 0 ≤ Ptx) (hN : 0 < N) {α σSenSq : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σSenSq)
    {Θ : Set ℝ} (hΘ : Θ.Nonempty) {τ : ℝ} (hτ : ConstraintC5 α σSenSq Θ w τ) :
    τ ≤ α * (N : ℝ) * Ptx / σSenSq := by
  obtain ⟨θ, hθ⟩ := hΘ
  exact le_trans (hτ θ hθ) (sensingSNR_le_of_constraintC1 hw hPtx hN hα hσ θ)

/-- Interval separation for the canonical hierarchical weights: `ρ_com * f_com(μ)` is a natural
number at most `U`, while `ρ_sen * f_sen(τ) ∈ [0, 1 / 2]` (hence `< 1`). -/
theorem hierarchical_weights_interval_separation {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {w : Fin N → ℂ} {μ : Fin U → ℝ} {τ : ℝ}
    (hw : ConstraintC1 (phaseMagnitude Ptx N) φ w)
    (hμ : ConstraintC2 μ) (hτ4 : ConstraintC4 τ)
    {α σSenSq : ℝ} {Θ : Set ℝ} (hτ5 : ConstraintC5 α σSenSq Θ w τ)
    (hΘ : Θ.Nonempty) (hPtx : 0 ≤ Ptx) (hN : 0 < N) (hα : 0 ≤ α) (hσ : 0 ≤ σSenSq) :
    (∃ k : ℕ, k ≤ U ∧ hierarchicalCommWeight * commObj μ = (k : ℝ)) ∧
      (0 ≤ hierarchicalSenWeight σSenSq α N Ptx * senObj τ ∧
        hierarchicalSenWeight σSenSq α N Ptx * senObj τ ≤ 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := commObj_eq_natCast_of_constraintC2 hμ
    have hkLe : k ≤ U := by
      have : (k : ℝ) ≤ (U : ℝ) := hk ▸ commObj_le_of_constraintC2 hμ
      exact Nat.cast_le.mp this
    exact ⟨k, hkLe, by rw [hierarchicalCommWeight_eq, one_mul, hk]⟩
  · rw [hierarchicalSenWeight_apply, senObj_eq]
    have hWeight : 0 ≤ σSenSq / (2 * α * (N : ℝ) * Ptx) := by positivity
    exact mul_nonneg hWeight ((constraintC4_iff τ).mp hτ4)
  · rw [hierarchicalSenWeight_apply, senObj_eq]
    have hWeight : 0 ≤ σSenSq / (2 * α * (N : ℝ) * Ptx) := by positivity
    have hTau : τ ≤ α * (N : ℝ) * Ptx / σSenSq :=
      tau_le_of_constraintC5 hw hPtx hN hα hσ hΘ hτ5
    by_cases hZero : α = 0 ∨ σSenSq = 0 ∨ Ptx = 0
    · rcases hZero with rfl | rfl | rfl <;> simp
    · push Not at hZero
      rcases hZero with ⟨hα0, hσ0, hPtx0⟩
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      calc (σSenSq / (2 * α * (N : ℝ) * Ptx)) * τ
          ≤ (σSenSq / (2 * α * (N : ℝ) * Ptx)) * (α * (N : ℝ) * Ptx / σSenSq) :=
            mul_le_mul_of_nonneg_left hTau hWeight
        _ = 1 / 2 := by
            field_simp

/-- Interval separation for general weights `ρ_com ∈ ℕ` and
`0 ≤ ρ_sen < σ_sen^2 / (α N P_tx)`: `ρ_com * f_com(μ)` is a natural number and
`0 ≤ ρ_sen * f_sen(τ) < 1`. -/
theorem weights_interval_separation_of_lt {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {w : Fin N → ℂ} {μ : Fin U → ℝ} {τ : ℝ}
    (hw : ConstraintC1 (phaseMagnitude Ptx N) φ w)
    (hμ : ConstraintC2 μ) (hτ4 : ConstraintC4 τ)
    {α σSenSq : ℝ} {Θ : Set ℝ} (hτ5 : ConstraintC5 α σSenSq Θ w τ)
    (hΘ : Θ.Nonempty) (hPtx : 0 ≤ Ptx) (hN : 0 < N) (hα : 0 ≤ α) (hσ : 0 ≤ σSenSq)
    (ρCom : ℕ) {ρSen : ℝ} (hρSen0 : 0 ≤ ρSen)
    (hρSenLt : ρSen < σSenSq / (α * (N : ℝ) * Ptx)) :
    (∃ k : ℕ, k ≤ ρCom * U ∧ (ρCom : ℝ) * commObj μ = (k : ℝ)) ∧
      (0 ≤ ρSen * senObj τ ∧ ρSen * senObj τ < 1) := by
  refine ⟨?_, mul_nonneg hρSen0 ((constraintC4_iff τ).mp hτ4), ?_⟩
  · obtain ⟨m, hm⟩ := commObj_eq_natCast_of_constraintC2 hμ
    have hmLe : m ≤ U := Nat.cast_le.mp (hm ▸ commObj_le_of_constraintC2 hμ)
    exact ⟨ρCom * m, Nat.mul_le_mul_left ρCom hmLe, by rw [hm, Nat.cast_mul]⟩
  · rw [senObj_eq]
    have hDivPos : 0 < σSenSq / (α * (N : ℝ) * Ptx) := lt_of_le_of_lt hρSen0 hρSenLt
    have hDenNonneg : 0 ≤ α * (N : ℝ) * Ptx := by positivity
    have hσPos : 0 < σSenSq := by
      by_contra! hle
      have : σSenSq / (α * (N : ℝ) * Ptx) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hDenNonneg
      linarith
    have hDenPos : 0 < α * (N : ℝ) * Ptx := by
      by_contra! hle
      have : σSenSq / (α * (N : ℝ) * Ptx) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hσ hle
      linarith
    have hTau : τ ≤ α * (N : ℝ) * Ptx / σSenSq :=
      tau_le_of_constraintC5 hw hPtx hN hα hσ hΘ hτ5
    have hProd1 : ρSen * (α * (N : ℝ) * Ptx) < σSenSq := (lt_div_iff₀ hDenPos).mp hρSenLt
    have hProd2 : τ * σSenSq ≤ α * (N : ℝ) * Ptx := (le_div_iff₀ hσPos).mp hTau
    rcases eq_or_lt_of_le hρSen0 with rfl | hρSenPos
    · simp
    · have hMul : (ρSen * τ) * σSenSq < 1 * σSenSq := by
        calc (ρSen * τ) * σSenSq
            = ρSen * (τ * σSenSq) := by ring
          _ ≤ ρSen * (α * (N : ℝ) * Ptx) := mul_le_mul_of_nonneg_left hProd2 hρSen0
          _ < σSenSq := hProd1
          _ = 1 * σSenSq := (one_mul _).symm
      exact lt_of_mul_lt_mul_right hMul hσPos.le

private lemma lex_le_iff_of_natCast_and_unitInterval {k₁ k₂ : ℕ} {d₁ d₂ ρSen τ₁ τ₂ : ℝ}
    (h1 : d₁ = ρSen * τ₁) (h2 : d₂ = ρSen * τ₂)
    (hd10 : 0 ≤ d₁) (hd11 : d₁ < 1) (hd20 : 0 ≤ d₂) (hd21 : d₂ < 1)
    (hρ : 0 < ρSen) :
    (k₁ : ℝ) + d₁ ≤ (k₂ : ℝ) + d₂ ↔
      (k₁ : ℝ) < (k₂ : ℝ) ∨ ((k₁ : ℝ) = (k₂ : ℝ) ∧ τ₁ ≤ τ₂) := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hcast : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hlt
    have hstep : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    exact ⟨fun _ ↦ Or.inl hcast, fun _ ↦ by linarith⟩
  · simp only [lt_self_iff_false, true_and, false_or, add_le_add_iff_left, h1, h2]
    exact mul_le_mul_iff_right₀ hρ
  · have hcast : (k₂ : ℝ) < (k₁ : ℝ) := Nat.cast_lt.mpr hgt
    have hstep : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hnotle : ¬ ((k₁ : ℝ) + d₁ ≤ (k₂ : ℝ) + d₂) := by linarith
    have hnotlt : ¬ ((k₁ : ℝ) < (k₂ : ℝ)) := not_lt.mpr hcast.le
    have hnoteq : (k₁ : ℝ) ≠ (k₂ : ℝ) := hcast.ne'
    tauto

private lemma lex_lt_iff_of_natCast_and_unitInterval {k₁ k₂ : ℕ} {d₁ d₂ ρSen τ₁ τ₂ : ℝ}
    (h1 : d₁ = ρSen * τ₁) (h2 : d₂ = ρSen * τ₂)
    (hd10 : 0 ≤ d₁) (hd11 : d₁ < 1) (hd20 : 0 ≤ d₂) (hd21 : d₂ < 1)
    (hρ : 0 < ρSen) :
    (k₁ : ℝ) + d₁ < (k₂ : ℝ) + d₂ ↔
      (k₁ : ℝ) < (k₂ : ℝ) ∨ ((k₁ : ℝ) = (k₂ : ℝ) ∧ τ₁ < τ₂) := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hcast : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hlt
    have hstep : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    exact ⟨fun _ ↦ Or.inl hcast, fun _ ↦ by linarith⟩
  · simp only [lt_self_iff_false, true_and, false_or, add_lt_add_iff_left, h1, h2]
    exact mul_lt_mul_iff_right₀ hρ
  · have hcast : (k₂ : ℝ) < (k₁ : ℝ) := Nat.cast_lt.mpr hgt
    have hstep : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hnotlt1 : ¬ ((k₁ : ℝ) + d₁ < (k₂ : ℝ) + d₂) := by linarith
    have hnotlt2 : ¬ ((k₁ : ℝ) < (k₂ : ℝ)) := not_lt.mpr hcast.le
    have hnoteq : (k₁ : ℝ) ≠ (k₂ : ℝ) := hcast.ne'
    tauto

/-- Lexicographic order equivalence for general hierarchical weights `1 ≤ (ρ_com : ℕ)` and
`0 < ρ_sen < σ_sen^2 / (α N P_tx)`: comparing `tradeoffObj ρ_com ρ_sen` across two feasible
triples is equivalent to comparing `(commObj μ, τ)` lexicographically. -/
theorem tradeoffObj_le_iff_lex_of_lt {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ : Set ℝ}
    {w₁ w₂ : Fin N → ℂ} {μ₁ μ₂ : Fin U → ℝ} {τ₁ τ₂ : ℝ}
    (hf1 : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w₁ μ₁ τ₁)
    (hf2 : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w₂ μ₂ τ₂)
    (hΘ : Θ.Nonempty) (hPtx : 0 ≤ Ptx) (hN : 0 < N) (hα : 0 ≤ α) (hσ : 0 ≤ σSenSq)
    {ρCom : ℕ} (hρCom : 1 ≤ ρCom) {ρSen : ℝ} (hρSenPos : 0 < ρSen)
    (hρSenLt : ρSen < σSenSq / (α * (N : ℝ) * Ptx)) :
    tradeoffObj (ρCom : ℝ) ρSen μ₁ τ₁ ≤ tradeoffObj (ρCom : ℝ) ρSen μ₂ τ₂ ↔
      commObj μ₁ < commObj μ₂ ∨ (commObj μ₁ = commObj μ₂ ∧ τ₁ ≤ τ₂) := by
  obtain ⟨m₁, hm₁⟩ := commObj_eq_natCast_of_constraintC2 hf1.2.1
  obtain ⟨m₂, hm₂⟩ := commObj_eq_natCast_of_constraintC2 hf2.2.1
  obtain ⟨_, hd10, hd11⟩ := weights_interval_separation_of_lt hf1.1 hf1.2.1 hf1.2.2.2.1
    hf1.2.2.2.2 hΘ hPtx hN hα hσ ρCom hρSenPos.le hρSenLt
  obtain ⟨_, hd20, hd21⟩ := weights_interval_separation_of_lt hf2.1 hf2.2.1 hf2.2.2.2.1
    hf2.2.2.2.2 hΘ hPtx hN hα hσ ρCom hρSenPos.le hρSenLt
  rw [senObj_eq] at hd10 hd11 hd20 hd21
  have h1 : (ρCom : ℝ) * commObj μ₁ = ((ρCom * m₁ : ℕ) : ℝ) := by rw [hm₁, Nat.cast_mul]
  have h2 : (ρCom : ℝ) * commObj μ₂ = ((ρCom * m₂ : ℕ) : ℝ) := by rw [hm₂, Nat.cast_mul]
  have hρComPos : (0 : ℝ) < (ρCom : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hρCom)
  rw [tradeoffObj_eq, senObj_eq, h1, tradeoffObj_eq, senObj_eq, h2,
    lex_le_iff_of_natCast_and_unitInterval rfl rfl hd10 hd11 hd20 hd21 hρSenPos,
    ← h1, ← h2, mul_lt_mul_iff_right₀ hρComPos, mul_right_inj' hρComPos.ne']

/-- Strict lexicographic order equivalence for general hierarchical weights `1 ≤ (ρ_com : ℕ)` and
`0 < ρ_sen < σ_sen^2 / (α N P_tx)`. -/
theorem tradeoffObj_lt_iff_lex_of_lt {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ : Set ℝ}
    {w₁ w₂ : Fin N → ℂ} {μ₁ μ₂ : Fin U → ℝ} {τ₁ τ₂ : ℝ}
    (hf1 : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w₁ μ₁ τ₁)
    (hf2 : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w₂ μ₂ τ₂)
    (hΘ : Θ.Nonempty) (hPtx : 0 ≤ Ptx) (hN : 0 < N) (hα : 0 ≤ α) (hσ : 0 ≤ σSenSq)
    {ρCom : ℕ} (hρCom : 1 ≤ ρCom) {ρSen : ℝ} (hρSenPos : 0 < ρSen)
    (hρSenLt : ρSen < σSenSq / (α * (N : ℝ) * Ptx)) :
    tradeoffObj (ρCom : ℝ) ρSen μ₁ τ₁ < tradeoffObj (ρCom : ℝ) ρSen μ₂ τ₂ ↔
      commObj μ₁ < commObj μ₂ ∨ (commObj μ₁ = commObj μ₂ ∧ τ₁ < τ₂) := by
  obtain ⟨m₁, hm₁⟩ := commObj_eq_natCast_of_constraintC2 hf1.2.1
  obtain ⟨m₂, hm₂⟩ := commObj_eq_natCast_of_constraintC2 hf2.2.1
  obtain ⟨_, hd10, hd11⟩ := weights_interval_separation_of_lt hf1.1 hf1.2.1 hf1.2.2.2.1
    hf1.2.2.2.2 hΘ hPtx hN hα hσ ρCom hρSenPos.le hρSenLt
  obtain ⟨_, hd20, hd21⟩ := weights_interval_separation_of_lt hf2.1 hf2.2.1 hf2.2.2.2.1
    hf2.2.2.2.2 hΘ hPtx hN hα hσ ρCom hρSenPos.le hρSenLt
  rw [senObj_eq] at hd10 hd11 hd20 hd21
  have h1 : (ρCom : ℝ) * commObj μ₁ = ((ρCom * m₁ : ℕ) : ℝ) := by rw [hm₁, Nat.cast_mul]
  have h2 : (ρCom : ℝ) * commObj μ₂ = ((ρCom * m₂ : ℕ) : ℝ) := by rw [hm₂, Nat.cast_mul]
  have hρComPos : (0 : ℝ) < (ρCom : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hρCom)
  rw [tradeoffObj_eq, senObj_eq, h1, tradeoffObj_eq, senObj_eq, h2,
    lex_lt_iff_of_natCast_and_unitInterval rfl rfl hd10 hd11 hd20 hd21 hρSenPos,
    ← h1, ← h2, mul_lt_mul_iff_right₀ hρComPos, mul_right_inj' hρComPos.ne']

private lemma hierarchicalSenWeight_pos_and_lt {σSenSq α : ℝ} {N : ℕ} {Ptx : ℝ}
    (hPtx : 0 < Ptx) (hN : 0 < N) (hα : 0 < α) (hσ : 0 < σSenSq) :
    0 < hierarchicalSenWeight σSenSq α N Ptx ∧
      hierarchicalSenWeight σSenSq α N Ptx < σSenSq / (α * (N : ℝ) * Ptx) := by
  rw [hierarchicalSenWeight_apply]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hDen1 : 0 < α * (N : ℝ) * Ptx := by positivity
  have hDen2 : 0 < 2 * α * (N : ℝ) * Ptx := by positivity
  refine ⟨div_pos hσ hDen2, ?_⟩
  rw [div_lt_div_iff₀ hDen2 hDen1]
  nlinarith

/-- Lexicographic order equivalence under the canonical hierarchical weights
`ρ_com = 1` and `ρ_sen = σ_sen^2 / (2 α N P_tx)`: comparing `tradeoffObj` across any two
feasible triples is equivalent to comparing `(commObj μ, τ)` lexicographically. -/
theorem tradeoffObj_le_iff_lex {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ : Set ℝ}
    {w₁ w₂ : Fin N → ℂ} {μ₁ μ₂ : Fin U → ℝ} {τ₁ τ₂ : ℝ}
    (hf1 : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w₁ μ₁ τ₁)
    (hf2 : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w₂ μ₂ τ₂)
    (hΘ : Θ.Nonempty) (hPtx : 0 < Ptx) (hN : 0 < N) (hα : 0 < α) (hσ : 0 < σSenSq) :
    tradeoffObj hierarchicalCommWeight (hierarchicalSenWeight σSenSq α N Ptx) μ₁ τ₁ ≤
      tradeoffObj hierarchicalCommWeight (hierarchicalSenWeight σSenSq α N Ptx) μ₂ τ₂ ↔
      commObj μ₁ < commObj μ₂ ∨ (commObj μ₁ = commObj μ₂ ∧ τ₁ ≤ τ₂) := by
  obtain ⟨hPos, hLt⟩ := hierarchicalSenWeight_pos_and_lt hPtx hN hα hσ
  have h1 : hierarchicalCommWeight = ((1 : ℕ) : ℝ) := by simp
  rw [h1]
  exact tradeoffObj_le_iff_lex_of_lt hf1 hf2 hΘ hPtx.le hN hα.le hσ.le (le_refl 1) hPos hLt

/-- Strict lexicographic order equivalence under the canonical hierarchical weights
`ρ_com = 1` and `ρ_sen = σ_sen^2 / (2 α N P_tx)`. -/
theorem tradeoffObj_lt_iff_lex {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ : Set ℝ}
    {w₁ w₂ : Fin N → ℂ} {μ₁ μ₂ : Fin U → ℝ} {τ₁ τ₂ : ℝ}
    (hf1 : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w₁ μ₁ τ₁)
    (hf2 : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w₂ μ₂ τ₂)
    (hΘ : Θ.Nonempty) (hPtx : 0 < Ptx) (hN : 0 < N) (hα : 0 < α) (hσ : 0 < σSenSq) :
    tradeoffObj hierarchicalCommWeight (hierarchicalSenWeight σSenSq α N Ptx) μ₁ τ₁ <
      tradeoffObj hierarchicalCommWeight (hierarchicalSenWeight σSenSq α N Ptx) μ₂ τ₂ ↔
      commObj μ₁ < commObj μ₂ ∨ (commObj μ₁ = commObj μ₂ ∧ τ₁ < τ₂) := by
  obtain ⟨hPos, hLt⟩ := hierarchicalSenWeight_pos_and_lt hPtx hN hα hσ
  have h1 : hierarchicalCommWeight = ((1 : ℕ) : ℝ) := by simp
  rw [h1]
  exact tradeoffObj_lt_iff_lex_of_lt hf1 hf2 hΘ hPtx.le hN hα.le hσ.le (le_refl 1) hPos hLt

/-- Global optimality under general hierarchical weights `1 ≤ (ρ_com : ℕ)` and
`0 < ρ_sen < σ_sen^2 / (α N P_tx)` is equivalent to two-tier lexicographic optimality:
maximizing `commObj` first, then maximizing `senObj τ` among max-communication feasible
solutions. -/
theorem isOptimalP_iff_lex_of_lt {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ : Set ℝ}
    (hΘ : Θ.Nonempty) (hPtx : 0 ≤ Ptx) (hN : 0 < N) (hα : 0 ≤ α) (hσ : 0 ≤ σSenSq)
    {ρCom : ℕ} (hρCom : 1 ≤ ρCom) {ρSen : ℝ} (hρSenPos : 0 < ρSen)
    (hρSenLt : ρSen < σSenSq / (α * (N : ℝ) * Ptx))
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ (ρCom : ℝ) ρSen w μ τ ↔
      IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ ∧
      (∀ w' μ' τ', IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w' μ' τ' →
        commObj μ' ≤ commObj μ) ∧
      (∀ w' μ' τ', IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w' μ' τ' →
        commObj μ' = commObj μ → senObj τ' ≤ senObj τ) := by
  rw [isOptimalP_iff]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · intro hOpt
    refine ⟨fun w' μ' τ' hf' ↦ ?_, fun w' μ' τ' hf' hEq ↦ ?_⟩
    · rcases (tradeoffObj_le_iff_lex_of_lt hf' hf hΘ hPtx hN hα hσ hρCom hρSenPos hρSenLt).mp
        (hOpt w' μ' τ' hf') with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    · rcases (tradeoffObj_le_iff_lex_of_lt hf' hf hΘ hPtx hN hα hσ hρCom hρSenPos hρSenLt).mp
        (hOpt w' μ' τ' hf') with hlt | ⟨_, hle⟩
      · exact absurd hEq hlt.ne
      · exact hle
  · rintro ⟨hTier1, hTier2⟩ w' μ' τ' hf'
    refine (tradeoffObj_le_iff_lex_of_lt hf' hf hΘ hPtx hN hα hσ hρCom hρSenPos hρSenLt).mpr ?_
    rcases lt_or_eq_of_le (hTier1 w' μ' τ' hf') with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hTier2 w' μ' τ' hf' heq⟩

/-- Global optimality under the canonical hierarchical weights `ρ_com = 1` and
`ρ_sen = σ_sen^2 / (2 α N P_tx)` is equivalent to two-tier lexicographic optimality:
maximizing `commObj` first, then maximizing `senObj τ` among max-communication feasible
solutions. -/
theorem isOptimalP_hierarchical_iff_lex {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ : Set ℝ}
    (hΘ : Θ.Nonempty) (hPtx : 0 < Ptx) (hN : 0 < N) (hα : 0 < α) (hσ : 0 < σSenSq)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ
        hierarchicalCommWeight (hierarchicalSenWeight σSenSq α N Ptx) w μ τ ↔
      IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ ∧
      (∀ w' μ' τ', IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w' μ' τ' →
        commObj μ' ≤ commObj μ) ∧
      (∀ w' μ' τ', IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w' μ' τ' →
        commObj μ' = commObj μ → senObj τ' ≤ senObj τ) := by
  obtain ⟨hPos, hLt⟩ := hierarchicalSenWeight_pos_and_lt hPtx hN hα hσ
  have h1 : hierarchicalCommWeight = ((1 : ℕ) : ℝ) := by simp
  rw [h1]
  exact isOptimalP_iff_lex_of_lt hΘ hPtx.le hN hα.le hσ.le (le_refl 1) hPos hLt w μ τ

/-- Global attainment of the multicast ISAC problem: whenever `0 < L`, `Θ` is nonempty and
finite, and `0 ≤ σ_com^2`, `0 ≤ α`, `0 ≤ σ_sen^2`, `0 ≤ ρ_sen`, there exists a globally optimal
feasible triple `(w, μ, τ)`. -/
theorem exists_isOptimalP {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ)
    (h : Fin U → Fin N → ℂ) (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (ρCom ρSen : ℝ)
    (hL : 0 < L) (hΘne : Θ.Nonempty) (hΘfin : Θ.Finite)
    (hσCom : 0 ≤ σComSq) (hα : 0 ≤ α) (hσSen : 0 ≤ σSenSq) (hρSen : 0 ≤ ρSen) :
    ∃ w μ τ, IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ := by
  classical
  let δ := phaseMagnitude Ptx N
  let wOf : (Fin N → Fin L) → (Fin N → ℂ) := fun idx n ↦ constellationVec δ φ (idx n)
  let μOf : (Fin U → Bool) → (Fin U → ℝ) := fun b u ↦ if b u then 1 else 0
  have hwC1 : ∀ idx : Fin N → Fin L, ConstraintC1 δ φ (wOf idx) :=
    fun idx n ↦ ⟨idx n, rfl⟩
  have hμC2 : ∀ b : Fin U → Bool, ConstraintC2 (μOf b) := fun b ↦ by
    rw [constraintC2_iff]
    intro u
    by_cases hbu : b u <;> simp [μOf, hbu]
  let ΘFin : Finset ℝ := hΘfin.toFinset
  have hΘFinNe : ΘFin.Nonempty := (Set.Finite.toFinset_nonempty hΘfin).mpr hΘne
  have hMinExists : ∀ w : Fin N → ℂ,
      ∃ θ₀ ∈ Θ, ∀ θ ∈ Θ, sensingSNR α σSenSq θ₀ w ≤ sensingSNR α σSenSq θ w := by
    intro w
    obtain ⟨θ₀, hθ₀Mem, hθ₀Min⟩ :=
      Finset.exists_min_image ΘFin (fun θ ↦ sensingSNR α σSenSq θ w) hΘFinNe
    exact ⟨θ₀, (hΘfin.mem_toFinset).mp hθ₀Mem,
      fun θ hθ ↦ hθ₀Min θ ((hΘfin.mem_toFinset).mpr hθ)⟩
  let θMin : (Fin N → ℂ) → ℝ := fun w ↦ Classical.choose (hMinExists w)
  have hθMinMem : ∀ w : Fin N → ℂ, θMin w ∈ Θ :=
    fun w ↦ (Classical.choose_spec (hMinExists w)).1
  have hθMinLe : ∀ w : Fin N → ℂ, ∀ θ ∈ Θ,
      sensingSNR α σSenSq (θMin w) w ≤ sensingSNR α σSenSq θ w :=
    fun w ↦ (Classical.choose_spec (hMinExists w)).2
  let τOf : (Fin N → ℂ) → ℝ := fun w ↦ sensingSNR α σSenSq (θMin w) w
  have hτC4 : ∀ w : Fin N → ℂ, ConstraintC4 (τOf w) :=
    fun w ↦ sensingSNR_nonneg hα hσSen (θMin w) w
  have hτC5 : ∀ w : Fin N → ℂ, ConstraintC5 α σSenSq Θ w (τOf w) :=
    fun w ↦ hθMinLe w
  let F : Finset ((Fin N → Fin L) × (Fin U → Bool)) :=
    Finset.univ.filter fun p ↦ ConstraintC3 h σComSq Γth (wOf p.1) (μOf p.2)
  have hFne : F.Nonempty := by
    refine ⟨(fun _ ↦ ⟨0, hL⟩, fun _ ↦ false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro u
    simp only [μOf, Bool.false_eq_true, ↓reduceIte, zero_mul]
    exact commSNR_nonneg (h u) _ hσCom
  obtain ⟨pStar, hpStarMem, hpStarMax⟩ :=
    Finset.exists_max_image F (fun p ↦ tradeoffObj ρCom ρSen (μOf p.2) (τOf (wOf p.1))) hFne
  have hpStarC3 : ConstraintC3 h σComSq Γth (wOf pStar.1) (μOf pStar.2) :=
    (Finset.mem_filter.mp hpStarMem).2
  refine ⟨wOf pStar.1, μOf pStar.2, τOf (wOf pStar.1), ?_, ?_⟩
  · exact ⟨hwC1 pStar.1, hμC2 pStar.2, hpStarC3, hτC4 (wOf pStar.1), hτC5 (wOf pStar.1)⟩
  · rintro w' μ' τ' ⟨hw'1, hμ'2, hw'3, _, hw'5⟩
    have hexIdx : ∀ n : Fin N, ∃ l : Fin L, constellationVec δ φ l = w' n := hw'1
    let idx' : Fin N → Fin L := fun n ↦ Classical.choose (hexIdx n)
    have hw'Eq : wOf idx' = w' := funext fun n ↦ Classical.choose_spec (hexIdx n)
    let b' : Fin U → Bool := fun u ↦ decide (μ' u = 1)
    have hμ'Eq : μOf b' = μ' := by
      ext u
      rcases (constraintC2_iff μ').mp hμ'2 u with h0 | h1
      · simp [μOf, b', h0]
      · simp [μOf, b', h1]
    have hp'Mem : (idx', b') ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [hw'Eq, hμ'Eq] using hw'3
    have hτ'Le : τ' ≤ τOf w' := hw'5 (θMin w') (hθMinMem w')
    calc tradeoffObj ρCom ρSen μ' τ'
        = ρCom * commObj (μOf b') + ρSen * τ' := by rw [tradeoffObj_eq, senObj_eq, hμ'Eq]
      _ ≤ ρCom * commObj (μOf b') + ρSen * τOf (wOf idx') := by
          rw [hw'Eq]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hτ'Le hρSen) _
      _ = tradeoffObj ρCom ρSen (μOf b') (τOf (wOf idx')) := rfl
      _ ≤ tradeoffObj ρCom ρSen (μOf pStar.2) (τOf (wOf pStar.1)) :=
          hpStarMax (idx', b') hp'Mem

/-- Non-degenerate benchmark witness demonstrating joint consistency of all problem constraints
and hierarchical optimality hypotheses on a 2-antenna, 2-user, 2-phase, 3-angle-sample ISAC
instance with one admitted user (`f_com(μ) = 1`) and strictly positive sensing SNR (`τ = 4`). -/
theorem exists_isOptimalP_benchmark_witness :
    let Θ : Set ℝ := angleUncertaintySet (Real.pi / 2) 0 3
    let φ : Fin 2 → ℝ := ![0, Real.pi]
    let h : Fin 2 → Fin 2 → ℂ := ![ ![1, 1], ![1, -1] ]
    (0 < (2 : ℕ)) ∧ Θ.Nonempty ∧ Θ.Finite ∧ (0 < (2 : ℝ)) ∧ (0 < (1 : ℝ)) ∧
      ∃ w μ τ,
        IsOptimalP (2 : ℝ) φ h 1 4 1 1 Θ
          hierarchicalCommWeight (hierarchicalSenWeight 1 1 2 2) w μ τ ∧
        commObj μ = 1 ∧ τ = 4 := by
  intro Θ φ h
  have hC : 0 < 3 := by decide
  have hΘne : Θ.Nonempty := angleUncertaintySet_nonempty (Real.pi / 2) 0 hC
  have hΘfin : Θ.Finite := angleUncertaintySet_finite (Real.pi / 2) 0 3
  have hΘeq : Θ = {Real.pi / 2} := angleUncertaintySet_zero_delta (Real.pi / 2) hC
  refine ⟨by decide, hΘne, hΘfin, by norm_num, by norm_num, ?_⟩
  let w : Fin 2 → ℂ := ![1, 1]
  let μ : Fin 2 → ℝ := ![1, 0]
  let τ : ℝ := 4
  refine ⟨w, μ, τ, ?_, ?_, rfl⟩
  · have hDelta : phaseMagnitude 2 2 = 1 := by
      rw [phaseMagnitude_def]
      norm_num
    have hwC1 : ConstraintC1 (phaseMagnitude 2 2) φ w := by
      rw [constraintC1_iff, hDelta]
      intro n
      refine ⟨0, ?_⟩
      fin_cases n <;> simp [constellationVec_apply, φ, w]
    have hμC2 : ConstraintC2 μ := by
      rw [constraintC2_iff]
      intro u
      fin_cases u <;> simp [μ]
    have hwC3 : ConstraintC3 h 1 4 w μ := by
      rw [constraintC3_iff]
      intro u
      rw [commSNR_eq_normSq_div, dotProduct, Fin.sum_univ_two]
      fin_cases u <;> dsimp only [Pi.star_apply]
      · change μ 0 * 4 ≤ ‖star (h 0 0) * w 0 + star (h 0 1) * w 1‖ ^ 2 / 1
        have hdot : star (h 0 0) * w 0 + star (h 0 1) * w 1 = (2 : ℂ) := by
          simp [h, w]
          norm_num
        rw [hdot]
        norm_num [μ]
      · change μ 1 * 4 ≤ ‖star (h 1 0) * w 0 + star (h 1 1) * w 1‖ ^ 2 / 1
        have hdot : star (h 1 0) * w 0 + star (h 1 1) * w 1 = 0 := by
          simp [h, w]
        rw [hdot]
        norm_num [μ]
    have hτC4 : ConstraintC4 τ := by norm_num [τ]
    have hτC5 : ConstraintC5 1 1 Θ w τ := by
      rw [constraintC5_iff, hΘeq]
      intro θ' hθ'
      rw [Set.mem_singleton_iff] at hθ'
      subst hθ'
      rw [sensingSNR_eq_mul_normSq, dotProduct, Fin.sum_univ_two]
      dsimp only [Pi.star_apply]
      have hdot :
          star (steeringVec 2 (Real.pi / 2) 0) * w 0 +
            star (steeringVec 2 (Real.pi / 2) 1) * w 1 = (2 : ℂ) := by
        simp [steeringVec_apply, Real.cos_pi_div_two, w]
        norm_num
      rw [hdot]
      norm_num [τ]
    have hFeas : IsFeasibleP 2 φ h 1 4 1 1 Θ w μ τ :=
      ⟨hwC1, hμC2, hwC3, hτC4, hτC5⟩
    refine (isOptimalP_hierarchical_iff_lex hΘne (by norm_num) (by decide)
      (by norm_num) (by norm_num) w μ τ).mpr ⟨hFeas, ?_, ?_⟩
    · rintro w' μ' τ' ⟨hw'1, hμ'2, hw'3, _, _⟩
      rw [constraintC1_iff, hDelta] at hw'1
      have hEntry : ∀ n : Fin 2, w' n = 1 ∨ w' n = -1 := fun n ↦ by
        rcases hw'1 n with ⟨l, hl⟩
        fin_cases l
        · left
          simpa [constellationVec_apply, φ] using hl.symm
        · right
          have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
            rw [mul_comm]
            exact Complex.exp_pi_mul_I
          simpa [constellationVec_apply, φ, hexp] using hl.symm
      have hμ0Le : μ' 0 ≤ 1 := ((Optimization.isBinaryVec_iff.mp
        ((constraintC2_def μ').mp hμ'2)) 0).le_one
      have hμ1Le : μ' 1 ≤ 1 := ((Optimization.isBinaryVec_iff.mp
        ((constraintC2_def μ').mp hμ'2)) 1).le_one
      have hZeroDot : ∀ u : Fin 2, star (h u) ⬝ᵥ w' = 0 → μ' u ≤ 0 := fun u hdot ↦ by
        have hc3 := (constraintC3_iff h 1 4 w' μ').mp hw'3 u
        rw [commSNR_eq_normSq_div, hdot] at hc3
        norm_num at hc3
        linarith
      have hcommLe : commObj μ' ≤ 1 := by
        rw [commObj_eq, Fin.sum_univ_two]
        rcases hEntry 0 with h0 | h0 <;> rcases hEntry 1 with h1 | h1
        · have hmu1 : μ' 1 ≤ 0 := hZeroDot 1 (by
            rw [dotProduct, Fin.sum_univ_two]
            simp [h, h0, h1])
          linarith
        · have hmu0 : μ' 0 ≤ 0 := hZeroDot 0 (by
            rw [dotProduct, Fin.sum_univ_two]
            simp [h, h0, h1])
          linarith
        · have hmu0 : μ' 0 ≤ 0 := hZeroDot 0 (by
            rw [dotProduct, Fin.sum_univ_two]
            simp [h, h0, h1])
          linarith
        · have hmu1 : μ' 1 ≤ 0 := hZeroDot 1 (by
            rw [dotProduct, Fin.sum_univ_two]
            simp [h, h0, h1])
          linarith
      have hcommEq : commObj μ = 1 := by
        rw [commObj_eq, Fin.sum_univ_two]
        norm_num [μ]
      linarith
    · rintro w' μ' τ' ⟨hw'1, _, _, _, hw'5⟩ _
      have hBound := tau_le_of_constraintC5 hw'1 (by norm_num) (by decide)
        (by norm_num) (by norm_num) hΘne hw'5
      rw [senObj_eq, senObj_eq]
      calc τ' ≤ 1 * ((2 : ℕ) : ℝ) * 2 / 1 := hBound
        _ = τ := by norm_num [τ]
  · rw [commObj_eq, Fin.sum_univ_two]
    norm_num [μ]

end ProblemFormulationAndHierarchy

end Papers.arxiv_2501_00201
