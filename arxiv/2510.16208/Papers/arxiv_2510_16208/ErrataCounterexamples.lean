module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16208.Defs
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2510.16208v1`

This module constructs self-contained counterexamples on canonical probability and matrix carriers
documenting two statement discrepancies in `arXiv:2510.16208v1`:

1. **Martingale concentration without conditional centering**: Under the constant full filtration
   `ℱ_t = ⊤` on `(ℝ, rademacherMeasure)`, the identically equal Rademacher sequences
   `η_t(ω) = (ω)` and `x_t(ω) = (ω)` in `ℝ^1` satisfy unconditional zero mean, `1`-sub-Gaussianity
   in every unit direction, adaptedness `η_t ∈ ℱ_t` and predictability `x_t ∈ ℱ_{t-1}`, and almost
   sure unit norm `‖x_t‖_2 ≤ 1`, yet at `T = 4` and `δ = 1 / 2` their inner-product sum equals `4`
   almost surely while `√(8 log 4) < 4`, so the concentration event has probability `0 < 1 - δ`.
2. **Commit-phase regret bound missing `√L` Cauchy–Schwarz factor**: On a `1 × 1` Schur-stable
   linear system `(A, B, C) = (1/4, 1/100, 1/100)` with `ρ = 1/2`, `L = 9`, `H = 5`, `T = 25`, and
   `ε = 3`, shifting each of the `9` Markov blocks by `+1` produces Frobenius estimation error
   `‖G - Ĝ‖_F = 3 = ε`, while every commit-phase maximizer `u^π ∈ {-1, +1}^{(25 - 5) × 1}` of
   `(1 / 2) uᵀ Ŝ u` incurs third regret term `R_{3,T}` strictly exceeding the unscaled bound
   `2 p (T - H) (ε + κ^2 γ_L)`.

## Main declarations

* `Papers.arxiv_2510_16208.freedmanCounterexampleVec`
* `Papers.arxiv_2510_16208.freedman_unconditional_counterexample`
* `Papers.arxiv_2510_16208.regretCounterexampleA`,
  `Papers.arxiv_2510_16208.regretCounterexampleB`,
  `Papers.arxiv_2510_16208.regretCounterexampleC`,
  `Papers.arxiv_2510_16208.regretCounterexampleGhat`,
  `Papers.arxiv_2510_16208.regretCounterexampleOnes`
* `Papers.arxiv_2510_16208.prop_regret_bc_unscaled_counterexample`

## Source correspondence

* `supplement.tex` (`arXiv:2510.16208v1`): `\label{lem:freedman}`
  (lines 222–227).
* `main.tex` (`arXiv:2510.16208v1`): `\label{prop:regret-b-c}`
  (lines 385–392) and `supplement.tex` (lines 783–790, 838–840).

## Formalization Notes

1. In `supplement.tex` `\label{lem:freedman}`, `η_t` is stated only to be unconditionally zero-mean
   and `σ^2`-sub-Gaussian rather than conditionally centered and sub-Gaussian given `ℱ_{t-1}`;
   `freedman_unconditional_counterexample` refutes the unconditioned statement.
2. In `main.tex` `\label{prop:regret-b-c}` (`supplement.tex` line 839), the sum of Frobenius norms
   of the `L` lag blocks of `G - Ĝ` is equated with `‖G - Ĝ‖_F` instead of bounded via
   Cauchy–Schwarz by `√L ‖G - Ĝ‖_F`; `prop_regret_bc_unscaled_counterexample` refutes the unscaled
   inequality for `L = 9`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace Papers.arxiv_2510_16208

/-! ### 1. Counterexample to Unconditional Sub-Gaussian Martingale Concentration -/

/-- One-dimensional constant-in-time process `ω ↦ (fun _ : Fin 1 ↦ ω)` on `Ω = ℝ`. -/
def freedmanCounterexampleVec (_t : ℕ) (ω : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ ω

theorem freedmanCounterexampleVec_def (t : ℕ) (ω : ℝ) :
    freedmanCounterexampleVec t ω = fun _ ↦ ω := by rfl

@[simp]
theorem freedmanCounterexampleVec_apply (t : ℕ) (ω : ℝ) (i : Fin 1) :
    freedmanCounterexampleVec t ω i = ω := by rfl

private lemma ae_mem_Icc_rademacherMeasure :
    ∀ᵐ ω ∂TauCeti.Probability.rademacherMeasure, ω ∈ Icc (-1 : ℝ) 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    Measure.map_id] with ω hω
  rcases hω with rfl | rfl <;> constructor <;> norm_num

private lemma hasSubgaussianMGF_id_rademacherMeasure :
    HasSubgaussianMGF (fun ω : ℝ ↦ ω) 1 TauCeti.Probability.rademacherMeasure := by
  have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := TauCeti.Probability.rademacherMeasure) (X := fun ω : ℝ ↦ ω) (a := -1) (b := 1)
    measurable_id.aemeasurable ae_mem_Icc_rademacherMeasure
    TauCeti.Probability.integral_id_rademacherMeasure
  have hpar : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
    ext
    simp
    norm_num
  rwa [hpar] at h

private lemma norm_toLp_fin_one_sq (u : Fin 1 → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u 0 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private lemma sqrt_eight_mul_log_four_lt_four :
    (1 : ℝ) * 1 * Real.sqrt (2 * 4 * Real.log (2 / (1 / 2 : ℝ))) < 4 := by
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
    have h4 : (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith
  have harg : 2 * 4 * Real.log (2 / (1 / 2 : ℝ)) < 4 ^ 2 := by linarith
  have hsqrt : Real.sqrt (2 * 4 * Real.log (2 / (1 / 2 : ℝ))) < Real.sqrt (4 ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) harg
  rw [Real.sqrt_sq (by positivity)] at hsqrt
  linarith

/-- On `Ω = ℝ` equipped with `μ = TauCeti.Probability.rademacherMeasure` and the constant full
filtration `ℱ_t = ⊤`, the `ℝ^1`-valued sequences `η_t(ω) = (ω)` and `x_t(ω) = (ω)` satisfy every
unconditional hypothesis (probability measure, `ℱ_t`-measurability, zero mean, `1`-sub-Gaussian
MGF along all unit vectors and identity covariance proxy, `ℱ_{t-1}`-measurability, and almost sure
Euclidean norm bound `‖x_t‖_2 ≤ 1`), yet at `T = 4` and `δ = 1 / 2` the concentration event
`{|∑_{t=1}^4 x_tᵀ η_t| ≤ √(8 log 4)}` has `μ`-probability `0 < 1 - δ`. -/
theorem freedman_unconditional_counterexample :
    let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) := ⊤
    let η : ℕ → ℝ → Fin 1 → ℝ := freedmanCounterexampleVec
    let x : ℕ → ℝ → Fin 1 → ℝ := freedmanCounterexampleVec
    IsProbabilityMeasure μ ∧
      (∀ t ≥ 1, Measurable[ℱ t] (η t)) ∧
      (∀ t ≥ 1, ∀ i : Fin 1, Integrable (fun ω ↦ η t ω i) μ ∧ ∫ ω, η t ω i ∂μ = 0) ∧
      (∀ t ≥ 1, HasSubgaussianCovProxy (η t) (1 : Matrix (Fin 1) (Fin 1) ℝ) μ) ∧
      (∀ t ≥ 1, ∀ u : Fin 1 → ℝ, ‖WithLp.toLp 2 u‖ = 1 →
        HasSubgaussianMGF (fun ω ↦ dotProduct u (η t ω)) 1 μ) ∧
      (∀ t ≥ 1, Measurable[ℱ (t - 1)] (x t)) ∧
      (∀ t ≥ 1, ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (x t ω)‖ ≤ 1) ∧
      (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      1 ≤ (4 : ℕ) ∧
      μ.real {ω : ℝ |
        |∑ t ∈ Icc 1 4, dotProduct (x t ω) (η t ω)| ≤
          1 * 1 * Real.sqrt (2 * 4 * Real.log (2 / (1 / 2 : ℝ)))} = 0 ∧
      μ.real {ω : ℝ |
        |∑ t ∈ Icc 1 4, dotProduct (x t ω) (η t ω)| ≤
          1 * 1 * Real.sqrt (2 * 4 * Real.log (2 / (1 / 2 : ℝ)))} < 1 - (1 / 2 : ℝ) := by
  dsimp only
  have hmeas : ∀ t : ℕ, Measurable (freedmanCounterexampleVec t) :=
    fun _ ↦ Measurable.of_eval fun _ ↦ measurable_id
  have hsubg_vec : ∀ (t : ℕ) (v : Fin 1 → ℝ),
      HasSubgaussianMGF (fun ω ↦ dotProduct v (freedmanCounterexampleVec t ω))
        (Real.toNNReal (quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) v))
        TauCeti.Probability.rademacherMeasure := by
    intro t v
    have hcm := hasSubgaussianMGF_id_rademacherMeasure.const_mul (v 0)
    have hdot : (fun ω : ℝ ↦ dotProduct v (freedmanCounterexampleVec t ω)) =
        fun ω : ℝ ↦ v 0 * ω := by
      ext ω
      simp [dotProduct]
    have hqf : quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v 0 ^ 2 := by
      simp [quadForm_def, dotProduct, sq]
    have hpar : Real.toNNReal (quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) v) =
        ⟨v 0 ^ 2, sq_nonneg (v 0)⟩ * (1 : ℝ≥0) := by
      ext
      rw [Real.coe_toNNReal _ (by rw [hqf]; exact sq_nonneg _), hqf]
      exact (mul_one (v 0 ^ 2)).symm
    rwa [hdot, hpar]
  have hprob : TauCeti.Probability.rademacherMeasure.real {ω : ℝ |
      |∑ t ∈ Icc 1 4,
          dotProduct (freedmanCounterexampleVec t ω) (freedmanCounterexampleVec t ω)| ≤
        1 * 1 * Real.sqrt (2 * 4 * Real.log (2 / (1 / 2 : ℝ)))} = 0 := by
    set S : Set ℝ := {ω : ℝ |
      |∑ t ∈ Icc 1 4,
          dotProduct (freedmanCounterexampleVec t ω) (freedmanCounterexampleVec t ω)| ≤
        1 * 1 * Real.sqrt (2 * 4 * Real.log (2 / (1 / 2 : ℝ)))}
    have hnot_neg : (-1 : ℝ) ∉ S := by
      simp only [S, Set.mem_ofPred_eq, dotProduct, freedmanCounterexampleVec_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hsum : (∑ _t ∈ Icc (1 : ℕ) 4, (-1 : ℝ) * (-1)) = 4 := by norm_num
      rw [hsum, abs_of_pos (by positivity)]
      exact not_le.mpr sqrt_eight_mul_log_four_lt_four
    have hnot_pos : (1 : ℝ) ∉ S := by
      simp only [S, Set.mem_ofPred_eq, dotProduct, freedmanCounterexampleVec_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hsum : (∑ _t ∈ Icc (1 : ℕ) 4, (1 : ℝ) * 1) = 4 := by norm_num
      rw [hsum, abs_of_pos (by positivity)]
      exact not_le.mpr sqrt_eight_mul_log_four_lt_four
    have hzero : TauCeti.Probability.rademacherMeasure S = 0 := by
      rw [TauCeti.Probability.rademacherMeasure_eq]
      simp [hnot_neg, hnot_pos]
    simp [Measure.real, hzero]
  refine ⟨inferInstance, fun t _ ↦ hmeas t, ?_, ?_, ?_, fun t _ ↦ hmeas (t - 1), ?_,
    ⟨by norm_num, by norm_num⟩, by decide, hprob, by linarith⟩
  · intro t _ i
    exact ⟨TauCeti.Probability.integrable_rademacherMeasure id,
      TauCeti.Probability.integral_id_rademacherMeasure⟩
  · intro t _
    exact hasSubgaussianCovProxy_def _ _ _ |>.mpr
      ⟨Matrix.PosSemidef.one, (hmeas t).aemeasurable, hsubg_vec t⟩
  · intro t _ u hu
    have hsq : u 0 ^ 2 = 1 := by
      rw [← norm_toLp_fin_one_sq, hu, one_pow]
    have hpar : Real.toNNReal (quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) u) = 1 := by
      ext
      simp [quadForm_def, dotProduct, ← sq, hsq]
    simpa [hpar] using hsubg_vec t u
  · intro t _
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with ω hω
    have hsq : ‖WithLp.toLp 2 (freedmanCounterexampleVec t ω)‖ ^ 2 = 1 := by
      rw [norm_toLp_fin_one_sq]
      rcases hω with rfl | rfl <;> norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (freedmanCounterexampleVec t ω))]

/-! ### 2. Counterexample to Unscaled Commit-Phase Regret Bound (`L = 9`) -/

/-- One-dimensional Schur-stable transition matrix `A = [1 / 4]` on `Fin 1`. -/
def regretCounterexampleA : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 4

theorem regretCounterexampleA_def :
    regretCounterexampleA = Matrix.of fun _ _ ↦ 1 / 4 := by rfl

@[simp]
theorem regretCounterexampleA_apply (i j : Fin 1) :
    regretCounterexampleA i j = 1 / 4 := by rfl

/-- One-dimensional input matrix `B = [1 / 100]` on `Fin 1`. -/
def regretCounterexampleB : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 100

theorem regretCounterexampleB_def :
    regretCounterexampleB = Matrix.of fun _ _ ↦ 1 / 100 := by rfl

@[simp]
theorem regretCounterexampleB_apply (i j : Fin 1) :
    regretCounterexampleB i j = 1 / 100 := by rfl

/-- One-dimensional output matrix `C = [1 / 100]` on `Fin 1`. -/
def regretCounterexampleC : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 100

theorem regretCounterexampleC_def :
    regretCounterexampleC = Matrix.of fun _ _ ↦ 1 / 100 := by rfl

@[simp]
theorem regretCounterexampleC_apply (i j : Fin 1) :
    regretCounterexampleC i j = 1 / 100 := by rfl

/-- Perturbed Markov parameter matrix `Ĝ = G + 1_{1 × 9}` shifting each of the `9` blocks by `1`. -/
def regretCounterexampleGhat : Matrix (Fin 1) (Fin 9 × Fin 1) ℝ :=
  markovParamMatrix regretCounterexampleA regretCounterexampleB regretCounterexampleC 9 +
    Matrix.of fun _ _ ↦ 1

theorem regretCounterexampleGhat_def :
    regretCounterexampleGhat =
      markovParamMatrix regretCounterexampleA regretCounterexampleB regretCounterexampleC 9 +
        Matrix.of fun _ _ ↦ 1 := by rfl

@[simp]
theorem regretCounterexampleGhat_apply (a : Fin 1) (kb : Fin 9 × Fin 1) :
    regretCounterexampleGhat a kb =
      markovParamMatrix regretCounterexampleA regretCounterexampleB regretCounterexampleC 9 a kb +
        1 := by rfl

/-- All-ones commit-phase vertex vector `u = (1, ..., 1) ∈ {-1, +1}^{(25 - 5) × 1}`. -/
def regretCounterexampleOnes : Fin (25 - 5) × Fin 1 → ℝ :=
  fun _ ↦ 1

theorem regretCounterexampleOnes_def :
    regretCounterexampleOnes = fun _ ↦ 1 := by rfl

@[simp]
theorem regretCounterexampleOnes_apply (ia : Fin (25 - 5) × Fin 1) :
    regretCounterexampleOnes ia = 1 := by rfl

private lemma fin_one_matrix_eq_diagonal (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M = Matrix.diagonal (fun _ : Fin 1 ↦ M 0 0) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.diagonal_apply_eq]

private lemma l2_opNorm_fin_one_const (c : ℝ) (hc : 0 ≤ c) :
    ‖(Matrix.of fun _ _ : Fin 1 ↦ c)‖ = c := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦ c
  change ‖M‖ = c
  rw [fin_one_matrix_eq_diagonal M, Matrix.l2_opNorm_diagonal]
  simp [M, Pi.norm_def, Real.norm_eq_abs, abs_of_nonneg hc]

private lemma regretCounterexampleA_pow (k : ℕ) :
    regretCounterexampleA ^ k = Matrix.of fun _ _ : Fin 1 ↦ (1 / 4 : ℝ) ^ k := by
  rw [fin_one_matrix_eq_diagonal regretCounterexampleA, Matrix.diagonal_pow]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

/-- The `1 × 1` matrix `regretCounterexampleA = [1 / 4]` is Schur-stable. -/
theorem regretCounterexampleA_isSchurStable : regretCounterexampleA.IsSchurStable := by
  have heq : regretCounterexampleA = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  rw [heq]
  exact Matrix.isSchurStable_smul_one (by norm_num)

/-- Exact spectral radius `ρ(regretCounterexampleA) = 1 / 4`. -/
theorem realSpectralRadius_regretCounterexampleA_eq :
    realSpectralRadius regretCounterexampleA = 1 / 4 := by
  rw [realSpectralRadius_def]
  have hmap : regretCounterexampleA.map Complex.ofRealHom =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 4 : ℂ)) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  have hspec : spectrum ℂ (regretCounterexampleA.map Complex.ofRealHom) = {(1 / 4 : ℂ)} := by
    rw [hmap, spectrum_diagonal]
    ext z
    simp
  have hsr : spectralRadius ℂ (regretCounterexampleA.map Complex.ofRealHom) =
      (‖(1 / 4 : ℂ)‖₊ : ℝ≥0∞) := by
    rw [spectralRadius, quasispectrum_eq_spectrum_union_zero ℂ, hspec]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
    · rcases hz with rfl | rfl
      · exact le_rfl
      · simp
    · exact le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) (Or.inl rfl)
  rw [hsr]
  have hnn : ‖(1 / 4 : ℂ)‖₊ = (1 / 4 : ℝ≥0) := by
    ext
    simp
  rw [hnn]
  norm_num

/-- Strict spectral-radius inequality `ρ(regretCounterexampleA) < 1 / 2`. -/
theorem realSpectralRadius_regretCounterexampleA_lt_half :
    realSpectralRadius regretCounterexampleA < 1 / 2 := by
  rw [realSpectralRadius_regretCounterexampleA_eq]
  norm_num

/-- Operator norm `‖regretCounterexampleB‖ = 1 / 100`. -/
theorem norm_regretCounterexampleB : ‖regretCounterexampleB‖ = 1 / 100 :=
  l2_opNorm_fin_one_const (1 / 100) (by positivity)

/-- Operator norm `‖regretCounterexampleC‖ = 1 / 100`. -/
theorem norm_regretCounterexampleC : ‖regretCounterexampleC‖ = 1 / 100 :=
  l2_opNorm_fin_one_const (1 / 100) (by positivity)

/-- Finite Gelfand stability bound `φ(regretCounterexampleA, 1 / 2) ≤ 1 / 2`. -/
theorem phiGelfand_regretCounterexampleA_le :
    phiGelfand regretCounterexampleA (1 / 2) ≤ 1 / 2 := by
  rw [phiGelfand_def]
  refine csSup_le ⟨‖regretCounterexampleA ^ 1‖ / (1 / 2 : ℝ) ^ 1, 1, le_rfl, rfl⟩ ?_
  rintro y ⟨k, hk, rfl⟩
  rw [regretCounterexampleA_pow, l2_opNorm_fin_one_const ((1 / 4 : ℝ) ^ k) (by positivity)]
  have hquot : (1 / 4 : ℝ) ^ k / (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
    rw [← div_pow]
    norm_num
  rw [hquot]
  simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk

/-- Frobenius estimation error `‖G - regretCounterexampleGhat‖_F = 3`. -/
theorem frobeniusNorm_markovParamMatrix_sub_regretCounterexampleGhat :
    (markovParamMatrix regretCounterexampleA regretCounterexampleB regretCounterexampleC 9 -
      regretCounterexampleGhat).matrixFrobNorm = 3 := by
  rw [Matrix.matrixFrobNorm_def]
  have hsum : (∑ a : Fin 1, ∑ kb : Fin 9 × Fin 1,
      ‖(markovParamMatrix regretCounterexampleA regretCounterexampleB regretCounterexampleC 9 -
        regretCounterexampleGhat) a kb‖ ^ 2) = 3 ^ 2 := by
    simp [regretCounterexampleGhat]
    norm_num
  rw [hsum, Real.sqrt_sq (by positivity)]

/-- Membership of `regretCounterexampleOnes` in `vertexSet (Fin (25 - 5) × Fin 1)`. -/
theorem regretCounterexampleOnes_mem_vertexSet :
    regretCounterexampleOnes ∈ vertexSet (Fin (25 - 5) × Fin 1) := by
  rw [mem_vertexSet_iff]
  intro _
  exact Or.inr rfl

private lemma markovBlock_regretCounterexample_apply (k : ℕ) (a b : Fin 1) :
    markovBlock regretCounterexampleA regretCounterexampleB regretCounterexampleC k a b =
      (1 / 10000 : ℝ) * (1 / 4 : ℝ) ^ k := by
  rw [markovBlock_def, regretCounterexampleA_pow]
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp [Matrix.mul_apply]
  ring

private lemma estToeplitzM_regretCounterexample_nonneg (ia jb : Fin (25 - 5) × Fin 1) :
    0 ≤ estToeplitzM regretCounterexampleGhat (25 - 5) ia jb := by
  rcases ia with ⟨i, a⟩
  rcases jb with ⟨j, b⟩
  rw [estToeplitzM_apply]
  split_ifs with hij hlag
  · rw [regretCounterexampleGhat_apply, markovParamMatrix_apply,
      markovBlock_regretCounterexample_apply]
    positivity
  · exact le_rfl
  · exact le_rfl

private lemma estSymmToeplitzS_regretCounterexample_nonneg (ia jb : Fin (25 - 5) × Fin 1) :
    0 ≤ estSymmToeplitzS regretCounterexampleGhat (25 - 5) ia jb := by
  rw [estSymmToeplitzS_def, Matrix.add_apply, Matrix.transpose_apply]
  exact add_nonneg (estToeplitzM_regretCounterexample_nonneg ia jb)
    (estToeplitzM_regretCounterexample_nonneg jb ia)

/-- The all-ones vector `regretCounterexampleOnes` globally maximizes the commit-phase objective
`(1 / 2) uᵀ Ŝ u` over `vertexSet (Fin (25 - 5) × Fin 1)`. -/
theorem isMaxOn_regretCounterexampleOnes :
    ∀ v ∈ vertexSet (Fin (25 - 5) × Fin 1),
      (1 / 2 : ℝ) * quadForm (estSymmToeplitzS regretCounterexampleGhat (25 - 5)) v ≤
        (1 / 2 : ℝ) *
          quadForm (estSymmToeplitzS regretCounterexampleGhat (25 - 5))
            regretCounterexampleOnes := by
  intro v hv
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [quadForm_eq_sum, quadForm_eq_sum]
  refine Finset.sum_le_sum fun ia _ ↦ Finset.sum_le_sum fun jb _ ↦ ?_
  have hprod : v ia * v jb ≤ 1 := by
    rcases (mem_vertexSet_iff.mp hv) ia with ha | ha <;>
      rcases (mem_vertexSet_iff.mp hv) jb with hb | hb <;>
      simp [ha, hb]
  have hnn := estSymmToeplitzS_regretCounterexample_nonneg ia jb
  rw [regretCounterexampleOnes_apply, regretCounterexampleOnes_apply]
  nlinarith

private lemma quadForm_estSymmToeplitzS_ones_ge :
    198 ≤ quadForm (estSymmToeplitzS regretCounterexampleGhat (25 - 5))
      regretCounterexampleOnes := by
  rw [estSymmToeplitzS_def, quadForm_add_left, quadForm_transpose]
  suffices hM : 99 ≤
      quadForm (estToeplitzM regretCounterexampleGhat (25 - 5)) regretCounterexampleOnes by
    linarith
  rw [quadForm_eq_sum]
  let embFun : Fin 11 × Fin 9 → (Fin (25 - 5) × Fin 1) × (Fin (25 - 5) × Fin 1) :=
    fun kd ↦ ((⟨kd.1.1, by omega⟩, 0), (⟨kd.1.1 + kd.2.1 + 1, by omega⟩, 0))
  have hemb_inj : Function.Injective embFun := by
    rintro ⟨⟨k₁, hk₁⟩, ⟨d₁, hd₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨d₂, hd₂⟩⟩ h
    simp only [embFun, Prod.mk.injEq, Fin.mk.injEq] at h
    rw [Prod.mk.injEq, Fin.mk.injEq, Fin.mk.injEq]
    have hk_eq : k₁ = k₂ := h.1.1
    have hd_sum : k₁ + d₁ + 1 = k₂ + d₂ + 1 := h.2.1
    exact ⟨hk_eq, by omega⟩
  let emb : Fin 11 × Fin 9 ↪ (Fin (25 - 5) × Fin 1) × (Fin (25 - 5) × Fin 1) :=
    ⟨embFun, hemb_inj⟩
  have hsum_pair :
      (∑ ia : Fin (25 - 5) × Fin 1, ∑ jb : Fin (25 - 5) × Fin 1,
        regretCounterexampleOnes ia *
          estToeplitzM regretCounterexampleGhat (25 - 5) ia jb *
          regretCounterexampleOnes jb) =
      ∑ p : (Fin (25 - 5) × Fin 1) × (Fin (25 - 5) × Fin 1),
        estToeplitzM regretCounterexampleGhat (25 - 5) p.1 p.2 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp
  rw [hsum_pair]
  have hsub : (Finset.univ.map emb).sum
      (fun p ↦ estToeplitzM regretCounterexampleGhat (25 - 5) p.1 p.2) ≤
      ∑ p : (Fin (25 - 5) × Fin 1) × (Fin (25 - 5) × Fin 1),
        estToeplitzM regretCounterexampleGhat (25 - 5) p.1 p.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ ↦ estToeplitzM_regretCounterexample_nonneg p.1 p.2
  refine le_trans ?_ hsub
  rw [Finset.sum_map]
  have h1 : ∀ kd ∈ (Finset.univ : Finset (Fin 11 × Fin 9)),
      (1 : ℝ) ≤ estToeplitzM regretCounterexampleGhat (25 - 5) (emb kd).1 (emb kd).2 := by
    rintro ⟨⟨k, hk⟩, ⟨d, hd⟩⟩ _
    change (1 : ℝ) ≤ estToeplitzM regretCounterexampleGhat (25 - 5)
      (⟨k, by omega⟩, 0) (⟨k + d + 1, by omega⟩, 0)
    rw [estToeplitzM_apply]
    have hlt : k < k + d + 1 := by omega
    have hlag : (k + d + 1) - k - 1 < 9 := by omega
    simp only [hlt, hlag, ↓reduceIte, ↓reduceDIte]
    rw [regretCounterexampleGhat_apply, markovParamMatrix_apply,
      markovBlock_regretCounterexample_apply]
    have hpow : 0 ≤ (1 / 10000 : ℝ) * (1 / 4 : ℝ) ^ ((k + d + 1) - k - 1) := by positivity
    linarith
  have hcard : ((Finset.univ : Finset (Fin 11 × Fin 9)).sum fun _ ↦ (1 : ℝ)) = 99 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num
  exact hcard ▸ Finset.sum_le_sum h1

private lemma quadForm_symmToeplitzS_le_two_div_twentyFive
    {u : Fin (25 - 5) × Fin 1 → ℝ} (hu : u ∈ vertexSet (Fin (25 - 5) × Fin 1)) :
    quadForm
      (symmToeplitzS regretCounterexampleA regretCounterexampleB regretCounterexampleC (25 - 5))
      u ≤ 2 / 25 := by
  rw [symmToeplitzS_def, quadForm_add_left, quadForm_transpose]
  suffices hM : quadForm
      (blockToeplitzM regretCounterexampleA regretCounterexampleB regretCounterexampleC (25 - 5))
      u ≤ 1 / 25 by linarith
  rw [quadForm_eq_sum]
  have hterm : ∀ (ia jb : Fin (25 - 5) × Fin 1),
      u ia * blockToeplitzM regretCounterexampleA regretCounterexampleB regretCounterexampleC
          (25 - 5) ia jb * u jb ≤ 1 / 10000 := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    rw [blockToeplitzM_apply]
    split_ifs with hij
    · rw [markovBlock_regretCounterexample_apply]
      have hpow : (1 / 4 : ℝ) ^ ((j : ℕ) - (i : ℕ) - 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (by norm_num)
      have habs : |u (i, a) * u (j, b)| = 1 := by
        rcases (mem_vertexSet_iff.mp hu) (i, a) with ha | ha <;>
          rcases (mem_vertexSet_iff.mp hu) (j, b) with hb | hb <;>
          simp [ha, hb]
      have hle_one : u (i, a) * u (j, b) ≤ 1 := by linarith [le_abs_self (u (i, a) * u (j, b))]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4) ((j : ℕ) - (i : ℕ) - 1)]
    · simp
  calc ∑ ia : Fin (25 - 5) × Fin 1, ∑ jb : Fin (25 - 5) × Fin 1,
        u ia * blockToeplitzM regretCounterexampleA regretCounterexampleB regretCounterexampleC
          (25 - 5) ia jb * u jb
      ≤ ∑ _ia : Fin (25 - 5) × Fin 1, ∑ _jb : Fin (25 - 5) × Fin 1, (1 / 10000 : ℝ) :=
        Finset.sum_le_sum fun ia _ ↦ Finset.sum_le_sum fun jb _ ↦ hterm ia jb
    _ = 1 / 25 := by
        simp
        norm_num

/-- On the Schur-stable `1 × 1` system `(regretCounterexampleA, regretCounterexampleB,
regretCounterexampleC)` with `ρ = 1 / 2 ∈ (ρ(A), 1)`, `L = 9`, `H = 5`, `T = 25`, and `ε = 3`,
the Frobenius error satisfies `‖G - Ĝ‖_F = 3 ≤ ε`, yet for **every** commit-phase maximizer
`uPi ∈ vertexSet (Fin (25 - 5) × Fin 1)` of `(1 / 2) uᵀ Ŝ u` (inhabited by
`regretCounterexampleOnes`), the third regret term `regretR3` (and hence `max R_{2,T} R_{3,T}` for
every `uTilde`) strictly exceeds the unscaled quantity `2 p (T - H) (ε + κ^2 γ_L)`. -/
theorem prop_regret_bc_unscaled_counterexample :
    let A := regretCounterexampleA
    let B := regretCounterexampleB
    let C := regretCounterexampleC
    let Ghat := regretCounterexampleGhat
    let ρ : ℝ := 1 / 2
    let ε : ℝ := 3
    A.IsSchurStable ∧
      realSpectralRadius A < ρ ∧
      ρ < 1 ∧
      0 < ε ∧
      (markovParamMatrix A B C 9 - Ghat).matrixFrobNorm ≤ ε ∧
      regretCounterexampleOnes ∈ vertexSet (Fin (25 - 5) × Fin 1) ∧
      (∀ v ∈ vertexSet (Fin (25 - 5) × Fin 1),
        (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (25 - 5)) v ≤
          (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (25 - 5)) regretCounterexampleOnes) ∧
      ∀ uPi ∈ vertexSet (Fin (25 - 5) × Fin 1),
        (∀ v ∈ vertexSet (Fin (25 - 5) × Fin 1),
          (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (25 - 5)) v ≤
            (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (25 - 5)) uPi) →
        2 * (1 : ℝ) * ((25 : ℝ) - 5) *
            (ε + (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ 9 / (1 - ρ))) <
          regretR3 A B C Ghat 25 5 uPi ∧
        ∀ uTilde : Fin (25 - 5) × Fin 1 → ℝ,
          2 * (1 : ℝ) * ((25 : ℝ) - 5) *
              (ε + (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ 9 / (1 - ρ))) <
            max (regretR2 A B C Ghat 25 5 uTilde uPi) (regretR3 A B C Ghat 25 5 uPi) := by
  dsimp only
  refine ⟨regretCounterexampleA_isSchurStable, realSpectralRadius_regretCounterexampleA_lt_half,
    by norm_num, by norm_num,
    le_of_eq frobeniusNorm_markovParamMatrix_sub_regretCounterexampleGhat,
    regretCounterexampleOnes_mem_vertexSet, isMaxOn_regretCounterexampleOnes, ?_⟩
  intro uPi huPi hmax
  have hquad_ge :
      198 ≤ quadForm (estSymmToeplitzS regretCounterexampleGhat (25 - 5)) uPi := by
    have h1 := hmax regretCounterexampleOnes regretCounterexampleOnes_mem_vertexSet
    linarith [quadForm_estSymmToeplitzS_ones_ge]
  have hquad_S := quadForm_symmToeplitzS_le_two_div_twentyFive huPi
  have hr3 : 197 < regretR3 regretCounterexampleA regretCounterexampleB regretCounterexampleC
      regretCounterexampleGhat 25 5 uPi := by
    rw [regretR3_def, quadForm_sub_left]
    linarith
  have hlhs : 2 * (1 : ℝ) * ((25 : ℝ) - 5) *
      (3 + (max ‖regretCounterexampleB‖ ‖regretCounterexampleC‖) ^ 2 *
        (phiGelfand regretCounterexampleA (1 / 2) * (1 / 2 : ℝ) ^ 9 / (1 - (1 / 2 : ℝ)))) ≤
      121 := by
    rw [norm_regretCounterexampleB, norm_regretCounterexampleC, max_self]
    have hphi := phiGelfand_regretCounterexampleA_le
    have hpow : (1 / 2 : ℝ) ^ 9 / (1 - (1 / 2 : ℝ)) = 1 / 256 := by norm_num
    rw [mul_div_assoc, hpow]
    linarith
  have hlt : 2 * (1 : ℝ) * ((25 : ℝ) - 5) *
      (3 + (max ‖regretCounterexampleB‖ ‖regretCounterexampleC‖) ^ 2 *
        (phiGelfand regretCounterexampleA (1 / 2) * (1 / 2 : ℝ) ^ 9 / (1 - (1 / 2 : ℝ)))) <
      regretR3 regretCounterexampleA regretCounterexampleB regretCounterexampleC
        regretCounterexampleGhat 25 5 uPi := by linarith
  exact ⟨hlt, fun uTilde ↦ hlt.trans_le (le_max_right _ _)⟩

end Papers.arxiv_2510_16208
