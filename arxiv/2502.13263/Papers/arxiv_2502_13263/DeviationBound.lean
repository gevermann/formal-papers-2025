module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjoerd Dirksen, Felix Krahmer, Patricia
   Römer, Palina Salanevich, "Spectral method for low-dose Poisson and Bernoulli phase
   retrieval", arXiv:2502.13263 (v1), https://arxiv.org/abs/2502.13263. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13263.Models

import Papers.arxiv_2502_13263.ExpectedMatrix
import Papers.arxiv_2502_13263.PoissonMaxBound
import Papers.arxiv_2502_13263.TruncatedMatrixBernstein
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Spectral Matrix Operator-Norm Deviation Bounds

This module formalizes Lemma `l: deviation_bound` (Section 3, lines 483–739 of
`arXiv:2502.13263v1`) under standard Lean axioms, establishing operator-norm concentration
`‖Y - 𝔼[Y]‖` of the empirical spectral matrix
`Y = (1 / m) ∑ i, y_i • a_i a_iᵀ` in the sample regime `m ≥ n log n` for any `β > 1` under
both the low-dose Poisson and Bernoulli phase retrieval observation models.

## Main declarations

- `Papers.arxiv_2502_13263.deviation_bound_poisson`:
  Lemma `\label{l: deviation_bound}` (Poisson model): for `m ≥ n log n` and `β > 1`, there exist
  constants `C_β, C'_β, c_β > 0` depending only on `β` such that with probability at least
  `1 - n ^ (-β) - m * exp (-c_β * n) - m ^ (-β)`,
  `‖Y - expectedPoissonMatrix x‖ ≤ C_β * (‖x‖ ^ 2 + C'_β) * log m * √(log n) * √(n / m)`.
- `Papers.arxiv_2502_13263.deviation_bound_bernoulli`:
  Lemma `\label{l: deviation_bound}` (Bernoulli model): for `m ≥ n log n` and `β > 1`, there exist
  constants `C_β, c_β > 0` depending only on `β` such that with probability at least
  `1 - n ^ (-β) - m * exp (-c_β * n)`,
  `‖Y - expectedBernoulliMatrix x‖ ≤ C_β * √(log n) * √(n / m)`.

## Source correspondence

- `spectral_method_for_poisson_and_bernoulli_PR.tex`:
  - Section 3, Lemma `\label{l: deviation_bound}` (lines 483–739):
    `deviation_bound_poisson`, `deviation_bound_bernoulli`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13263

open MeasureTheory ProbabilityTheory Real
open scoped Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### Main deviation bounds (Lemma `\label{l: deviation_bound}`) -/

section DeviationBounds

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := (Real.exp_one_lt_d9).trans (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hlt

private lemma two_le_m_and_n_le_m {m n : ℕ} (hn : 2 ≤ n)
    (hm : (n : ℝ) * Real.log n ≤ m) : 2 ≤ m ∧ n ≤ m := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlogn : (1 / 2 : ℝ) < Real.log n :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  by_cases hn2 : n = 2
  · subst hn2
    have hm2' : 2 * Real.log 2 ≤ (m : ℝ) := by norm_num at hm; exact hm
    have hm_gt1 : (1 : ℝ) < m := by nlinarith
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
      linarith
    exact ⟨hm2, hm2⟩
  · have hn3 : 3 ≤ n := by omega
    have hexp1 : Real.exp 1 < 3 := (Real.exp_one_lt_d9).trans (by norm_num)
    have hlog3 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1
    have hlogn1 : 1 < Real.log n :=
      hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
    have hnm : (n : ℝ) ≤ m := by nlinarith
    have hnm_nat : n ≤ m := by exact_mod_cast hnm
    exact ⟨by omega, hnm_nat⟩

private lemma two_mul_n_mul_exp_bernstein_le {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 1 < β) :
    2 * (n : ℝ) * Real.exp (-(((4 * (β + 2)) ^ 2 / 2) /
      (2 + 4 * (4 * (β + 2)) / 3) * Real.log n)) ≤ (n : ℝ) ^ (-β) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  set C₁ : ℝ := 4 * (β + 2)
  have hratio : β + 2 ≤ (C₁ ^ 2 / 2) / (2 + 4 * C₁ / 3) := by
    rw [le_div_iff₀ (by dsimp only [C₁]; positivity)]
    dsimp only [C₁]
    nlinarith
  have hexp_le : Real.exp (-((C₁ ^ 2 / 2) / (2 + 4 * C₁ / 3) * Real.log n)) ≤
      (n : ℝ) ^ (-(β + 2)) := by
    calc
      Real.exp (-((C₁ ^ 2 / 2) / (2 + 4 * C₁ / 3) * Real.log n))
          ≤ Real.exp (-((β + 2) * Real.log n)) :=
            Real.exp_le_exp.mpr (by nlinarith)
      _ = (n : ℝ) ^ (-(β + 2)) := by rw [Real.rpow_def_of_pos hn_pos]; ring_nf
  have hrpow_split : 2 * (n : ℝ) * (n : ℝ) ^ (-(β + 2)) = (2 / (n : ℝ)) * (n : ℝ) ^ (-β) := by
    have h1 : (n : ℝ) * (n : ℝ) ^ (-(β + 2)) = (n : ℝ)⁻¹ * (n : ℝ) ^ (-β) := by
      calc
        (n : ℝ) * (n : ℝ) ^ (-(β + 2))
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(β + 2)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + -(β + 2)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ ((-1 : ℝ) + -β) := by congr 1; ring
        _ = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-β) := Real.rpow_add hn_pos _ _
        _ = (n : ℝ)⁻¹ * (n : ℝ) ^ (-β) := by rw [Real.rpow_neg_one]
    calc
      2 * (n : ℝ) * (n : ℝ) ^ (-(β + 2))
          = 2 * ((n : ℝ) * (n : ℝ) ^ (-(β + 2))) := by ring
      _ = 2 * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-β)) := by rw [h1]
      _ = (2 / (n : ℝ)) * (n : ℝ) ^ (-β) := by ring
  calc
    2 * (n : ℝ) * Real.exp (-((C₁ ^ 2 / 2) / (2 + 4 * C₁ / 3) * Real.log n))
        ≤ 2 * (n : ℝ) * (n : ℝ) ^ (-(β + 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (2 / (n : ℝ)) * (n : ℝ) ^ (-β) := hrpow_split
    _ ≤ 1 * (n : ℝ) ^ (-β) := by
          gcongr
          rw [div_le_one hn_pos]; exact hn2
    _ = (n : ℝ) ^ (-β) := one_mul _

private lemma exp_neg_sub_linear_le {a : ℝ} (ha : 0 < a) {t : ℝ} (_ht : 0 ≤ t) :
    t * Real.exp (-a * t) ≤ 1 / a := by
  have h1 : a * t + 1 ≤ Real.exp (a * t) := by
    linarith [Real.add_one_le_exp (a * t)]
  have hexp_inv : Real.exp (-a * t) = (Real.exp (a * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
  nlinarith

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma sqrtn_le_self {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_le_left hn_pos.le]
  nlinarith

private lemma bernstein_tail_bound {n : ℕ} (hn : 2 ≤ n) {β C₁ B t v : ℝ}
    (hβ : 1 < β) (hC₁ : C₁ = 4 * (β + 2)) (hB_pos : 0 < B) (_ht_pos : 0 < t)
    (hv_pos : 0 < v) (hlogn_pos : 0 < Real.log n)
    (hnum : t ^ 2 / 2 = (C₁ ^ 2 / 2) * B ^ 2 * Real.log n * v)
    (hden_pos : 0 < 2 * B ^ 2 * v + (4 * B * v) * t / 3)
    (hden : 2 * B ^ 2 * v + (4 * B * v) * t / 3 ≤ (2 + 4 * C₁ / 3) * B ^ 2 * v) :
    2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / (2 * B ^ 2 * v + (4 * B * v) * t / 3)) ≤
      (n : ℝ) ^ (-β) := by
  have hC₁_pos : 0 < C₁ := by linarith
  have hexp_arg : ((C₁ ^ 2 / 2) / (2 + 4 * C₁ / 3)) * Real.log n ≤
      (t ^ 2 / 2) / (2 * B ^ 2 * v + (4 * B * v) * t / 3) := by
    rw [hnum]
    calc
      ((C₁ ^ 2 / 2) / (2 + 4 * C₁ / 3)) * Real.log n
          = ((C₁ ^ 2 / 2) * B ^ 2 * Real.log n * v) / ((2 + 4 * C₁ / 3) * B ^ 2 * v) := by
              field_simp
      _ ≤ ((C₁ ^ 2 / 2) * B ^ 2 * Real.log n * v) / (2 * B ^ 2 * v + (4 * B * v) * t / 3) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden
  calc
    2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / (2 * B ^ 2 * v + (4 * B * v) * t / 3))
        ≤ 2 * (n : ℝ) * Real.exp (-(((C₁ ^ 2 / 2) / (2 + 4 * C₁ / 3)) * Real.log n)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div, neg_le_neg_iff]
          exact hexp_arg
    _ ≤ (n : ℝ) ^ (-β) := by
          rw [hC₁]
          exact two_mul_n_mul_exp_bernstein_le hn hβ

private lemma integral_finset_sum_univ {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {f : Fin m → Ω → E} (hf : ∀ i, Integrable (f i) P) :
    ∫ ω, ∑ i : Fin m, f i ω ∂P = ∑ i : Fin m, ∫ ω, f i ω ∂P := by
  have hint : ∀ s : Finset (Fin m), Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  suffices h : ∀ s : Finset (Fin m), ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a) (hint s), ih]

private lemma continuous_norm_spectralMatrix_sub {m n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun ω' : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦
      ‖spectralMatrix (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) - M‖) := by
  have hvec : Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦
      Matrix.vecMulVec a.ofLp a.ofLp) := by
    change Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦ fun j k ↦ a.ofLp j * a.ofLp k)
    refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
    exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))
  have hsum : ∀ s : Finset (Fin m), Continuous (fun ω' : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∑ i ∈ s, (ω' i).2 • Matrix.vecMulVec (ω' i).1.ofLp (ω' i).1.ofLp) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_snd.comp (continuous_apply a)).smul
        (hvec.comp (continuous_fst.comp (continuous_apply a)))).add ih
  have hmat : Continuous (fun ω' : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦
      spectralMatrix (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2)) := by
    simp_rw [spectralMatrix_def]
    exact (hsum Finset.univ).const_smul (m : ℝ)⁻¹
  exact continuous_norm.comp (hmat.sub continuous_const)

/-- Lemma `\label{l: deviation_bound}` (Bernoulli model, Section 3, lines 483–498 of
`arXiv:2502.13263v1`): for `m ≥ n log n` and `β > 1`, there exist constants `C_β, c_β > 0`
depending only on `β` such that with probability at least `1 - n ^ (-β) - m * exp (-c_β * n)`,
`‖Y - expectedBernoulliMatrix x‖ ≤ C_β * √(log n) * √(n / m)`. -/
theorem deviation_bound_bernoulli {β : ℝ} (hβ : 1 < β) :
    ∃ C_β c_β : ℝ, 0 < C_β ∧ 0 < c_β ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
        (_hm : (n : ℝ) * Real.log n ≤ m)
        {x : EuclideanSpace ℝ (Fin n)} {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
        {y : Fin m → Ω → ℝ},
        IsBernoulliPhaseRetrieval P x a y →
        1 - (n : ℝ) ^ (-β) - (m : ℝ) * Real.exp (-c_β * n) ≤
          P.real {ω | ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
            expectedBernoulliMatrix x‖ ≤
            C_β * Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)} := by
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  let c₁ : ℝ := (Real.sqrt 2 - 1) ^ 2 / 2
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]
    have : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hsqrt2_gt
    positivity
  let c_β : ℝ := c₁ / 4
  have hc_β_pos : 0 < c_β := by dsimp only [c_β]; positivity
  let C₁ : ℝ := 4 * (β + 2)
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  let K_bias : ℝ := 2 * (1 / (3 * c₁ / 8)) / Real.sqrt (Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK_pos : 0 < K_bias := by dsimp only [K_bias]; positivity
  let C_β : ℝ := 2 * C₁ + 2 * K_bias
  refine ⟨C_β, c_β, by positivity, hc_β_pos, ?_⟩
  intro Ω _ P m n hm x a y h
  have := h.isProbabilityMeasure
  let R : ℝ := C_β * Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)
  let Bad₀ : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) :=
    {ω' | R < ‖spectralMatrix (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) -
      expectedBernoulliMatrix x‖}
  have hBad₀_meas : MeasurableSet Bad₀ :=
    measurableSet_lt measurable_const (continuous_norm_spectralMatrix_sub _).measurable
  have hlaw : HasLaw (fun ω i ↦ (a i ω, y i ω)) (bernoulliSampleLaw m n x) P :=
    (isBernoulliPhaseRetrieval_def P x a y).mp h
  let Bad : Set Ω := (fun ω i ↦ (a i ω, y i ω)) ⁻¹' Bad₀
  have hBad_compl_eq : P.real Badᶜ = 1 - P.real Bad := by
    have h1 : P.real Badᶜ = (bernoulliSampleLaw m n x).real Bad₀ᶜ := by
      have hpre : Badᶜ = (fun ω i ↦ (a i ω, y i ω)) ⁻¹' Bad₀ᶜ := rfl
      rw [hpre, Measure.real_def, Measure.real_def, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBad₀_meas.compl]
    have h2 : P.real Bad = (bernoulliSampleLaw m n x).real Bad₀ := by
      rw [Measure.real_def, Measure.real_def, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBad₀_meas]
    have hsum : (bernoulliSampleLaw m n x).real Bad₀ +
        (bernoulliSampleLaw m n x).real Bad₀ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hBad₀_meas]
      simp [Measure.real_def]
    linarith
  have hcompl_eq : {ω | ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
      expectedBernoulliMatrix x‖ ≤ R} = Badᶜ := by
    ext ω; simp [Bad, Bad₀]
  rw [hcompl_eq, hBad_compl_eq]
  suffices hBad_le : P.real Bad ≤ (n : ℝ) ^ (-β) + (m : ℝ) * Real.exp (-c_β * n) by linarith
  by_cases hn2 : n < 2
  · rcases eq_or_ne n 0 with rfl | hn0
    · have hBad_empty : Bad = ∅ := by
        ext ω
        simp only [Bad, Bad₀, R, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt]
        have hzero : spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
            expectedBernoulliMatrix x = 0 := Subsingleton.elim _ _
        rw [hzero, norm_zero]
        simp
      rw [hBad_empty, measureReal_empty]
      exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    · have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      have h1_rpow : ((1 : ℕ) : ℝ) ^ (-β) = 1 := by simp
      have hnonneg : 0 ≤ (m : ℝ) * Real.exp (-c_β * (1 : ℕ)) := by positivity
      have hle1 : P.real Bad ≤ 1 := measureReal_le_one
      linarith
  · push Not at hn2
    obtain ⟨hm2, hnm⟩ := two_le_m_and_n_le_m hn2 hm
    have hn_pos : (0 : ℝ) < n := by positivity
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlogn_ge : Real.log 2 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have hlogn_pos : 0 < Real.log n := hlog2_pos.trans_le hlogn_ge
    have hsqrtn_le : 1 ≤ Real.sqrt (Real.log n) / Real.sqrt (Real.log 2) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog2_pos)]
      simpa using Real.sqrt_le_sqrt hlogn_ge
    by_cases hmexp_ge : 1 ≤ (m : ℝ) * Real.exp (-c_β * n)
    · exact measureReal_le_one.trans
        (le_add_of_nonneg_of_le (Real.rpow_nonneg hn_pos.le (-β)) hmexp_ge)
    · push Not at hmexp_ge
      have hm_lt_exp : (m : ℝ) < Real.exp (c_β * n) := by
        have h1 : (m : ℝ) * (Real.exp (c_β * n))⁻¹ < 1 := by
          have he : Real.exp (-c_β * n) = (Real.exp (c_β * n))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
          rwa [he] at hmexp_ge
        rwa [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h1
      let ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ) := bernoulliSingleLaw n x
      have hν_gc : ν.real (truncGoodSet n 1)ᶜ ≤ Real.exp (-c₁ * n) := by
        have hsub : (truncGoodSet n 1)ᶜ ⊆
            (Prod.fst ⁻¹' {a' : EuclideanSpace ℝ (Fin n) | 2 * (n : ℝ) < ‖a'‖ ^ 2}) ∪
              {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 ≠ 0 ∧ p.2 ≠ 1} := by
          intro p hp
          simp only [Set.mem_compl_iff, mem_truncGoodSet_iff, Set.mem_ofPred_eq, not_and_or,
            not_le, Set.mem_union, Set.mem_preimage] at hp ⊢
          rcases hp with ha | hy0 | hy1
          · exact Or.inl ha
          · right; exact ⟨by linarith, by linarith⟩
          · right; exact ⟨by linarith, by linarith⟩
        have hae_zo : ν.real {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 ≠ 0 ∧ p.2 ≠ 1} = 0 := by
          dsimp only [ν]
          rw [Measure.real_def]
          have hzero : (bernoulliSingleLaw n x)
              {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 ≠ 0 ∧ p.2 ≠ 1} = 0 := by
            have hae := h.ae_zero_or_one
            have h0 := (h.hasLaw_pair ⟨0, by omega⟩).map_eq
            have hset_eq : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 ≠ 0 ∧ p.2 ≠ 1} =
                (Prod.snd ⁻¹' ({0} : Set ℝ))ᶜ ∩ (Prod.snd ⁻¹' ({1} : Set ℝ))ᶜ := by
              ext p; simp
            rw [hset_eq, ← h0,
              Measure.map_apply_of_aemeasurable (h.hasLaw_pair ⟨0, by omega⟩).aemeasurable
                ((isClosed_singleton.measurableSet.preimage measurable_snd).compl.inter
                  (isClosed_singleton.measurableSet.preimage measurable_snd).compl)]
            rw [ae_iff] at hae
            refine measure_mono_null (fun ω hω ↦ ?_) hae
            simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
              Set.mem_singleton_iff, Set.mem_ofPred_eq, not_forall, not_or] at hω ⊢
            exact ⟨⟨0, by omega⟩, hω.2, hω.1⟩
          simp [hzero]
        have hfst_tail : ν.real (Prod.fst ⁻¹' {a' | 2 * (n : ℝ) < ‖a'‖ ^ 2}) ≤
            Real.exp (-c₁ * n) := by
          dsimp only [ν]
          rw [Measure.real_def, ← Measure.map_apply measurable_fst
            (measurableSet_lt measurable_const (by fun_prop))]
          change ((bernoulliSingleLaw n x).fst {a' | 2 * (n : ℝ) < ‖a'‖ ^ 2}).toReal ≤
            Real.exp (-c₁ * n)
          rw [fst_bernoulliSingleLaw, ← Measure.real_def]
          dsimp only [c₁]
          exact (measureReal_norm_sq_gt_two_mul_stdGaussian_le hn2).trans_eq (by ring_nf)
        calc
          ν.real (truncGoodSet n 1)ᶜ
              ≤ ν.real (Prod.fst ⁻¹' {a' | 2 * (n : ℝ) < ‖a'‖ ^ 2}) +
                  ν.real {p | p.2 ≠ 0 ∧ p.2 ≠ 1} :=
                (measureReal_mono hsub).trans (measureReal_union_le _ _)
          _ ≤ Real.exp (-c₁ * n) + 0 := add_le_add hfst_tail hae_zo.le
          _ = Real.exp (-c₁ * n) := add_zero _
      let t : ℝ := C₁ * Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have htR : t ≤ R / 2 := by
        have h1 : C₁ ≤ C_β / 2 := by dsimp only [C_β]; linarith
        have h2 : t = C₁ * (Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by
          dsimp only [t]; ring
        have h3 : R / 2 = (C_β / 2) * (Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by
          dsimp only [R]; ring
        rw [h2, h3]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hM₂_le : ∫ p, p.2 ^ 2 * ‖p.1‖ ^ 4 ∂ν ≤ 2 * (n : ℝ) ^ 2 := by
        have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have h2n : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge2]
        exact (integral_snd_sq_mul_norm_pow_four_bernoulliSingleLaw_le x).trans
          (by linarith only [h2n])
      have hbiasR : Real.sqrt (ν.real (truncGoodSet n 1)ᶜ) * Real.sqrt (2 * (n : ℝ) ^ 2) ≤
          R / 2 := by
        have hsqrt_gc : Real.sqrt (ν.real (truncGoodSet n 1)ᶜ) ≤ Real.exp (-(c₁ / 2) * n) := by
          calc
            Real.sqrt (ν.real (truncGoodSet n 1)ᶜ) ≤ Real.sqrt (Real.exp (-c₁ * n)) :=
              Real.sqrt_le_sqrt hν_gc
            _ = Real.exp (-(c₁ / 2) * n) := by
              rw [← Real.exp_half]; ring_nf
        have hsqrt_M₂ : Real.sqrt (2 * (n : ℝ) ^ 2) ≤ 2 * (n : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hn_sq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
          linarith only [hn_sq]
        have hnm_split : (n : ℝ) = Real.sqrt ((n : ℝ) / m) * Real.sqrt ((n : ℝ) * m) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hmul : ((n : ℝ) / m) * ((n : ℝ) * m) = (n : ℝ) ^ 2 := by
            calc
              ((n : ℝ) / m) * ((n : ℝ) * m) = (((n : ℝ) / m) * m) * n := by ring
              _ = (n : ℝ) * n := by rw [div_mul_cancel₀ _ hm_pos.ne']
              _ = (n : ℝ) ^ 2 := (sq _).symm
          rw [hmul, Real.sqrt_sq hn_pos.le]
        have hsqrt_nm : Real.sqrt ((n : ℝ) * m) ≤ Real.sqrt n * Real.exp ((c₁ / 8) * n) := by
          have hm_le : (m : ℝ) ≤ Real.exp ((c₁ / 4) * n) := by
            have : c_β = c₁ / 4 := rfl
            linarith only [hm_lt_exp, this]
          calc
            Real.sqrt ((n : ℝ) * m) ≤ Real.sqrt ((n : ℝ) * Real.exp ((c₁ / 4) * n)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm_le hn_pos.le)
            _ = Real.sqrt n * Real.sqrt (Real.exp ((c₁ / 4) * n)) :=
              Real.sqrt_mul hn_pos.le _
            _ = Real.sqrt n * Real.exp ((c₁ / 8) * n) := by
              rw [← Real.exp_half]; ring_nf
        have hsqrtn_le_n : Real.sqrt n ≤ (n : ℝ) := sqrtn_le_self (by omega)
        have hexp_comb : Real.exp ((c₁ / 8) * n) * Real.exp (-(c₁ / 2) * n) =
            Real.exp (-(3 * c₁ / 8) * n) := by
          rw [← Real.exp_add]; ring_nf
        calc
          Real.sqrt (ν.real (truncGoodSet n 1)ᶜ) * Real.sqrt (2 * (n : ℝ) ^ 2)
              ≤ Real.exp (-(c₁ / 2) * n) * (2 * (n : ℝ)) :=
                mul_le_mul hsqrt_gc hsqrt_M₂ (Real.sqrt_nonneg _) (Real.exp_pos _).le
          _ = 2 * Real.sqrt ((n : ℝ) / m) *
                (Real.sqrt ((n : ℝ) * m) * Real.exp (-(c₁ / 2) * n)) := by
                conv_lhs => rhs; rhs; rw [hnm_split]
                ring
          _ ≤ 2 * Real.sqrt ((n : ℝ) / m) *
                ((n : ℝ) * Real.exp (-(3 * c₁ / 8) * n)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc
                  Real.sqrt ((n : ℝ) * m) * Real.exp (-(c₁ / 2) * n)
                      ≤ (Real.sqrt n * Real.exp ((c₁ / 8) * n)) * Real.exp (-(c₁ / 2) * n) :=
                        mul_le_mul_of_nonneg_right hsqrt_nm (Real.exp_pos _).le
                  _ = Real.sqrt n * Real.exp (-(3 * c₁ / 8) * n) := by
                        rw [mul_assoc, hexp_comb]
                  _ ≤ (n : ℝ) * Real.exp (-(3 * c₁ / 8) * n) :=
                        mul_le_mul_of_nonneg_right hsqrtn_le_n (Real.exp_pos _).le
          _ ≤ 2 * Real.sqrt ((n : ℝ) / m) * (1 / (3 * c₁ / 8)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact exp_neg_sub_linear_le (by positivity) hn_pos.le
          _ ≤ 2 * Real.sqrt ((n : ℝ) / m) * (1 / (3 * c₁ / 8)) *
                (Real.sqrt (Real.log n) / Real.sqrt (Real.log 2)) := by
                exact le_mul_of_one_le_right (by positivity) hsqrtn_le
          _ = K_bias * Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) := by
                dsimp only [K_bias]; ring
          _ ≤ R / 2 := by
                have h1 : K_bias ≤ C_β / 2 := by dsimp only [C_β]; linarith
                have h2 : K_bias * Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) =
                    K_bias * (Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by ring
                have h3 : R / 2 =
                    (C_β / 2) * (Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by
                  dsimp only [R]; ring
                rw [h2, h3]
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hexp_eq : expectedBernoulliMatrix x =
          ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν := by
        have hY_eq := integral_spectralMatrix_eq_expectedBernoulliMatrix (by omega : 0 < m) h
        have hint_U : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp) ν := by
          refine ((integrable_const (1 : ℝ)).add
            (integrable_snd_sq_mul_norm_pow_four_bernoulliSingleLaw x)).mono'
            (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          filter_upwards with p
          dsimp only [Pi.add_apply]
          have hnorm : ‖p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp‖ ≤ |p.2| * ‖p.1‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (l2_opNorm_vecMulVec_self_le p.1) (abs_nonneg _)
          have hsq : (|p.2| * ‖p.1‖ ^ 2) ^ 2 = p.2 ^ 2 * ‖p.1‖ ^ 4 := by
            rw [mul_pow, sq_abs]; ring
          have hlin : |p.2| * ‖p.1‖ ^ 2 ≤ 1 + p.2 ^ 2 * ‖p.1‖ ^ 4 := by
            nlinarith only [hsq, sq_nonneg (|p.2| * ‖p.1‖ ^ 2 - 1)]
          exact hnorm.trans hlin
        have h1 : ∫ ω, spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) ∂P =
            ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν := by
          have h_iid (i : Fin m) :
              ∫ ω, y i ω • Matrix.vecMulVec (a i ω).ofLp (a i ω).ofLp ∂P =
                ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν := by
            change ∫ ω, ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
              p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp) ∘ fun ω ↦ (a i ω, y i ω)) ω ∂P =
              ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν
            exact (h.hasLaw_pair i).integral_comp hint_U.aestronglyMeasurable
          simp_rw [spectralMatrix_def]
          rw [integral_smul, integral_finset_sum_univ
            (f := fun i ω ↦ y i ω • Matrix.vecMulVec (a i ω).ofLp (a i ω).ofLp)
            fun i ↦ (h.hasLaw_pair i).integrable_comp hint_U]
          simp_rw [h_iid]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
        rw [← hY_eq, h1]
      have hconc := truncated_spectralMatrix_deviation_bound (by omega : 1 ≤ m) hn2
        zero_le_one (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2) ht_pos
        (fst_bernoulliSingleLaw n x)
        (bernoulliSampleLaw_def m n x ▸ hlaw)
        (integrable_snd_sq_mul_norm_pow_four_bernoulliSingleLaw x) hM₂_le htR hbiasR
      rw [← hexp_eq] at hconc
      have hm_tail : (m : ℝ) * ν.real (truncGoodSet n 1)ᶜ ≤ (m : ℝ) * Real.exp (-c_β * n) := by
        refine mul_le_mul_of_nonneg_left (hν_gc.trans (Real.exp_le_exp.mpr ?_)) hm_pos.le
        have : c_β = c₁ / 4 := rfl
        have hle : -c₁ * (n : ℝ) ≤ -(c₁ / 4) * (n : ℝ) := by
          nlinarith only [hc₁_pos, hn_pos]
        rw [this]; exact hle
      have hbern_tail : 2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) /
          (2 * 1 ^ 2 * (n : ℝ) / m + (4 * 1 * (n : ℝ) / m) * t / 3)) ≤ (n : ℝ) ^ (-β) := by
        have hprod_le1 : Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) ≤ 1 := by
          rw [← Real.sqrt_mul hlogn_pos.le, Real.sqrt_le_one, mul_div_assoc',
            div_le_iff₀ hm_pos, one_mul, mul_comm]
          exact hm
        have hnum : t ^ 2 / 2 = (C₁ ^ 2 / 2) * 1 ^ 2 * Real.log n * ((n : ℝ) / m) := by
          dsimp only [t]
          rw [mul_pow, mul_pow, Real.sq_sqrt hlogn_pos.le, Real.sq_sqrt (by positivity)]
          ring
        have ht_ub : t ≤ C₁ := by
          have heq : t = C₁ * (Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by
            dsimp only [t]; ring
          rw [heq]
          exact mul_le_of_le_one_right hC₁_pos.le hprod_le1
        have hden_eq : 2 * 1 ^ 2 * (n : ℝ) / m + (4 * 1 * (n : ℝ) / m) * t / 3 =
            2 * 1 ^ 2 * ((n : ℝ) / m) + (4 * 1 * ((n : ℝ) / m)) * t / 3 := by ring
        have hden : 2 * 1 ^ 2 * ((n : ℝ) / m) + (4 * 1 * ((n : ℝ) / m)) * t / 3 ≤
            (2 + 4 * C₁ / 3) * 1 ^ 2 * ((n : ℝ) / m) := by
          calc
            2 * 1 ^ 2 * ((n : ℝ) / m) + (4 * 1 * ((n : ℝ) / m)) * t / 3
                ≤ 2 * 1 ^ 2 * ((n : ℝ) / m) + (4 * 1 * ((n : ℝ) / m)) * C₁ / 3 := by
                  gcongr
            _ = (2 + 4 * C₁ / 3) * 1 ^ 2 * ((n : ℝ) / m) := by ring
        rw [hden_eq]
        exact bernstein_tail_bound hn2 hβ rfl zero_lt_one ht_pos (by positivity) hlogn_pos
          hnum (by positivity) hden
      calc
        P.real Bad ≤ (m : ℝ) * ν.real (truncGoodSet n 1)ᶜ +
            2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) /
              (2 * 1 ^ 2 * (n : ℝ) / m + (4 * 1 * (n : ℝ) / m) * t / 3)) := hconc
        _ ≤ (m : ℝ) * Real.exp (-c_β * n) + (n : ℝ) ^ (-β) := add_le_add hm_tail hbern_tail
        _ = (n : ℝ) ^ (-β) + (m : ℝ) * Real.exp (-c_β * n) := add_comm _ _

/-- Lemma `\label{l: deviation_bound}` (Poisson model, Section 3, lines 483–498 of
`arXiv:2502.13263v1`): for `m ≥ n log n` and `β > 1`, there exist constants
`C_β, C'_β, c_β > 0` depending only on `β` such that with probability at least
`1 - n ^ (-β) - m * exp (-c_β * n) - m ^ (-β)`,
`‖Y - expectedPoissonMatrix x‖ ≤ C_β * (‖x‖ ^ 2 + C'_β) * log m * √(log n) * √(n / m)`. -/
theorem deviation_bound_poisson {β : ℝ} (hβ : 1 < β) :
    ∃ C_β C'_β c_β : ℝ, 0 < C_β ∧ 0 < C'_β ∧ 0 < c_β ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
        (_hm : (n : ℝ) * Real.log n ≤ m)
        {x : EuclideanSpace ℝ (Fin n)} {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)}
        {y : Fin m → Ω → ℝ},
        IsPoissonPhaseRetrieval P x a y →
        1 - (n : ℝ) ^ (-β) - (m : ℝ) * Real.exp (-c_β * n) - (m : ℝ) ^ (-β) ≤
          P.real {ω | ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
            expectedPoissonMatrix x‖ ≤
            C_β * (‖x‖ ^ 2 + C'_β) * Real.log m * Real.sqrt (Real.log n) *
              Real.sqrt ((n : ℝ) / m)} := by
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  let c₁ : ℝ := (Real.sqrt 2 - 1) ^ 2 / 2
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]
    have : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hsqrt2_gt
    positivity
  let c_β : ℝ := c₁ / 4
  have hc_β_pos : 0 < c_β := by dsimp only [c_β]; positivity
  let C₁ : ℝ := 4 * (β + 2)
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  let C_tau : ℝ := 2 * Real.exp 2 * (β + 4)
  have hC_tau_pos : 0 < C_tau := by dsimp only [C_tau]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K_bias : ℝ := 12 * ((1 / (3 * c₁ / 16)) ^ 2 + Real.sqrt 3) /
    (Real.log 2 * Real.sqrt (Real.log 2))
  have hK_pos : 0 < K_bias := by dsimp only [K_bias]; positivity
  let C_β : ℝ := 2 * C_tau * C₁ + 2 * K_bias
  refine ⟨C_β, 1, c_β, by positivity, zero_lt_one, hc_β_pos, ?_⟩
  intro Ω _ P m n hm x a y h
  have := h.isProbabilityMeasure
  let R : ℝ := C_β * (‖x‖ ^ 2 + 1) * Real.log m * Real.sqrt (Real.log n) *
    Real.sqrt ((n : ℝ) / m)
  let Bad₀ : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) :=
    {ω' | R < ‖spectralMatrix (fun i ↦ (ω' i).1) (fun i ↦ (ω' i).2) -
      expectedPoissonMatrix x‖}
  have hBad₀_meas : MeasurableSet Bad₀ :=
    measurableSet_lt measurable_const (continuous_norm_spectralMatrix_sub _).measurable
  have hlaw : HasLaw (fun ω i ↦ (a i ω, y i ω)) (poissonSampleLaw m n x) P :=
    (isPoissonPhaseRetrieval_def P x a y).mp h
  let Bad : Set Ω := (fun ω i ↦ (a i ω, y i ω)) ⁻¹' Bad₀
  have hBad_compl_eq : P.real Badᶜ = 1 - P.real Bad := by
    have h1 : P.real Badᶜ = (poissonSampleLaw m n x).real Bad₀ᶜ := by
      have hpre : Badᶜ = (fun ω i ↦ (a i ω, y i ω)) ⁻¹' Bad₀ᶜ := rfl
      rw [hpre, Measure.real_def, Measure.real_def, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBad₀_meas.compl]
    have h2 : P.real Bad = (poissonSampleLaw m n x).real Bad₀ := by
      rw [Measure.real_def, Measure.real_def, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBad₀_meas]
    have hsum : (poissonSampleLaw m n x).real Bad₀ +
        (poissonSampleLaw m n x).real Bad₀ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hBad₀_meas]
      simp [Measure.real_def]
    linarith
  have hcompl_eq : {ω | ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
      expectedPoissonMatrix x‖ ≤ R} = Badᶜ := by
    ext ω; simp [Bad, Bad₀]
  rw [hcompl_eq, hBad_compl_eq]
  suffices hBad_le : P.real Bad ≤
      (n : ℝ) ^ (-β) + (m : ℝ) * Real.exp (-c_β * n) + (m : ℝ) ^ (-β) by linarith
  by_cases hn2 : n < 2
  · rcases eq_or_ne n 0 with rfl | hn0
    · have hBad_empty : Bad = ∅ := by
        ext ω
        simp only [Bad, Bad₀, R, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt]
        have hzero : spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
            expectedPoissonMatrix x = 0 := Subsingleton.elim _ _
        rw [hzero, norm_zero]
        simp
      rw [hBad_empty, measureReal_empty]
      exact add_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      have h1_rpow : ((1 : ℕ) : ℝ) ^ (-β) = 1 := by simp
      have hnonneg1 : 0 ≤ (m : ℝ) * Real.exp (-c_β * (1 : ℕ)) := by positivity
      have hnonneg2 : 0 ≤ (m : ℝ) ^ (-β) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hle1 : P.real Bad ≤ 1 := measureReal_le_one
      linarith
  · push Not at hn2
    obtain ⟨hm2, hnm⟩ := two_le_m_and_n_le_m hn2 hm
    have hn_pos : (0 : ℝ) < n := by positivity
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlogn_ge : Real.log 2 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have hlogm_ge : Real.log 2 ≤ Real.log m :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    have hlogn_pos : 0 < Real.log n := hlog2_pos.trans_le hlogn_ge
    have hlogm_pos : 0 < Real.log m := hlog2_pos.trans_le hlogm_ge
    by_cases hmexp_ge : 1 ≤ (m : ℝ) * Real.exp (-c_β * n)
    · have h1 : 1 ≤ (n : ℝ) ^ (-β) + (m : ℝ) * Real.exp (-c_β * n) + (m : ℝ) ^ (-β) := by
        have hn_nn : 0 ≤ (n : ℝ) ^ (-β) := Real.rpow_nonneg hn_pos.le _
        have hm_nn : 0 ≤ (m : ℝ) ^ (-β) := Real.rpow_nonneg hm_pos.le _
        linarith only [hmexp_ge, hn_nn, hm_nn]
      exact measureReal_le_one.trans h1
    · push Not at hmexp_ge
      have hm_lt_exp : (m : ℝ) < Real.exp (c_β * n) := by
        have h1 : (m : ℝ) * (Real.exp (c_β * n))⁻¹ < 1 := by
          have he : Real.exp (-c_β * n) = (Real.exp (c_β * n))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
          rwa [he] at hmexp_ge
        rwa [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h1
      let τ₀ : ℝ := max (2 * Real.exp 2 * (β + 4) * ‖x‖ ^ 2) (β + 4)
      let B : ℝ := τ₀ * Real.log m
      have hτ₀_le : τ₀ ≤ C_tau * (‖x‖ ^ 2 + 1) := by
        have hexp2_gt1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        have hβ4_pos : 0 < β + 4 := by linarith only [hβ]
        have hx2_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
        have h1 : 1 ≤ Real.exp 2 * (‖x‖ ^ 2 + 1) := by nlinarith only [hexp2_gt1, hx2_nn]
        dsimp only [τ₀, C_tau]
        refine max_le ?_ ?_
        · nlinarith only [hexp2_gt1, hβ4_pos]
        · nlinarith only [h1, hβ4_pos]
      have hB_pos : 0 < B := by
        have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
        dsimp only [B]; positivity
      have hB_le : B ≤ C_tau * (‖x‖ ^ 2 + 1) * Real.log m :=
        mul_le_mul_of_nonneg_right hτ₀_le hlogm_pos.le
      let ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ) := poissonSingleLaw n x
      have hν_y_tail : ν.real {p | B ≤ p.2} ≤ 3 * (m : ℝ) ^ (-(β + 3)) := by
        have hmax_b := poisson_max_bound_of_pos (by omega : 1 ≤ m) (by linarith : 0 < β + 3) h
        have hB_eq : max (2 * Real.exp 2 * (β + 3 + 1) * ‖x‖ ^ 2) (β + 3 + 1) * Real.log m = B := by
          dsimp only [B, τ₀]; ring_nf
        rw [hB_eq] at hmax_b
        have hsub0 : {ω | B ≤ y ⟨0, by omega⟩ ω} ⊆
            {ω | ∃ i : Fin m, B ≤ y i ω} := fun ω hω ↦ ⟨⟨0, by omega⟩, hω⟩
        have h0_eq : P.real {ω | B ≤ y ⟨0, by omega⟩ ω} = ν.real {p | B ≤ p.2} := by
          have hpre : {ω | B ≤ y ⟨0, by omega⟩ ω} =
              (fun ω ↦ (a ⟨0, by omega⟩ ω, y ⟨0, by omega⟩ ω)) ⁻¹' {p | B ≤ p.2} := rfl
          dsimp only [ν]
          rw [hpre, Measure.real_def,
            ← Measure.map_apply_of_aemeasurable (h.hasLaw_pair ⟨0, by omega⟩).aemeasurable
              (measurableSet_le measurable_const measurable_snd),
            (h.hasLaw_pair ⟨0, by omega⟩).map_eq, ← Measure.real_def]
        rw [← h0_eq]
        exact (measureReal_mono hsub0).trans hmax_b
      have hν_gc : ν.real (truncGoodSet n B)ᶜ ≤
          Real.exp (-c₁ * n) + 3 * (m : ℝ) ^ (-(β + 3)) := by
        have hsub : (truncGoodSet n B)ᶜ ⊆
            (Prod.fst ⁻¹' {a' : EuclideanSpace ℝ (Fin n) | 2 * (n : ℝ) < ‖a'‖ ^ 2}) ∪
              ({p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < 0} ∪ {p | B ≤ p.2}) := by
          intro p hp
          simp only [Set.mem_compl_iff, mem_truncGoodSet_iff, Set.mem_ofPred_eq, not_and_or,
            not_le, Set.mem_union, Set.mem_preimage] at hp ⊢
          rcases hp with ha | hy0 | hyB
          · exact Or.inl ha
          · exact Or.inr (Or.inl hy0)
          · exact Or.inr (Or.inr hyB.le)
        have hneg_zero : ν.real {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < 0} = 0 := by
          dsimp only [ν]
          rw [Measure.real_def]
          have hzero : (poissonSingleLaw n x) {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < 0} = 0 := by
            have hae := h.ae_nonneg
            have h0 := (h.hasLaw_pair ⟨0, by omega⟩).map_eq
            rw [← h0, Measure.map_apply_of_aemeasurable (h.hasLaw_pair ⟨0, by omega⟩).aemeasurable
              (measurableSet_lt measurable_snd measurable_const)]
            rw [ae_iff] at hae
            refine measure_mono_null (fun ω hω ↦ ?_) hae
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_forall, not_le] at hω ⊢
            exact ⟨⟨0, by omega⟩, hω⟩
          simp [hzero]
        have hfst_tail : ν.real (Prod.fst ⁻¹' {a' | 2 * (n : ℝ) < ‖a'‖ ^ 2}) ≤
            Real.exp (-c₁ * n) := by
          dsimp only [ν]
          rw [Measure.real_def, ← Measure.map_apply measurable_fst
            (measurableSet_lt measurable_const (by fun_prop))]
          change ((poissonSingleLaw n x).fst {a' | 2 * (n : ℝ) < ‖a'‖ ^ 2}).toReal ≤
            Real.exp (-c₁ * n)
          rw [fst_poissonSingleLaw, ← Measure.real_def]
          dsimp only [c₁]
          exact (measureReal_norm_sq_gt_two_mul_stdGaussian_le hn2).trans_eq (by ring_nf)
        calc
          ν.real (truncGoodSet n B)ᶜ
              ≤ ν.real (Prod.fst ⁻¹' {a' | 2 * (n : ℝ) < ‖a'‖ ^ 2}) +
                  (ν.real {p | p.2 < 0} + ν.real {p | B ≤ p.2}) :=
                (measureReal_mono hsub).trans
                  ((measureReal_union_le _ _).trans
                    (add_le_add le_rfl (measureReal_union_le _ _)))
          _ ≤ Real.exp (-c₁ * n) + (0 + 3 * (m : ℝ) ^ (-(β + 3))) :=
                add_le_add hfst_tail (add_le_add hneg_zero.le hν_y_tail)
          _ = Real.exp (-c₁ * n) + 3 * (m : ℝ) ^ (-(β + 3)) := by ring
      let t : ℝ := C₁ * B * Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have htR : t ≤ R / 2 := by
        have hfac : t ≤ (C_tau * C₁) * (‖x‖ ^ 2 + 1) * Real.log m *
            Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) := by
          calc
            t = C₁ * B * Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) := rfl
            _ ≤ C₁ * (C_tau * (‖x‖ ^ 2 + 1) * Real.log m) *
                  Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) := by gcongr
            _ = (C_tau * C₁) * (‖x‖ ^ 2 + 1) * Real.log m *
                  Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) := by ring
        have h1 : C_tau * C₁ ≤ C_β / 2 := by
          have : 0 ≤ K_bias := hK_pos.le
          dsimp only [C_β]; linarith only [this]
        have h2 : R / 2 = (C_β / 2) * ((‖x‖ ^ 2 + 1) * Real.log m *
            Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by dsimp only [R]; ring
        have h3 : (C_tau * C₁) * (‖x‖ ^ 2 + 1) * Real.log m *
            Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) =
            (C_tau * C₁) * ((‖x‖ ^ 2 + 1) * Real.log m *
            Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by ring
        exact hfac.trans (by rw [h2, h3]; exact mul_le_mul_of_nonneg_right h1 (by positivity))
      let M₂ : ℝ := 120 * (‖x‖ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4
      have hM₂_le : ∫ p, p.2 ^ 2 * ‖p.1‖ ^ 4 ∂ν ≤ M₂ :=
        integral_snd_sq_mul_norm_pow_four_poissonSingleLaw_le (by omega : 1 ≤ n) x
      have hbiasR : Real.sqrt (ν.real (truncGoodSet n B)ᶜ) * Real.sqrt M₂ ≤ R / 2 := by
        have hsqrt_gc : Real.sqrt (ν.real (truncGoodSet n B)ᶜ) ≤
            Real.exp (-(c₁ / 2) * n) + Real.sqrt 3 * (m : ℝ) ^ (-(β + 3) / 2) := by
          have h1 : Real.sqrt (Real.exp (-c₁ * n)) = Real.exp (-(c₁ / 2) * n) := by
            rw [← Real.exp_half]; ring_nf
          have h2 : Real.sqrt ((m : ℝ) ^ (-(β + 3))) = (m : ℝ) ^ (-(β + 3) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]
            congr 1; ring
          calc
            Real.sqrt (ν.real (truncGoodSet n B)ᶜ)
                ≤ Real.sqrt (Real.exp (-c₁ * n) + 3 * (m : ℝ) ^ (-(β + 3))) :=
                  Real.sqrt_le_sqrt hν_gc
            _ ≤ Real.sqrt (Real.exp (-c₁ * n)) + Real.sqrt (3 * (m : ℝ) ^ (-(β + 3))) :=
                  sqrt_add_le (Real.exp_pos _).le (by positivity)
            _ = Real.exp (-(c₁ / 2) * n) + Real.sqrt 3 * (m : ℝ) ^ (-(β + 3) / 2) := by
                  rw [h1, Real.sqrt_mul (by norm_num), h2]
        have hsqrt_M₂ : Real.sqrt M₂ ≤ 12 * (‖x‖ ^ 2 + 1) * (n : ℝ) ^ 2 := by
          rw [Real.sqrt_le_left (by positivity)]
          dsimp only [M₂]
          have hpos : 0 ≤ ((‖x‖ ^ 2 + 1) * (n : ℝ) ^ 2) ^ 2 := sq_nonneg _
          have heq : (12 * (‖x‖ ^ 2 + 1) * (n : ℝ) ^ 2) ^ 2 -
              120 * (‖x‖ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 =
              24 * ((‖x‖ ^ 2 + 1) * (n : ℝ) ^ 2) ^ 2 := by ring
          linarith only [hpos, heq]
        have hnm_split : (n : ℝ) = Real.sqrt ((n : ℝ) / m) * Real.sqrt ((n : ℝ) * m) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hmul : ((n : ℝ) / m) * ((n : ℝ) * m) = (n : ℝ) ^ 2 := by
            calc
              ((n : ℝ) / m) * ((n : ℝ) * m) = (((n : ℝ) / m) * m) * n := by ring
              _ = (n : ℝ) * n := by rw [div_mul_cancel₀ _ hm_pos.ne']
              _ = (n : ℝ) ^ 2 := (sq _).symm
          rw [hmul, Real.sqrt_sq hn_pos.le]
        have hsqrt_nm : Real.sqrt ((n : ℝ) * m) ≤ Real.sqrt n * Real.exp ((c₁ / 8) * n) := by
          have hm_le : (m : ℝ) ≤ Real.exp ((c₁ / 4) * n) := by
            have : c_β = c₁ / 4 := rfl
            linarith only [hm_lt_exp, this]
          calc
            Real.sqrt ((n : ℝ) * m) ≤ Real.sqrt ((n : ℝ) * Real.exp ((c₁ / 4) * n)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm_le hn_pos.le)
            _ = Real.sqrt n * Real.sqrt (Real.exp ((c₁ / 4) * n)) :=
              Real.sqrt_mul hn_pos.le _
            _ = Real.sqrt n * Real.exp ((c₁ / 8) * n) := by
              rw [← Real.exp_half]; ring_nf
        have hsqrtn_le_n : Real.sqrt n ≤ (n : ℝ) := sqrtn_le_self (by omega)
        have hterm1 : (n : ℝ) ^ 2 * Real.exp (-(c₁ / 2) * n) ≤
            (1 / (3 * c₁ / 16)) ^ 2 * Real.sqrt ((n : ℝ) / m) := by
          have hexp_comb : Real.exp ((c₁ / 8) * n) * Real.exp (-(c₁ / 2) * n) =
              Real.exp (-(3 * c₁ / 8) * n) := by
            rw [← Real.exp_add]; ring_nf
          have hsq_exp : (n : ℝ) * ((n : ℝ) * Real.exp (-(3 * c₁ / 8) * n)) =
              ((n : ℝ) * Real.exp (-(3 * c₁ / 16) * n)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]
            ring_nf
          calc
            (n : ℝ) ^ 2 * Real.exp (-(c₁ / 2) * n)
                = (n : ℝ) * ((n : ℝ) * Real.exp (-(c₁ / 2) * n)) := by ring
            _ = Real.sqrt ((n : ℝ) / m) *
                  (Real.sqrt ((n : ℝ) * m) * ((n : ℝ) * Real.exp (-(c₁ / 2) * n))) := by
                  conv_lhs => lhs; rw [hnm_split]
                  ring
            _ ≤ Real.sqrt ((n : ℝ) / m) *
                  ((n : ℝ) * ((n : ℝ) * Real.exp (-(3 * c₁ / 8) * n))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                  calc
                    Real.sqrt ((n : ℝ) * m) * ((n : ℝ) * Real.exp (-(c₁ / 2) * n))
                        ≤ (Real.sqrt n * Real.exp ((c₁ / 8) * n)) *
                            ((n : ℝ) * Real.exp (-(c₁ / 2) * n)) :=
                          mul_le_mul_of_nonneg_right hsqrt_nm (by positivity)
                    _ = Real.sqrt n * ((n : ℝ) *
                          (Real.exp ((c₁ / 8) * n) * Real.exp (-(c₁ / 2) * n))) := by ring
                    _ = Real.sqrt n * ((n : ℝ) * Real.exp (-(3 * c₁ / 8) * n)) := by
                          rw [hexp_comb]
                    _ ≤ (n : ℝ) * ((n : ℝ) * Real.exp (-(3 * c₁ / 8) * n)) :=
                          mul_le_mul_of_nonneg_right hsqrtn_le_n (by positivity)
            _ = Real.sqrt ((n : ℝ) / m) * ((n : ℝ) * Real.exp (-(3 * c₁ / 16) * n)) ^ 2 := by
                  rw [hsq_exp]
            _ ≤ Real.sqrt ((n : ℝ) / m) * (1 / (3 * c₁ / 16)) ^ 2 := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                  exact pow_le_pow_left₀ (by positivity)
                    (exp_neg_sub_linear_le (by positivity) hn_pos.le) 2
            _ = (1 / (3 * c₁ / 16)) ^ 2 * Real.sqrt ((n : ℝ) / m) := by ring
        have hterm2 : (n : ℝ) ^ 2 * (m : ℝ) ^ (-(β + 3) / 2) ≤ Real.sqrt ((n : ℝ) / m) := by
          have hnm_rpow : Real.sqrt ((n : ℝ) / m) =
              (n : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
            rw [Real.sqrt_div hn_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
            ring_nf
          have hn_split2 : (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hm_split2 : (m : ℝ) ^ (-(β + 3) / 2) =
              (m : ℝ) ^ (-1 / 2 : ℝ) * (m : ℝ) ^ (-(β + 2) / 2) := by
            rw [← Real.rpow_add hm_pos]; ring_nf
          have hmn_rpow : (m : ℝ) ^ (-(β + 2) / 2) ≤ (n : ℝ) ^ (-3 / 2 : ℝ) := by
            have h1 : (m : ℝ) ^ (-(β + 2) / 2) ≤ (n : ℝ) ^ (-(β + 2) / 2) :=
              Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast hnm) (by linarith only [hβ])
            have h2 : (n : ℝ) ^ (-(β + 2) / 2) ≤ (n : ℝ) ^ (-3 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
                (by linarith only [hβ])
            exact h1.trans h2
          calc
            (n : ℝ) ^ 2 * (m : ℝ) ^ (-(β + 3) / 2)
                = ((n : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ)) *
                    ((n : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (-(β + 2) / 2)) := by
                  rw [hn_split2, hm_split2]; ring
            _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ)) *
                  ((n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact mul_le_mul_of_nonneg_left hmn_rpow (by positivity)
            _ = Real.sqrt ((n : ℝ) / m) := by
                  rw [← hnm_rpow, ← Real.rpow_add hn_pos]
                  norm_num
        have hlog_prod_le : 1 ≤ (Real.log m * Real.sqrt (Real.log n)) /
            (Real.log 2 * Real.sqrt (Real.log 2)) := by
          rw [le_div_iff₀ (by positivity), one_mul]
          exact mul_le_mul hlogm_ge (Real.sqrt_le_sqrt hlogn_ge)
            (Real.sqrt_nonneg _) hlogm_pos.le
        calc
          Real.sqrt (ν.real (truncGoodSet n B)ᶜ) * Real.sqrt M₂
              ≤ (Real.exp (-(c₁ / 2) * n) + Real.sqrt 3 * (m : ℝ) ^ (-(β + 3) / 2)) *
                  (12 * (‖x‖ ^ 2 + 1) * (n : ℝ) ^ 2) :=
                mul_le_mul hsqrt_gc hsqrt_M₂ (Real.sqrt_nonneg _) (by positivity)
          _ = 12 * (‖x‖ ^ 2 + 1) * ((n : ℝ) ^ 2 * Real.exp (-(c₁ / 2) * n) +
                Real.sqrt 3 * ((n : ℝ) ^ 2 * (m : ℝ) ^ (-(β + 3) / 2))) := by ring
          _ ≤ 12 * (‖x‖ ^ 2 + 1) *
                ((1 / (3 * c₁ / 16)) ^ 2 * Real.sqrt ((n : ℝ) / m) +
                  Real.sqrt 3 * Real.sqrt ((n : ℝ) / m)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact add_le_add hterm1 (mul_le_mul_of_nonneg_left hterm2 (Real.sqrt_nonneg _))
          _ = (12 * ((1 / (3 * c₁ / 16)) ^ 2 + Real.sqrt 3)) *
                (‖x‖ ^ 2 + 1) * Real.sqrt ((n : ℝ) / m) := by ring
          _ ≤ (12 * ((1 / (3 * c₁ / 16)) ^ 2 + Real.sqrt 3)) *
                (‖x‖ ^ 2 + 1) * Real.sqrt ((n : ℝ) / m) *
                ((Real.log m * Real.sqrt (Real.log n)) /
                  (Real.log 2 * Real.sqrt (Real.log 2))) :=
                le_mul_of_one_le_right (by positivity) hlog_prod_le
          _ = K_bias * (‖x‖ ^ 2 + 1) * Real.log m * Real.sqrt (Real.log n) *
                Real.sqrt ((n : ℝ) / m) := by dsimp only [K_bias]; ring
          _ ≤ R / 2 := by
                have h1 : K_bias ≤ C_β / 2 := by
                  have : 0 ≤ C_tau * C₁ := mul_nonneg hC_tau_pos.le hC₁_pos.le
                  dsimp only [C_β]; linarith only [this]
                have h2 : K_bias * (‖x‖ ^ 2 + 1) * Real.log m * Real.sqrt (Real.log n) *
                    Real.sqrt ((n : ℝ) / m) =
                    K_bias * ((‖x‖ ^ 2 + 1) * Real.log m * Real.sqrt (Real.log n) *
                    Real.sqrt ((n : ℝ) / m)) := by ring
                have h3 : R / 2 = (C_β / 2) * ((‖x‖ ^ 2 + 1) * Real.log m *
                    Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by dsimp only [R]; ring
                rw [h2, h3]
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hexp_eq : expectedPoissonMatrix x =
          ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν := by
        have hY_eq := integral_spectralMatrix_eq_expectedPoissonMatrix (by omega : 0 < m) h
        have hint_U : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp) ν := by
          refine ((integrable_const (1 : ℝ)).add
            (integrable_snd_sq_mul_norm_pow_four_poissonSingleLaw x)).mono'
            (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          filter_upwards with p
          dsimp only [Pi.add_apply]
          have hnorm : ‖p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp‖ ≤ |p.2| * ‖p.1‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (l2_opNorm_vecMulVec_self_le p.1) (abs_nonneg _)
          have hsq : (|p.2| * ‖p.1‖ ^ 2) ^ 2 = p.2 ^ 2 * ‖p.1‖ ^ 4 := by
            rw [mul_pow, sq_abs]; ring
          have hlin : |p.2| * ‖p.1‖ ^ 2 ≤ 1 + p.2 ^ 2 * ‖p.1‖ ^ 4 := by
            nlinarith only [hsq, sq_nonneg (|p.2| * ‖p.1‖ ^ 2 - 1)]
          exact hnorm.trans hlin
        have h1 : ∫ ω, spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) ∂P =
            ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν := by
          have h_iid (i : Fin m) :
              ∫ ω, y i ω • Matrix.vecMulVec (a i ω).ofLp (a i ω).ofLp ∂P =
                ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν := by
            change ∫ ω, ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
              p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp) ∘ fun ω ↦ (a i ω, y i ω)) ω ∂P =
              ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν
            exact (h.hasLaw_pair i).integral_comp hint_U.aestronglyMeasurable
          simp_rw [spectralMatrix_def]
          rw [integral_smul, integral_finset_sum_univ
            (f := fun i ω ↦ y i ω • Matrix.vecMulVec (a i ω).ofLp (a i ω).ofLp)
            fun i ↦ (h.hasLaw_pair i).integrable_comp hint_U]
          simp_rw [h_iid]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
        rw [← hY_eq, h1]
      have hconc := truncated_spectralMatrix_deviation_bound (by omega : 1 ≤ m) hn2
        hB_pos.le (by positivity : 0 ≤ M₂) ht_pos
        (fst_poissonSingleLaw n x)
        (poissonSampleLaw_def m n x ▸ hlaw)
        (integrable_snd_sq_mul_norm_pow_four_poissonSingleLaw x) hM₂_le htR hbiasR
      rw [← hexp_eq] at hconc
      have hm_tail : (m : ℝ) * ν.real (truncGoodSet n B)ᶜ ≤
          (m : ℝ) * Real.exp (-c_β * n) + (m : ℝ) ^ (-β) := by
        have h1 : (m : ℝ) * Real.exp (-c₁ * n) ≤ (m : ℝ) * Real.exp (-c_β * n) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm_pos.le
          have : c_β = c₁ / 4 := rfl
          have hle : -c₁ * (n : ℝ) ≤ -(c₁ / 4) * (n : ℝ) := by
            nlinarith only [hc₁_pos, hn_pos]
          rw [this]; exact hle
        have h2 : (m : ℝ) * (3 * (m : ℝ) ^ (-(β + 3))) ≤ (m : ℝ) ^ (-β) := by
          have hrpow_split : (m : ℝ) * (3 * (m : ℝ) ^ (-(β + 3))) =
              (3 / (m : ℝ) ^ 2) * (m : ℝ) ^ (-β) := by
            calc
              (m : ℝ) * (3 * (m : ℝ) ^ (-(β + 3)))
                  = (3 / (m : ℝ) ^ 2) * ((m : ℝ) ^ (3 : ℝ) * (m : ℝ) ^ (-(β + 3))) := by
                      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                      field_simp
              _ = (3 / (m : ℝ) ^ 2) * (m : ℝ) ^ ((3 : ℝ) + -(β + 3)) := by
                    rw [← Real.rpow_add hm_pos]
              _ = (3 / (m : ℝ) ^ 2) * (m : ℝ) ^ (-β) := by ring_nf
          rw [hrpow_split]
          have hm2_ge4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
            have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
            nlinarith only [hm2_r]
          calc
            (3 / (m : ℝ) ^ 2) * (m : ℝ) ^ (-β) ≤ 1 * (m : ℝ) ^ (-β) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm_pos.le _)
              rw [div_le_one (by positivity)]; linarith only [hm2_ge4]
            _ = (m : ℝ) ^ (-β) := one_mul _
        calc
          (m : ℝ) * ν.real (truncGoodSet n B)ᶜ
              ≤ (m : ℝ) * (Real.exp (-c₁ * n) + 3 * (m : ℝ) ^ (-(β + 3))) :=
                mul_le_mul_of_nonneg_left hν_gc hm_pos.le
          _ = (m : ℝ) * Real.exp (-c₁ * n) + (m : ℝ) * (3 * (m : ℝ) ^ (-(β + 3))) := by ring
          _ ≤ (m : ℝ) * Real.exp (-c_β * n) + (m : ℝ) ^ (-β) := add_le_add h1 h2
      have hbern_tail : 2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) /
          (2 * B ^ 2 * (n : ℝ) / m + (4 * B * (n : ℝ) / m) * t / 3)) ≤ (n : ℝ) ^ (-β) := by
        have hprod_le1 : Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m) ≤ 1 := by
          rw [← Real.sqrt_mul hlogn_pos.le, Real.sqrt_le_one, mul_div_assoc',
            div_le_iff₀ hm_pos, one_mul, mul_comm]
          exact hm
        have hnum : t ^ 2 / 2 = (C₁ ^ 2 / 2) * B ^ 2 * Real.log n * ((n : ℝ) / m) := by
          dsimp only [t]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlogn_pos.le, Real.sq_sqrt (by positivity)]
          ring
        have ht_ub : t ≤ C₁ * B := by
          have heq : t = (C₁ * B) * (Real.sqrt (Real.log n) * Real.sqrt ((n : ℝ) / m)) := by
            dsimp only [t]; ring
          rw [heq]
          exact mul_le_of_le_one_right (mul_nonneg hC₁_pos.le hB_pos.le) hprod_le1
        have hden_eq : 2 * B ^ 2 * (n : ℝ) / m + (4 * B * (n : ℝ) / m) * t / 3 =
            2 * B ^ 2 * ((n : ℝ) / m) + (4 * B * ((n : ℝ) / m)) * t / 3 := by ring
        have hden : 2 * B ^ 2 * ((n : ℝ) / m) + (4 * B * ((n : ℝ) / m)) * t / 3 ≤
            (2 + 4 * C₁ / 3) * B ^ 2 * ((n : ℝ) / m) := by
          calc
            2 * B ^ 2 * ((n : ℝ) / m) + (4 * B * ((n : ℝ) / m)) * t / 3
                ≤ 2 * B ^ 2 * ((n : ℝ) / m) + (4 * B * ((n : ℝ) / m)) * (C₁ * B) / 3 := by
                  gcongr
            _ = (2 + 4 * C₁ / 3) * B ^ 2 * ((n : ℝ) / m) := by ring
        rw [hden_eq]
        exact bernstein_tail_bound hn2 hβ rfl hB_pos ht_pos (by positivity) hlogn_pos
          hnum (by positivity) hden
      calc
        P.real Bad ≤ (m : ℝ) * ν.real (truncGoodSet n B)ᶜ +
            2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) /
              (2 * B ^ 2 * (n : ℝ) / m + (4 * B * (n : ℝ) / m) * t / 3)) := hconc
        _ ≤ ((m : ℝ) * Real.exp (-c_β * n) + (m : ℝ) ^ (-β)) + (n : ℝ) ^ (-β) :=
              add_le_add hm_tail hbern_tail
        _ = (n : ℝ) ^ (-β) + (m : ℝ) * Real.exp (-c_β * n) + (m : ℝ) ^ (-β) := by ring

end DeviationBounds

end Papers.arxiv_2502_13263


