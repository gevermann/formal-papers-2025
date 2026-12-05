module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21128.Model
public import Papers.arxiv_2508_21128.VarianceAndDiff
public import Papers.arxiv_2508_21128.SamplingAndDeterminant
public import Papers.arxiv_2508_21128.NoiseAndMissCp
public import Papers.arxiv_2508_21128.MatrixAndTrendSingle
public import Papers.arxiv_2508_21128.CostAndFinalTrend
public import Papers.arxiv_2508_21128.FinalTrend

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Anomaly Localization and Final Trend Estimation (`Propositions 2–3`)

This module formalizes the finite-sample uniform and asymptotic probabilistic guarantees for
penalized CAPA localization (`Proposition 3`) and `O(σ₀² log n)`
trend estimation (`Proposition 2`) of Zhang, Pein,
and Eckley (`arXiv:2508.21128v1`, Section 8.3) in both `Setting 1(a)` (`Fin n`) and
`Setting 1(b)` (`Fin (n - D)`), together with polynomial degree and differencing lemmas for
`stadInitialTrend`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_21128

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Auxiliary Monotonicity, Gap, and Initial-Trend Lemmas -/

section Helpers

private lemma three_mul_kappaBoundNat_le_of_min_len {m n d : ℕ} {A : AnomalyPartition m}
    {μ : Fin A.K → ℝ} {C₁ σ₀ δ deltaTilde : ℝ}
    (hseg : SegmentLengthTrendAssump A μ σ₀ δ deltaTilde n)
    (hlog1 : 1 ≤ Real.log n) (hlog_tilde : 4 * C₁ ≤ (Real.log n) ^ deltaTilde) (j : Fin A.K)
    (hmin_len : 3 * 4 ^ (d + 1) ≤ A.stop j - A.start j ∧
      3 * 4 ^ (d + 1) ≤ A.gapStop j.1 - A.gapStart j.1 ∧
      3 * 4 ^ (d + 1) ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1)) :
    let κ_j := kappaBoundNat C₁ σ₀ (μ j) δ n d
    3 * κ_j ≤ A.stop j - A.start j ∧
      3 * κ_j ≤ A.gapStop j.1 - A.gapStart j.1 ∧
      3 * κ_j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1) := by
  intro κ_j
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  let S : ℝ := (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde)
  have hx_le : C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ) ≤ S / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hlog_tilde
      (by positivity : 0 ≤ (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ))
    have hS_eq : S = (Real.log n) ^ deltaTilde *
        ((σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ)) := by
      dsimp only [S]; rw [show 1 + δ + deltaTilde = (1 + δ) + deltaTilde by ring,
        Real.rpow_add hlog0]; ring
    linarith only [hmul, hS_eq]
  have hκ_cast : (κ_j : ℝ) = kappaBound C₁ σ₀ (μ j) δ n d := kappaBoundNat_cast_eq _ _ _ _ _ _
  rcases max_choice ((⌈C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ)⌉ : ℤ) : ℝ)
      ((4 ^ (d + 1) : ℕ) : ℝ) with hmax | hmax
  · have hmax_ge : ((4 ^ (d + 1) : ℕ) : ℝ) ≤
        ((⌈C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ)⌉ : ℤ) : ℝ) := by
      rw [← hmax]; exact le_max_right _ _
    have h4_le : (4 : ℝ) ≤ ((4 ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_succ']; exact Nat.le_mul_of_pos_right 4 (by positivity) :
        4 ≤ 4 ^ (d + 1))
    have hlt := Int.ceil_lt_add_one (C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ))
    have hS12 : (12 : ℝ) ≤ S := by linarith only [h4_le, hmax_ge, hlt, hx_le]
    have h3κ_le_S : (3 * κ_j : ℝ) ≤ S := by
      rw [hκ_cast, kappaBound_def, hmax]
      linarith only [hlt, hx_le, hS12]
    have hb : ∀ N : ℕ, S ≤ (N : ℝ) → 3 * κ_j ≤ N := fun N hN ↦
      (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h3κ_le_S.trans hN)
    exact ⟨hb _ (by rw [Nat.cast_sub (A.lt_of j).le]; exact hseg.hlen j),
      hb _ (by rw [Nat.cast_sub (A.gapStart_le_gapStop j.2.le)]; exact hseg.hgap_left j),
      hb _ (by rw [Nat.cast_sub (A.gapStart_le_gapStop (by omega))]; exact hseg.hgap_right j)⟩
  · have hκ_eq : κ_j = 4 ^ (d + 1) := by
      exact_mod_cast (by rw [hκ_cast, kappaBound_def, hmax] : (κ_j : ℝ) = ((4 ^ (d + 1) : ℕ) : ℝ))
    rw [hκ_eq]
    exact hmin_len

private lemma two_mul_totalLength_le_of_gridBandQ {m rQ : ℕ} {A : AnomalyPartition m}
    {B_grid Q_grid : Finset ℕ} {γ : ℝ} (hm : 0 < m) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hgrid : GridBandQAssump A rQ B_grid Q_grid γ) :
    2 * A.totalLength ≤ m := by
  obtain ⟨_, _, _, hpos, _⟩ := hgrid.hB_exists
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hγm_pos : 0 < γ * (m : ℝ) := mul_pos hγ₀ hm_pos
  have hden_ge : (2 : ℝ) ≤ ((2 * (rQ + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ 2 * (rQ + 1))
  have hinv_le : (1 : ℝ) / ((2 * (rQ + 1) : ℕ) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden_ge
  have hlt : (A.totalLength : ℝ) / (γ * (m : ℝ)) < 1 / 2 := by linarith only [hpos, hinv_le]
  have hmul : (A.totalLength : ℝ) < (1 / 2) * (γ * (m : ℝ)) := (div_lt_iff₀ hγm_pos).mp hlt
  have hle : (2 * A.totalLength : ℝ) ≤ (m : ℝ) := by nlinarith
  exact_mod_cast hle

private lemma probReal_inter_three_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E₁ E₂ E₃ : Set Ω}
    (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂) (h₃ : NullMeasurableSet E₃ P) :
    NullMeasurableSet (E₁ ∩ E₂ ∩ E₃) P ∧
      1 - P.real E₁ᶜ - P.real E₂ᶜ - P.real E₃ᶜ ≤ P.real (E₁ ∩ E₂ ∩ E₃) := by
  refine ⟨(h₁.nullMeasurableSet.inter h₂.nullMeasurableSet).inter h₃, ?_⟩
  have hsub : (E₁ ∩ E₂ ∩ E₃)ᶜ ⊆ E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hω ⊢; tauto
  have hcomp := (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [measureReal_compl₀ ((h₁.nullMeasurableSet.inter h₂.nullMeasurableSet).inter h₃),
    probReal_univ] at hcomp
  linarith only [hcomp]

/-- Monotonicity of `diffCostsLogDeltaThresh` in `C₁₄ ≥ 0`. -/
lemma diffCostsLogDeltaThresh_mono_C14 (K_bound q_pen : ℕ)
    {C₁₃ C₁₄₁ C₁₄₂ C₄ C₅ C₆ lamColl σ₀ : ℝ}
    (hC₁₃ : 0 ≤ C₁₃) (_hC₁₄ : 0 ≤ C₁₄₁) (hC₁₄_le : C₁₄₁ ≤ C₁₄₂) (hC₆ : 0 ≤ C₆)
    (hlam : 0 < lamColl) (hC₄ : 0 < C₄) :
    diffCostsLogDeltaThresh K_bound q_pen C₁₃ C₁₄₁ C₄ C₅ C₆ lamColl σ₀ ≤
      diffCostsLogDeltaThresh K_bound q_pen C₁₃ C₁₄₂ C₄ C₅ C₆ lamColl σ₀ := by
  rw [diffCostsLogDeltaThresh_def, diffCostsLogDeltaThresh_def]
  have hc_ex := costExtraCpConst_pos hlam hC₄
  have hc_min : 0 < min (1 / 2 : ℝ) ((1 / 2) * costExtraCpConst lamColl C₄) :=
    lt_min (by norm_num) (mul_pos (by norm_num) hc_ex)
  have hrt : Real.sqrt C₁₄₁ ≤ Real.sqrt C₁₄₂ := Real.sqrt_le_sqrt hC₁₄_le
  have hrt13 : Real.sqrt (C₁₃ * C₁₄₁) ≤ Real.sqrt (C₁₃ * C₁₄₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hC₁₄_le hC₁₃)
  have hrt6 : Real.sqrt (C₆ * C₁₄₁) ≤ Real.sqrt (C₆ * C₁₄₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hC₁₄_le hC₆)
  have hc_est_le : costEstConst C₁₃ C₁₄₁ C₆ ≤ costEstConst C₁₃ C₁₄₂ C₆ := by
    rw [costEstConst_def, costEstConst_def]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine max_le_max (max_le_max le_rfl (by linarith)) (max_le_max ?_ ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_est_le (by norm_num)) hc_ex.le
  · refine div_le_div_of_nonneg_right ?_ hc_min.le
    have hK_nn : (0 : ℝ) ≤ 8 * (K_bound : ℝ) + 1 := by positivity
    linarith [mul_le_mul_of_nonneg_left hc_est_le hK_nn]

/-- Monotonicity of `finalTrendConst` in `C₁₄ ≥ 0`. -/
lemma finalTrendConst_mono_C14 (K_bound q_pen d_max : ℕ) {C₁₃ C₁₄₁ C₁₄₂ C₅ C₆ σ₀ : ℝ}
    (hC₁₃ : 0 ≤ C₁₃) (_hC₁₄ : 0 ≤ C₁₄₁) (hC₁₄_le : C₁₄₁ ≤ C₁₄₂) (hC₆ : 0 ≤ C₆) :
    finalTrendConst K_bound q_pen d_max C₁₃ C₁₄₁ C₅ C₆ σ₀ ≤
      finalTrendConst K_bound q_pen d_max C₁₃ C₁₄₂ C₅ C₆ σ₀ := by
  rw [finalTrendConst_def, finalTrendConst_def]
  have hlag_nn : 0 ≤ ((d_max : ℝ) + 1) ^ 2 *
      (24 * ((K_bound : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1) := by positivity
  have hrt13 : Real.sqrt (C₁₃ * C₁₄₁) ≤ Real.sqrt (C₁₃ * C₁₄₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hC₁₄_le hC₁₃)
  have hrt6 : Real.sqrt (C₆ * C₁₄₁) ≤ Real.sqrt (C₆ * C₁₄₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hC₁₄_le hC₆)
  refine mul_le_mul_of_nonneg_left (by linarith) hlag_nn

/-- Antitonicity of `finalTrendConst` in `σ₀ > 0`. -/
lemma finalTrendConst_antitone_sigma0 (K_bound q_pen d_max : ℕ) {C₁₃ C₁₄ C₅ C₆ σ₁ σ₂ : ℝ}
    (hC₅ : 0 ≤ C₅) (hσ₁ : 0 < σ₁) (hσ_le : σ₁ ≤ σ₂) :
    finalTrendConst K_bound q_pen d_max C₁₃ C₁₄ C₅ C₆ σ₂ ≤
      finalTrendConst K_bound q_pen d_max C₁₃ C₁₄ C₅ C₆ σ₁ := by
  rw [finalTrendConst_def, finalTrendConst_def]
  have hlag_nn : 0 ≤ ((d_max : ℝ) + 1) ^ 2 *
      (24 * ((K_bound : ℝ) + 1) * ((d_max : ℝ) + 1)) ^ (2 * d_max + 1) := by positivity
  have hdiv : (q_pen : ℝ) * C₅ / σ₂ ≤ (q_pen : ℝ) * C₅ / σ₁ :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hC₅) hσ₁ hσ_le
  exact mul_le_mul_of_nonneg_left (by linarith) hlag_nn

/-- Lag-`D` differencing of `stadInitialTrend` recovers the step-1 selected trend estimate on
`diffVec n D y`. -/
lemma diffVec_stadInitialTrend_eq {n D J : ℕ} [NeZero J] (B_grid Q_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (y : Fin n → ℝ) (lamColl δ : ℝ) :
    diffVec n D (stadInitialTrend D B_grid Q_grid hB hQ U_diff y lamColl δ) =
      (selectTrendAndAnomalies B_grid (Q_grid.image (fun q ↦ q - 1)) hB (hQ.image _)
        U_diff (fun d ↦ diffDesignMatrix n D (d + 1)) (diffVec n D y) lamColl δ
        (iqrScaleEstimate y) n).1 := by
  rw [stadInitialTrend_def, diffVec_trendDesignMatrix, Fin.tail_cons,
    selectTrendAndAnomalies_fst_eq, stadStep1Key_def, l2TrendEstimate_def]

/-- `stadInitialTrend` is a polynomial of degree at most `max 1 (Q_grid.sup id)`. -/
lemma stadInitialTrend_exists_poly {n D J : ℕ} [NeZero J] (B_grid Q_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)))
    (y : Fin n → ℝ) (lamColl δ : ℝ) :
    let d_max := max 1 (Q_grid.sup id)
    ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin n,
      stadInitialTrend D B_grid Q_grid hB hQ U_diff y lamColl δ l =
        ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
  intro d_max
  rw [stadInitialTrend_def]
  have hk := selectTrendKey_mem B_grid (Q_grid.image (fun q ↦ q - 1)) hB (hQ.image _)
    U_diff (fun d ↦ diffDesignMatrix n D (d + 1)) (diffVec n D y) lamColl δ
    (iqrScaleEstimate y) n
  obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp hk.2
  have hq_le : q ≤ Q_grid.sup id := Finset.le_sup (f := id) hq
  exact trendDesignMatrix_mulVec_exists_poly_le
    (by dsimp only [d_max, id] at *; rw [stadStep1Key_def, ← hq_eq]; omega) _

end Helpers

/-! ### Finite-Sample Uniform Propositions 2–3 (`Setting 1(a)` and `Setting 1(b)`) -/

section UniformTrendAndSetB

/-- Uniform high-probability event for Propositions 2 and 3 in **Setting 1(a)** (`Fin n`):
on a single null-measurable event `E_ok` with failure probability at most
`n⁻¹ + 2 * B₀^(q₀ + 1) * traceConstSettingA B₀ q₀ / log n + (1 / 2)^J`, **every** remainder `W`
with `∑ W^2 ≤ C₆ σ₀^2 log n`, **every** `sigmaHat ∈ [C₄ σ₀, C₅ σ₀]`, and **every** `β` satisfy
both `res.2.1 ∈ goodAnomalySet A κ` and `∑ (res.1 - T)^2 ≤ finalTrendConst ... * σ₀^2 * log n`.
-/
theorem proposition_trendAndSetB_uniform_settingA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n J : ℕ} [NeZero J] (hn3 : 3 ≤ n) (model : STADNoiseModel P n)
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (l_rng : Ω → (B : ℕ) → (d : ℕ) → Fin J → Bool)
    (mk_rng : Ω → (B : ℕ) → 0 < B → (d : ℕ) → Fin J → (Fin (d + 1) → Fin B))
    (A : AnomalyPartition n) (μ : Fin A.K → ℝ)
    {B₀ q₀ : ℕ} (hB₀ : B₀ ∈ B_grid) (hq₀ : q₀ ∈ Q_grid)
    (hB₀_pos : 0 < B₀) (h4B : 4 * B₀ * (q₀ + 1) ≤ n)
    (hN_le : subsegmentAnomCount n B₀ q₀ A ≤ B₀)
    {C₁ C₄ C₅ C₆ lamColl δ deltaTilde : ℝ}
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl)
    (hδ : 0 < δ) (_hdeltaTilde : 0 < deltaTilde)
    (hl : ∀ j : Fin J, HasLaw (fun ω ↦ l_rng ω B₀ q₀ j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) P)
    (hmk : ∀ j : Fin J, ∀ k : Fin (q₀ + 1), HasLaw (fun ω ↦ mk_rng ω B₀ hB₀_pos q₀ j k)
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin B₀))) P)
    (hl_indep : ∀ j : Fin J,
      (fun ω ↦ l_rng ω B₀ q₀ j) ⟂ᵢ[P] (fun ω ↦ mk_rng ω B₀ hB₀_pos q₀ j))
    (hmk_indep : ∀ j : Fin J, iIndepFun (fun k ω ↦ mk_rng ω B₀ hB₀_pos q₀ j k) P)
    (hj_indep : iIndepFun (fun j ω ↦ (l_rng ω B₀ q₀ j, mk_rng ω B₀ hB₀_pos q₀ j)) P)
    (hseg : SegmentLengthTrendAssump A μ model.σ₀ δ deltaTilde n)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst (Q_grid.sup id) ≤ C₁)
    (hlog_tilde : 4 * C₁ ≤ (Real.log n) ^ deltaTilde)
    (hmin_len : ∀ j : Fin A.K,
      3 * 4 ^ (Q_grid.sup id + 1) ≤ A.stop j - A.start j ∧
      3 * 4 ^ (Q_grid.sup id + 1) ≤ A.gapStop j.1 - A.gapStart j.1 ∧
      3 * 4 ^ (Q_grid.sup id + 1) ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1))
    (hA_half : 2 * A.totalLength ≤ n)
    (hm_big : 12 * (A.K + 1) * (Q_grid.sup id + 1) ≤ n)
    (hlogδ : diffCostsLogDeltaThresh A.K q₀ (18 * (((Q_grid.sup id : ℕ) : ℝ) + 2))
      (trendErrorConstSettingA C₆ B₀ q₀) C₄ C₅ C₆ lamColl model.σ₀ ≤ (Real.log n) ^ δ) :
    let d_max := Q_grid.sup id
    let C₁₃ : ℝ := 18 * ((d_max : ℝ) + 2)
    let C₁₄ : ℝ := trendErrorConstSettingA C₆ B₀ q₀
    ∃ E_ok : Set Ω, NullMeasurableSet E_ok P ∧
      1 - (n : ℝ)⁻¹ - (2 * (B₀ : ℝ) ^ (q₀ + 1) * traceConstSettingA B₀ q₀) / Real.log n -
        (1 / 2 : ℝ) ^ J ≤ P.real E_ok ∧
      ∀ ω ∈ E_ok, ∀ (W : Fin n → ℝ),
        (∑ l : Fin n, W l ^ 2 ≤ C₆ * model.σ₀ ^ 2 * Real.log n) →
        ∀ (sigmaHat : ℝ), C₄ * model.σ₀ ≤ sigmaHat → sigmaHat ≤ C₅ * model.σ₀ →
        ∀ (β : Fin (q₀ + 1) → ℝ),
          let T := trendDesignMatrix n q₀ *ᵥ β
          let Y : Fin n → ℝ := fun l ↦ A.signal μ l + T l + W l + model.ε ω l
          let U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin n) := fun B d j ↦
            if hBp : 0 < B then samplingUnion n B d (l_rng ω B d j) (mk_rng ω B hBp d j) else ∅
          let res := selectTrendAndAnomalies B_grid Q_grid hB hQ U_choice
            (fun d ↦ trendDesignMatrix n d) Y lamColl δ sigmaHat n
          res.2.1 ∈ goodAnomalySet A (fun j ↦ kappaBound C₁ model.σ₀ (μ j) δ n d_max) ∧
          ∑ i : Fin n, (res.1 i - T i) ^ 2 ≤
            finalTrendConst A.K q₀ d_max C₁₃ C₁₄ C₅ C₆ model.σ₀ *
              model.σ₀ ^ 2 * Real.log n := by
  intro d_max C₁₃ C₁₄
  have hn0 : 0 < n := by omega
  have hlog1 : 1 ≤ Real.log n := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    simpa [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])).le
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  have hC₁₃ : 0 ≤ C₁₃ := by dsimp [C₁₃]; positivity
  have hC₁₄ : 0 ≤ C₁₄ := by
    dsimp only [C₁₄]; rw [trendErrorConstSettingA_def]
    have := traceConstSettingA_pos hB₀_pos q₀; positivity
  have hσ₀ := model.hσ₀
  let X_max := trendDesignMatrix n d_max
  let E₁ : Set Ω := ⋂ a : Fin (n + 1), ⋂ b : Fin (n + 1),
    {ω | noiseProjQuad X_max (segSet n a.1 b.1) (model.ε ω) ≤ C₁₃ * model.σ₀ ^ 2 * Real.log n}
  have hE₁_meas : MeasurableSet E₁ := MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ by
    simp_rw [noiseProjQuad_def]
    exact measurableSet_le (((continuous_norm.comp
      (colSpan X_max (segSet n a.1 b.1)).starProjection.continuous).pow 2).measurable.comp
        ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun l ↦ model.hmeas l.1))) measurable_const
  have hE₁_eq : E₁ = {ω | ∀ S : Finset (Fin n), (∃ a b, S = segSet n a b) →
      noiseProjQuad X_max S (model.ε ω) ≤ C₁₃ * model.σ₀ ^ 2 * Real.log n} := by
    ext ω; constructor
    · rintro hω S ⟨a, b, rfl⟩
      have hseg : segSet n a b = segSet n (min a n) (min b n) := by
        ext l; simp only [mem_segSet]; omega
      rw [hseg]
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hω ⟨min a n, by omega⟩) ⟨min b n, by omega⟩
    · intro hω
      refine Set.mem_iInter.mpr fun a ↦ Set.mem_iInter.mpr fun b ↦ hω _ ⟨a.1, b.1, rfl⟩
  have hE₁_compl : P.real E₁ᶜ ≤ (n : ℝ)⁻¹ := by
    have hnl := lemma_noiseLin_bound_direct hn3 model X_max
    have hC₁₃_eq : 18 * ((Fintype.card (Fin (d_max + 1)) : ℝ) + 1) = C₁₃ := by
      simp [Fintype.card_fin, C₁₃]; ring
    rw [hC₁₃_eq, ← hE₁_eq] at hnl; rw [probReal_compl_eq_one_sub hE₁_meas]
    linarith only [hnl]
  let Param := Bool × (Fin (q₀ + 1) → Fin B₀)
  let bad₂ : Param → Set Ω := fun p ↦
    {ω | model.σ₀ ^ 2 * Real.log n <
      ∑ i : Fin n, ((olsHatOp (trendDesignMatrix n q₀)
        (samplingUnion n B₀ q₀ p.1 p.2) *ᵥ fun u ↦ model.ε ω u.1) i) ^ 2}
  let E₂ : Set Ω := (⋃ p : Param, bad₂ p)ᶜ
  have hbad₂_meas : MeasurableSet (⋃ p : Param, bad₂ p) := MeasurableSet.iUnion fun p ↦
    measurableSet_lt measurable_const (measurable_sum_sq_hatOp _ fun u ↦ model.hmeas u.1)
  have hE₂_meas : MeasurableSet E₂ := hbad₂_meas.compl
  have hE₂_compl : P.real E₂ᶜ ≤
      (2 * (B₀ : ℝ) ^ (q₀ + 1) * traceConstSettingA B₀ q₀) / Real.log n := by
    rw [compl_compl]
    calc P.real (⋃ p : Param, bad₂ p)
        ≤ ∑ p : Param, P.real (bad₂ p) := measureReal_iUnion_fintype_le bad₂
      _ ≤ ∑ _p : Param, (traceConstSettingA B₀ q₀ / Real.log n) :=
          Finset.sum_le_sum fun p _ ↦ probReal_noise_hatOp_settingA_gt_le hB₀_pos h4B hlog0
            model p.1 p.2
      _ = (Fintype.card Param : ℝ) * (traceConstSettingA B₀ q₀ / Real.log n) := by simp
      _ = (2 * (B₀ : ℝ) ^ (q₀ + 1) * traceConstSettingA B₀ q₀) / Real.log n := by
          have hcard : (Fintype.card Param : ℝ) = 2 * (B₀ : ℝ) ^ (q₀ + 1) := by
            simp [Param, Fintype.card_prod, Fintype.card_fin]
          rw [hcard]; ring
  let E₃ : Set Ω := {ω | ∃ j : Fin J,
    ¬ IsAnomalousSet A (samplingUnion n B₀ q₀ (l_rng ω B₀ q₀ j) (mk_rng ω B₀ hB₀_pos q₀ j))}
  have hmeas_lmk : ∀ j : Fin J,
      AEMeasurable (fun ω ↦ (l_rng ω B₀ q₀ j, mk_rng ω B₀ hB₀_pos q₀ j)) P := fun j ↦
    ((hl j).aemeasurable.prodMk (aemeasurable_pi_iff.mpr fun k ↦ (hmk j k).aemeasurable))
  have hE₃_null : NullMeasurableSet E₃ P := by
    rw [show E₃ = ⋃ j : Fin J, (fun ω ↦ (l_rng ω B₀ q₀ j, mk_rng ω B₀ hB₀_pos q₀ j)) ⁻¹'
        {p : Bool × (Fin (q₀ + 1) → Fin B₀) |
          ¬ IsAnomalousSet A (samplingUnion n B₀ q₀ p.1 p.2)} by
      ext ω; simp [E₃]]
    exact NullMeasurableSet.iUnion fun j ↦ (hmeas_lmk j).nullMeasurableSet_preimage
      MeasurableSet.of_discrete
  have hE₃_compl : P.real E₃ᶜ ≤ (1 / 2 : ℝ) ^ J := by
    have hp := prob_exists_good_sample P (fun j ω ↦ l_rng ω B₀ q₀ j)
      (fun j ω ↦ mk_rng ω B₀ hB₀_pos q₀ j) hmeas_lmk hj_indep fun j ↦
        prob_good_sample_single P hB₀_pos hN_le (fun ω ↦ l_rng ω B₀ q₀ j)
          (fun ω ↦ mk_rng ω B₀ hB₀_pos q₀ j) (hl j) (hmk j) (hl_indep j) (hmk_indep j)
    rw [measureReal_compl₀ hE₃_null, probReal_univ]; linarith only [hp]
  obtain ⟨hE_null, hE_prob⟩ := probReal_inter_three_ge P hE₁_meas hE₂_meas hE₃_null
  refine ⟨E₁ ∩ E₂ ∩ E₃, hE_null, by linarith only [hE_prob, hE₁_compl, hE₂_compl, hE₃_compl],
    fun ω ⟨⟨hω1, hω2⟩, hω3⟩ W hW sigmaHat hσ_lo hσ_hi β ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := hω3
  have hnoise_all : ∀ S, (∃ a b, S = segSet n a b) →
      noiseProjQuad X_max S (model.ε ω) ≤ C₁₃ * model.σ₀ ^ 2 * Real.log n := by
    rw [hE₁_eq] at hω1; exact hω1
  have hnoise_hat : ∑ i : Fin n, ((olsHatOp (trendDesignMatrix n q₀)
      (samplingUnion n B₀ q₀ (l_rng ω B₀ q₀ j₀) (mk_rng ω B₀ hB₀_pos q₀ j₀)) *ᵥ
        fun u ↦ model.ε ω u.1) i) ^ 2 ≤ model.σ₀ ^ 2 * Real.log n := by
    simp only [E₂, Set.mem_compl_iff, Set.mem_iUnion, not_exists, bad₂, Set.mem_ofPred_eq,
      not_lt] at hω2
    exact hω2 (l_rng ω B₀ q₀ j₀, mk_rng ω B₀ hB₀_pos q₀ j₀)
  let U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin n) := fun B d j ↦
    if hBp : 0 < B then samplingUnion n B d (l_rng ω B d j) (mk_rng ω B hBp d j) else ∅
  have hU_eq : U_choice B₀ q₀ j₀ =
      samplingUnion n B₀ q₀ (l_rng ω B₀ q₀ j₀) (mk_rng ω B₀ hB₀_pos q₀ j₀) := by
    simp only [U_choice, hB₀_pos, ↓reduceDIte]
  have hTtilde_err : ∑ i : Fin n,
      (l2TrendEstimate (trendDesignMatrix n q₀) (U_choice B₀ q₀ j₀)
        (fun l ↦ A.signal μ l + (trendDesignMatrix n q₀ *ᵥ β) l + W l + model.ε ω l) i -
        (trendDesignMatrix n q₀ *ᵥ β) i) ^ 2 ≤ C₁₄ * model.σ₀ ^ 2 * Real.log n := by
    rw [hU_eq]
    have hdet := sum_sq_l2TrendEstimate_sub_trend_le (trendDesignMatrix n q₀)
      (samplingUnion n B₀ q₀ (l_rng ω B₀ q₀ j₀) (mk_rng ω B₀ hB₀_pos q₀ j₀))
      (isUnit_det_gramMatrix_restrictedDesign_trend hB₀_pos h4B _ _)
      A μ hj₀ β W (model.ε ω) (sum_sq_olsHatOp_settingA_le hB₀_pos h4B _ _)
    have htr_pos := traceConstSettingA_pos hB₀_pos q₀
    dsimp only [C₁₄]; rw [trendErrorConstSettingA_def]
    have heq : A.signal μ + trendDesignMatrix n q₀ *ᵥ β + W + model.ε ω =
        fun l ↦ A.signal μ l + (trendDesignMatrix n q₀ *ᵥ β) l + W l + model.ε ω l := rfl
    rw [heq] at hdet; nlinarith
  have hq₀_le : q₀ ≤ d_max := Finset.le_sup (f := id) hq₀
  have hX_deg_poly : ∀ d ∈ Q_grid, ∀ γ : Fin (d + 1) → ℝ, ∃ γ' : Fin (d_max + 1) → ℝ,
      ∀ l : Fin n, (trendDesignMatrix n d *ᵥ γ) l =
        ∑ j : Fin (d_max + 1), γ' j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) :=
    fun d hd γ ↦ trendDesignMatrix_mulVec_exists_poly_le (Finset.le_sup (f := id) hd) γ
  have hκ_gaps : ∀ j : Fin A.K,
      let κ_j := kappaBoundNat C₁ model.σ₀ (μ j) δ n d_max
      3 * κ_j ≤ A.stop j - A.start j ∧
        3 * κ_j ≤ A.gapStop j.1 - A.gapStart j.1 ∧
        3 * κ_j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1) :=
    fun j ↦ three_mul_kappaBoundNat_le_of_min_len hseg hlog1 hlog_tilde j (hmin_len j)
  let Y : Fin n → ℝ :=
    fun l ↦ A.signal μ l + (trendDesignMatrix n q₀ *ᵥ β) l + W l + model.ε ω l
  let res := selectTrendAndAnomalies B_grid Q_grid hB hQ U_choice
    (fun d ↦ trendDesignMatrix n d) Y lamColl δ sigmaHat n
  have hgood := proposition_withinSetB_det hn0 B_grid Q_grid hB hQ U_choice
    (fun d ↦ trendDesignMatrix n d) X_max (const_mem_colSpan_trend n d_max)
    (poly_mem_colSpan_trend n d_max) (trendDesignMatrix_mulVec_exists_poly_le le_rfl)
    hX_deg_poly hσ₀ hC₄_pos hC₅_ge hσ_lo hσ_hi hC₁₃ hC₁₄ hC₆ hlam hδ hC₁ hlog1
    hB₀ hq₀ hlogδ (fun _ ↦ rfl) (trendDesignMatrix_mulVec_exists_poly_le hq₀_le β)
    hTtilde_err hW hnoise_all hseg.hμ_ne hκ_gaps
  refine ⟨hgood, ?_⟩
  have hσ_nn : 0 ≤ sigmaHat := (mul_nonneg hC₄_pos.le hσ₀.le).trans hσ_lo
  have hsel := selectTrendAndAnomalies_fst_le B_grid Q_grid hB hQ U_choice
    (fun d ↦ trendDesignMatrix n d) Y lamColl δ sigmaHat n hσ_nn hn0 hB₀ hq₀ j₀
  have hmin := capaMinimizer_le
    (Y - l2TrendEstimate (trendDesignMatrix n q₀) (U_choice B₀ q₀ j₀) Y) lamColl δ sigmaHat n A μ
  have hcost_le : capaCost (Y - res.1) res.2.1 res.2.2 lamColl δ sigmaHat n ≤
      capaCost (Y - l2TrendEstimate (trendDesignMatrix n q₀) (U_choice B₀ q₀ j₀) Y)
        A μ lamColl δ sigmaHat n + (q₀ : ℝ) * sigmaHat * Real.log n := by
    dsimp only [res] at hsel ⊢; rw [trendSelectObj_def] at hsel; linarith only [hsel, hmin]
  obtain ⟨B_hat, _, d_hat, hd_hat, j_hat, hres1⟩ := selectTrendAndAnomalies_fst_mem B_grid Q_grid
    hB hQ U_choice (fun d ↦ trendDesignMatrix n d) Y lamColl δ sigmaHat n
  have hThat_poly : ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin n,
      res.1 l = ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
    dsimp only [res]; rw [hres1, l2TrendEstimate_def]; exact hX_deg_poly d_hat hd_hat _
  have hTcand_poly : ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin n,
      l2TrendEstimate (trendDesignMatrix n q₀) (U_choice B₀ q₀ j₀) Y l =
        ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
    rw [l2TrendEstimate_def]; exact hX_deg_poly q₀ hq₀ _
  exact proposition_goodFinalTrendEstimate_det hn0 X_max (const_mem_colSpan_trend n d_max)
    (poly_mem_colSpan_trend n d_max) hσ₀ (hC₄_pos.le.trans hC₅_ge) hσ_hi hC₁₃ hC₁₄ hC₆
    hlog1 (fun _ ↦ rfl) (trendDesignMatrix_mulVec_exists_poly_le hq₀_le β)
    hThat_poly hTcand_poly hTtilde_err hW hnoise_all hκ_gaps
    hA_half hm_big hgood hcost_le

/-- Uniform high-probability event for Propositions 2 and 3 in **Setting 1(b)** (`Fin (n - D)`):
same simultaneous localization (`res.2.1 ∈ goodAnomalySet A_D κ`) and `O(σ₀² log n)` trend
estimation guarantee over all `W_D`, `sigmaHat ∈ [C₄ σ₀, C₅ σ₀]`, and `β_D` on `Fin (n - D)`. -/
theorem proposition_trendAndSetB_uniform_settingB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n D J : ℕ} [NeZero J] (hn3 : 3 ≤ n) (hD : 0 < D) (h2D : 2 * D ≤ n)
    (model : STADNoiseModel P n) (B_grid D_grid : Finset ℕ) (hB : B_grid.Nonempty)
    (hDg : D_grid.Nonempty) (l_rng : Ω → (B : ℕ) → (d : ℕ) → Fin J → Bool)
    (mk_rng : Ω → (B : ℕ) → 0 < B → (d : ℕ) → Fin J → (Fin (d + 1) → Fin B))
    (A_D : AnomalyPartition (n - D)) (μ_D : Fin A_D.K → ℝ)
    {B₀ d₀ : ℕ} (hB₀ : B₀ ∈ B_grid) (hd₀ : d₀ ∈ D_grid)
    (hB₀_pos : 0 < B₀) (h4B : 4 * B₀ * (d₀ + 1) ≤ n - D)
    (hN_le : subsegmentAnomCount (n - D) B₀ d₀ A_D ≤ B₀)
    {C₁ C₄ C₅ C₆ lamColl δ deltaTilde : ℝ}
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl)
    (hδ : 0 < δ) (_hdeltaTilde : 0 < deltaTilde)
    (hl : ∀ j : Fin J, HasLaw (fun ω ↦ l_rng ω B₀ d₀ j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) P)
    (hmk : ∀ j : Fin J, ∀ k : Fin (d₀ + 1), HasLaw (fun ω ↦ mk_rng ω B₀ hB₀_pos d₀ j k)
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin B₀))) P)
    (hl_indep : ∀ j : Fin J,
      (fun ω ↦ l_rng ω B₀ d₀ j) ⟂ᵢ[P] (fun ω ↦ mk_rng ω B₀ hB₀_pos d₀ j))
    (hmk_indep : ∀ j : Fin J, iIndepFun (fun k ω ↦ mk_rng ω B₀ hB₀_pos d₀ j k) P)
    (hj_indep : iIndepFun (fun j ω ↦ (l_rng ω B₀ d₀ j, mk_rng ω B₀ hB₀_pos d₀ j)) P)
    (hseg : SegmentLengthTrendAssump A_D μ_D model.σ₀ δ deltaTilde n)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst (D_grid.sup id) ≤ C₁)
    (hlog_tilde : 4 * C₁ ≤ (Real.log n) ^ deltaTilde)
    (hmin_len : ∀ j : Fin A_D.K,
      3 * 4 ^ (D_grid.sup id + 1) ≤ A_D.stop j - A_D.start j ∧
      3 * 4 ^ (D_grid.sup id + 1) ≤ A_D.gapStop j.1 - A_D.gapStart j.1 ∧
      3 * 4 ^ (D_grid.sup id + 1) ≤ A_D.gapStop (j.1 + 1) - A_D.gapStart (j.1 + 1))
    (hA_half : 2 * A_D.totalLength ≤ n - D)
    (hm_big : 12 * (A_D.K + 1) * (D_grid.sup id + 1) ≤ n - D)
    (hlogδ : diffCostsLogDeltaThresh A_D.K d₀ (72 * (((D_grid.sup id : ℕ) : ℝ) + 2))
      (trendErrorConstSettingB C₆ B₀ d₀) C₄ C₅ C₆ lamColl model.σ₀ ≤ (Real.log n) ^ δ) :
    let d_max := D_grid.sup id
    let C₁₃ : ℝ := 72 * ((d_max : ℝ) + 2)
    let C₁₄ : ℝ := trendErrorConstSettingB C₆ B₀ d₀
    ∃ E_ok : Set Ω, NullMeasurableSet E_ok P ∧
      1 - (n : ℝ)⁻¹ -
        (2 * (B₀ : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B₀ d₀)) / Real.log n -
        (1 / 2 : ℝ) ^ J ≤ P.real E_ok ∧
      ∀ ω ∈ E_ok, ∀ (W_D : Fin (n - D) → ℝ),
        (∑ l : Fin (n - D), W_D l ^ 2 ≤ C₆ * model.σ₀ ^ 2 * Real.log n) →
        ∀ (sigmaHat : ℝ), C₄ * model.σ₀ ≤ sigmaHat → sigmaHat ≤ C₅ * model.σ₀ →
        ∀ (β_D : Fin (d₀ + 1) → ℝ),
          let T_D := diffDesignMatrix n D (d₀ + 1) *ᵥ β_D
          let Y_D : Fin (n - D) → ℝ :=
            fun l ↦ A_D.signal μ_D l + T_D l + W_D l + diffVec n D (model.ε ω) l
          let U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)) := fun B d j ↦
            if hBp : 0 < B then
              samplingUnion (n - D) B d (l_rng ω B d j) (mk_rng ω B hBp d j)
            else ∅
          let res := selectTrendAndAnomalies B_grid D_grid hB hDg U_choice
            (fun d ↦ diffDesignMatrix n D (d + 1)) Y_D lamColl δ sigmaHat n
          res.2.1 ∈ goodAnomalySet A_D (fun j ↦ kappaBound C₁ model.σ₀ (μ_D j) δ n d_max) ∧
          ∑ i : Fin (n - D), (res.1 i - T_D i) ^ 2 ≤
            finalTrendConst A_D.K d₀ d_max C₁₃ C₁₄ C₅ C₆ model.σ₀ *
              model.σ₀ ^ 2 * Real.log n := by
  intro d_max C₁₃ C₁₄
  have hn0 : 0 < n := by omega
  have hlog1 : 1 ≤ Real.log n := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    simpa [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])).le
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  have hC₁₃ : 0 ≤ C₁₃ := by dsimp [C₁₃]; positivity
  have hC₁₄ : 0 ≤ C₁₄ := by
    dsimp only [C₁₄]; rw [trendErrorConstSettingB_def]
    have := traceConstSettingB_pos hB₀_pos d₀; positivity
  have hσ₀ := model.hσ₀
  let X_max := diffDesignMatrix n D (d_max + 1)
  have hdiff_meas : ∀ i : Fin (n - D), Measurable (fun ω ↦ diffVec n D (model.ε ω) i) :=
    fun i ↦ by simp_rw [diffVec_apply]; exact (model.hmeas _).sub (model.hmeas _)
  let E₁ : Set Ω := ⋂ a : Fin (n - D + 1), ⋂ b : Fin (n - D + 1),
    {ω | noiseProjQuad X_max (segSet (n - D) a.1 b.1) (diffVec n D (model.ε ω)) ≤
      C₁₃ * model.σ₀ ^ 2 * Real.log n}
  have hE₁_meas : MeasurableSet E₁ := MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ by
    simp_rw [noiseProjQuad_def]
    exact measurableSet_le (((continuous_norm.comp
      (colSpan X_max (segSet (n - D) a.1 b.1)).starProjection.continuous).pow 2).measurable.comp
        ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun l ↦ hdiff_meas l.1))) measurable_const
  have hE₁_eq : E₁ = {ω | ∀ S : Finset (Fin (n - D)), (∃ a b, S = segSet (n - D) a b) →
      noiseProjQuad X_max S (diffVec n D (model.ε ω)) ≤ C₁₃ * model.σ₀ ^ 2 * Real.log n} := by
    ext ω; constructor
    · rintro hω S ⟨a, b, rfl⟩
      have hseg : segSet (n - D) a b = segSet (n - D) (min a (n - D)) (min b (n - D)) := by
        ext l; simp only [mem_segSet]; omega
      rw [hseg]
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hω ⟨min a (n - D), by omega⟩)
        ⟨min b (n - D), by omega⟩
    · intro hω
      refine Set.mem_iInter.mpr fun a ↦ Set.mem_iInter.mpr fun b ↦ hω _ ⟨a.1, b.1, rfl⟩
  have hE₁_compl : P.real E₁ᶜ ≤ (n : ℝ)⁻¹ := by
    have hnl := lemma_noiseLin_bound_diff hn3 model X_max
    have hC₁₃_eq : 72 * ((Fintype.card (Fin (d_max + 1)) : ℝ) + 1) = C₁₃ := by
      simp [Fintype.card_fin, C₁₃]; ring
    rw [hC₁₃_eq, ← hE₁_eq] at hnl; rw [probReal_compl_eq_one_sub hE₁_meas]
    linarith only [hnl]
  let Param := Bool × (Fin (d₀ + 1) → Fin B₀)
  let bad₂ : Param → Set Ω := fun p ↦
    {ω | model.σ₀ ^ 2 * Real.log n <
      ∑ i : Fin (n - D), ((olsHatOp (diffDesignMatrix n D (d₀ + 1))
        (samplingUnion (n - D) B₀ d₀ p.1 p.2) *ᵥ
          fun u ↦ diffVec n D (model.ε ω) u.1) i) ^ 2}
  let E₂ : Set Ω := (⋃ p : Param, bad₂ p)ᶜ
  have hbad₂_meas : MeasurableSet (⋃ p : Param, bad₂ p) := MeasurableSet.iUnion fun p ↦
    measurableSet_lt measurable_const (measurable_sum_sq_hatOp _ fun u ↦ hdiff_meas u.1)
  have hE₂_meas : MeasurableSet E₂ := hbad₂_meas.compl
  have hE₂_compl : P.real E₂ᶜ ≤
      (2 * (B₀ : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B₀ d₀)) / Real.log n := by
    rw [compl_compl]
    calc P.real (⋃ p : Param, bad₂ p)
        ≤ ∑ p : Param, P.real (bad₂ p) := measureReal_iUnion_fintype_le bad₂
      _ ≤ ∑ _p : Param, ((4 * traceConstSettingB B₀ d₀) / Real.log n) :=
          Finset.sum_le_sum fun p _ ↦ probReal_noise_hatOp_settingB_gt_le hB₀_pos hD h2D h4B
            hlog0 model p.1 p.2
      _ = (Fintype.card Param : ℝ) * ((4 * traceConstSettingB B₀ d₀) / Real.log n) := by simp
      _ = (2 * (B₀ : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B₀ d₀)) / Real.log n := by
          have hcard : (Fintype.card Param : ℝ) = 2 * (B₀ : ℝ) ^ (d₀ + 1) := by
            simp [Param, Fintype.card_prod, Fintype.card_fin]
          rw [hcard]; ring
  let E₃ : Set Ω := {ω | ∃ j : Fin J, ¬ IsAnomalousSet A_D
    (samplingUnion (n - D) B₀ d₀ (l_rng ω B₀ d₀ j) (mk_rng ω B₀ hB₀_pos d₀ j))}
  have hmeas_lmk : ∀ j : Fin J,
      AEMeasurable (fun ω ↦ (l_rng ω B₀ d₀ j, mk_rng ω B₀ hB₀_pos d₀ j)) P := fun j ↦
    ((hl j).aemeasurable.prodMk (aemeasurable_pi_iff.mpr fun k ↦ (hmk j k).aemeasurable))
  have hE₃_null : NullMeasurableSet E₃ P := by
    rw [show E₃ = ⋃ j : Fin J, (fun ω ↦ (l_rng ω B₀ d₀ j, mk_rng ω B₀ hB₀_pos d₀ j)) ⁻¹'
        {p : Bool × (Fin (d₀ + 1) → Fin B₀) |
          ¬ IsAnomalousSet A_D (samplingUnion (n - D) B₀ d₀ p.1 p.2)} by
      ext ω; simp [E₃]]
    exact NullMeasurableSet.iUnion fun j ↦ (hmeas_lmk j).nullMeasurableSet_preimage
      MeasurableSet.of_discrete
  have hE₃_compl : P.real E₃ᶜ ≤ (1 / 2 : ℝ) ^ J := by
    have hp := prob_exists_good_sample P (fun j ω ↦ l_rng ω B₀ d₀ j)
      (fun j ω ↦ mk_rng ω B₀ hB₀_pos d₀ j) hmeas_lmk hj_indep fun j ↦
        prob_good_sample_single P hB₀_pos hN_le (fun ω ↦ l_rng ω B₀ d₀ j)
          (fun ω ↦ mk_rng ω B₀ hB₀_pos d₀ j) (hl j) (hmk j) (hl_indep j) (hmk_indep j)
    rw [measureReal_compl₀ hE₃_null, probReal_univ]; linarith only [hp]
  obtain ⟨hE_null, hE_prob⟩ := probReal_inter_three_ge P hE₁_meas hE₂_meas hE₃_null
  refine ⟨E₁ ∩ E₂ ∩ E₃, hE_null, by linarith only [hE_prob, hE₁_compl, hE₂_compl, hE₃_compl],
    fun ω ⟨⟨hω1, hω2⟩, hω3⟩ W_D hW sigmaHat hσ_lo hσ_hi β_D ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := hω3
  have hnoise_all : ∀ S, (∃ a b, S = segSet (n - D) a b) →
      noiseProjQuad X_max S (diffVec n D (model.ε ω)) ≤ C₁₃ * model.σ₀ ^ 2 * Real.log n := by
    rw [hE₁_eq] at hω1; exact hω1
  have hnoise_hat : ∑ i : Fin (n - D), ((olsHatOp (diffDesignMatrix n D (d₀ + 1))
      (samplingUnion (n - D) B₀ d₀ (l_rng ω B₀ d₀ j₀) (mk_rng ω B₀ hB₀_pos d₀ j₀)) *ᵥ
        fun u ↦ diffVec n D (model.ε ω) u.1) i) ^ 2 ≤ model.σ₀ ^ 2 * Real.log n := by
    simp only [E₂, Set.mem_compl_iff, Set.mem_iUnion, not_exists, bad₂, Set.mem_ofPred_eq,
      not_lt] at hω2
    exact hω2 (l_rng ω B₀ d₀ j₀, mk_rng ω B₀ hB₀_pos d₀ j₀)
  let U_choice : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)) := fun B d j ↦
    if hBp : 0 < B then samplingUnion (n - D) B d (l_rng ω B d j) (mk_rng ω B hBp d j) else ∅
  have hU_eq : U_choice B₀ d₀ j₀ =
      samplingUnion (n - D) B₀ d₀ (l_rng ω B₀ d₀ j₀) (mk_rng ω B₀ hB₀_pos d₀ j₀) := by
    simp only [U_choice, hB₀_pos, ↓reduceDIte]
  have hTtilde_err : ∑ i : Fin (n - D),
      (l2TrendEstimate (diffDesignMatrix n D (d₀ + 1)) (U_choice B₀ d₀ j₀)
        (fun l ↦ A_D.signal μ_D l + (diffDesignMatrix n D (d₀ + 1) *ᵥ β_D) l +
          W_D l + diffVec n D (model.ε ω) l) i -
        (diffDesignMatrix n D (d₀ + 1) *ᵥ β_D) i) ^ 2 ≤
      C₁₄ * model.σ₀ ^ 2 * Real.log n := by
    rw [hU_eq]
    have hdet := sum_sq_l2TrendEstimate_sub_trend_le (diffDesignMatrix n D (d₀ + 1))
      (samplingUnion (n - D) B₀ d₀ (l_rng ω B₀ d₀ j₀) (mk_rng ω B₀ hB₀_pos d₀ j₀))
      (isUnit_det_gramMatrix_restrictedDesign_diff hB₀_pos hD h2D h4B _ _)
      A_D μ_D hj₀ β_D W_D (diffVec n D (model.ε ω))
      (sum_sq_olsHatOp_settingB_le hB₀_pos hD h2D h4B _ _)
    have htr_pos := traceConstSettingB_pos hB₀_pos d₀
    dsimp only [C₁₄]; rw [trendErrorConstSettingB_def]
    have heq : A_D.signal μ_D + diffDesignMatrix n D (d₀ + 1) *ᵥ β_D + W_D +
          diffVec n D (model.ε ω) =
        fun l ↦ A_D.signal μ_D l + (diffDesignMatrix n D (d₀ + 1) *ᵥ β_D) l +
          W_D l + diffVec n D (model.ε ω) l := rfl
    rw [heq] at hdet; nlinarith
  have hd₀_le : d₀ ≤ d_max := Finset.le_sup (f := id) hd₀
  have hX_deg_poly : ∀ d ∈ D_grid, ∀ γ : Fin (d + 1) → ℝ, ∃ γ' : Fin (d_max + 1) → ℝ,
      ∀ l : Fin (n - D), (diffDesignMatrix n D (d + 1) *ᵥ γ) l =
        ∑ j : Fin (d_max + 1), γ' j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) :=
    fun d hd γ ↦ diffDesignMatrix_mulVec_exists_poly_le (Finset.le_sup (f := id) hd) γ
  have hκ_gaps : ∀ j : Fin A_D.K,
      let κ_j := kappaBoundNat C₁ model.σ₀ (μ_D j) δ n d_max
      3 * κ_j ≤ A_D.stop j - A_D.start j ∧
        3 * κ_j ≤ A_D.gapStop j.1 - A_D.gapStart j.1 ∧
        3 * κ_j ≤ A_D.gapStop (j.1 + 1) - A_D.gapStart (j.1 + 1) :=
    fun j ↦ three_mul_kappaBoundNat_le_of_min_len hseg hlog1 hlog_tilde j (hmin_len j)
  let Y_D : Fin (n - D) → ℝ := fun l ↦
    A_D.signal μ_D l + (diffDesignMatrix n D (d₀ + 1) *ᵥ β_D) l +
      W_D l + diffVec n D (model.ε ω) l
  let res := selectTrendAndAnomalies B_grid D_grid hB hDg U_choice
    (fun d ↦ diffDesignMatrix n D (d + 1)) Y_D lamColl δ sigmaHat n
  have hgood := proposition_withinSetB_det hn0 B_grid D_grid hB hDg U_choice
    (fun d ↦ diffDesignMatrix n D (d + 1)) X_max (const_mem_colSpan_diff n D d_max hD hn0)
    (poly_mem_colSpan_diff n D d_max hD hn0) (diffDesignMatrix_mulVec_exists_poly_le le_rfl)
    hX_deg_poly hσ₀ hC₄_pos hC₅_ge hσ_lo hσ_hi hC₁₃ hC₁₄ hC₆ hlam hδ hC₁ hlog1
    hB₀ hd₀ hlogδ (fun _ ↦ rfl) (diffDesignMatrix_mulVec_exists_poly_le hd₀_le β_D)
    hTtilde_err hW hnoise_all hseg.hμ_ne hκ_gaps
  refine ⟨hgood, ?_⟩
  have hσ_nn : 0 ≤ sigmaHat := (mul_nonneg hC₄_pos.le hσ₀.le).trans hσ_lo
  have hsel := selectTrendAndAnomalies_fst_le B_grid D_grid hB hDg U_choice
    (fun d ↦ diffDesignMatrix n D (d + 1)) Y_D lamColl δ sigmaHat n hσ_nn hn0 hB₀ hd₀ j₀
  have hmin := capaMinimizer_le
    (Y_D - l2TrendEstimate (diffDesignMatrix n D (d₀ + 1)) (U_choice B₀ d₀ j₀) Y_D)
    lamColl δ sigmaHat n A_D μ_D
  have hcost_le : capaCost (Y_D - res.1) res.2.1 res.2.2 lamColl δ sigmaHat n ≤
      capaCost (Y_D - l2TrendEstimate (diffDesignMatrix n D (d₀ + 1)) (U_choice B₀ d₀ j₀) Y_D)
        A_D μ_D lamColl δ sigmaHat n + (d₀ : ℝ) * sigmaHat * Real.log n := by
    dsimp only [res] at hsel ⊢; rw [trendSelectObj_def] at hsel; linarith only [hsel, hmin]
  obtain ⟨B_hat, _, d_hat, hd_hat, j_hat, hres1⟩ := selectTrendAndAnomalies_fst_mem B_grid D_grid
    hB hDg U_choice (fun d ↦ diffDesignMatrix n D (d + 1)) Y_D lamColl δ sigmaHat n
  have hThat_poly : ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin (n - D),
      res.1 l = ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
    dsimp only [res]; rw [hres1, l2TrendEstimate_def]; exact hX_deg_poly d_hat hd_hat _
  have hTcand_poly : ∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin (n - D),
      l2TrendEstimate (diffDesignMatrix n D (d₀ + 1)) (U_choice B₀ d₀ j₀) Y_D l =
        ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
    rw [l2TrendEstimate_def]; exact hX_deg_poly d₀ hd₀ _
  exact proposition_goodFinalTrendEstimate_det hn0 X_max
    (const_mem_colSpan_diff n D d_max hD hn0) (poly_mem_colSpan_diff n D d_max hD hn0)
    hσ₀ (hC₄_pos.le.trans hC₅_ge) hσ_hi hC₁₃ hC₁₄ hC₆ hlog1 (fun _ ↦ rfl)
    (diffDesignMatrix_mulVec_exists_poly_le hd₀_le β_D) hThat_poly hTcand_poly hTtilde_err
    hW hnoise_all hκ_gaps hA_half hm_big hgood hcost_le

end UniformTrendAndSetB

/-! ### Asymptotic Propositions 2–3 (`Setting 1(a)` and `Setting 1(b)`) -/

section AsymptoticTrendAndSetB

private lemma tendsto_rpow_log_ge (c δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, c ≤ (Real.log n) ^ δ :=
  (((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop c

private lemma tendsto_one_sub_grid_tail {J : ℕ → ℕ}
    (hJ : Filter.Tendsto J Filter.atTop Filter.atTop) (C_tr : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹ - C_tr / Real.log n - (1 / 2 : ℝ) ^ (J n))
      Filter.atTop (𝓝 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ ↦ C_tr / Real.log n) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h3 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (J n)) Filter.atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hJ
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2).sub h3

private lemma eventually_settingA_event {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)] (l_rng : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
    (mk_rng : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
    (K_bound rQ P_per : ℕ) (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ)
    (β : ℕ → Fin (rQ + 1) → ℝ) (W : ∀ n, Fin n → ℝ) (sigmaHat : ℕ → ℝ)
    {C₁ C₄ C₅ C₆ lamColl δ deltaTilde γ σ_min : ℝ}
    (hK : ∀ᶠ n in Filter.atTop, (A n).K ≤ K_bound)
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₆ : 0 < C₆) (hlam : 0 < lamColl)
    (hδ : 0 < δ) (hdeltaTilde : 0 < deltaTilde) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hσ_min : 0 < σ_min)
    (hσ_lo_seq : ∀ᶠ n in Filter.atTop, σ_min ≤ (model n).σ₀)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst (Q_grid.sup id) ≤ C₁)
    (hl : ∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng n ω B rQ j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n))
    (hmk : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (rQ + 1),
      HasLaw (fun ω ↦ mk_rng n ω B hBp rQ j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n))
    (hl_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      (fun ω ↦ l_rng n ω B rQ j) ⟂ᵢ[P n] (fun ω ↦ mk_rng n ω B hBp rQ j))
    (hmk_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      iIndepFun (fun k ω ↦ mk_rng n ω B hBp rQ j k) (P n))
    (hj_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng n ω B rQ j, mk_rng n ω B hBp rQ j)) (P n))
    (hseg : ∀ᶠ n in Filter.atTop, SegmentLengthTrendAssump (A n) (μ n) (model n).σ₀ δ deltaTilde n)
    (hgrid : ∀ᶠ n in Filter.atTop, GridBandQAssump (A n) rQ B_grid Q_grid γ)
    (hmin_len : ∀ᶠ n in Filter.atTop, ∀ j : Fin (A n).K,
      3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).stop j - (A n).start j ∧
      3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).gapStop j.1 - (A n).gapStart j.1 ∧
      3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).gapStop (j.1 + 1) - (A n).gapStart (j.1 + 1))
    (hset : ∀ᶠ n in Filter.atTop,
      TrendSetting (A n) (μ n) rQ P_per (trendDesignMatrix n rQ *ᵥ β n) (W n)
        (model n).σ₀ (sigmaHat n) C₄ C₅ C₆ n) :
    let d_max := Q_grid.sup id
    let C₁₃ : ℝ := 18 * ((d_max : ℝ) + 2)
    let C₁₄_sup : ℝ :=
      B_grid.sup' hB fun B ↦ if 0 < B then trendErrorConstSettingA C₆ B rQ else 0
    let C_tr : ℝ :=
      B_grid.sup' hB fun B ↦ if 0 < B then 2 * (B : ℝ) ^ (rQ + 1) * traceConstSettingA B rQ else 0
    let C₇ : ℝ := finalTrendConst K_bound rQ d_max C₁₃ C₁₄_sup C₅ C₆ σ_min
    0 < C₇ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ E_ok : Set (Ω n),
        1 - (n : ℝ)⁻¹ - C_tr / Real.log n - (1 / 2 : ℝ) ^ (J n) ≤ (P n).real E_ok ∧
        ∀ ω ∈ E_ok,
          let T := trendDesignMatrix n rQ *ᵥ β n
          let Y : Fin n → ℝ := fun l ↦ (A n).signal (μ n) l + T l + W n l + (model n).ε ω l
          let U_choice : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin n) := fun B d j ↦
            if hBp : 0 < B then
              samplingUnion n B d (l_rng n ω B d j) (mk_rng n ω B hBp d j)
            else ∅
          let res := selectTrendAndAnomalies B_grid Q_grid hB hQ U_choice
            (fun d ↦ trendDesignMatrix n d) Y lamColl δ (sigmaHat n) n
          res.2.1 ∈ goodAnomalySet (A n) (fun j ↦ kappaBound C₁ (model n).σ₀ (μ n j) δ n d_max) ∧
          ∑ i : Fin n, (res.1 i - T i) ^ 2 ≤ C₇ * (model n).σ₀ ^ 2 * Real.log n := by
  intro d_max C₁₃ C₁₄_sup C_tr C₇
  have hC₁₃ : 0 < C₁₃ := by dsimp [C₁₃]; positivity
  have hC₅_pos : 0 < C₅ := hC₄_pos.trans_le hC₅_ge
  have hC₁₄_sup_nn : 0 ≤ C₁₄_sup := by
    obtain ⟨b, hb⟩ := hB
    refine le_trans ?_ (Finset.le_sup' (fun B ↦ if 0 < B then
      trendErrorConstSettingA C₆ B rQ else 0) hb)
    split_ifs with hbp
    · exact (trendErrorConstSettingA_pos hC₆ hbp rQ).le
    · exact le_rfl
  have hC₇_pos : 0 < C₇ := by
    dsimp only [C₇]; rw [finalTrendConst_def]
    have hmc : 0 < missCpConst d_max := missCpConst_pos d_max
    have hc_lin_pos : 0 < Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) + Real.sqrt C₆ := by
      have : 0 < Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) :=
        Real.sqrt_pos.mpr (by positivity)
      linarith [Real.sqrt_nonneg C₆]
    have hsq_pos : 0 < (Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) + Real.sqrt C₆) ^ 2 :=
      sq_pos_of_pos hc_lin_pos
    have htot_pos : 0 < 4 * (Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) + Real.sqrt C₆) ^ 2 +
        2 * (2 * Real.sqrt (C₁₃ * C₁₄_sup) + 2 * Real.sqrt (C₆ * C₁₄_sup) + C₁₄_sup +
          (rQ : ℝ) * C₅ / σ_min) := by
      have : 0 ≤ 2 * Real.sqrt (C₁₃ * C₁₄_sup) + 2 * Real.sqrt (C₆ * C₁₄_sup) + C₁₄_sup +
          (rQ : ℝ) * C₅ / σ_min := by positivity
      linarith
    have hanom_pos : 0 < (K_bound : ℝ) * (14 / missCpConst d_max +
        6 / missCpConst d_max ^ 2) + 1 := by positivity
    positivity
  refine ⟨hC₇_pos, ?_⟩
  let B_sup := B_grid.sup id
  have hB_pos : ∀ B ∈ B_grid, B ≤ B_sup := fun _ h ↦ Finset.le_sup (f := id) h
  let N_B : ℕ := Nat.ceil (((B_sup * 2 * (rQ + 1) : ℕ) : ℝ) / (1 - γ)) +
    4 * B_sup * (rQ + 1) + 12 * (K_bound + 1) * (d_max + 1) + 3
  have hlogδ_thr := tendsto_rpow_log_ge
    (diffCostsLogDeltaThresh K_bound rQ C₁₃ C₁₄_sup C₄ C₅ C₆ lamColl σ_min) δ hδ
  filter_upwards [hK, hσ_lo_seq, hseg, hgrid, hmin_len, hset,
    Filter.eventually_ge_atTop N_B, tendsto_rpow_log_ge (4 * C₁) deltaTilde hdeltaTilde,
    hlogδ_thr] with n hnK hnσ hnseg hngrid hnmin hnset hnN hnlt hnlδ
  obtain ⟨B₀, hB₀_mem, hB₀_pos, hB₀_anom⟩ := lemma_intersectionAnomaly_of_gridBandQ (A n)
    hγ₀ hγ₁ hngrid fun B hBm ↦ by
      have h1 : B ≤ B_sup := hB_pos B hBm
      have h2 : ((B * 2 * (rQ + 1) : ℕ) : ℝ) / (1 - γ) ≤
          ((B_sup * 2 * (rQ + 1) : ℕ) : ℝ) / (1 - γ) := by
        gcongr
      exact h2.trans ((Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (((B_sup * 2 * (rQ + 1) : ℕ) : ℝ) / (1 - γ)) ≤ n)))
  have hB₀_le : B₀ ≤ B_sup := hB_pos B₀ hB₀_mem
  have h4B : 4 * B₀ * (rQ + 1) ≤ n := by
    have : 4 * B₀ * (rQ + 1) ≤ 4 * B_sup * (rQ + 1) := by gcongr
    dsimp only [N_B] at hnN; omega
  have hC₁₄_le : trendErrorConstSettingA C₆ B₀ rQ ≤ C₁₄_sup := by
    simpa [hB₀_pos] using Finset.le_sup' (fun B ↦ if 0 < B then
      trendErrorConstSettingA C₆ B rQ else 0) hB₀_mem
  have hlogδ_n : diffCostsLogDeltaThresh (A n).K rQ C₁₃
      (trendErrorConstSettingA C₆ B₀ rQ) C₄ C₅ C₆ lamColl (model n).σ₀ ≤ (Real.log n) ^ δ := by
    have hK_m := diffCostsLogDeltaThresh_mono_K hnK rQ (C₁₃ := C₁₃)
      (C₁₄ := trendErrorConstSettingA C₆ B₀ rQ) (C₅ := C₅) (C₆ := C₆)
      (σ₀ := (model n).σ₀) hlam hC₄_pos
    have hC14_m := diffCostsLogDeltaThresh_mono_C14 K_bound rQ (C₅ := C₅) (σ₀ := (model n).σ₀)
      hC₁₃.le (trendErrorConstSettingA_pos hC₆ hB₀_pos rQ).le hC₁₄_le hC₆.le hlam hC₄_pos
    have hσ_m : diffCostsLogDeltaThresh K_bound rQ C₁₃ C₁₄_sup C₄ C₅ C₆ lamColl (model n).σ₀ ≤
        diffCostsLogDeltaThresh K_bound rQ C₁₃ C₁₄_sup C₄ C₅ C₆ lamColl σ_min := by
      rw [diffCostsLogDeltaThresh_def, diffCostsLogDeltaThresh_def]
      have hc_pos : 0 < min (1 / 2 : ℝ) ((1 / 2) * costExtraCpConst lamColl C₄) :=
        lt_min (by norm_num) (mul_pos (by norm_num) (costExtraCpConst_pos hlam hC₄_pos))
      have hdiv : (rQ : ℝ) * C₅ / (model n).σ₀ ≤ (rQ : ℝ) * C₅ / σ_min :=
        div_le_div_of_nonneg_left (by positivity [hC₅_pos]) hσ_min hnσ
      exact max_le_max le_rfl (max_le_max le_rfl
        (div_le_div_of_nonneg_right (by linarith) hc_pos.le))
    exact hK_m.trans (hC14_m.trans (hσ_m.trans hnlδ))
  have hn3_n : 3 ≤ n := by dsimp [N_B] at hnN; omega
  have hA_half_n : 2 * (A n).totalLength ≤ n :=
    two_mul_totalLength_le_of_gridBandQ (by omega : 0 < n) hγ₀ hγ₁ hngrid
  have hm_big_n : 12 * ((A n).K + 1) * (d_max + 1) ≤ n := by
    have h1 : 12 * ((A n).K + 1) * (d_max + 1) ≤ 12 * (K_bound + 1) * (d_max + 1) := by gcongr
    dsimp only [N_B] at hnN; omega
  obtain ⟨E_ok, _, hE_prob, hE_body⟩ := proposition_trendAndSetB_uniform_settingA
    hn3_n (model n) B_grid Q_grid hB hQ (l_rng n) (mk_rng n)
    (A n) (μ n) hB₀_mem hngrid.hrQ_mem hB₀_pos h4B hB₀_anom hC₄_pos hC₅_ge hC₆.le hlam hδ
    hdeltaTilde (hl n B₀ hB₀_mem) (hmk n B₀ hB₀_mem hB₀_pos)
    (hl_indep n B₀ hB₀_mem hB₀_pos) (hmk_indep n B₀ hB₀_mem hB₀_pos)
    (hj_indep n B₀ hB₀_mem hB₀_pos) hnseg hC₁ hnlt hnmin hA_half_n hm_big_n hlogδ_n
  have htr_le : 2 * (B₀ : ℝ) ^ (rQ + 1) * traceConstSettingA B₀ rQ ≤ C_tr := by
    simpa [hB₀_pos] using Finset.le_sup' (fun B : ℕ ↦ if 0 < B then
      2 * (B : ℝ) ^ (rQ + 1) * traceConstSettingA B rQ else 0) hB₀_mem
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by dsimp [N_B] at hnN; omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hdiv_le : (2 * (B₀ : ℝ) ^ (rQ + 1) * traceConstSettingA B₀ rQ) / Real.log n ≤
      C_tr / Real.log n := div_le_div_of_nonneg_right htr_le hlog_pos.le
  refine ⟨E_ok, by linarith only [hE_prob, hdiv_le], fun ω hω ↦ ?_⟩
  obtain ⟨hgood, herr⟩ := hE_body ω hω (W n) hnset.hW_sum (sigmaHat n)
    hnset.hσ₀_bounds.1 hnset.hσ₀_bounds.2 (β n)
  have hC₇_bound : finalTrendConst (A n).K rQ d_max C₁₃
      (trendErrorConstSettingA C₆ B₀ rQ) C₅ C₆ (model n).σ₀ ≤ C₇ := by
    have hK_m := finalTrendConst_mono_K hnK rQ d_max hC₁₃.le
      (trendErrorConstSettingA_pos hC₆ hB₀_pos rQ).le hC₅_pos.le hC₆.le (model n).hσ₀
    have hC14_m := finalTrendConst_mono_C14 K_bound rQ d_max (C₅ := C₅) (σ₀ := (model n).σ₀)
      hC₁₃.le (trendErrorConstSettingA_pos hC₆ hB₀_pos rQ).le hC₁₄_le hC₆.le
    have hσ_m := finalTrendConst_antitone_sigma0 K_bound rQ d_max (C₁₃ := C₁₃) (C₁₄ := C₁₄_sup)
      (C₆ := C₆) hC₅_pos.le hσ_min hnσ
    exact hK_m.trans (hC14_m.trans hσ_m)
  have hSL : 0 ≤ (model n).σ₀ ^ 2 * Real.log n :=
    mul_nonneg (sq_nonneg _) hlog_pos.le
  exact ⟨hgood, herr.trans (by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC₇_bound hSL)⟩

/-- Asymptotic **Proposition 3** (`\label{proposition:withinSetB}`, Setting 1(a)): under
Setting 1(a) with `J n → ∞`, `P_n(Â_n ∈ goodAnomalySet A_n κ) → 1` as `n → ∞`. -/
theorem proposition_withinSetB_settingA {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)] (hJ : Filter.Tendsto J Filter.atTop Filter.atTop)
    (l_rng : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
    (mk_rng : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
    (K_bound rQ P_per : ℕ) (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ)
    (β : ℕ → Fin (rQ + 1) → ℝ) (W : ∀ n, Fin n → ℝ) (sigmaHat : ℕ → ℝ)
    {C₁ C₄ C₅ C₆ lamColl δ deltaTilde γ σ_min : ℝ}
    (hK : ∀ᶠ n in Filter.atTop, (A n).K ≤ K_bound)
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₆ : 0 < C₆) (hlam : 0 < lamColl)
    (hδ : 0 < δ) (hdeltaTilde : 0 < deltaTilde) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hσ_min : 0 < σ_min)
    (hσ_lo_seq : ∀ᶠ n in Filter.atTop, σ_min ≤ (model n).σ₀)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst (Q_grid.sup id) ≤ C₁)
    (hl : ∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng n ω B rQ j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n))
    (hmk : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (rQ + 1),
      HasLaw (fun ω ↦ mk_rng n ω B hBp rQ j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n))
    (hl_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      (fun ω ↦ l_rng n ω B rQ j) ⟂ᵢ[P n] (fun ω ↦ mk_rng n ω B hBp rQ j))
    (hmk_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      iIndepFun (fun k ω ↦ mk_rng n ω B hBp rQ j k) (P n))
    (hj_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng n ω B rQ j, mk_rng n ω B hBp rQ j)) (P n))
    (hseg : ∀ᶠ n in Filter.atTop, SegmentLengthTrendAssump (A n) (μ n) (model n).σ₀ δ deltaTilde n)
    (hgrid : ∀ᶠ n in Filter.atTop, GridBandQAssump (A n) rQ B_grid Q_grid γ)
    (hmin_len : ∀ᶠ n in Filter.atTop, ∀ j : Fin (A n).K,
      3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).stop j - (A n).start j ∧
      3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).gapStop j.1 - (A n).gapStart j.1 ∧
      3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).gapStop (j.1 + 1) - (A n).gapStart (j.1 + 1))
    (hset : ∀ᶠ n in Filter.atTop,
      TrendSetting (A n) (μ n) rQ P_per (trendDesignMatrix n rQ *ᵥ β n) (W n)
        (model n).σ₀ (sigmaHat n) C₄ C₅ C₆ n) :
    Filter.Tendsto (fun n ↦ (P n).real {ω |
      let T := trendDesignMatrix n rQ *ᵥ β n
      let Y : Fin n → ℝ := fun l ↦ (A n).signal (μ n) l + T l + W n l + (model n).ε ω l
      let U_choice : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin n) := fun B d j ↦
        if hBp : 0 < B then samplingUnion n B d (l_rng n ω B d j) (mk_rng n ω B hBp d j) else ∅
      (selectTrendAndAnomalies B_grid Q_grid hB hQ U_choice
        (fun d ↦ trendDesignMatrix n d) Y lamColl δ (sigmaHat n) n).2.1 ∈
        goodAnomalySet (A n) (fun j ↦ kappaBound C₁ (model n).σ₀ (μ n j) δ n (Q_grid.sup id))})
      Filter.atTop (𝓝 1) := by
  let C_tr : ℝ :=
    B_grid.sup' hB fun B ↦ if 0 < B then 2 * (B : ℝ) ^ (rQ + 1) * traceConstSettingA B rQ else 0
  obtain ⟨_, h_ev⟩ := eventually_settingA_event P model B_grid Q_grid hB hQ J l_rng mk_rng K_bound
    rQ P_per A μ β W sigmaHat hK hC₄_pos hC₅_ge hC₆ hlam hδ hdeltaTilde hγ₀ hγ₁ hσ_min
    hσ_lo_seq hC₁ hl hmk hl_indep hmk_indep hj_indep hseg hgrid hmin_len hset
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_grid_tail hJ C_tr)
    tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [h_ev] with n ⟨E_ok, hprob, hbody⟩
  exact hprob.trans (measureReal_mono (fun ω hω ↦ (hbody ω hω).1) (measure_ne_top _ _))

/-- Asymptotic **Proposition 2** (`\label{proposition:goodFinalTrendEstimate}`, Setting 1(a)):
under Setting 1(a) with `J n → ∞`, `∃ C₇ > 0` such that
`P_n(∑ i, (T̂_n i - T_n i)^2 ≤ C₇ * σ₀^2 * Real.log n) → 1` as `n → ∞`. -/
theorem proposition_goodFinalTrendEstimate_settingA {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)] (hJ : Filter.Tendsto J Filter.atTop Filter.atTop)
    (l_rng : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
    (mk_rng : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
    (K_bound rQ P_per : ℕ) (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ)
    (β : ℕ → Fin (rQ + 1) → ℝ) (W : ∀ n, Fin n → ℝ) (sigmaHat : ℕ → ℝ)
    {C₁ C₄ C₅ C₆ lamColl δ deltaTilde γ σ_min : ℝ}
    (hK : ∀ᶠ n in Filter.atTop, (A n).K ≤ K_bound)
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₆ : 0 < C₆) (hlam : 0 < lamColl)
    (hδ : 0 < δ) (hdeltaTilde : 0 < deltaTilde) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hσ_min : 0 < σ_min)
    (hσ_lo_seq : ∀ᶠ n in Filter.atTop, σ_min ≤ (model n).σ₀)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst (Q_grid.sup id) ≤ C₁)
    (hl : ∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng n ω B rQ j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n))
    (hmk : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (rQ + 1),
      HasLaw (fun ω ↦ mk_rng n ω B hBp rQ j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n))
    (hl_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      (fun ω ↦ l_rng n ω B rQ j) ⟂ᵢ[P n] (fun ω ↦ mk_rng n ω B hBp rQ j))
    (hmk_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      iIndepFun (fun k ω ↦ mk_rng n ω B hBp rQ j k) (P n))
    (hj_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng n ω B rQ j, mk_rng n ω B hBp rQ j)) (P n))
    (hseg : ∀ᶠ n in Filter.atTop, SegmentLengthTrendAssump (A n) (μ n) (model n).σ₀ δ deltaTilde n)
    (hgrid : ∀ᶠ n in Filter.atTop, GridBandQAssump (A n) rQ B_grid Q_grid γ)
    (hmin_len : ∀ᶠ n in Filter.atTop, ∀ j : Fin (A n).K,
      3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).stop j - (A n).start j ∧
      3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).gapStop j.1 - (A n).gapStart j.1 ∧
      3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).gapStop (j.1 + 1) - (A n).gapStart (j.1 + 1))
    (hset : ∀ᶠ n in Filter.atTop,
      TrendSetting (A n) (μ n) rQ P_per (trendDesignMatrix n rQ *ᵥ β n) (W n)
        (model n).σ₀ (sigmaHat n) C₄ C₅ C₆ n) :
    ∃ C₇ : ℝ, 0 < C₇ ∧ Filter.Tendsto (fun n ↦ (P n).real {ω |
      let T := trendDesignMatrix n rQ *ᵥ β n
      let Y : Fin n → ℝ := fun l ↦ (A n).signal (μ n) l + T l + W n l + (model n).ε ω l
      let U_choice : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin n) := fun B d j ↦
        if hBp : 0 < B then samplingUnion n B d (l_rng n ω B d j) (mk_rng n ω B hBp d j) else ∅
      let res := selectTrendAndAnomalies B_grid Q_grid hB hQ U_choice
        (fun d ↦ trendDesignMatrix n d) Y lamColl δ (sigmaHat n) n
      ∑ i : Fin n, (res.1 i - T i) ^ 2 ≤ C₇ * (model n).σ₀ ^ 2 * Real.log n})
      Filter.atTop (𝓝 1) := by
  let C_tr : ℝ :=
    B_grid.sup' hB fun B ↦ if 0 < B then 2 * (B : ℝ) ^ (rQ + 1) * traceConstSettingA B rQ else 0
  obtain ⟨hC₇_pos, h_ev⟩ := eventually_settingA_event P model B_grid Q_grid hB hQ J l_rng mk_rng
    K_bound rQ P_per A μ β W sigmaHat hK hC₄_pos hC₅_ge hC₆ hlam hδ hdeltaTilde hγ₀ hγ₁ hσ_min
    hσ_lo_seq hC₁ hl hmk hl_indep hmk_indep hj_indep hseg hgrid hmin_len hset
  refine ⟨_, hC₇_pos, tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_grid_tail hJ C_tr)
    tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩
  filter_upwards [h_ev] with n ⟨E_ok, hprob, hbody⟩
  exact hprob.trans (measureReal_mono (fun ω hω ↦ (hbody ω hω).2) (measure_ne_top _ _))

private lemma eventually_settingB_event {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (B_grid D_grid : Finset ℕ) (hB : B_grid.Nonempty) (hDg : D_grid.Nonempty)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)] (D : ℕ → ℕ)
    (l_rng : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
    (mk_rng : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
    (K_bound d₀ P_per : ℕ) (A_D : ∀ n, AnomalyPartition (n - D n))
    (μ_D : ∀ n, Fin (A_D n).K → ℝ) (β_D : ℕ → Fin (d₀ + 1) → ℝ) (W_D : ∀ n, Fin (n - D n) → ℝ)
    (sigmaHat : ℕ → ℝ) {C₁ C₄ C₅ C₆ lamColl δ deltaTilde γ σ_min : ℝ}
    (hD_pos : ∀ᶠ n in Filter.atTop, 0 < D n)
    (h2D : ∀ᶠ n in Filter.atTop, 2 * D n ≤ n)
    (hK : ∀ᶠ n in Filter.atTop, (A_D n).K ≤ K_bound)
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl)
    (hδ : 0 < δ) (hdeltaTilde : 0 < deltaTilde) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hσ_min : 0 < σ_min)
    (hσ_lo_seq : ∀ᶠ n in Filter.atTop, σ_min ≤ (model n).σ₀)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst (D_grid.sup id) ≤ C₁)
    (hl : ∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng n ω B d₀ j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n))
    (hmk : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (d₀ + 1),
      HasLaw (fun ω ↦ mk_rng n ω B hBp d₀ j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n))
    (hl_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      (fun ω ↦ l_rng n ω B d₀ j) ⟂ᵢ[P n] (fun ω ↦ mk_rng n ω B hBp d₀ j))
    (hmk_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      iIndepFun (fun k ω ↦ mk_rng n ω B hBp d₀ j k) (P n))
    (hj_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng n ω B d₀ j, mk_rng n ω B hBp d₀ j)) (P n))
    (hseg : ∀ᶠ n in Filter.atTop,
      SegmentLengthTrendAssump (A_D n) (μ_D n) (model n).σ₀ δ deltaTilde n)
    (hgrid : ∀ᶠ n in Filter.atTop, GridBandQAssump (A_D n) d₀ B_grid D_grid γ)
    (hmin_len : ∀ᶠ n in Filter.atTop, ∀ j : Fin (A_D n).K,
      3 * 4 ^ (D_grid.sup id + 1) ≤ (A_D n).stop j - (A_D n).start j ∧
      3 * 4 ^ (D_grid.sup id + 1) ≤ (A_D n).gapStop j.1 - (A_D n).gapStart j.1 ∧
      3 * 4 ^ (D_grid.sup id + 1) ≤ (A_D n).gapStop (j.1 + 1) - (A_D n).gapStart (j.1 + 1))
    (hσ_bd : ∀ᶠ n in Filter.atTop,
      C₄ * (model n).σ₀ ≤ sigmaHat n ∧ sigmaHat n ≤ C₅ * (model n).σ₀)
    (hW_per : ∀ᶠ n in Filter.atTop, IsPeriodicVec P_per (W_D n))
    (hW_sum : ∀ᶠ n in Filter.atTop,
      ∑ i : Fin (n - D n), W_D n i ^ 2 ≤ C₆ * (model n).σ₀ ^ 2 * Real.log n) :
    let d_max := D_grid.sup id
    let C₁₃ : ℝ := 72 * ((d_max : ℝ) + 2)
    let C₁₄_sup : ℝ :=
      B_grid.sup' hB fun B ↦ if 0 < B then trendErrorConstSettingB C₆ B d₀ else 0
    let C_tr : ℝ := B_grid.sup' hB fun B ↦
      if 0 < B then 2 * (B : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B d₀) else 0
    let C₇ : ℝ := finalTrendConst K_bound d₀ d_max C₁₃ C₁₄_sup C₅ C₆ σ_min
    0 < C₇ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ E_ok : Set (Ω n),
        1 - (n : ℝ)⁻¹ - C_tr / Real.log n - (1 / 2 : ℝ) ^ (J n) ≤ (P n).real E_ok ∧
        ∀ ω ∈ E_ok,
          let T_D := diffDesignMatrix n (D n) (d₀ + 1) *ᵥ β_D n
          let Y_D : Fin (n - D n) → ℝ := fun l ↦
            (A_D n).signal (μ_D n) l + T_D l + W_D n l + diffVec n (D n) ((model n).ε ω) l
          let U_choice : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin (n - D n)) :=
            fun B d j ↦ if hBp : 0 < B then
              samplingUnion (n - D n) B d (l_rng n ω B d j) (mk_rng n ω B hBp d j)
            else ∅
          let res := selectTrendAndAnomalies B_grid D_grid hB hDg U_choice
            (fun d ↦ diffDesignMatrix n (D n) (d + 1)) Y_D lamColl δ (sigmaHat n) n
          res.2.1 ∈ goodAnomalySet (A_D n)
            (fun j ↦ kappaBound C₁ (model n).σ₀ (μ_D n j) δ n d_max) ∧
          ∑ i : Fin (n - D n), (res.1 i - T_D i) ^ 2 ≤ C₇ * (model n).σ₀ ^ 2 * Real.log n := by
  intro d_max C₁₃ C₁₄_sup C_tr C₇
  have hC₁₃ : 0 < C₁₃ := by dsimp [C₁₃]; positivity
  have hC₅_pos : 0 < C₅ := hC₄_pos.trans_le hC₅_ge
  have hC₁₄_sup_nn : 0 ≤ C₁₄_sup := by
    obtain ⟨b, hb⟩ := hB
    refine le_trans ?_ (Finset.le_sup' (fun B ↦ if 0 < B then
      trendErrorConstSettingB C₆ B d₀ else 0) hb)
    split_ifs with hbp
    · rw [trendErrorConstSettingB_def]; have := traceConstSettingB_pos hbp d₀; positivity
    · exact le_rfl
  have hC₇_pos : 0 < C₇ := by
    dsimp only [C₇]; rw [finalTrendConst_def]
    have hmc : 0 < missCpConst d_max := missCpConst_pos d_max
    have hc_lin_pos : 0 < Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) + Real.sqrt C₆ := by
      have : 0 < Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) :=
        Real.sqrt_pos.mpr (by positivity)
      linarith [Real.sqrt_nonneg C₆]
    have hsq_pos : 0 < (Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) + Real.sqrt C₆) ^ 2 :=
      sq_pos_of_pos hc_lin_pos
    have htot_pos : 0 < 4 * (Real.sqrt ((4 * (K_bound : ℝ) + 1) * C₁₃) + Real.sqrt C₆) ^ 2 +
        2 * (2 * Real.sqrt (C₁₃ * C₁₄_sup) + 2 * Real.sqrt (C₆ * C₁₄_sup) + C₁₄_sup +
          (d₀ : ℝ) * C₅ / σ_min) := by
      have : 0 ≤ 2 * Real.sqrt (C₁₃ * C₁₄_sup) + 2 * Real.sqrt (C₆ * C₁₄_sup) + C₁₄_sup +
          (d₀ : ℝ) * C₅ / σ_min := by positivity
      linarith
    have hanom_pos : 0 < (K_bound : ℝ) * (14 / missCpConst d_max +
        6 / missCpConst d_max ^ 2) + 1 := by positivity
    positivity
  refine ⟨hC₇_pos, ?_⟩
  let B_sup := B_grid.sup id
  have hB_pos : ∀ B ∈ B_grid, B ≤ B_sup := fun _ h ↦ Finset.le_sup (f := id) h
  let N_B : ℕ :=
    2 * (Nat.ceil (((B_sup * 2 * (d₀ + 1) : ℕ) : ℝ) / (1 - γ)) +
      4 * B_sup * (d₀ + 1) + 12 * (K_bound + 1) * (d_max + 1)) + 6
  have hlogδ_thr := tendsto_rpow_log_ge
    (diffCostsLogDeltaThresh K_bound d₀ C₁₃ C₁₄_sup C₄ C₅ C₆ lamColl σ_min) δ hδ
  filter_upwards [hD_pos, h2D, hK, hσ_lo_seq, hseg, hgrid, hmin_len, hσ_bd, hW_per, hW_sum,
    Filter.eventually_ge_atTop N_B, tendsto_rpow_log_ge (4 * C₁) deltaTilde hdeltaTilde,
    hlogδ_thr] with n hnD hn2D hnK hnσ hnseg hngrid hnmin hnσ_bd _ hnW hnN hnlt hnlδ
  have hn_half : (n : ℝ) / 2 ≤ ((n - D n : ℕ) : ℝ) := by
    have h1 : n ≤ 2 * (n - D n) := by omega
    have h2 : (n : ℝ) ≤ 2 * ((n - D n : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨B₀, hB₀_mem, hB₀_pos, hB₀_anom⟩ := lemma_intersectionAnomaly_of_gridBandQ (A_D n)
    hγ₀ hγ₁ hngrid fun B hBm ↦ by
      have h1 : B ≤ B_sup := hB_pos B hBm
      have h2 : ((B * 2 * (d₀ + 1) : ℕ) : ℝ) / (1 - γ) ≤
          ((B_sup * 2 * (d₀ + 1) : ℕ) : ℝ) / (1 - γ) := by
        gcongr
      have hceil : ((Nat.ceil (((B_sup * 2 * (d₀ + 1) : ℕ) : ℝ) / (1 - γ)) : ℕ) : ℝ) ≤
          (n : ℝ) / 2 := by
        have hN_le : 2 * Nat.ceil (((B_sup * 2 * (d₀ + 1) : ℕ) : ℝ) / (1 - γ)) ≤ n := by
          dsimp only [N_B] at hnN; omega
        have hR : 2 * ((Nat.ceil (((B_sup * 2 * (d₀ + 1) : ℕ) : ℝ) / (1 - γ)) : ℕ) : ℝ) ≤
            (n : ℝ) := by exact_mod_cast hN_le
        linarith
      exact h2.trans ((Nat.le_ceil _).trans (hceil.trans hn_half))
  have hB₀_le : B₀ ≤ B_sup := hB_pos B₀ hB₀_mem
  have h4B : 4 * B₀ * (d₀ + 1) ≤ n - D n := by
    have h1 : 4 * B₀ * (d₀ + 1) ≤ 4 * B_sup * (d₀ + 1) := by gcongr
    have h2 : 2 * (4 * B_sup * (d₀ + 1)) ≤ n := by dsimp only [N_B] at hnN; omega
    omega
  have hC₁₄_nn : 0 ≤ trendErrorConstSettingB C₆ B₀ d₀ := by
    rw [trendErrorConstSettingB_def]; have := traceConstSettingB_pos hB₀_pos d₀; positivity
  have hC₁₄_le : trendErrorConstSettingB C₆ B₀ d₀ ≤ C₁₄_sup := by
    simpa [hB₀_pos] using Finset.le_sup' (fun B ↦ if 0 < B then
      trendErrorConstSettingB C₆ B d₀ else 0) hB₀_mem
  have hlogδ_n : diffCostsLogDeltaThresh (A_D n).K d₀ C₁₃
      (trendErrorConstSettingB C₆ B₀ d₀) C₄ C₅ C₆ lamColl (model n).σ₀ ≤ (Real.log n) ^ δ := by
    have hK_m := diffCostsLogDeltaThresh_mono_K hnK d₀ (C₁₃ := C₁₃)
      (C₁₄ := trendErrorConstSettingB C₆ B₀ d₀) (C₅ := C₅) (C₆ := C₆)
      (σ₀ := (model n).σ₀) hlam hC₄_pos
    have hC14_m := diffCostsLogDeltaThresh_mono_C14 K_bound d₀ (C₅ := C₅) (σ₀ := (model n).σ₀)
      hC₁₃.le hC₁₄_nn hC₁₄_le hC₆ hlam hC₄_pos
    have hσ_m : diffCostsLogDeltaThresh K_bound d₀ C₁₃ C₁₄_sup C₄ C₅ C₆ lamColl (model n).σ₀ ≤
        diffCostsLogDeltaThresh K_bound d₀ C₁₃ C₁₄_sup C₄ C₅ C₆ lamColl σ_min := by
      rw [diffCostsLogDeltaThresh_def, diffCostsLogDeltaThresh_def]
      have hc_pos : 0 < min (1 / 2 : ℝ) ((1 / 2) * costExtraCpConst lamColl C₄) :=
        lt_min (by norm_num) (mul_pos (by norm_num) (costExtraCpConst_pos hlam hC₄_pos))
      have hdiv : (d₀ : ℝ) * C₅ / (model n).σ₀ ≤ (d₀ : ℝ) * C₅ / σ_min :=
        div_le_div_of_nonneg_left (by positivity [hC₅_pos]) hσ_min hnσ
      exact max_le_max le_rfl (max_le_max le_rfl
        (div_le_div_of_nonneg_right (by linarith) hc_pos.le))
    exact hK_m.trans (hC14_m.trans (hσ_m.trans hnlδ))
  have hn3_n : 3 ≤ n := by dsimp [N_B] at hnN; omega
  have hA_half_n : 2 * (A_D n).totalLength ≤ n - D n :=
    two_mul_totalLength_le_of_gridBandQ (by omega : 0 < n - D n) hγ₀ hγ₁ hngrid
  have hm_big_n : 12 * ((A_D n).K + 1) * (d_max + 1) ≤ n - D n := by
    have h1 : 12 * ((A_D n).K + 1) * (d_max + 1) ≤ 12 * (K_bound + 1) * (d_max + 1) := by gcongr
    have h2 : 2 * (12 * (K_bound + 1) * (d_max + 1)) ≤ n := by dsimp only [N_B] at hnN; omega
    omega
  obtain ⟨E_ok, _, hE_prob, hE_body⟩ := proposition_trendAndSetB_uniform_settingB
    hn3_n hnD hn2D (model n) B_grid D_grid hB hDg (l_rng n) (mk_rng n)
    (A_D n) (μ_D n) hB₀_mem hngrid.hrQ_mem hB₀_pos h4B hB₀_anom hC₄_pos hC₅_ge hC₆ hlam hδ
    hdeltaTilde (hl n B₀ hB₀_mem) (hmk n B₀ hB₀_mem hB₀_pos)
    (hl_indep n B₀ hB₀_mem hB₀_pos) (hmk_indep n B₀ hB₀_mem hB₀_pos)
    (hj_indep n B₀ hB₀_mem hB₀_pos) hnseg hC₁ hnlt hnmin hA_half_n hm_big_n hlogδ_n
  have htr_le : 2 * (B₀ : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B₀ d₀) ≤ C_tr := by
    simpa [hB₀_pos] using Finset.le_sup' (fun B : ℕ ↦ if 0 < B then
      2 * (B : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B d₀) else 0) hB₀_mem
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by dsimp [N_B] at hnN; omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hdiv_le : (2 * (B₀ : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B₀ d₀)) / Real.log n ≤
      C_tr / Real.log n := div_le_div_of_nonneg_right htr_le hlog_pos.le
  refine ⟨E_ok, by linarith only [hE_prob, hdiv_le], fun ω hω ↦ ?_⟩
  obtain ⟨hgood, herr⟩ := hE_body ω hω (W_D n) hnW (sigmaHat n) hnσ_bd.1 hnσ_bd.2 (β_D n)
  have hC₇_bound : finalTrendConst (A_D n).K d₀ d_max C₁₃
      (trendErrorConstSettingB C₆ B₀ d₀) C₅ C₆ (model n).σ₀ ≤ C₇ := by
    have hK_m := finalTrendConst_mono_K hnK d₀ d_max hC₁₃.le hC₁₄_nn hC₅_pos.le hC₆ (model n).hσ₀
    have hC14_m := finalTrendConst_mono_C14 K_bound d₀ d_max (C₅ := C₅) (σ₀ := (model n).σ₀)
      hC₁₃.le hC₁₄_nn hC₁₄_le hC₆
    have hσ_m := finalTrendConst_antitone_sigma0 K_bound d₀ d_max (C₁₃ := C₁₃) (C₁₄ := C₁₄_sup)
      (C₆ := C₆) hC₅_pos.le hσ_min hnσ
    exact hK_m.trans (hC14_m.trans hσ_m)
  have hSL : 0 ≤ (model n).σ₀ ^ 2 * Real.log n :=
    mul_nonneg (sq_nonneg _) hlog_pos.le
  exact ⟨hgood, herr.trans (by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC₇_bound hSL)⟩

/-- Asymptotic **Proposition 3** (`\label{proposition:withinSetB}`, Setting 1(b)): under
Setting 1(b) on the lag-differenced series `Fin (n - D n)` with `J n → ∞`,
`P_n(Â_{D,n} ∈ goodAnomalySet A_{D,n} κ) → 1` as `n → ∞`. -/
theorem proposition_withinSetB_settingB {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (B_grid D_grid : Finset ℕ) (hB : B_grid.Nonempty) (hDg : D_grid.Nonempty)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)] (hJ : Filter.Tendsto J Filter.atTop Filter.atTop)
    (D : ℕ → ℕ) (l_rng : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
    (mk_rng : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
    (K_bound d₀ P_per : ℕ) (A_D : ∀ n, AnomalyPartition (n - D n))
    (μ_D : ∀ n, Fin (A_D n).K → ℝ) (β_D : ℕ → Fin (d₀ + 1) → ℝ) (W_D : ∀ n, Fin (n - D n) → ℝ)
    (sigmaHat : ℕ → ℝ) {C₁ C₄ C₅ C₆ lamColl δ deltaTilde γ σ_min : ℝ}
    (hD_pos : ∀ᶠ n in Filter.atTop, 0 < D n)
    (h2D : ∀ᶠ n in Filter.atTop, 2 * D n ≤ n)
    (hK : ∀ᶠ n in Filter.atTop, (A_D n).K ≤ K_bound)
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl)
    (hδ : 0 < δ) (hdeltaTilde : 0 < deltaTilde) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hσ_min : 0 < σ_min)
    (hσ_lo_seq : ∀ᶠ n in Filter.atTop, σ_min ≤ (model n).σ₀)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst (D_grid.sup id) ≤ C₁)
    (hl : ∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng n ω B d₀ j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n))
    (hmk : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (d₀ + 1),
      HasLaw (fun ω ↦ mk_rng n ω B hBp d₀ j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n))
    (hl_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      (fun ω ↦ l_rng n ω B d₀ j) ⟂ᵢ[P n] (fun ω ↦ mk_rng n ω B hBp d₀ j))
    (hmk_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      iIndepFun (fun k ω ↦ mk_rng n ω B hBp d₀ j k) (P n))
    (hj_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng n ω B d₀ j, mk_rng n ω B hBp d₀ j)) (P n))
    (hseg : ∀ᶠ n in Filter.atTop,
      SegmentLengthTrendAssump (A_D n) (μ_D n) (model n).σ₀ δ deltaTilde n)
    (hgrid : ∀ᶠ n in Filter.atTop, GridBandQAssump (A_D n) d₀ B_grid D_grid γ)
    (hmin_len : ∀ᶠ n in Filter.atTop, ∀ j : Fin (A_D n).K,
      3 * 4 ^ (D_grid.sup id + 1) ≤ (A_D n).stop j - (A_D n).start j ∧
      3 * 4 ^ (D_grid.sup id + 1) ≤ (A_D n).gapStop j.1 - (A_D n).gapStart j.1 ∧
      3 * 4 ^ (D_grid.sup id + 1) ≤ (A_D n).gapStop (j.1 + 1) - (A_D n).gapStart (j.1 + 1))
    (hσ_bd : ∀ᶠ n in Filter.atTop,
      C₄ * (model n).σ₀ ≤ sigmaHat n ∧ sigmaHat n ≤ C₅ * (model n).σ₀)
    (hW_per : ∀ᶠ n in Filter.atTop, IsPeriodicVec P_per (W_D n))
    (hW_sum : ∀ᶠ n in Filter.atTop,
      ∑ i : Fin (n - D n), W_D n i ^ 2 ≤ C₆ * (model n).σ₀ ^ 2 * Real.log n) :
    Filter.Tendsto (fun n ↦ (P n).real {ω |
      let T_D := diffDesignMatrix n (D n) (d₀ + 1) *ᵥ β_D n
      let Y_D : Fin (n - D n) → ℝ := fun l ↦
        (A_D n).signal (μ_D n) l + T_D l + W_D n l + diffVec n (D n) ((model n).ε ω) l
      let U_choice : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin (n - D n)) :=
        fun B d j ↦ if hBp : 0 < B then
          samplingUnion (n - D n) B d (l_rng n ω B d j) (mk_rng n ω B hBp d j)
        else ∅
      (selectTrendAndAnomalies B_grid D_grid hB hDg U_choice
        (fun d ↦ diffDesignMatrix n (D n) (d + 1)) Y_D lamColl δ (sigmaHat n) n).2.1 ∈
        goodAnomalySet (A_D n)
          (fun j ↦ kappaBound C₁ (model n).σ₀ (μ_D n j) δ n (D_grid.sup id))})
      Filter.atTop (𝓝 1) := by
  let C_tr : ℝ := B_grid.sup' hB fun B ↦
    if 0 < B then 2 * (B : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B d₀) else 0
  obtain ⟨_, h_ev⟩ := eventually_settingB_event P model B_grid D_grid hB hDg J D l_rng mk_rng
    K_bound d₀ P_per A_D μ_D β_D W_D sigmaHat hD_pos h2D hK hC₄_pos hC₅_ge hC₆ hlam hδ
    hdeltaTilde hγ₀ hγ₁ hσ_min hσ_lo_seq hC₁ hl hmk hl_indep hmk_indep hj_indep hseg hgrid
    hmin_len hσ_bd hW_per hW_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_grid_tail hJ C_tr)
    tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [h_ev] with n ⟨E_ok, hprob, hbody⟩
  exact hprob.trans (measureReal_mono (fun ω hω ↦ (hbody ω hω).1) (measure_ne_top _ _))

/-- Asymptotic **Proposition 2** (`\label{proposition:goodFinalTrendEstimate}`, Setting 1(b)):
under Setting 1(b) on the lag-differenced series `Fin (n - D n)` with `J n → ∞`, `∃ C₇ > 0` such
that `P_n(∑ i, (T̂_{D,n} i - T_{D,n} i)^2 ≤ C₇ * σ₀^2 * Real.log n) → 1` as `n → ∞`. -/
theorem proposition_goodFinalTrendEstimate_settingB {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (B_grid D_grid : Finset ℕ) (hB : B_grid.Nonempty) (hDg : D_grid.Nonempty)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)] (hJ : Filter.Tendsto J Filter.atTop Filter.atTop)
    (D : ℕ → ℕ) (l_rng : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
    (mk_rng : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
    (K_bound d₀ P_per : ℕ) (A_D : ∀ n, AnomalyPartition (n - D n))
    (μ_D : ∀ n, Fin (A_D n).K → ℝ) (β_D : ℕ → Fin (d₀ + 1) → ℝ) (W_D : ∀ n, Fin (n - D n) → ℝ)
    (sigmaHat : ℕ → ℝ) {C₁ C₄ C₅ C₆ lamColl δ deltaTilde γ σ_min : ℝ}
    (hD_pos : ∀ᶠ n in Filter.atTop, 0 < D n)
    (h2D : ∀ᶠ n in Filter.atTop, 2 * D n ≤ n)
    (hK : ∀ᶠ n in Filter.atTop, (A_D n).K ≤ K_bound)
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₆ : 0 ≤ C₆) (hlam : 0 < lamColl)
    (hδ : 0 < δ) (hdeltaTilde : 0 < deltaTilde) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hσ_min : 0 < σ_min)
    (hσ_lo_seq : ∀ᶠ n in Filter.atTop, σ_min ≤ (model n).σ₀)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst (D_grid.sup id) ≤ C₁)
    (hl : ∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng n ω B d₀ j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n))
    (hmk : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (d₀ + 1),
      HasLaw (fun ω ↦ mk_rng n ω B hBp d₀ j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n))
    (hl_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      (fun ω ↦ l_rng n ω B d₀ j) ⟂ᵢ[P n] (fun ω ↦ mk_rng n ω B hBp d₀ j))
    (hmk_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      iIndepFun (fun k ω ↦ mk_rng n ω B hBp d₀ j k) (P n))
    (hj_indep : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng n ω B d₀ j, mk_rng n ω B hBp d₀ j)) (P n))
    (hseg : ∀ᶠ n in Filter.atTop,
      SegmentLengthTrendAssump (A_D n) (μ_D n) (model n).σ₀ δ deltaTilde n)
    (hgrid : ∀ᶠ n in Filter.atTop, GridBandQAssump (A_D n) d₀ B_grid D_grid γ)
    (hmin_len : ∀ᶠ n in Filter.atTop, ∀ j : Fin (A_D n).K,
      3 * 4 ^ (D_grid.sup id + 1) ≤ (A_D n).stop j - (A_D n).start j ∧
      3 * 4 ^ (D_grid.sup id + 1) ≤ (A_D n).gapStop j.1 - (A_D n).gapStart j.1 ∧
      3 * 4 ^ (D_grid.sup id + 1) ≤ (A_D n).gapStop (j.1 + 1) - (A_D n).gapStart (j.1 + 1))
    (hσ_bd : ∀ᶠ n in Filter.atTop,
      C₄ * (model n).σ₀ ≤ sigmaHat n ∧ sigmaHat n ≤ C₅ * (model n).σ₀)
    (hW_per : ∀ᶠ n in Filter.atTop, IsPeriodicVec P_per (W_D n))
    (hW_sum : ∀ᶠ n in Filter.atTop,
      ∑ i : Fin (n - D n), W_D n i ^ 2 ≤ C₆ * (model n).σ₀ ^ 2 * Real.log n) :
    ∃ C₇ : ℝ, 0 < C₇ ∧ Filter.Tendsto (fun n ↦ (P n).real {ω |
      let T_D := diffDesignMatrix n (D n) (d₀ + 1) *ᵥ β_D n
      let Y_D : Fin (n - D n) → ℝ := fun l ↦
        (A_D n).signal (μ_D n) l + T_D l + W_D n l + diffVec n (D n) ((model n).ε ω) l
      let U_choice : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin (n - D n)) :=
        fun B d j ↦ if hBp : 0 < B then
          samplingUnion (n - D n) B d (l_rng n ω B d j) (mk_rng n ω B hBp d j)
        else ∅
      let res := selectTrendAndAnomalies B_grid D_grid hB hDg U_choice
        (fun d ↦ diffDesignMatrix n (D n) (d + 1)) Y_D lamColl δ (sigmaHat n) n
      ∑ i : Fin (n - D n), (res.1 i - T_D i) ^ 2 ≤ C₇ * (model n).σ₀ ^ 2 * Real.log n})
      Filter.atTop (𝓝 1) := by
  let C_tr : ℝ := B_grid.sup' hB fun B ↦
    if 0 < B then 2 * (B : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B d₀) else 0
  obtain ⟨hC₇_pos, h_ev⟩ := eventually_settingB_event P model B_grid D_grid hB hDg J D l_rng mk_rng
    K_bound d₀ P_per A_D μ_D β_D W_D sigmaHat hD_pos h2D hK hC₄_pos hC₅_ge hC₆ hlam hδ
    hdeltaTilde hγ₀ hγ₁ hσ_min hσ_lo_seq hC₁ hl hmk hl_indep hmk_indep hj_indep hseg hgrid
    hmin_len hσ_bd hW_per hW_sum
  refine ⟨_, hC₇_pos, tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_grid_tail hJ C_tr)
    tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩
  filter_upwards [h_ev] with n ⟨E_ok, hprob, hbody⟩
  exact hprob.trans (measureReal_mono (fun ω hω ↦ (hbody ω hω).2) (measure_ne_top _ _))

end AsymptoticTrendAndSetB

end Papers.arxiv_2508_21128
