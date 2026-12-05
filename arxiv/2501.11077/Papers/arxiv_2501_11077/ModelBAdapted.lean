module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11077.ModelBProperties
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Model B State-Dependent Adapted Parameter Regimes and Supermartingale Convergence

State-dependent adapted parameter regimes, isolated-vertex drift bounds, duplication-martingale
concentration, and supermartingale convergence for isolated vertices in Model B
(`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

* Drift and concentration tools:
  `Papers.«arxiv-2501.11077».measureReal_ge_le_integral_div`,
  `Papers.«arxiv-2501.11077».modelBDegreeCount_zero_div_bounds`,
  `Papers.«arxiv-2501.11077».modelB_zero_step_drift_le`,
  `Papers.«arxiv-2501.11077».tendstoInMeasure_modelBDegreeCount_zero_div_of_sum_q`.
* Proposition 3.7 (`\label{prop: updatingpq}`):
  `Papers.«arxiv-2501.11077».modelBAdaptedRegime1`,
  `Papers.«arxiv-2501.11077».modelBAdaptedRegime2`,
  `Papers.«arxiv-2501.11077».two_thirds_le_ae_of_modelBAdaptedRegime1`,
  `Papers.«arxiv-2501.11077».one_half_le_ae_of_modelBAdaptedRegime2`,
  `Papers.«arxiv-2501.11077».supermartingale_modelBDegreeCount_zero`,
  `Papers.«arxiv-2501.11077».exists_ae_tendsto_modelBDegreeCount_zero`,
  `Papers.«arxiv-2501.11077».tendstoInMeasure_modelBDegreeCount_zero_div_of_adaptedRegime`,
  `Papers.«arxiv-2501.11077».ae_modelBDegreeCount_zero_eq_zero_of_init_zero`,
  `Papers.«arxiv-2501.11077».exists_nontrivial_modelBAdaptedRegime1`,
  `Papers.«arxiv-2501.11077».exists_nontrivial_modelBAdaptedRegime2`.

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* Proposition 3.7 (`\label{prop: updatingpq}`, lines 383–410; proof lines 911–972):
  `modelBAdaptedRegime1`, `modelBAdaptedRegime2`, `two_thirds_le_ae_of_modelBAdaptedRegime1`,
  `one_half_le_ae_of_modelBAdaptedRegime2`, `supermartingale_modelBDegreeCount_zero`,
  `exists_ae_tendsto_modelBDegreeCount_zero`,
  `tendstoInMeasure_modelBDegreeCount_zero_div_of_adaptedRegime`,
  `ae_modelBDegreeCount_zero_eq_zero_of_init_zero`,
  `exists_nontrivial_modelBAdaptedRegime1`, `exists_nontrivial_modelBAdaptedRegime2`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Shared degree-sum, Markov, and duplication-martingale helpers -/

/-- First-moment Markov bound `μ.real {ω | a ≤ Z ω} ≤ (∫ ω, Z ω ∂μ) / a` for an integrable,
almost-surely nonnegative real random variable `Z` and threshold `a > 0`. -/
theorem measureReal_ge_le_integral_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z : Ω → ℝ} (hZ_int : Integrable Z μ)
    (hZ_nn : 0 ≤ᵐ[μ] Z) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ Z ω} ≤ (∫ ω, Z ω ∂μ) / a := by
  have hset : {ω | a ≤ Z ω} = {ω | ENNReal.ofReal a ≤ ENNReal.ofReal (Z ω)} := by
    ext ω; refine ⟨ENNReal.ofReal_le_ofReal, fun h ↦ ?_⟩
    have hpos : 0 < ENNReal.ofReal (Z ω) := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ha) h
    exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.ofReal_pos.mp hpos).le).mp h
  have hmk := mul_meas_ge_le_lintegral₀ hZ_int.aemeasurable.ennreal_ofReal (ENNReal.ofReal a)
  rw [← ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nn, ← hset] at hmk
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmk
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ← measureReal_def,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hZ_nn)] at hreal
  exact (le_div_iff₀' ha).mpr hreal

private lemma measureReal_le_of_ae_imp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {E F : Set Ω} {P : Ω → Prop}
    (hP : ∀ᵐ ω ∂μ, P ω) (himp : ∀ ω, P ω → ω ∈ E → ω ∈ F) : μ.real E ≤ μ.real F := by
  classical
  have hsub : E ⊆ {ω | P ω}ᶜ ∪ F := fun ω hω ↦
    if hG : P ω then Or.inr (himp ω hG hω) else Or.inl hG
  have hc : μ {ω | P ω}ᶜ = 0 := ae_iff.mp hP
  have h0 : μ.real {ω | P ω}ᶜ = 0 := by rw [measureReal_def, hc, ENNReal.toReal_zero]
  linarith [measureReal_mono (μ := μ) hsub, measureReal_union_le (μ := μ) {ω | P ω}ᶜ F]

/-- For `1 ≤ m₀`, the isolated-vertex proportion `N_{k,0} / N_k` in Model B lies in `[0, 1]` at
every step `k` and trajectory `ω`. -/
theorem modelBDegreeCount_zero_div_bounds {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    (k : ℕ) (ω : ddTrajSpace m₀) :
    0 ≤ (modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ) ∧
      (modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ) ≤ 1 := by
  have hN : (0 : ℝ) < (modelBVertCount G₀ k ω : ℝ) :=
    Nat.cast_pos.mpr (pos_modelBVertCount hm₀ G₀ ω)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le,
    (div_le_one hN).mpr (Nat.cast_le.mpr (modelBDegreeCount_le_vertCount G₀ 0 ω))⟩

/-- Pointwise upper bound on the one-step conditional isolated-vertex drift expression in Model B
for parameters `p, q ∈ [0, 1]` and `r ≤ 1`. -/
theorem modelB_zero_step_drift_le {m₀ : ℕ} (k : ℕ) (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) (ω : ddTrajSpace m₀) {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₁ : r ≤ 1) (M : ℕ) :
    q * (1 - 2 * r) * ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) +
      q * (1 - r) * (∑ j ∈ Finset.Icc 1 M,
        ((modelBDegreeCount G₀ k j ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) * p ^ j) +
      (1 - q) * (1 + ((modelBDegreeCount G₀ k 1 ω : ℝ) - (modelBDegreeCount G₀ k 0 ω : ℝ)) /
        (modelBVertCount G₀ k ω : ℝ)) ≤
      (2 * q * (1 - r) - 1) * ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) +
        p * q * (1 - r) + 2 * (1 - q) := by
  let N := modelBVertCount G₀ k ω
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (pos_modelBVertCount hm₀ G₀ ω)
  have hz₁ : (modelBDegreeCount G₀ k 1 ω : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hN).mpr (Nat.cast_le.mpr (modelBDegreeCount_le_vertCount G₀ 1 ω))
  have hsum_deg : ∑ j ∈ Finset.Icc 1 M, modelBDegreeCount G₀ k j ω ≤ N := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun j ↦ j < N)]
    have h0 : ∑ j ∈ (Finset.Icc 1 M).filter (fun j ↦ ¬ j < N), modelBDegreeCount G₀ k j ω = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [modelBDegreeCount_def]
        exact degreeCount_eq_zero_of_ge _ (not_lt.mp (Finset.mem_filter.mp hj).2)
    rw [h0, add_zero]
    exact (Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2).trans_eq
      (sum_modelBDegreeCount_range G₀ ω)
  have hS : ∑ j ∈ Finset.Icc 1 M, ((modelBDegreeCount G₀ k j ω : ℝ) / (N : ℝ)) * p ^ j ≤ p := by
    calc ∑ j ∈ Finset.Icc 1 M, ((modelBDegreeCount G₀ k j ω : ℝ) / (N : ℝ)) * p ^ j
        ≤ ∑ j ∈ Finset.Icc 1 M, ((modelBDegreeCount G₀ k j ω : ℝ) / (N : ℝ)) * p :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            ((pow_le_pow_of_le_one hp₀ hp₁ (Finset.mem_Icc.mp hj).1).trans_eq (pow_one p))
            (div_nonneg (Nat.cast_nonneg _) hN.le)
      _ = ((∑ j ∈ Finset.Icc 1 M, (modelBDegreeCount G₀ k j ω : ℝ)) / (N : ℝ)) * p := by
          rw [← Finset.sum_mul, Finset.sum_div]
      _ ≤ 1 * p := mul_le_mul_of_nonneg_right
          ((div_le_one hN).mpr (by exact_mod_cast hsum_deg)) hp₀
      _ = p := one_mul p
  have hS_mul := mul_le_mul_of_nonneg_left hS (mul_nonneg hq₀ (sub_nonneg.mpr hr₁))
  rw [sub_div]
  have hdel := mul_le_mul_of_nonneg_left (by linarith :
      1 + ((modelBDegreeCount G₀ k 1 ω : ℝ) / (N : ℝ) -
        (modelBDegreeCount G₀ k 0 ω : ℝ) / (N : ℝ)) ≤
      2 - (modelBDegreeCount G₀ k 0 ω : ℝ) / (N : ℝ)) (sub_nonneg.mpr hq₁)
  linarith

private def dupInd {m₀ : ℕ} (t : ℕ) (ω : ddTrajSpace m₀) : ℝ :=
  if (ω (t + 1)).1 = true then 1 else 0

private def dupMartDiff {m₀ : ℕ} (q_seq : ℕ → ddTrajSpace m₀ → ℝ) (t : ℕ)
    (ω : ddTrajSpace m₀) : ℝ := dupInd t ω - q_seq (m₀ + t) ω

private lemma stronglyMeasurable_dupMartDiff {m₀ : ℕ} (t : ℕ) {q_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq) :
    StronglyMeasurable[ddFiltration m₀ (m₀ + t + 1)] (dupMartDiff q_seq t) :=
  (stronglyMeasurable_ddFiltration_of_congr fun _ _ h ↦ by
    dsimp only [dupInd]; rw [h (t + 1) (by omega)]).sub
    ((hq_ad (m₀ + t)).mono ((ddFiltration m₀).mono (by omega)))

private lemma int_of_sm_abs_le {m₀ : ℕ} {μ : Measure (ddTrajSpace m₀)} [IsFiniteMeasure μ]
    {f : ddTrajSpace m₀ → ℝ} (hf : StronglyMeasurable f) (C : ℝ) (hb : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using hb)

private lemma ae_abs_dupMartDiff_le_one {m₀ t : ℕ} {μ : Measure (ddTrajSpace m₀)}
    {q_seq : ℕ → ddTrajSpace m₀ → ℝ} (hq : ∀ᵐ ω ∂μ, 0 ≤ q_seq (m₀ + t) ω ∧ q_seq (m₀ + t) ω ≤ 1) :
    ∀ᵐ ω ∂μ, |dupMartDiff q_seq t ω| ≤ 1 := by
  filter_upwards [hq] with ω ⟨h₀, h₁⟩
  dsimp only [dupMartDiff, dupInd]; rw [abs_le]
  cases (ω (t + 1)).1 <;> simp <;> constructor <;> linarith

private lemma sm_sum_dupMartDiff {m₀ : ℕ} {q_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq) (n : ℕ) :
    StronglyMeasurable[ddFiltration m₀ (m₀ + n)]
      (fun ω ↦ ∑ t ∈ Finset.range n, dupMartDiff q_seq t ω) := by
  have heq : (fun ω ↦ ∑ t ∈ Finset.range n, dupMartDiff q_seq t ω) =
      ∑ t ∈ Finset.range n, dupMartDiff q_seq t := by ext ω; simp
  rw [heq]; exact Finset.stronglyMeasurable_sum (Finset.range n) fun t ht ↦
    (stronglyMeasurable_dupMartDiff t hq_ad).mono
      ((ddFiltration m₀).mono (by have := Finset.mem_range.mp ht; omega))

private lemma ae_abs_sum_dupMartDiff_le {m₀ : ℕ} {μ : Measure (ddTrajSpace m₀)}
    {q_seq : ℕ → ddTrajSpace m₀ → ℝ} (n : ℕ)
    (hq : ∀ t < n, ∀ᵐ ω ∂μ, 0 ≤ q_seq (m₀ + t) ω ∧ q_seq (m₀ + t) ω ≤ 1) :
    ∀ᵐ ω ∂μ, |∑ t ∈ Finset.range n, dupMartDiff q_seq t ω| ≤ (n : ℝ) := by
  have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range n, |dupMartDiff q_seq t ω| ≤ 1 :=
    (eventually_all_finset (Finset.range n)).mpr fun t ht ↦
      ae_abs_dupMartDiff_le_one (hq t (Finset.mem_range.mp ht))
  filter_upwards [hall] with ω hω
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum hω)

private lemma integral_sq_sum_dupMartDiff_le {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq : ℕ → ddTrajSpace m₀ → ℝ) {q_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (r_seq : ℕ → ddTrajSpace m₀ → ℝ) (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq) (T : ℕ)
    (hq : ∀ t < T, ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq,
      0 ≤ q_seq (m₀ + t) ω ∧ q_seq (m₀ + t) ω ≤ 1) :
    ∫ ω, (∑ t ∈ Finset.range T, dupMartDiff q_seq t ω) ^ 2
        ∂modelBMeasure G₀ p_seq q_seq r_seq ≤ (T : ℝ) := by
  let μ := modelBMeasure G₀ p_seq q_seq r_seq
  induction T with
  | zero => simp
  | succ n ih =>
    let S : ddTrajSpace m₀ → ℝ := fun ω ↦ ∑ t ∈ Finset.range n, dupMartDiff q_seq t ω
    let d := dupMartDiff q_seq n
    have hqn := hq n (Nat.lt_succ_self n)
    have hS_sm := sm_sum_dupMartDiff hq_ad n
    have hS_sm0 := hS_sm.mono ((ddFiltration m₀).le _)
    have hd_sm0 := (stronglyMeasurable_dupMartDiff n hq_ad).mono ((ddFiltration m₀).le _)
    have hS_abs := ae_abs_sum_dupMartDiff_le n fun t ht ↦ hq t (Nat.lt_succ_of_lt ht)
    have hd_abs := ae_abs_dupMartDiff_le_one hqn
    have hS2_int : Integrable (fun ω ↦ S ω ^ 2) μ := int_of_sm_abs_le (hS_sm0.pow 2) ((n : ℝ) ^ 2)
      (by filter_upwards [hS_abs] with ω h; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2)
    have hd2_int : Integrable (fun ω ↦ d ω ^ 2) μ := int_of_sm_abs_le (hd_sm0.pow 2) 1
      (by filter_upwards [hd_abs] with ω h; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) h)
    have hSd_int : Integrable (S * d) μ := int_of_sm_abs_le (hS_sm0.mul hd_sm0) (n : ℝ)
      (by filter_upwards [hS_abs, hd_abs] with ω h₁ h₂; dsimp only [Pi.mul_apply]; rw [abs_mul]
          exact (mul_le_mul h₁ h₂ (abs_nonneg _) (Nat.cast_nonneg n)).trans_eq (mul_one _))
    have hd_int : Integrable d μ := int_of_sm_abs_le hd_sm0 1 hd_abs
    have hq_int : Integrable (q_seq (m₀ + n)) μ := int_of_sm_abs_le
      ((hq_ad (m₀ + n)).mono ((ddFiltration m₀).le _)) 1
      (by filter_upwards [hqn] with ω ⟨h₀, h₁⟩; rw [abs_of_nonneg h₀]; exact h₁)
    have hI_int : Integrable (dupInd (m₀ := m₀) n) μ := integrable_of_congr (m := m₀ + n + 1)
      (fun _ _ h ↦ by dsimp only [dupInd]; rw [h (n + 1) (by omega)]) μ
    have hce_d : μ[d | ddFiltration m₀ (m₀ + n)] =ᵐ[μ] 0 := by
      have hq_ce := condExp_of_stronglyMeasurable ((ddFiltration m₀).le _) (hq_ad (m₀ + n)) hq_int
      have hce_I : μ[dupInd n | ddFiltration m₀ (m₀ + n)] =ᵐ[μ] q_seq (m₀ + n) :=
        condExp_modelB_isDup_at G₀ p_seq r_seq n (hq_ad (m₀ + n))
          (by filter_upwards [hqn] with _ h; exact h.1)
          (by filter_upwards [hqn] with _ h; exact h.2)
      filter_upwards [condExp_sub hI_int hq_int (ddFiltration m₀ (m₀ + n)), hce_I] with ω hsub h₁
      change μ[dupInd n - q_seq (m₀ + n) | ddFiltration m₀ (m₀ + n)] ω = 0
      rw [hsub, Pi.sub_apply, h₁, congrFun hq_ce ω, sub_self]
    have horth : ∫ ω, S ω * d ω ∂μ = 0 := by
      change ∫ ω, (S * d) ω ∂μ = 0; rw [← integral_condExp ((ddFiltration m₀).le (m₀ + n))]
      have hzero : μ[S * d | ddFiltration m₀ (m₀ + n)] =ᵐ[μ] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (f := S) hS_sm hSd_int hd_int,
          hce_d] with ω h₁ h₂
        rw [h₁, Pi.mul_apply, h₂, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae hzero]; simp
    have hd2_le : ∫ ω, d ω ^ 2 ∂μ ≤ 1 := (integral_mono_ae hd2_int (integrable_const 1)
      (by filter_upwards [hd_abs] with ω h; rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) h)).trans_eq (by simp)
    have hexp : ∀ ω, (∑ t ∈ Finset.range (n + 1), dupMartDiff q_seq t ω) ^ 2 =
        (S ω ^ 2 + 2 * (S ω * d ω)) + d ω ^ 2 := fun ω ↦ by
      simp only [Finset.sum_range_succ, S, d]; ring
    change ∫ ω, (∑ t ∈ Finset.range (n + 1), dupMartDiff q_seq t ω) ^ 2 ∂μ ≤ _
    simp_rw [hexp]
    have hsum1 := integral_add (f := fun ω ↦ S ω ^ 2 + 2 * (S ω * d ω)) (g := fun ω ↦ d ω ^ 2)
      (hS2_int.add (hSd_int.const_mul 2)) hd2_int
    have hsum2 := integral_add (f := fun ω ↦ S ω ^ 2) (g := fun ω ↦ 2 * (S ω * d ω))
      hS2_int (hSd_int.const_mul 2)
    have hmul2 : ∫ ω, 2 * (S ω * d ω) ∂μ = 2 * ∫ ω, S ω * d ω ∂μ := integral_const_mul 2 _
    rw [hsum1, hsum2, hmul2, horth]
    have ih' := ih fun t ht ↦ hq t (Nat.lt_succ_of_lt ht)
    push_cast; linarith

/-- In Model B with strongly adapted duplication probabilities `q_seq` valued almost surely in
`[0, 1]`, if `𝔼[N_{m,0}]` is uniformly bounded and `m / 2 ≤ m₀ + ∑_{t < m - m₀} q_{m₀ + t}`
eventually almost surely, then `N_{m,0} / N_m` converges to `0` in probability as `m → ∞`. -/
theorem tendstoInMeasure_modelBDegreeCount_zero_div_of_sum_q {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) (p_seq : ℕ → ddTrajSpace m₀ → ℝ)
    {q_seq : ℕ → ddTrajSpace m₀ → ℝ} (r_seq : ℕ → ddTrajSpace m₀ → ℝ)
    (hq_ad : StronglyAdapted (ddFiltration m₀) q_seq)
    (hq : ∀ k ≥ m₀, ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq, 0 ≤ q_seq k ω ∧ q_seq k ω ≤ 1)
    {C : ℝ} (hC : ∀ m ≥ m₀,
      ∫ ω, (modelBDegreeCount G₀ m 0 ω : ℝ) ∂modelBMeasure G₀ p_seq q_seq r_seq ≤ C)
    (hsum_q : ∀ᶠ (m : ℕ) in atTop, ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq,
      (m : ℝ) / 2 ≤ (m₀ : ℝ) + ∑ t ∈ Finset.range (m - m₀), q_seq (m₀ + t) ω) :
    TendstoInMeasure (modelBMeasure G₀ p_seq q_seq r_seq)
      (fun (m : ℕ) ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (modelBVertCount G₀ m ω : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  let μ := modelBMeasure G₀ p_seq q_seq r_seq
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun m : ℕ ↦ (16 + 4 * C / ε) / (m : ℝ)) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop m₀, hsum_q] with m hm hq_m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm₀ hm)
  let T := m - m₀
  let S : ddTrajSpace m₀ → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, dupMartDiff q_seq t ω
  have hS_var := integral_sq_sum_dupMartDiff_le G₀ p_seq r_seq hq_ad T
    fun t _ ↦ hq (m₀ + t) (Nat.le_add_right m₀ t)
  have hS2_int : Integrable (fun ω ↦ S ω ^ 2) μ := int_of_sm_abs_le
    (((sm_sum_dupMartDiff hq_ad T).mono ((ddFiltration m₀).le _)).pow 2) ((T : ℝ) ^ 2)
    (by filter_upwards [ae_abs_sum_dupMartDiff_le T
          fun t _ ↦ hq (m₀ + t) (Nat.le_add_right m₀ t)] with ω h
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)
  let F₁ := {ω : ddTrajSpace m₀ | ((m : ℝ) / 4) ^ 2 ≤ S ω ^ 2}
  let F₂ := {ω : ddTrajSpace m₀ | ε * ((m : ℝ) / 4) ≤ (modelBDegreeCount G₀ m 0 ω : ℝ)}
  have hE : μ.real {ω | ε ≤ ‖(modelBDegreeCount G₀ m 0 ω : ℝ) /
      (modelBVertCount G₀ m ω : ℝ) - 0‖} ≤ μ.real F₁ + μ.real F₂ := by
    refine (measureReal_le_of_ae_imp (F := F₁ ∪ F₂) hq_m fun ω hq_ω hω ↦ ?_).trans
      (measureReal_union_le F₁ F₂)
    have hN : (0 : ℝ) < (modelBVertCount G₀ m ω : ℝ) :=
      Nat.cast_pos.mpr (pos_modelBVertCount hm₀ G₀ ω)
    change ε ≤ ‖(modelBDegreeCount G₀ m 0 ω : ℝ) / (modelBVertCount G₀ m ω : ℝ) - 0‖ at hω
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN.le)] at hω
    rcases lt_or_ge (modelBVertCount G₀ m ω : ℝ) ((m : ℝ) / 4) with hlt | hge
    · left
      have hvert : (modelBVertCount G₀ m ω : ℝ) =
          (m₀ : ℝ) + (∑ t ∈ Finset.range T, q_seq (m₀ + t) ω) + S ω := by
        rw [modelBVertCount_eq_add_sum_isDup hm₀, Nat.cast_add, Nat.cast_sum]
        have hI : ∀ t, ((if (ω (t + 1)).1 = true then 1 else 0 : ℕ) : ℝ) = dupInd t ω :=
          fun t ↦ by dsimp only [dupInd]; cases (ω (t + 1)).1 <;> simp
        simp_rw [hI]; dsimp only [S, dupMartDiff]; rw [Finset.sum_sub_distrib]; ring
      change ((m : ℝ) / 4) ^ 2 ≤ S ω ^ 2; nlinarith
    · exact Or.inr ((mul_le_mul_of_nonneg_left hge hε.le).trans ((le_div_iff₀ hN).mp hω))
  have hF₁ : μ.real F₁ ≤ 16 / (m : ℝ) :=
    (measureReal_ge_le_integral_div hS2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (by positivity)).trans
      ((div_le_div_of_nonneg_right (hS_var.trans (Nat.cast_le.mpr (Nat.sub_le m m₀)))
        (by positivity)).trans_eq (by field_simp [hm_pos.ne']; ring))
  have hF₂ : μ.real F₂ ≤ (4 * C / ε) / (m : ℝ) :=
    (measureReal_ge_le_integral_div (integrable_modelBDegreeCount G₀ m 0 μ)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) (by positivity)).trans
      ((div_le_div_of_nonneg_right (hC m hm) (by positivity)).trans_eq (by ring))
  exact (hE.trans (add_le_add hF₁ hF₂)).trans_eq (by ring)

/-! ### 2. Proposition 3.7: adapted parameter conditions and supermartingale convergence -/

/-- First state-dependent adapted parameter regime for Model B: `p_seq`, `q_seq`, and `r_seq` are
strongly adapted to `ddFiltration m₀` and satisfy `p_k, q_k ∈ [0, 1]`, `r_k ∈ [1 / 2, 1]`, and
the first coupled isolated-proportion inequality pair almost surely for all `k ≥ m₀`. -/
def modelBAdaptedRegime1 {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) : Prop :=
  StronglyAdapted (ddFiltration m₀) p_seq ∧ StronglyAdapted (ddFiltration m₀) q_seq ∧
  StronglyAdapted (ddFiltration m₀) r_seq ∧
  ∀ k ≥ m₀, ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq,
    0 ≤ p_seq k ω ∧ p_seq k ω ≤ 1 ∧ 0 ≤ q_seq k ω ∧ q_seq k ω ≤ 1 ∧
    1 / 2 ≤ r_seq k ω ∧ r_seq k ω ≤ 1 ∧
    (1 + (2 * r_seq k ω - 1) / 2 *
      ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)))⁻¹ ≤ q_seq k ω ∧
    (r_seq k ω < 1 → p_seq k ω ≤ (2 * r_seq k ω - 1) / (1 - r_seq k ω) *
      ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) -
      2 / (1 - r_seq k ω) * ((1 - q_seq k ω) / q_seq k ω))

/-- Unapplied function-level unfolding equation for `modelBAdaptedRegime1`. -/
theorem modelBAdaptedRegime1_def {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) :
    modelBAdaptedRegime1 G₀ = fun p_seq q_seq r_seq ↦
      StronglyAdapted (ddFiltration m₀) p_seq ∧ StronglyAdapted (ddFiltration m₀) q_seq ∧
      StronglyAdapted (ddFiltration m₀) r_seq ∧
      ∀ k ≥ m₀, ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq,
        0 ≤ p_seq k ω ∧ p_seq k ω ≤ 1 ∧ 0 ≤ q_seq k ω ∧ q_seq k ω ≤ 1 ∧
        1 / 2 ≤ r_seq k ω ∧ r_seq k ω ≤ 1 ∧
        (1 + (2 * r_seq k ω - 1) / 2 *
          ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)))⁻¹ ≤ q_seq k ω ∧
        (r_seq k ω < 1 → p_seq k ω ≤ (2 * r_seq k ω - 1) / (1 - r_seq k ω) *
          ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) -
          2 / (1 - r_seq k ω) * ((1 - q_seq k ω) / q_seq k ω)) := by rfl

/-- Pointwise characterization of `modelBAdaptedRegime1`. -/
@[simp] theorem modelBAdaptedRegime1_iff {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) :
    modelBAdaptedRegime1 G₀ p_seq q_seq r_seq ↔
      StronglyAdapted (ddFiltration m₀) p_seq ∧ StronglyAdapted (ddFiltration m₀) q_seq ∧
      StronglyAdapted (ddFiltration m₀) r_seq ∧
      ∀ k ≥ m₀, ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq,
        0 ≤ p_seq k ω ∧ p_seq k ω ≤ 1 ∧ 0 ≤ q_seq k ω ∧ q_seq k ω ≤ 1 ∧
        1 / 2 ≤ r_seq k ω ∧ r_seq k ω ≤ 1 ∧
        (1 + (2 * r_seq k ω - 1) / 2 *
          ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)))⁻¹ ≤ q_seq k ω ∧
        (r_seq k ω < 1 → p_seq k ω ≤ (2 * r_seq k ω - 1) / (1 - r_seq k ω) *
          ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) -
          2 / (1 - r_seq k ω) * ((1 - q_seq k ω) / q_seq k ω)) := by rfl

/-- Second state-dependent adapted parameter regime for Model B: `p_seq`, `q_seq`, and `r_seq` are
strongly adapted to `ddFiltration m₀` and satisfy `p_k, q_k ∈ [0, 1]`, `r_k ∈ [1 / 2, 1]`, and
the second coupled isolated-proportion inequality pair almost surely for all `k ≥ m₀`. -/
def modelBAdaptedRegime2 {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) : Prop :=
  StronglyAdapted (ddFiltration m₀) p_seq ∧ StronglyAdapted (ddFiltration m₀) q_seq ∧
  StronglyAdapted (ddFiltration m₀) r_seq ∧
  ∀ k ≥ m₀, ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq,
    0 ≤ p_seq k ω ∧ p_seq k ω ≤ 1 ∧ 0 ≤ q_seq k ω ∧ q_seq k ω ≤ 1 ∧
    1 / 2 ≤ r_seq k ω ∧ r_seq k ω ≤ 1 ∧
    (1 - 2⁻¹ * ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ))) *
      (1 - (1 - r_seq k ω) *
        ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)))⁻¹ ≤ q_seq k ω ∧
    (r_seq k ω < 1 → p_seq k ω ≤
      ((1 - 2 * q_seq k ω * (1 - r_seq k ω)) *
        ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) -
        2 * (1 - q_seq k ω)) * (q_seq k ω * (1 - r_seq k ω))⁻¹)

/-- Unapplied function-level unfolding equation for `modelBAdaptedRegime2`. -/
theorem modelBAdaptedRegime2_def {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) :
    modelBAdaptedRegime2 G₀ = fun p_seq q_seq r_seq ↦
      StronglyAdapted (ddFiltration m₀) p_seq ∧ StronglyAdapted (ddFiltration m₀) q_seq ∧
      StronglyAdapted (ddFiltration m₀) r_seq ∧
      ∀ k ≥ m₀, ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq,
        0 ≤ p_seq k ω ∧ p_seq k ω ≤ 1 ∧ 0 ≤ q_seq k ω ∧ q_seq k ω ≤ 1 ∧
        1 / 2 ≤ r_seq k ω ∧ r_seq k ω ≤ 1 ∧
        (1 - 2⁻¹ * ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ))) *
          (1 - (1 - r_seq k ω) *
            ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)))⁻¹ ≤ q_seq k ω ∧
        (r_seq k ω < 1 → p_seq k ω ≤
          ((1 - 2 * q_seq k ω * (1 - r_seq k ω)) *
            ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) -
            2 * (1 - q_seq k ω)) * (q_seq k ω * (1 - r_seq k ω))⁻¹) := by rfl

/-- Pointwise characterization of `modelBAdaptedRegime2`. -/
@[simp] theorem modelBAdaptedRegime2_iff {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀))
    (p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ) :
    modelBAdaptedRegime2 G₀ p_seq q_seq r_seq ↔
      StronglyAdapted (ddFiltration m₀) p_seq ∧ StronglyAdapted (ddFiltration m₀) q_seq ∧
      StronglyAdapted (ddFiltration m₀) r_seq ∧
      ∀ k ≥ m₀, ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq,
        0 ≤ p_seq k ω ∧ p_seq k ω ≤ 1 ∧ 0 ≤ q_seq k ω ∧ q_seq k ω ≤ 1 ∧
        1 / 2 ≤ r_seq k ω ∧ r_seq k ω ≤ 1 ∧
        (1 - 2⁻¹ * ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ))) *
          (1 - (1 - r_seq k ω) *
            ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)))⁻¹ ≤ q_seq k ω ∧
        (r_seq k ω < 1 → p_seq k ω ≤
          ((1 - 2 * q_seq k ω * (1 - r_seq k ω)) *
            ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) -
            2 * (1 - q_seq k ω)) * (q_seq k ω * (1 - r_seq k ω))⁻¹) := by rfl

/-- Under `modelBAdaptedRegime1`, `2 / 3 ≤ q_seq k` almost surely for every `k ≥ m₀`. -/
theorem two_thirds_le_ae_of_modelBAdaptedRegime1 {m₀ k : ℕ} (hm₀ : 1 ≤ m₀) (hk : m₀ ≤ k)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (h1 : modelBAdaptedRegime1 G₀ p_seq q_seq r_seq) :
    (fun _ ↦ (2 : ℝ) / 3) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq k := by
  rw [modelBAdaptedRegime1_iff] at h1
  filter_upwards [h1.2.2.2 k hk] with ω ⟨_, _, _, _, hr₀, hr₁, hq_lb, _⟩
  obtain ⟨hz₀, hz₁⟩ := modelBDegreeCount_zero_div_bounds hm₀ G₀ k ω
  have hinv := inv_anti₀ (by nlinarith) (by nlinarith : 1 + (2 * r_seq k ω - 1) / 2 *
    ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) ≤ 3 / 2)
  linarith [hq_lb]

/-- Under `modelBAdaptedRegime2`, `1 / 2 ≤ q_seq k` almost surely for every `k ≥ m₀`. -/
theorem one_half_le_ae_of_modelBAdaptedRegime2 {m₀ k : ℕ} (hm₀ : 1 ≤ m₀) (hk : m₀ ≤ k)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (h2 : modelBAdaptedRegime2 G₀ p_seq q_seq r_seq) :
    (fun _ ↦ (1 : ℝ) / 2) ≤ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] q_seq k := by
  rw [modelBAdaptedRegime2_iff] at h2
  filter_upwards [h2.2.2.2 k hk] with ω ⟨_, _, _, _, hr₀, hr₁, hq_lb, _⟩
  obtain ⟨hz₀, hz₁⟩ := modelBDegreeCount_zero_div_bounds hm₀ G₀ k ω
  let z := (modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)
  let d := 1 - (1 - r_seq k ω) * z
  have hd_pos : 0 < d := by dsimp only [d]; nlinarith
  refine ((show (1 : ℝ) / 2 = ((1 : ℝ) / 2 * d) * d⁻¹ by field_simp [hd_pos.ne']).trans_le
    ?_).trans hq_lb
  exact mul_le_mul_of_nonneg_right (by dsimp only [d]; nlinarith) (inv_nonneg.mpr hd_pos.le)

/-- Under `modelBAdaptedRegime1` or `modelBAdaptedRegime2`, the isolated-vertex count `N_{m,0}`
in Model B is a supermartingale with respect to `ddFiltration m₀`. -/
theorem supermartingale_modelBDegreeCount_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (G₀ : SimpleGraph (Fin m₀))
    {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hcond : modelBAdaptedRegime1 G₀ p_seq q_seq r_seq ∨
      modelBAdaptedRegime2 G₀ p_seq q_seq r_seq) :
    Supermartingale (fun m ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ)) (ddFiltration m₀)
      (modelBMeasure G₀ p_seq q_seq r_seq) := by
  let μ := modelBMeasure G₀ p_seq q_seq r_seq
  let X : ℕ → ddTrajSpace m₀ → ℝ := fun m ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ)
  have hadp : StronglyAdapted (ddFiltration m₀) p_seq ∧
      StronglyAdapted (ddFiltration m₀) q_seq ∧ StronglyAdapted (ddFiltration m₀) r_seq ∧
      ∀ k ≥ m₀, ∀ᵐ ω ∂μ, 0 ≤ p_seq k ω ∧ p_seq k ω ≤ 1 ∧ 0 ≤ q_seq k ω ∧ q_seq k ω ≤ 1 ∧
        1 / 2 ≤ r_seq k ω ∧ r_seq k ω ≤ 1 := by
    rcases hcond with h1 | h2
    · rw [modelBAdaptedRegime1_iff] at h1
      exact ⟨h1.1, h1.2.1, h1.2.2.1, fun k hk ↦ (h1.2.2.2 k hk).mono fun _ h ↦
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩
    · rw [modelBAdaptedRegime2_iff] at h2
      exact ⟨h2.1, h2.2.1, h2.2.2.1, fun k hk ↦ (h2.2.2.2 k hk).mono fun _ h ↦
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩
  refine supermartingale_of_condExp_sub_nonneg_nat (stronglyAdapted_modelBDegreeCount G₀ 0)
    (fun m ↦ integrable_modelBDegreeCount G₀ m 0 μ) fun k ↦ ?_
  rcases lt_or_ge k m₀ with hk_lt | hk_ge
  · have hzero : X k - X (k + 1) = 0 := funext fun _ ↦ by
      dsimp only [X, Pi.sub_apply, Pi.zero_apply]
      rw [modelBDegreeCount_of_le hk_lt.le, modelBDegreeCount_of_le (by omega : k + 1 ≤ m₀),
        sub_self]
    rw [hzero, condExp_zero]
  · have hb := hadp.2.2.2 k hk_ge
    have hce := condExp_sub_modelBDegreeCount_zero_succ (m := k + 1) hm₀ (by omega) G₀
      hadp.1 hadp.2.1 hadp.2.2.1 (hb.mono fun _ h ↦ h.1) (hb.mono fun _ h ↦ h.2.1)
      (hb.mono fun _ h ↦ h.2.2.1) (hb.mono fun _ h ↦ h.2.2.2.1)
      (hb.mono fun ω h ↦ by
        change 0 ≤ r_seq (k + 1 - 1) ω
        rw [Nat.add_sub_cancel]
        linarith [h.2.2.2.2.1])
      (hb.mono fun _ h ↦ h.2.2.2.2.2)
    rw [Nat.add_sub_cancel k 1, show k + 1 - 2 = k - 1 by omega] at hce
    suffices halg : ∀ᵐ ω ∂μ,
        (2 * q_seq k ω * (1 - r_seq k ω) - 1) *
            ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)) +
          p_seq k ω * q_seq k ω * (1 - r_seq k ω) + 2 * (1 - q_seq k ω) ≤ 0 by
      rw [show X k - X (k + 1) = -(X (k + 1) - X k) from funext fun _ ↦ by simp]
      filter_upwards [condExp_neg (μ := μ) (X (k + 1) - X k) (ddFiltration m₀ k), hce, hb, halg]
        with ω hneg hce_ω hb_ω h_le
      change 0 ≤ μ[-(X (k + 1) - X k) | ddFiltration m₀ k] ω
      rw [hneg, Pi.neg_apply, neg_nonneg]
      exact (hce_ω.trans_le (modelB_zero_step_drift_le k hm₀ G₀ ω hb_ω.1 hb_ω.2.1 hb_ω.2.2.1
        hb_ω.2.2.2.1 hb_ω.2.2.2.2.2 (k - 1))).trans h_le
    rcases hcond with h1 | h2
    · have hq23 := two_thirds_le_ae_of_modelBAdaptedRegime1 hm₀ hk_ge G₀ h1
      rw [modelBAdaptedRegime1_iff] at h1
      filter_upwards [h1.2.2.2 k hk_ge, hq23] with ω ⟨_, _, _, hq₁, hr₀, hr₁, hq_lb, hp_ub⟩ hq_23
      obtain ⟨hz₀, _⟩ := modelBDegreeCount_zero_div_bounds hm₀ G₀ k ω
      let z := (modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)
      have hden_pos : 0 < 1 + (2 * r_seq k ω - 1) / 2 * z := by nlinarith
      have hR_nn : 0 ≤ ((2 * r_seq k ω - 1) * z + 2) * q_seq k ω - 2 := by
        have hmul := mul_le_mul_of_nonneg_left hq_lb
          (by linarith : 0 ≤ (2 * r_seq k ω - 1) * z + 2)
        have hlhs : ((2 * r_seq k ω - 1) * z + 2) * (1 + (2 * r_seq k ω - 1) / 2 * z)⁻¹ = 2 := by
          rw [show (2 * r_seq k ω - 1) * z + 2 = 2 * (1 + (2 * r_seq k ω - 1) / 2 * z) by ring,
            mul_assoc, mul_inv_cancel₀ hden_pos.ne', mul_one]
        dsimp only [z] at hmul hlhs ⊢; linarith
      rcases eq_or_lt_of_le hr₁ with hr_eq | hr_lt
      · dsimp only [z] at hR_nn ⊢; rw [hr_eq] at hR_nn ⊢; nlinarith
      · have hq_pos : 0 < q_seq k ω := by linarith [show (0 : ℝ) < 2 / 3 by norm_num, hq_23]
        have h1r_pos : 0 < 1 - r_seq k ω := sub_pos.mpr hr_lt
        have hmul := mul_le_mul_of_nonneg_right (hp_ub hr_lt) (mul_pos hq_pos h1r_pos).le
        have hrhs : ((2 * r_seq k ω - 1) / (1 - r_seq k ω) * z -
            2 / (1 - r_seq k ω) * ((1 - q_seq k ω) / q_seq k ω)) *
            (q_seq k ω * (1 - r_seq k ω)) = ((2 * r_seq k ω - 1) * z + 2) * q_seq k ω - 2 := by
          field_simp [hq_pos.ne', h1r_pos.ne']; ring
        rw [hrhs] at hmul; dsimp only [z] at hmul hR_nn ⊢; nlinarith
    · have hq12 := one_half_le_ae_of_modelBAdaptedRegime2 hm₀ hk_ge G₀ h2
      rw [modelBAdaptedRegime2_iff] at h2
      filter_upwards [h2.2.2.2 k hk_ge, hq12] with ω ⟨_, _, _, _, hr₀, hr₁, hq_lb, hp_ub⟩ hq_12
      obtain ⟨hz₀, hz₁⟩ := modelBDegreeCount_zero_div_bounds hm₀ G₀ k ω
      let z := (modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)
      have hd_pos : 0 < 1 - (1 - r_seq k ω) * z := by nlinarith
      have hRt_nn : 0 ≤ (1 - 2 * q_seq k ω * (1 - r_seq k ω)) * z - 2 * (1 - q_seq k ω) := by
        have hmul := mul_le_mul_of_nonneg_right hq_lb hd_pos.le
        rw [mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one] at hmul; linarith
      rcases eq_or_lt_of_le hr₁ with hr_eq | hr_lt
      · dsimp only [z] at hRt_nn ⊢; rw [hr_eq] at hRt_nn ⊢; linarith
      · have hq_pos : 0 < q_seq k ω := by linarith [show (0 : ℝ) < 1 / 2 by norm_num, hq_12]
        have hqr_pos : 0 < q_seq k ω * (1 - r_seq k ω) := mul_pos hq_pos (sub_pos.mpr hr_lt)
        have hmul := mul_le_mul_of_nonneg_right (hp_ub hr_lt) hqr_pos.le
        rw [mul_assoc, inv_mul_cancel₀ hqr_pos.ne', mul_one] at hmul
        dsimp only [z] at hmul hRt_nn ⊢; linarith

private lemma integral_modelBDegreeCount_zero_le_init {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hcond : modelBAdaptedRegime1 G₀ p_seq q_seq r_seq ∨
      modelBAdaptedRegime2 G₀ p_seq q_seq r_seq) (m : ℕ) :
    ∫ ω, (modelBDegreeCount G₀ m 0 ω : ℝ) ∂modelBMeasure G₀ p_seq q_seq r_seq ≤
      degreeCount G₀ 0 := by
  rcases le_or_gt m m₀ with hm | hm
  · simp [modelBDegreeCount_of_le hm]
  · have hle := (supermartingale_modelBDegreeCount_zero hm₀ G₀ hcond).setIntegral_le
      hm.le MeasurableSet.univ
    simpa [Measure.restrict_univ, modelBDegreeCount_init] using hle

/-- Under `modelBAdaptedRegime1` or `modelBAdaptedRegime2`, the isolated-vertex count `N_{m,0}`
in Model B converges almost surely to an integrable limit `L` satisfying `𝔼[L] ≤ N_{m₀,0}`. -/
theorem exists_ae_tendsto_modelBDegreeCount_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hcond : modelBAdaptedRegime1 G₀ p_seq q_seq r_seq ∨
      modelBAdaptedRegime2 G₀ p_seq q_seq r_seq) :
    ∃ L : ddTrajSpace m₀ → ℝ,
      Integrable L (modelBMeasure G₀ p_seq q_seq r_seq) ∧
      (∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq,
        Tendsto (fun m : ℕ ↦ (modelBDegreeCount G₀ m 0 ω : ℝ)) atTop (𝓝 (L ω))) ∧
      ∫ ω, L ω ∂modelBMeasure G₀ p_seq q_seq r_seq ≤ degreeCount G₀ 0 := by
  let μ := modelBMeasure G₀ p_seq q_seq r_seq
  let X : ℕ → ddTrajSpace m₀ → ℝ := fun m ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ)
  have hsub : Submartingale (-X) (ddFiltration m₀) μ :=
    (supermartingale_modelBDegreeCount_zero hm₀ G₀ hcond).neg
  let R : ℝ≥0 := ⟨degreeCount G₀ 0, Nat.cast_nonneg _⟩
  have hbdd : ∀ n, eLpNorm ((-X) n) 1 μ ≤ R := fun n ↦ by
    have hInt := integrable_modelBDegreeCount G₀ n 0 μ
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm hInt.aestronglyMeasurable,
      show (fun ω ↦ ‖X n ω‖ₑ) = fun ω ↦ ENNReal.ofReal (X n ω) from
        funext fun _ ↦ Real.eNorm_eq_ofReal (Nat.cast_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal
      (integral_modelBDegreeCount_zero_le_init hm₀ G₀ hcond n)).trans_eq
      (ENNReal.ofReal_eq_coe_nnreal (Nat.cast_nonneg _))
  let L : ddTrajSpace m₀ → ℝ := fun ω ↦ -(ddFiltration m₀).limitProcess (-X) μ ω
  have hbdd_sup : ⨆ n, eLpNorm ((-X) n) 1 μ < ∞ :=
    lt_of_le_of_lt (iSup_le hbdd) ENNReal.coe_lt_top
  have hL_int : Integrable L μ :=
    (memLp_one_iff_integrable.mp (hsub.memLp_limitProcess hbdd_sup)).neg
  have hL_ae : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ X m ω) atTop (𝓝 (L ω)) :=
    (hsub.ae_tendsto_limitProcess hbdd_sup).mono fun _ hω ↦ by
      simpa only [X, L, Pi.neg_apply, neg_neg] using hω.neg
  have hL_nn : 0 ≤ᵐ[μ] L := hL_ae.mono fun _ hω ↦ ge_of_tendsto' hω fun _ ↦ Nat.cast_nonneg _
  have hfatou : ∫⁻ ω, ENNReal.ofReal (L ω) ∂μ ≤ ENNReal.ofReal (degreeCount G₀ 0) := by
    rw [lintegral_congr_ae (hL_ae.mono fun _ hω ↦
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq.symm)]
    refine (lintegral_liminf_le fun m ↦
      ((stronglyAdapted_modelBDegreeCount G₀ 0 m).mono
        ((ddFiltration m₀).le m)).measurable.ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦ ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_modelBDegreeCount G₀ m 0 μ)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_modelBDegreeCount_zero_le_init hm₀ G₀ hcond m)
  rw [← ofReal_integral_eq_lintegral_ofReal hL_int hL_nn] at hfatou
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hL_nn),
    ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at htr
  exact ⟨L, hL_int, hL_ae, htr⟩

/-- Under `modelBAdaptedRegime1` or `modelBAdaptedRegime2`, the proportion `N_{m,0} / N_m` of
isolated vertices in Model B converges to `0` in probability as `m → ∞`. -/
theorem tendstoInMeasure_modelBDegreeCount_zero_div_of_adaptedRegime {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hcond : modelBAdaptedRegime1 G₀ p_seq q_seq r_seq ∨
      modelBAdaptedRegime2 G₀ p_seq q_seq r_seq) :
    TendstoInMeasure (modelBMeasure G₀ p_seq q_seq r_seq)
      (fun (m : ℕ) ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) / (modelBVertCount G₀ m ω : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hq_ad : StronglyAdapted (ddFiltration m₀) q_seq :=
    hcond.elim (fun h1 ↦ (modelBAdaptedRegime1_iff _ _ _ _ |>.mp h1).2.1)
      (fun h2 ↦ (modelBAdaptedRegime2_iff _ _ _ _ |>.mp h2).2.1)
  have hq_half : ∀ k ≥ m₀,
      ∀ᵐ ω ∂modelBMeasure G₀ p_seq q_seq r_seq, 1 / 2 ≤ q_seq k ω ∧ q_seq k ω ≤ 1 := fun k hk ↦ by
    rcases hcond with h1 | h2
    · filter_upwards [(modelBAdaptedRegime1_iff _ _ _ _ |>.mp h1).2.2.2 k hk,
        two_thirds_le_ae_of_modelBAdaptedRegime1 hm₀ hk G₀ h1] with _ hω h23
      exact ⟨by linarith, hω.2.2.2.1⟩
    · filter_upwards [(modelBAdaptedRegime2_iff _ _ _ _ |>.mp h2).2.2.2 k hk,
        one_half_le_ae_of_modelBAdaptedRegime2 hm₀ hk G₀ h2] with _ hω h12
      exact ⟨h12, hω.2.2.2.1⟩
  refine tendstoInMeasure_modelBDegreeCount_zero_div_of_sum_q hm₀ G₀ p_seq r_seq hq_ad
    (fun k hk ↦ (hq_half k hk).mono fun _ h ↦ ⟨by linarith [h.1], h.2⟩)
    (fun m _ ↦ integral_modelBDegreeCount_zero_le_init hm₀ G₀ hcond m) ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  filter_upwards [(eventually_all_finset (Finset.range (m - m₀))).mpr
    fun t (_ : t ∈ Finset.range (m - m₀)) ↦
      (hq_half (m₀ + t) (Nat.le_add_right m₀ t)).mono fun _ h ↦ h.1] with ω hω
  have hsum : ((m - m₀ : ℕ) : ℝ) * (1 / 2) ≤ ∑ t ∈ Finset.range (m - m₀), q_seq (m₀ + t) ω := by
    simpa using Finset.sum_le_sum hω
  rw [Nat.cast_sub hm] at hsum; linarith

/-- Under `modelBAdaptedRegime1` or `modelBAdaptedRegime2`, if the initial graph `G₀` has no
isolated vertices, then `N_{m,0} = 0` almost surely for every `m`. -/
theorem ae_modelBDegreeCount_zero_eq_zero_of_init_zero {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) {p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ}
    (hcond : modelBAdaptedRegime1 G₀ p_seq q_seq r_seq ∨
      modelBAdaptedRegime2 G₀ p_seq q_seq r_seq)
    (hinit : degreeCount G₀ 0 = 0) (m : ℕ) :
    modelBDegreeCount G₀ m 0 =ᵐ[modelBMeasure G₀ p_seq q_seq r_seq] 0 := by
  let μ := modelBMeasure G₀ p_seq q_seq r_seq
  have hle := integral_modelBDegreeCount_zero_le_init hm₀ G₀ hcond m
  rw [hinit, Nat.cast_zero] at hle
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ (modelBDegreeCount G₀ m 0 ω : ℝ) :=
    Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
  exact ((integral_eq_zero_iff_of_nonneg_ae hnn (integrable_modelBDegreeCount G₀ m 0 μ)).mp
    (le_antisymm hle (integral_nonneg_of_ae hnn))).mono fun _ hω ↦ Nat.cast_eq_zero.mp hω

private lemma stronglyAdapted_of_zero_ratio {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (F : ℝ → ℝ) :
    StronglyAdapted (ddFiltration m₀)
      (fun k ω ↦ F ((modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ))) :=
  fun k ↦ stronglyMeasurable_ddFiltration_of_congr fun _ _ h ↦ by
    dsimp only; rw [modelBDegreeCount_congr G₀ k 0 h, modelBVertCount_congr G₀ k h]

/-- Every initial graph `G₀` with `2 ≤ m₀` admits adapted parameter sequences satisfying
`modelBAdaptedRegime1` with `r_seq = 3 / 4` and strictly interior initial parameters whenever
`G₀` has at least one isolated vertex. -/
theorem exists_nontrivial_modelBAdaptedRegime1 {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) :
    ∃ p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ,
      (∀ k ω, r_seq k ω = 3 / 4) ∧
      (degreeCount G₀ 0 ≠ 0 → ∀ ω, 0 < p_seq m₀ ω ∧ q_seq m₀ ω < 1) ∧
      modelBAdaptedRegime1 G₀ p_seq q_seq r_seq := by
  have hm₀1 : 1 ≤ m₀ := by omega
  let z_fn : ℕ → ddTrajSpace m₀ → ℝ := fun k ω ↦
    (modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)
  refine ⟨fun k ω ↦ z_fn k ω / 2, fun k ω ↦ (1 + z_fn k ω / 8)⁻¹, fun _ _ ↦ 3 / 4,
    fun _ _ ↦ rfl, fun hdeg ω ↦ ?_, ?_⟩
  · have hz : 0 < z_fn m₀ ω := by
      dsimp only [z_fn]; rw [modelBDegreeCount_init, modelBVertCount_init]
      exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)) (Nat.cast_pos.mpr hm₀1)
    exact ⟨by linarith, inv_lt_one_of_one_lt₀ (by linarith)⟩
  · rw [modelBAdaptedRegime1_iff]
    refine ⟨stronglyAdapted_of_zero_ratio G₀ (· / 2),
      stronglyAdapted_of_zero_ratio G₀ (fun z ↦ (1 + z / 8)⁻¹),
      fun _ ↦ stronglyMeasurable_const, fun k _ ↦ Eventually.of_forall fun ω ↦ ?_⟩
    obtain ⟨hz₀, hz₁⟩ := modelBDegreeCount_zero_div_bounds hm₀1 G₀ k ω
    have hd_pos : 0 < 1 + z_fn k ω / 8 := by dsimp only [z_fn]; linarith
    refine ⟨by dsimp only [z_fn]; linarith, by dsimp only [z_fn]; linarith,
      (inv_pos.mpr hd_pos).le, inv_le_one_of_one_le₀ (by dsimp only [z_fn]; linarith),
      by norm_num, by norm_num, inv_anti₀ hd_pos (by dsimp only [z_fn]; linarith), fun _ ↦ ?_⟩
    have hrhs : (2 * ((3 : ℝ) / 4) - 1) / (1 - 3 / 4) * z_fn k ω -
        2 / (1 - 3 / 4) * ((1 - (1 + z_fn k ω / 8)⁻¹) / (1 + z_fn k ω / 8)⁻¹) = z_fn k ω := by
      field_simp [hd_pos.ne', show 8 + z_fn k ω ≠ 0 by dsimp only [z_fn]; linarith]; ring
    dsimp only [z_fn] at hrhs ⊢; linarith

/-- Every initial graph `G₀` with `2 ≤ m₀` admits adapted parameter sequences satisfying
`modelBAdaptedRegime2` with `r_seq = 3 / 4` and strictly interior initial parameters whenever
`G₀` has at least one isolated vertex. -/
theorem exists_nontrivial_modelBAdaptedRegime2 {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    (G₀ : SimpleGraph (Fin m₀)) :
    ∃ p_seq q_seq r_seq : ℕ → ddTrajSpace m₀ → ℝ,
      (∀ k ω, r_seq k ω = 3 / 4) ∧
      (degreeCount G₀ 0 ≠ 0 → ∀ ω, 0 < p_seq m₀ ω ∧ q_seq m₀ ω < 1) ∧
      modelBAdaptedRegime2 G₀ p_seq q_seq r_seq := by
  have hm₀1 : 1 ≤ m₀ := by omega
  let z_fn : ℕ → ddTrajSpace m₀ → ℝ := fun k ω ↦
    (modelBDegreeCount G₀ k 0 ω : ℝ) / (modelBVertCount G₀ k ω : ℝ)
  let q_seq : ℕ → ddTrajSpace m₀ → ℝ := fun k ω ↦ (1 - 3 / 8 * z_fn k ω) * (1 - z_fn k ω / 4)⁻¹
  refine ⟨fun k ω ↦ z_fn k ω / 2, q_seq, fun _ _ ↦ 3 / 4, fun _ _ ↦ rfl, fun hdeg ω ↦ ?_, ?_⟩
  · obtain ⟨_, hz_le1⟩ := modelBDegreeCount_zero_div_bounds hm₀1 G₀ m₀ ω
    have hz : 0 < z_fn m₀ ω := by
      dsimp only [z_fn]; rw [modelBDegreeCount_init, modelBVertCount_init]
      exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)) (Nat.cast_pos.mpr hm₀1)
    exact ⟨by linarith,
      (mul_inv_lt_iff₀ (by dsimp only [z_fn]; linarith)).mpr (by dsimp only [z_fn]; linarith)⟩
  · rw [modelBAdaptedRegime2_iff]
    refine ⟨stronglyAdapted_of_zero_ratio G₀ (· / 2),
      stronglyAdapted_of_zero_ratio G₀ (fun z ↦ (1 - 3 / 8 * z) * (1 - z / 4)⁻¹),
      fun _ ↦ stronglyMeasurable_const, fun k _ ↦ Eventually.of_forall fun ω ↦ ?_⟩
    obtain ⟨hz₀, hz₁⟩ := modelBDegreeCount_zero_div_bounds hm₀1 G₀ k ω
    have hd_pos : 0 < 1 - z_fn k ω / 4 := by dsimp only [z_fn]; linarith
    have hq_pos : 0 < q_seq k ω := mul_pos (by dsimp only [z_fn]; linarith) (inv_pos.mpr hd_pos)
    have hq_le1 : q_seq k ω ≤ 1 := (mul_inv_le_iff₀ hd_pos).mpr (by dsimp only [z_fn]; linarith)
    refine ⟨by dsimp only [z_fn]; linarith, by dsimp only [z_fn]; linarith, hq_pos.le, hq_le1,
      by norm_num, by norm_num, ?_, fun _ ↦ ?_⟩
    · rw [show 1 - (1 - (3 : ℝ) / 4) * z_fn k ω = 1 - z_fn k ω / 4 by ring]
      exact mul_le_mul_of_nonneg_right (by dsimp only [z_fn]; linarith) (inv_nonneg.mpr hd_pos.le)
    · have hqd : q_seq k ω * (1 - z_fn k ω / 4) = 1 - 3 / 8 * z_fn k ω := by
        dsimp only [q_seq]; rw [mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one]
      have hnum : (1 - 2 * q_seq k ω * (1 - (3 : ℝ) / 4)) * z_fn k ω - 2 * (1 - q_seq k ω) =
          z_fn k ω / 4 := by linarith
      rw [hnum, show (z_fn k ω / 4) * (q_seq k ω * (1 - (3 : ℝ) / 4))⁻¹ = z_fn k ω / q_seq k ω by
        field_simp [hq_pos.ne']; ring]
      have hle : z_fn k ω ≤ z_fn k ω / q_seq k ω :=
        (le_div_iff₀ hq_pos).mpr (mul_le_of_le_one_right hz₀ hq_le1)
      dsimp only [z_fn] at hle ⊢; linarith

end Papers.arxiv_2501_11077
