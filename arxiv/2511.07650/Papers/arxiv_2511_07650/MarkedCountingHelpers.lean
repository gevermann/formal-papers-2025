module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07650.PointProcessQueue

import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2511_07650.EmpiricalSurvival
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Marked Counting Measure Subinterval, Independence, and Moment Helpers

Supporting infrastructure (`arXiv:2511.07650v2`) for
`Papers.«arxiv-2511.07650».CountingMartingale`:

- `indep_sup_sup_of_indep` and `indep_past_future_poisson_marks`: independence between past initial
  data, arrivals up to `u`, and the first `q` marks vs. future arrivals in `(u, v]` and marks
  `≥ q`.
- `exists_dyadic_level_measure_le_one`: uniform dyadic mesh bound for locally finite atomless
  measures.
- `restrict_Ioc_shift_jumpTimes`, `setIntegral_markedCountingMeasure_subinterval_sum`, and
  `setIntegral_markedCountingMeasure_subinterval`: jump-time reindexing on `(a, b]`.
- `measurable_measure_restrict`, `measurable_measure_real`, and `measurable_finsetRange_sum`:
  measurability helpers for restricted measures, real-valued evaluations, and random-range sums.
- `poisson_sq_add_const_moments` and `indep_sum_sq_bound`: Poisson quadratic-variation moment
  estimates.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_07650

section IndependenceHelpers

/-- If `(B₁ ⊔ B₂)` is independent of `(C₁ ⊔ C₂)`, `B₁` is independent of `B₂`, and `C₁` is
independent of `C₂`, then `(B₁ ⊔ C₁)` is independent of `(B₂ ⊔ C₂)`. -/
theorem indep_sup_sup_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] {B₁ B₂ C₁ C₂ : MeasurableSpace Ω}
    (hB₁ : B₁ ≤ mΩ) (hB₂ : B₂ ≤ mΩ) (hC₁ : C₁ ≤ mΩ) (hC₂ : C₂ ≤ mΩ)
    (hBC : Indep (B₁ ⊔ B₂) (C₁ ⊔ C₂) P) (hB : Indep B₁ B₂ P) (hC : Indep C₁ C₂ P) :
    Indep (B₁ ⊔ C₁) (B₂ ⊔ C₂) P := by
  let p₁ : Set (Set Ω) := {s | ∃ b c, MeasurableSet[B₁] b ∧ MeasurableSet[C₁] c ∧ b ∩ c = s}
  let p₂ : Set (Set Ω) := {s | ∃ b c, MeasurableSet[B₂] b ∧ MeasurableSet[C₂] c ∧ b ∩ c = s}
  have hp₁_pi : IsPiSystem p₁ := by
    rintro _ ⟨b₁, c₁, hb₁, hc₁, rfl⟩ _ ⟨b₂, c₂, hb₂, hc₂, rfl⟩ _
    exact ⟨b₁ ∩ b₂, c₁ ∩ c₂, hb₁.inter hb₂, hc₁.inter hc₂,
      by ext x; simp [and_left_comm, and_assoc]⟩
  have hp₂_pi : IsPiSystem p₂ := by
    rintro _ ⟨b₁, c₁, hb₁, hc₁, rfl⟩ _ ⟨b₂, c₂, hb₂, hc₂, rfl⟩ _
    exact ⟨b₁ ∩ b₂, c₁ ∩ c₂, hb₁.inter hb₂, hc₁.inter hc₂,
      by ext x; simp [and_left_comm, and_assoc]⟩
  have hgen₁ : B₁ ⊔ C₁ = MeasurableSpace.generateFrom p₁ := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom ⟨s, univ, hs, .univ, inter_univ s⟩
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom ⟨univ, s, .univ, hs, univ_inter s⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨b, c, hb, hc, rfl⟩
      exact ((le_sup_left : B₁ ≤ B₁ ⊔ C₁) b hb).inter ((le_sup_right : C₁ ≤ B₁ ⊔ C₁) c hc)
  have hgen₂ : B₂ ⊔ C₂ = MeasurableSpace.generateFrom p₂ := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom ⟨s, univ, hs, .univ, inter_univ s⟩
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom ⟨univ, s, .univ, hs, univ_inter s⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨b, c, hb, hc, rfl⟩
      exact ((le_sup_left : B₂ ≤ B₂ ⊔ C₂) b hb).inter ((le_sup_right : C₂ ≤ B₂ ⊔ C₂) c hc)
  refine IndepSets.indep (sup_le hB₁ hC₁) (sup_le hB₂ hC₂) hp₁_pi hp₂_pi hgen₁ hgen₂
    ((IndepSets_iff p₁ p₂ P).mpr ?_)
  rintro _ _ ⟨b₁, c₁, hb₁, hc₁, rfl⟩ ⟨b₂, c₂, hb₂, hc₂, rfl⟩
  have hBC_iff := (Indep_iff (B₁ ⊔ B₂) (C₁ ⊔ C₂) P).mp hBC
  have hB_iff := (Indep_iff B₁ B₂ P).mp hB
  have hC_iff := (Indep_iff C₁ C₂ P).mp hC
  have h1 : P (b₁ ∩ c₁) = P b₁ * P c₁ := hBC_iff b₁ c₁
    ((le_sup_left : B₁ ≤ B₁ ⊔ B₂) b₁ hb₁) ((le_sup_left : C₁ ≤ C₁ ⊔ C₂) c₁ hc₁)
  have h2 : P (b₂ ∩ c₂) = P b₂ * P c₂ := hBC_iff b₂ c₂
    ((le_sup_right : B₂ ≤ B₁ ⊔ B₂) b₂ hb₂) ((le_sup_right : C₂ ≤ C₁ ⊔ C₂) c₂ hc₂)
  have hb12 : P (b₁ ∩ b₂) = P b₁ * P b₂ := hB_iff b₁ b₂ hb₁ hb₂
  have hc12 : P (c₁ ∩ c₂) = P c₁ * P c₂ := hC_iff c₁ c₂ hc₁ hc₂
  have hbc : P ((b₁ ∩ b₂) ∩ (c₁ ∩ c₂)) = P (b₁ ∩ b₂) * P (c₁ ∩ c₂) :=
    hBC_iff (b₁ ∩ b₂) (c₁ ∩ c₂)
      (((le_sup_left : B₁ ≤ B₁ ⊔ B₂) b₁ hb₁).inter ((le_sup_right : B₂ ≤ B₁ ⊔ B₂) b₂ hb₂))
      (((le_sup_left : C₁ ≤ C₁ ⊔ C₂) c₁ hc₁).inter ((le_sup_right : C₂ ≤ C₁ ⊔ C₂) c₂ hc₂))
  calc P ((b₁ ∩ c₁) ∩ (b₂ ∩ c₂))
      = P ((b₁ ∩ b₂) ∩ (c₁ ∩ c₂)) := by congr 1; ext x; simp [and_left_comm, and_assoc]
    _ = P (b₁ ∩ b₂) * P (c₁ ∩ c₂) := hbc
    _ = (P b₁ * P b₂) * (P c₁ * P c₂) := by rw [hb12, hc12]
    _ = (P b₁ * P c₁) * (P b₂ * P c₂) := by ring
    _ = P (b₁ ∩ c₁) * P (b₂ ∩ c₂) := by rw [h1, h2]

/-- Independence between past initial data, arrivals in `S_past`, and the first `q` marks vs.
future arrivals in `S_fut` and marks `q + r` for disjoint sets `S_past, S_fut`. -/
theorem indep_past_future_poisson_marks {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {Init : Ω → α}
    (hInit : Measurable Init) {A : Ω → Measure ℝ} {Λ : Measure ℝ}
    (hA : TauCeti.Probability.IsPoissonRandomMeasure P A Λ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hInitA : IndepFun Init A P)
    (hInitA_V : IndepFun (fun ω ↦ (Init ω, A ω)) (fun ω i ↦ V i ω) P)
    {S_past S_fut : Set ℝ} (hSp : MeasurableSet S_past) (hSf : MeasurableSet S_fut)
    (hdisj : Disjoint S_past S_fut) (q : ℕ) :
    Indep
      ((MeasurableSpace.comap Init inferInstance ⊔
          MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_past) inferInstance) ⊔
        ⨆ i ∈ {i : ℕ | i < q}, MeasurableSpace.comap (V i) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_fut) inferInstance ⊔
        ⨆ i ∈ {i : ℕ | q ≤ i}, MeasurableSpace.comap (V i) inferInstance)
      P := by
  have hA_res (S : Set ℝ) (hS : MeasurableSet S) : Measurable fun ω ↦ (A ω).restrict S :=
    (hA.restrict hS).measurable
  have hmeas_res (S : Set ℝ) (hS : MeasurableSet S) :
      Measurable fun μ : Measure ℝ ↦ μ.restrict S :=
    Measure.measurable_of_measurable_coe _ fun t ht ↦ by
      simp_rw [Measure.restrict_apply ht]
      exact Measure.measurable_coe (ht.inter hS)
  have hB₁_le : MeasurableSpace.comap Init inferInstance ⊔
      MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_past) inferInstance ≤ mΩ :=
    sup_le hInit.comap_le (hA_res S_past hSp).comap_le
  have hB₂_le : MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_fut) inferInstance ≤ mΩ :=
    (hA_res S_fut hSf).comap_le
  have hC_le (i : ℕ) : MeasurableSpace.comap (V i) inferInstance ≤ mΩ := (hV_meas i).comap_le
  have hC₁_le : (⨆ i ∈ {i : ℕ | i < q}, MeasurableSpace.comap (V i) inferInstance) ≤ mΩ :=
    iSup₂_le fun i _ ↦ hC_le i
  have hC₂_le : (⨆ i ∈ {i : ℕ | q ≤ i}, MeasurableSpace.comap (V i) inferInstance) ≤ mΩ :=
    iSup₂_le fun i _ ↦ hC_le i
  have hBC : Indep
      ((MeasurableSpace.comap Init inferInstance ⊔
          MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_past) inferInstance) ⊔
        MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_fut) inferInstance)
      ((⨆ i ∈ {i : ℕ | i < q}, MeasurableSpace.comap (V i) inferInstance) ⊔
        ⨆ i ∈ {i : ℕ | q ≤ i}, MeasurableSpace.comap (V i) inferInstance)
      P := by
    have hIA_V : Indep (MeasurableSpace.comap (fun ω ↦ (Init ω, A ω)) inferInstance)
        (MeasurableSpace.comap (fun ω i ↦ V i ω) inferInstance) P := hInitA_V
    have hB_sub : (MeasurableSpace.comap Init inferInstance ⊔
          MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_past) inferInstance) ⊔
        MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_fut) inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ (Init ω, A ω)) inferInstance := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [show Init = Prod.fst ∘ (fun ω ↦ (Init ω, A ω)) from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_fst.comap_le)
      · have hcomp : (fun ω ↦ (A ω).restrict S_past) =
            ((fun μ : Measure ℝ ↦ μ.restrict S_past) ∘ Prod.snd) ∘
              (fun ω ↦ (Init ω, A ω)) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (((hmeas_res S_past hSp).comp measurable_snd).comap_le)
      · have hcomp : (fun ω ↦ (A ω).restrict S_fut) =
            ((fun μ : Measure ℝ ↦ μ.restrict S_fut) ∘ Prod.snd) ∘
              (fun ω ↦ (Init ω, A ω)) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (((hmeas_res S_fut hSf).comp measurable_snd).comap_le)
    have hC_sub : (⨆ i ∈ {i : ℕ | i < q}, MeasurableSpace.comap (V i) inferInstance) ⊔
        ⨆ i ∈ {i : ℕ | q ≤ i}, MeasurableSpace.comap (V i) inferInstance ≤
        MeasurableSpace.comap (fun ω i ↦ V i ω) inferInstance := by
      refine sup_le (iSup₂_le fun i _ ↦ ?_) (iSup₂_le fun i _ ↦ ?_) <;>
        · rw [show V i = (fun f : ℕ → ℝ ↦ f i) ∘ (fun ω i ↦ V i ω) from rfl,
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono ((measurable_pi_apply i).comap_le)
    exact indep_of_indep_of_le hIA_V hB_sub hC_sub
  have hB : Indep
      (MeasurableSpace.comap Init inferInstance ⊔
        MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_past) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_fut) inferInstance)
      P := by
    have hA_indep : Indep
        (MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_past) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_fut) inferInstance) P :=
      hA.indepFun_restrict hSp hSf hdisj
    have hInit_indep_A : Indep (MeasurableSpace.comap Init inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_past) inferInstance ⊔
          MeasurableSpace.comap (fun ω ↦ (A ω).restrict S_fut) inferInstance) P := by
      refine indep_of_indep_of_le hInitA le_rfl (sup_le ?_ ?_)
      · rw [show (fun ω ↦ (A ω).restrict S_past) =
            (fun μ : Measure ℝ ↦ μ.restrict S_past) ∘ A from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (hmeas_res S_past hSp).comap_le
      · rw [show (fun ω ↦ (A ω).restrict S_fut) =
            (fun μ : Measure ℝ ↦ μ.restrict S_fut) ∘ A from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (hmeas_res S_fut hSf).comap_le
    simpa only [bot_sup_eq] using indep_sup_sup_of_indep hInit.comap_le bot_le
      (hA_res S_past hSp).comap_le (hA_res S_fut hSf).comap_le
      (by simpa only [sup_bot_eq] using hInit_indep_A) (indep_bot_right _) hA_indep
  have hC : Indep
      (⨆ i ∈ {i : ℕ | i < q}, MeasurableSpace.comap (V i) inferInstance)
      (⨆ i ∈ {i : ℕ | q ≤ i}, MeasurableSpace.comap (V i) inferInstance)
      P := by
    have hdisj_idx : Disjoint {i : ℕ | i < q} {i : ℕ | q ≤ i} :=
      disjoint_left.mpr fun i (h1 : i < q) (h2 : q ≤ i) ↦ (not_le_of_gt h1) h2
    exact indep_iSup_of_disjoint hC_le hV_indep hdisj_idx
  exact indep_sup_sup_of_indep hB₁_le hB₂_le hC₁_le hC₂_le hBC hB hC

end IndependenceHelpers

section DyadicSubintervalHelpers

/-- For a locally finite atomless measure `Λ` on `(0, t]`, sufficiently fine dyadic subintervals all
have measure at most `1`. -/
theorem exists_dyadic_level_measure_le_one {Λ : Measure ℝ} [NullSingletonClass Λ]
    {t : ℝ} (ht : 0 ≤ t) (hΛt : Λ (Ioc 0 t) < ∞) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ k : ℕ, k < 2 ^ m →
      Λ.real (Ioc ((k : ℝ) * t / (2 : ℝ) ^ m) (((k : ℝ) + 1) * t / (2 : ℝ) ^ m)) ≤ 1 := by
  let μt : Measure ℝ := Λ.restrict (Ioc 0 t)
  have : IsFiniteMeasure μt := ⟨by simp [μt, hΛt]⟩
  have : NullSingletonClass μt := ⟨fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x)⟩
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨0, fun m _ k _ ↦ ?_⟩
    simp [Ioc_eq_empty]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    by_cases hc0 : μt univ = 0
    · refine ⟨0, fun m _ k hk ↦ ?_⟩
      have hsub :
          Ioc ((k : ℝ) * t / (2 : ℝ) ^ m) (((k : ℝ) + 1) * t / (2 : ℝ) ^ m) ⊆ Ioc 0 t := by
        refine Ioc_subset_Ioc (div_nonneg (mul_nonneg (Nat.cast_nonneg k) ht) (by positivity)) ?_
        rw [div_le_iff₀ (by positivity)]
        have hk_nat : k + 1 ≤ 2 ^ m := Nat.succ_le_of_lt hk
        have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk_nat
        exact (mul_le_mul_of_nonneg_right hk1 ht).trans_eq (mul_comm _ _)
      have h0 : Λ (Ioc ((k : ℝ) * t / (2 : ℝ) ^ m) (((k : ℝ) + 1) * t / (2 : ℝ) ^ m)) = 0 :=
        measure_mono_null hsub (by simpa [μt] using hc0)
      simp [measureReal_def, h0]
    · let c := μt univ
      let Q : Measure ℝ := c⁻¹ • μt
      have hc_ne_top : c ≠ ∞ := measure_ne_top μt univ
      have : IsProbabilityMeasure Q := ⟨by
        simp only [Q, smul_apply, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hc0 hc_ne_top⟩
      have : NullSingletonClass Q := ⟨fun x ↦ by simp [Q, measure_singleton x]⟩
      have hcont : ContinuousOn (cdf Q) (Icc 0 t) :=
        (Measure.continuous_cdf_of_noAtoms Q).continuousOn
      have hunif : UniformContinuousOn (cdf Q) (Icc 0 t) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hcont
      have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_ne_top
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (1 / c.toReal)
        (div_pos one_pos hc_pos)
      obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos ht_pos)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨m₀, fun m hm k hk ↦ ?_⟩
      let a : ℝ := (k : ℝ) * t / (2 : ℝ) ^ m
      let b : ℝ := ((k : ℝ) + 1) * t / (2 : ℝ) ^ m
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hk_nat : k + 1 ≤ 2 ^ m := Nat.succ_le_of_lt hk
      have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk_nat
      have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (Nat.cast_nonneg k) ht) h2m_pos.le
      have hbt : b ≤ t := by
        dsimp only [b]
        rw [div_le_iff₀ h2m_pos]
        exact (mul_le_mul_of_nonneg_right hk1 ht).trans_eq (mul_comm _ _)
      have hab : a ≤ b := by
        dsimp only [a, b]
        gcongr
        linarith
      have hdist : dist b a < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
        have hsub : b - a = t * (1 / 2 : ℝ) ^ m := by
          dsimp only [a, b]
          rw [one_div, inv_pow]
          ring
        have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m₀ :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hm
        rw [hsub]
        calc t * (1 / 2 : ℝ) ^ m ≤ t * (1 / 2 : ℝ) ^ m₀ := mul_le_mul_of_nonneg_left hpow ht
          _ < δ := (lt_div_iff₀' ht_pos).mp hm₀
      have hcdf_le : cdf Q b - cdf Q a ≤ 1 / c.toReal := by
        have hd := hδ b ⟨ha0.trans hab, hbt⟩ a ⟨ha0, hab.trans hbt⟩ hdist
        rw [Real.dist_eq] at hd
        exact (le_abs_self _).trans hd.le
      have hQ_sub : Q.real (Ioc a b) = cdf Q b - cdf Q a :=
        Measure.measureReal_Ioc_eq_cdf_sub Q hab
      have hQ_eq : Q.real (Ioc a b) = c.toReal⁻¹ * Λ.real (Ioc a b) := by
        have hsub : Ioc a b ⊆ Ioc 0 t := Ioc_subset_Ioc ha0 hbt
        have hμ_eq : μt (Ioc a b) = Λ (Ioc a b) := by
          dsimp only [μt]
          rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub]
        dsimp only [Q]
        rw [measureReal_def, measureReal_def, smul_apply, smul_eq_mul, hμ_eq,
          ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [hQ_eq] at hQ_sub
      have hmul := mul_le_mul_of_nonneg_left (hQ_sub ▸ hcdf_le) hc_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_div_cancel₀ _ hc_pos.ne'] at hmul

/-- Reindexing of jump times for `μ.restrict (Ioc a b)`: the `r`-th jump in `(a, b]` is
`countingJumpTime μ (q + r)` where `q = ⌊μ.real (Ioc 0 a)⌋₊`. -/
theorem restrict_Ioc_shift_jumpTimes {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let q := ⌊μ.real (Ioc 0 a)⌋₊
    let I := Ioc a b
    (∀ r : ℕ, r < ⌊μ.real I⌋₊ → countingJumpTime (μ.restrict I) r = countingJumpTime μ (q + r)) ∧
      (∀ i : ℕ, (countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ∈ I) ↔
        q ≤ i ∧ i < q + ⌊μ.real I⌋₊) := by
  intro q I
  obtain ⟨ma, hma, hmar⟩ := orderly_count_nat hint hfin ha
  have hq : q = ma := by dsimp [q]; rw [hmar, Nat.floor_natCast]
  obtain ⟨mb, hmb, hmbr⟩ := orderly_count_nat hint hfin (ha.trans hab)
  have hI_lt : μ I < ∞ := (measure_mono (Ioc_subset_Ioc_left ha)).trans_lt (hfin b (ha.trans hab))
  have hI_nat : ∃ mI : ℕ, μ I = mI ∧ μ.real I = mI := by
    have hsplit : Ioc 0 b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha hab).symm
    have hdisj : Disjoint (Ioc 0 a) (Ioc a b) := Ioc_disjoint_Ioc_of_le le_rfl
    have hadd : μ (Ioc 0 b) = μ (Ioc 0 a) + μ I := by
      rw [hsplit, measure_union hdisj measurableSet_Ioc]
    rw [hmb, hma] at hadd
    obtain ⟨mI, hmI⟩ : ∃ mI : ℕ, μ I = mI := by
      have hm_le : ma ≤ mb := by
        have h1 : (ma : ℝ≥0∞) ≤ mb := hma ▸ hmb ▸ measure_mono (Ioc_subset_Ioc_right hab)
        exact_mod_cast h1
      refine ⟨mb - ma, ?_⟩
      have hreal : (mb : ℝ) = (ma : ℝ) + (μ I).toReal := by
        have := congrArg ENNReal.toReal hadd
        simpa [ENNReal.toReal_add (by simp : (ma : ℝ≥0∞) ≠ ∞) hI_lt.ne] using this
      have hIr : (μ I).toReal = ((mb - ma : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm_le]
        linarith
      rw [← ENNReal.ofReal_toReal hI_lt.ne, hIr, ENNReal.ofReal_natCast]
    exact ⟨mI, hmI, by simp [measureReal_def, hmI]⟩
  obtain ⟨mI, hmI, hmIr⟩ := hI_nat
  have hmI_floor : ⌊μ.real I⌋₊ = mI := by rw [hmIr, Nat.floor_natCast]
  have hmb_eq : mb = q + mI := by
    have hadd : μ (Ioc 0 b) = μ (Ioc 0 a) + μ I := by
      rw [← Ioc_union_Ioc_eq_Ioc ha hab, measure_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc]
    rw [hmb, hma, hmI, ← hq] at hadd
    exact_mod_cast hadd
  have hres_fin : ∀ T ≥ 0, (μ.restrict I) (Ioc 0 T) < ∞ := fun T _ ↦ by
    rw [Measure.restrict_apply measurableSet_Ioc]
    exact (measure_mono inter_subset_right).trans_lt hI_lt
  have hjump_eq (r : ℕ) (hr : r < ⌊μ.real I⌋₊) :
      countingJumpTime (μ.restrict I) r = countingJumpTime μ (q + r) := by
    rw [hmI_floor] at hr
    have hr_le : countingJumpTime (μ.restrict I) r ≤ ENNReal.ofReal b := by
      rw [countingJumpTime_le_ofReal_iff hres_fin r (ha.trans hab),
        Measure.restrict_apply measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_left ha), hmI]
      exact_mod_cast hr
    have hqr_le : countingJumpTime μ (q + r) ≤ ENNReal.ofReal b := by
      rw [countingJumpTime_le_ofReal_iff hfin (q + r) (ha.trans hab), hmb, hmb_eq]
      exact_mod_cast Nat.add_lt_add_left hr q
    have hne1 : countingJumpTime (μ.restrict I) r ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr_le
    have hne2 : countingJumpTime μ (q + r) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hqr_le
    refine le_antisymm ?_ ?_
    · have ht2_pos : 0 ≤ (countingJumpTime μ (q + r)).toReal := ENNReal.toReal_nonneg
      have h1 : countingJumpTime μ (q + r) ≤ ENNReal.ofReal (countingJumpTime μ (q + r)).toReal :=
        (ENNReal.ofReal_toReal hne2).ge
      have hgt_a : a < (countingJumpTime μ (q + r)).toReal := by
        by_contra hle
        push Not at hle
        have ha_le : countingJumpTime μ (q + r) ≤ ENNReal.ofReal a := by
          rw [← ENNReal.ofReal_toReal hne2]
          exact ENNReal.ofReal_le_ofReal hle
        rw [countingJumpTime_le_ofReal_iff hfin (q + r) ha, hma, ← hq] at ha_le
        have hlt : q + r + 1 ≤ q := by exact_mod_cast ha_le
        omega
      have ht2_le_b : (countingJumpTime μ (q + r)).toReal ≤ b := by
        simpa [ENNReal.toReal_ofReal (ha.trans hab)] using
          (ENNReal.toReal_le_toReal hne2 ENNReal.ofReal_ne_top).mpr hqr_le
      have hcnt1 : ((q + r : ℕ) + 1 : ℝ≥0∞) ≤
          μ (Ioc 0 (countingJumpTime μ (q + r)).toReal) :=
        (countingJumpTime_le_ofReal_iff hfin (q + r) ht2_pos).mp h1
      have hsplit : Ioc 0 (countingJumpTime μ (q + r)).toReal =
          Ioc 0 a ∪ Ioc a (countingJumpTime μ (q + r)).toReal :=
        (Ioc_union_Ioc_eq_Ioc ha hgt_a.le).symm
      rw [hsplit, measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        hma, ← hq] at hcnt1
      have hcnt2 : (r + 1 : ℝ≥0∞) ≤
          (μ.restrict I) (Ioc 0 (countingJumpTime μ (q + r)).toReal) := by
        rw [Measure.restrict_apply measurableSet_Ioc]
        have hinter : Ioc 0 (countingJumpTime μ (q + r)).toReal ∩ I =
            Ioc a (countingJumpTime μ (q + r)).toReal := by
          ext x
          simp only [mem_inter_iff, mem_Ioc, I]
          exact ⟨fun ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩ ↦ ⟨hx2, hx1⟩,
            fun ⟨hx1, hx2⟩ ↦ ⟨⟨ha.trans_lt hx1, hx2⟩, ⟨hx1, hx2.trans ht2_le_b⟩⟩⟩
        rw [hinter]
        have h1' : ((q + (r + 1) : ℕ) : ℝ≥0∞) ≤ (q : ℝ≥0∞) + μ (Ioc a _) :=
          calc ((q + (r + 1) : ℕ) : ℝ≥0∞) = ((q + r : ℕ) : ℝ≥0∞) + 1 := by push_cast; ring
            _ ≤ (q : ℝ≥0∞) + μ (Ioc a _) := hcnt1
        have hlt_top : μ (Ioc a (countingJumpTime μ (q + r)).toReal) ≠ ∞ :=
          ((measure_mono (Ioc_subset_Ioc_right ht2_le_b)).trans_lt hI_lt).ne
        have hreal := (ENNReal.toReal_le_toReal (by simp)
          (ENNReal.add_ne_top.mpr ⟨by simp, hlt_top⟩)).mpr h1'
        rw [ENNReal.toReal_add (by simp) hlt_top, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast] at hreal
        have hr_le' : (r + 1 : ℝ) ≤ (μ (Ioc a (countingJumpTime μ (q + r)).toReal)).toReal := by
          push_cast at hreal
          linarith
        exact (ENNReal.toReal_le_toReal (by simp) hlt_top).mp
          (by simpa [ENNReal.toReal_add] using hr_le')
      rw [← ENNReal.ofReal_toReal hne2]
      exact (countingJumpTime_le_ofReal_iff hres_fin r ht2_pos).mpr hcnt2
    · have ht1_pos : 0 ≤ (countingJumpTime (μ.restrict I) r).toReal := ENNReal.toReal_nonneg
      have h1 : countingJumpTime (μ.restrict I) r ≤
          ENNReal.ofReal (countingJumpTime (μ.restrict I) r).toReal :=
        (ENNReal.ofReal_toReal hne1).ge
      have hcnt1 : (r + 1 : ℝ≥0∞) ≤
          (μ.restrict I) (Ioc 0 (countingJumpTime (μ.restrict I) r).toReal) :=
        (countingJumpTime_le_ofReal_iff hres_fin r ht1_pos).mp h1
      have hgt_a : a < (countingJumpTime (μ.restrict I) r).toReal := by
        by_contra hle
        push Not at hle
        have hempty : Ioc 0 (countingJumpTime (μ.restrict I) r).toReal ∩ I = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and, I]
          intro h1' h2'
          linarith
        rw [Measure.restrict_apply measurableSet_Ioc, hempty, measure_empty] at hcnt1
        simp at hcnt1
      have ht1_le_b : (countingJumpTime (μ.restrict I) r).toReal ≤ b := by
        simpa [ENNReal.toReal_ofReal (ha.trans hab)] using
          (ENNReal.toReal_le_toReal hne1 ENNReal.ofReal_ne_top).mpr hr_le
      have hinter : Ioc 0 (countingJumpTime (μ.restrict I) r).toReal ∩ I =
          Ioc a (countingJumpTime (μ.restrict I) r).toReal := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, I]
        exact ⟨fun ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩ ↦ ⟨hx2, hx1⟩,
          fun ⟨hx1, hx2⟩ ↦ ⟨⟨ha.trans_lt hx1, hx2⟩, ⟨hx1, hx2.trans ht1_le_b⟩⟩⟩
      rw [Measure.restrict_apply measurableSet_Ioc, hinter] at hcnt1
      have hsplit : Ioc 0 (countingJumpTime (μ.restrict I) r).toReal =
          Ioc 0 a ∪ Ioc a (countingJumpTime (μ.restrict I) r).toReal :=
        (Ioc_union_Ioc_eq_Ioc ha hgt_a.le).symm
      have hcnt2 : ((q + r : ℕ) + 1 : ℝ≥0∞) ≤
          μ (Ioc 0 (countingJumpTime (μ.restrict I) r).toReal) := by
        rw [hsplit, measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hma, ← hq]
        calc ((q + r : ℕ) + 1 : ℝ≥0∞) = (q : ℝ≥0∞) + (r + 1 : ℝ≥0∞) := by push_cast; ring
          _ ≤ (q : ℝ≥0∞) + μ (Ioc a (countingJumpTime (μ.restrict I) r).toReal) := by gcongr
      rw [← ENNReal.ofReal_toReal hne1]
      exact (countingJumpTime_le_ofReal_iff hfin (q + r) ht1_pos).mpr hcnt2
  refine ⟨hjump_eq, fun i ↦ ?_⟩
  rw [hmI_floor]
  constructor
  · rintro ⟨hi, hia, hib⟩
    have hle_b : countingJumpTime μ i ≤ ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_toReal hi]
      exact ENNReal.ofReal_le_ofReal hib
    rw [countingJumpTime_le_ofReal_iff hfin i (ha.trans hab), hmb, hmb_eq] at hle_b
    have hnot_le_a : ¬ countingJumpTime μ i ≤ ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_toReal hi, ENNReal.ofReal_le_ofReal_iff ha]
      exact hia.not_ge
    rw [countingJumpTime_le_ofReal_iff hfin i ha, hma, ← hq] at hnot_le_a
    have h1 : i + 1 ≤ q + mI := by exact_mod_cast hle_b
    have h2 : ¬ i + 1 ≤ q := by exact_mod_cast hnot_le_a
    omega
  · rintro ⟨hqi, hi_lt⟩
    have hle_b : countingJumpTime μ i ≤ ENNReal.ofReal b := by
      rw [countingJumpTime_le_ofReal_iff hfin i (ha.trans hab), hmb, hmb_eq]
      exact_mod_cast hi_lt
    have hi : countingJumpTime μ i ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_b
    have hnot_le_a : ¬ countingJumpTime μ i ≤ ENNReal.ofReal a := by
      rw [countingJumpTime_le_ofReal_iff hfin i ha, hma, ← hq]
      have : ¬ (i + 1 ≤ q) := by omega
      exact_mod_cast this
    rw [← ENNReal.ofReal_toReal hi, ENNReal.ofReal_le_ofReal_iff ha] at hnot_le_a
    have hib : (countingJumpTime μ i).toReal ≤ b := by
      simpa [ENNReal.toReal_ofReal (ha.trans hab)] using
        (ENNReal.toReal_le_toReal hi ENNReal.ofReal_ne_top).mpr hle_b
    exact ⟨hi, lt_of_not_ge hnot_le_a, hib⟩

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has, ih]

/-- Subinterval finite-sum formula for `markedCountingMeasure A V ω` on `Ioc a b ×ˢ univ`. -/
theorem setIntegral_markedCountingMeasure_subinterval_sum {Ω : Type*}
    {A : Ω → Measure ℝ} {V : ℕ → Ω → ℝ} {ω : Ω}
    (hint : ((A ω).restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, A ω (Ioc 0 T) < ∞)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (φ : ℝ × ℝ → ℝ) :
    ∫ p in Ioc a b ×ˢ univ, φ p ∂(markedCountingMeasure A V ω) =
      ∑ r ∈ Finset.range ⌊(A ω).real (Ioc a b)⌋₊,
        φ ((countingJumpTime (A ω) (⌊(A ω).real (Ioc 0 a)⌋₊ + r)).toReal,
          V (⌊(A ω).real (Ioc 0 a)⌋₊ + r) ω) := by
  let q := ⌊(A ω).real (Ioc 0 a)⌋₊
  let I := Ioc a b
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin ha hab
  let Mω : Measure (ℝ × ℝ) := (markedCountingMeasure A V ω).restrict (I ×ˢ univ)
  have hMω : Mω = ∑ r ∈ Finset.range ⌊(A ω).real I⌋₊,
      Measure.dirac ((countingJumpTime (A ω) (q + r)).toReal, V (q + r) ω) := by
    ext s hs
    dsimp only [Mω]
    rw [Measure.restrict_apply hs, markedCountingMeasure_def,
      Measure.sum_apply _ (hs.inter (measurableSet_Ioc.prod MeasurableSet.univ)),
      finset_sum_measure_apply]
    have hsupp : ∀ i, i ∉ Finset.Ico q (q + ⌊(A ω).real I⌋₊) →
        (if countingJumpTime (A ω) i ≠ ∞ then
          Measure.dirac ((countingJumpTime (A ω) i).toReal, V i ω) else 0)
          (s ∩ (I ×ˢ univ)) = 0 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      split_ifs with hfi
      · rw [Measure.dirac_apply' _ (hs.inter (measurableSet_Ioc.prod MeasurableSet.univ)),
          indicator_of_notMem]
        rintro ⟨_, hmem⟩
        exact hi ((hshift.2 i).mp ⟨hfi, hmem.1⟩)
      · simp
    rw [tsum_eq_sum (s := Finset.Ico q (q + ⌊(A ω).real I⌋₊)) hsupp]
    have hbij : ∑ i ∈ Finset.Ico q (q + ⌊(A ω).real I⌋₊),
        (if countingJumpTime (A ω) i ≠ ∞ then
          Measure.dirac ((countingJumpTime (A ω) i).toReal, V i ω) else 0)
          (s ∩ (I ×ˢ univ)) =
        ∑ r ∈ Finset.range ⌊(A ω).real I⌋₊,
          Measure.dirac ((countingJumpTime (A ω) (q + r)).toReal, V (q + r) ω) s := by
      have hIco_eq : Finset.Ico q (q + ⌊(A ω).real I⌋₊) =
          (Finset.range ⌊(A ω).real I⌋₊).image (fun r ↦ q + r) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i - q, by omega, by omega⟩,
          fun ⟨r, hr, hreq⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hIco_eq, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hmem := (hshift.2 (q + r)).mpr ⟨Nat.le_add_right q r,
        Nat.add_lt_add_left (Finset.mem_range.mp hr) q⟩
      split_ifs with hc
      · rw [Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.inter (measurableSet_Ioc.prod MeasurableSet.univ))]
        by_cases hms : ((countingJumpTime (A ω) (q + r)).toReal, V (q + r) ω) ∈ s
        · simp [hms, hmem.2]
        · simp [hms]
      · exact False.elim (hc hmem.1)
    exact hbij
  change ∫ p, φ p ∂Mω = _
  rw [hMω, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_dirac]
  · intro r _
    exact integrable_dirac (by simp)

/-- Restriction equivalence on `Ioc a b ×ˢ univ` for `markedCountingMeasure` when restricting `A`
to `Ioc a b` and shifting marks by `⌊(A ω).real (Ioc 0 a)⌋₊`. -/
theorem setIntegral_markedCountingMeasure_subinterval {Ω : Type*}
    {A : Ω → Measure ℝ} {V : ℕ → Ω → ℝ} {ω : Ω}
    (hint : ((A ω).restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, A ω (Ioc 0 T) < ∞)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (φ : ℝ × ℝ → ℝ) :
    ∫ p in Ioc a b ×ˢ univ, φ p ∂(markedCountingMeasure A V ω) =
      ∫ p in Ioc a b ×ˢ univ, φ p ∂(markedCountingMeasure (fun ω' ↦ (A ω').restrict (Ioc a b))
        (fun r ω' ↦ V (⌊(A ω).real (Ioc 0 a)⌋₊ + r) ω') ω) := by
  let q := ⌊(A ω).real (Ioc 0 a)⌋₊
  let I := Ioc a b
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin ha hab
  have hI_fin : A ω I < ∞ :=
    (measure_mono (Ioc_subset_Ioc_left ha)).trans_lt (hfin b (ha.trans hab))
  have hI_int : (((A ω).restrict I).restrict (Ioi 0)).IsIntegerValued := by
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm,
      ← Measure.restrict_restrict measurableSet_Ioc]
    exact hint.restrict
  have hI_finAll : ∀ T ≥ 0, (A ω).restrict I (Ioc 0 T) < ∞ := fun T _ ↦ by
    rw [Measure.restrict_apply measurableSet_Ioc]
    exact (measure_mono inter_subset_right).trans_lt hI_fin
  have hsub_eq : ((A ω).restrict I).real (Ioc 0 b) = (A ω).real I := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left ha), measureReal_def]
  have hLHS := setIntegral_markedCountingMeasure_subinterval_sum (A := A) (V := V)
    hint hfin ha hab φ
  have hRHS : ∫ p in I ×ˢ univ, φ p ∂(markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
      (fun r ω' ↦ V (q + r) ω') ω) =
      ∑ r ∈ Finset.range ⌊(A ω).real I⌋₊,
        φ ((countingJumpTime ((A ω).restrict I) r).toReal, V (q + r) ω) := by
    have hres_supp : (markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
        (fun r ω' ↦ V (q + r) ω') ω).restrict (I ×ˢ univ) =
        (markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
          (fun r ω' ↦ V (q + r) ω') ω).restrict (Ioc 0 b ×ˢ univ) := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      have hzero : markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
          (fun r ω' ↦ V (q + r) ω') ω ((Ioc 0 b \ I) ×ˢ univ) = 0 := by
        rw [markedCountingMeasure_def, Measure.sum_apply _
          ((measurableSet_Ioc.diff measurableSet_Ioc).prod MeasurableSet.univ),
          tsum_eq_zero_iff]
        intro r
        split_ifs with hr
        · rw [Measure.dirac_apply' _
            ((measurableSet_Ioc.diff measurableSet_Ioc).prod MeasurableSet.univ),
            indicator_of_notMem]
          rintro ⟨⟨⟨h0, hxb⟩, hnotI⟩, _⟩
          have hmem : (countingJumpTime ((A ω).restrict I) r).toReal ∈ I := by
            by_contra hnot
            have hnot_le_a : ¬ countingJumpTime ((A ω).restrict I) r ≤ ENNReal.ofReal a := by
              have ha_empty : ((A ω).restrict I) (Ioc 0 a) = 0 := by
                rw [Measure.restrict_apply measurableSet_Ioc]
                have he : Ioc 0 a ∩ I = ∅ := by
                  ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false,
                    not_and, I]; intro _ hx; linarith
                rw [he, measure_empty]
              rw [countingJumpTime_le_ofReal_iff hI_finAll r ha, ha_empty]
              simp
            rw [← ENNReal.ofReal_toReal hr, ENNReal.ofReal_le_ofReal_iff ha] at hnot_le_a
            exact hnot ⟨lt_of_not_ge hnot_le_a, hxb⟩
          exact hnotI hmem
        · simp
      have hsub1 : (s ∩ (Ioc 0 b ×ˢ univ)) \ (s ∩ (I ×ˢ univ)) ⊆ (Ioc 0 b \ I) ×ˢ univ := by
        rintro ⟨x, y⟩ ⟨⟨hs', h1⟩, hnot⟩
        exact ⟨⟨h1.1, fun hxI ↦ hnot ⟨hs', hxI, h1.2⟩⟩, mem_univ y⟩
      have hle1 : markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
          (fun r ω' ↦ V (q + r) ω') ω (s ∩ (Ioc 0 b ×ˢ univ)) ≤
          markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
            (fun r ω' ↦ V (q + r) ω') ω (s ∩ (I ×ˢ univ)) := by
        calc _ ≤ markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
              (fun r ω' ↦ V (q + r) ω') ω ((s ∩ (I ×ˢ univ)) ∪ ((Ioc 0 b \ I) ×ˢ univ)) :=
              measure_mono fun x hx ↦ by
                by_cases hx2 : x ∈ s ∩ (I ×ˢ univ)
                · exact Or.inl hx2
                · exact Or.inr (hsub1 ⟨hx, hx2⟩)
          _ ≤ _ + _ := measure_union_le _ _
          _ = _ := by rw [hzero, add_zero]
      have hle2 : markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
          (fun r ω' ↦ V (q + r) ω') ω (s ∩ (I ×ˢ univ)) ≤
          markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
            (fun r ω' ↦ V (q + r) ω') ω (s ∩ (Ioc 0 b ×ˢ univ)) :=
        measure_mono (inter_subset_inter_right s (prod_mono (Ioc_subset_Ioc_left ha) Subset.rfl))
      exact le_antisymm hle2 hle1
    change ∫ p, φ p ∂((markedCountingMeasure (fun ω' ↦ (A ω').restrict I)
      (fun r ω' ↦ V (q + r) ω') ω).restrict (I ×ˢ univ)) = _
    rw [hres_supp]
    rw [setIntegral_markedCountingMeasure_Ioc (A := fun ω' ↦ (A ω').restrict I)
      (V := fun r ω' ↦ V (q + r) ω') hI_int hI_finAll (ha.trans hab) φ, hsub_eq]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [hshift.1 r (Finset.mem_range.mp hr)]

/-- Measurability of `μ ↦ μ.restrict S` for a measurable set `S`. -/
theorem measurable_measure_restrict {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable fun μ : Measure α ↦ μ.restrict S :=
  Measure.measurable_of_measurable_coe _ fun t ht ↦ by
    simp_rw [Measure.restrict_apply ht]
    exact Measure.measurable_coe (ht.inter hS)

/-- Measurability of `μ ↦ μ.real S` for a measurable set `S`. -/
theorem measurable_measure_real {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable fun μ : Measure α ↦ μ.real S :=
  ENNReal.measurable_toReal.comp (Measure.measurable_coe hS)

end DyadicSubintervalHelpers

section MomentHelpers

/-- Measurability of a random-range finite sum `x ↦ ∑ i ∈ Finset.range (K x), f i x`. -/
theorem measurable_finsetRange_sum {α : Type*} [MeasurableSpace α]
    (K : α → ℕ) (hK : Measurable K) (f : ℕ → α → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x ↦ ∑ i ∈ Finset.range (K x), f i x := by
  intro s hs
  have heq : (fun x ↦ ∑ i ∈ Finset.range (K x), f i x) ⁻¹' s =
      ⋃ n : ℕ, {x | K x = n} ∩ {x | (∑ i ∈ Finset.range n, f i x) ∈ s} := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (hK (measurableSet_singleton n)).inter
    ((Finset.measurable_sum (Finset.range n) fun i _ ↦ hf i) hs)

/-- Exact first and second moment bounds for `2 * K^2 + 2 * r^2` when `K ~ Po(r)` and `r ≤ 1`. -/
theorem poisson_sq_add_const_moments (r : ℝ≥0) (hr1 : (r : ℝ) ≤ 1) :
    Integrable (fun x : ℝ ↦ (2 * x ^ 2 + 2 * (r : ℝ) ^ 2) ^ 2) Po(ℝ, r) ∧
      Integrable (fun x : ℝ ↦ 2 * x ^ 2 + 2 * (r : ℝ) ^ 2) Po(ℝ, r) ∧
      ∫ x : ℝ, (2 * x ^ 2 + 2 * (r : ℝ) ^ 2) ∂Po(ℝ, r) ≤ 6 * (r : ℝ) ∧
      ∫ x : ℝ, (2 * x ^ 2 + 2 * (r : ℝ) ^ 2) ^ 2 ∂Po(ℝ, r) ≤ 80 * (r : ℝ) := by
  have hint (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) Po(ℝ, r) := by
    have h_nat : Integrable (fun m : ℕ ↦ (m : ℝ) ^ k) (poissonMeasure r) := by
      simpa [Real.rpow_natCast] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (by positivity : (0 : ℝ) ≤ k)
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr h_nat
  have hint2 : Integrable (fun x : ℝ ↦ 2 * x ^ 2 + 2 * (r : ℝ) ^ 2) Po(ℝ, r) :=
    ((hint 2).const_mul 2).add (integrable_const _)
  have hint4_12 : Integrable (fun x : ℝ ↦ 4 * x ^ 4 + 8 * (r : ℝ) ^ 2 * x ^ 2) Po(ℝ, r) :=
    ((hint 4).const_mul 4).add ((hint 2).const_mul (8 * (r : ℝ) ^ 2))
  have hint4 : Integrable (fun x : ℝ ↦ (2 * x ^ 2 + 2 * (r : ℝ) ^ 2) ^ 2) Po(ℝ, r) := by
    have hexp : (fun x : ℝ ↦ (2 * x ^ 2 + 2 * (r : ℝ) ^ 2) ^ 2) =
        fun x ↦ (4 * x ^ 4 + 8 * (r : ℝ) ^ 2 * x ^ 2) + 4 * (r : ℝ) ^ 4 := by
      ext x; ring
    rw [hexp]
    exact hint4_12.add (integrable_const _)
  refine ⟨hint4, hint2, ?_, ?_⟩
  · rw [integral_add ((hint 2).const_mul 2) (integrable_const _), integral_const_mul,
      TauCeti.Probability.integral_sq_map_cast_poissonMeasure, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    nlinarith [NNReal.coe_nonneg r]
  · have hexp : (fun x : ℝ ↦ (2 * x ^ 2 + 2 * (r : ℝ) ^ 2) ^ 2) =
        fun x ↦ (4 * x ^ 4 + 8 * (r : ℝ) ^ 2 * x ^ 2) + 4 * (r : ℝ) ^ 4 := by
      ext x; ring
    rw [hexp, integral_add hint4_12 (integrable_const _),
      integral_add ((hint 4).const_mul 4) ((hint 2).const_mul _), integral_const_mul,
      integral_const_mul, integral_pow_four_map_cast_poissonMeasure,
      TauCeti.Probability.integral_sq_map_cast_poissonMeasure, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    have hr0 : (0 : ℝ) ≤ r := NNReal.coe_nonneg r
    have hr2 : (r : ℝ) ^ 2 ≤ r := by nlinarith
    have hr3 : (r : ℝ) ^ 3 ≤ r := by nlinarith
    have hr4 : (r : ℝ) ^ 4 ≤ r := by nlinarith
    linarith

/-- Second moment of a finite sum of independent nonnegative variables satisfying linear-in-`r`
mean and second-moment bounds. -/
theorem indep_sum_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k))
    (hZ_nn : ∀ k ω, 0 ≤ Z k ω) (hZ_indep : iIndepFun Z P)
    (s : Finset ℕ) (r : ℕ → ℝ) (hr_nn : ∀ k, 0 ≤ r k)
    (hZ_int : ∀ k ∈ s, Integrable (fun ω ↦ Z k ω ^ 2) P ∧ Integrable (Z k) P)
    (hZ_bd : ∀ k ∈ s, ∫ ω, Z k ω ∂P ≤ 6 * r k ∧ ∫ ω, Z k ω ^ 2 ∂P ≤ 80 * r k) :
    Integrable (fun ω ↦ (∑ k ∈ s, Z k ω) ^ 2) P ∧
      ∫ ω, (∑ k ∈ s, Z k ω) ^ 2 ∂P ≤ 40 * (∑ k ∈ s, r k) ^ 2 + 120 * ∑ k ∈ s, r k := by
  have hL2 : ∀ k ∈ s, MemLp (Z k) 2 P := fun k hk ↦
    (memLp_two_iff_integrable_sq (hZ_meas k).aestronglyMeasurable).mpr (hZ_int k hk).1
  have hsum_L2 : MemLp (fun ω ↦ ∑ k ∈ s, Z k ω) 2 P := memLp_finsetSum s hL2
  have hsum_sq_int : Integrable (fun ω ↦ (∑ k ∈ s, Z k ω) ^ 2) P := hsum_L2.integrable_sq
  refine ⟨hsum_sq_int, ?_⟩
  have hexp : (fun ω ↦ (∑ k ∈ s, Z k ω) ^ 2) =
      fun ω ↦ ∑ k ∈ s, ∑ j ∈ s, Z k ω * Z j ω := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum _ fun k hk ↦ ?_]
  · have hterm (k : ℕ) (hk : k ∈ s) :
        (∫ ω, ∑ j ∈ s, Z k ω * Z j ω ∂P) ≤
          80 * r k + ∑ j ∈ s, (6 * r k) * (6 * r j) := by
      rw [integral_finsetSum (f := fun j ω ↦ Z k ω * Z j ω) s fun j hj ↦
        (hL2 k hk).integrable_mul (hL2 j hj)]
      calc ∑ j ∈ s, ∫ ω, Z k ω * Z j ω ∂P
          = ∑ j ∈ s, (if j = k then ∫ ω, Z k ω ^ 2 ∂P else ∫ ω, Z k ω * Z j ω ∂P) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj
            · subst hj; simp_rw [sq]
            · rfl
        _ ≤ ∑ j ∈ s, ((if j = k then 80 * r k else 0) + (6 * r k) * (6 * r j)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            split_ifs with hj_eq
            · have h1 : ∫ ω, Z k ω ^ 2 ∂P ≤ 80 * r k := (hZ_bd k hk).2
              have h2 : 0 ≤ (6 * r k) * (6 * r j) :=
                mul_nonneg (mul_nonneg (by norm_num) (hr_nn k)) (mul_nonneg (by norm_num) (hr_nn j))
              linarith [hr_nn k, hr_nn j]
            · have hind := (hZ_indep.indepFun (Ne.symm hj_eq)).integral_fun_mul_eq_mul_integral
                (hZ_meas k).aestronglyMeasurable (hZ_meas j).aestronglyMeasurable
              rw [zero_add, hind]
              exact mul_le_mul (hZ_bd k hk).1 (hZ_bd j hj).1
                (integral_nonneg fun ω ↦ hZ_nn j ω) (by linarith [hr_nn k])
        _ = (∑ j ∈ s, if j = k then 80 * r k else 0) + ∑ j ∈ s, (6 * r k) * (6 * r j) :=
            Finset.sum_add_distrib
        _ = 80 * r k + ∑ j ∈ s, (6 * r k) * (6 * r j) := by
            simp [Finset.sum_ite_eq', hk]
    calc ∑ k ∈ s, ∫ ω, ∑ j ∈ s, Z k ω * Z j ω ∂P
        ≤ ∑ k ∈ s, (80 * r k + ∑ j ∈ s, (6 * r k) * (6 * r j)) := Finset.sum_le_sum hterm
      _ = 80 * ∑ k ∈ s, r k + 36 * (∑ k ∈ s, r k) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sq, Finset.sum_mul_sum]
          congr 1
          simp_rw [show ∀ k j, (6 * r k) * (6 * r j) = 36 * (r k * r j) by intros; ring,
            ← Finset.mul_sum]
      _ ≤ 40 * (∑ k ∈ s, r k) ^ 2 + 120 * ∑ k ∈ s, r k := by
          have hS : 0 ≤ ∑ k ∈ s, r k := Finset.sum_nonneg fun k _ ↦ hr_nn k
          nlinarith [sq_nonneg (∑ k ∈ s, r k)]
  · exact integrable_finsetSum s fun j hj ↦ (hL2 k hk).integrable_mul (hL2 j hj)

/-- Conversion between `⌊x.toReal⌋₊` and `⌊x.toNNReal⌋₊` for `x : ℝ≥0∞`. -/
theorem floor_toReal_eq_floor_toNNReal (x : ℝ≥0∞) : ⌊x.toReal⌋₊ = ⌊x.toNNReal⌋₊ := by
  by_cases hx : x = ∞
  · simp [hx]
  · rw [Nat.floor_eq_iff ENNReal.toReal_nonneg]
    have h1 : (⌊x.toNNReal⌋₊ : ℝ≥0) ≤ x.toNNReal := Nat.floor_le (by positivity)
    have h2 : x.toNNReal < (⌊x.toNNReal⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one x.toNNReal
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end MomentHelpers

end Papers.arxiv_2511_07650
