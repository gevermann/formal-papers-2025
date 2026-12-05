module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.StochasticInterval

/-!
# Null-Completed Filtrations, Windowed Itô Integrals, and Entropy Convergence Tools

This module provides four technical ingredients used in the proof of Obligation B
(`expOU_marketPrice_itoIntegral_zero_expectation_under_emm`) for Yuri Kabanov and Mikhail A.
Sonin, *"On the entropy-minimal martingale measure in the exponential Ornstein--Uhlenbeck
stochastic volatility model"* (`arXiv:2501.02396v1`):

1. **Null-completed filtrations and continuous modifications**: `nullCompletedFiltration`,
   preserving `IsFilteredPreBrownianReal`, equivalent-measure `Martingale`, `itoIntegral`, and
   `localItoIntegral`, and yielding an everywhere-continuous strongly adapted modification of any
   almost surely continuous adapted process on the completed filtration.
2. **Windowed Itô multiplication**: `itoIntegral_mul_stronglyMeasurable_Ioc_ae_eq`, computing
   `hB.itoIntegral (1_{Ioc s r} * φ * G)` as `φ * (hB.itoIntegral G (· ∧ r) - hB.itoIntegral G
   (· ∧ s))` for bounded `ℱ s`-measurable `φ`.
3. **Exponential moment bounds**: `integrable_exp_const_mul_sSup_abs_brownian` (for the running
   maximum of `|B|` via Doob's `L²` inequality on exponential martingales) and
   `integrable_exp_const_mul_abs_itoIntegral_of_bdd` (for bounded-integrand Itô integrals).
4. **Finite-entropy convergence**: `integrable_of_exp_integrable_of_klDiv_ne_top` and
   `tendsto_integral_mul_of_klDiv_ne_top`, passing `L²(P)` convergence with uniform exponential
   moments to `L¹(Q)` convergence whenever `klDiv Q P ≠ ⊤`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Null-Completed Filtrations and Everywhere-Continuous Modifications -/

private lemma symmDiff_iUnion_subset {Ω : Type*} (f g : ℕ → Set Ω) :
    symmDiff (⋃ n, f n) (⋃ n, g n) ⊆ ⋃ n, symmDiff (f n) (g n) := by
  intro ω hω
  simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_iUnion, not_exists] at hω ⊢
  rcases hω with ⟨⟨n, hfn⟩, hnotg⟩ | ⟨⟨n, hgn⟩, hnotf⟩
  · exact ⟨n, Or.inl ⟨hfn, hnotg n⟩⟩
  · exact ⟨n, Or.inr ⟨hgn, hnotf n⟩⟩

private lemma symmDiff_inter_left_subset {Ω : Type*} (A B C : Set Ω) :
    symmDiff (A ∩ B) (A ∩ C) ⊆ symmDiff B C := by
  intro ω hω
  simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] at hω ⊢
  rcases hω with ⟨⟨hA, hB⟩, hnot⟩ | ⟨⟨hA, hC⟩, hnot⟩
  · exact Or.inl ⟨hB, fun hC ↦ hnot ⟨hA, hC⟩⟩
  · exact Or.inr ⟨hC, fun hB ↦ hnot ⟨hA, hB⟩⟩

/-- The `P`-null completion of a filtration `ℱ`, obtained by adjoining all `mΩ`-measurable
`P`-null sets at every time index. -/
def nullCompletedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Filtration ℝ≥0 mΩ where
  seq t :=
    { MeasurableSet' A :=
        MeasurableSet[mΩ] A ∧ ∃ B : Set Ω, MeasurableSet[ℱ t] B ∧ P (symmDiff A B) = 0
      measurableSet_empty := ⟨MeasurableSet.empty, ∅, (ℱ t).measurableSet_empty, by simp⟩
      measurableSet_compl s hs := by
        obtain ⟨hsΩ, B, hB, hsymm⟩ := hs
        refine ⟨hsΩ.compl, Bᶜ, (ℱ t).measurableSet_compl B hB, ?_⟩
        simpa only [compl_symmDiff_compl] using hsymm
      measurableSet_iUnion f hf := by
        choose hΩ B hB hsymm using hf
        refine ⟨MeasurableSet.iUnion hΩ, ⋃ n, B n, (ℱ t).measurableSet_iUnion B hB, ?_⟩
        exact measure_mono_null (symmDiff_iUnion_subset f B) (measure_iUnion_null hsymm) }
  mono' _ _ hst _ hs := ⟨hs.1, hs.2.imp fun _ hB ↦ ⟨ℱ.mono hst _ hB.1, hB.2⟩⟩
  le' _ _ hs := hs.1

theorem le_nullCompletedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0) :
    ℱ t ≤ nullCompletedFiltration ℱ P t :=
  fun A hA ↦ ⟨ℱ.le t _ hA, A, hA, by simp⟩

theorem predictable_le_nullCompletedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ℱ.predictable ≤ (nullCompletedFiltration ℱ P).predictable := by
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun s A hA ↦ ?_)
  · exact measurableSet_predictable_singleton_bot_prod (le_nullCompletedFiltration ℱ P 0 _ hA)
  · exact measurableSet_predictable_Ioi_prod (le_nullCompletedFiltration ℱ P s _ hA)

theorem null_mem_nullCompletedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {N : Set Ω}
    (hN : MeasurableSet[mΩ] N) (hP : P N = 0) (t : ℝ≥0) :
    MeasurableSet[(nullCompletedFiltration ℱ P) t] N :=
  ⟨hN, ∅, (ℱ t).measurableSet_empty, by simpa using hP⟩

/-- Every `P`-a.s. continuous process adapted to `nullCompletedFiltration ℱ P` admits an
everywhere-continuous `P`-indistinguishable version adapted to `nullCompletedFiltration ℱ P`. -/
theorem exists_continuous_stronglyAdapted_nullCompleted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {L : ℝ≥0 → Ω → ℝ}
    (hL : StronglyAdapted ℱ L) (hLc : ∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω)) :
    ∃ Lc : ℝ≥0 → Ω → ℝ,
      StronglyAdapted (nullCompletedFiltration ℱ P) Lc ∧
      (∀ ω, Continuous (fun t ↦ Lc t ω)) ∧ Lc ≡ᵐ[P] L := by
  classical
  let bad : Set Ω := {ω | ¬ Continuous (fun t ↦ L t ω)}
  let N₀ : Set Ω := toMeasurable P bad
  have hN₀_meas : MeasurableSet[mΩ] N₀ := measurableSet_toMeasurable P bad
  have hN₀_null : P N₀ = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hLc
  let Lc : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₀ then 0 else L t ω
  refine ⟨Lc, fun t ↦ ?_, fun ω ↦ ?_, ?_⟩
  · have hN₀_Ft : MeasurableSet[(nullCompletedFiltration ℱ P) t] N₀ :=
      null_mem_nullCompletedFiltration ℱ P hN₀_meas hN₀_null t
    have hLt : StronglyMeasurable[(nullCompletedFiltration ℱ P) t] (L t) :=
      (hL t).mono (le_nullCompletedFiltration ℱ P t)
    exact stronglyMeasurable_const.ite hN₀_Ft hLt
  · by_cases hω : ω ∈ N₀
    · simpa [Lc, hω] using continuous_const
    · have hcω : Continuous (fun t ↦ L t ω) := by
        by_contra hnot; exact hω (subset_toMeasurable P bad hnot)
      exact hcω.congr fun t ↦ by simp [Lc, hω]
  · filter_upwards [compl_mem_ae_iff.mpr hN₀_null] with ω hω t
    simp [Lc, show ω ∉ N₀ from hω]

/-- Passing to `nullCompletedFiltration ℱ P` preserves `IsFilteredPreBrownianReal`. -/
theorem isFilteredPreBrownianReal_nullCompletedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) :
    IsFilteredPreBrownianReal (nullCompletedFiltration ℱ P) B P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal
  adapted t := (hB.adapted t).mono (le_nullCompletedFiltration ℱ P t) le_rfl
  indep_sub s t hst := by
    rw [Indep_iff]
    intro A C hA hC
    obtain ⟨hCΩ, C', hC', hsymm⟩ := hC
    have hAΩ : MeasurableSet[mΩ] A :=
      (measurable_iff_comap_le.mp
        (((hB.adapted t).mono (ℱ.le t) le_rfl).sub ((hB.adapted s).mono (ℱ.le s) le_rfl))) _ hA
    have hC'Ω : MeasurableSet[mΩ] C' := ℱ.le s _ hC'
    have hAC_symm : P (symmDiff (A ∩ C) (A ∩ C')) = 0 :=
      measure_mono_null (symmDiff_inter_left_subset A C C') hsymm
    have hP_C : P C = P C' := le_antisymm
      (tsub_eq_zero_iff_le.mp (le_antisymm
        ((le_measure_symmDiff (μ := P) (s₁ := C) (s₂ := C')).trans_eq hsymm) bot_le))
      (tsub_eq_zero_iff_le.mp (le_antisymm
        ((le_measure_symmDiff (μ := P) (s₁ := C') (s₂ := C)).trans_eq
          (symmDiff_comm C' C ▸ hsymm)) bot_le))
    have hP_AC : P (A ∩ C) = P (A ∩ C') := le_antisymm
      (tsub_eq_zero_iff_le.mp (le_antisymm
        ((le_measure_symmDiff (μ := P) (s₁ := A ∩ C) (s₂ := A ∩ C')).trans_eq hAC_symm) bot_le))
      (tsub_eq_zero_iff_le.mp (le_antisymm
        ((le_measure_symmDiff (μ := P) (s₁ := A ∩ C') (s₂ := A ∩ C)).trans_eq
          (symmDiff_comm (A ∩ C') (A ∩ C) ▸ hAC_symm)) bot_le))
    rw [hP_AC, hP_C]
    have hind := hB.indep_sub hst
    rw [Indep_iff] at hind
    exact hind A C' hA hC'

/-- If `Q ≪ P`, any `(ℱ, Q)`-martingale remains a martingale on `nullCompletedFiltration ℱ P`. -/
theorem martingale_nullCompletedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P Q : Measure Ω} [IsFiniteMeasure Q] {M : ℝ≥0 → Ω → ℝ}
    (hQP : Q ≪ P) (hM : Martingale M ℱ Q) :
    Martingale M (nullCompletedFiltration ℱ P) Q := by
  refine ⟨fun t ↦ (hM.stronglyAdapted t).mono (le_nullCompletedFiltration ℱ P t), fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    ((nullCompletedFiltration ℱ P).le s) (hM.integrable t)
    (fun _ _ _ ↦ (hM.integrable s).integrableOn) (fun A hA _ ↦ ?_)
    (((hM.stronglyAdapted s).mono (le_nullCompletedFiltration ℱ P s)).aestronglyMeasurable)).symm
  obtain ⟨hAΩ, B, hB, hsymm⟩ := hA
  have hQ_symm : Q (symmDiff A B) = 0 := hQP hsymm
  have hae_A_B : A.indicator (M t) =ᵐ[Q] B.indicator (M t) := by
    have hnull : Q {ω | A.indicator (M t) ω ≠ B.indicator (M t) ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hQ_symm
      by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B
      · exfalso; exact hω (by simp [h1, h2])
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso; exact hω (by simp [h1, h2])
    exact ae_iff.mpr hnull
  have hae_As_Bs : A.indicator (M s) =ᵐ[Q] B.indicator (M s) := by
    have hnull : Q {ω | A.indicator (M s) ω ≠ B.indicator (M s) ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hQ_symm
      by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B
      · exfalso; exact hω (by simp [h1, h2])
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso; exact hω (by simp [h1, h2])
    exact ae_iff.mpr hnull
  rw [← integral_indicator hAΩ, integral_congr_ae hae_As_Bs, integral_indicator (ℱ.le s _ hB),
    hM.setIntegral_eq hst hB, ← integral_indicator (ℱ.le s _ hB), ← integral_congr_ae hae_A_B,
    integral_indicator hAΩ]

/-- The `L²` Itô integral of a `BrownianIntegrable ℱ P` integrand coincides with its Itô integral
on `nullCompletedFiltration ℱ P` up to `P`-indistinguishability. -/
theorem itoIntegral_nullCompletedFiltration_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    let hBG := isFilteredPreBrownianReal_nullCompletedFiltration hB
    hBG.itoIntegral H ≡ᵐ[P] hB.itoIntegral H := by
  intro hBG
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := nullCompletedFiltration ℱ P
  have hH_G : BrownianIntegrable 𝒢 P H :=
    ⟨hH.isStronglyPredictable.mono (predictable_le_nullCompletedFiltration ℱ P), hH.memLp⟩
  rw [indist_iff_forall_ae_eq (hBG.ae_continuous_itoIntegral hc hH_G)
    (hB.ae_continuous_itoIntegral hc hH)]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha_G (m j : ℕ) (hj : j < n m) : StronglyMeasurable[𝒢 (τ m j)] (a m j) :=
    (ha m j hj).mono (le_nullCompletedFiltration ℱ P (τ m j))
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
      (.of_forall (hb m j hj))
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hB.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha₂ m) t)
    (hBG.memLp_itoIntegral hc hH_G t) (hB.memLp_itoIntegral hc hH t)
    ((hBG.isBrownianItoIntegral_itoIntegral hc hH_G).tendsto_simpleGains t
      n τ a (fun m ↦ (hτ m).monotoneOn) ha_G ha₂ (herr t))
    ((hB.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t
      n τ a (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t))

/-- The localized Itô integral of a `LocallyBrownianIntegrable ℱ P` integrand coincides with its
localized Itô integral on `nullCompletedFiltration ℱ P` up to `P`-indistinguishability. -/
theorem localItoIntegral_nullCompletedFiltration_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
    let hBG := isFilteredPreBrownianReal_nullCompletedFiltration hB
    hBG.localItoIntegral H ≡ᵐ[P] hB.localItoIntegral H := by
  intro hBG
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := nullCompletedFiltration ℱ P
  have hH_G : LocallyBrownianIntegrable 𝒢 P H :=
    ⟨hH.isStronglyPredictable.mono (predictable_le_nullCompletedFiltration ℱ P), hH.ae_memLp⟩
  rw [indist_iff_forall_ae_eq (hBG.ae_continuous_localItoIntegral hc hH_G)
    (hB.ae_continuous_localItoIntegral hc hH)]
  intro t
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let Hn (n : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0
  have hτ_G (n : ℕ) : IsStoppingTime 𝒢 (τ n) :=
    fun r ↦ le_nullCompletedFiltration ℱ P r _ (hτ_loc.isStoppingTime n r)
  have hHn_G (n : ℕ) : BrownianIntegrable 𝒢 P (Hn n) :=
    ⟨(hτ_bi n).isStronglyPredictable.mono (predictable_le_nullCompletedFiltration ℱ P),
      (hτ_bi n).memLp⟩
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦
      (hBG.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH_G (hτ_G n)
        (hHn_G n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦
      (hB.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH (hτ_loc.isStoppingTime n)
        (hτ_bi n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦
      (itoIntegral_nullCompletedFiltration_indist hB hc (hτ_bi n)).ae_eq_eval t]
    with ω htop hG_stop hF_stop hIto_eq
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have h1 := hG_stop n
  have h2 := hF_stop n
  rw [stoppedProcess_eq_of_le hn.le] at h1 h2
  exact h1.trans ((hIto_eq n).trans h2.symm)

/-! ### 2. Windowed Itô Integral Multiplication -/

private lemma isStronglyPredictable_ite_Ioi_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {s : ℝ≥0} {φ : Ω → ℝ} (hφ : StronglyMeasurable[ℱ s] φ) :
    IsStronglyPredictable ℱ (fun t ω ↦ if s < t then φ ω else 0) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine Measurable.stronglyMeasurable fun A hA ↦ ?_
  have hIoi : MeasurableSet[ℱ.predictable] (Ioi s ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod (@MeasurableSet.univ Ω (ℱ s))
  have h1 : MeasurableSet[ℱ.predictable] (Ioi s ×ˢ (φ ⁻¹' A)) :=
    measurableSet_predictable_Ioi_prod (hφ.measurable hA)
  have hpre : (Function.uncurry fun t ω ↦ if s < t then φ ω else 0) ⁻¹' A =
      (Ioi s ×ˢ (φ ⁻¹' A)) ∪ if (0 : ℝ) ∈ A then (Ioi s ×ˢ (univ : Set Ω))ᶜ else ∅ := by
    ext ⟨t, ω⟩
    simp only [mem_preimage, Function.uncurry, mem_union, mem_prod, mem_Ioi]
    by_cases hst : s < t <;> by_cases h0 : (0 : ℝ) ∈ A <;> simp [hst, h0]
  rw [hpre]
  refine h1.union ?_
  split_ifs
  exacts [hIoi.compl, MeasurableSet.empty]

private lemma brownianIntegrable_ite_Ioi_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {s : ℝ≥0} {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[ℱ s] φ) {C : ℝ} (hφb : ∀ ω, |φ ω| ≤ C)
    {G : ℝ≥0 → Ω → ℝ} (hG : BrownianIntegrable ℱ P G) :
    BrownianIntegrable ℱ P (fun t ω ↦ if s < t then φ ω * G t ω else 0) := by
  have hpred : IsStronglyPredictable ℱ (fun t ω ↦ if s < t then φ ω * G t ω else 0) := by
    have hmul := (isStronglyPredictable_ite_Ioi_mul hφ).mul hG.isStronglyPredictable
    have heq : Function.uncurry (fun t ω ↦ if s < t then φ ω * G t ω else 0) =
        Function.uncurry (fun t ω ↦ if s < t then φ ω else 0) * Function.uncurry G := by
      ext ⟨t, ω⟩; simp only [Function.uncurry, Pi.mul_apply]; split_ifs <;> simp
    change StronglyMeasurable[ℱ.predictable]
      (Function.uncurry fun t ω ↦ if s < t then φ ω * G t ω else 0)
    rw [heq]; exact hmul
  refine ⟨hpred, fun T ↦ ?_⟩
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine ((hG.memLp T).const_mul (max C 0)).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨t, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  by_cases hst : s < t
  · rw [ite_eq_left hst, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hφb ω).trans (le_max_left C 0)) (abs_nonneg _)
  · rw [ite_eq_right hst, abs_zero]
    exact mul_nonneg hC0 (abs_nonneg _)

/-- For bounded `ℱ s`-strongly measurable `φ` and `BrownianIntegrable` `G`, the Itô integral of
`1_{(s, ∞)} * φ * G` is `P`-indistinguishable from
`φ * (itoIntegral G · - itoIntegral G (· ∧ s))`. -/
theorem itoIntegral_mul_stronglyMeasurable_Ioi_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {s : ℝ≥0} {φ : Ω → ℝ} (hφ : StronglyMeasurable[ℱ s] φ) {C : ℝ} (hφb : ∀ ω, |φ ω| ≤ C)
    {G : ℝ≥0 → Ω → ℝ} (hG : BrownianIntegrable ℱ P G) :
    hB.itoIntegral (fun t ω ↦ if s < t then φ ω * G t ω else 0) ≡ᵐ[P]
      fun t ω ↦ φ ω * (hB.itoIntegral G t ω - hB.itoIntegral G (min t s) ω) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have hφb' (ω : Ω) : |φ ω| ≤ C' := (hφb ω).trans (le_max_left C 0)
  let HG : ℝ≥0 → Ω → ℝ := fun t ω ↦ if s < t then φ ω * G t ω else 0
  have hHG : BrownianIntegrable ℱ P HG := brownianIntegrable_ite_Ioi_mul hφ hφb hG
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ φ ω * (hB.itoIntegral G t ω -
      hB.itoIntegral G (min t s) ω)) :=
    (hB.ae_continuous_itoIntegral hc hG).mono fun _ hω ↦
      continuous_const.mul (hω.sub (hω.comp (continuous_id.min continuous_const)))
  rw [indist_iff_forall_ae_eq (hB.ae_continuous_itoIntegral hc hHG) hcr]
  intro t
  obtain ⟨n₀, τ₀, a₀, C₀, -, hτ₀, ha₀, hb₀, herr₀⟩ := hG.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₀₂ (m j : ℕ) (hj : j < n₀ m) : MemLp (a₀ m j) 2 P :=
    MemLp.of_bound ((ha₀ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C₀ m)
      (.of_forall (hb₀ m j hj))
  let τ₁ (m j : ℕ) : ℝ≥0 := max (τ₀ m j) s
  let a₁ (m j : ℕ) (ω : Ω) : ℝ := φ ω * a₀ m j ω
  have hτ₁ (m : ℕ) : MonotoneOn (τ₁ m) (Iic (n₀ m)) :=
    fun _ hi _ hj hij ↦ max_le_max_right s ((hτ₀ m).monotoneOn hi hj hij)
  have ha₁ (m j : ℕ) (hj : j < n₀ m) : StronglyMeasurable[ℱ (τ₁ m j)] (a₁ m j) :=
    (hφ.mono (ℱ.mono (le_max_right _ _))).mul ((ha₀ m j hj).mono (ℱ.mono (le_max_left _ _)))
  have ha₁₂ (m j : ℕ) (hj : j < n₀ m) : MemLp (a₁ m j) 2 P :=
    MemLp.of_bound ((ha₁ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C' * max (C₀ m) 0)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hφb' ω) ((hb₀ m j hj ω).trans (le_max_left _ _))
          (abs_nonneg _) hC')
  have hhold₁ (m : ℕ) (u : ℝ≥0) (ω : Ω) :
      simpleHolding (τ₁ m) (n₀ m) (a₁ m) u ω =
        if s < u then φ ω * simpleHolding (τ₀ m) (n₀ m) (a₀ m) u ω else 0 := by
    simp only [simpleHolding_def, τ₁, a₁]
    by_cases hsu : s < u
    · rw [ite_eq_left hsu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hm : u ∈ Ioc (max (τ₀ m j) s) (max (τ₀ m (j + 1)) s) ↔
          u ∈ Ioc (τ₀ m j) (τ₀ m (j + 1)) := by
        simp only [mem_Ioc, max_lt_iff, le_max_iff]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2.resolve_right hsu.not_ge⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsu⟩, Or.inl h2⟩⟩
      by_cases hj : u ∈ Ioc (τ₀ m j) (τ₀ m (j + 1))
      · rw [indicator_of_mem (hm.mpr hj), indicator_of_mem hj]
      · rw [indicator_of_notMem (mt hm.mp hj), indicator_of_notMem hj, mul_zero]
    · rw [ite_eq_right hsu]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact indicator_of_notMem
        (fun h : u ∈ Ioc _ _ ↦ hsu (lt_of_le_of_lt (le_max_right _ _) h.1)) _
  have hgains₁ (m : ℕ) (ω : Ω) :
      simpleGains (τ₁ m) (n₀ m) (a₁ m) B t ω =
        φ ω * (simpleGains (τ₀ m) (n₀ m) (a₀ m) B t ω -
          simpleGains (τ₀ m) (n₀ m) (a₀ m) B (min t s) ω) := by
    simp only [simpleGains_def, a₁, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hstep := (hτ₀ m).monotoneOn (Finset.mem_range.mp hj).le
      (Finset.mem_range.mp hj) (Nat.le_succ j)
    dsimp only [τ₁]
    rcases le_total t s with hts | hst
    · rw [min_eq_left hts, min_eq_right (hts.trans (le_max_right _ _)),
        min_eq_right (hts.trans (le_max_right _ _))]; ring
    · rw [min_eq_right hst]
      rcases le_total (τ₀ m (j + 1)) s with h1 | h1
      · rw [max_eq_right h1, max_eq_right (hstep.trans h1), min_eq_left h1,
          min_eq_left (hstep.trans h1), min_eq_left (h1.trans hst),
          min_eq_left ((hstep.trans h1).trans hst)]; ring
      · rcases le_total (τ₀ m j) s with h2 | h2
        · rw [max_eq_left h1, max_eq_right h2, min_eq_right h1, min_eq_left h2, min_eq_left hst,
            min_eq_left (h2.trans hst)]; ring
        · rw [max_eq_left h1, max_eq_left h2, min_eq_right h1, min_eq_right h2]; ring
  have herr₁ : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ₁ m) (n₀ m) (a₁ m) p.1 p.2 - HG p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun m ↦ ‖C'‖ₑ * eLpNorm
        (fun p ↦ simpleHolding (τ₀ m) (n₀ m) (a₀ m) p.1 p.2 - G p.1 p.2) 2
          ((timeMeasure t).prod P)) atTop (𝓝 (‖C'‖ₑ * 0)) :=
      ENNReal.Tendsto.const_mul (herr₀ t) (Or.inr eNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hmul) (fun _ ↦ zero_le) fun m ↦ ?_
    have haesm := (((brownianIntegrable_simpleHolding (ha₁ m) (ha₁₂ m)).memLp t).sub
      (hHG.memLp t)).aestronglyMeasurable
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Pi.sub_def,
      Function.uncurry_def] at haesm
    have hle1 : eLpNorm (fun p ↦ simpleHolding (τ₁ m) (n₀ m) (a₁ m) p.1 p.2 - HG p.1 p.2) 2
        ((timeMeasure t).prod P) ≤ eLpNorm (C' • fun p : ℝ≥0 × Ω ↦
          simpleHolding (τ₀ m) (n₀ m) (a₀ m) p.1 p.2 - G p.1 p.2) 2
          ((timeMeasure t).prod P) := by
      refine eLpNorm_mono_ae haesm (.of_forall fun ⟨u, ω⟩ ↦ ?_)
      dsimp only [Pi.smul_apply, smul_eq_mul, HG, Function.uncurry_apply_pair]
      rw [hhold₁ m u ω, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hsu : s < u
      · rw [ite_eq_left hsu, ite_eq_left hsu, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hC']
        exact mul_le_mul_of_nonneg_right (hφb' ω) (abs_nonneg _)
      · rw [ite_eq_right hsu, ite_eq_right hsu, sub_self, abs_zero, abs_mul]
        positivity
    refine hle1.trans ?_
    rw [eLpNorm_const_smul]
  have hm_rhs : MemLp (fun ω ↦ φ ω * (hB.itoIntegral G t ω - hB.itoIntegral G (min t s) ω)) 2 P :=
    (((hB.memLp_itoIntegral hc hG t).sub
      (hB.memLp_itoIntegral hc hG (min t s))).const_mul C').mono
      ((hφ.mono (ℱ.le s)).aestronglyMeasurable.mul
        ((hB.memLp_itoIntegral hc hG t).sub
          (hB.memLp_itoIntegral hc hG (min t s))).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC']
        exact mul_le_mul_of_nonneg_right (hφb' ω) (abs_nonneg _))
  have ht₂ : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ₁ m) (n₀ m) (a₁ m) B t - fun ω ↦
        φ ω * (hB.itoIntegral G t ω - hB.itoIntegral G (min t s) ω)) 2 P) atTop (𝓝 0) := by
    have hA := (hB.isBrownianItoIntegral_itoIntegral hc hG).tendsto_simpleGains t
      n₀ τ₀ a₀ (fun m ↦ (hτ₀ m).monotoneOn) ha₀ ha₀₂ (herr₀ t)
    have hB_lim := (hB.isBrownianItoIntegral_itoIntegral hc hG).tendsto_simpleGains (min t s)
      n₀ τ₀ a₀ (fun m ↦ (hτ₀ m).monotoneOn) ha₀ ha₀₂ (herr₀ (min t s))
    have hsum : Tendsto (fun m ↦ ‖C'‖ₑ *
        (eLpNorm (simpleGains (τ₀ m) (n₀ m) (a₀ m) B t - hB.itoIntegral G t) 2 P +
         eLpNorm (simpleGains (τ₀ m) (n₀ m) (a₀ m) B (min t s) - hB.itoIntegral G (min t s)) 2 P))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun m ↦ ‖C'‖ₑ *
          (eLpNorm (simpleGains (τ₀ m) (n₀ m) (a₀ m) B t - hB.itoIntegral G t) 2 P +
           eLpNorm (simpleGains (τ₀ m) (n₀ m) (a₀ m) B (min t s) - hB.itoIntegral G (min t s))
             2 P)) atTop (𝓝 (‖C'‖ₑ * (0 + 0))) :=
        ENNReal.Tendsto.const_mul (hA.add hB_lim) (Or.inr eNorm_ne_top)
      simpa only [add_zero, mul_zero] using hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun m ↦ ?_
    have hle1 : eLpNorm (simpleGains (τ₁ m) (n₀ m) (a₁ m) B t - fun ω ↦
        φ ω * (hB.itoIntegral G t ω - hB.itoIntegral G (min t s) ω)) 2 P ≤
        eLpNorm (C' • ((simpleGains (τ₀ m) (n₀ m) (a₀ m) B t - hB.itoIntegral G t) -
          (simpleGains (τ₀ m) (n₀ m) (a₀ m) B (min t s) - hB.itoIntegral G (min t s)))) 2 P := by
      refine eLpNorm_mono_ae
        ((hB.memLp_simpleGains (hτ₁ m) (ha₁ m) (ha₁₂ m) t).sub hm_rhs).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgains₁ m ω, Real.norm_eq_abs]
      have halg : φ ω * (simpleGains (τ₀ m) (n₀ m) (a₀ m) B t ω -
          simpleGains (τ₀ m) (n₀ m) (a₀ m) B (min t s) ω) -
          φ ω * (hB.itoIntegral G t ω - hB.itoIntegral G (min t s) ω) =
          φ ω * ((simpleGains (τ₀ m) (n₀ m) (a₀ m) B t ω - hB.itoIntegral G t ω) -
            (simpleGains (τ₀ m) (n₀ m) (a₀ m) B (min t s) ω -
              hB.itoIntegral G (min t s) ω)) := by ring
      rw [halg, abs_mul, abs_mul, abs_of_nonneg hC']
      exact mul_le_mul_of_nonneg_right (hφb' ω) (abs_nonneg _)
    refine hle1.trans ?_
    rw [eLpNorm_const_smul]
    exact mul_le_mul_of_nonneg_left (eLpNorm_sub_le one_le_two) bot_le
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hB.memLp_simpleGains (hτ₁ m) (ha₁ m) (ha₁₂ m) t)
    (hB.memLp_itoIntegral hc hHG t) hm_rhs
    ((hB.isBrownianItoIntegral_itoIntegral hc hHG).tendsto_simpleGains t
      n₀ τ₁ a₁ hτ₁ ha₁ ha₁₂ herr₁) ht₂

/-- For bounded `ℱ s`-strongly measurable `φ`, `s ≤ r`, and `BrownianIntegrable` `G`,
`hB.itoIntegral (1_{Ioc s r} * φ * G) u =ᵐ[P] φ * (hB.itoIntegral G (min u r) - hB.itoIntegral
G (min u s))`. -/
theorem itoIntegral_mul_stronglyMeasurable_Ioc_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {s r : ℝ≥0} (hsr : s ≤ r) {φ : Ω → ℝ} (hφ : StronglyMeasurable[ℱ s] φ)
    {C : ℝ} (hφb : ∀ ω, |φ ω| ≤ C) {G : ℝ≥0 → Ω → ℝ} (hG : BrownianIntegrable ℱ P G)
    (u : ℝ≥0) :
    hB.itoIntegral (fun t ω ↦ if t ∈ Set.Ioc s r then φ ω * G t ω else 0) u =ᵐ[P]
      fun ω ↦ φ ω * (hB.itoIntegral G (min u r) ω - hB.itoIntegral G (min u s) ω) := by
  have heq : (fun t ω ↦ if t ∈ Set.Ioc s r then φ ω * G t ω else 0) =
      fun t ω ↦ if s < t then φ ω * (if t ≤ r then G t ω else 0) else 0 := by
    ext t ω; by_cases hs : s < t <;> by_cases hr : t ≤ r <;> simp [Set.mem_Ioc, hs, hr]
  rw [heq]
  have h1 := (itoIntegral_mul_stronglyMeasurable_Ioi_indist hB hc hφ hφb
    (hG.ite_le_const r)).ae_eq_eval u
  have h2 := hB.itoIntegral_indicator_Iic_indist hc hG r
  filter_upwards [h1, h2] with ω h1ω h2ω
  rw [h1ω, h2ω u, h2ω (min u s), min_assoc, min_eq_left hsr]

/-- For bounded `ℱ s`-strongly measurable `φ` and `BrownianIntegrable` `G`, the windowed product
`fun t ω ↦ if t ∈ Set.Ioc s r then φ ω * G t ω else 0` is `BrownianIntegrable`. -/
theorem brownianIntegrable_ite_Ioc_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {s r : ℝ≥0} {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[ℱ s] φ) {C : ℝ} (hφb : ∀ ω, |φ ω| ≤ C)
    {G : ℝ≥0 → Ω → ℝ} (hG : BrownianIntegrable ℱ P G) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ∈ Set.Ioc s r then φ ω * G t ω else 0) := by
  have heq : (fun t ω ↦ if t ∈ Set.Ioc s r then φ ω * G t ω else 0) =
      fun t ω ↦ if s < t then φ ω * (if t ≤ r then G t ω else 0) else 0 := by
    ext t ω; by_cases hs : s < t <;> by_cases hr : t ≤ r <;> simp [Set.mem_Ioc, hs, hr]
  rw [heq]
  exact brownianIntegrable_ite_Ioi_mul hφ hφb (hG.ite_le_const r)

/-! ### 3. Exponential Moment Bounds for `sSup |B|` and Bounded-Integrand Itô Integrals -/

/-- For every `c : ℝ` and `T : ℝ≥0`, `exp (c * sup_{t ≤ T} |B_t|)` is `P`-integrable. -/
theorem integrable_exp_const_mul_sSup_abs_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (T : ℝ≥0) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * sSup ((fun t ↦ |B t ω|) '' Set.Icc 0 T))) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let S_B : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |B t ω|) '' Set.Icc 0 T)
  have hSB_memLp : MemLp S_B 2 P :=
    hB.martingale.memLp_sSup_abs_Icc hc T (hB.memLp_eval (p := 2) T (by simp))
  have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp (c * S_B ω)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hSB_memLp.aestronglyMeasurable
  by_cases hc0 : c ≤ 0
  · refine (integrable_const (1 : ℝ)).mono' haesm (hc.mono fun ω hcω ↦ ?_)
    have hbdd : BddAbove ((fun t ↦ |B t ω|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hcω.abs).bddAbove
    have hnn : 0 ≤ S_B ω := (abs_nonneg (B 0 ω)).trans
      (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hc0 hnn
  · have hc_pos : 0 < c := lt_of_not_ge hc0
    let a : ℝ := c / 2
    let Mp : ℝ≥0 → Ω → ℝ := exponentialMartingale a B
    let Mm : ℝ≥0 → Ω → ℝ := exponentialMartingale (-a) B
    have hMp_mart : Martingale Mp ℱ P := hB.martingale_exponentialMartingale a
    have hMm_mart : Martingale Mm ℱ P := hB.martingale_exponentialMartingale (-a)
    have hcMp : ∀ᵐ ω ∂P, Continuous (fun t ↦ Mp t ω) :=
      hc.mono fun _ hω ↦ by
        simp only [Mp, exponentialMartingale_def]
        exact Real.continuous_exp.comp
          ((continuous_const.mul hω).sub
            ((continuous_const.mul NNReal.continuous_coe).div_const 2))
    have hcMm : ∀ᵐ ω ∂P, Continuous (fun t ↦ Mm t ω) :=
      hc.mono fun _ hω ↦ by
        simp only [Mm, exponentialMartingale_def]
        exact Real.continuous_exp.comp
          ((continuous_const.mul hω).sub
            ((continuous_const.mul NNReal.continuous_coe).div_const 2))
    have hSp_int : Integrable (fun ω ↦ sSup ((fun t ↦ |Mp t ω|) '' Set.Icc 0 T) ^ 2) P :=
      (hMp_mart.memLp_sSup_abs_Icc hcMp T
        (hB.memLp_exponentialMartingale a T ENNReal.ofNat_ne_top)).integrable_sq
    have hSm_int : Integrable (fun ω ↦ sSup ((fun t ↦ |Mm t ω|) '' Set.Icc 0 T) ^ 2) P :=
      (hMm_mart.memLp_sSup_abs_Icc hcMm T
        (hB.memLp_exponentialMartingale (-a) T ENNReal.ofNat_ne_top)).integrable_sq
    let K_T : ℝ := Real.exp (a ^ 2 * (T : ℝ))
    have hdom_int : Integrable (fun ω ↦ K_T *
        (sSup ((fun t ↦ |Mp t ω|) '' Set.Icc 0 T) ^ 2 +
         sSup ((fun t ↦ |Mm t ω|) '' Set.Icc 0 T) ^ 2)) P :=
      (hSp_int.add hSm_int).const_mul K_T
    refine hdom_int.mono' haesm ?_
    filter_upwards [hc, hcMp, hcMm] with ω hcω hcMpω hcMmω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hne : ((fun t ↦ |B t ω|) '' Set.Icc 0 T).Nonempty := ⟨|B 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    obtain ⟨t, ht, ht_eq⟩ := (isCompact_Icc.image hcω.abs).sSup_mem hne
    change Real.exp (c * sSup ((fun s ↦ |B s ω|) '' Set.Icc 0 T)) ≤ _
    rw [← ht_eq]
    have hMp_le : |Mp t ω| ≤ sSup ((fun s ↦ |Mp s ω|) '' Set.Icc 0 T) :=
      le_csSup (isCompact_Icc.image hcMpω.abs).bddAbove ⟨t, ht, rfl⟩
    have hMm_le : |Mm t ω| ≤ sSup ((fun s ↦ |Mm s ω|) '' Set.Icc 0 T) :=
      le_csSup (isCompact_Icc.image hcMmω.abs).bddAbove ⟨t, ht, rfl⟩
    have hMp_sq : Mp t ω ^ 2 ≤ sSup ((fun s ↦ |Mp s ω|) '' Set.Icc 0 T) ^ 2 := by
      rw [← sq_abs (Mp t ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hMp_le 2
    have hMm_sq : Mm t ω ^ 2 ≤ sSup ((fun s ↦ |Mm s ω|) '' Set.Icc 0 T) ^ 2 := by
      rw [← sq_abs (Mm t ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hMm_le 2
    have hpt : Real.exp (c * |B t ω|) ≤ K_T * (Mp t ω ^ 2 + Mm t ω ^ 2) := by
      have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
      have hexp_p : Real.exp (c * B t ω) ≤ K_T * Mp t ω ^ 2 := by
        dsimp only [K_T, Mp, a]
        rw [exponentialMartingale_def, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        push_cast; nlinarith [sq_nonneg c, ht_le]
      have hexp_m : Real.exp (-(c * B t ω)) ≤ K_T * Mm t ω ^ 2 := by
        dsimp only [K_T, Mm, a]
        rw [exponentialMartingale_def, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        push_cast; nlinarith [sq_nonneg c, ht_le]
      rcases le_total 0 (B t ω) with hb | hb
      · rw [abs_of_nonneg hb]
        exact hexp_p.trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (Real.exp_pos _).le)
      · rw [abs_of_nonpos hb, mul_neg]
        exact hexp_m.trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (Real.exp_pos _).le)
    exact hpt.trans (mul_le_mul_of_nonneg_left (add_le_add hMp_sq hMm_sq) (Real.exp_pos _).le)

/-- Exponential moment bound for `hB.itoIntegral H u` when `H` is uniformly bounded by `K ≥ 0`. -/
theorem integrable_exp_const_mul_abs_itoIntegral_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) {K : ℝ} (hK : 0 ≤ K)
    (hHb : ∀ s ω, |H s ω| ≤ K) (u : ℝ≥0) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * |hB.itoIntegral H u ω|)) P ∧
      ∫ ω, Real.exp (c * |hB.itoIntegral H u ω|) ∂P ≤
        2 * Real.exp ((1 / 2 : ℝ) * c ^ 2 * K ^ 2 * (u : ℝ)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH, fun _ ↦
    MemLp.of_bound (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb p.1 p.2)⟩
  have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp (c * |hB.itoIntegral H u ω|)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).comp_aestronglyMeasurable
      (hB.memLp_itoIntegral hc hH_bi u).aestronglyMeasurable
  by_cases hc0 : c ≤ 0
  · have hint : Integrable (fun ω ↦ Real.exp (c * |hB.itoIntegral H u ω|)) P :=
      (integrable_const (1 : ℝ)).mono' haesm (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg hc0 (abs_nonneg _))
    refine ⟨hint, ?_⟩
    calc ∫ ω, Real.exp (c * |hB.itoIntegral H u ω|) ∂P
        ≤ ∫ _ : Ω, (1 : ℝ) ∂P := integral_mono hint (integrable_const 1) fun ω ↦ by
          rw [Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg hc0 (abs_nonneg _)
      _ = 1 := by simp
      _ ≤ 2 * Real.exp ((1 / 2 : ℝ) * c ^ 2 * K ^ 2 * (u : ℝ)) := by
          have hexp1 : 1 ≤ Real.exp ((1 / 2 : ℝ) * c ^ 2 * K ^ 2 * (u : ℝ)) :=
            Real.one_le_exp (by positivity)
          linarith
  · have hc_pos : 0 < c := lt_of_not_ge hc0
    let cH : ℝ → ℝ≥0 → Ω → ℝ := fun r s ω ↦ r * H s ω
    have hcH_pred (r : ℝ) : IsStronglyPredictable ℱ (cH r) := hH.const_mul r
    have hcH_bdd (r : ℝ) (s : ℝ≥0) (ω : Ω) : |cH r s ω| ≤ |r| * K := by
      dsimp only [cH]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hHb s ω) (abs_nonneg r)
    have hZp := hB.martingale_stochasticExp_of_bdd hc (hcH_pred c) (mul_nonneg (abs_nonneg c) hK)
      (hcH_bdd c)
    have hZm := hB.martingale_stochasticExp_of_bdd hc (hcH_pred (-c))
      (mul_nonneg (abs_nonneg (-c)) hK) (hcH_bdd (-c))
    let C_exp : ℝ := Real.exp ((1 / 2 : ℝ) * c ^ 2 * K ^ 2 * (u : ℝ))
    have hZp_int : Integrable (fun ω ↦ C_exp * hB.stochasticExp (cH c) u ω) P :=
      (hZp.1.integrable u).const_mul C_exp
    have hZm_int : Integrable (fun ω ↦ C_exp * hB.stochasticExp (cH (-c)) u ω) P :=
      (hZm.1.integrable u).const_mul C_exp
    have hqv_le (r : ℝ) : ∀ᵐ ω ∂P, itoQuadVar (cH r) u ω ≤ r ^ 2 * K ^ 2 * (u : ℝ) :=
      ((hH_bi.const_mul r).locallyBrownianIntegrable.ae_integrableOn_sq).mono fun ω hsq ↦ by
        rw [itoQuadVar_apply]
        calc ∫ s in Ioc 0 u, (cH r s ω) ^ 2 ∂nnvolume
            ≤ ∫ _ in Ioc 0 u, r ^ 2 * K ^ 2 ∂nnvolume :=
              setIntegral_mono_on (hsq u)
                (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                measurableSet_Ioc fun s _ ↦ by
                  rw [← sq_abs (cH r s ω)]
                  refine (pow_le_pow_left₀ (abs_nonneg _) (hcH_bdd r s ω) 2).trans_eq ?_
                  rw [mul_pow, sq_abs]
          _ = r ^ 2 * K ^ 2 * (u : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal, mul_comm]
    have hloc_p := (hB.localItoIntegral_eq_itoIntegral_indist hc (hH_bi.const_mul c)).trans
      (hB.itoIntegral_const_mul_indist hc hH_bi c)
    have hloc_m := (hB.localItoIntegral_eq_itoIntegral_indist hc (hH_bi.const_mul (-c))).trans
      (hB.itoIntegral_const_mul_indist hc hH_bi (-c))
    have hae_dom : ∀ᵐ ω ∂P, Real.exp (c * |hB.itoIntegral H u ω|) ≤
        C_exp * hB.stochasticExp (cH c) u ω + C_exp * hB.stochasticExp (cH (-c)) u ω := by
      filter_upwards [hloc_p.ae_eq_eval u, hloc_m.ae_eq_eval u, hqv_le c, hqv_le (-c)]
        with ω hp hm hqp hqm
      rw [hB.stochasticExp_apply, hB.stochasticExp_apply, hp, hm]
      dsimp only [C_exp]; rw [← Real.exp_add, ← Real.exp_add]
      have h1 : c * hB.itoIntegral H u ω ≤
          (1 / 2 : ℝ) * c ^ 2 * K ^ 2 * (u : ℝ) +
            (c * hB.itoIntegral H u ω - (1 / 2 : ℝ) * itoQuadVar (cH c) u ω) := by linarith
      have h2 : -(c * hB.itoIntegral H u ω) ≤
          (1 / 2 : ℝ) * c ^ 2 * K ^ 2 * (u : ℝ) +
            (-c * hB.itoIntegral H u ω - (1 / 2 : ℝ) * itoQuadVar (cH (-c)) u ω) := by
        nlinarith [sq_nonneg c]
      rcases le_total 0 (hB.itoIntegral H u ω) with h0 | h0
      · rw [abs_of_nonneg h0]
        exact (Real.exp_le_exp.mpr h1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_nonpos h0, mul_neg]
        exact (Real.exp_le_exp.mpr h2).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hint : Integrable (fun ω ↦ Real.exp (c * |hB.itoIntegral H u ω|)) P :=
      (hZp_int.add hZm_int).mono' haesm (hae_dom.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)
    refine ⟨hint, ?_⟩
    calc ∫ ω, Real.exp (c * |hB.itoIntegral H u ω|) ∂P
        ≤ ∫ ω, (C_exp * hB.stochasticExp (cH c) u ω +
            C_exp * hB.stochasticExp (cH (-c)) u ω) ∂P :=
          integral_mono_ae hint (hZp_int.add hZm_int) hae_dom
      _ = C_exp * ∫ ω, hB.stochasticExp (cH c) u ω ∂P +
            C_exp * ∫ ω, hB.stochasticExp (cH (-c)) u ω ∂P := by
          rw [integral_add hZp_int hZm_int, integral_const_mul, integral_const_mul]
      _ = 2 * C_exp := by rw [hZp.2.1 u, hZm.2.1 u]; ring

/-! ### 4. Finite-Entropy Integrability and Convergence -/

private lemma mul_le_alpha_mul_log_max_add_mul_exp {x y α : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 < α) :
    x * y ≤ α * (x * Real.log (max 1 x)) + y * Real.exp (y / α) := by
  rcases le_total x 1 with hx1 | hx1
  · have hmax : max 1 x = 1 := max_eq_left hx1
    rw [hmax, Real.log_one, mul_zero, mul_zero, zero_add]
    have hexp : 1 ≤ Real.exp (y / α) := Real.one_le_exp (div_nonneg hy hα.le)
    calc x * y ≤ 1 * y := mul_le_mul_of_nonneg_right hx1 hy
      _ = y * 1 := mul_comm 1 y
      _ ≤ y * Real.exp (y / α) := mul_le_mul_of_nonneg_left hexp hy
  · have hmax : max 1 x = x := max_eq_right hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [hmax]
    rcases le_total x (Real.exp (y / α)) with hxe | hxe
    · exact (mul_le_mul_of_nonneg_right hxe hy).trans
        (by rw [mul_comm]; exact le_add_of_nonneg_left (mul_nonneg hα.le (mul_nonneg hx hlog_nn)))
    · have hle : y / α ≤ Real.log x := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hx1)).mpr hxe
      have hy_le : y ≤ α * Real.log x := (div_le_iff₀' hα).mp hle
      exact (mul_le_mul_of_nonneg_left hy_le hx).trans
        (by rw [mul_left_comm]; exact le_add_of_nonneg_right (mul_nonneg hy (Real.exp_pos _).le))

private lemma integrable_rnDeriv_mul_log_max {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hkl : InformationTheory.klDiv Q P ≠ ⊤) :
    Q ≪ P ∧ Integrable (fun ω ↦
      (Q.rnDeriv P ω).toReal * Real.log (max 1 (Q.rnDeriv P ω).toReal)) P := by
  obtain ⟨hQP, hllr⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  have hklFun : Integrable (fun ω ↦ InformationTheory.klFun (Q.rnDeriv P ω).toReal) P :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hQP).mpr hllr
  have hrn : Integrable (fun ω ↦ (Q.rnDeriv P ω).toReal) P := Measure.integrable_toReal_rnDeriv
  have hlog_meas : Measurable (fun x : ℝ ↦ Real.log (max 1 x)) :=
    Real.measurable_log.comp (measurable_const.max measurable_id)
  have haesm : AEStronglyMeasurable (fun ω ↦
      (Q.rnDeriv P ω).toReal * Real.log (max 1 (Q.rnDeriv P ω).toReal)) P :=
    (hrn.aemeasurable.mul (hlog_meas.comp_aemeasurable hrn.aemeasurable)).aestronglyMeasurable
  refine ⟨hQP, (hklFun.add hrn).mono' haesm (.of_forall fun ω ↦ ?_)⟩
  have hx : 0 ≤ (Q.rnDeriv P ω).toReal := ENNReal.toReal_nonneg
  have hlog : 0 ≤ Real.log (max 1 (Q.rnDeriv P ω).toReal) :=
    Real.log_nonneg (le_max_left 1 _)
  rw [Real.norm_of_nonneg (mul_nonneg hx hlog)]
  rcases le_total (Q.rnDeriv P ω).toReal 1 with hx1 | hx1
  · rw [max_eq_left hx1, Real.log_one, mul_zero]
    exact add_nonneg (InformationTheory.klFun_nonneg hx) hx
  · rw [max_eq_right hx1, Pi.add_apply, InformationTheory.klFun_apply]
    linarith

/-- If `klDiv Q P ≠ ⊤` and `exp (c * |y|)` is `P`-integrable for some `c > 0`, then `y ∈ L¹(Q)`. -/
theorem integrable_of_exp_integrable_of_klDiv_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hkl : InformationTheory.klDiv Q P ≠ ⊤) {y : Ω → ℝ} (hy_meas : AEStronglyMeasurable y P)
    {c : ℝ} (hc : 0 < c) (hy_exp : Integrable (fun ω ↦ Real.exp (c * |y ω|)) P) :
    Integrable y Q := by
  obtain ⟨hQP, hlog⟩ := integrable_rnDeriv_mul_log_max hkl
  rw [← integrable_toReal_rnDeriv_mul_iff hQP]
  have haesm : AEStronglyMeasurable (fun ω ↦ (Q.rnDeriv P ω).toReal * y ω) P :=
    Measure.integrable_toReal_rnDeriv.aestronglyMeasurable.mul hy_meas
  have hdom : Integrable (fun ω ↦
      (2 / c) * ((Q.rnDeriv P ω).toReal * Real.log (max 1 (Q.rnDeriv P ω).toReal)) +
        (2 / c) * Real.exp (c * |y ω|)) P :=
    (hlog.const_mul (2 / c)).add (hy_exp.const_mul (2 / c))
  refine hdom.mono' haesm (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have h1 := mul_le_alpha_mul_log_max_add_mul_exp
    (x := (Q.rnDeriv P ω).toReal) (y := |y ω|) (α := 2 / c)
    ENNReal.toReal_nonneg (abs_nonneg _) (div_pos two_pos hc)
  have h2 : |y ω| * Real.exp (|y ω| / (2 / c)) ≤ (2 / c) * Real.exp (c * |y ω|) := by
    have hdiv : |y ω| / (2 / c) = (c / 2) * |y ω| := by field_simp [hc.ne']
    have hexp_half : (c / 2) * |y ω| ≤ Real.exp ((c / 2) * |y ω|) := by
      linarith [Real.add_one_le_exp ((c / 2) * |y ω|)]
    rw [hdiv]
    calc |y ω| * Real.exp ((c / 2) * |y ω|)
        = (2 / c) * ((c / 2) * |y ω| * Real.exp ((c / 2) * |y ω|)) := by
          field_simp [hc.ne']
      _ ≤ (2 / c) * (Real.exp ((c / 2) * |y ω|) * Real.exp ((c / 2) * |y ω|)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_half
            (Real.exp_pos _).le) (by positivity)
      _ = (2 / c) * Real.exp (c * |y ω|) := by
          rw [← Real.exp_add]; congr 2; ring
  exact h1.trans (add_le_add le_rfl h2)

/-- If `klDiv Q P ≠ ⊤`, `y m ≥ 0` satisfies `∫ (y m)^2 dP → 0`, and `exp (2 * y m / α)` has
`P`-integrals uniformly bounded in `m` for every `α > 0`, then `∫ y m dQ → 0`. -/
theorem tendsto_integral_mul_of_klDiv_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hkl : InformationTheory.klDiv Q P ≠ ⊤) {y : ℕ → Ω → ℝ}
    (hy_meas : ∀ m, AEStronglyMeasurable (y m) P) (hy_nn : ∀ m ω, 0 ≤ y m ω)
    (hy_sq_int : ∀ m, Integrable (fun ω ↦ y m ω ^ 2) P)
    (hy_sq_tendsto : Tendsto (fun m ↦ ∫ ω, y m ω ^ 2 ∂P) atTop (𝓝 0))
    (hy_exp : ∀ α > 0, ∃ C : ℝ, ∀ m,
      Integrable (fun ω ↦ Real.exp (2 * y m ω / α)) P ∧
        ∫ ω, Real.exp (2 * y m ω / α) ∂P ≤ C) :
    (∀ m, Integrable (y m) Q) ∧ Tendsto (fun m ↦ ∫ ω, y m ω ∂Q) atTop (𝓝 0) := by
  obtain ⟨hQP, hlog⟩ := integrable_rnDeriv_mul_log_max hkl
  have hy_Q (m : ℕ) : Integrable (y m) Q := by
    obtain ⟨_, hC2⟩ := hy_exp 2 two_pos
    refine integrable_of_exp_integrable_of_klDiv_ne_top hkl (hy_meas m) zero_lt_one ?_
    refine (hC2 m).1.congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [abs_of_nonneg (hy_nn m ω)]; congr 1; ring
  refine ⟨hy_Q, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let g : Ω → ℝ := fun ω ↦ (Q.rnDeriv P ω).toReal * Real.log (max 1 (Q.rnDeriv P ω).toReal)
  let I_g : ℝ := ∫ ω, g ω ∂P
  have hIg_nn : 0 ≤ I_g := integral_nonneg fun ω ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (le_max_left 1 _))
  let α : ℝ := (ε / 3) / (I_g + 1)
  have hα_pos : 0 < α := div_pos (div_pos hε three_pos) (by linarith)
  have hα_Ig : α * I_g < ε / 3 := by
    have h1 : α * I_g = (ε / 3) * (I_g / (I_g + 1)) := by dsimp [α]; ring
    rw [h1]
    have hlt : I_g / (I_g + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith [div_pos hε three_pos]
  obtain ⟨C, hC⟩ := hy_exp α hα_pos
  let C' : ℝ := max C 0
  let δ : ℝ := (ε / 3) / (C' + 1)
  have hδ_pos : 0 < δ := div_pos (div_pos hε three_pos) (by linarith [le_max_right C 0])
  have hδ_C : δ * C' < ε / 3 := by
    have h1 : δ * C' = (ε / 3) * (C' / (C' + 1)) := by dsimp [δ]; ring
    rw [h1]
    have hlt : C' / (C' + 1) < 1 := (div_lt_one (by linarith [le_max_right C 0])).mpr (by linarith)
    nlinarith [div_pos hε three_pos]
  have hsq_ev : ∀ᶠ m in atTop, ∫ ω, y m ω ^ 2 ∂P < (ε / 3) * (4 * δ) := by
    have hlim := hy_sq_tendsto
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ((ε / 3) * (4 * δ)) (mul_pos (div_pos hε three_pos) (by positivity))
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    have hnm := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hnm
    exact hnm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsq_ev
  refine ⟨N, fun m hm ↦ ?_⟩
  have hQ_int_eq : ∫ ω, y m ω ∂Q = ∫ ω, (Q.rnDeriv P ω).toReal * y m ω ∂P := by
    have h1 := integral_rnDeriv_smul (f := y m) hQP
    simpa [smul_eq_mul] using h1.symm
  have hprod_int : Integrable (fun ω ↦ (Q.rnDeriv P ω).toReal * y m ω) P :=
    (integrable_toReal_rnDeriv_mul_iff hQP).mpr (hy_Q m)
  have hexp_int : Integrable (fun ω ↦ Real.exp (2 * y m ω / α)) P := (hC m).1
  have hdom_int : Integrable (fun ω ↦
      α * g ω + (4 * δ)⁻¹ * (y m ω ^ 2) + δ * Real.exp (2 * y m ω / α)) P :=
    ((hlog.const_mul α).add ((hy_sq_int m).const_mul (4 * δ)⁻¹)).add (hexp_int.const_mul δ)
  have hpt (ω : Ω) : (Q.rnDeriv P ω).toReal * y m ω ≤
      α * g ω + (4 * δ)⁻¹ * (y m ω ^ 2) + δ * Real.exp (2 * y m ω / α) := by
    have h1 := mul_le_alpha_mul_log_max_add_mul_exp
      (x := (Q.rnDeriv P ω).toReal) (y := y m ω) ENNReal.toReal_nonneg (hy_nn m ω) hα_pos
    have h2 : y m ω * Real.exp (y m ω / α) ≤
        (4 * δ)⁻¹ * (y m ω ^ 2) + δ * Real.exp (2 * y m ω / α) := by
      have hsq : Real.exp (y m ω / α) ^ 2 = Real.exp (2 * y m ω / α) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [← hsq, ← mul_le_mul_iff_right₀ (by positivity : 0 < 4 * δ)]
      have hinv : 4 * δ * ((4 * δ)⁻¹ * y m ω ^ 2 + δ * Real.exp (y m ω / α) ^ 2) =
          y m ω ^ 2 + 4 * δ ^ 2 * Real.exp (y m ω / α) ^ 2 := by
        field_simp [hδ_pos.ne']
      rw [hinv]
      nlinarith [sq_nonneg (y m ω - 2 * δ * Real.exp (y m ω / α))]
    linarith
  have hint_le : ∫ ω, (Q.rnDeriv P ω).toReal * y m ω ∂P ≤
      α * I_g + (4 * δ)⁻¹ * (∫ ω, y m ω ^ 2 ∂P) + δ * (∫ ω, Real.exp (2 * y m ω / α) ∂P) := by
    calc ∫ ω, (Q.rnDeriv P ω).toReal * y m ω ∂P
        ≤ ∫ ω, (α * g ω + (4 * δ)⁻¹ * (y m ω ^ 2) + δ * Real.exp (2 * y m ω / α)) ∂P :=
          integral_mono hprod_int hdom_int hpt
      _ = α * I_g + (4 * δ)⁻¹ * (∫ ω, y m ω ^ 2 ∂P) + δ * (∫ ω, Real.exp (2 * y m ω / α) ∂P) := by
          rw [integral_add (f := fun ω ↦ α * g ω + (4 * δ)⁻¹ * (y m ω ^ 2))
              (g := fun ω ↦ δ * Real.exp (2 * y m ω / α))
              ((hlog.const_mul α).add ((hy_sq_int m).const_mul _)) (hexp_int.const_mul _),
            integral_add (f := fun ω ↦ α * g ω) (g := fun ω ↦ (4 * δ)⁻¹ * (y m ω ^ 2))
              (hlog.const_mul α) ((hy_sq_int m).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have hterm2 : (4 * δ)⁻¹ * (∫ ω, y m ω ^ 2 ∂P) < ε / 3 := by
    have hlt := mul_lt_mul_of_pos_left (hN m hm) (inv_pos.mpr (by positivity : 0 < 4 * δ))
    have heq : (4 * δ)⁻¹ * ((ε / 3) * (4 * δ)) = ε / 3 := by field_simp [hδ_pos.ne']
    linarith
  have hterm3 : δ * (∫ ω, Real.exp (2 * y m ω / α) ∂P) < ε / 3 :=
    (mul_le_mul_of_nonneg_left ((hC m).2.trans (le_max_left C 0)) hδ_pos.le).trans_lt hδ_C
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hy_nn m)), hQ_int_eq]
  linarith

end Papers.arxiv_2501_02396

end
