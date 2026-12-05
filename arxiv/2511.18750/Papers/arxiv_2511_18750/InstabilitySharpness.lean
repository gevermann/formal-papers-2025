module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.OptimismRule
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.GaussianLinearForm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sharpness Counterexamples for the Bandit Instability Theorem

This module formalizes sharpness counterexamples demonstrating necessity of the key hypotheses
of `thm_Instability` (`arXiv:2511.18750v1`):

* `counterexample_instability_K_eq_one_stable`: for `K = 1` arm, all remaining hypotheses hold
  on standard normal rewards yet the policy is trivially stable at `T / 2` and `T`.
* `counterexample_instability_zero_variance_stable`: for `K = 2` and deterministic `0` rewards
  (`variance id ν = 0`), symmetric `ucb := m_a + 1 / √n_a` balances arm pulls within `1` and is
  stable at `T / 4` and `T`.
* `counterexample_instability_asymmetric_tie_stable`: for `K = 2` and standard normal rewards, an
  asymmetric measurable `(A2)`/`(A3)` rule breaking only `IsSymmetricUCB` is stable at `T / 4`
  and `T`.

## Main declarations

* `Papers.«arxiv-2511.18750».counterexample_instability_K_eq_one_stable`
* `Papers.«arxiv-2511.18750».counterexample_instability_zero_variance_stable`
* `Papers.«arxiv-2511.18750».counterexample_instability_asymmetric_tie_stable`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section EdgeCaseCounterexamples

private lemma iIndepFun_prod_fst {Ω₁ Ω₂ ι α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {f : ι → Ω₁ → α} (hf : iIndepFun f P₁) (hfm : ∀ i, Measurable (f i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ f i ω.1) (P₁.prod P₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmap : ∀ s : Set Ω₁, MeasurableSet s → (P₁.prod P₂) (Prod.fst ⁻¹' s) = P₁ s := fun s hs ↦ by
    rw [← Measure.map_apply measurable_fst hs, Measure.map_fst_prod, measure_univ, one_smul]
  have hEq : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i) =
      Prod.fst ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by ext; simp
  calc (P₁.prod P₂) (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i)
      = P₁ (⋂ i ∈ S, f i ⁻¹' sets i) :=
          hEq ▸ hmap _ (.biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage (hfm i))
    _ = ∏ i ∈ S, P₁ (f i ⁻¹' sets i) := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf S hsets
    _ = ∏ i ∈ S, (P₁.prod P₂) ((fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i) :=
        Finset.prod_congr rfl fun i hi ↦ (hmap _ ((hsets i hi).preimage (hfm i))).symm

private lemma iIndepFun_prod_snd {Ω₁ Ω₂ ι α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {g : ι → Ω₂ → α} (hg : iIndepFun g P₂)
    (hgm : ∀ i, Measurable (g i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ g i ω.2) (P₁.prod P₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmap : ∀ s : Set Ω₂, MeasurableSet s → (P₁.prod P₂) (Prod.snd ⁻¹' s) = P₂ s := fun s hs ↦ by
    rw [← Measure.map_apply measurable_snd hs, Measure.map_snd_prod, measure_univ, one_smul]
  have hEq : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ g i ω.2) ⁻¹' sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ S, g i ⁻¹' sets i) := by ext; simp
  calc (P₁.prod P₂) (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ g i ω.2) ⁻¹' sets i)
      = P₂ (⋂ i ∈ S, g i ⁻¹' sets i) :=
          hEq ▸ hmap _ (.biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage (hgm i))
    _ = ∏ i ∈ S, P₂ (g i ⁻¹' sets i) := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hg S hsets
    _ = ∏ i ∈ S, (P₁.prod P₂) ((fun ω : Ω₁ × Ω₂ ↦ g i ω.2) ⁻¹' sets i) :=
        Finset.prod_congr rfl fun i hi ↦ (hmap _ ((hsets i hi).preimage (hgm i))).symm

private lemma bandit_space_witness (K : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K),
      (∀ b j, Measurable (tape b j)) ∧ (∀ s, Measurable (tie s)) ∧
      (∀ b j, HasLaw (tape b j) ν P) ∧ (∀ s, HasLaw (tie s) (unifPermMeasure K) P) ∧
      iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P ∧ iIndepFun tie P ∧
      Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
        (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P := by
  let Ω₁ := Fin K × ℕ → ℝ
  let Ω₂ := ℕ → TiePriority K
  let Ω := Ω₁ × Ω₂
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ ↦ ν
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ ↦ unifPermMeasure K
  let P : Measure Ω := P₁.prod P₂
  let tape : Fin K → ℕ → Ω → ℝ := fun b j ω ↦ ω.1 (b, j)
  let tie : ℕ → Ω → TiePriority K := fun s ω ↦ ω.2 s
  have htape_m : ∀ b j, Measurable (tape b j) :=
    fun b j ↦ (measurable_pi_apply (b, j)).comp measurable_fst
  have htie_m : ∀ s, Measurable (tie s) := fun s ↦ (measurable_pi_apply s).comp measurable_snd
  have htape_law : ∀ b j, HasLaw (tape b j) ν P := fun b j ↦
    ⟨(htape_m b j).aemeasurable, by
      change P.map ((fun x : Ω₁ ↦ x (b, j)) ∘ Prod.fst) = ν
      rw [← Measure.map_map (measurable_pi_apply (b, j)) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P := fun s ↦
    ⟨(htie_m s).aemeasurable, by
      change P.map ((fun y : Ω₂ ↦ y s) ∘ Prod.snd) = unifPermMeasure K
      rw [← Measure.map_map (measurable_pi_apply s) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have ht1 := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin K × ℕ ↦ ν)
  have ht2 := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ unifPermMeasure K)
  have hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P := by
    have hind : IndepFun (Prod.snd : Ω → Ω₂) (Prod.fst : Ω → Ω₁) P :=
      (@indepFun_prod Ω₁ Ω₂ _ _ P₁ P₂ _ _ Ω₁ Ω₂ _ _ id id measurable_id measurable_id).symm
    rw [IndepFun_iff_Indep] at hind
    refine indep_of_indep_of_le hind (iSup_le fun s ↦ ?_) (iSup_le fun p ↦ ?_)
    · change MeasurableSpace.comap ((fun y : Ω₂ ↦ y s) ∘ Prod.snd) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply s))
    · change MeasurableSpace.comap ((fun x : Ω₁ ↦ x p) ∘ Prod.fst) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply p))
  exact ⟨Ω, inferInstance, P, inferInstance, tape, tie, htape_m, htie_m, htape_law, htie_law,
    iIndepFun_prod_fst ht1 measurable_pi_apply, iIndepFun_prod_snd ht2 measurable_pi_apply,
    hjoint_indep⟩

private lemma isStableBandit_of_ratio_ae_bound {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {nPull : ℕ → Fin K → Ω → ℕ}
    {nStar : Fin K → ℕ → ℝ} (hnStar : ∀ a, Tendsto (nStar a) atTop atTop)
    {G : ℕ → Set Ω} (hG : Tendsto (fun T ↦ P.real (G T)ᶜ) atTop (𝓝 0))
    {C : ℝ} (hbound : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ G T, ∀ a : Fin K,
      |(nPull T a ω : ℝ) / nStar a T - 1| ≤ C / (T : ℝ)) :
    IsStableBandit P nPull := by
  refine (isStableBandit_iff _ _).mpr ⟨nStar, hnStar, fun a ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hdiv : Tendsto (fun T : ℕ ↦ C / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hbound, hdiv.eventually (eventually_lt_nhds hε)] with T hT hCT
  exact measureReal_mono fun ω hω hωG ↦ not_le_of_gt ((hT ω hωG a).trans_lt hCT) hω

private lemma pullCount_runOptimismAct_add_of_step {K : ℕ} [NeZero K] {Ω : Type*}
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} {T : ℕ}
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K} {ω : Ω}
    {t₀ d : ℕ} {a₀ : Fin K}
    (hstep : ∀ s, s < d →
      pullCount (runOptimismAct ucb T tape tie) a₀ (t₀ + s) ω =
        pullCount (runOptimismAct ucb T tape tie) a₀ t₀ ω + s →
      (∀ b : Fin K, b ≠ a₀ →
        pullCount (runOptimismAct ucb T tape tie) b (t₀ + s) ω =
          pullCount (runOptimismAct ucb T tape tie) b t₀ ω) →
      runOptimismAct ucb T tape tie (t₀ + s) ω = a₀) :
    pullCount (runOptimismAct ucb T tape tie) a₀ (t₀ + d) ω =
      pullCount (runOptimismAct ucb T tape tie) a₀ t₀ ω + d ∧
    ∀ b : Fin K, b ≠ a₀ →
      pullCount (runOptimismAct ucb T tape tie) b (t₀ + d) ω =
        pullCount (runOptimismAct ucb T tape tie) b t₀ ω := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨h0, hb⟩ := ih fun s hs ↦ hstep s (hs.trans (Nat.lt_succ_self d))
    have hact := hstep d (Nat.lt_succ_self d) h0 hb
    refine ⟨?_, fun b hne ↦ ?_⟩
    · simp only [← add_assoc, pullCount_succ, hact, ↓reduceIte, h0]
    · simp only [← add_assoc, pullCount_succ, hact, hne.symm, ↓reduceIte, hb b hne]

/-- **Sharpness counterexample for `2 ≤ K` (`K = 1`)**: when `K = 1`, all remaining hypotheses
of `thm_Instability` hold on standard normal rewards, yet the policy is trivially stable both at
`T / 2` and at `T`. -/
theorem counterexample_instability_K_eq_one_stable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (ucb : ℕ → Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℕ) → ℝ)
      (tape : Fin 1 → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority 1),
      HasSubgaussianMGF (fun x ↦ x - 0) 1 ν ∧ 0 < √(variance id ν) ∧
      IsMeasurableUCB ucb ∧ IsSymmetricUCB ucb ∧ IsHorizonIndepUCB ucb ∧
      IsNonPulledAntitone ucb ∧ HasTailSandwich ucb 1 1 1 ∧
      (∀ s, Measurable (tie s)) ∧ (∀ b j, HasLaw (tape b j) ν P) ∧
      (∀ s, HasLaw (tie s) (unifPermMeasure 1) P) ∧
      iIndepFun (fun p : Fin 1 × ℕ ↦ tape p.1 p.2) P ∧ iIndepFun tie P ∧
      Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
        (⨆ p : Fin 1 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P ∧
      Tendsto (fun T ↦ P.real (tailEvent 1 T
        (fun T' a t ω ↦ pullCount (runOptimismAct ucb T' tape tie) a t ω))ᶜ) atTop (𝓝 0) ∧
      IsStableBandit P
        (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a (T / (2 * 1)) ω) ∧
      IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a T ω) := by
  obtain ⟨Ω, _, P, _, tape, tie, _, htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint⟩ :=
    bandit_space_witness 1 (gaussianReal 0 1)
  let ucb : ℕ → Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℕ) → ℝ := fun _ a m n ↦ m a + 1 / √(n a : ℝ)
  have hwit := gaussianLinearForm_stdNormal_witness
  have hpc_eq : ∀ T (a : Fin 1) t ω, pullCount (runOptimismAct ucb T tape tie) a t ω = t := by
    intro T a t ω
    have hsum := sum_pullCount (runOptimismAct ucb T tape tie) t ω
    rw [Fin.sum_univ_one] at hsum
    rwa [Subsingleton.elim a 0]
  refine ⟨Ω, inferInstance, P, inferInstance, gaussianReal 0 1, inferInstance, ucb, tape, tie,
    by simpa only [sub_zero] using (show HasSubgaussianMGF (fun x : ℝ ↦ x) 1 _ from hwit.1),
    by simp [hwit.2.1],
    (isMeasurableUCB_iff _).mpr fun _ a _ ↦ (measurable_pi_apply a).add_const _,
    (isSymmetricUCB_iff _).mpr fun _ σ a m n ↦ by simp [ucb],
    (isHorizonIndepUCB_iff _).mpr fun _ _ _ _ _ ↦ rfl,
    (isNonPulledAntitone_iff _).mpr fun _ a b _ _ _ hba _ _ hma ↦ by
      simp [ucb, Function.update_of_ne hba.symm, hma],
    (hasTailSandwich_iff _ _ _ _).mpr fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
    htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hbot : (tailEvent 1 T
        (fun T' a t ω ↦ pullCount (runOptimismAct ucb T' tape tie) a t ω))ᶜ = ∅ := by
      ext ω
      simp only [Set.mem_compl_iff, tailEvent_iff, hpc_eq, Fin.forall_fin_one,
        Set.mem_empty_iff_false, iff_false, not_not]
      have h1 : (T : ℝ) / 4 ≤ ((T / 2 : ℕ) : ℝ) := by
        have hlt : (T : ℝ) < (((T / 2 : ℕ) : ℝ) + 1) * 2 := by
          exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ T (by decide : 0 < 2))
        have h2 : (1 : ℝ) ≤ (T / 2 : ℕ) := by exact_mod_cast Nat.div_pos hT (by decide)
        linarith
      have h2 : ((T / 2 : ℕ) : ℝ) ≤ 3 * (T : ℝ) / 4 := by
        have hle : ((T / 2 : ℕ) : ℝ) * 2 ≤ (T : ℝ) := by exact_mod_cast Nat.div_mul_le_self T 2
        linarith
      norm_num
      exact ⟨h1, h2⟩
    simp [hbot]
  · refine (isStableBandit_iff _ _).mpr ⟨fun _ T ↦ ((T / 2 : ℕ) : ℝ),
      fun _ ↦ tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop two_ne_zero),
      fun a ε hε ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hp : (0 : ℝ) < ((T / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hT (by decide))
    have hbot : {ω | ε ≤ |(pullCount (runOptimismAct ucb T tape tie) a (T / (2 * 1)) ω : ℝ) /
        ((T / 2 : ℕ) : ℝ) - 1|} = ∅ := by
      ext ω; simp [hpc_eq, div_self hp.ne', hε]
    simp [hbot]
  · refine (isStableBandit_iff _ _).mpr ⟨fun _ T ↦ (T : ℝ),
      fun _ ↦ tendsto_natCast_atTop_atTop,
      fun a ε hε ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hbot : {ω | ε ≤ |(pullCount (runOptimismAct ucb T tape tie) a T ω : ℝ) / (T : ℝ) - 1|} =
        ∅ := by
      ext ω; simp [hpc_eq, div_self hp.ne', hε]
    simp [hbot]

/-- **Sharpness counterexample for `0 < √(variance id ν)` (`Var = 0`)**: on deterministic `0`
rewards (`ν = Measure.dirac 0`), all other hypotheses of `thm_Instability` hold with `K = 2`, yet
symmetric `ucb := m_a + 1 / √n_a` balances arm pulls within `1` and is stable at both `T / 4` and
`T`. -/
theorem counterexample_instability_zero_variance_stable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (ucb : ℕ → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℕ) → ℝ)
      (tape : Fin 2 → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority 2),
      HasSubgaussianMGF (fun x ↦ x - 0) 1 ν ∧ variance id ν = 0 ∧
      IsMeasurableUCB ucb ∧ IsSymmetricUCB ucb ∧ IsHorizonIndepUCB ucb ∧
      IsNonPulledAntitone ucb ∧ HasTailSandwich ucb 1 1 1 ∧
      (∀ s, Measurable (tie s)) ∧ (∀ b j, HasLaw (tape b j) ν P) ∧
      (∀ s, HasLaw (tie s) (unifPermMeasure 2) P) ∧
      iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P ∧ iIndepFun tie P ∧
      Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
        (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P ∧
      Tendsto (fun T ↦ P.real (tailEvent 2 T
        (fun T' a t ω ↦ pullCount (runOptimismAct ucb T' tape tie) a t ω))ᶜ) atTop (𝓝 0) ∧
      IsStableBandit P
        (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a (T / (2 * 2)) ω) ∧
      IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a T ω) := by
  obtain ⟨Ω, _, P, _, tape, tie, _, htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint⟩ :=
    bandit_space_witness 2 (Measure.dirac (0 : ℝ))
  let ucb : ℕ → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℕ) → ℝ := fun _ a m n ↦ m a + 1 / √(n a : ℝ)
  have hsubG : HasSubgaussianMGF (fun x ↦ x - 0) 1 (Measure.dirac (0 : ℝ)) := by
    refine ⟨fun t ↦ integrable_dirac (by simp), fun t ↦ ?_⟩
    simp only [mgf, integral_dirac, sub_zero, mul_zero, Real.exp_zero]
    exact Real.one_le_exp (by positivity)
  let G : Set Ω := {ω | ∀ b : Fin 2, ∀ j : ℕ, tape b j ω = 0}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    change ∀ᵐ ω ∂P, ∀ (b : Fin 2) (j : ℕ), tape b j ω = 0
    rw [ae_all_iff]; intro b; rw [ae_all_iff]; intro j
    have hne0 : P {ω | tape b j ω ≠ 0} = 0 := by
      have hm := (htape_law b j).aemeasurable
      rw [show {ω | tape b j ω ≠ 0} = tape b j ⁻¹' ({0}ᶜ) from rfl]
      have hmap : P.map (tape b j) ({0}ᶜ) = Measure.dirac (0 : ℝ) ({0}ᶜ) := by
        rw [(htape_law b j).map_eq]
      rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton 0).compl] at hmap
      simpa using hmap
    exact ae_iff.mpr (by simpa [ne_eq, not_not] using hne0)
  have hG_compl : P.real Gᶜ = 0 := by
    change (P {ω | ω ∉ G}).toReal = 0
    rw [ae_iff.mp hG_ae, ENNReal.toReal_zero]
  have hucb : ∀ T' a' m' n', ucb T' a' m' n' = m' a' + 1 / √(n' a' : ℝ) := fun _ _ _ _ ↦ rfl
  have hbal : ∀ T ω, ω ∈ G → ∀ t, 2 ≤ t →
      pullCount (runOptimismAct ucb T tape tie) 0 t ω ≤
        pullCount (runOptimismAct ucb T tape tie) 1 t ω + 1 ∧
      pullCount (runOptimismAct ucb T tape tie) 1 t ω ≤
        pullCount (runOptimismAct ucb T tape tie) 0 t ω + 1 := by
    intro T ω hω t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction d with
    | zero =>
      have h0 := pullCount_runOptimismAct_at_K ucb T tape tie 0 ω
      have h1 := pullCount_runOptimismAct_at_K ucb T tape tie 1 ω
      rw [zero_add, h0, h1]
      omega
    | succ d ih =>
      obtain ⟨h01, h10⟩ := ih (by omega)
      let act := runOptimismAct ucb T tape tie
      change pullCount act 0 (d + 2) ω ≤ pullCount act 1 (d + 2) ω + 1 at h01
      change pullCount act 1 (d + 2) ω ≤ pullCount act 0 (d + 2) ω + 1 at h10
      have hm_zero : ∀ b t', empMean tape act b t' ω = 0 := fun b t' ↦ by
        rw [empMean_def, tapeMean_def]
        split_ifs
        · rfl
        · simp [tapeSum_def, hω b]
      have hpos : ∀ b, 0 < pullCount act b (d + 2) ω :=
        fun b ↦ pullCount_runOptimismAct_pos_of_le ucb T tape tie (by omega) b ω
      change pullCount act 0 (d + 1 + 2) ω ≤ pullCount act 1 (d + 1 + 2) ω + 1 ∧
        pullCount act 1 (d + 1 + 2) ω ≤ pullCount act 0 (d + 1 + 2) ω + 1
      rw [Nat.add_right_comm d 1 2]
      rcases lt_trichotomy (pullCount act 0 (d + 2) ω) (pullCount act 1 (d + 2) ω) with
          hlt | heq | hgt
      · have hact0 : act (d + 2) ω = 0 := by
          refine runOptimismAct_eq_of_strictMax ucb T tape tie (by omega) fun b hb ↦ ?_
          have hb1 : b = 1 := by omega
          subst hb1
          change ucb T 1 (fun c ↦ empMean tape act c (d + 2) ω)
              (fun c ↦ pullCount act c (d + 2) ω) <
            ucb T 0 (fun c ↦ empMean tape act c (d + 2) ω)
              (fun c ↦ pullCount act c (d + 2) ω)
          simp only [hucb, hm_zero, zero_add]
          exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos 0)))
            (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hlt))
        have h0_s : pullCount act 0 (d + 2 + 1) ω = pullCount act 0 (d + 2) ω + 1 := by
          rw [pullCount_succ, ite_eq_left_iff.mpr fun hne ↦ absurd hact0 hne]
        have h1_s : pullCount act 1 (d + 2 + 1) ω = pullCount act 1 (d + 2) ω := by
          rw [pullCount_succ, ite_eq_right_iff.mpr fun heq ↦ by rw [hact0] at heq; cases heq]
        omega
      · have hsum1 : pullCount act 0 (d + 2 + 1) ω + pullCount act 1 (d + 2 + 1) ω =
            pullCount act 0 (d + 2) ω + pullCount act 1 (d + 2) ω + 1 := by
          have h1 := sum_pullCount act (d + 2) ω
          have h2 := sum_pullCount act (d + 2 + 1) ω
          simp only [Fin.sum_univ_two] at h1 h2; omega
        have hm0 : pullCount act 0 (d + 2) ω ≤ pullCount act 0 (d + 2 + 1) ω :=
          pullCount_mono act 0 (Nat.le_succ (d + 2)) ω
        have hm1 : pullCount act 1 (d + 2) ω ≤ pullCount act 1 (d + 2 + 1) ω :=
          pullCount_mono act 1 (Nat.le_succ (d + 2)) ω
        omega
      · have hact1 : act (d + 2) ω = 1 := by
          refine runOptimismAct_eq_of_strictMax ucb T tape tie (by omega) fun b hb ↦ ?_
          have hb0 : b = 0 := by omega
          subst hb0
          change ucb T 0 (fun c ↦ empMean tape act c (d + 2) ω)
              (fun c ↦ pullCount act c (d + 2) ω) <
            ucb T 1 (fun c ↦ empMean tape act c (d + 2) ω)
              (fun c ↦ pullCount act c (d + 2) ω)
          simp only [hucb, hm_zero, zero_add]
          exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos 1)))
            (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hgt))
        have h0_s : pullCount act 0 (d + 2 + 1) ω = pullCount act 0 (d + 2) ω := by
          rw [pullCount_succ, ite_eq_right_iff.mpr fun heq ↦ by rw [hact1] at heq; cases heq]
        have h1_s : pullCount act 1 (d + 2 + 1) ω = pullCount act 1 (d + 2) ω + 1 := by
          rw [pullCount_succ, ite_eq_left_iff.mpr fun hne ↦ absurd hact1 hne]
        omega
  have hdev_le : ∀ T ω, ω ∈ G → ∀ t, 2 ≤ t → ∀ a : Fin 2,
      |(pullCount (runOptimismAct ucb T tape tie) a t ω : ℝ) - (t : ℝ) / 2| ≤ 1 / 2 := by
    intro T ω hω t ht a
    obtain ⟨h01, h10⟩ := hbal T ω hω t ht
    have hsum : pullCount (runOptimismAct ucb T tape tie) 0 t ω +
        pullCount (runOptimismAct ucb T tape tie) 1 t ω = t := by
      have hs := sum_pullCount (runOptimismAct ucb T tape tie) t ω
      simp only [Fin.sum_univ_two] at hs
      exact hs
    have ha_le : (pullCount (runOptimismAct ucb T tape tie) a t ω : ℝ) ≤ (t : ℝ) / 2 + 1 / 2 := by
      have ha_nat : 2 * pullCount (runOptimismAct ucb T tape tie) a t ω ≤ t + 1 := by
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> omega
      have ha_real : (2 : ℝ) * (pullCount (runOptimismAct ucb T tape tie) a t ω : ℝ) ≤
          (t : ℝ) + 1 := by exact_mod_cast ha_nat
      linarith
    have ha_ge : (t : ℝ) / 2 - 1 / 2 ≤ (pullCount (runOptimismAct ucb T tape tie) a t ω : ℝ) := by
      have ha_nat : t ≤ 2 * pullCount (runOptimismAct ucb T tape tie) a t ω + 1 := by
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> omega
      have ha_real : (t : ℝ) ≤ 2 * (pullCount (runOptimismAct ucb T tape tie) a t ω : ℝ) + 1 := by
        exact_mod_cast ha_nat
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨Ω, inferInstance, P, inferInstance, Measure.dirac 0, inferInstance, ucb, tape, tie,
    hsubG, variance_dirac 0,
    (isMeasurableUCB_iff _).mpr fun _ a _ ↦ (measurable_pi_apply a).add_const _,
    (isSymmetricUCB_iff _).mpr fun _ σ a m n ↦ by simp [ucb],
    (isHorizonIndepUCB_iff _).mpr fun _ _ _ _ _ ↦ rfl,
    (isNonPulledAntitone_iff _).mpr fun _ a b _ _ _ hba _ _ hma ↦ by
      simp [ucb, Function.update_of_ne hba.symm, hma],
    (hasTailSandwich_iff _ _ _ _).mpr fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
    htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 16] with T hT
    rw [← hG_compl]
    refine measureReal_mono fun ω hω hωG ↦ ?_
    simp only [Set.mem_compl_iff, tailEvent_iff, not_forall, not_and_or, not_le] at hω
    rcases hω with ⟨a, hlt | hgt⟩
    · rw [show T / (2 * 2) = T / 4 from rfl] at hlt
      have hdev := (abs_le.mp (hdev_le T ω hωG (T / 4) (by omega) a)).1
      have hT_r : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hdiv_ge : (T : ℝ) / 4 - 1 ≤ ((T / 4 : ℕ) : ℝ) := by
        have hlt_r : (T : ℝ) < (((T / 4 : ℕ) : ℝ) + 1) * 4 := by
          exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ T (by decide : 0 < 4))
        linarith
      norm_num at hlt
      linarith
    · rw [show T / (2 * 2) = T / 4 from rfl] at hgt
      have hdev := (abs_le.mp (hdev_le T ω hωG (T / 4) (by omega) a)).2
      have hT_r : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hdiv_le : ((T / 4 : ℕ) : ℝ) ≤ (T : ℝ) / 4 := by
        have hle_r : ((T / 4 : ℕ) : ℝ) * 4 ≤ (T : ℝ) := by exact_mod_cast Nat.div_mul_le_self T 4
        linarith
      norm_num at hgt
      linarith
  · refine isStableBandit_of_ratio_ae_bound (nStar := fun _ T ↦ ((T / 4 : ℕ) : ℝ) / 2)
      (fun _ ↦ (tendsto_natCast_atTop_atTop.comp
        (Nat.tendsto_div_const_atTop (by decide))).atTop_div_const (by norm_num))
      (G := fun _ ↦ G) (by simp [hG_compl]) (C := 8) ?_
    filter_upwards [eventually_ge_atTop 8] with T hT ω hω a
    have hm_ge : (T : ℝ) / 8 ≤ ((T / 4 : ℕ) : ℝ) := by
      have h1 : 1 ≤ T / 4 := Nat.div_pos (by omega) (by decide)
      have h2 : T < 4 * (T / 4 + 1) := Nat.lt_mul_div_succ T (by decide)
      have h3 : T ≤ 8 * (T / 4) := by omega
      have h3r : (T : ℝ) ≤ 8 * ((T / 4 : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    have hm_pos : (0 : ℝ) < ((T / 4 : ℕ) : ℝ) / 2 := by
      have : (0 : ℝ) < (T : ℝ) / 8 := by positivity
      linarith
    have hdev := hdev_le T ω hω (T / 4) (by omega) a
    rw [show (pullCount (runOptimismAct ucb T tape tie) a (T / (2 * 2)) ω : ℝ) /
        (((T / 4 : ℕ) : ℝ) / 2) - 1 =
        ((pullCount (runOptimismAct ucb T tape tie) a (T / 4) ω : ℝ) -
          ((T / 4 : ℕ) : ℝ) / 2) / (((T / 4 : ℕ) : ℝ) / 2) by
      rw [sub_div, div_self hm_pos.ne']]
    rw [abs_div, abs_of_pos hm_pos]
    calc |(pullCount (runOptimismAct ucb T tape tie) a (T / 4) ω : ℝ) - ((T / 4 : ℕ) : ℝ) / 2| /
          (((T / 4 : ℕ) : ℝ) / 2)
        ≤ (1 / 2) / (((T / 4 : ℕ) : ℝ) / 2) := div_le_div_of_nonneg_right hdev hm_pos.le
      _ = 1 / ((T / 4 : ℕ) : ℝ) := by field_simp
      _ ≤ 1 / ((T : ℝ) / 8) := one_div_le_one_div_of_le (by positivity) hm_ge
      _ = 8 / (T : ℝ) := by ring
  · refine isStableBandit_of_ratio_ae_bound (nStar := fun _ T ↦ (T : ℝ) / 2)
      (fun _ ↦ tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
      (G := fun _ ↦ G) (by simp [hG_compl]) (C := 1) ?_
    filter_upwards [eventually_ge_atTop 2] with T hT ω hω a
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdev := hdev_le T ω hω T hT a
    rw [show (pullCount (runOptimismAct ucb T tape tie) a T ω : ℝ) / ((T : ℝ) / 2) - 1 =
        ((pullCount (runOptimismAct ucb T tape tie) a T ω : ℝ) - (T : ℝ) / 2) / ((T : ℝ) / 2) by
      rw [sub_div, div_self (by positivity)]]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (T : ℝ) / 2)]
    calc |(pullCount (runOptimismAct ucb T tape tie) a T ω : ℝ) - (T : ℝ) / 2| / ((T : ℝ) / 2)
        ≤ (1 / 2) / ((T : ℝ) / 2) := div_le_div_of_nonneg_right hdev (by positivity)
      _ = 1 / (T : ℝ) := by field_simp

/-- **Sharpness counterexample for `IsSymmetricUCB` (asymmetric optimism rule)**: with `K = 2`
and standard normal rewards, an asymmetric measurable `(A2)`/`(A3)` rule breaking only
`IsSymmetricUCB` is stable both at `T / 4` (`n*_{0,T/4} = 7T/32`, `n*_{1,T/4} = T/32`) and at `T`
(`n*_{0,T} = 15T/16`, `n*_{1,T} = T/16`). -/
theorem counterexample_instability_asymmetric_tie_stable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (ucb : ℕ → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℕ) → ℝ)
      (tape : Fin 2 → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority 2),
      HasSubgaussianMGF (fun x ↦ x - 0) 1 ν ∧ 0 < √(variance id ν) ∧
      IsMeasurableUCB ucb ∧ ¬ IsSymmetricUCB ucb ∧ IsNonPulledAntitone ucb ∧
      HasTailSandwich ucb 1 1 16 ∧
      (∀ s, Measurable (tie s)) ∧ (∀ b j, HasLaw (tape b j) ν P) ∧
      (∀ s, HasLaw (tie s) (unifPermMeasure 2) P) ∧
      iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P ∧ iIndepFun tie P ∧
      Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
        (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P ∧
      IsStableBandit P
        (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a (T / (2 * 2)) ω) ∧
      IsStableBandit P (fun T a ω ↦ pullCount (runOptimismAct ucb T tape tie) a T ω) := by
  obtain ⟨Ω, _, P, _, tape, tie, _, htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint⟩ :=
    bandit_space_witness 2 (gaussianReal 0 1)
  let ucb : ℕ → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℕ) → ℝ := fun T a m n ↦
    m a + 1 / √(n a : ℝ) +
      if a = 0 then (if n 0 < T - T / 16 ∧ n 1 < T / 16 then (T : ℝ) else 0)
      else (if n 1 < T / 32 then 2 * (T : ℝ) else if n 1 < T / 16 then (T : ℝ) / 2 else 0)
  have hucb : ∀ T a m n, ucb T a m n = m a + 1 / √(n a : ℝ) +
      if a = 0 then (if n 0 < T - T / 16 ∧ n 1 < T / 16 then (T : ℝ) else 0)
      else (if n 1 < T / 32 then 2 * (T : ℝ) else if n 1 < T / 16 then (T : ℝ) / 2 else 0) :=
    fun _ _ _ _ ↦ rfl
  have hwit := gaussianLinearForm_stdNormal_witness
  have hmeas_ucb : IsMeasurableUCB ucb :=
    (isMeasurableUCB_iff _).mpr fun _ a _ ↦ ((measurable_pi_apply a).add_const _).add_const _
  have hnot_sym : ¬ IsSymmetricUCB ucb := by
    intro hsym
    have h := (isSymmetricUCB_iff _).mp hsym 64 (Equiv.swap 0 1) 0 0 (fun _ ↦ 1)
    have h1 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by decide
    simp only [ucb, h1, Function.comp_apply, Pi.zero_apply] at h
    norm_num at h
  have hanti_ucb : IsNonPulledAntitone ucb := by
    refine (isNonPulledAntitone_iff _).mpr fun T a b m m' n hba _ _ hma ↦ ?_
    rw [hucb, hucb, hma]
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    have hne10 : (1 : Fin 2) ≠ 0 := by decide
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hba
    · simp only [↓reduceIte, Function.update_of_ne hne01, Function.update_self]
      gcongr
      split_ifs with h1 h2 h2 <;> try linarith
      exact absurd ⟨h1.1, Nat.lt_of_succ_lt h1.2⟩ h2
    · simp only [hne10, ↓reduceIte, Function.update_of_ne hne10, le_rfl]
    · exact absurd rfl hba
  have hsw_ucb : HasTailSandwich ucb 1 1 16 := by
    refine (hasTailSandwich_iff _ _ _ _).mpr fun T hT a m n n₀ hn₀ hle _ _ ↦ ?_
    have hn1_ge : T / 16 ≤ n 1 := by
      have h1 : ((T / 16 : ℕ) : ℝ) ≤ (T : ℝ) / 16 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self T 16
      have h2 : (T : ℝ) / 16 ≤ (n 1 : ℝ) := by
        have := (hn₀ 1).1
        have : (n₀ 1 : ℝ) ≤ (n 1 : ℝ) := Nat.cast_le.mpr (hle 1)
        linarith [show (T : ℝ) / (4 * ((2 : ℕ) : ℝ) ^ 2) = (T : ℝ) / 16 by norm_num]
      exact Nat.cast_le.mp (h1.trans h2)
    have hnot1 : ¬ n 1 < T / 16 := not_lt.mpr hn1_ge
    have hnot2 : ¬ n 1 < T / 32 := not_lt.mpr ((Nat.div_le_div_left (by decide) (by decide)).trans
      hn1_ge)
    rw [hucb]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte, hnot1, and_false, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    · simp only [ha, ↓reduceIte, hnot2, hnot1, add_zero]
      exact ⟨le_rfl, le_rfl⟩
  let GoodT : ℕ → Set Ω := fun T ↦ {ω | ∀ b : Fin 2, ∀ j < T, |tape b j ω| < (T : ℝ) / 8}
  have hGood_lim : Tendsto (fun T : ℕ ↦ P.real (GoodT T)ᶜ) atTop (𝓝 0) := by
    have hlim_ub : Tendsto (fun T : ℕ ↦ 4 * ((T : ℝ) * Real.exp (-(T : ℝ)))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp
        tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun T : ℕ ↦ (T : ℝ) * Real.exp (-(T : ℝ))) atTop (𝓝 0) :=
        h1.congr fun T ↦ by simp [Real.rpow_one]
      simpa using h2.const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 128] with T hT
    have hT_r : (128 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hsub_u : (GoodT T)ᶜ ⊆
        ⋃ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ Finset.range T,
          {ω | (T : ℝ) / 8 ≤ |tape p.1 p.2 ω|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, GoodT, Set.mem_ofPred_eq, not_forall, not_lt] at hω
      rcases hω with ⟨b, j, hj, hle⟩
      exact Set.mem_iUnion₂.mpr
        ⟨(b, j), Finset.mem_product.mpr ⟨Finset.mem_univ b, Finset.mem_range.mpr hj⟩, hle⟩
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ Finset.range T,
        P.real {ω | (T : ℝ) / 8 ≤ |tape p.1 p.2 ω|} ≤ 2 * Real.exp (-(T : ℝ)) := by
      intro p _
      have hmap : P.real {ω | (T : ℝ) / 8 ≤ |tape p.1 p.2 ω|} =
          (gaussianReal 0 1).real {x : ℝ | (T : ℝ) / 8 ≤ |x|} := by
        rw [← (htape_law p.1 p.2).map_eq, Measure.real_def, Measure.real_def,
          Measure.map_apply_of_aemeasurable (htape_law p.1 p.2).aemeasurable
            (measurableSet_le measurable_const continuous_abs.measurable)]
        rfl
      rw [hmap]
      refine (hwit.2.2 ((T : ℝ) / 8) (by positivity)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith
    calc P.real (GoodT T)ᶜ
        ≤ P.real (⋃ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ Finset.range T,
            {ω | (T : ℝ) / 8 ≤ |tape p.1 p.2 ω|}) :=
          measureReal_mono hsub_u (measure_ne_top P _)
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ Finset.range T,
            P.real {ω | (T : ℝ) / 8 ≤ |tape p.1 p.2 ω|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ Finset.range T, 2 * Real.exp (-(T : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 4 * ((T : ℝ) * Real.exp (-(T : ℝ))) := by
          simp [Finset.sum_const, Finset.card_product]; ring
  have htraj : ∀ T, 64 ≤ T → ∀ ω ∈ GoodT T,
      pullCount (runOptimismAct ucb T tape tie) 0 (T / 4) ω = T / 4 - T / 32 ∧
      pullCount (runOptimismAct ucb T tape tie) 1 (T / 4) ω = T / 32 ∧
      pullCount (runOptimismAct ucb T tape tie) 0 T ω = T - T / 16 ∧
      pullCount (runOptimismAct ucb T tape tie) 1 T ω = T / 16 := by
    intro T hT ω hω
    let act := runOptimismAct ucb T tape tie
    have hucb0 (t : ℕ) :
        ucb T 0 (fun c ↦ empMean tape act c t ω) (fun c ↦ pullCount act c t ω) =
        empMean tape act 0 t ω + 1 / √(pullCount act 0 t ω : ℝ) +
          if pullCount act 0 t ω < T - T / 16 ∧ pullCount act 1 t ω < T / 16
          then (T : ℝ) else 0 := by
      change empMean tape act 0 t ω + 1 / √(pullCount act 0 t ω : ℝ) +
          (if (0 : Fin 2) = 0 then
            if pullCount act 0 t ω < T - T / 16 ∧ pullCount act 1 t ω < T / 16
            then (T : ℝ) else 0
          else if pullCount act 1 t ω < T / 32 then 2 * (T : ℝ)
            else if pullCount act 1 t ω < T / 16 then (T : ℝ) / 2 else 0) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hucb1 (t : ℕ) :
        ucb T 1 (fun c ↦ empMean tape act c t ω) (fun c ↦ pullCount act c t ω) =
        empMean tape act 1 t ω + 1 / √(pullCount act 1 t ω : ℝ) +
          if pullCount act 1 t ω < T / 32 then 2 * (T : ℝ)
          else if pullCount act 1 t ω < T / 16 then (T : ℝ) / 2 else 0 := by
      change empMean tape act 1 t ω + 1 / √(pullCount act 1 t ω : ℝ) +
          (if (1 : Fin 2) = 0 then
            if pullCount act 0 t ω < T - T / 16 ∧ pullCount act 1 t ω < T / 16
            then (T : ℝ) else 0
          else if pullCount act 1 t ω < T / 32 then 2 * (T : ℝ)
            else if pullCount act 1 t ω < T / 16 then (T : ℝ) / 2 else 0) = _
      rw [ite_eq_right_iff.mpr fun h : (1 : Fin 2) = 0 ↦ absurd h (by decide)]
    have hmean_lt : ∀ t ≤ T, ∀ b : Fin 2, |empMean tape act b t ω| < (T : ℝ) / 8 := by
      intro t ht b
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      rw [empMean_def, tapeMean_def]
      split_ifs with h0
      · simpa [h0] using div_pos hT_pos (by norm_num : (0 : ℝ) < 8)
      · have hpos : 0 < pullCount act b t ω := Nat.pos_of_ne_zero h0
        have hle_T : pullCount act b t ω ≤ T := (pullCount_le act b t ω).trans ht
        rw [tapeSum_def, abs_mul, abs_inv, abs_of_pos (Nat.cast_pos.mpr hpos),
          inv_mul_lt_iff₀ (Nat.cast_pos.mpr hpos)]
        calc |∑ j ∈ Finset.range (pullCount act b t ω), tape b j ω|
            ≤ ∑ j ∈ Finset.range (pullCount act b t ω), |tape b j ω| :=
              Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _j ∈ Finset.range (pullCount act b t ω), (T : ℝ) / 8 :=
              Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hpos⟩
                fun j hj ↦ hω b j ((Finset.mem_range.mp hj).trans_le hle_T)
          _ = (pullCount act b t ω : ℝ) * ((T : ℝ) / 8) := by simp
    have hbon_bd : ∀ t, 2 ≤ t → ∀ b : Fin 2,
        0 < 1 / √(pullCount act b t ω : ℝ) ∧ 1 / √(pullCount act b t ω : ℝ) ≤ 1 := by
      intro t ht b
      have h1 : (1 : ℝ) ≤ (pullCount act b t ω : ℝ) :=
        Nat.one_le_cast.mpr (pullCount_runOptimismAct_pos_of_le ucb T tape tie ht b ω)
      have hsq : 1 ≤ √(pullCount act b t ω : ℝ) := by simpa using Real.sqrt_le_sqrt h1
      exact ⟨by positivity, div_le_one_of_le₀ hsq (by positivity)⟩
    have hT_r : (64 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hinit0 : pullCount act 0 2 ω = 1 := pullCount_runOptimismAct_at_K ucb T tape tie 0 ω
    have hinit1 : pullCount act 1 2 ω = 1 := pullCount_runOptimismAct_at_K ucb T tape tie 1 ω
    have hp1 : pullCount act 1 (2 + (T / 32 - 1)) ω = 1 + (T / 32 - 1) ∧
        pullCount act 0 (2 + (T / 32 - 1)) ω = 1 := by
      have h := pullCount_runOptimismAct_add_of_step (ucb := ucb) (T := T) (tape := tape)
        (tie := tie) (ω := ω) (t₀ := 2) (d := T / 32 - 1) (a₀ := 1) fun s hs h1 h0 ↦ by
        change pullCount act 1 (2 + s) ω = pullCount act 1 2 ω + s at h1
        rw [hinit1] at h1
        have h0' : pullCount act 0 (2 + s) ω = 1 := (h0 0 (by decide)).trans hinit0
        have h1_lt : pullCount act 1 (2 + s) ω < T / 32 := by omega
        have hm0 := (abs_lt.mp (hmean_lt (2 + s) (by omega) 0)).2
        have hm1 := (abs_lt.mp (hmean_lt (2 + s) (by omega) 1)).1
        have hb0 := (hbon_bd (2 + s) (by omega) 0).2
        have hb1 := (hbon_bd (2 + s) (by omega) 1).1
        refine runOptimismAct_eq_of_strictMax ucb T tape tie (by omega) fun b hb ↦ ?_
        have hb0' : b = 0 := by omega
        subst hb0'
        change ucb T 0 (fun c ↦ empMean tape act c (2 + s) ω)
            (fun c ↦ pullCount act c (2 + s) ω) <
          ucb T 1 (fun c ↦ empMean tape act c (2 + s) ω)
            (fun c ↦ pullCount act c (2 + s) ω)
        calc ucb T 0 (fun c ↦ empMean tape act c (2 + s) ω) (fun c ↦ pullCount act c (2 + s) ω)
            = empMean tape act 0 (2 + s) ω + 1 / √(pullCount act 0 (2 + s) ω : ℝ) +
                if pullCount act 0 (2 + s) ω < T - T / 16 ∧ pullCount act 1 (2 + s) ω < T / 16
                then (T : ℝ) else 0 := hucb0 (2 + s)
          _ < empMean tape act 1 (2 + s) ω + 1 / √(pullCount act 1 (2 + s) ω : ℝ) +
                if pullCount act 1 (2 + s) ω < T / 32 then 2 * (T : ℝ)
                else if pullCount act 1 (2 + s) ω < T / 16 then (T : ℝ) / 2 else 0 := by
              rw [ite_eq_left_iff.mpr fun h ↦ absurd h1_lt h]; split_ifs <;> linarith
          _ = ucb T 1 (fun c ↦ empMean tape act c (2 + s) ω)
                (fun c ↦ pullCount act c (2 + s) ω) := (hucb1 (2 + s)).symm
      exact ⟨h.1.trans (by rw [hinit1]), (h.2 0 (by decide)).trans hinit0⟩
    have h_eq1 : 2 + (T / 32 - 1) = T / 32 + 1 := by omega
    have h1_at_p1 : pullCount act 1 (T / 32 + 1) ω = T / 32 := by
      rw [← h_eq1, hp1.1]; omega
    have h0_at_p1 : pullCount act 0 (T / 32 + 1) ω = 1 := by
      rw [← h_eq1]; exact hp1.2
    have hp2_gen : ∀ d, d ≤ T - T / 16 - 1 →
        pullCount act 0 (T / 32 + 1 + d) ω = 1 + d ∧
        pullCount act 1 (T / 32 + 1 + d) ω = T / 32 := by
      intro d hd
      have h := pullCount_runOptimismAct_add_of_step (ucb := ucb) (T := T) (tape := tape)
        (tie := tie) (ω := ω) (t₀ := T / 32 + 1) (d := d) (a₀ := 0) fun s hs h0 h1 ↦ by
        change pullCount act 0 (T / 32 + 1 + s) ω = pullCount act 0 (T / 32 + 1) ω + s at h0
        rw [h0_at_p1] at h0
        have h1' : pullCount act 1 (T / 32 + 1 + s) ω = T / 32 := (h1 1 (by decide)).trans h1_at_p1
        have h0_lt : pullCount act 0 (T / 32 + 1 + s) ω < T - T / 16 := by omega
        have h1_lt : pullCount act 1 (T / 32 + 1 + s) ω < T / 16 := by omega
        have h1_nlt : ¬ pullCount act 1 (T / 32 + 1 + s) ω < T / 32 := by omega
        have hm0 := (abs_lt.mp (hmean_lt (T / 32 + 1 + s) (by omega) 0)).1
        have hm1 := (abs_lt.mp (hmean_lt (T / 32 + 1 + s) (by omega) 1)).2
        have hb0 := (hbon_bd (T / 32 + 1 + s) (by omega) 0).1
        have hb1 := (hbon_bd (T / 32 + 1 + s) (by omega) 1).2
        refine runOptimismAct_eq_of_strictMax ucb T tape tie (by omega) fun b hb ↦ ?_
        have hb1' : b = 1 := by omega
        subst hb1'
        change ucb T 1 (fun c ↦ empMean tape act c (T / 32 + 1 + s) ω)
            (fun c ↦ pullCount act c (T / 32 + 1 + s) ω) <
          ucb T 0 (fun c ↦ empMean tape act c (T / 32 + 1 + s) ω)
            (fun c ↦ pullCount act c (T / 32 + 1 + s) ω)
        calc ucb T 1 (fun c ↦ empMean tape act c (T / 32 + 1 + s) ω)
                (fun c ↦ pullCount act c (T / 32 + 1 + s) ω)
            = empMean tape act 1 (T / 32 + 1 + s) ω +
                1 / √(pullCount act 1 (T / 32 + 1 + s) ω : ℝ) +
                if pullCount act 1 (T / 32 + 1 + s) ω < T / 32 then 2 * (T : ℝ)
                else if pullCount act 1 (T / 32 + 1 + s) ω < T / 16 then (T : ℝ) / 2 else 0 :=
                hucb1 (T / 32 + 1 + s)
          _ < empMean tape act 0 (T / 32 + 1 + s) ω +
                1 / √(pullCount act 0 (T / 32 + 1 + s) ω : ℝ) +
                if pullCount act 0 (T / 32 + 1 + s) ω < T - T / 16 ∧
                  pullCount act 1 (T / 32 + 1 + s) ω < T / 16
                then (T : ℝ) else 0 := by
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1_nlt,
                ite_eq_left_iff.mpr fun h ↦ absurd h1_lt h,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0_lt, h1_lt⟩ h]
              linarith
          _ = ucb T 0 (fun c ↦ empMean tape act c (T / 32 + 1 + s) ω)
                (fun c ↦ pullCount act c (T / 32 + 1 + s) ω) := (hucb0 (T / 32 + 1 + s)).symm
      exact ⟨h.1.trans (by rw [h0_at_p1]), (h.2 1 (by decide)).trans h1_at_p1⟩
    have hq_sub := hp2_gen (T / 4 - (T / 32 + 1)) (by omega)
    have h0_p2 := (hp2_gen (T - T / 16 - 1) (le_rfl)).1
    have h1_p2 := (hp2_gen (T - T / 16 - 1) (le_rfl)).2
    have h_eq2 : T / 32 + 1 + (T - T / 16 - 1) = T / 32 + (T - T / 16) := by omega
    have h0_at_p2 : pullCount act 0 (T / 32 + (T - T / 16)) ω = T - T / 16 := by
      rw [← h_eq2, h0_p2]; omega
    have h1_at_p2 : pullCount act 1 (T / 32 + (T - T / 16)) ω = T / 32 := by
      rw [← h_eq2]; exact h1_p2
    have hp3 := pullCount_runOptimismAct_add_of_step (ucb := ucb) (T := T) (tape := tape)
      (tie := tie) (ω := ω) (t₀ := T / 32 + (T - T / 16)) (d := T / 16 - T / 32) (a₀ := 1)
      fun s hs h1 h0 ↦ by
      change pullCount act 1 (T / 32 + (T - T / 16) + s) ω =
        pullCount act 1 (T / 32 + (T - T / 16)) ω + s at h1
      rw [h1_at_p2] at h1
      have h0' : pullCount act 0 (T / 32 + (T - T / 16) + s) ω = T - T / 16 :=
        (h0 0 (by decide)).trans h0_at_p2
      have h0_nlt : ¬ pullCount act 0 (T / 32 + (T - T / 16) + s) ω < T - T / 16 := by omega
      have h1_lt : pullCount act 1 (T / 32 + (T - T / 16) + s) ω < T / 16 := by omega
      have h1_nlt : ¬ pullCount act 1 (T / 32 + (T - T / 16) + s) ω < T / 32 := by omega
      have hm0 := (abs_lt.mp (hmean_lt (T / 32 + (T - T / 16) + s) (by omega) 0)).2
      have hm1 := (abs_lt.mp (hmean_lt (T / 32 + (T - T / 16) + s) (by omega) 1)).1
      have hb0 := (hbon_bd (T / 32 + (T - T / 16) + s) (by omega) 0).2
      have hb1 := (hbon_bd (T / 32 + (T - T / 16) + s) (by omega) 1).1
      refine runOptimismAct_eq_of_strictMax ucb T tape tie (by omega) fun b hb ↦ ?_
      have hb0' : b = 0 := by omega
      subst hb0'
      change ucb T 0 (fun c ↦ empMean tape act c (T / 32 + (T - T / 16) + s) ω)
          (fun c ↦ pullCount act c (T / 32 + (T - T / 16) + s) ω) <
        ucb T 1 (fun c ↦ empMean tape act c (T / 32 + (T - T / 16) + s) ω)
          (fun c ↦ pullCount act c (T / 32 + (T - T / 16) + s) ω)
      calc ucb T 0 (fun c ↦ empMean tape act c (T / 32 + (T - T / 16) + s) ω)
              (fun c ↦ pullCount act c (T / 32 + (T - T / 16) + s) ω)
          = empMean tape act 0 (T / 32 + (T - T / 16) + s) ω +
              1 / √(pullCount act 0 (T / 32 + (T - T / 16) + s) ω : ℝ) +
              if pullCount act 0 (T / 32 + (T - T / 16) + s) ω < T - T / 16 ∧
                pullCount act 1 (T / 32 + (T - T / 16) + s) ω < T / 16
              then (T : ℝ) else 0 := hucb0 (T / 32 + (T - T / 16) + s)
        _ < empMean tape act 1 (T / 32 + (T - T / 16) + s) ω +
              1 / √(pullCount act 1 (T / 32 + (T - T / 16) + s) ω : ℝ) +
              if pullCount act 1 (T / 32 + (T - T / 16) + s) ω < T / 32 then 2 * (T : ℝ)
              else if pullCount act 1 (T / 32 + (T - T / 16) + s) ω < T / 16 then (T : ℝ) / 2
              else 0 := by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h0_nlt,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1_nlt,
              ite_eq_left_iff.mpr fun h ↦ absurd h1_lt h]
            linarith
        _ = ucb T 1 (fun c ↦ empMean tape act c (T / 32 + (T - T / 16) + s) ω)
              (fun c ↦ pullCount act c (T / 32 + (T - T / 16) + s) ω) :=
              (hucb1 (T / 32 + (T - T / 16) + s)).symm
    have h_eq3 : T / 32 + (T - T / 16) + (T / 16 - T / 32) = T := by omega
    have h0_end : pullCount act 0 T ω = T - T / 16 := by
      have h : pullCount act 0 (T / 32 + (T - T / 16) + (T / 16 - T / 32)) ω = T - T / 16 :=
        (hp3.2 0 (by decide)).trans h0_at_p2
      rwa [h_eq3] at h
    have h1_end : pullCount act 1 T ω = T / 16 := by
      have h : pullCount act 1 (T / 32 + (T - T / 16) + (T / 16 - T / 32)) ω =
          pullCount act 1 (T / 32 + (T - T / 16)) ω + (T / 16 - T / 32) := hp3.1
      rw [h_eq3, h1_at_p2] at h
      omega
    have h_eq_q : T / 32 + 1 + (T / 4 - (T / 32 + 1)) = T / 4 := by omega
    refine ⟨?_, ?_, h0_end, h1_end⟩
    · have h : pullCount act 0 (T / 32 + 1 + (T / 4 - (T / 32 + 1))) ω =
          1 + (T / 4 - (T / 32 + 1)) := hq_sub.1
      rw [h_eq_q] at h
      have h32_le : T / 32 + 1 ≤ T / 4 := by
        have h1 : 32 * (T / 32) ≤ T := Nat.mul_div_le T 32
        have h2 : T < 4 * (T / 4 + 1) := Nat.lt_mul_div_succ T (by decide)
        omega
      change pullCount act 0 (T / 4) ω = T / 4 - T / 32
      rw [h]; omega
    · have h : pullCount act 1 (T / 32 + 1 + (T / 4 - (T / 32 + 1))) ω = T / 32 := hq_sub.2
      rwa [h_eq_q] at h
  have hdiv_err : ∀ (d : ℕ) (hd : 0 < d) (T : ℕ),
      |((T / d : ℕ) : ℝ) - (T : ℝ) / (d : ℝ)| ≤ 1 := fun d hd T ↦ by
    have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 : ((T / d : ℕ) : ℝ) * (d : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.div_mul_le_self T d
    have h2 : (T : ℝ) < (((T / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ T hd)
    have h1' : ((T / d : ℕ) : ℝ) ≤ (T : ℝ) / (d : ℝ) := (le_div_iff₀ hdr).mpr h1
    have h2' : (T : ℝ) / (d : ℝ) < ((T / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdr).mpr h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨Ω, inferInstance, P, inferInstance, gaussianReal 0 1, inferInstance, ucb, tape, tie,
    by simpa only [sub_zero] using (show HasSubgaussianMGF (fun x : ℝ ↦ x) 1 _ from hwit.1),
    by simp [hwit.2.1], hmeas_ucb, hnot_sym, hanti_ucb, hsw_ucb,
    htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint, ?_, ?_⟩
  · refine isStableBandit_of_ratio_ae_bound
      (nStar := fun a T ↦ if a = 0 then (7 / 32 : ℝ) * (T : ℝ) else (1 / 32 : ℝ) * (T : ℝ))
      (fun a ↦ by split_ifs <;> exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      hGood_lim (C := 32) ?_
    filter_upwards [eventually_ge_atTop 64] with T hT ω hω a
    obtain ⟨hq0, hq1, _, _⟩ := htraj T hT ω hω
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have he4 := hdiv_err 4 (by decide) T
    have he32 := hdiv_err 32 (by decide) T
    fin_cases a
    · change |(pullCount (runOptimismAct ucb T tape tie) 0 (T / 4) ω : ℝ) /
          (7 / 32 * (T : ℝ)) - 1| ≤ 32 / (T : ℝ)
      rw [hq0, Nat.cast_sub (Nat.div_le_div_left (by decide) (by decide))]
      have hnum : |(((T / 4 : ℕ) : ℝ) - ((T / 32 : ℕ) : ℝ)) - 7 / 32 * (T : ℝ)| ≤ 2 := by
        have h1 : (((T / 4 : ℕ) : ℝ) - ((T / 32 : ℕ) : ℝ)) - 7 / 32 * (T : ℝ) =
            (((T / 4 : ℕ) : ℝ) - (T : ℝ) / 4) - (((T / 32 : ℕ) : ℝ) - (T : ℝ) / 32) := by ring
        rw [h1]
        exact (abs_sub _ _).trans (by linarith)
      rw [show ((((T / 4 : ℕ) : ℝ) - ((T / 32 : ℕ) : ℝ)) / (7 / 32 * (T : ℝ)) - 1) =
          ((((T / 4 : ℕ) : ℝ) - ((T / 32 : ℕ) : ℝ)) - 7 / 32 * (T : ℝ)) /
            (7 / 32 * (T : ℝ)) by field_simp]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 7 / 32 * (T : ℝ))]
      calc |(((T / 4 : ℕ) : ℝ) - ((T / 32 : ℕ) : ℝ)) - 7 / 32 * (T : ℝ)| / (7 / 32 * (T : ℝ))
          ≤ 2 / (7 / 32 * (T : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = (64 / 7) / (T : ℝ) := by ring
        _ ≤ 32 / (T : ℝ) := div_le_div_of_nonneg_right (by norm_num) hT_pos.le
    · change |(pullCount (runOptimismAct ucb T tape tie) 1 (T / 4) ω : ℝ) /
          (1 / 32 * (T : ℝ)) - 1| ≤ 32 / (T : ℝ)
      rw [hq1]
      rw [show ((T / 32 : ℕ) : ℝ) / (1 / 32 * (T : ℝ)) - 1 =
          (((T / 32 : ℕ) : ℝ) - (T : ℝ) / 32) / (1 / 32 * (T : ℝ)) by field_simp]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 / 32 * (T : ℝ))]
      calc |((T / 32 : ℕ) : ℝ) - (T : ℝ) / 32| / (1 / 32 * (T : ℝ))
          ≤ 1 / (1 / 32 * (T : ℝ)) := div_le_div_of_nonneg_right he32 (by positivity)
        _ = 32 / (T : ℝ) := by ring
  · refine isStableBandit_of_ratio_ae_bound
      (nStar := fun a T ↦ if a = 0 then (15 / 16 : ℝ) * (T : ℝ) else (1 / 16 : ℝ) * (T : ℝ))
      (fun a ↦ by split_ifs <;> exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      hGood_lim (C := 16) ?_
    filter_upwards [eventually_ge_atTop 64] with T hT ω hω a
    obtain ⟨_, _, ht0, ht1⟩ := htraj T hT ω hω
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have he16 := hdiv_err 16 (by decide) T
    fin_cases a
    · change |(pullCount (runOptimismAct ucb T tape tie) 0 T ω : ℝ) /
          (15 / 16 * (T : ℝ)) - 1| ≤ 16 / (T : ℝ)
      rw [ht0, Nat.cast_sub (Nat.div_le_self T 16)]
      have hnum : |((T : ℝ) - ((T / 16 : ℕ) : ℝ)) - 15 / 16 * (T : ℝ)| ≤ 1 := by
        rw [show ((T : ℝ) - ((T / 16 : ℕ) : ℝ)) - 15 / 16 * (T : ℝ) =
            -(((T / 16 : ℕ) : ℝ) - (T : ℝ) / 16) by ring, abs_neg]
        exact he16
      rw [show ((T : ℝ) - ((T / 16 : ℕ) : ℝ)) / (15 / 16 * (T : ℝ)) - 1 =
          (((T : ℝ) - ((T / 16 : ℕ) : ℝ)) - 15 / 16 * (T : ℝ)) / (15 / 16 * (T : ℝ)) by
        field_simp]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 15 / 16 * (T : ℝ))]
      calc |((T : ℝ) - ((T / 16 : ℕ) : ℝ)) - 15 / 16 * (T : ℝ)| / (15 / 16 * (T : ℝ))
          ≤ 1 / (15 / 16 * (T : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = (16 / 15) / (T : ℝ) := by ring
        _ ≤ 16 / (T : ℝ) := div_le_div_of_nonneg_right (by norm_num) hT_pos.le
    · change |(pullCount (runOptimismAct ucb T tape tie) 1 T ω : ℝ) /
          (1 / 16 * (T : ℝ)) - 1| ≤ 16 / (T : ℝ)
      rw [ht1]
      rw [show ((T / 16 : ℕ) : ℝ) / (1 / 16 * (T : ℝ)) - 1 =
          (((T / 16 : ℕ) : ℝ) - (T : ℝ) / 16) / (1 / 16 * (T : ℝ)) by field_simp]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 / 16 * (T : ℝ))]
      calc |((T / 16 : ℕ) : ℝ) - (T : ℝ) / 16| / (1 / 16 * (T : ℝ))
          ≤ 1 / (1 / 16 * (T : ℝ)) := div_le_div_of_nonneg_right he16 (by positivity)
        _ = 16 / (T : ℝ) := by ring

end EdgeCaseCounterexamples

end Papers.arxiv_2511_18750
