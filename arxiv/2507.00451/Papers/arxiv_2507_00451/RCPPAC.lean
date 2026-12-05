module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stephenson, Alex Newcombe, Eric
   Piette, Dennis Soemers, "Best Agent Identification for General Game Playing",
   arXiv:2507.00451 (v1), https://arxiv.org/abs/2507.00451. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00451.RCPIntegration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# End-to-End RCP + PAC Measurability and Fixed-Confidence Guarantees

Establishes measurability and fixed-confidence PAC guarantees for zero-initialized `RCP` coupled
with the adaptive `pacCI` estimator and `pacStoppingTime` (`arXiv:2507.00451v1`, *Best Agent
Identification for General Game Playing*). See `Papers.«arxiv-2507.00451».RCPPACInit` for the
1-pull-initialized trajectory from Section 5.3.

## Main declarations

* `Papers.«arxiv-2507.00451».rcpPACPullSeq`, `Papers.«arxiv-2507.00451».rcpPACRecommend`,
  `Papers.«arxiv-2507.00451».rcpPACStoppingTime`: Zero-initialized `RCP + PAC` execution,
  measurability, separation potential non-positivity
  (`rcpPotentialAt_pacCI_nonpos_of_isSeparatedAt`), and fixed-confidence PAC bounds
  (`rcpPAC_prob_uniformCoverageEvent_ge`, `rcpPAC_stopped_prob_error_le`,
  `rcpPAC_prob_exists_notMem_optimalArms_le`, `rcpPAC_avgProbError_le`,
  `rcpPAC_prob_simpleRegret_eq_zero_ge`, `rcpPAC_expectedSimpleRegret_le`).

## Source correspondence

* Section 3.3.6 & Appendix D (`\label{app:pac}`, `\label{lem:uniform_coverage}`,
  `\label{eq:stop_rule_full}`): `rcpPACPullSeq`, `rcpPACRecommend`, `rcpPACStoppingTime`,
  `measurable_rcpPACPullSeq`, `measurable_rcpPACRecommend`, `measurable_rcpPACStoppingTime`,
  `rcpPotentialAt_pacCI_nonpos_of_isSeparatedAt`, `rcpPAC_prob_uniformCoverageEvent_ge`,
  `rcpPAC_stopped_prob_error_le`, `rcpPAC_prob_exists_notMem_optimalArms_le`,
  `rcpPAC_avgProbError_le`, `rcpPAC_prob_simpleRegret_eq_zero_ge`, `rcpPAC_expectedSimpleRegret_le`.

## Formalization notes

See `README.md#formalization-notes` (Notes 1–3) for formalization notes on Appendix D and
Section 4 zero-pull behavior.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2507_00451

/-! ### 1. Measurability and Separation Helpers -/

section MeasurabilityHelpers

private lemma measurable_of_countable_preimage {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Countable β] {f : Ω → β} (hf : ∀ b : β, MeasurableSet {ω | f ω = b}) :
    Measurable f := by
  intro s _
  rw [show f ⁻¹' s = ⋃ (b : β) (_ : b ∈ s), {ω | f ω = b} by ext; simp]
  exact MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦ hf b

/-- Measurability of evaluating a measurable countable family at a measurable countable index. -/
theorem measurable_select_countable {Ω α γ : Type*} [MeasurableSpace Ω] [Countable α]
    [MeasurableSpace γ] (idx : Ω → α) (f : Ω → α → γ)
    (hidx : ∀ a : α, MeasurableSet {ω | idx ω = a}) (hf : ∀ a : α, Measurable fun ω ↦ f ω a) :
    Measurable fun ω ↦ f ω (idx ω) := by
  intro s hs
  have hEq : (fun ω ↦ f ω (idx ω)) ⁻¹' s = ⋃ a : α, {ω | idx ω = a} ∩ (fun ω ↦ f ω a) ⁻¹' s := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨a, ha, hfa⟩ ↦ ha ▸ hfa⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun a ↦ (hidx a).inter (hf a hs)

private lemma measurableSet_armIndex_singleton {M : ℕ} {K : Fin M → ℕ} (p : ArmIndex K) :
    MeasurableSet ({p} : Set (ArmIndex K)) :=
  (MeasurableSpace.measurableSet_iInf (m := fun a ↦
    MeasurableSpace.map (Sigma.mk a) inferInstance)).mpr fun _ ↦
      MeasurableSpace.map_def.mpr MeasurableSet.of_discrete

private lemma measurableSet_pullCount_of_prefix {M : ℕ} {K : Fin M → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {I : Ω → ℕ → ArmIndex K} {t : ℕ}
    (hI : ∀ s < t, Measurable fun ω ↦ I ω s) (m : Fin M) (k : Fin (K m)) (n : ℕ) :
    MeasurableSet {ω | pullCount (I ω) t m k = n} := by
  induction t generalizing n with
  | zero => simp only [pullCount_zero]; exact MeasurableSet.const _
  | succ r ih =>
    have ih' : ∀ n', MeasurableSet {ω | pullCount (I ω) r m k = n'} :=
      ih fun s hs ↦ hI s (Nat.lt_succ_of_lt hs)
    have hhit : MeasurableSet {ω | I ω r = ⟨m, k⟩} :=
      ((hI r (Nat.lt_succ_self r)) (measurableSet_armIndex_singleton ⟨m, k⟩)).congr (by ext; simp)
    rcases n with _ | n
    · exact ((ih' 0).inter hhit.compl).congr
        (by ext ω; by_cases h : I ω r = ⟨m, k⟩ <;> simp [pullCount_succ, h])
    · exact (((ih' n).inter hhit).union ((ih' (n + 1)).inter hhit.compl)).congr
        (by ext ω; by_cases h : I ω r = ⟨m, k⟩ <;> simp [pullCount_succ, h])

private lemma measurable_sampleMean_stream {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → ℝ} (hY : ∀ s, Measurable (Y s)) (n : ℕ) :
    Measurable fun ω ↦ sampleMean (fun s ↦ Y s ω) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [measurable_const]
  · simp_rw [sampleMean_of_ne_zero _ hn]
    exact (Finset.measurable_sum (Finset.range n) fun s _ ↦ hY s).div_const _

/-- Prefix measurability of `empiricalMean` given prefix measurability of pull choices `I`. -/
theorem measurable_empiricalMean_of_prefix {M : ℕ} {K : Fin M → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {I : Ω → ℕ → ArmIndex K} {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ}
    {t : ℕ} (hI : ∀ s < t, Measurable fun ω ↦ I ω s) (hX : ∀ m k s, Measurable (X m k s))
    (m : Fin M) (k : Fin (K m)) :
    Measurable fun ω ↦ empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k := by
  simp_rw [empiricalMean_def]
  exact measurable_select_countable (fun ω ↦ pullCount (I ω) t m k)
    (fun ω n ↦ sampleMean (fun s ↦ X m k s ω) n)
    (measurableSet_pullCount_of_prefix hI m k) (measurable_sampleMean_stream (hX m k))

private lemma measurable_sup' {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι) (hs : s.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ s.sup' hs (fun i ↦ f i ω) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp_rw [Finset.sup'_singleton]; exact hf a (Finset.mem_singleton_self a)
  | cons a t _ ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Measurability of deterministic smallest-index argmax `defaultChooseInBandit`. -/
theorem measurable_defaultChooseInBandit {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {score : Ω → Fin n → ℝ} (hscore : ∀ k : Fin n, Measurable fun ω ↦ score ω k) :
    Measurable fun ω ↦ defaultChooseInBandit (score ω) := by
  refine measurable_of_countable_preimage fun k ↦ ?_
  have hmax : ∀ r : Fin n, MeasurableSet {ω | ∀ j : Fin n, score ω j ≤ score ω r} := fun r ↦
    (MeasurableSet.iInter fun j ↦ measurableSet_le (hscore j) (hscore r)).congr (by ext; simp)
  refine ((hmax k).inter (Finset.measurableSet_biInter
      (Finset.univ.filter (fun i : Fin n ↦ i < k)) fun i _ ↦ (hmax i).compl)).congr ?_
  ext ω; simp [defaultChooseInBandit_eq_iff]

/-- Measurability of deterministic two-stage argmax `defaultChooseArm`. -/
theorem measurable_defaultChooseArm {M : ℕ} {K : Fin M → ℕ} [NeZero M] [∀ m, NeZero (K m)]
    {Ω : Type*} [MeasurableSpace Ω] {Δ : Ω → ArmIndex K → ℝ}
    (hΔ : ∀ p : ArmIndex K, Measurable fun ω ↦ Δ ω p) :
    Measurable fun ω ↦ defaultChooseArm (Δ ω) := by
  let kStar : Ω → (m : Fin M) → Fin (K m) := fun ω m ↦ defaultChooseInBandit (fun k ↦ Δ ω ⟨m, k⟩)
  have hkStar : ∀ m : Fin M, Measurable fun ω ↦ kStar ω m :=
    fun m ↦ measurable_defaultChooseInBandit fun k ↦ hΔ ⟨m, k⟩
  have hbanditScore : ∀ m : Fin M, Measurable fun ω ↦ Δ ω ⟨m, kStar ω m⟩ := fun m ↦
    measurable_select_countable (fun ω ↦ kStar ω m) (fun ω j ↦ Δ ω ⟨m, j⟩)
      (fun j ↦ ((hkStar m) (measurableSet_singleton j)).congr (by ext; simp))
      fun j ↦ hΔ ⟨m, j⟩
  let mStar : Ω → Fin M := fun ω ↦ defaultChooseInBandit (fun m ↦ Δ ω ⟨m, kStar ω m⟩)
  have hmStar : Measurable mStar := measurable_defaultChooseInBandit hbanditScore
  refine measurable_of_countable_preimage fun ⟨m, k⟩ ↦ ?_
  have hmSet : MeasurableSet {ω | mStar ω = m} :=
    (hmStar (measurableSet_singleton m)).congr (by ext; simp)
  have hkSet : MeasurableSet {ω | kStar ω m = k} :=
    ((hkStar m) (measurableSet_singleton k)).congr (by ext; simp)
  refine (hmSet.inter hkSet).congr ?_
  ext ω
  simp only [defaultChooseArm_def (Δ ω), Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine ⟨fun ⟨hm, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hm
    exact Sigma.ext rfl (heq_of_eq hk)
  · have hm : mStar ω = m := congrArg Sigma.fst h
    subst hm
    exact ⟨rfl, eq_of_heq (Sigma.mk.inj h).2⟩

private lemma measurable_pacCI_left (δ : ℝ) (Ktotal n t : ℕ) :
    Measurable fun pHat : ℝ ↦ pacCI δ Ktotal pHat n t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [measurable_const]
  · simp_rw [pacCI_def, pacInterval_of_ne_zero _ δ Ktotal t hn, pacRawInterval_def]
    exact (by fun_prop : Continuous fun pHat : ℝ ↦
      (max 0 (pHat - pacBetaAdapt δ Ktotal t n),
        min 1 (pHat + pacBetaAdapt δ Ktotal t n))).measurable

/-- Prefix measurability of `rcpPotentialAt (pacCI δ (totalArms K))`. -/
theorem measurable_rcpPotentialAt_pacCI_of_prefix {M : ℕ} {K : Fin M → ℕ}
    [∀ m, NeZero (K m)] {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ)
    {I : Ω → ℕ → ArmIndex K} {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} {t : ℕ}
    (hI : ∀ s < t, Measurable fun ω ↦ I ω s) (hX : ∀ m k s, Measurable (X m k s))
    (p : ArmIndex K) :
    Measurable fun ω ↦
      rcpPotentialAt (pacCI δ (totalArms K)) (I ω) (fun m k s ↦ X m k s ω) t p := by
  simp_rw [rcpPotentialAt_def, regretChangePotential_def]
  have hmu : ∀ k : Fin (K p.1), Measurable fun ω ↦
      empiricalMean (I ω) (fun m k s ↦ X m k s ω) t p.1 k :=
    measurable_empiricalMean_of_prefix hI hX p.1
  have hStar : Measurable fun ω ↦
      empiricalBestMean (empiricalMean (I ω) (fun m k s ↦ X m k s ω) t p.1) := by
    simp_rw [empiricalBestMean_def]
    exact measurable_sup' Finset.univ Finset.univ_nonempty fun k _ ↦ hmu k
  have hb : Measurable fun ω ↦ pacCI δ (totalArms K)
      (empiricalMean (I ω) (fun m k s ↦ X m k s ω) t p.1 p.2)
      (pullCount (I ω) t p.1 p.2) (t + 1) :=
    measurable_select_countable
      (fun ω ↦ pullCount (I ω) t p.1 p.2)
      (fun ω n ↦ pacCI δ (totalArms K)
        (empiricalMean (I ω) (fun m k s ↦ X m k s ω) t p.1 p.2) n (t + 1))
      (measurableSet_pullCount_of_prefix hI p.1 p.2)
      fun n ↦ (measurable_pacCI_left δ (totalArms K) n (t + 1)).comp (hmu p.2)
  have hEqSet : MeasurableSet {ω |
      empiricalMean (I ω) (fun m k s ↦ X m k s ω) t p.1 p.2 =
      empiricalBestMean (empiricalMean (I ω) (fun m k s ↦ X m k s ω) t p.1)} :=
    ((measurableSet_le (hmu p.2) hStar).inter (measurableSet_le hStar (hmu p.2))).congr
      (by ext ω; exact le_antisymm_iff.symm)
  exact Measurable.ite hEqSet (hStar.sub hb.fst) (hb.snd.sub hStar)

/-- Measurability of `armPacInterval` when every round of `I` is measurable. -/
theorem measurable_armPacInterval_of_prefix {M : ℕ} {K : Fin M → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ) {I : Ω → ℕ → ArmIndex K}
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ}
    (hI : ∀ s, Measurable fun ω ↦ I ω s) (hX : ∀ m k s, Measurable (X m k s))
    (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    Measurable fun ω ↦ armPacInterval δ I X ω t m k := by
  have hEq : (fun ω ↦ armPacInterval δ I X ω t m k) = fun ω ↦ pacCI δ (totalArms K)
      (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k)
      (pullCount (I ω) t m k) t :=
    funext fun ω ↦ by rw [armPacInterval_def, pacCI_def]
  rw [hEq]
  exact measurable_select_countable
    (fun ω ↦ pullCount (I ω) t m k)
    (fun ω n ↦ pacCI δ (totalArms K)
      (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k) n t)
    (measurableSet_pullCount_of_prefix (t := t) (fun s _ ↦ hI s) m k)
    fun n ↦ (measurable_pacCI_left δ (totalArms K) n t).comp
      (measurable_empiricalMean_of_prefix (t := t) (fun s _ ↦ hI s) hX m k)

private lemma pacBetaAdapt_succ_le_add {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {Ktotal t n_k nStar : ℕ}
    (hK : 2 ≤ Ktotal) (hn_k : 1 ≤ n_k) (hnStar : 1 ≤ nStar) (ht : n_k + nStar ≤ t) :
    pacBetaAdapt δ Ktotal (t + 1) n_k ≤
      pacBetaAdapt δ Ktotal t n_k + pacBetaAdapt δ Ktotal t nStar := by
  have ht2 : 2 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < n_k := Nat.cast_pos.mpr (by omega)
  have hnS_pos : (0 : ℝ) < nStar := Nat.cast_pos.mpr (by omega)
  have hαt_pos : 0 < pacAlphaAdapt δ Ktotal t := pacAlphaAdapt_pos hδ.1 (by omega) (by omega)
  have hαt1_pos : 0 < pacAlphaAdapt δ Ktotal (t + 1) := pacAlphaAdapt_pos hδ.1 (by omega) (by omega)
  set C := Real.log (2 / pacAlphaAdapt δ Ktotal t)
  have h24 : 24 < 2 / pacAlphaAdapt δ Ktotal t := by
    rw [pacAlphaAdapt_def, div_div_eq_mul_div, lt_div_iff₀ (by linarith [hδ.1])]
    have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hK' : (2 : ℝ) ≤ Ktotal := by exact_mod_cast hK
    have ht_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    have ht' : (4 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith [ht_ge2]
    have hKt : (8 : ℝ) ≤ (Ktotal : ℝ) * (t : ℝ) ^ 2 := by nlinarith [hK', ht']
    nlinarith [hpi, hKt, hδ.2]
  have hexp2 : Real.exp 2 < 24 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hC2 : 2 < C := (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2)
    (hexp2.trans h24))
  have hlog_succ : Real.log (2 / pacAlphaAdapt δ Ktotal (t + 1)) ≤ C + 2 / (t : ℝ) := by
    have hratio : 2 / pacAlphaAdapt δ Ktotal (t + 1) =
        (2 / pacAlphaAdapt δ Ktotal t) * (1 + 1 / (t : ℝ)) ^ 2 := by
      rw [pacAlphaAdapt_def, pacAlphaAdapt_def]
      have := Real.pi_ne_zero; have : (Ktotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have := ht_pos.ne'; have : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    rw [hratio, Real.log_mul (div_pos zero_lt_two hαt_pos).ne' (by positivity), Real.log_pow]
    have hlog1 : Real.log (1 + 1 / (t : ℝ)) ≤ 1 / (t : ℝ) := by
      simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (t : ℝ))
    have h2div : 2 * (1 / (t : ℝ)) = 2 / (t : ℝ) := by ring
    push_cast; dsimp only [C]; linarith
  set a := pacBetaAdapt δ Ktotal t n_k; set b := pacBetaAdapt δ Ktotal t nStar
  have ha_sq : a ^ 2 = C / (2 * (n_k : ℝ)) := by
    dsimp [a]; rw [pacBetaAdapt_of_pos _ _ _ hn_k, Real.sq_sqrt (by positivity)]
  have hb_sq : b ^ 2 = C / (2 * (nStar : ℝ)) := by
    dsimp [b]; rw [pacBetaAdapt_of_pos _ _ _ hnStar, Real.sq_sqrt (by positivity)]
  have hsucc_sq : pacBetaAdapt δ Ktotal (t + 1) n_k ^ 2 ≤ (a + b) ^ 2 := by
    rw [pacBetaAdapt_of_pos _ _ _ hn_k, Real.sq_sqrt (div_nonneg (Real.log_nonneg (by
      have hle := pacAlphaAdapt_anti_round hδ.1.le Ktotal (by omega) (Nat.le_succ t)
      linarith [div_le_div_of_nonneg_left zero_le_two hαt1_pos hle])) (by positivity))]
    have h1 : Real.log (2 / pacAlphaAdapt δ Ktotal (t + 1)) / (2 * (n_k : ℝ)) ≤
        C / (2 * (n_k : ℝ)) + 1 / ((t : ℝ) * (n_k : ℝ)) := by
      calc Real.log (2 / pacAlphaAdapt δ Ktotal (t + 1)) / (2 * (n_k : ℝ))
          ≤ (C + 2 / (t : ℝ)) / (2 * (n_k : ℝ)) := by gcongr
        _ = C / (2 * (n_k : ℝ)) + 1 / ((t : ℝ) * (n_k : ℝ)) := by
            have := ht_pos.ne'; have := hnk_pos.ne'; field_simp
    have h2 : 1 / ((t : ℝ) * (n_k : ℝ)) ≤ 1 / (t : ℝ) := by
      have hnk1 : (1 : ℝ) ≤ n_k := by exact_mod_cast hn_k
      exact div_le_div_of_nonneg_left zero_le_one ht_pos (by nlinarith)
    have h3 : 1 / (t : ℝ) ≤ C / (2 * (t : ℝ)) := by
      rw [div_le_div_iff₀ ht_pos (by positivity)]; nlinarith
    have h4 : C / (2 * (t : ℝ)) ≤ C / (2 * (nStar : ℝ)) := by
      have hnSt : (nStar : ℝ) ≤ t := by exact_mod_cast (by omega : nStar ≤ t)
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have hab := mul_nonneg (pacBetaAdapt_nonneg δ Ktotal t n_k)
      (pacBetaAdapt_nonneg δ Ktotal t nStar)
    nlinarith [ha_sq, hb_sq]
  exact (Real.sqrt_sq (pacBetaAdapt_nonneg _ _ _ _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsucc_sq).trans_eq
      (Real.sqrt_sq (add_nonneg (pacBetaAdapt_nonneg _ _ _ _) (pacBetaAdapt_nonneg _ _ _ _))))

end MeasurabilityHelpers

/-! ### 2. Zero-Initialized RCP + PAC Execution and Guarantees -/

section RCPPAC

variable {M : ℕ} {K : Fin M → ℕ} [NeZero M] [∀ m, NeZero (K m)]

/-- Arm-pull trajectory of `RCP` driven by the adaptive PAC confidence interval
`pacCI δ (totalArms K)` and `defaultChooseArm`. -/
noncomputable def rcpPACPullSeq (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) :
    ℕ → ArmIndex K :=
  rcpPullSeq (pacCI δ (totalArms K)) defaultChooseArm X

theorem rcpPACPullSeq_def (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) :
    rcpPACPullSeq δ X = rcpPullSeq (pacCI δ (totalArms K)) defaultChooseArm X := by rfl

/-- Empirical best-arm recommendations of `RCP + PAC` after `t` rounds. -/
noncomputable def rcpPACRecommend (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) :
    (m : Fin M) → Fin (K m) :=
  rcpRecommend (pacCI δ (totalArms K)) defaultChooseArm X t

theorem rcpPACRecommend_def (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) :
    rcpPACRecommend δ X t = rcpRecommend (pacCI δ (totalArms K)) defaultChooseArm X t := by rfl

/-- First-hitting confidence-separation stopping time of `RCP + PAC` on random reward streams
`X`. -/
noncomputable def rcpPACStoppingTime {Ω : Type*} (δ : ℝ)
    (X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ) : Ω → ℕ :=
  pacStoppingTime
    (fun ω t m k ↦
      (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).1)
    (fun ω t m k ↦
      (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).2)
    (fun ω t ↦ rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t)

theorem rcpPACStoppingTime_def {Ω : Type*} (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ) :
    rcpPACStoppingTime δ X =
      pacStoppingTime
        (fun ω t m k ↦
          (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).1)
        (fun ω t m k ↦
          (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).2)
        (fun ω t ↦ rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t) := by rfl

/-- At every step `t`, the `RCP + PAC` arm selection is measurable whenever all reward variables
`X m k s` are measurable. -/
theorem measurable_rcpPACPullSeq {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX : ∀ m k s, Measurable (X m k s)) (t : ℕ) :
    Measurable fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ X m k s ω) t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hEq : (fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ X m k s ω) t) =
        fun ω ↦ defaultChooseArm (rcpPotentialAt (pacCI δ (totalArms K))
          (rcpPACPullSeq δ (fun m k s ↦ X m k s ω)) (fun m k s ↦ X m k s ω) t) := by
      refine funext fun ω ↦ ?_
      rw [rcpPACPullSeq_def]
      exact rcpPullSeq_eq_chooseArm (K := K) (pacCI δ (totalArms K)) defaultChooseArm
        (fun m k s ↦ X m k s ω) t
    rw [hEq]
    exact measurable_defaultChooseArm fun p ↦ measurable_rcpPotentialAt_pacCI_of_prefix δ ih hX p

/-- At every round `t` and bandit `m`, the `RCP + PAC` empirical best-arm recommendation is
measurable whenever all reward variables `X m k s` are measurable. -/
theorem measurable_rcpPACRecommend {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX : ∀ m k s, Measurable (X m k s))
    (t : ℕ) (m : Fin M) :
    Measurable fun ω ↦ rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t m := by
  simp_rw [rcpPACRecommend_def, rcpRecommend_def, ← rcpPACPullSeq_def]
  exact measurable_defaultChooseInBandit
    (measurable_empiricalMean_of_prefix (fun s _ ↦ measurable_rcpPACPullSeq δ hX s) hX m)

/-- Measurability of the `RCP + PAC` first-hitting stopping time `rcpPACStoppingTime δ X`. -/
theorem measurable_rcpPACStoppingTime {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX : ∀ m k s, Measurable (X m k s)) :
    Measurable (rcpPACStoppingTime δ X) := by
  rw [rcpPACStoppingTime_def]
  have hint := measurable_armPacInterval_of_prefix δ (measurable_rcpPACPullSeq δ hX) hX
  exact measurable_pacStoppingTime (fun t m k ↦ (hint t m k).fst)
    (fun t m k ↦ (hint t m k).snd) (measurable_rcpPACRecommend δ hX)

omit [NeZero M] in
/-- Separation non-positivity of regret change potential for arbitrary `I` and `kHat`: whenever
`IsSeparatedAt` holds at round `t ≥ 1` with
`kHat m = defaultChooseInBandit (empiricalMean I X t m)`, every suboptimal arm `k ≠ kHat m` has
non-positive potential at round `t` and step `t`. -/
theorem rcpPotentialAt_pacCI_nonpos_of_isSeparatedAt_policy (I : ℕ → ArmIndex K) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) {X : (m : Fin M) → Fin (K m) → ℕ → ℝ}
    (hX : ∀ m k s, X m k s ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : 1 ≤ t)
    (hsep : IsSeparatedAt
      (fun m k ↦ (pacCI δ (totalArms K) (empiricalMean I X t m k) (pullCount I t m k) t).1)
      (fun m k ↦ (pacCI δ (totalArms K) (empiricalMean I X t m k) (pullCount I t m k) t).2)
      (fun m ↦ defaultChooseInBandit (empiricalMean I X t m)))
    (m : Fin M) {k : Fin (K m)} (hk : k ≠ defaultChooseInBandit (empiricalMean I X t m)) :
    regretChangePotential (empiricalBestMean (empiricalMean I X t m))
        (empiricalMean I X t m k)
        (pacCI δ (totalArms K) (empiricalMean I X t m k) (pullCount I t m k) t).1
        (pacCI δ (totalArms K) (empiricalMean I X t m k) (pullCount I t m k) t).2 ≤ 0 ∧
      rcpPotentialAt (pacCI δ (totalArms K)) I X t ⟨m, k⟩ ≤ 0 := by
  let kHat := fun m' ↦ defaultChooseInBandit (empiricalMean I X t m')
  have hKm2 : 2 ≤ K m := by
    by_contra hlt
    exact hk ((Fin.subsingleton_iff_le_one.mpr (by omega)).elim k (kHat m))
  have hK2 : 2 ≤ totalArms K := by
    rw [totalArms_def]
    exact hKm2.trans (Finset.single_le_sum (fun m' _ ↦ Nat.zero_le (K m')) (Finset.mem_univ m))
  have hα_pos : 0 < pacAlphaAdapt δ (totalArms K) t :=
    pacAlphaAdapt_pos hδ.1 (by omega) (by omega)
  have hα_lt2 : pacAlphaAdapt δ (totalArms K) t < 2 := by
    rw [pacAlphaAdapt_def, div_lt_iff₀ (by
      have := Real.pi_pos; have : (0 : ℝ) < totalArms K := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega); positivity)]
    have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hK' : (2 : ℝ) ≤ totalArms K := by exact_mod_cast hK2
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht' : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith [ht1]
    have hKt : (2 : ℝ) ≤ (totalArms K : ℝ) * (t : ℝ) ^ 2 := by nlinarith [hK', ht']
    nlinarith [hpi, hKt, hδ.2]
  have hβ_pos : ∀ {n : ℕ}, 0 < n → 0 < pacBetaAdapt δ (totalArms K) t n := fun {n} hn ↦ by
    rw [pacBetaAdapt_of_pos _ _ _ hn]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact Real.sqrt_pos.mpr (div_pos (Real.log_pos ((one_lt_div hα_pos).mpr hα_lt2))
      (by positivity))
  have hStarEq : empiricalMean I X t m (kHat m) = empiricalBestMean (empiricalMean I X t m) :=
    muHat_defaultChooseInBandit _
  have hmu_k := empiricalMean_mem_Icc I X zero_le_one hX t m k
  have hmu_star := empiricalMean_mem_Icc I X zero_le_one hX t m (kHat m)
  have hUL := (isSeparatedAt_iff _ _ _).mp hsep m k hk
  have hnStar_ne : pullCount I t m (kHat m) ≠ 0 := by
    intro h0; rw [h0, pacCI_zero] at hUL
    rcases eq_or_ne (pullCount I t m k) 0 with hk0 | hk0
    · rw [hk0, pacCI_zero] at hUL; norm_num at hUL
    · rw [pacCI_def, pacInterval_of_ne_zero _ _ _ _ hk0, pacRawInterval_snd] at hUL
      linarith [lt_min zero_lt_one
        (by linarith [hmu_k.1, hβ_pos (Nat.pos_of_ne_zero hk0)] :
          0 < empiricalMean I X t m k + pacBetaAdapt δ (totalArms K) t (pullCount I t m k))]
  have hL_lt1 : (pacCI δ (totalArms K) (empiricalMean I X t m (kHat m))
      (pullCount I t m (kHat m)) t).1 < 1 := by
    rw [pacCI_def, pacInterval_of_ne_zero _ _ _ _ hnStar_ne, pacRawInterval_fst]
    exact max_lt zero_lt_one (by linarith [hmu_star.2, hβ_pos (Nat.pos_of_ne_zero hnStar_ne)])
  have hnk_ne : pullCount I t m k ≠ 0 := fun hk0 ↦ by rw [hk0, pacCI_zero] at hUL; linarith
  have hU_eq : (pacCI δ (totalArms K) (empiricalMean I X t m k) (pullCount I t m k) t).2 =
      empiricalMean I X t m k + pacBetaAdapt δ (totalArms K) t (pullCount I t m k) := by
    have hU_lt1 :
        (pacCI δ (totalArms K) (empiricalMean I X t m k) (pullCount I t m k) t).2 < 1 :=
      hUL.trans_lt hL_lt1
    rw [pacCI_def, pacInterval_of_ne_zero _ _ _ _ hnk_ne, pacRawInterval_snd] at hU_lt1 ⊢
    exact min_eq_right
      (lt_of_not_ge fun hge ↦ by rw [min_eq_left hge] at hU_lt1; exact lt_irrefl 1 hU_lt1).le
  have hL_eq : (pacCI δ (totalArms K) (empiricalMean I X t m (kHat m))
      (pullCount I t m (kHat m)) t).1 =
      empiricalMean I X t m (kHat m) -
        pacBetaAdapt δ (totalArms K) t (pullCount I t m (kHat m)) := by
    have hpos : 0 < (pacCI δ (totalArms K) (empiricalMean I X t m (kHat m))
        (pullCount I t m (kHat m)) t).1 := by
      linarith [hUL, hU_eq, hmu_k.1, hβ_pos (Nat.pos_of_ne_zero hnk_ne)]
    rw [pacCI_def, pacInterval_of_ne_zero _ _ _ _ hnStar_ne, pacRawInterval_fst] at hpos ⊢
    exact max_eq_right_of_lt (lt_of_not_ge fun hle ↦ (not_lt_of_ge (max_le le_rfl hle)) hpos)
  have hmu_ne : empiricalMean I X t m k ≠ empiricalBestMean (empiricalMean I X t m) := by
    rw [← hStarEq]
    linarith [hUL, hU_eq, hL_eq, hβ_pos (Nat.pos_of_ne_zero hnk_ne),
      hβ_pos (Nat.pos_of_ne_zero hnStar_ne)]
  refine ⟨by rw [regretChangePotential_of_ne hmu_ne, ← hStarEq]
             linarith [hUL, hU_eq, hL_eq, hβ_pos (Nat.pos_of_ne_zero hnStar_ne)], ?_⟩
  rw [rcpPotentialAt_def]; dsimp only
  rw [regretChangePotential_of_ne hmu_ne, pacCI_def, pacInterval_of_ne_zero _ _ _ _ hnk_ne,
    pacRawInterval_snd, ← hStarEq]
  have hsum_le : pullCount I t m k + pullCount I t m (kHat m) ≤ t := by
    have hpair : ({(⟨m, k⟩ : ArmIndex K), ⟨m, kHat m⟩} : Finset (ArmIndex K)).sum
        (fun p ↦ pullCount I t p.1 p.2) ≤ ∑ p : ArmIndex K, pullCount I t p.1 p.2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hne_pair : (⟨m, k⟩ : ArmIndex K) ≠ ⟨m, kHat m⟩ :=
      fun hEq ↦ hk (eq_of_heq (Sigma.mk.inj hEq).2)
    rwa [Finset.sum_pair hne_pair, sum_pullCount] at hpair
  linarith [hUL, hU_eq, hL_eq,
    pacBetaAdapt_succ_le_add hδ hK2 (Nat.pos_of_ne_zero hnk_ne)
      (Nat.pos_of_ne_zero hnStar_ne) hsum_le,
    min_le_right 1 (empiricalMean I X t m k +
      pacBetaAdapt δ (totalArms K) (t + 1) (pullCount I t m k))]

/-- When `IsSeparatedAt` holds at round `t ≥ 1` for `kHat = rcpPACRecommend δ X t` with
`δ ∈ (0, 1)` and `[0, 1]` rewards, every suboptimal arm `k ≠ kHat m` has non-positive regret
change potential (`≤ 0`) both at round `t` and at step `t` (`rcpPotentialAt`). -/
theorem rcpPotentialAt_pacCI_nonpos_of_isSeparatedAt {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    {X : (m : Fin M) → Fin (K m) → ℕ → ℝ} (hX : ∀ m k s, X m k s ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t)
    (hsep : IsSeparatedAt
      (fun m k ↦ (pacCI δ (totalArms K) (empiricalMean (rcpPACPullSeq δ X) X t m k)
        (pullCount (rcpPACPullSeq δ X) t m k) t).1)
      (fun m k ↦ (pacCI δ (totalArms K) (empiricalMean (rcpPACPullSeq δ X) X t m k)
        (pullCount (rcpPACPullSeq δ X) t m k) t).2)
      (rcpPACRecommend δ X t))
    (m : Fin M) {k : Fin (K m)} (hk : k ≠ rcpPACRecommend δ X t m) :
    regretChangePotential (empiricalBestMean (empiricalMean (rcpPACPullSeq δ X) X t m))
        (empiricalMean (rcpPACPullSeq δ X) X t m k)
        (pacCI δ (totalArms K) (empiricalMean (rcpPACPullSeq δ X) X t m k)
          (pullCount (rcpPACPullSeq δ X) t m k) t).1
        (pacCI δ (totalArms K) (empiricalMean (rcpPACPullSeq δ X) X t m k)
          (pullCount (rcpPACPullSeq δ X) t m k) t).2 ≤ 0 ∧
      rcpPotentialAt (pacCI δ (totalArms K)) (rcpPACPullSeq δ X) X t ⟨m, k⟩ ≤ 0 := by
  have hkDef : rcpPACRecommend δ X t =
      fun m' ↦ defaultChooseInBandit (empiricalMean (rcpPACPullSeq δ X) X t m') := by
    funext m'; rw [rcpPACRecommend_def, rcpRecommend_def, rcpPACPullSeq_def]
  rw [hkDef] at hsep hk
  exact rcpPotentialAt_pacCI_nonpos_of_isSeparatedAt_policy (rcpPACPullSeq δ X) hδ hX ht hsep m hk

section PACGuarantees

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measurable_stopped_rcpPACRecommend (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_meas : ∀ m k s, Measurable (X m k s))
    (m : Fin M) :
    Measurable fun ω ↦ rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω)
      (rcpPACStoppingTime δ X ω) m :=
  measurable_select_countable (rcpPACStoppingTime δ X)
    (fun ω t ↦ rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t m)
    (fun t ↦ ((measurable_rcpPACStoppingTime δ hX_meas) (measurableSet_singleton t)).congr
      (by ext; simp))
    (fun t ↦ measurable_rcpPACRecommend δ hX_meas t m)

private lemma ae_mem_pacSeparatedStopEvent_rcpPAC (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ}
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    ∀ᵐ ω ∂P, ω ∈ pacSeparatedStopEvent
      (fun ω t m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).1)
      (fun ω t m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).2)
      (fun ω t ↦ rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t)
      (rcpPACStoppingTime δ X) :=
  hhalt.mono fun _ hex ↦ by
    rw [rcpPACStoppingTime_def]
    exact mem_pacSeparatedStopEvent_pacStoppingTime
      (L := fun ω t m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).1)
      (U := fun ω t m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).2)
      (kHat := fun ω t ↦ rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t) hex

variable [IsProbabilityMeasure P]

/-- **End-to-end anytime uniform coverage of `RCP + PAC`**: for any i.i.d. `[0, 1]`-bounded
multi-bandit environment and `0 < δ`, the trajectory confidence intervals along `rcpPACPullSeq`
contain all true arm means simultaneously across all rounds `t ≥ 1` with probability `≥ 1 - δ`. -/
theorem rcpPAC_prob_uniformCoverageEvent_ge (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    1 - δ ≤ P.real (uniformCoverageEvent env δ
      (fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ X m k s ω)) X) :=
  prob_uniformCoverageEvent_ge env hδ
    (fun s ↦ (measurable_rcpPACPullSeq δ hX_meas s).aemeasurable)
    hX_indep (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean

/-- **Unconditional stopped error bound of `RCP + PAC`**: the probability that `rcpPACStoppingTime`
halts on confidence separation and `rcpPACRecommend` outputs any suboptimal arm is at most `δ`. -/
theorem rcpPAC_stopped_prob_error_le (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    let I := fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ X m k s ω)
    let kHat := fun ω t ↦ rcpPACRecommend δ (fun m k s ↦ X m k s ω) t
    let τ := rcpPACStoppingTime δ X
    P.real {ω | ω ∈ pacSeparatedStopEvent
        (fun ω t m k ↦ (armPacInterval δ I X ω t m k).1)
        (fun ω t m k ↦ (armPacInterval δ I X ω t m k).2) kHat τ ∧
      ∃ m, kHat ω (τ ω) m ∉ env.optimalArms m} ≤ δ :=
  prob_stopped_exists_notMem_optimalArms_le env
    (fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ X m k s ω)) hδ hX_indep
    (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean
    (fun ω t ↦ rcpPACRecommend δ (fun m k s ↦ X m k s ω) t) (rcpPACStoppingTime δ X)

/-- **End-to-end fixed-confidence familywise error guarantee of `RCP + PAC`** under almost-sure
confidence separation. -/
theorem rcpPAC_prob_exists_notMem_optimalArms_le (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    P.real {ω | ∃ m, rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω)
        (rcpPACStoppingTime δ X ω) m ∉ env.optimalArms m} ≤ δ :=
  pac_prob_exists_notMem_optimalArms_le env
    (fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ X m k s ω)) hδ hX_indep
    (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean
    (fun ω t ↦ rcpPACRecommend δ (fun m k s ↦ X m k s ω) t) (rcpPACStoppingTime δ X)
    (ae_mem_pacSeparatedStopEvent_rcpPAC δ hhalt)

/-- **End-to-end fixed-confidence average probability of error bound of `RCP + PAC`**:
`env.avgProbError P J ≤ δ` under almost-sure confidence separation. -/
theorem rcpPAC_avgProbError_le (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    env.avgProbError P (fun ω ↦ rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω)
      (rcpPACStoppingTime δ X ω)) ≤ δ :=
  pac_avgProbError_le env (fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ X m k s ω)) hδ hX_indep
    (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean
    (fun ω t ↦ rcpPACRecommend δ (fun m k s ↦ X m k s ω) t) (rcpPACStoppingTime δ X)
    (ae_mem_pacSeparatedStopEvent_rcpPAC δ hhalt)

/-- **End-to-end fixed-confidence zero-simple-regret guarantee of `RCP + PAC`**:
`1 - δ ≤ P.real {simpleRegret = 0}` under almost-sure confidence separation. -/
theorem rcpPAC_prob_simpleRegret_eq_zero_ge (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    1 - δ ≤ P.real {ω | env.simpleRegret
      (rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) (rcpPACStoppingTime δ X ω)) = 0} :=
  pac_prob_simpleRegret_eq_zero_ge env (fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ X m k s ω)) hδ
    hX_indep (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean
    (measurable_stopped_rcpPACRecommend δ hX_meas)
    (ae_mem_pacSeparatedStopEvent_rcpPAC δ hhalt)

/-- **End-to-end fixed-confidence expected simple regret bound of `RCP + PAC`**:
`env.expectedSimpleRegret P J ≤ env.bound * δ` under almost-sure confidence separation. -/
theorem rcpPAC_expectedSimpleRegret_le (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    env.expectedSimpleRegret P (fun ω ↦ rcpPACRecommend δ (fun m' k' s ↦ X m' k' s ω)
      (rcpPACStoppingTime δ X ω)) ≤ env.bound * δ :=
  pac_expectedSimpleRegret_le env (fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ X m k s ω)) hδ
    hX_indep (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean
    (measurable_stopped_rcpPACRecommend δ hX_meas)
    (ae_mem_pacSeparatedStopEvent_rcpPAC δ hhalt)

end PACGuarantees

end RCPPAC

end Papers.arxiv_2507_00451
