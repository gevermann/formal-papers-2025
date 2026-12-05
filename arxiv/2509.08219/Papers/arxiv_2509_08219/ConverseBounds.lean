module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Jiyoung
   Yun, Ashutosh Rai, Si-Hyeon Lee, Joonwoo Bae, "Enhancing Sum Capacity via Quantum and
   No-Signaling Cooperation Between Transmitters", arXiv:2509.08219v3,
   https://arxiv.org/abs/2509.08219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08219.GameChannels
public import Papers.arxiv_2509_08219.InterferenceChannels
public import Papers.arxiv_2509_08219.CHSHGame

public import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.ChannelCapacity.Converse
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Converse Sum-Capacity Upper Bounds and Strict Classical Suboptimality

Converse bounds from Section III-C1 (`Proposition 1`) of Nam, Park, Yun, Rai, Lee, and Bae
(`arXiv:2509.08219v3`):

1. **General cooperative sum-capacity converse (`Proposition 1`)**:
   `GameChannel.channelMutualInfo_le_maxWinSumRate`,
   `GameChannel.coopMACSumCapacity_le_maxWinSumRate`, and
   `GameChannel.coopICSumCapacity_le_maxWinSumRate` establishing
   $\mathcal{C}_s^r(P_{Y_{[K]} \mid X_{[K]}}^G) \le
     \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$
   for all $r \in \{\mathrm{C}, \mathrm{Q}, \mathrm{NS}\}$.
2. **Compactness attainment of $\overline{\mathcal{C}_s}$ and strict classical converse
   (`Proposition 1` for $r = \mathrm{C}$)**:
   `exists_prod_pmf_eq_macProductSumCapacity` showing that $\overline{\mathcal{C}_s}(W)$ is
   attained by a product input distribution, and
   `GameChannel.coopICSumCapacity_classical_lt_maxWinSumRate` establishing strict inequality
   $\mathcal{C}_s^{\mathrm{C}}(P_{Y_{[K]} \mid X_{[K]}}^G) <
     \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$
   whenever $p_w^{\mathrm{C}}(G) < 1$ and the uniform distribution is the unique capacity-achieving
   input for each winning subchannel (as required by Definition 3, item 2 of `arXiv:2509.08219v3`).
3. **Necessity of Definition 3's unique capacity-achieving input condition
   (`degenerateCHSHGameChannel`)**:
   explicit $2$-party CHSH game channel with a trivial second output alphabet showing that without
   uniqueness of the uniform subchannel maximizer, classical sum capacity can equal the winning
   sum rate even when $p_w^{\mathrm{C}}(G) < 1$.

## Main declarations

- `Papers.arxiv_2509_08219.GameChannel.channelMutualInfo_le_maxWinSumRate`,
  `Papers.arxiv_2509_08219.GameChannel.coopMACSumCapacity_le_maxWinSumRate`,
  `Papers.arxiv_2509_08219.GameChannel.coopICSumCapacity_le_maxWinSumRate`,
  `Papers.arxiv_2509_08219.exists_prod_pmf_eq_macProductSumCapacity`,
  `Papers.arxiv_2509_08219.GameChannel.coopICSumCapacity_classical_lt_maxWinSumRate`,
  `Papers.arxiv_2509_08219.GameChannel.coopMACSumCapacity_classical_lt_maxWinSumRate`,
  `Papers.arxiv_2509_08219.degenerateCHSHGameChannel`,
  `Papers.arxiv_2509_08219.coopICSumCapacity_classical_degenerateCHSHGameChannel_eq`.

## Source correspondence

In `2608_final.tex` (`arXiv:2509.08219v3`):
- Section III-C1, Proposition 1 (and Section II-A, Remark 1 for DM-MACs):
  `GameChannel.coopICSumCapacity_le_maxWinSumRate`,
  `GameChannel.coopMACSumCapacity_le_maxWinSumRate`,
  `GameChannel.coopICSumCapacity_classical_lt_maxWinSumRate`,
  `GameChannel.coopMACSumCapacity_classical_lt_maxWinSumRate`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset Function InformationTheory Set

namespace Papers.arxiv_2509_08219

/-! ### 1. Single-letter mutual information bound and general cooperative converse (`Prop. 1`) -/

section GeneralConverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-letter mutual information bound on a $G$-game channel (`Proposition 1`, proof):
$I_2(X_{[K]}; Y_{[K]}) \le \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$ for every input
distribution `p`. -/
theorem GameChannel.channelMutualInfo_le_maxWinSumRate
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))}
    (W : GameChannel (Y := Y) Wset) (hne : Wset.Nonempty)
    (p : PMF (∀ i : ι, Q i × A i)) :
    channelMutualInfo p W.channel ≤ W.maxWinSumRate := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hout_le : pmfEntropyBase 2 (channelOutputPMF p W.channel) ≤
      Real.logb 2 (Fintype.card (∀ i : ι, Y i)) := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, Real.logb]
    exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card _) hlog2.le
  have hcond_ge : (∑ i : ι, W.winSubchannelEntropy i) ≤
      ∑ x : ∀ i : ι, Q i × A i, (p x).toReal * pmfEntropyBase 2 (W.channel x) := by
    calc (∑ i : ι, W.winSubchannelEntropy i)
        = ∑ x : ∀ i : ι, Q i × A i,
            (p x).toReal * (∑ i : ι, W.winSubchannelEntropy i) := by
          rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ x : ∀ i : ι, Q i × A i,
            (p x).toReal * pmfEntropyBase 2 (W.channel x) := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hx : gameInputSplit x ∈ Wset
          · rw [W.pmfEntropyBase_channel_of_mem hx]
          · exact (W.sum_winSubchannelEntropy_lt_of_notMem hne hx).le
  have hmi_eq : channelMutualInfo p W.channel =
      pmfEntropyBase 2 (channelOutputPMF p W.channel) -
        ∑ x : ∀ i : ι, Q i × A i, (p x).toReal * pmfEntropyBase 2 (W.channel x) := by
    rw [channelMutualInfo_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      sub_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
    ring
  rw [hmi_eq, W.maxWinSumRate_eq_logb_card_pi_sub]
  linarith

private lemma one_sub_macAvgBlockError_pure_mul_sum_logb_le
    {X : ι → Type*} [∀ i, Fintype (X i)] {Ytilde : Type*} [Fintype Ytilde]
    {n : ℕ} {M : ι → ℕ} [∀ i, NeZero (M i)]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde)
    (f : (∀ i : ι, Fin (M i)) → (∀ i : ι, Fin n → X i))
    (dec : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))) :
    (1 - macAvgBlockError W (fun m ↦ PMF.pure (f m)) dec) *
        (∑ i : ι, Real.logb 2 (M i)) ≤
      (∑ j : Fin n, channelMutualInfo
        ((PMF.uniformFintype (∀ i : ι, Fin (M i))).map (fun m i ↦ f m i j)) W) + 1 := by
  let Msg := ∀ i : ι, Fin (M i)
  let encJoint : Msg → (Fin n → ∀ i : ι, X i) := fun m j i ↦ f m i j
  have hlog_sum : (∑ i : ι, Real.logb 2 (M i)) = Real.logb 2 (Fintype.card Msg) := by
    have hcard_ne : ∀ i ∈ (Finset.univ : Finset ι), (Fintype.card (Fin (M i)) : ℝ) ≠ 0 :=
      fun i _ ↦ Nat.cast_ne_zero.mpr (by simp [NeZero.ne (M i)])
    rw [Fintype.card_pi, Nat.cast_prod, Real.logb, Real.log_prod hcard_ne, Finset.sum_div]
    simp [Real.logb]
  rw [hlog_sum]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := Msg))) with hcard1 | hcard2
  · rw [← hcard1]
    norm_num [Real.logb]
    exact add_nonneg (Finset.sum_nonneg fun j _ ↦ channelMutualInfo_nonneg _ W) zero_le_one
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let _ : MeasurableSpace Msg := ⊤
    let _ : MeasurableSpace (Fin n → Ytilde) := ⊤
    have _ : DiscreteMeasurableSpace Msg := ⟨fun _ ↦ trivial⟩
    have _ : DiscreteMeasurableSpace (Fin n → Ytilde) := ⟨fun _ ↦ trivial⟩
    let u : PMF Msg := PMF.uniformFintype Msg
    let V : DiscreteChannel Msg (Fin n → Ytilde) := dmcExtend n W ∘ encJoint
    let q : PMF (Msg × (Fin n → Ytilde)) := channelJointPMF u V
    let P : MeasureTheory.Measure (Msg × (Fin n → Ytilde)) := q.toMeasure
    let m₀ : Msg := Classical.arbitrary Msg
    let dec' : (Fin n → Ytilde) → Msg := fun y ↦ (dec y).getD m₀
    have hmap_fst : P.map Prod.fst = u.toMeasure := by
      dsimp [P, q]
      rw [PMF.toMeasure_map Prod.fst _ measurable_fst, map_fst_channelJointPMF]
    have hent_U : shannonEntropyRVReal Prod.fst P = Real.log (Fintype.card Msg) := by
      rw [shannonEntropyRVReal_def, hmap_fst, shannonEntropyReal_toMeasure,
        (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl]
    have hmi_eq : (mutualInfoRV Prod.fst Prod.snd P).toReal =
        Real.log 2 * channelMutualInfo u V := by
      have hid : P.map (fun ω : Msg × (Fin n → Ytilde) ↦ (ω.1, ω.2)) = P :=
        MeasureTheory.Measure.map_id
      rw [mutualInfoRV_def, hid]
      have hbr := toReal_mutualInfo_channelJointPMF u V
      dsimp [P, q]
      linarith [(div_eq_iff hlog2.ne').mp hbr]
    have hmi_le : (mutualInfoRV Prod.fst Prod.snd P).toReal ≤
        Real.log 2 * (∑ j : Fin n,
          channelMutualInfo (u.map (fun m i ↦ f m i j)) W) := by
      rw [hmi_eq]; dsimp [V]
      rw [channelMutualInfo_comp_left]
      refine mul_le_mul_of_nonneg_left ?_ hlog2.le
      exact (channelMutualInfo_dmcExtend_le_sum n W (u.map encJoint)).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ by
          have hcomp : (u.map encJoint).map (fun x ↦ x j) = u.map (fun m i ↦ f m i j) := by
            rw [PMF.map_comp]; rfl
          rw [hcomp])
    have herr_le : P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} ≤
        macAvgBlockError W (fun m ↦ PMF.pure (f m)) dec := by
      classical
      let S : Finset (Msg × (Fin n → Ytilde)) :=
        Finset.univ.filter fun ω ↦ dec' ω.2 ≠ ω.1
      have hS : ({ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} :
          Set (Msg × (Fin n → Ytilde))) = (S : Set (Msg × (Fin n → Ytilde))) := by
        ext ω; simp [S]
      have hbi : (S : Set (Msg × (Fin n → Ytilde))) =
          ⋃ ω ∈ S, ({ω} : Set (Msg × (Fin n → Ytilde))) := by
        ext ω; simp
      rw [hS, MeasureTheory.Measure.real, hbi,
        MeasureTheory.measure_biUnion_finset
          (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun _ _ ↦ measurableSet_singleton _),
        ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top P _, Finset.sum_filter]
      have hsing : ∀ ω : Msg × (Fin n → Ytilde),
          (P {ω}).toReal =
            (Fintype.card Msg : ℝ)⁻¹ * (dmcExtend n W (encJoint ω.1) ω.2).toReal :=
        fun ⟨m, y⟩ ↦ by
          dsimp [P, q, u, V]
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            channelJointPMF_apply, PMF.uniformFintype_apply, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]; rfl
      simp_rw [hsing, Fintype.sum_prod_type]
      rw [macAvgBlockError_def, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_le_sum (N := ℝ) fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single (f m)]
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum (N := ℝ) fun y _ ↦ ?_
        by_cases h1 : dec' y ≠ m
        · have h2 : dec y ≠ some m := fun heq ↦ h1 (by simp [dec', heq])
          simp [h1, h2, Msg, encJoint, Fintype.card_pi, PMF.pure_apply, dmcExtend_apply,
            PMF.pi_apply, ENNReal.toReal_prod]
        · simp only [h1, ↓reduceIte]; positivity
      · intro x _ hx
        rw [Finset.sum_eq_zero (M := ℝ) fun y _ ↦ ?_, mul_zero]
        by_cases hy : dec y ≠ some m <;> simp [hy, PMF.pure_apply, hx]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P) (gHat := dec') hcard2
      measurable_fst.aemeasurable measurable_snd.aemeasurable Measurable.of_discrete
    have hcond_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := P) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [hent_U] at hcond_eq
    have hcard_ge2 : (2 : ℝ) ≤ Fintype.card Msg := by exact_mod_cast hcard2
    have hlog_mono : Real.log ((Fintype.card Msg : ℝ) - 1) ≤ Real.log (Fintype.card Msg) :=
      Real.log_le_log (by linarith) (by linarith)
    have hpe_nn : 0 ≤ P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} :=
      MeasureTheory.measureReal_nonneg
    have hmul_log : P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} *
        Real.log ((Fintype.card Msg : ℝ) - 1) ≤
        P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} * Real.log (Fintype.card Msg) :=
      mul_le_mul_of_nonneg_left hlog_mono hpe_nn
    have hmain : (1 - P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1}) *
        Real.log (Fintype.card Msg) ≤
        Real.log 2 * ((∑ j : Fin n,
          channelMutualInfo (u.map (fun m i ↦ f m i j)) W) + 1) := by linarith
    have hstep : (1 - macAvgBlockError W (fun m ↦ PMF.pure (f m)) dec) *
        Real.log (Fintype.card Msg) ≤
        (1 - P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1}) *
          Real.log (Fintype.card Msg) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2]
    linarith

private lemma sum_pi_eval_toReal_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (π : α → PMF β) (a₀ : α) (b₀ : β) :
    (∑ f : α → β, (PMF.pi π f).toReal * (if f a₀ = b₀ then (1 : ℝ) else 0)) =
      (π a₀ b₀).toReal := by
  let e : (α → β) ≃ β × ({a : α // a ≠ a₀} → β) := Equiv.piSplitAt a₀ (fun _ ↦ β)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (b : β) (h : {a : α // a ≠ a₀} → β),
      (PMF.pi π (e.symm (b, h))).toReal * (if e.symm (b, h) a₀ = b₀ then (1 : ℝ) else 0) =
        ((π a₀ b).toReal * (if b = b₀ then (1 : ℝ) else 0)) *
          ∏ a : {a : α // a ≠ a₀}, (π a.1 (h a)).toReal := fun b h ↦ by
    have ha₀ : e.symm (b, h) a₀ = b := by simp [e]
    rw [ha₀, PMF.pi_apply, ENNReal.toReal_prod,
      Fintype.prod_eq_mul_prod_subtype_ne _ a₀, ha₀]
    have hrest : (∏ a : {a : α // a ≠ a₀}, (π a.1 (e.symm (b, h) a.1)).toReal) =
        ∏ a : {a : α // a ≠ a₀}, (π a.1 (h a)).toReal :=
      Finset.prod_congr rfl fun a _ ↦ by simp [e, a.2]
    rw [hrest]; ring
  have hsub : (∑ h : {a : α // a ≠ a₀} → β,
      ∏ a : {a : α // a ≠ a₀}, (π a.1 (h a)).toReal) = 1 := by
    rw [← Fintype.prod_sum fun (a : {a : α // a ≠ a₀}) (b : β) ↦ (π a.1 b).toReal]
    simp [PMF.sum_toReal_eq_one]
  simp_rw [hterm, ← Finset.mul_sum, hsub, mul_one]
  rw [Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb; simp [hb]
  · intro hb; exact False.elim (hb (Finset.mem_univ b₀))

/-- Multi-letter Fano converse inequality for arbitrary stochastic cooperative encoders:
if `∀ p, channelMutualInfo p W ≤ C_max`, then for any stochastic encoder `enc` and decoder `dec`,
`(1 - macAvgBlockError W enc dec) * ∑ i, log₂ (M i) ≤ n * C_max + 1`. -/
theorem one_sub_macAvgBlockError_mul_sum_logb_le_of_bound
    {X : ι → Type*} [∀ i, Fintype (X i)] {Ytilde : Type*} [Fintype Ytilde]
    {n : ℕ} {M : ι → ℕ} (hM : ∀ i, 1 ≤ M i)
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) {C_max : ℝ}
    (hC : ∀ p : PMF (∀ i : ι, X i), channelMutualInfo p W ≤ C_max)
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))) :
    (1 - macAvgBlockError W enc dec) * (∑ i : ι, Real.logb 2 (M i)) ≤
      (n : ℝ) * C_max + 1 := by
  classical
  have hneM : ∀ i, NeZero (M i) := fun i ↦ ⟨Nat.ne_of_gt (hM i)⟩
  let Msg := ∀ i : ι, Fin (M i)
  let BlockIn := ∀ i : ι, Fin n → X i
  let μ : PMF (Msg → BlockIn) := PMF.pi enc
  have herr_mix : macAvgBlockError W enc dec =
      ∑ f : Msg → BlockIn, (μ f).toReal *
        macAvgBlockError W (fun m ↦ PMF.pure (f m)) dec := by
    rw [macAvgBlockError_def, Finset.sum_div]
    have hterm : ∀ f : Msg → BlockIn,
        (μ f).toReal * macAvgBlockError W (fun m ↦ PMF.pure (f m)) dec =
          (∑ m : Msg, ∑ x : BlockIn, ∑ y : Fin n → Ytilde,
            @ite ℝ (dec y ≠ some m) (Classical.propDecidable _)
              (((μ f).toReal * (if f m = x then (1 : ℝ) else 0)) *
                (dmcExtend n W (fun j i ↦ x i j) y).toReal) 0) /
            (Fintype.card Msg : ℝ) := fun f ↦ by
      rw [macAvgBlockError_def, mul_div_assoc', Finset.mul_sum (a := (μ f).toReal)]
      congr 1
      refine Finset.sum_congr (M := ℝ) rfl fun m _ ↦ ?_
      rw [Finset.mul_sum (a := (μ f).toReal)]
      refine Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_
      rw [Finset.mul_sum (a := (μ f).toReal)]
      refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
      by_cases hy : dec y ≠ some m
      · by_cases hx : f m = x <;> simp [hy, hx, Ne.symm, PMF.pure_apply]
      · simp [hy]
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun m _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
    by_cases hy : dec y ≠ some m
    · simp only [eq_true hy, ↓reduceIte, ← Finset.sum_mul]
      congr 1
      exact (sum_pi_eval_toReal_eq enc m x).symm
    · simp only [eq_false hy, ↓reduceIte, Finset.sum_const_zero]
  have h1_sub : (1 - macAvgBlockError W enc dec) * (∑ i : ι, Real.logb 2 (M i)) =
      ∑ f : Msg → BlockIn, (μ f).toReal *
        ((1 - macAvgBlockError W (fun m ↦ PMF.pure (f m)) dec) *
          (∑ i : ι, Real.logb 2 (M i))) := by
    have h1 : (1 : ℝ) = ∑ f : Msg → BlockIn, (μ f).toReal := μ.sum_toReal_eq_one.symm
    rw [herr_mix]
    conv_lhs => rw [h1, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ by ring
  rw [h1_sub]
  calc ∑ f : Msg → BlockIn, (μ f).toReal *
        ((1 - macAvgBlockError W (fun m ↦ PMF.pure (f m)) dec) *
          (∑ i : ι, Real.logb 2 (M i)))
      ≤ ∑ f : Msg → BlockIn, (μ f).toReal * ((n : ℝ) * C_max + 1) := by
        refine Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hf := one_sub_macAvgBlockError_pure_mul_sum_logb_le W f dec
        have hsum_le : (∑ j : Fin n, channelMutualInfo
            ((PMF.uniformFintype Msg).map (fun m i ↦ f m i j)) W) ≤ (n : ℝ) * C_max := by
          calc (∑ j : Fin n, _) ≤ ∑ _j : Fin n, C_max :=
                Finset.sum_le_sum fun j _ ↦ hC _
            _ = (n : ℝ) * C_max := by simp
        linarith
    _ = (n : ℝ) * C_max + 1 := by
        rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]

private lemma GameChannel.sum_le_maxWinSumRate_of_mem_coopMACCapacityRegion
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))}
    (W : GameChannel (Y := Y) Wset) (hne : Wset.Nonempty) (r : CooperationType)
    {R : ι → ℝ} (hR : R ∈ coopMACCapacityRegion r W.channel) :
    (∑ i : ι, R i) ≤ W.maxWinSumRate := by
  have hach : ∀ R' : ι → ℝ, IsAchievableCoopMACRate r W.channel R' →
      (∑ i : ι, R' i) ≤ W.maxWinSumRate := by
    rintro R' ⟨_, M, C, hM, herr⟩
    have hev : ∀ᶠ n in Filter.atTop,
        (1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) *
          (∑ i : ι, R' i) ≤ W.maxWinSumRate + 1 / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hM1 : ∀ i, 1 ≤ M n i := fun i ↦ (hM n hn1 i).1
      have hpe_le : macAvgBlockError W.channel (C n).encoder (C n).decoder ≤ 1 :=
        macAvgBlockError_le_one hM1 W.channel _ _
      have hfano := one_sub_macAvgBlockError_mul_sum_logb_le_of_bound hM1 W.channel
        (fun p ↦ W.channelMutualInfo_le_maxWinSumRate hne p) (C n).encoder (C n).decoder
      have hsumR : (∑ i : ι, R' i) ≤ (∑ i : ι, Real.logb 2 (M n i)) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ (le_div_iff₀ hn_pos).mp (hM n hn1 i).2
      calc (1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) * (∑ i : ι, R' i)
          ≤ (1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) *
              ((∑ i : ι, Real.logb 2 (M n i)) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsumR (sub_nonneg.mpr hpe_le)
        _ = ((1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) *
              (∑ i : ι, Real.logb 2 (M n i))) / (n : ℝ) := (mul_div_assoc _ _ _).symm
        _ ≤ ((n : ℝ) * W.maxWinSumRate + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right hfano hn_pos.le
        _ = W.maxWinSumRate + 1 / (n : ℝ) := by
            rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
    have hlhs : Filter.Tendsto
        (fun n ↦ (1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) *
          (∑ i : ι, R' i)) Filter.atTop (nhds (∑ i : ι, R' i)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul_const (∑ i : ι, R' i)
    have hrhs : Filter.Tendsto (fun n : ℕ ↦ W.maxWinSumRate + 1 / (n : ℝ))
        Filter.atTop (nhds W.maxWinSumRate) := by
      simpa [one_div] using
        (tendsto_const_nhds (x := W.maxWinSumRate)).add tendsto_one_div_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto hlhs hrhs hev
  have hsum_cont : Continuous (fun R' : ι → ℝ ↦ ∑ i : ι, R' i) := by
    have haux : ∀ s : Finset ι, Continuous (fun R' : ι → ℝ ↦ ∑ i ∈ s, R' i) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_apply a).add ih
    exact haux Finset.univ
  have hclosed : IsClosed {R' : ι → ℝ | (∑ i : ι, R' i) ≤ W.maxWinSumRate} :=
    isClosed_le hsum_cont continuous_const
  exact closure_minimal (fun _ hA ↦ hach _ hA) hclosed hR

/-- **Proposition 1 (DM-MAC general converse, `Remark 1` + `Section III-C1`)**: for any $G$-game
channel `W` with nonempty winning set and any cooperation class
`r ∈ {.classical, .quantum, .noSignaling}`,
$\mathcal{C}_s^{\mathrm{MAC}, r}(P_{Y_{[K]} \mid X_{[K]}}^G) \le
  \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$. -/
theorem GameChannel.coopMACSumCapacity_le_maxWinSumRate
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))}
    (W : GameChannel (Y := Y) Wset) (hne : Wset.Nonempty) (r : CooperationType) :
    coopMACSumCapacity r W.channel ≤ W.maxWinSumRate := by
  rw [coopMACSumCapacity_def]
  exact csSup_le ⟨0, ⟨0, subset_closure (isAchievableCoopMACRate_zero r W.channel), by simp⟩⟩
    fun _ ⟨R, hR, hsum⟩ ↦
      hsum ▸ W.sum_le_maxWinSumRate_of_mem_coopMACCapacityRegion hne r hR

/-- **Proposition 1 (DM-IC general converse, `Section III-C1`)**: for any $G$-game channel `W` with
nonempty winning set and any cooperation class `r ∈ {.classical, .quantum, .noSignaling}`,
$\mathcal{C}_s^r(P_{Y_{[K]} \mid X_{[K]}}^G) \le
  \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$. -/
theorem GameChannel.coopICSumCapacity_le_maxWinSumRate
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))}
    (W : GameChannel (Y := Y) Wset) (hne : Wset.Nonempty) (r : CooperationType) :
    coopICSumCapacity r W.channel ≤ W.maxWinSumRate := by
  have hbdd : BddAbove ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' coopMACCapacityRegion r W.channel) :=
    ⟨W.maxWinSumRate, by
      rintro _ ⟨R, hR, rfl⟩
      exact W.sum_le_maxWinSumRate_of_mem_coopMACCapacityRegion hne r hR⟩
  exact (coopICSumCapacity_le_coopMACSumCapacity r W.channel hbdd).trans
    (W.coopMACSumCapacity_le_maxWinSumRate hne r)

end GeneralConverse

/-! ### 2. Compactness attainment of $\overline{\mathcal{C}_s}$ and strict classical converse -/

section StrictClassicalConverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_finset_sum_fun {E α : Type*} [TopologicalSpace E]
    (s : Finset α) (g : α → E → ℝ) (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous (fun f : E ↦ ∑ a ∈ s, g a f) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- By compactness of the finite product probability simplex and continuity of mutual information,
$\overline{\mathcal{C}_s}(W) = \sup_{P_{X_1}\cdots P_{X_K}} I_2(X_{[K]}; Y)$ is attained by a
product input distribution `pX`. -/
theorem exists_prod_pmf_eq_macProductSumCapacity
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {Ytilde : Type*} [Fintype Ytilde]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    ∃ pX : ∀ i : ι, PMF (X i),
      channelMutualInfo (PMF.pi pX) W = macProductSumCapacity W := by
  classical
  let E := ∀ i : ι, X i → ℝ
  let Δ : Set E := Set.pi Set.univ fun i : ι ↦
    {f : X i → ℝ | (∀ x : X i, 0 ≤ f x ∧ f x ≤ 1) ∧ ∑ x : X i, f x = 1}
  let box : Set E := Set.pi Set.univ fun i : ι ↦
    Set.pi Set.univ fun _ : X i ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hΔ_sub : Δ ⊆ box := fun f hf i _ x _ ↦ (hf i trivial).1 x
  have heval : ∀ (i : ι) (x : X i), Continuous (fun f : E ↦ f i x) := fun i x ↦
    (continuous_apply x).comp (continuous_apply i)
  have hΔ_closed : IsClosed Δ := by
    have heq : Δ =
        (⋂ (i : ι) (x : X i), {f : E | 0 ≤ f i x ∧ f i x ≤ 1}) ∩
        (⋂ (i : ι), {f : E | ∑ x : X i, f i x = 1}) := by
      ext f
      simp only [Δ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨fun i x ↦ (h i trivial).1 x, fun i ↦ (h i trivial).2⟩,
        fun ⟨h1, h2⟩ i _ ↦ ⟨fun x ↦ h1 i x, h2 i⟩⟩
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun x ↦
        IsClosed.inter
          (isClosed_le continuous_const (heval i x))
          (isClosed_le (heval i x) continuous_const))
      (isClosed_iInter fun i ↦ isClosed_eq
        (continuous_finset_sum_fun Finset.univ (fun x (f : E) ↦ f i x) fun x _ ↦ heval i x)
        continuous_const)
  have hΔ_compact : IsCompact Δ := hbox.of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_ne : Δ.Nonempty := by
    refine ⟨fun i x ↦ (PMF.uniformFintype (X i) x).toReal, fun i _ ↦ ⟨fun x ↦ ?_, ?_⟩⟩
    · exact ⟨ENNReal.toReal_nonneg,
        (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ x) ENNReal.one_ne_top).mpr
          (PMF.coe_le_one _ x)⟩
    · exact (PMF.uniformFintype (X i)).sum_toReal_eq_one
  let pProd : E → (∀ i : ι, X i) → ℝ := fun f x ↦ ∏ i : ι, f i (x i)
  let pOut : E → Ytilde → ℝ := fun f y ↦ ∑ x : ∀ i : ι, X i, pProd f x * (W x y).toReal
  let Φ : E → ℝ := fun f ↦
    ((∑ y : Ytilde, Real.negMulLog (pOut f y)) -
      ∑ x : ∀ i : ι, X i, pProd f x * pmfShannonEntropyReal (W x)) / Real.log 2
  have hpProd_cont : ∀ x : ∀ i : ι, X i, Continuous (fun f : E ↦ pProd f x) := fun x ↦ by
    dsimp [pProd]
    have hfinset_prod_cont : ∀ (s : Finset ι), Continuous (fun f : E ↦ ∏ i ∈ s, f i (x i)) := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (heval a (x a)).mul ih
    exact hfinset_prod_cont Finset.univ
  have hpOut_cont : ∀ y : Ytilde, Continuous (fun f : E ↦ pOut f y) := fun y ↦ by
    dsimp [pOut]
    exact continuous_finset_sum_fun Finset.univ
      (fun x (f : E) ↦ pProd f x * (W x y).toReal)
      fun x _ ↦ (hpProd_cont x).mul_const ((W x y).toReal)
  have hΦ_cont : Continuous Φ := by
    dsimp [Φ]
    refine Continuous.div_const (Continuous.sub ?_ ?_) _
    · exact continuous_finset_sum_fun Finset.univ (fun y (f : E) ↦ Real.negMulLog (pOut f y))
        fun y _ ↦ Real.continuous_negMulLog.comp (hpOut_cont y)
    · exact continuous_finset_sum_fun Finset.univ
        (fun x (f : E) ↦ pProd f x * pmfShannonEntropyReal (W x))
        fun x _ ↦ (hpProd_cont x).mul_const (pmfShannonEntropyReal (W x))
  have hΦ_pmf : ∀ pX : ∀ i : ι, PMF (X i),
      Φ (fun i x ↦ (pX i x).toReal) = channelMutualInfo (PMF.pi pX) W := fun pX ↦ by
    have hprod_eq : ∀ x : ∀ i : ι, X i,
        pProd (fun i z ↦ (pX i z).toReal) x = (PMF.pi pX x).toReal := fun x ↦ by
      dsimp [pProd]; rw [ENNReal.toReal_prod]
    have hout_eq : ∀ y : Ytilde,
        pOut (fun i z ↦ (pX i z).toReal) y = (channelOutputPMF (PMF.pi pX) W y).toReal :=
      fun y ↦ by
        dsimp [pOut]; simp_rw [hprod_eq]; rw [toReal_channelOutputPMF_apply]
    dsimp [Φ]
    simp_rw [hout_eq, hprod_eq]
    rw [channelMutualInfo_def, pmfShannonEntropyReal_def]
  have himg_eq : Φ '' Δ =
      Set.range (fun pX : ∀ i : ι, PMF (X i) ↦ channelMutualInfo (PMF.pi pX) W) := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      let pX : ∀ i : ι, PMF (X i) := fun i ↦
        PMF.ofFintype (fun x : X i ↦ ENNReal.ofReal (f i x)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ ((hf i trivial).1 x).1,
            (hf i trivial).2, ENNReal.ofReal_one])
      have hpX_coe : (fun (i : ι) (x : X i) ↦ (pX i x).toReal) = f := by
        funext i x
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal ((hf i trivial).1 x).1]
      refine ⟨pX, ?_⟩
      dsimp only
      rw [← hΦ_pmf pX, hpX_coe]
    · rintro ⟨pX, rfl⟩
      refine ⟨fun i x ↦ (pX i x).toReal, fun i _ ↦ ⟨fun x ↦ ?_, ?_⟩, hΦ_pmf pX⟩
      · exact ⟨ENNReal.toReal_nonneg,
          (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ x) ENNReal.one_ne_top).mpr
            (PMF.coe_le_one _ x)⟩
      · exact (pX i).sum_toReal_eq_one
  have hmem := (hΔ_compact.image hΦ_cont).sSup_mem (hΔ_ne.image Φ)
  rw [himg_eq, ← macProductSumCapacity_def] at hmem
  exact hmem

private lemma map_eval_uniformFintype_pi {Y : ι → Type*} [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (Y i)] (i : ι) :
    (PMF.uniformFintype (∀ j : ι, Y j)).map (fun y ↦ y i) = PMF.uniformFintype (Y i) := by
  classical
  ext y_i
  refine (ENNReal.toReal_eq_toReal_iff'
    (((PMF.uniformFintype (∀ j : ι, Y j)).map (fun y ↦ y i)).apply_ne_top y_i)
    ((PMF.uniformFintype (Y i)).apply_ne_top y_i)).mp ?_
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun y _ ↦ by
      split_ifs <;> simp [Finset.prod_ne_zero_iff, Fintype.card_ne_zero]]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  let e : (∀ j : ι, Y j) ≃ Y i × (∀ j : {j : ι // j ≠ i}, Y j.1) := Equiv.piSplitAt i Y
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hcard_prod : (Fintype.card (∀ j : ι, Y j) : ℝ) =
      (Fintype.card (Y i) : ℝ) * (Fintype.card (∀ j : {j : ι // j ≠ i}, Y j.1) : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hterm : ∀ (b : Y i) (h : ∀ j : {j : ι // j ≠ i}, Y j.1),
      (if y_i = e.symm (b, h) i then (Fintype.card (∀ j : ι, Y j) : ℝ)⁻¹ else 0) =
        if y_i = b then (Fintype.card (∀ j : ι, Y j) : ℝ)⁻¹ else 0 := fun b h ↦ by
    have hi : e.symm (b, h) i = b := by simp [e]
    rw [hi]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_eq_single y_i]
  · simp only [↓reduceIte, hcard_prod, mul_inv]
    have hne : (Fintype.card (∀ j : {j : ι // j ≠ i}, Y j.1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hb; exact False.elim (hb (Finset.mem_univ y_i))

/-- **Proposition 1 (`Section III-C1`, strict product-input MAC bound)**:
when $p_w^{\mathrm{C}}(G) < 1$ and the uniform input `PMF.uniformFintype (Q i)` is the unique
capacity-achieving distribution for every winning subchannel `W.subchannel i`, the product-input
MAC sum-capacity upper bound $\overline{\mathcal{C}_s}(P_{Y_{[K]} \mid X_{[K]}}^G)$ is strictly
smaller than the winning sum rate:
$\overline{\mathcal{C}_s}(P_{Y_{[K]} \mid X_{[K]}}^G) <
  \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$. -/
theorem GameChannel.macProductSumCapacity_lt_maxWinSumRate
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    (hne : G.winningSet.Nonempty) (hclass_lt : maxGameWinProb .classical G < 1)
    (huniq : ∀ i : ι, optimalInputSet (W.subchannel i) = {PMF.uniformFintype (Q i)}) :
    macProductSumCapacity W.channel < W.maxWinSumRate := by
  classical
  by_contra hnot
  push Not at hnot
  have hprod_le : macProductSumCapacity W.channel ≤ W.maxWinSumRate := by
    rw [macProductSumCapacity_def]
    exact csSup_le ⟨channelMutualInfo (PMF.pi fun i ↦ PMF.uniformFintype (Q i × A i)) W.channel,
      ⟨fun i ↦ PMF.uniformFintype (Q i × A i), rfl⟩⟩
      fun _ ⟨pX, hp⟩ ↦ hp ▸ W.channelMutualInfo_le_maxWinSumRate hne (PMF.pi pX)
  have hprod_eq : macProductSumCapacity W.channel = W.maxWinSumRate := le_antisymm hprod_le hnot
  obtain ⟨pX, hpX_eq⟩ := exists_prod_pmf_eq_macProductSumCapacity W.channel
  rw [hprod_eq] at hpX_eq
  let pJoint := PMF.pi pX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmi_decomp : W.maxWinSumRate - channelMutualInfo pJoint W.channel =
      (Real.logb 2 (Fintype.card (∀ i : ι, Y i)) -
        pmfEntropyBase 2 (channelOutputPMF pJoint W.channel)) +
      ∑ x : ∀ i : ι, Q i × A i, (pJoint x).toReal *
        (pmfEntropyBase 2 (W.channel x) - ∑ i : ι, W.winSubchannelEntropy i) := by
    rw [channelMutualInfo_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      sub_div, Finset.sum_div, W.maxWinSumRate_eq_logb_card_pi_sub]
    have hsum_ent : (∑ x : ∀ i : ι, Q i × A i,
        (pJoint x).toReal * (∑ i : ι, W.winSubchannelEntropy i)) =
        ∑ i : ι, W.winSubchannelEntropy i := by
      rw [← Finset.sum_mul, pJoint.sum_toReal_eq_one, one_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_ent, pmfEntropyBase_def, Nat.cast_ofNat,
      ← pmfShannonEntropyReal_def]
    ring_nf
  rw [hpX_eq, sub_self] at hmi_decomp
  have hout_le : pmfEntropyBase 2 (channelOutputPMF pJoint W.channel) ≤
      Real.logb 2 (Fintype.card (∀ i : ι, Y i)) := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, Real.logb]
    exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card _) hlog2.le
  have hcond_term_nn : ∀ x : ∀ i : ι, Q i × A i,
      0 ≤ (pJoint x).toReal *
        (pmfEntropyBase 2 (W.channel x) - ∑ i : ι, W.winSubchannelEntropy i) := fun x ↦ by
    refine mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ?_)
    by_cases hx : gameInputSplit x ∈ G.winningSet
    · rw [W.pmfEntropyBase_channel_of_mem hx]
    · exact (W.sum_winSubchannelEntropy_lt_of_notMem hne hx).le
  have hcond_sum_nn : 0 ≤ ∑ x : ∀ i : ι, Q i × A i,
      (pJoint x).toReal * (pmfEntropyBase 2 (W.channel x) - ∑ i : ι, W.winSubchannelEntropy i) :=
    Finset.sum_nonneg fun x _ ↦ hcond_term_nn x
  have hout_eq_log : pmfEntropyBase 2 (channelOutputPMF pJoint W.channel) =
      Real.logb 2 (Fintype.card (∀ i : ι, Y i)) := by linarith
  have hcond_sum_zero : (∑ x : ∀ i : ι, Q i × A i,
      (pJoint x).toReal *
        (pmfEntropyBase 2 (W.channel x) - ∑ i : ι, W.winSubchannelEntropy i)) = 0 := by linarith
  have hout_unif : channelOutputPMF pJoint W.channel = PMF.uniformFintype (∀ i : ι, Y i) := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, Real.logb,
      div_left_inj₀ hlog2.ne'] at hout_eq_log
    exact (pmfShannonEntropyReal_eq_log_card_iff _).mp hout_eq_log
  have hsupp_win : ∀ x : ∀ i : ι, Q i × A i, pJoint x ≠ 0 → gameInputSplit x ∈ G.winningSet := by
    intro x hx0
    by_contra hnot_win
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hcond_term_nn z).mp
      hcond_sum_zero x (Finset.mem_univ x)
    have hp_pos : 0 < (pJoint x).toReal :=
      ENNReal.toReal_pos hx0 (pJoint.apply_ne_top x)
    have hlt_ent := W.sum_winSubchannelEntropy_lt_of_notMem hne hnot_win
    nlinarith
  let qDist : ∀ i : ι, PMF (Q i) := fun i ↦ (pX i).map Prod.fst
  have hqDist_unif : ∀ i : ι, qDist i = PMF.uniformFintype (Q i) := by
    intro i
    have hmem_opt : qDist i ∈ optimalInputSet (W.subchannel i) := by
      rw [(W.subchannel_weaklySymmetric i).mem_optimalInputSet_iff]
      have hmarg : (channelOutputPMF pJoint W.channel).map (fun y ↦ y i) =
          channelOutputPMF (qDist i) (W.subchannel i) := by
        ext y_i
        refine (ENNReal.toReal_eq_toReal_iff'
          (((channelOutputPMF pJoint W.channel).map (fun y ↦ y i)).apply_ne_top y_i)
          ((channelOutputPMF (qDist i) (W.subchannel i)).apply_ne_top y_i)).mp ?_
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun y _ ↦ by
            split_ifs <;> simp [(channelOutputPMF _ _).apply_ne_top y]]
        simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, toReal_channelOutputPMF_apply]
        have hpush : ∀ y : ∀ j : ι, Y j,
            (if y_i = y i then ∑ x : ∀ j : ι, Q j × A j, (pJoint x).toReal * (W.channel x y).toReal
              else 0) =
              ∑ x : ∀ j : ι, Q j × A j,
                if y_i = y i then (pJoint x).toReal * (W.channel x y).toReal else 0 :=
          fun y ↦ by split_ifs <;> simp
        simp_rw [hpush]
        rw [Finset.sum_comm]
        have hinner : ∀ x : ∀ j : ι, Q j × A j,
            (∑ y : ∀ j : ι, Y j,
              if y_i = y i then (pJoint x).toReal * (W.channel x y).toReal else 0) =
              (pJoint x).toReal * (W.subchannel i (x i).1 y_i).toReal := fun x ↦ by
          by_cases hx0 : pJoint x = 0
          · simp [hx0]
          · have hx_win := hsupp_win x hx0
            have hchan : ∀ y : ∀ j : ι, Y j,
                (W.channel x y).toReal = ∏ j : ι, (W.subchannel j (x j).1 (y j)).toReal :=
              fun y ↦ by rw [W.channel_eq_pi_of_mem x hx_win, PMF.pi_apply, ENNReal.toReal_prod]
            have hite_mul : ∀ y : ∀ j : ι, Y j,
                (if y_i = y i then (pJoint x).toReal * (W.channel x y).toReal else 0) =
                  (pJoint x).toReal *
                    (if y_i = y i then ∏ j : ι, (W.subchannel j (x j).1 (y j)).toReal else 0) :=
              fun y ↦ by split_ifs <;> simp [hchan y]
            simp_rw [hite_mul, ← Finset.mul_sum]
            congr 1
            let eY : (∀ j : ι, Y j) ≃ Y i × (∀ j : {j : ι // j ≠ i}, Y j.1) :=
              Equiv.piSplitAt i Y
            rw [← eY.symm.sum_comp, Fintype.sum_prod_type]
            have hsplitY : ∀ (b : Y i) (h : ∀ j : {j : ι // j ≠ i}, Y j.1),
                (if y_i = eY.symm (b, h) i then
                  ∏ j : ι, (W.subchannel j (x j).1 (eY.symm (b, h) j)).toReal else 0) =
                ((if y_i = b then (W.subchannel i (x i).1 b).toReal else 0)) *
                  ∏ j : {j : ι // j ≠ i}, (W.subchannel j.1 (x j.1).1 (h j)).toReal :=
              fun b h ↦ by
                have hi : eY.symm (b, h) i = b := by simp [eY]
                rw [hi, Fintype.prod_eq_mul_prod_subtype_ne _ i, hi]
                have hrest : (∏ j : {j : ι // j ≠ i},
                    (W.subchannel j.1 (x j.1).1 (eY.symm (b, h) j.1)).toReal) =
                    ∏ j : {j : ι // j ≠ i}, (W.subchannel j.1 (x j.1).1 (h j)).toReal :=
                  Finset.prod_congr rfl fun j _ ↦ by simp [eY, j.2]
                rw [hrest]; split_ifs <;> ring
            have hsubY : (∑ h : ∀ j : {j : ι // j ≠ i}, Y j.1,
                ∏ j : {j : ι // j ≠ i}, (W.subchannel j.1 (x j.1).1 (h j)).toReal) = 1 := by
              rw [← Fintype.prod_sum fun (j : {j : ι // j ≠ i}) (b : Y j.1) ↦
                (W.subchannel j.1 (x j.1).1 b).toReal]
              simp [PMF.sum_toReal_eq_one]
            simp_rw [hsplitY, ← Finset.mul_sum, hsubY, mul_one]
            rw [Finset.sum_eq_single y_i]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro hb; exact False.elim (hb (Finset.mem_univ y_i))
        simp_rw [hinner]
        let eX : (∀ j : ι, Q j × A j) ≃ (Q i × A i) × (∀ j : {j : ι // j ≠ i}, Q j.1 × A j.1) :=
          Equiv.piSplitAt i (fun j ↦ Q j × A j)
        rw [← eX.symm.sum_comp, Fintype.sum_prod_type]
        have hsplitX : ∀ (z : Q i × A i) (h : ∀ j : {j : ι // j ≠ i}, Q j.1 × A j.1),
            (pJoint (eX.symm (z, h))).toReal *
              (W.subchannel i (eX.symm (z, h) i).1 y_i).toReal =
            ((pX i z).toReal * (W.subchannel i z.1 y_i).toReal) *
              ∏ j : {j : ι // j ≠ i}, (pX j.1 (h j)).toReal := fun z h ↦ by
          have hi : eX.symm (z, h) i = z := by simp [eX]
          dsimp [pJoint]
          rw [hi, ENNReal.toReal_prod, Fintype.prod_eq_mul_prod_subtype_ne _ i, hi]
          have hrest : (∏ j : {j : ι // j ≠ i}, (pX j.1 (eX.symm (z, h) j.1)).toReal) =
              ∏ j : {j : ι // j ≠ i}, (pX j.1 (h j)).toReal :=
            Finset.prod_congr rfl fun j _ ↦ by simp [eX, j.2]
          rw [hrest]; ring
        have hsubX : (∑ h : ∀ j : {j : ι // j ≠ i}, Q j.1 × A j.1,
            ∏ j : {j : ι // j ≠ i}, (pX j.1 (h j)).toReal) = 1 := by
          rw [← Fintype.prod_sum fun (j : {j : ι // j ≠ i}) (z : Q j.1 × A j.1) ↦ (pX j.1 z).toReal]
          simp [PMF.sum_toReal_eq_one]
        simp_rw [hsplitX, ← Finset.mul_sum, hsubX, mul_one]
        rw [Fintype.sum_prod_type]
        have hq_apply : ∀ q_i : Q i,
            (qDist i q_i).toReal = ∑ a_i : A i, (pX i (q_i, a_i)).toReal := fun q_i ↦ by
          dsimp [qDist]
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> simp [(pX i).apply_ne_top z],
            Fintype.sum_prod_type]
          simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
          rw [Finset.sum_eq_single q_i]
          · simp
          · intro q' _ hq'; exact Finset.sum_eq_zero fun a' _ ↦ by simp [Ne.symm hq']
          · intro hq'; exact False.elim (hq' (Finset.mem_univ q_i))
        simp_rw [← Finset.sum_mul, ← hq_apply]
      rw [← hmarg, hout_unif, map_eval_uniformFintype_pi]
    rw [huniq i, Set.mem_singleton_iff] at hmem_opt
    exact hmem_opt
  let loc : ∀ i : ι, Q i → PMF (A i) := fun i q_i ↦
    PMF.ofFintype (fun a_i : A i ↦
      ENNReal.ofReal ((Fintype.card (Q i) : ℝ) * (pX i (q_i, a_i)).toReal)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a_i _ ↦
          mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg,
        ← Finset.mul_sum]
      have hsum_a : (∑ a_i : A i, (pX i (q_i, a_i)).toReal) = (qDist i q_i).toReal := by
        dsimp [qDist]
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> simp [(pX i).apply_ne_top z],
          Fintype.sum_prod_type]
        simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
        rw [Finset.sum_eq_single q_i]
        · simp
        · intro q' _ hq'; exact Finset.sum_eq_zero fun a' _ ↦ by simp [Ne.symm hq']
        · intro hq'; exact False.elim (hq' (Finset.mem_univ q_i))
      rw [hsum_a, hqDist_unif i, PMF.uniformFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.ofReal_one])
  let P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i) := fun q ↦ PMF.pi (fun i ↦ loc i (q i))
  have hP_class : P ∈ cooperationSet .classical := isClassicalCooperation_of_pi loc
  have hq_supp : ∀ i : ι, (qDist i).support = Set.univ := fun i ↦ by
    rw [hqDist_unif i, PMF.support_uniformFintype]
  obtain ⟨q, a, hnot_win, hpos⟩ :=
    exists_notMem_winningSet_of_maxGameWinProb_classical_lt_one hclass_lt hq_supp hP_class
  let x₀ : ∀ i : ι, Q i × A i := gameInputSplit.symm (q, a)
  have hx₀_pos : 0 < (pJoint x₀).toReal := by
    have hfac : ∀ i : ι,
        (qDist i (q i)).toReal * (loc i (q i) (a i)).toReal = (pX i (q i, a i)).toReal := fun i ↦ by
      have hcard_ne : (Fintype.card (Q i) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hqDist_unif i, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)]
      field_simp
    have heq : (PMF.pi qDist q).toReal * (P q a).toReal = (pJoint x₀).toReal := by
      dsimp [P, pJoint, x₀]
      rw [ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ hfac i
    rw [← heq, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_pos hpos
      (ENNReal.mul_ne_top ((PMF.pi qDist).apply_ne_top q) ((P q).apply_ne_top a))
  have hx₀_ne : pJoint x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_pos
  have hx₀_win := hsupp_win x₀ hx₀_ne
  have hqa_eq : gameInputSplit x₀ = (q, a) := gameInputSplit.apply_symm_apply (q, a)
  rw [hqa_eq] at hx₀_win
  exact hnot_win hx₀_win

/-- **Proposition 1 (Strict classical DM-IC converse, `Section III-C1`)**:
when $p_w^{\mathrm{C}}(G) < 1$ and the uniform input `PMF.uniformFintype (Q i)` is the unique
capacity-achieving distribution for every winning subchannel `W.subchannel i`, classical
cooperative sum capacity is strictly smaller than the winning sum rate:
$\mathcal{C}_s^{\mathrm{C}}(P_{Y_{[K]} \mid X_{[K]}}^G) <
  \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$. -/
theorem GameChannel.coopICSumCapacity_classical_lt_maxWinSumRate
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    (hne : G.winningSet.Nonempty) (hclass_lt : maxGameWinProb .classical G < 1)
    (huniq : ∀ i : ι, optimalInputSet (W.subchannel i) = {PMF.uniformFintype (Q i)}) :
    coopICSumCapacity .classical W.channel < W.maxWinSumRate :=
  lt_of_le_of_lt (coopICSumCapacity_classical_le_macProductSumCapacity W.channel)
    (W.macProductSumCapacity_lt_maxWinSumRate hne hclass_lt huniq)

/-- **Proposition 1 (Strict classical DM-MAC converse, `Remark 1` + `Section III-C1`)**:
under the hypotheses of Proposition 1, classical cooperative DM-MAC sum capacity is also strictly
smaller than the winning sum rate:
$\mathcal{C}_s^{\mathrm{MAC}, \mathrm{C}}(P_{Y_{[K]} \mid X_{[K]}}^G) <
  \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$. -/
theorem GameChannel.coopMACSumCapacity_classical_lt_maxWinSumRate
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    (hne : G.winningSet.Nonempty) (hclass_lt : maxGameWinProb .classical G < 1)
    (huniq : ∀ i : ι, optimalInputSet (W.subchannel i) = {PMF.uniformFintype (Q i)}) :
    coopMACSumCapacity .classical W.channel < W.maxWinSumRate :=
  lt_of_le_of_lt
    ((coopMACSumCapacity_classical_eq W.channel).trans_le
      (macSumCapacity_le_macProductSumCapacity W.channel))
    (W.macProductSumCapacity_lt_maxWinSumRate hne hclass_lt huniq)

end StrictClassicalConverse

/-! ### 3. Counterexample showing necessity of unique uniform subchannel maximizers -/

section Counterexample

/-- Output alphabet family for `degenerateCHSHGameChannel`: binary output `Fin 2` for Party `0`
and trivial singleton output `Fin 1` for Party `1`. -/
abbrev degenerateCHSHOutput (i : Fin 2) : Type :=
  if i = 0 then Fin 2 else Fin 1

/-- `Fintype` instance for `degenerateCHSHOutput i`. -/
local instance instFintypeDegenerateCHSHOutput (i : Fin 2) :
    Fintype (degenerateCHSHOutput i) := by
  dsimp [degenerateCHSHOutput]; split_ifs <;> infer_instance

local instance instNonemptyDegenerateCHSHOutput (i : Fin 2) :
    Nonempty (degenerateCHSHOutput i) := by
  dsimp [degenerateCHSHOutput]; split_ifs <;> infer_instance

/-- Weakly symmetric subchannels for `degenerateCHSHGameChannel`: noiseless identity channel on
Party `0` and constant trivial channel on Party `1`. -/
def degenerateCHSHSubchannel : ∀ i : Fin 2, DiscreteChannel (Fin 2) (degenerateCHSHOutput i)
  | ⟨0, _⟩ => PMF.pure
  | ⟨1, _⟩ => fun _ ↦ PMF.pure (0 : Fin 1)

/-- Explicit $2$-party CHSH game channel (`G = chshGame`, $p_w^{\mathrm{C}}(G) = 3/4 < 1$) whose
second winning subchannel has trivial output alphabet `Fin 1` (so every input distribution is
capacity-achieving on subchannel `1`). On winning inputs it acts as `degenerateCHSHSubchannel`,
and on losing inputs it outputs `PMF.uniformFintype (Fin 2)` on Party `0` and `0` on Party `1`. -/
def degenerateCHSHGameChannel :
    GameChannel (Y := degenerateCHSHOutput) chshGame.winningSet where
  channel x := by
    classical
    exact if gameInputSplit x ∈ chshGame.winningSet
      then PMF.pi (fun i ↦ degenerateCHSHSubchannel i (x i).1)
      else PMF.pi fun i : Fin 2 ↦
        match i with
        | ⟨0, _⟩ => PMF.uniformFintype (Fin 2)
        | ⟨1, _⟩ => PMF.pure (0 : Fin 1)
  subchannel := degenerateCHSHSubchannel
  subchannel_weaklySymmetric i := by
    classical
    by_cases hi : i = 0
    · subst hi
      refine ⟨fun y₁ y₂ ↦ ?_, fun q q' ↦ ⟨Equiv.swap q q', fun y ↦ ?_⟩⟩
      · dsimp [degenerateCHSHOutput]
        fin_cases y₁ <;> fin_cases y₂ <;>
          simp [degenerateCHSHSubchannel, PMF.pure_apply, Fin.sum_univ_two,
            show ((0 : Fin 2) = 1) ↔ False by decide,
            show ((1 : Fin 2) = 0) ↔ False by decide]
      · dsimp [degenerateCHSHOutput] at y ⊢
        simp only [degenerateCHSHSubchannel, PMF.pure_apply]
        have hswap : (Equiv.swap q q' y = q) ↔ (y = q') := by
          refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Equiv.swap_apply_right]⟩
          have h' := congrArg (Equiv.swap q q') h
          rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
          exact h'
        convert if_congr hswap.symm rfl rfl
    · have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1
      exact ⟨fun y₁ y₂ ↦ by rw [show y₁ = y₂ from Subsingleton.elim (α := Fin 1) y₁ y₂],
        fun _ _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl⟩⟩
  channel_eq_pi_of_mem x hx := by simp only [hx, ↓reduceIte]
  condEntropy_lt_of_notMem x x' hx hx' := by
    simp only [hx, ↓reduceIte, hx']
    rw [pmfEntropyBase_pi 2, pmfEntropyBase_pi 2, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [degenerateCHSHSubchannel]
    let p0 : PMF (degenerateCHSHOutput 0) := PMF.pure (x 0).1
    have hpure0 : pmfEntropyBase 2 p0 = 0 := by
      dsimp [p0]
      rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        pmfShannonEntropyReal_pure, zero_div]
    have hpure1 : pmfEntropyBase 2 (PMF.pure (0 : Fin 1)) = 0 := by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        pmfShannonEntropyReal_pure, zero_div]
    have hunif0 : pmfEntropyBase 2 (PMF.uniformFintype (Fin 2)) = 1 := by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin, Nat.cast_ofNat,
        div_self (Real.log_pos (by norm_num)).ne']
    change pmfEntropyBase 2 p0 + pmfEntropyBase 2 (PMF.pure (0 : Fin 1)) <
      pmfEntropyBase 2 (PMF.uniformFintype (Fin 2)) + pmfEntropyBase 2 (PMF.pure (0 : Fin 1))
    rw [hpure0, hpure1, hunif0]
    norm_num

/-- `degenerateCHSHGameChannel` has winning sum rate `1`. -/
theorem maxWinSumRate_degenerateCHSHGameChannel :
    degenerateCHSHGameChannel.maxWinSumRate = 1 := by
  rw [GameChannel.maxWinSumRate_def]; simp_rw [GameChannel.winSubchannelEntropy_def]
  rw [Fin.sum_univ_two]
  dsimp [degenerateCHSHGameChannel, degenerateCHSHSubchannel]
  let q0 : PMF (degenerateCHSHOutput 0) := PMF.pure (Classical.arbitrary (Fin 2))
  have hpure0 : pmfEntropyBase 2 q0 = 0 := by
    dsimp [q0]
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_pure, zero_div]
  have hpure1 : pmfEntropyBase 2 (PMF.pure (0 : Fin 1)) = 0 := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_pure, zero_div]
  change (Real.logb 2 (Fintype.card (degenerateCHSHOutput 0)) - pmfEntropyBase 2 q0) +
      (Real.logb 2 (Fintype.card (degenerateCHSHOutput 1)) -
        pmfEntropyBase 2 (PMF.pure (0 : Fin 1))) = 1
  rw [hpure0, hpure1]
  simp [degenerateCHSHOutput]

/-- Even though $p_w^{\mathrm{C}}(G_{\mathrm{CHSH}}) = 3/4 < 1$, `degenerateCHSHGameChannel`
attains classical sum capacity `1 = degenerateCHSHGameChannel.maxWinSumRate` because Party `1` can
fix $(Q_1, A_1) = (0, 0)$ at zero rate loss, keeping $(Q, A) \in \mathcal{W}_{\mathrm{CHSH}}$
for all $Q_0 \in \{0, 1\}$ with $A_0 = 0$. -/
theorem coopICSumCapacity_classical_degenerateCHSHGameChannel_eq :
    coopICSumCapacity .classical degenerateCHSHGameChannel.channel =
      degenerateCHSHGameChannel.maxWinSumRate := by
  have hne : chshGame.winningSet.Nonempty := ⟨(0, 0), by simp [mem_winningSet_chshGame_iff]⟩
  refine le_antisymm
    (degenerateCHSHGameChannel.coopICSumCapacity_le_maxWinSumRate hne .classical) ?_
  rw [maxWinSumRate_degenerateCHSHGameChannel, coopICSumCapacity_classical_eq, icSumCapacity_def]
  let R : Fin 2 → ℝ := ![1, 0]
  have hR_ach : IsAchievableICRate degenerateCHSHGameChannel.channel R := by
    let M : ℕ → Fin 2 → ℕ := fun n i ↦ if i = 0 then 2 ^ n else 1
    let e : ∀ n, Fin (2 ^ n) ≃ (Fin n → Fin 2) := fun n ↦
      (finCongr (by simp : 2 ^ n = Fintype.card (Fin n → Fin 2))).trans
        (Fintype.equivFin (Fin n → Fin 2)).symm
    let enc : ∀ n, ∀ i : Fin 2, Fin (M n i) → (Fin n → Fin 2 × Fin 2) := fun n i m_i j ↦
      match i with
      | ⟨0, _⟩ => (e n (Fin.cast (by simp [M]) m_i) j, 0)
      | ⟨1, _⟩ => (0, 0)
    let dec : ∀ n, ∀ i : Fin 2,
        (Fin n → degenerateCHSHOutput i) → Option (Fin (M n i)) := fun n i y ↦
      match i with
      | ⟨0, _⟩ => some (Fin.cast (by simp [M]) ((e n).symm y))
      | ⟨1, _⟩ => some ⟨0, by simp [M]⟩
    refine ⟨fun i ↦ by fin_cases i <;> simp [R], M,
      fun n ↦ { encoder := enc n, decoder := dec n }, ?_, ?_⟩
    · intro n hn1 i
      fin_cases i
      · have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        rw [h0]
        refine ⟨Nat.one_le_two_pow, ?_⟩
        simp only [M, ↓reduceIte, R, Matrix.cons_val_zero, Nat.cast_pow, Nat.cast_ofNat,
          Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
        rw [div_self (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))]
      · simp [M, R]
    · have herr0 : ∀ n, icAvgBlockError degenerateCHSHGameChannel.channel
          (deterministicStrategy (enc n)) (dec n) = 0 := fun n ↦ by
        rw [icAvgBlockError_deterministicStrategy]
        have hnum : (∑ m : ∀ i : Fin 2, Fin (M n i),
            ∑ y : Fin n → ∀ i : Fin 2, degenerateCHSHOutput i,
              @ite ℝ (∃ i : Fin 2, dec n i (fun j ↦ y j i) ≠ some (m i))
                (Classical.propDecidable _)
                (dmcExtend n degenerateCHSHGameChannel.channel
                  (fun j i ↦ enc n i (m i) j) y).toReal 0) = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hy : y = fun j i ↦
              match i with
              | ⟨0, _⟩ => (e n (Fin.cast (by simp [M]) (m 0)) j, 0).1
              | ⟨1, _⟩ => (0 : Fin 1)
          · subst hy
            have hno_err : ¬ ∃ i : Fin 2,
                dec n i (fun j ↦ match i with
                  | ⟨0, _⟩ => e n (Fin.cast (by simp [M]) (m 0)) j
                  | ⟨1, _⟩ => (0 : Fin 1)) ≠ some (m i) := by
              push Not
              intro i
              fin_cases i
              · simp [dec]
              · have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
                rw [h1]
                simp only [dec, Option.some.injEq]
                exact Fin.ext (by simp [M])
            rw [(@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦
              absurd h hno_err]
          · have hzero_prob :
                dmcExtend n degenerateCHSHGameChannel.channel
                  (fun j i ↦ enc n i (m i) j) y = 0 := by
              rw [dmcExtend_apply, PMF.pi_apply]
              have hex_j : ∃ j : Fin n, y j ≠ fun i : Fin 2 ↦
                  match i with
                  | ⟨0, _⟩ => e n (Fin.cast (by simp [M]) (m 0)) j
                  | ⟨1, _⟩ => (0 : Fin 1) := by
                by_contra hall; push Not at hall; exact hy (funext fun j ↦ hall j)
              obtain ⟨j, hj⟩ := hex_j
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              have hwin_j : gameInputSplit (fun i ↦ enc n i (m i) j) ∈ chshGame.winningSet := by
                simp [mem_winningSet_chshGame_iff, enc]
              rw [degenerateCHSHGameChannel.channel_eq_pi_of_mem _ hwin_j, PMF.pi_apply]
              have hex_i : ∃ i : Fin 2, y j i ≠ match i with
                  | ⟨0, _⟩ => e n (Fin.cast (by simp [M]) (m 0)) j
                  | ⟨1, _⟩ => (0 : Fin 1) := by
                by_contra hall; push Not at hall; exact hj (funext fun i ↦ hall i)
              obtain ⟨i, hi⟩ := hex_i
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              change (degenerateCHSHSubchannel i (enc n i (m i) j).1) (y j i) = 0
              fin_cases i
              · simp only [degenerateCHSHSubchannel, PMF.pure_apply, ite_eq_right_iff]
                intro h
                exact absurd h (by simpa [enc] using hi)
              · simp only [degenerateCHSHSubchannel, PMF.pure_apply, ite_eq_right_iff]
                intro h
                exact absurd h (by simpa [enc] using hi)
            rw [hzero_prob]; simp
        rw [hnum, zero_div]
      simp_rw [herr0]
      exact tendsto_const_nhds
  have hbdd : BddAbove ((fun R' : Fin 2 → ℝ ↦ ∑ i : Fin 2, R' i) ''
      icCapacityRegion degenerateCHSHGameChannel.channel) := by
    refine ⟨degenerateCHSHGameChannel.maxWinSumRate, ?_⟩
    rintro _ ⟨R', hR', rfl⟩
    rw [← coopICCapacityRegion_classical_eq] at hR'
    exact degenerateCHSHGameChannel.sum_le_maxWinSumRate_of_mem_coopMACCapacityRegion hne .classical
      (coopICCapacityRegion_subset_coopMACCapacityRegion .classical _ hR')
  have hsumR : (∑ i : Fin 2, R i) = 1 := by simp [R, Fin.sum_univ_two]
  rw [← hsumR]
  exact le_csSup hbdd ⟨R, subset_closure hR_ach, rfl⟩

end Counterexample

end Papers.arxiv_2509_08219

end
