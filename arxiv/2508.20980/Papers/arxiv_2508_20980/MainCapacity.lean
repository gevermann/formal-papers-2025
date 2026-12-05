module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Mingzhe Chen, Shuangyang Li,
   Giuseppe Caire, "On Secrecy Capacity of Binary Beampointing Channels with Block Memory and
   Feedback", arXiv:2508.20980 (v1), https://arxiv.org/abs/2508.20980. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20980.Defs
public import PaperLib.InformationTheory.ChannelCapacity.Defs

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Beampointing Main-Channel Capacity via Shannon Strategies and Kuhn Equivalence

Formalizes Lemma 2 of
`arXiv:2508.20980v1` under standard Lean axioms: block super-channel mutual information, Kuhn
equivalence `infoCapacity (bbpBlockDMC K L B hK) = L * mainInfoCapacity K L B hK`, and the
coding-theorem achievability bridge `mainInfoCapacity K L B hK ≤ mainChannelCapacity K L B`.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2508_20980

public section

/-! ### Part 1: Block Super-Channel Mutual Information -/

private lemma bbpBlockDMC_eq_map {K L : ℕ} {B : ℝ} (hK : 0 < K) (φ : DetLegitStrategy K L B) :
    bbpBlockDMC K L B hK φ = have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      (PMF.uniformFintype (Fin K)).map fun s ↦ (s, detEval φ s L le_rfl) := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; ext ⟨s, y⟩
  rw [bbpBlockDMC_apply, PMF.map_apply, tsum_eq_single s]
  · simp only [PMF.uniformFintype_apply, Fintype.card_fin]
    by_cases h : detEval φ s L le_rfl = y <;> [simp [h]; simp [h, Ne.symm h]]
  · intro s' hs'; simp [Prod.ext_iff, hs'.symm]

/-- Output conditional entropy of `bbpBlockDMC` equals `Real.log K`. -/
theorem pmfShannonEntropyReal_bbpBlockDMC {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (φ : DetLegitStrategy K L B) :
    pmfShannonEntropyReal (bbpBlockDMC K L B hK φ) = Real.log K := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [bbpBlockDMC_eq_map hK φ,
    pmfShannonEntropyReal_map_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]

/-- The channel-state marginal of `channelOutputPMF p (bbpBlockDMC K L B hK)` is uniform. -/
theorem map_fst_channelOutputPMF_bbpBlockDMC {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (p : PMF (DetLegitStrategy K L B)) :
    (channelOutputPMF p (bbpBlockDMC K L B hK)).map Prod.fst =
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; PMF.uniformFintype (Fin K) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [channelOutputPMF_def, PMF.map_bind, show (fun φ : DetLegitStrategy K L B ↦
      (bbpBlockDMC K L B hK φ).map Prod.fst) = fun _ ↦ PMF.uniformFintype (Fin K) from
    funext fun φ ↦ by rw [bbpBlockDMC_eq_map hK φ, PMF.map_comp]; exact PMF.map_id _,
    PMF.bind_const]

private lemma condEntropyRVReal_pi_fin {Ω Z : Type*} [MeasurableSpace Ω] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Z} (hW : AEMeasurable W P) : ∀ {n : ℕ} {U : Fin n → Ω → Bool},
    (∀ k, AEMeasurable (U k) P) → condEntropyRVReal (fun ω k ↦ U k ω) W P =
      ∑ k : Fin n, condEntropyRVReal (U k)
        (fun ω ↦ (W ω, fun j : Fin k.val ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω)) P
  | 0, U, _ => by
      rw [show (fun ω (k : Fin 0) ↦ U k ω) = fun _ _ ↦ false from funext fun _ ↦
        funext fun k ↦ k.elim0, condEntropyRVReal_const_left _ hW]; simp
  | m + 1, U, hU => by
      let e : (Fin (m + 1) → Bool) ≃ᵐ Bool × (Fin m → Bool) :=
        ⟨(Fin.snocEquiv (fun _ ↦ Bool)).symm, Measurable.of_discrete, Measurable.of_discrete⟩
      have hUm : AEMeasurable (fun ω (j : Fin m) ↦ U j.castSucc ω) P :=
        AEMeasurable.of_eval fun j ↦ hU j.castSucc
      rw [← condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hW,
        show e ∘ (fun ω k ↦ U k ω) = fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)
          from by funext ω; ext1 <;> [rfl; (funext j; rfl)],
        condEntropyRVReal_prod_left (hU (Fin.last m)) hUm hW,
        condEntropyRVReal_pi_fin hW (fun j : Fin m ↦ hU j.castSucc),
        ← condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm (hU (Fin.last m))
          (hUm.prodMk hW), show MeasurableEquiv.prodComm ∘ (fun ω ↦ (fun j : Fin m ↦
          U j.castSucc ω, W ω)) = fun ω ↦ (W ω, fun j : Fin m ↦
          U ⟨j.val, j.isLt.trans (Fin.last m).isLt⟩ ω) from by
            funext ω; ext1 <;> [rfl; (funext j; rfl)], Fin.sum_univ_castSucc]; rfl

/-- Channel mutual information of `p : PMF (DetLegitStrategy K L B)` across `bbpBlockDMC` equals
the conditional entropy sum `∑ j, H(Y_j | S, Y^{<j})` in bits. -/
theorem channelMutualInfo_bbpBlockDMC_eq_condEntropy
    {K L : ℕ} {B : ℝ} (hK : 0 < K) (p : PMF (DetLegitStrategy K L B)) :
    channelMutualInfo p (bbpBlockDMC K L B hK) =
      let μ := (channelOutputPMF p (bbpBlockDMC K L B hK)).toMeasure
      ∑ j : Fin L, bitCondEntropyRV (fun sy : Fin K × (Fin L → Bool) ↦ sy.2 j)
        (fun sy ↦ (sy.1, fun u : Fin j.val ↦ sy.2 ⟨u.val, u.isLt.trans j.isLt⟩)) μ := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set q := channelOutputPMF p (bbpBlockDMC K L B hK); set μ := q.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure q
  have hcond : ∑ φ : DetLegitStrategy K L B, (p φ).toReal *
      pmfShannonEntropyReal (bbpBlockDMC K L B hK φ) = Real.log K := by
    simp_rw [pmfShannonEntropyReal_bbpBlockDMC hK, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  have hfst : shannonEntropyRVReal (Prod.fst : Fin K × (Fin L → Bool) → Fin K) μ =
      Real.log K := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map Prod.fst q measurable_fst,
      map_fst_channelOutputPMF_bbpBlockDMC hK p, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
  have hjoint := shannonEntropyRVReal_prod_eq_left (U := (Prod.fst : Fin K × (Fin L → Bool) → _))
    (V := Prod.snd) measurable_fst.aemeasurable measurable_snd.aemeasurable (P := μ)
  rw [shannonEntropyRVReal_def, show (fun sy : Fin K × (Fin L → Bool) ↦ (sy.1, sy.2)) = id
    from rfl, Measure.map_id, shannonEntropyReal_toMeasure q] at hjoint
  rw [channelMutualInfo_def, hcond, hjoint, hfst, add_sub_cancel_left,
    condEntropyRVReal_pi_fin (P := μ) measurable_fst.aemeasurable
      (U := fun j (sy : Fin K × (Fin L → Bool)) ↦ sy.2 j)
      (fun j ↦ ((measurable_pi_apply j).comp measurable_snd).aemeasurable), Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ (bitCondEntropyRV_def _ _ _).symm

private lemma blockLegitEntropy_eq_map_syOf {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalJointInput K L B) : blockLegitEntropy hK P =
      let μ := ((blockJointPMF hK P).map
        fun st ↦ (st.1, fun j ↦ bbpOutput st.1 (st.2.2 j).1)).toMeasure
      ∑ j : Fin L, bitCondEntropyRV (fun sy : Fin K × (Fin L → Bool) ↦ sy.2 j)
        (fun sy ↦ (sy.1, fun u : Fin j.val ↦ sy.2 ⟨u.val, u.isLt.trans j.isLt⟩)) μ := by
  rw [blockLegitEntropy_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bitCondEntropyRV_def, bitCondEntropyRV_def, condEntropyRVReal_def, condEntropyRVReal_def,
    ← PMF.toMeasure_map _ (blockJointPMF hK P) Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl

/-! ### Part 2: Kuhn Equivalence and Block Capacity Identity -/

private abbrev DetPrefixStrategy (K : ℕ) (B : ℝ) (k : ℕ) : Type :=
  ∀ u : Fin k, (Fin u.val → Bool) → AllowedInput K B

private def detPrefixRun {K : ℕ} {B : ℝ} (s : Fin K) :
    ∀ k : ℕ, DetPrefixStrategy K B k → (Fin k → AllowedInput K B)
  | 0, _ => Fin.elim0
  | k + 1, φ => let prev := detPrefixRun s k (Fin.init φ)
      Fin.snoc prev (φ (Fin.last k) (fun u ↦ bbpOutput s (prev u).1))

private lemma detPrefixRun_last {K k : ℕ} {B : ℝ} (s : Fin K)
    (φ : DetPrefixStrategy K B (k + 1)) : detPrefixRun s (k + 1) φ (Fin.last k) =
      φ (Fin.last k) (fun u ↦ bbpOutput s (detPrefixRun s k (Fin.init φ) u).1) := by
  rw [detPrefixRun]; exact Fin.snoc_last _ _

private lemma detPrefixRun_castSucc {K k : ℕ} {B : ℝ} (s : Fin K)
    (φ : DetPrefixStrategy K B (k + 1)) (v : Fin k) :
    detPrefixRun s (k + 1) φ v.castSucc = detPrefixRun s k (Fin.init φ) v := by
  rw [detPrefixRun]; exact Fin.snoc_castSucc _ _ _

private def detPrefixInputHist {K : ℕ} {B : ℝ} {k : ℕ} (φ : DetPrefixStrategy K B k)
    (yHist : Fin k → Bool) : Fin k → AllowedInput K B × Bool :=
  fun u ↦ (φ u (fun r : Fin u.val ↦ yHist ⟨r.val, r.isLt.trans u.isLt⟩), yHist u)

private def strategyPrefixPMF {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) :
    ∀ (k : ℕ), k ≤ L → PMF (DetPrefixStrategy K B k)
  | 0, _ => PMF.pure (fun u ↦ Fin.elim0 u)
  | k + 1, hk => (strategyPrefixPMF P k (Nat.le_of_lt hk)).bind fun φPrev ↦ (PMF.pi fun yHist ↦
      P ⟨k, hk⟩ (detPrefixInputHist φPrev yHist)).map (Fin.snoc (α := _) φPrev)

/-- Mixture over deterministic strategies `DetLegitStrategy K L B` realizing a causal
legitimate-feedback input distribution `P : CausalLegitInput K L B`. -/
def strategyPMF {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) :
    PMF (DetLegitStrategy K L B) := strategyPrefixPMF P L le_rfl

private def blockStatePrefixPMF {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B) (s : Fin K) :
    ∀ (k : ℕ), k ≤ L → PMF (Fin k → AllowedInput K B)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, hk => (blockStatePrefixPMF P s k (Nat.le_of_lt hk)).bind fun xPrev ↦
      (P ⟨k, hk⟩ (fun u ↦ (xPrev u, bbpOutput s (xPrev u).1))).map (Fin.snoc xPrev)

private lemma pmf_pi_map_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    (p : ∀ i, PMF (α i)) (i₀ : ι) : (PMF.pi p).map (fun f ↦ f i₀) = p i₀ := by
  classical
  ext a; let eqv := (Equiv.piSplitAt i₀ α).symm
  let esub : ↥(Finset.univ.erase i₀) ≃ {j : ι // j ≠ i₀} :=
    ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
     fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [PMF.map_apply, ← eqv.tsum_eq, tsum_prod', tsum_eq_single a]; swap
  · intro b hb; exact tsum_eq_zero_iff.mpr fun r ↦ by
      simp [show eqv (b, r) i₀ = b by simp [eqv, Equiv.piSplitAt_symm_apply], hb.symm]
  simp_rw [show ∀ r : (j : {j : ι // j ≠ i₀}) → α j.1, (if a = eqv (a, r) i₀ then
      PMF.pi p (eqv (a, r)) else 0) = p i₀ a * PMF.pi (fun j : {j : ι // j ≠ i₀} ↦ p j.1) r
    from fun r ↦ by
      have hi : eqv (a, r) i₀ = a := by simp [eqv, Equiv.piSplitAt_symm_apply]
      rw [hi, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, PMF.pi_apply, PMF.pi_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi, ← Finset.prod_coe_sort,
        ← esub.symm.prod_comp]
      refine congrArg (p i₀ a * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      have hj : eqv (a, r) j.1 = r j := by simp [eqv, Equiv.piSplitAt_symm_apply, j.2]
      change p j.1 (eqv (a, r) j.1) = p j.1 (r j); rw [hj],
    ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

private lemma detPrefixRun_eq_eval_strategy {K : ℕ} {B : ℝ} (s : Fin K) :
    ∀ (k : ℕ) (φ : DetPrefixStrategy K B k) (u : Fin k), φ u (fun r : Fin u.val ↦
      bbpOutput s (detPrefixRun s k φ ⟨r.val, r.isLt.trans u.isLt⟩).1) = detPrefixRun s k φ u
  | 0, _, u => Fin.elim0 u
  | k + 1, φ, u => Fin.lastCases
      (by
        rw [detPrefixRun_last]; congr 1; funext r
        exact congrArg (fun x ↦ bbpOutput s x.1) (detPrefixRun_castSucc s φ r))
      (fun v ↦ by
        rw [detPrefixRun_castSucc, ← detPrefixRun_eq_eval_strategy s k (Fin.init φ) v]
        congr 1; funext r
        exact congrArg (fun x ↦ bbpOutput s x.1)
          (detPrefixRun_castSucc s φ ⟨r.val, r.isLt.trans v.isLt⟩)) u

private lemma map_detPrefixRun_strategyPrefixPMF {K L : ℕ} {B : ℝ}
    (P : CausalLegitInput K L B) (s : Fin K) : ∀ (k : ℕ) (hk : k ≤ L),
      (strategyPrefixPMF P k hk).map (detPrefixRun s k) = blockStatePrefixPMF P s k hk
  | 0, _ => by rw [strategyPrefixPMF, blockStatePrefixPMF, PMF.pure_map]; congr 1
  | k + 1, hk => by
      rw [strategyPrefixPMF, blockStatePrefixPMF, PMF.map_bind,
        ← map_detPrefixRun_strategyPrefixPMF P s k (Nat.le_of_lt hk), PMF.bind_map]
      congr 1; funext φPrev; rw [PMF.map_comp]
      have hcomp : detPrefixRun s (k + 1) ∘ Fin.snoc (α := _) φPrev =
          Fin.snoc (detPrefixRun s k φPrev) ∘ fun φL : (Fin k → Bool) → AllowedInput K B ↦
            φL (fun u ↦ bbpOutput s (detPrefixRun s k φPrev u).1) := funext fun _ ↦ funext fun u ↦
        Fin.lastCases (by simp [detPrefixRun_last]) (by simp [detPrefixRun_castSucc]) u
      rw [hcomp, ← PMF.map_comp, pmf_pi_map_eval,
        show detPrefixInputHist φPrev (fun u ↦ bbpOutput s (detPrefixRun s k φPrev u).1) =
          fun u ↦ (detPrefixRun s k φPrev u, bbpOutput s (detPrefixRun s k φPrev u).1) from
        funext fun u ↦ Prod.ext (detPrefixRun_eq_eval_strategy s k φPrev u) rfl]; rfl

private lemma detEval_eq_output_detPrefixRun {K L : ℕ} {B : ℝ}
    (φ : DetLegitStrategy K L B) (s : Fin K) : ∀ (k : ℕ) (hk : k ≤ L), detEval φ s k hk =
      fun u : Fin k ↦ bbpOutput s (detPrefixRun s k (fun r ↦ φ ⟨r.val, r.isLt.trans_le hk⟩) u).1
  | 0, _ => Subsingleton.elim _ _
  | k + 1, hk => funext fun u ↦ Fin.lastCases (by rw [detEval_succ, Fin.snoc_last,
      detPrefixRun_last, detEval_eq_output_detPrefixRun φ s k (Nat.le_of_lt hk)]; rfl)
      (fun v ↦ by rw [detEval_succ, Fin.snoc_castSucc, detPrefixRun_castSucc,
        detEval_eq_output_detPrefixRun φ s k (Nat.le_of_lt hk)]; rfl) u

private lemma blockStatePrefixPMF_succ_apply {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (s : Fin K) (k : ℕ) (hk : k + 1 ≤ L) (x : Fin (k + 1) → AllowedInput K B) :
    blockStatePrefixPMF P s (k + 1) hk x = blockStatePrefixPMF P s k (Nat.le_of_lt hk)
      (Fin.init x) * P ⟨k, hk⟩ (fun u ↦ (Fin.init x u, bbpOutput s (Fin.init x u).1))
        (x (Fin.last k)) := by
  classical
  rw [blockStatePrefixPMF, PMF.bind_apply, tsum_eq_single (Fin.init x)]; swap
  · intro xPrev' hxPrev'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun a ↦ by
      simp [show x ≠ Fin.snoc xPrev' a from fun h ↦ hxPrev' (funext fun u ↦ by
        simpa [Fin.init, Fin.snoc_castSucc] using (congrFun h u.castSucc).symm)], mul_zero]
  rw [PMF.map_apply, tsum_eq_single (x (Fin.last k))]; swap
  · intro a ha; simp [show x ≠ Fin.snoc (Fin.init x) a from
      fun h ↦ ha (by simpa using (congrFun h (Fin.last k)).symm)]
  simp only [Fin.snoc_init_self, ↓reduceIte]

private lemma blockStatePrefixPMF_apply {K L : ℕ} {B : ℝ} (P : CausalLegitInput K L B)
    (s : Fin K) : ∀ (k : ℕ) (hk : k ≤ L) (x : Fin k → AllowedInput K B),
      blockStatePrefixPMF P s k hk x = ∏ u : Fin k, P ⟨u.val, u.isLt.trans_le hk⟩
        (fun r : Fin u.val ↦ (x ⟨r.val, r.isLt.trans u.isLt⟩,
          bbpOutput s (x ⟨r.val, r.isLt.trans u.isLt⟩).1)) (x u)
  | 0, _, x => by obtain rfl : x = Fin.elim0 := Subsingleton.elim _ _; simp [blockStatePrefixPMF]
  | k + 1, hk, x => by rw [blockStatePrefixPMF_succ_apply,
      blockStatePrefixPMF_apply P s k (Nat.le_of_lt hk), Fin.prod_univ_castSucc]; rfl

private lemma map_sy_blockJointPMF {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalLegitInput K L B) :
    (blockJointPMF hK (embedLegit P)).map
        (fun st ↦ (st.1, fun j ↦ bbpOutput st.1 (st.2.2 j).1)) =
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      (PMF.uniformFintype (Fin K)).bind fun s ↦
        (blockStatePrefixPMF P s L le_rfl).map fun x ↦ (s, fun j ↦ bbpOutput s (x j).1) := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hfst : (blockJointPMF hK (embedLegit P)).map (fun st ↦ (st.1, st.2.2)) =
      (PMF.uniformFintype (Fin K)).bind fun s ↦
        (blockStatePrefixPMF P s L le_rfl).map fun x ↦ (s, x) := by
    ext ⟨s, x⟩; rw [PMF.map_apply, tsum_prod', tsum_eq_single s]; swap
    · intro s' hs'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hs'.symm]
    rw [tsum_prod', tsum_comm, tsum_eq_single x]; swap
    · intro x' hx'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx'.symm]
    simp only [↓reduceIte]; simp_rw [show ∀ sE : Fin K, blockJointPMF hK (embedLegit P)
        (s, sE, x) = (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ * blockStatePrefixPMF P s L le_rfl x from
        fun _ ↦ by rw [blockJointPMF_apply, blockStatePrefixPMF_apply]; rfl,
      tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hK.ne')
        (ENNReal.natCast_ne_top K), one_mul]
    rw [PMF.bind_apply, tsum_eq_single s]; swap
    · intro s' hs'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hs'.symm], mul_zero]
    rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_eq_single x]
    · simp
    · intro x' hx'; simp [hx'.symm]
  rw [show (fun st : Fin K × Fin K × (Fin L → AllowedInput K B) ↦ (st.1, fun j ↦
      bbpOutput st.1 (st.2.2 j).1)) = (fun sx : Fin K × _ ↦ (sx.1, fun j ↦
        bbpOutput sx.1 (sx.2 j).1)) ∘ (fun st ↦ (st.1, st.2.2)) from rfl, ← PMF.map_comp,
    hfst, PMF.map_bind]
  exact congrArg _ (funext fun s ↦ by rw [PMF.map_comp]; rfl)

/-- Output distribution of `strategyPMF P` across `bbpBlockDMC` coincides with the `(S, Y^L)`
marginal of `blockJointPMF hK (embedLegit P)`. -/
theorem channelOutputPMF_strategyPMF {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalLegitInput K L B) :
    channelOutputPMF (strategyPMF P) (bbpBlockDMC K L B hK) = (blockJointPMF hK (embedLegit P)).map
      (fun st ↦ (st.1, fun j ↦ bbpOutput st.1 (st.2.2 j).1)) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [map_sy_blockJointPMF hK P, channelOutputPMF_def, show bbpBlockDMC K L B hK = fun φ ↦
      (PMF.uniformFintype (Fin K)).map fun s ↦ (s, detEval φ s L le_rfl) from
    funext (bbpBlockDMC_eq_map hK)]
  simp_rw [PMF.map, PMF.bind_comm (strategyPMF P)]; congr 1; funext s
  have hdet : (fun φ : DetLegitStrategy K L B ↦ (s, detEval φ s L le_rfl)) =
      (fun x : Fin L → AllowedInput K B ↦ (s, fun j ↦ bbpOutput s (x j).1)) ∘ detPrefixRun s L :=
    funext fun φ ↦ Prod.ext rfl (detEval_eq_output_detPrefixRun φ s L le_rfl)
  change (strategyPMF P).map (fun φ ↦ (s, detEval φ s L le_rfl)) = _
  rw [hdet, ← PMF.map_comp, strategyPMF, map_detPrefixRun_strategyPrefixPMF P s L le_rfl]; rfl

/-- `strategyPMF P` achieves `blockLegitEntropy hK (embedLegit P)` on `bbpBlockDMC`. -/
theorem channelMutualInfo_strategyPMF {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalLegitInput K L B) :
    channelMutualInfo (strategyPMF P) (bbpBlockDMC K L B hK) =
      blockLegitEntropy hK (embedLegit P) := by
  rw [channelMutualInfo_bbpBlockDMC_eq_condEntropy hK (strategyPMF P),
    channelOutputPMF_strategyPMF hK P, blockLegitEntropy_eq_map_syOf hK (embedLegit P)]

private def MatchesPrefix {K L : ℕ} {B : ℝ} (j : Fin L)
    (hist : Fin j.val → AllowedInput K B × Bool) (φ : DetLegitStrategy K L B) : Prop :=
  ∀ u : Fin j.val, φ ⟨u.val, u.isLt.trans j.isLt⟩
    (fun r : Fin u.val ↦ (hist ⟨r.val, r.isLt.trans u.isLt⟩).2) = (hist u).1

private def prefixMass {K L : ℕ} {B : ℝ} (p : PMF (DetLegitStrategy K L B))
    (j : Fin L) (hist : Fin j.val → AllowedInput K B × Bool) : ℝ≥0∞ :=
  let _ := Classical.propDecidable
  ∑' φ : DetLegitStrategy K L B, if MatchesPrefix j hist φ then p φ else 0

/-- Causal legitimate-feedback input distribution `CausalLegitInput K L B` induced by a
strategy mixture `p : PMF (DetLegitStrategy K L B)` via conditional probability ratios. -/
def causalInputOfPMF {K L : ℕ} {B : ℝ} (p : PMF (DetLegitStrategy K L B))
    (hB : 0 ≤ B) : CausalLegitInput K L B := fun j hist ↦
  let _ := Classical.propDecidable
  if hp : ∃ φ, MatchesPrefix j hist φ ∧ φ ∈ p.support then
    (p.filter {φ | MatchesPrefix j hist φ} hp).map (fun φ ↦ φ j (fun u ↦ (hist u).2))
  else PMF.pure (zeroAllowedInput K hB)

private lemma prefixMass_mul_causalInputOfPMF {K L : ℕ} {B : ℝ}
    (p : PMF (DetLegitStrategy K L B)) (hB : 0 ≤ B) (j : Fin L)
    (hist : Fin j.val → AllowedInput K B × Bool) (a : AllowedInput K B) :
    prefixMass p j hist * causalInputOfPMF p hB j hist a =
      let _ := Classical.propDecidable
      ∑' φ : DetLegitStrategy K L B,
        if MatchesPrefix j hist φ ∧ φ j (fun u ↦ (hist u).2) = a then p φ else 0 := by
  classical
  by_cases hp : ∃ φ, MatchesPrefix j hist φ ∧ φ ∈ p.support
  · have hp' := hp; obtain ⟨φ₀, hm₀, hs₀⟩ := hp'
    have hpos : prefixMass p j hist ≠ 0 := fun h0 ↦ hs₀ (nonpos_iff_eq_zero.mp (h0 ▸ by
      rw [prefixMass]; simpa [hm₀] using le_tsum
        (f := fun φ ↦ if MatchesPrefix j hist φ then p φ else 0) φ₀))
    have hne : prefixMass p j hist ≠ ⊤ := (lt_of_le_of_lt (p.tsum_coe ▸ by
      rw [prefixMass]; exact tsum_le_tsum fun φ ↦ by split_ifs <;> simp) ENNReal.one_lt_top).ne
    have hsum : (∑' φ, {φ | MatchesPrefix j hist φ}.indicator p φ) = prefixMass p j hist :=
      tsum_congr fun φ ↦ by simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    simp only [causalInputOfPMF, hp, ↓reduceDIte, PMF.map_apply]
    rw [tsum_congr (g := fun φ ↦ (let _ := Classical.propDecidable; if MatchesPrefix j hist φ ∧
        φ j (fun u ↦ (hist u).2) = a then p φ else 0) * (prefixMass p j hist)⁻¹) fun φ ↦ by
      rw [PMF.filter_apply, hsum]; by_cases hm : MatchesPrefix j hist φ <;>
        by_cases ha : φ j (fun u ↦ (hist u).2) = a <;> simp [Set.mem_ofPred_eq, hm, ha, Ne.symm],
      ENNReal.tsum_mul_right, mul_comm (prefixMass p j hist), mul_assoc,
      ENNReal.inv_mul_cancel hpos hne, mul_one]
  · have h0 : prefixMass p j hist = 0 := tsum_eq_zero_iff.mpr fun φ ↦
      ite_eq_right_iff.mpr fun hm ↦ not_not.mp fun hne ↦ hp ⟨φ, hm, hne⟩
    rw [h0, zero_mul, eq_comm, tsum_eq_zero_iff]
    exact fun φ ↦ by
      split_ifs with h <;> [exact not_not.mp fun hne ↦ hp ⟨φ, h.1, hne⟩; rfl]

private def CompatPrefix {K L : ℕ} {B : ℝ} (s : Fin K) (k : ℕ) (hk : k ≤ L)
    (x : Fin k → AllowedInput K B) (φ : DetLegitStrategy K L B) : Prop :=
  ∀ u : Fin k, φ ⟨u.val, u.isLt.trans_le hk⟩
    (fun r : Fin u.val ↦ bbpOutput s (x ⟨r.val, r.isLt.trans u.isLt⟩).1) = x u

private lemma blockStatePrefixPMF_causalInputOfPMF {K L : ℕ} {B : ℝ}
    (p : PMF (DetLegitStrategy K L B)) (hB : 0 ≤ B) (s : Fin K) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : Fin k → AllowedInput K B),
      blockStatePrefixPMF (causalInputOfPMF p hB) s k hk x =
        let _ := Classical.propDecidable
        ∑' φ : DetLegitStrategy K L B, if CompatPrefix s k hk x φ then p φ else 0
  | 0, hk, x => by
      classical
      obtain rfl : x = Fin.elim0 := Subsingleton.elim _ _
      simp only [blockStatePrefixPMF, PMF.pure_apply, ↓reduceIte,
        show ∀ φ : DetLegitStrategy K L B, CompatPrefix s 0 hk Fin.elim0 φ from fun _ u ↦ u.elim0]
      exact p.tsum_coe.symm
  | k + 1, hk, x => by
      classical
      let hist : Fin k → AllowedInput K B × Bool :=
        fun u ↦ (Fin.init x u, bbpOutput s (Fin.init x u).1)
      rw [blockStatePrefixPMF_succ_apply, show blockStatePrefixPMF (causalInputOfPMF p hB) s k
          (Nat.le_of_lt hk) (Fin.init x) = prefixMass p ⟨k, hk⟩ hist from
        blockStatePrefixPMF_causalInputOfPMF p hB s k (Nat.le_of_lt hk) _,
        prefixMass_mul_causalInputOfPMF]
      exact tsum_congr fun φ ↦ by simp [show (MatchesPrefix ⟨k, hk⟩ hist φ ∧ φ ⟨k, hk⟩
          (fun u ↦ (hist u).2) = x (Fin.last k)) ↔ CompatPrefix s (k + 1) hk x φ from
        ⟨fun ⟨hm, hl⟩ u ↦ Fin.lastCases hl (fun v ↦ hm v) u,
         fun hc ↦ ⟨fun v ↦ hc v.castSucc, hc (Fin.last k)⟩⟩]

private lemma compatPrefix_iff_eq_detPrefixRun {K L : ℕ} {B : ℝ} (s : Fin K)
    (φ : DetLegitStrategy K L B) (k : ℕ) (hk : k ≤ L) (x : Fin k → AllowedInput K B) :
    CompatPrefix s k hk x φ ↔
      x = detPrefixRun s k (fun r ↦ φ ⟨r.val, r.isLt.trans_le hk⟩) := by
  refine ⟨fun hc ↦ funext fun u ↦ ?_, by rintro rfl u; exact detPrefixRun_eq_eval_strategy s k _ u⟩
  have hpt : ∀ (n : ℕ) (hn : n < k), x ⟨n, hn⟩ = detPrefixRun s k
      (fun r ↦ φ ⟨r.val, r.isLt.trans_le hk⟩) ⟨n, hn⟩ := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
      intro hn; rw [← hc ⟨n, hn⟩, ← detPrefixRun_eq_eval_strategy s k _ ⟨n, hn⟩]; congr 1
      funext r; exact congrArg (bbpOutput s ·.1) (ih r.val r.isLt (r.isLt.trans hn))
  exact hpt u.val u.isLt

/-- For any `p : PMF (DetLegitStrategy K L B)`, `causalInputOfPMF p hB` produces the same
`(S, Y^L)` distribution as `channelOutputPMF p (bbpBlockDMC K L B hK)`. -/
theorem channelOutputPMF_eq_map_blockJointPMF_causalInputOfPMF {K L : ℕ} {B : ℝ}
    (hK : 0 < K) (hB : 0 ≤ B) (p : PMF (DetLegitStrategy K L B)) :
    channelOutputPMF p (bbpBlockDMC K L B hK) =
      (blockJointPMF hK (embedLegit (causalInputOfPMF p hB))).map
        fun st ↦ (st.1, fun j ↦ bbpOutput st.1 (st.2.2 j).1) := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; ext ⟨s, y⟩
  rw [map_sy_blockJointPMF hK (causalInputOfPMF p hB), PMF.bind_apply, tsum_eq_single s]; swap
  · intro s' hs'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hs'.symm], mul_zero]
  rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply]
  simp_rw [Prod.mk.injEq, true_and, blockStatePrefixPMF_causalInputOfPMF p hB s L le_rfl,
    show ∀ x : Fin L → AllowedInput K B, (if y = (fun j ↦ bbpOutput s (x j).1) then
        (∑' φ : DetLegitStrategy K L B, if CompatPrefix s L le_rfl x φ then p φ else 0) else 0) =
      ∑' φ : DetLegitStrategy K L B, if y = (fun j ↦ bbpOutput s (x j).1) ∧
        CompatPrefix s L le_rfl x φ then p φ else 0 from fun x ↦ by
      by_cases hy : y = fun j ↦ bbpOutput s (x j).1 <;> simp [hy]]
  rw [tsum_comm, show (∑' φ : DetLegitStrategy K L B, ∑' x : Fin L → AllowedInput K B,
      if y = (fun j ↦ bbpOutput s (x j).1) ∧ CompatPrefix s L le_rfl x φ then p φ else 0) =
      ∑' φ : DetLegitStrategy K L B, if detEval φ s L le_rfl = y then p φ else 0 from
    tsum_congr fun φ ↦ by
      simp_rw [show ∀ x : Fin L → AllowedInput K B, (if y = (fun j ↦ bbpOutput s (x j).1) ∧
          CompatPrefix s L le_rfl x φ then p φ else 0) = if x = detPrefixRun s L φ then
            (if detEval φ s L le_rfl = y then p φ else 0) else 0 from fun x ↦ by
        simp only [compatPrefix_iff_eq_detPrefixRun s φ L le_rfl x,
          detEval_eq_output_detPrefixRun φ s L le_rfl]
        by_cases hx : x = detPrefixRun s L φ <;>
          by_cases hd : (fun u ↦ bbpOutput s (detPrefixRun s L φ u).1) = y <;>
          simp [hx, hd, Ne.symm], tsum_ite_eq],
    ← ENNReal.tsum_mul_left, channelOutputPMF_def, PMF.bind_apply]
  exact tsum_congr fun φ ↦ by rw [bbpBlockDMC_apply]; split_ifs with h <;> simp [mul_comm]

/-- Any mixture over `DetLegitStrategy K L B` achieves the same mutual information on
`bbpBlockDMC` as `causalInputOfPMF p hB` achieves in `blockLegitEntropy`. -/
theorem channelMutualInfo_bbpBlockDMC_eq_blockLegitEntropy
    {K L : ℕ} {B : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (p : PMF (DetLegitStrategy K L B)) :
    channelMutualInfo p (bbpBlockDMC K L B hK) =
      blockLegitEntropy hK (embedLegit (causalInputOfPMF p hB)) := by
  rw [channelMutualInfo_bbpBlockDMC_eq_condEntropy hK p,
    channelOutputPMF_eq_map_blockJointPMF_causalInputOfPMF hK hB p,
    ← blockLegitEntropy_eq_map_syOf hK (embedLegit (causalInputOfPMF p hB))]

private lemma bddAbove_range_blockLegitEntropy_div {K L : ℕ} {B : ℝ} (hK : 0 < K) (hL : 0 < L) :
    BddAbove (Set.range fun P : CausalLegitInput K L B ↦
      blockLegitEntropy hK (embedLegit P) / (L : ℝ)) := by
  refine ⟨1, ?_⟩; rintro _ ⟨P, rfl⟩; rw [div_le_one (Nat.cast_pos.mpr hL), blockLegitEntropy_def]
  set μ := (blockJointPMF hK (embedLegit P)).toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  refine (Finset.sum_le_sum fun _ _ ↦ (bitCondEntropyRV_le_bitEntropyRV
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).trans
    ((bitEntropyRV_le_logb_card _ μ Measurable.of_discrete.aemeasurable).trans_eq
      (by rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]))).trans_eq
    (by simp)

/-- **Block super-channel capacity identity** (Kuhn equivalence):
`infoCapacity (bbpBlockDMC K L B hK) = L * mainInfoCapacity K L B hK`. -/
theorem infoCapacity_bbpBlockDMC_eq {K L : ℕ} {B : ℝ} (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) :
    infoCapacity (bbpBlockDMC K L B hK) = (L : ℝ) * mainInfoCapacity K L B hK := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have _ : Nonempty (DetLegitStrategy K L B) := ⟨fun _ _ ↦ zeroAllowedInput K hB⟩
  have _ : Nonempty (CausalLegitInput K L B) := ⟨fun _ _ ↦ PMF.pure (zeroAllowedInput K hB)⟩
  refine le_antisymm ?_ ?_
  · rw [infoCapacity_def]; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨p, rfl⟩; dsimp
    rw [channelMutualInfo_bbpBlockDMC_eq_blockLegitEntropy hK hB p, ← div_le_iff₀' hLpos,
      mainInfoCapacity_def]
    exact le_csSup (bddAbove_range_blockLegitEntropy_div hK hL) ⟨causalInputOfPMF p hB, rfl⟩
  · rw [← le_div_iff₀' hLpos, mainInfoCapacity_def]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨P, rfl⟩
    rw [div_le_div_iff_of_pos_right hLpos, ← channelMutualInfo_strategyPMF hK P]
    exact channelMutualInfo_le_infoCapacity (strategyPMF P) (bbpBlockDMC K L B hK)

/-! ### Part 3: Achievability Bridge and Operational Main-Channel Capacity -/

private lemma detEval_apply {K L : ℕ} {B : ℝ} (φ : DetLegitStrategy K L B) (s : Fin K) :
    ∀ (k : ℕ) (hk : k ≤ L) (u : Fin k), detEval φ s k hk u = bbpOutput s
      (φ ⟨u.val, u.isLt.trans_le hk⟩ (detEval φ s u.val (Nat.le_of_lt (u.isLt.trans_le hk)))).1
  | 0, _, u => Fin.elim0 u
  | k + 1, hk, u => Fin.lastCases (by rw [detEval_succ, Fin.snoc_last]; rfl) (fun v ↦ by
      rw [detEval_succ, Fin.snoc_castSucc, detEval_apply φ s k (Nat.le_of_lt hk)]; rfl) u

private lemma bbpTime_lt {ℓ L : ℕ} (hL : 0 < L) (t : Fin (ℓ * L))
    (u : Fin (bbpStepIdx hL t).val) : (bbpBlockIdx hL t).val * L + u.val < t.val := by
  have hu : u.val < t.val % L := by simpa [bbpStepIdx_def] using u.isLt
  have := Nat.div_add_mod t.val L; rw [bbpBlockIdx_def, mul_comm _ L]; omega

private def bbpPrevTime {ℓ L : ℕ} (hL : 0 < L) (t : Fin (ℓ * L))
    (u : Fin (bbpStepIdx hL t).val) : Fin (ℓ * L) :=
  ⟨(bbpBlockIdx hL t).val * L + u.val, (bbpTime_lt hL t u).trans t.isLt⟩

private lemma bbpIdx_prevTime {ℓ L : ℕ} (hL : 0 < L) (t : Fin (ℓ * L))
    (u : Fin (bbpStepIdx hL t).val) : bbpBlockIdx hL (bbpPrevTime hL t u) = bbpBlockIdx hL t ∧
      bbpStepIdx hL (bbpPrevTime hL t u) = ⟨u.val, u.isLt.trans (bbpStepIdx hL t).isLt⟩ := by
  have hu : u.val < L := u.isLt.trans (bbpStepIdx hL t).isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp [bbpBlockIdx_def, bbpStepIdx_def, bbpPrevTime,
    mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu]

/-- Convert a deterministic block code `C` on the single-block super-channel `bbpBlockDMC`
into a causal main-channel feedback code `BBPMainCode`. -/
def channelBlockCodeToMainCode {K ℓ L M : ℕ} {B : ℝ} (hL : 0 < L)
    (C : ChannelBlockCode (DetLegitStrategy K L B) (Fin K × (Fin L → Bool)) ℓ M) :
    BBPMainCode M K ℓ L B where
  encoder t w hist := PMF.pure (C.encoder w (bbpBlockIdx hL t) (bbpStepIdx hL t)
    fun u : Fin (bbpStepIdx hL t).val ↦ (hist ⟨(bbpPrevTime hL t u).val, bbpTime_lt hL t u⟩).2)
  decoder sL yL := C.decoder (fun i ↦ (sL i, fun j ↦ yL (bbpFlatIdx i j)))

private def detMainInput {K ℓ L M : ℕ} {B : ℝ} (hL : 0 < L)
    (C : ChannelBlockCode (DetLegitStrategy K L B) (Fin K × (Fin L → Bool)) ℓ M)
    (w : Fin M) (sL : Fin ℓ → Fin K) (t : Fin (ℓ * L)) : AllowedInput K B :=
  C.encoder w (bbpBlockIdx hL t) (bbpStepIdx hL t) (detEval (C.encoder w (bbpBlockIdx hL t))
    (sL (bbpBlockIdx hL t)) (bbpStepIdx hL t).val (bbpStepIdx hL t).isLt.le)

private lemma detMainInput_eq {K ℓ L M : ℕ} {B : ℝ} (hL : 0 < L)
    (C : ChannelBlockCode (DetLegitStrategy K L B) (Fin K × (Fin L → Bool)) ℓ M)
    (w : Fin M) (sL : Fin ℓ → Fin K) {t : Fin (ℓ * L)} {i : Fin ℓ} {j : Fin L}
    (hi : bbpBlockIdx hL t = i) (hj : bbpStepIdx hL t = j) : detMainInput hL C w sL t =
      C.encoder w i j (detEval (C.encoder w i) (sL i) j.val j.isLt.le) := by subst hi hj; rfl

private lemma codeJointPMF_channelBlockCodeToMainCode_apply {K ℓ L M : ℕ} {B : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : ChannelBlockCode (DetLegitStrategy K L B) (Fin K × (Fin L → Bool)) ℓ M)
    (ω : BBPSample M K ℓ L B) :
    codeJointPMF hM hK hL (channelBlockCodeToMainCode hL C).toFeedbackCode ω =
      if ω.x = detMainInput hL C ω.w ω.sL then
        (M : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [codeJointPMF_apply]
  have henc : ∀ t : Fin (ℓ * L), (channelBlockCodeToMainCode hL C).toFeedbackCode.encoder t ω.w
      (codeHistory hL ω t) = PMF.pure (C.encoder ω.w (bbpBlockIdx hL t) (bbpStepIdx hL t) fun u ↦
        bbpOutput (ω.sL (bbpBlockIdx hL (bbpPrevTime hL t u)))
          (ω.x (bbpPrevTime hL t u)).1) := fun _ ↦ rfl
  have hprev : ∀ t u, bbpOutput (ω.sL (bbpBlockIdx hL (bbpPrevTime hL t u)))
      (detMainInput hL C ω.w ω.sL (bbpPrevTime hL t u)).1 = detEval (C.encoder ω.w
        (bbpBlockIdx hL t)) (ω.sL (bbpBlockIdx hL t)) (bbpStepIdx hL t).val
        (bbpStepIdx hL t).isLt.le u := fun t u ↦ by
    obtain ⟨h1, h2⟩ := bbpIdx_prevTime hL t u
    rw [h1, detMainInput_eq hL C ω.w ω.sL h1 h2, detEval_apply]
  have hiff : (∀ t, (channelBlockCodeToMainCode hL C).toFeedbackCode.encoder t ω.w
      (codeHistory hL ω t) (ω.x t) = 1) ↔ ω.x = detMainInput hL C ω.w ω.sL := by
    refine ⟨fun hall ↦ funext fun t ↦ ?_, fun hω t ↦ ?_⟩
    · suffices h : ∀ n (t : Fin (ℓ * L)), t.val = n →
          ω.x t = detMainInput hL C ω.w ω.sL t from h t.val t rfl
      intro n; induction n using Nat.strong_induction_on with | ind n ih =>
        intro t hn; have ht := hall t; rw [henc t, PMF.pure_apply] at ht
        split_ifs at ht with h; swap; · exact absurd ht zero_ne_one
        rw [h, detMainInput]; exact congrArg (C.encoder ω.w _ _) (funext fun u ↦ by
          rw [ih _ (hn ▸ bbpTime_lt hL t u) _ rfl, hprev t u])
    · rw [henc t, PMF.pure_apply]; split_ifs with h; · rfl
      exact absurd (by
        rw [hω, detMainInput]
        exact congrArg (C.encoder ω.w _ _) (funext fun u ↦ (hprev t u).symm)) h
  split_ifs with hω
  · rw [Finset.prod_eq_one fun t _ ↦ hiff.2 hω t, mul_one]
  · obtain ⟨t₀, ht₀⟩ := not_forall.mp (mt hiff.1 hω)
    have h0 : (channelBlockCodeToMainCode hL C).toFeedbackCode.encoder t₀ ω.w
        (codeHistory hL ω t₀) (ω.x t₀) = 0 := by
      rw [henc t₀, PMF.pure_apply] at ht₀ ⊢; split_ifs at ht₀ ⊢ <;> simp_all
    rw [Finset.prod_eq_zero (Finset.mem_univ t₀) h0, mul_zero]

/-- Exact error-probability equivalence between `channelBlockCodeToMainCode hL C` on the main
BBP channel and `C` on the single-block super-channel `bbpBlockDMC`. -/
theorem mainErrorProb_channelBlockCodeToMainCode_eq_avgBlockError {K ℓ L M : ℕ} {B : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : ChannelBlockCode (DetLegitStrategy K L B) (Fin K × (Fin L → Bool)) ℓ M) :
    mainErrorProb hM hK hL (channelBlockCodeToMainCode hL C) =
      avgBlockError (bbpBlockDMC K L B hK) C := by
  classical
  let _ : Fintype (BBPSample M K ℓ L B) := Fintype.ofFinite _
  have hsymm : ∀ w sL sE x, (bbpSampleEquiv M K ℓ L B).symm (w, sL, sE, x) = ⟨w, sL, sE, x⟩ :=
    fun _ _ _ _ ↦ rfl
  rw [mainErrorProb_def, codeErrorProb_def, codeMeasure_def, Measure.real,
    PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun _ _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ _)]
  set p := codeJointPMF hM hK hL (channelBlockCodeToMainCode hL C).toFeedbackCode
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  rw [← (bbpSampleEquiv M K ℓ L B).symm.sum_comp]; simp only [Fintype.sum_prod_type, hsymm]
  have hsL : ∀ w sL sE, (channelBlockCodeToMainCode hL C).toFeedbackCode.decoder sL
      (sampleYL hL ⟨w, sL, sE, detMainInput hL C w sL⟩) =
      C.decoder fun i ↦ (sL i, detEval (C.encoder w i) (sL i) L le_rfl) := fun w sL _ ↦
    congrArg C.decoder (funext fun i ↦ Prod.ext rfl (funext fun j ↦ by
      rw [sampleYL_def]; dsimp; rw [bbpBlockIdx_flatIdx, detMainInput_eq hL C w sL
        (bbpBlockIdx_flatIdx hL i j) (bbpStepIdx_flatIdx hL i j), detEval_apply]))
  have hinner : ∀ w sL sE, (∑ x, if (channelBlockCodeToMainCode hL C).toFeedbackCode.decoder sL
      (sampleYL hL ⟨w, sL, sE, x⟩) ≠ w then (p ⟨w, sL, sE, x⟩).toReal else 0) =
      if C.decoder (fun i ↦ (sL i, detEval (C.encoder w i) (sL i) L le_rfl)) ≠ w then
        (M : ℝ)⁻¹ * ((K ^ ℓ : ℕ) : ℝ)⁻¹ * ((K ^ ℓ : ℕ) : ℝ)⁻¹ else 0 := fun w sL sE ↦
    Finset.sum_eq_single (detMainInput hL C w sL) (fun x _ hx ↦ by
      simp only [p, codeJointPMF_channelBlockCodeToMainCode_apply hM hK hL C ⟨w, sL, sE, x⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx, ENNReal.toReal_zero, ite_self])
      (fun h ↦ absurd (Finset.mem_univ _) h) |>.trans (by
      simp only [p, codeJointPMF_channelBlockCodeToMainCode_apply hM hK hL C ⟨w, sL, sE, _⟩,
        hsL, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast])
  have hmul : ∀ (c : Prop) [Decidable c], ((K ^ ℓ : ℕ) : ℝ) *
      (if c then (M : ℝ)⁻¹ * ((K ^ ℓ : ℕ) : ℝ)⁻¹ * ((K ^ ℓ : ℕ) : ℝ)⁻¹ else 0) =
      (if c then ((K ^ ℓ : ℕ) : ℝ)⁻¹ else 0) * (M : ℝ)⁻¹ := fun c _ ↦ by
    have : ((K ^ ℓ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hK.ne')
    split_ifs <;> [field_simp; simp]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, hmul, ← Finset.sum_mul, ← div_eq_mul_inv]
  rw [avgBlockError_def]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  let eqv : (Fin ℓ → Fin K) × (Fin ℓ → Fin L → Bool) ≃ (Fin ℓ → Fin K × (Fin L → Bool)) :=
    ⟨fun p i ↦ (p.1 i, p.2 i), fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [codeWordError_def, ← eqv.sum_comp, Fintype.sum_prod_type]; symm
  refine Finset.sum_congr rfl fun sL _ ↦ ?_
  rw [Finset.sum_eq_single (fun i ↦ detEval (C.encoder w i) (sL i) L le_rfl)]
  · rw [dmcExtend_apply, PMF.pi_apply]; simp [eqv, bbpBlockDMC_apply]
  · intro y2 _ hy2; obtain ⟨i₀, hi₀⟩ := not_forall.mp fun h ↦ hy2 (funext h)
    rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_eq_zero (Finset.mem_univ i₀)]
    · simp
    · dsimp only [eqv]; rw [bbpBlockDMC_apply]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h.symm hi₀
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Direct coding theorem for Lemma 2: every nonnegative rate
strictly below `mainInfoCapacity K L B hK` is achievable on the main BBP channel. -/
theorem isAchievableMainRate_of_lt_mainInfoCapacity {K L : ℕ} {B R : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) (hR0 : 0 ≤ R)
    (hR : R < mainInfoCapacity K L B hK) : IsAchievableMainRate K L B R := by
  let _ : Nonempty (DetLegitStrategy K L B) := ⟨fun _ _ ↦ zeroAllowedInput K hB⟩
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hLR_lt : (L : ℝ) * R < infoCapacity (bbpBlockDMC K L B hK) := by
    rw [infoCapacity_bbpBlockDMC_eq hK hL hB]; exact mul_lt_mul_of_pos_left hR hLpos
  obtain ⟨_, M, C, hM, htend⟩ := isAchievableMaxRate_iff.mp
    (isAchievableMaxRate_of_lt_infoCapacity (mul_nonneg hLpos.le hR0) hLR_lt)
  rw [isAchievableMainRate_def]; refine ⟨hR0, hK, hL, hB, fun hK' hL' ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨hM1, hMrate⟩ := hM ℓ ((le_max_left 1 N₀).trans hℓ)
  have hMpos : 0 < M ℓ := Nat.succ_le_iff.mp hM1
  refine ⟨M ℓ, hMpos, channelBlockCodeToMainCode hL' (C ℓ), ?_, ?_⟩
  · have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr ((le_max_left 1 N₀).trans hℓ)
    rw [Nat.cast_mul, le_div_iff₀ (mul_pos hℓpos hLpos)]; linarith [(le_div_iff₀ hℓpos).mp hMrate]
  · have herr := hN₀ ℓ ((le_max_right 1 N₀).trans hℓ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxBlockError_nonneg _ _ hMpos)] at herr
    rw [mainErrorProb_channelBlockCodeToMainCode_eq_avgBlockError hMpos hK' hL' (C ℓ),
      show bbpBlockDMC K L B hK' = bbpBlockDMC K L B hK from rfl]
    exact (avgBlockError_le_maxBlockError _ _ hMpos).trans herr.le

private lemma bddAbove_isAchievableMainRate_aux {K L : ℕ} {B : ℝ} :
    BddAbove {R : ℝ | IsAchievableMainRate K L B R} := by
  refine ⟨2 * (2 + Real.logb 2 K), fun R hR ↦ ?_⟩
  change IsAchievableMainRate K L B R at hR
  rw [isAchievableMainRate_def] at hR; obtain ⟨_, hK, hL, _, hach⟩ := hR
  obtain ⟨ℓ₀, hℓ₀, hcode⟩ := hach hK hL (1 / 2) (by norm_num)
  obtain ⟨M, hM, C, hMrate, hMerr⟩ := hcode ℓ₀ le_rfl
  by_cases hM1 : M = 1
  · subst hM1; have : 0 ≤ Real.logb 2 K := Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hK)
    linarith [show R ≤ 0 by simpa using hMrate]
  · have hM2 : 2 ≤ M := by omega
    let _ : Fintype (BBPSample M K ℓ₀ L B) := Fintype.ofFinite _
    set P := codeMeasure hM hK hL C.toFeedbackCode
    let U : BBPSample M K ℓ₀ L B → Fin M := (·.w)
    let V : BBPSample M K ℓ₀ L B → (Fin ℓ₀ → Fin K) × (Fin (ℓ₀ * L) → Bool) :=
      fun ω ↦ (ω.sL, sampleYL hL ω)
    have hU : AEMeasurable U P := Measurable.of_discrete.aemeasurable
    have hV : AEMeasurable V P := Measurable.of_discrete.aemeasurable
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (by simpa using hM2) hU hV
      (gHat := fun v ↦ C.decoder v.1 v.2) Measurable.of_discrete
    have hpe : P.real {ω | C.decoder (V ω).1 (V ω).2 ≠ U ω} ≤ 1 / 2 := by
      rw [mainErrorProb_def, codeErrorProb_def] at hMerr; exact hMerr
    have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hmul := mul_le_mul hpe (Real.log_le_log (by linarith) (by linarith : (M : ℝ) - 1 ≤ M))
      (Real.log_nonneg (by linarith)) (by norm_num)
    simp only [Fintype.card_fin] at hfano
    have hentV : shannonEntropyRVReal V P ≤ (ℓ₀ : ℝ) * Real.log K + (ℓ₀ * L : ℕ) * Real.log 2 := by
      have hle := shannonEntropyReal_le_log_card (P.map V)
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_mul, Nat.cast_pow] at hle
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hle
      simpa [shannonEntropyRVReal_def] using hle
    have hentW : shannonEntropyRVReal U P = Real.log M := by
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩; have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      rw [shannonEntropyRVReal_def, show P = (codeJointPMF hM hK hL C.toFeedbackCode).toMeasure
          from codeMeasure_def .., PMF.toMeasure_map _ _ Measurable.of_discrete,
        show U = Prod.fst ∘ fun ω : BBPSample M K ℓ₀ L B ↦ (ω.w, ω.sL, ω.sE) from rfl,
        ← PMF.map_comp, map_wSLSE_codeJointPMF]
      simp only [PMF.map_bind, PMF.map_comp]
      rw [show (fun a : Fin M ↦ (PMF.uniformFintype (Fin ℓ₀ → Fin K)).bind fun a_1 ↦
          (PMF.uniformFintype (Fin ℓ₀ → Fin K)).map
            (Prod.fst ∘ fun sE : Fin ℓ₀ → Fin K ↦ (a, a_1, sE))) =
          PMF.pure from funext fun a ↦ by
        simp_rw [show ∀ a_1 : Fin ℓ₀ → Fin K,
            (Prod.fst ∘ fun sE : Fin ℓ₀ → Fin K ↦ (a, a_1, sE)) = Function.const _ a from
          fun _ ↦ rfl, PMF.map_const]
        exact PMF.bind_const _ _,
        PMF.bind_pure, shannonEntropyReal_toMeasure,
        (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    have hlogM_bound : (1 / 2 : ℝ) * Real.log M ≤
        Real.log 2 + (ℓ₀ : ℝ) * Real.log K + (ℓ₀ * L : ℕ) * Real.log 2 := by
      linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV,
        toReal_mutualInfoRV_eq_add_sub_joint hU hV, shannonEntropyRVReal_prod_eq_left hU hV,
        condEntropyRVReal_nonneg V U P]
    refine hMrate.trans ?_; rw [Real.logb, div_div, div_le_iff₀ (by positivity)]
    have h1le : (1 : ℝ) ≤ ((ℓ₀ * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hℓ₀ hL
    have hℓL : (ℓ₀ : ℝ) * Real.log K ≤ ((ℓ₀ * L : ℕ) : ℝ) * Real.log K := by
      rw [Nat.cast_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
        (Real.log_nonneg (Nat.one_le_cast.mpr hK)) (by exact_mod_cast hL)) (Nat.cast_nonneg _)
    have hlogbK : Real.log K = Real.logb 2 K * Real.log 2 := by
      rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
    nlinarith

/-- `0 ≤ mainInfoCapacity K L B hK` whenever `0 < K`, `0 < L`, and `0 ≤ B`. -/
theorem mainInfoCapacity_nonneg {K L : ℕ} {B : ℝ} (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) :
    0 ≤ mainInfoCapacity K L B hK := by
  let P₀ : CausalLegitInput K L B := fun _ _ ↦ PMF.pure (zeroAllowedInput K hB)
  rw [mainInfoCapacity_def]
  refine le_trans ?_ (le_csSup (bddAbove_range_blockLegitEntropy_div hK hL) ⟨P₀, rfl⟩)
  dsimp; rw [blockLegitEntropy_def]
  have : IsProbabilityMeasure (blockJointPMF hK (embedLegit P₀)).toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ bitCondEntropyRV_nonneg _ _ _)
    (Nat.cast_pos.mpr hL).le

/-- **Lemma 2 direct coding bound**:
`mainInfoCapacity K L B hK ≤ mainChannelCapacity K L B`. -/
theorem mainInfoCapacity_le_mainChannelCapacity {K L : ℕ} {B : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hB : 0 ≤ B) :
    mainInfoCapacity K L B hK ≤ mainChannelCapacity K L B := by
  rw [mainChannelCapacity_def]; refine le_of_forall_lt_imp_le_of_dense fun R hR ↦ ?_
  rcases lt_or_ge R 0 with hRneg | hR0
  · exact hRneg.le.trans (le_csSup bddAbove_isAchievableMainRate_aux
      (isAchievableMainRate_zero hK hL hB))
  · exact le_csSup bddAbove_isAchievableMainRate_aux
      (isAchievableMainRate_of_lt_mainInfoCapacity hK hL hB hR0 hR)

end

end Papers.arxiv_2508_20980

end
