module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13222.StreamList
public import Papers.arxiv_2507_13222.UniformConceptClass

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Sample Linear-Time Learner for `U_{L,V}` (`extensions.tex:40`)

Formalizes the junta-sparsity large-sample learner for `unifCertConceptClass E V ℓ`: every concept
in `U_{L,V}` depends only on its leading `idxBits E ℓ n` bits and takes value `true` on at most
`E.rateConst * ℓ n = O(p(n))` index values. Using `computableInO_streamListPair`, the learner
truncates each labeled example to its first `idxBits E ℓ n` bits in a single linear pass and runs
in strict linear `MultiTapeTM` time `O((unifDim E ℓ n + 1) * (p(n) / ε + 1))` over every
distribution.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Complexity Cslib.MachineLearning
open Cslib.MachineLearning.PACLearning Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM MeasureTheory Finset
open scoped ENNReal NNReal

private def truncSample (p : ℕ × List (List Bool × Bool)) : List (List Bool) :=
  p.2.map fun e => e.1.take p.1 ++ [e.2]

private theorem computableInO_truncSample :
    ComputableInO truncSample (encPair encUnary encSample) (encList encBits)
      (fun p => (encPair encUnary encSample p).length + p.2.length * (p.1 + 1))
      (fun p => (encPair encUnary encSample p).length + p.2.length * (p.1 + 1)) := by
  let EStep := encPair encUnary encExample
  have hnext : ComputableInO (fun q : ℕ × (List Bool × Bool) => q.1) EStep encUnary
      (fun q => (EStep q).length) (fun q => (EStep q).length) :=
    ComputableInO.fst encUnary encExample
  have hemit : ComputableInO (fun q : ℕ × (List Bool × Bool) => q.2.1.take q.1 ++ [q.2.2])
      EStep (encFramed encBits)
      (fun q => (EStep q).length) (fun q => (EStep q).length) := by
    have hk := ComputableInO.fst encUnary encExample
    have he := ComputableInO.snd encUnary encExample
    have hx := (ComputableInO.fst encBits encBool).comp_linear he
    have hb := (ComputableInO.snd encBits encBool).comp_linear he
    have htake := ComputableInDegree.bitsTake.inO_one.comp_linear (hx.prod hk)
    have hb1 : ComputableInO (fun q : ℕ × (List Bool × Bool) => [q.2.2]) EStep encBits
        (fun q => (EStep q).length) (fun q => (EStep q).length) :=
      (ComputableInO.of_eq (f := fun b : Bool => [b]) (encIn := encBool) (encMid := encBits)
        fun _ => rfl).comp_linear hb
    have happ := ComputableInO.bitsAppend' htake hb1
    have hfr := (ComputableInDegree.of_frame (f := id) (encIn := encBits)
      (encMid := encFramed encBits) fun _ => rfl).inO_one.comp_linear happ
    exact hfr.mono 8 (fun q => by
      simp only [length_encPair, encBits_apply, encUnary_apply,
        List.length_replicate, EStep]; omega)
      (fun q => by
        simp only [length_encPair, encBits_apply, encUnary_apply,
          List.length_replicate, EStep]; omega)
  have hfin := ComputableInO.const (encIn := encUnary) (encMid := encBits) ([] : List Bool)
  have hst_const : ∀ (k : ℕ) (S : List (List Bool × Bool)) (j : ℕ),
      streamState k (fun q : ℕ × (List Bool × Bool) => q.1) S j = k := by
    intro k S j
    simp only [streamState]
    induction S.take j generalizing k with
    | nil => rfl
    | cons a l ih => exact ih k
  have hstream := computableInO_streamListPair
    (encA := encExample) (encS := encUnary) (encE := encFramed encBits)
    (encF := encBits) (encOut := encList encBits)
    (g := truncSample) hnext hemit hfin
    (fun p => by
      simp only [encBits_apply, List.append_nil, truncSample]
      induction p.2 with
      | nil => rfl
      | cons e l ih =>
        rw [List.map_cons, encList_cons, streamEmit, encFramed_apply, encBits_apply, ih])
    (roundCost := fun p j => 16 * (p.1 + (encExample (p.2[j]?.getD ([], false))).length + 1))
    (lMax := fun p => (encPair encUnary encSample p).length)
    (fun p j hj => by
      rw [hst_const, hst_const]
      simp only [List.getElem?_eq_getElem hj, Option.getD_some, EStep, length_encPair,
        encUnary_apply, List.length_replicate]
      omega)
    (fun p j _ => by
      rw [hst_const]; simp only [length_encPair, encUnary_apply, List.length_replicate]; omega)
    (fun p j hj => by
      have h1 := SizedListEncoding.length_elem_le (encA := encExample) (encL := encSample)
        p.2 p.2[j] (List.getElem_mem hj)
      have h2 : (encSample p.2).length ≤ (encPair encUnary encSample p).length := by
        rw [length_encPair]; omega
      exact h1.trans h2)
  have hsum_elem : ∀ S : List (List Bool × Bool),
      ∑ j ∈ Finset.range S.length, (encExample (S[j]?.getD ([], false))).length ≤
        (encSample S).length := by
    intro S
    induction S with
    | nil => simp
    | cons e l ih =>
      rw [List.length_cons, Finset.sum_range_succ', encSample_cons, List.length_append,
        length_frame]
      simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
      change (∑ k ∈ Finset.range l.length, (encExample (l[k]?.getD ([], false))).length) +
        (encExample e).length ≤ _
      omega
  refine hstream.mono 24 (fun p => ?_) (fun p => ?_)
  all_goals
    rw [hst_const]
    have hsum_split : ∑ j ∈ Finset.range p.2.length,
        16 * (p.1 + (encExample (p.2[j]?.getD ([], false))).length + 1) ≤
        16 * (p.2.length * (p.1 + 1) + (encSample p.2).length) := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left 16 ?_
      have h1 : ∑ j ∈ Finset.range p.2.length,
          (p.1 + (encExample (p.2[j]?.getD ([], false))).length + 1) =
          (∑ _j ∈ Finset.range p.2.length, (p.1 + 1)) +
          ∑ j ∈ Finset.range p.2.length, (encExample (p.2[j]?.getD ([], false))).length := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by omega
      rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Nat.add_le_add_left (hsum_elem p.2) _
    have hS_le : (encSample p.2).length ≤ (encPair encUnary encSample p).length := by
      rw [length_encPair]; omega
    have hk_le : (encUnary p.1).length ≤ (encPair encUnary encSample p).length := by
      rw [length_encPair]; omega
    change (encUnary p.1).length + (encUnary p.1).length + (encPair encUnary encSample p).length +
      (∑ j ∈ Finset.range p.2.length,
        16 * (p.1 + (encExample (p.2[j]?.getD ([], false))).length + 1)) +
      (encPair encUnary encSample p).length ≤ _
    omega

/-- Deterministic lookup-table learner for `U_{L,V}` with `⌈(r·ℓ(n)·ln 2 + ln(1/δ))/ε⌉` samples. -/
private noncomputable def unifLargeAlg (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (ε δ : ℝ) :
    CompPACLearner (unifDim E ℓ) where
  samples n := ⌈((E.rateConst * ℓ n : ℕ) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊
  coins _ := 0
  learn inp :=
    let kIdx := idxBits E ℓ inp.1.1
    encPair encUnary (encList encBits) (kIdx, truncSample (kIdx, inp.1.2))
  evalHyp inp :=
    decide (inp.2.take (unframe inp.1.2).length ++ [true] ∈ frames (unframeTail inp.1.2))

/-- Statistical PAC guarantee for `unifLargeAlg` via the `≤ 2 ^ (E.rateConst * ℓ n)` hypothesis
class of indicator functions supported on the `1`-coordinates of `E.enc w`. -/
private theorem unifLargeLearner_learnsPAC {ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    (E : EfficientBinaryECC) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    (unifLargeAlg E ℓ ε δ).LearnsPAC (unifCertConceptClass E V ℓ) ε δ := by
  classical
  set alg := unifLargeAlg E ℓ ε δ
  set mFn := alg.samples
  rintro n D f ⟨z, rfl⟩
  have hdet : alg.failProb n D (unifCertConcept E V ℓ n z) ε =
      (PMF.pi (fun _ : Fin (mFn n) => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D (unifCertConcept E V ℓ n z)
          (alg.hyp n (unifCertConcept E V ℓ n z) xs default)} := by
    rw [alg.failProb_eq_sum]
    change ∑ r : Fin 0 → Bool, ((2 : ℝ≥0∞) ^ 0)⁻¹ *
        (PMF.pi (fun _ : Fin (mFn n) => D)).toOuterMeasure
          {xs | ENNReal.ofReal ε < conceptError D (unifCertConcept E V ℓ n z)
            (alg.hyp n (unifCertConcept E V ℓ n z) xs r)} = _
    simp only [pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
    rfl
  rw [hdet]
  set kIdx := idxBits E ℓ n
  set P : Finset (Fin kIdx → Bool) := Finset.univ.filter fun idx =>
    match lexFirstWitness V ℓ (List.ofFn z) with
    | none => false
    | some w => (E.enc w).getD (BitString.binaryValue (List.ofFn idx)) false = true
  have hP_card : P.card ≤ E.rateConst * ℓ n := by
    cases hw : lexFirstWitness V ℓ (List.ofFn z) with
    | none => simp [P, hw]
    | some w =>
      have hw_len : w.length = ℓ n := by
        have := (lexFirstWitness_eq_some_iff.mp hw).1; simpa using this
      have hcw_len : (E.enc w).length = E.rateConst * ℓ n := by rw [E.enc_length, hw_len]
      let img : Finset (Fin kIdx → Bool) :=
        (Finset.range (E.rateConst * ℓ n)).image fun i =>
          BitString.ofList kIdx (BitString.binaryWord kIdx i)
      have hsub : P ⊆ img := by
        intro idx hidx
        simp only [P, hw, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        have hlt : BitString.binaryValue (List.ofFn idx) < E.rateConst * ℓ n := by
          by_contra hge
          have hdef : (E.enc w).getD (BitString.binaryValue (List.ofFn idx)) false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hdef] at hidx; exact Bool.false_ne_true hidx
        refine Finset.mem_image.mpr ⟨BitString.binaryValue (List.ofFn idx),
          Finset.mem_range.mpr hlt, ?_⟩
        have hbw : BitString.binaryWord kIdx (BitString.binaryValue (List.ofFn idx)) =
            List.ofFn idx := by
          simpa only [List.length_ofFn] using binaryWord_binaryValue_eq (List.ofFn idx)
        rw [hbw]
        funext j; simp [BitString.ofList]
      calc P.card ≤ img.card := Finset.card_le_card hsub
        _ ≤ (Finset.range (E.rateConst * ℓ n)).card := Finset.card_image_le
        _ = E.rateConst * ℓ n := Finset.card_range _
  set H : Finset ((Fin (unifDim E ℓ n) → Bool) → Bool) :=
    P.powerset.image fun A y => decide ((fun j : Fin kIdx => y ⟨j.val,
      by rw [unifDim_eq_add]; omega⟩) ∈ A)
  have hH_card : H.card ≤ 2 ^ (E.rateConst * ℓ n) := by
    calc H.card ≤ P.powerset.card := Finset.card_image_le
      _ = 2 ^ P.card := Finset.card_powerset P
      _ ≤ 2 ^ (E.rateConst * ℓ n) := Nat.pow_le_pow_right (by decide) hP_card
  set Df : Measure ((Fin (unifDim E ℓ n) → Bool) × Bool) :=
    (D.map fun x => (x, unifCertConcept E V ℓ n z x)).toMeasure
  have : IsProbabilityMeasure Df := PMF.toMeasure.isProbabilityMeasure _
  have hpi : Measure.pi (fun _ : Fin (mFn n) => Df) =
      ((PMF.pi (fun _ : Fin (mFn n) => D)).map
        (fun xs i => (xs i, unifCertConcept E V ℓ n z (xs i)))).toMeasure := by
    rw [← PMF.toMeasure_pi (fun _ : Fin (mFn n) =>
      D.map fun x => (x, unifCertConcept E V ℓ n z x))]
    exact congrArg PMF.toMeasure
      (PMF.pi_map (fun _ : Fin (mFn n) => D) (fun _ x => (x, unifCertConcept E V ℓ n z x)))
  have htake_eq : ∀ y : Fin (unifDim E ℓ n) → Bool,
      (List.ofFn y).take kIdx =
        List.ofFn (fun j : Fin kIdx => y ⟨j.val, by rw [unifDim_eq_add]; omega⟩) :=
    fun y => by
      apply List.ext_getElem
      · rw [List.length_take, List.length_ofFn, List.length_ofFn, unifDim_eq_add]; omega
      · intro j hj1 hj2; simp
  have hhyp_spec : ∀ xs : Fin (mFn n) → Fin (unifDim E ℓ n) → Bool,
      alg.hyp n (unifCertConcept E V ℓ n z) xs default ∈ H ∧
        ∀ i : Fin (mFn n),
          alg.hyp n (unifCertConcept E V ℓ n z) xs default (xs i) =
            unifCertConcept E V ℓ n z (xs i) := by
    intro xs
    have hhyp_eq : ∀ y, alg.hyp n (unifCertConcept E V ℓ n z) xs default y =
        decide (∃ i : Fin (mFn n),
          (fun j : Fin kIdx => xs i ⟨j.val, by rw [unifDim_eq_add]; omega⟩) =
            (fun j : Fin kIdx => y ⟨j.val, by rw [unifDim_eq_add]; omega⟩) ∧
          unifCertConcept E V ℓ n z (xs i) = true) := by
      intro y
      rw [CompPACLearner.hyp_eq_eval, CompPACLearner.sampleList_eq_ofFn]
      dsimp only [alg, unifLargeAlg]
      simp only [encPair_apply, encUnary_apply, unframe_frame_append, List.length_replicate,
        unframeTail_frame_append, frames_encList, truncSample, List.map_ofFn, List.mem_ofFn,
        Function.comp_apply, encBits_apply]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨i, hw_eq⟩
        have hpair := List.append_inj hw_eq
          (by rw [List.length_take, List.length_take, List.length_ofFn, List.length_ofFn])
        have hpref_eq : (List.ofFn (xs i)).take kIdx = (List.ofFn y).take kIdx := hpair.1
        have hb_eq : unifCertConcept E V ℓ n z (xs i) = true := by simpa using hpair.2
        rw [htake_eq, htake_eq] at hpref_eq
        exact ⟨i, List.ofFn_injective hpref_eq, hb_eq⟩
      · rintro ⟨i, hidx_eq, hb_eq⟩
        refine ⟨i, ?_⟩
        change (List.ofFn (xs i)).take kIdx ++ [unifCertConcept E V ℓ n z (xs i)] =
          (List.ofFn y).take kIdx ++ [true]
        rw [htake_eq, htake_eq, hidx_eq, hb_eq]
    let A : Finset (Fin kIdx → Bool) := P.filter fun idx =>
      ∃ i : Fin (mFn n), (fun j : Fin kIdx => xs i ⟨j.val, by rw [unifDim_eq_add]; omega⟩) = idx
    have hA_sub : A ⊆ P := Finset.filter_subset ..
    have hconcept_idx : ∀ y : Fin (unifDim E ℓ n) → Bool,
        unifCertConcept E V ℓ n z y = true ↔
          (fun j : Fin kIdx => y ⟨j.val, by rw [unifDim_eq_add]; omega⟩) ∈ P := by
      intro y
      simp only [unifCertConcept_eq_match, unifIdx_eq_take, P, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases lexFirstWitness V ℓ (List.ofFn z) <;> simp [← htake_eq y, kIdx]
    have hfunc : alg.hyp n (unifCertConcept E V ℓ n z) xs default =
        fun y => decide ((fun j : Fin kIdx => y ⟨j.val, by rw [unifDim_eq_add]; omega⟩) ∈ A) := by
      funext y
      rw [hhyp_eq y]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, A, Finset.mem_filter]
      constructor
      · rintro ⟨i, hidx_eq, hb⟩
        have hmemP := (hconcept_idx (xs i)).mp hb
        rw [hidx_eq] at hmemP
        exact ⟨hmemP, i, hidx_eq⟩
      · rintro ⟨hmemP, i, hidx_eq⟩
        refine ⟨i, hidx_eq, (hconcept_idx (xs i)).mpr ?_⟩
        rwa [hidx_eq]
    refine ⟨Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr hA_sub, hfunc.symm⟩, fun i => ?_⟩
    rw [hhyp_eq (xs i)]
    cases hfi : unifCertConcept E V ℓ n z (xs i)
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      rintro j hj hfj
      have h1 := (hconcept_idx (xs j)).mp hfj
      rw [hj] at h1
      have h2 := (hconcept_idx (xs i)).mpr h1
      rw [hfi] at h2; exact Bool.false_ne_true h2
    · simp only [decide_eq_true_eq]; exact ⟨i, rfl, hfi⟩
  have hle_m :
      (PMF.pi (fun _ : Fin (mFn n) => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D (unifCertConcept E V ℓ n z)
          (alg.hyp n (unifCertConcept E V ℓ n z) xs default)} ≤
      Measure.pi (fun _ : Fin (mFn n) => Df)
        {S : LabeledSample (Fin (unifDim E ℓ n) → Bool) Bool (mFn n) |
          ∃ h ∈ H, ENNReal.ofReal ε < PACLearning.error Df h ∧ ∀ i, h (S i).1 = (S i).2} := by
    rw [hpi, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
      PMF.toOuterMeasure_map_apply]
    refine OuterMeasure.mono _ fun xs hxs => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hxs ⊢
    rw [conceptError_eq_pacError] at hxs
    exact ⟨alg.hyp n (unifCertConcept E V ℓ n z) xs default, (hhyp_spec xs).1, hxs,
      (hhyp_spec xs).2⟩
  refine hle_m.trans ((measure_pi_exists_consistent_lt_error_le_card_mul_pow
    (fun _ _ => (Set.to_countable _).measurableSet) Df (ENNReal.ofReal ε)).trans ?_)
  have hlog_card : Real.log H.card ≤ (E.rateConst * ℓ n : ℕ) * Real.log 2 := by
    rcases Nat.eq_zero_or_pos H.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · calc Real.log (H.card : ℝ) ≤ Real.log ((2 ^ (E.rateConst * ℓ n) : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hH_card)
        _ = (E.rateConst * ℓ n : ℕ) * Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hm_ineq : Real.log H.card + Real.log δ⁻¹ ≤ ε * (mFn n : ℝ) := by
    have hceil : ((E.rateConst * ℓ n : ℕ) * Real.log 2 + Real.log δ⁻¹) / ε ≤ (mFn n : ℝ) :=
      Nat.le_ceil _
    rw [div_le_iff₀ hε0] at hceil
    linarith
  exact natCast_mul_one_sub_ofReal_pow_le hε0.le hδ0 hm_ineq

/-- **Large-sample linear-time learner for `U_{L,V}`** (`extensions.tex:40`): when `ℓ` is
unary-computable in time `O(p(n))`, for every `ε, δ > 0` there is a deterministic `CompPACLearner`
for `U_{L,V}` using `O(p(n) / ε)` samples and running in strict linear `MultiTapeTM` time
`O((unifDim E ℓ n + 1) * (p(n) / ε + 1))` over every distribution. -/
theorem unifCertConceptClass_large_samples_learner {t p ℓ : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L)
    {Tℓu Sℓu : ℕ → ℕ} {cℓ : ℕ}
    (hℓ_un : ComputableInO ℓ encUnary encUnary Tℓu Sℓu)
    (hℓ_time : ∀ n, Tℓu n ≤ cℓ * p n + cℓ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    ∃ (alg : CompPACLearner (unifDim E ℓ)) (c : ℕ),
      (∀ n, alg.samples n ≤ c * ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + c) ∧
      alg.RunsInTime (fun n =>
        (unifDim E ℓ n + 1) * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1)) ∧
      alg.LearnsPAC (unifCertConceptClass E V ℓ) ε δ := by
  classical
  obtain ⟨-, -, -, -, -, cp, -, -, hℓ_le, -, -⟩ := hV
  have hℓ_un' : ComputableInO ℓ encUnary encUnary Tℓu Tℓu := computableInO_space_le_time hℓ_un
  let alg : CompPACLearner (unifDim E ℓ) := unifLargeAlg E ℓ ε δ
  set K0 : ℕ := E.rateConst * (cp + 1) + 1
  set K : ℕ := K0 + ⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊
  have hsamp_le : ∀ n, alg.samples n ≤
      K * ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + K := by
    intro n
    dsimp only [alg, unifLargeAlg]
    have hK0_le : K0 ≤ K := Nat.le_add_right ..
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hℓ_cast : ((E.rateConst * ℓ n : ℕ) : ℝ) ≤ (K0 : ℝ) * ((p n : ℝ) + 1) := by
      have hnat : E.rateConst * ℓ n ≤ K0 * (p n + 1) := by
        have := hℓ_le n; dsimp only [K0]; nlinarith
      exact_mod_cast hnat
    have hK0_1 : (1 : ℝ) ≤ K0 := by
      dsimp only [K0]; exact_mod_cast (by omega : 1 ≤ E.rateConst * (cp + 1) + 1)
    have hnum : ((E.rateConst * ℓ n : ℕ) : ℝ) * Real.log 2 + Real.log δ⁻¹ ≤
        (K0 : ℝ) * (((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) + (K0 : ℝ) * |Real.log δ⁻¹| := by
      have habs : Real.log δ⁻¹ ≤ (K0 : ℝ) * Real.log δ⁻¹ + (K0 : ℝ) * |Real.log δ⁻¹| := by
        rcases le_or_gt 0 (Real.log δ⁻¹) with hpos | hneg
        · rw [abs_of_nonneg hpos]; nlinarith
        · rw [abs_of_neg hneg]; nlinarith
      nlinarith
    have hdiv : (((E.rateConst * ℓ n : ℕ) : ℝ) * Real.log 2 + Real.log δ⁻¹) / ε ≤
        (K0 : ℝ) * ((((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε) +
          (K0 : ℝ) * (|Real.log δ⁻¹| / ε) := by
      have hsum : (K0 : ℝ) * ((((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε) +
          (K0 : ℝ) * (|Real.log δ⁻¹| / ε) =
          ((K0 : ℝ) * (((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) +
            (K0 : ℝ) * |Real.log δ⁻¹|) / ε := by ring
      rw [hsum]; exact div_le_div_of_nonneg_right hnum hε0.le
    have hceil1 : ((((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε) ≤
        (⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hceil2 : (K0 : ℝ) * (|Real.log δ⁻¹| / ε) ≤
        (⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (((E.rateConst * ℓ n : ℕ) : ℝ) * Real.log 2 + Real.log δ⁻¹) / ε ≤
        ((K0 * ⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ +
          ⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊ : ℕ) : ℝ) := by
      push_cast at hdiv ⊢
      have := mul_le_mul_of_nonneg_left hceil1 (Nat.cast_nonneg K0)
      linarith
    have hnat := Nat.ceil_le.mpr hle
    have hK_le : K0 * ⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ +
        ⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊ ≤
        K * ⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + K := by
      have h1 := Nat.mul_le_mul_right ⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ hK0_le
      have h2 : ⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊ ≤ K := Nat.le_add_left ..
      omega
    exact hnat.trans hK_le
  -- Linear `MultiTapeTM` runtime bound
  have hRuns : alg.RunsInTime (fun n =>
      (unifDim E ℓ n + 1) * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1)) := by
    have hcoins_inO : ComputableInO alg.coins encUnary encUnary (fun n => (encUnary n).length)
        (fun n => (encUnary n).length) :=
      ComputableInO.const (encIn := encUnary) (encMid := encUnary) 0
    have hkIdx_inO : ComputableInO (idxBits E ℓ) encUnary encUnary
        (fun n => Tℓu n + ℓ n + E.rateConst * ℓ n) (fun n => Tℓu n + ℓ n + E.rateConst * ℓ n) := by
      have hR := (computableInO_const_mul_unary E.rateConst).comp hℓ_un'
      have hRnat := ComputableInO.unaryToNat.comp hR
      have hk := (ComputableInO.lengthUnary.comp_linear
        (ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits) fun _ => rfl)).comp
        hRnat
      refine (hk.mono 4 (fun n => ?_) (fun n => ?_)).of_enc_eq fun n => by
        simp only [Function.comp_apply, idxBits_eq_length_encNat]
      all_goals
        have h1 : (encNat (E.rateConst * ℓ n)).length ≤ E.rateConst * ℓ n := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
        simp only [Function.comp_apply]; omega
    let T_lrn (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ :=
      (encLearnIn inp).length + Tℓu inp.1.1 + ℓ inp.1.1 + E.rateConst * ℓ inp.1.1 +
        inp.1.2.length * (idxBits E ℓ inp.1.1 + 1)
    have hlearn_inO : ComputableInO alg.learn encLearnIn encBits T_lrn T_lrn := by
      have hn := (ComputableInO.fst encUnary encSample).comp_linear
        (ComputableInO.fst (encPair encUnary encSample) encBits)
      have hS := (ComputableInO.snd encUnary encSample).comp_linear
        (ComputableInO.fst (encPair encUnary encSample) encBits)
      have hk := hkIdx_inO.comp hn
      have htr := computableInO_truncSample.comp (hk.prod hS)
      have hpair := hk.prod htr
      have hraw := (ComputableInO.of_eq (f := encPair encUnary (encList encBits))
        (encIn := encPair encUnary (encList encBits)) (encMid := encBits) fun _ => rfl).comp_linear
        hpair
      refine hraw.mono 8 (fun inp => ?_) (fun inp => ?_)
      all_goals
        have hk_le : idxBits E ℓ inp.1.1 ≤ E.rateConst * ℓ inp.1.1 :=
          Nat.size_le.mpr Nat.lt_two_pow_self
        have hS_le : (encSample inp.1.2).length ≤ (encLearnIn inp).length := by
          rw [length_encLearnIn]; omega
        simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
          T_lrn]
        omega
    have hmem_lin : ComputableInO (fun p : List Bool × List (List Bool) => decide (p.1 ∈ p.2))
        (encPair encBits (encList encBits)) encBool
        (fun p => (encPair encBits (encList encBits) p).length)
        (fun p => (encPair encBits (encList encBits) p).length) := by
      refine ((computableInO_memList encBits).mono 2
        (fun _ => by omega)
        (fun p => by simp only [length_encPair]; omega)).of_enc_eq fun p => ?_
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    have heval_inO : ComputableInO alg.evalHyp encEvalIn encBool
        (fun inp => (encEvalIn inp).length) (fun inp => (encEvalIn inp).length) := by
      have hx := ComputableInO.snd (encPair encUnary encBits) encBits
      have hh := (ComputableInO.snd encUnary encBits).comp_linear
        (ComputableInO.fst (encPair encUnary encBits) encBits)
      have huf := ComputableInO.unframe' hh
      have hk := ComputableInO.lengthUnary.comp_linear huf
      have htake := ComputableInDegree.bitsTake.inO_one.comp_linear (hx.prod hk)
      have hkey := ComputableInO.bitsAppend' htake
        (ComputableInO.const (encIn := encEvalIn) (encMid := encBits) [true])
      have hut := computableInO_unframeTail.comp_linear hh
      have hfr := computableInDegree_frames.inO_one.comp_linear hut
      exact (hmem_lin.comp_linear (hkey.prod hfr)).mono 8
        (fun inp => by
          have h1 : (unframe inp.1.2).length ≤ inp.1.2.length := length_unframe_le inp.1.2
          have h2 : (unframeTail inp.1.2).length ≤ inp.1.2.length := length_unframeTail_le inp.1.2
          simp only [Function.comp_apply, length_encPair, encBits_apply] at *
          omega)
        (fun inp => by
          have h1 : (unframe inp.1.2).length ≤ inp.1.2.length := length_unframe_le inp.1.2
          have h2 : (unframeTail inp.1.2).length ≤ inp.1.2.length := length_unframeTail_le inp.1.2
          simp only [Function.comp_apply, length_encPair, encBits_apply] at *
          omega)
    have hM_ge_p : ∃ C0 : ℕ, 1 ≤ C0 ∧
        ∀ n, p n ≤ C0 * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1) + C0 := by
      set C0 : ℕ := ⌈2 * ε + 2 * |Real.log δ⁻¹| / Real.log 2⌉₊ + 4
      refine ⟨C0, by omega, fun n => ?_⟩
      have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
        have h1 : (1 : ℝ) / 2 < Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0); linarith
        have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
          rw [Real.exp_neg] at h1
          have h3 := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)).mp h1
          have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
          linarith
        exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
      have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
      have hceil : ((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε ≤
          (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hε0] at hceil
      have h1 : (p n : ℝ) * Real.log 2 ≤
          ε * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ : ℝ) + |Real.log δ⁻¹| := by
        have : -Real.log δ⁻¹ ≤ |Real.log δ⁻¹| := neg_le_abs _
        nlinarith
      have h2 : (p n : ℝ) ≤ (2 * ε) * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ : ℝ) +
          |Real.log δ⁻¹| / Real.log 2 := by
        have hdiv := div_le_div_of_nonneg_right h1 hlog2_pos.le
        rw [mul_div_cancel_right₀ _ hlog2_pos.ne', add_div] at hdiv
        have hε_le : ε / Real.log 2 ≤ 2 * ε := by rw [div_le_iff₀ hlog2_pos]; nlinarith
        have hmul := mul_le_mul_of_nonneg_right hε_le
          (Nat.cast_nonneg ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊)
        rw [mul_div_right_comm] at hdiv
        linarith
      have hC0_ge : 2 * ε + 2 * |Real.log δ⁻¹| / Real.log 2 ≤ (C0 : ℝ) := by
        have hle := Nat.le_ceil (2 * ε + 2 * |Real.log δ⁻¹| / Real.log 2)
        dsimp only [C0]; push_cast; linarith
      have hC0_eps : 2 * ε ≤ (C0 : ℝ) := by
        have : 0 ≤ 2 * |Real.log δ⁻¹| / Real.log 2 := by positivity
        linarith
      have hC0_log : |Real.log δ⁻¹| / Real.log 2 ≤ (C0 : ℝ) := by
        have hpos : 0 ≤ |Real.log δ⁻¹| / Real.log 2 := by positivity
        have h2 : 2 * |Real.log δ⁻¹| / Real.log 2 = 2 * (|Real.log δ⁻¹| / Real.log 2) :=
          mul_div_assoc ..
        linarith
      have hnat_real : (p n : ℝ) ≤
          ((C0 * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1) + C0 : ℕ) : ℝ) := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_right hC0_eps
          (Nat.cast_nonneg ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊)
        nlinarith
      exact_mod_cast hnat_real
    obtain ⟨C0, hC0_pos, hC0⟩ := hM_ge_p
    set A := cℓ + (E.rateConst + 1) * (cp + 1) + 4
    have hA_pos : 1 ≤ A := by dsimp only [A]; omega
    set X := (K + 1) * A * C0
    set CB := 64 * X + 64
    have hCB_def : CB = 64 * X + 64 := rfl
    have hCB_pos : 64 ≤ CB := Nat.le_add_left 64 _
    have hK1_X : K + 1 ≤ X :=
      (Nat.le_mul_of_pos_right (K + 1) hA_pos).trans (Nat.le_mul_of_pos_right _ hC0_pos)
    have hAC0_X : A * C0 ≤ X := by
      have h1 := Nat.le_mul_of_pos_left (A * C0) (Nat.succ_pos K)
      have heq : (K + 1) * (A * C0) = X := by dsimp only [X]; ring
      exact h1.trans_eq heq
    refine ⟨CB, _, _, _, _, _, _, hcoins_inO, hlearn_inO, heval_inO, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      have hs := hsamp_le n
      have hK_CB : 2 * K ≤ CB := by linarith only [hK1_X, hCB_def]
      set M_n := ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊
      have h1 : M_n ≤ (unifDim E ℓ n + 1) * (M_n + 1) :=
        (Nat.le_succ M_n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hmul := Nat.mul_le_mul (by omega : K ≤ CB) h1
      linarith only [hs, hmul, hK_CB]
    · intro _; exact Nat.zero_le _
    · intro n
      simp only [encUnary_apply, List.length_replicate]
      have hn : n ≤ (unifDim E ℓ n + 1) * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1) :=
        ((Nat.le_add_right n _).trans (Nat.le_succ _)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have hCB1 : 1 ≤ CB := by omega
      exact ⟨(Nat.le_mul_of_pos_left _ hCB1).trans ((Nat.mul_le_mul_left CB hn).trans
        (Nat.le_add_right ..)),
        (Nat.le_mul_of_pos_left _ hCB1).trans ((Nat.mul_le_mul_left CB hn).trans
        (Nat.le_add_right ..))⟩
    · intro n S r hS hdimS hr
      set M_n := ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊
      set Target := (unifDim E ℓ n + 1) * (M_n + 1)
      have hs := hsamp_le n
      have hS_enc : (encSample S).length ≤ S.length * (4 * unifDim E ℓ n + 5) := by
        refine (length_encList_le encExample S (b := 2 * unifDim E ℓ n + 2) fun e he => ?_).trans ?_
        · have := hdimS e he
          rw [length_encExample]; omega
        · have h45 : 2 * (2 * unifDim E ℓ n + 2) + 1 = 4 * unifDim E ℓ n + 5 := by omega
          rw [h45]
      have hS_tar : (encSample S).length ≤ 10 * (K + 1) * Target := by
        have h1 : S.length ≤ (K + 1) * (M_n + 1) := by rw [hS]; nlinarith only [hs]
        have h2 : 4 * unifDim E ℓ n + 5 ≤ 5 * (unifDim E ℓ n + 1) := by omega
        calc (encSample S).length ≤ ((K + 1) * (M_n + 1)) * (5 * (unifDim E ℓ n + 1)) :=
              hS_enc.trans (Nat.mul_le_mul h1 h2)
          _ = 5 * (K + 1) * Target := by dsimp only [Target]; ring
          _ ≤ 10 * (K + 1) * Target :=
              Nat.mul_le_mul_right Target (Nat.mul_le_mul_right (K + 1) (by decide : 5 ≤ 10))
      have hLin : (encLearnIn ((n, S), r)).length ≤ 24 * (K + 1) * Target + 8 := by
        simp only [length_encLearnIn, hr, alg, unifLargeAlg]
        have hn : n ≤ Target :=
          ((Nat.le_add_right n _).trans (Nat.le_succ _)).trans
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
        have hT_K : Target ≤ (K + 1) * Target := Nat.le_mul_of_pos_left Target hK1
        linarith only [hS_tar, hn, hT_K]
      have hp_tar : p n ≤ C0 * Target + C0 := by
        have h1 := hC0 n
        have h2 : M_n + 1 ≤ Target := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h3 := Nat.mul_le_mul_left C0 h2
        linarith only [h1, h3]
      have hTℓ_tar : Tℓu n + ℓ n + E.rateConst * ℓ n ≤ A * (C0 * Target + C0 + 1) := by
        have h1 := hℓ_time n; have h2 := hℓ_le n
        have h3 : Tℓu n + ℓ n + E.rateConst * ℓ n ≤
            (cℓ + (E.rateConst + 1) * (cp + 1)) * (p n + 1) := by nlinarith only [h1, h2]
        exact h3.trans (Nat.mul_le_mul (by dsimp only [A]; omega) (by omega))
      have hSk : S.length * (idxBits E ℓ n + 1) ≤ (K + 1) * Target := by
        have h1 : S.length ≤ (K + 1) * (M_n + 1) := by rw [hS]; nlinarith only [hs]
        have h2 : idxBits E ℓ n + 1 ≤ unifDim E ℓ n + 1 := by rw [unifDim_eq_add]; omega
        calc S.length * (idxBits E ℓ n + 1) ≤ ((K + 1) * (M_n + 1)) * (unifDim E ℓ n + 1) :=
              Nat.mul_le_mul h1 h2
          _ = (K + 1) * Target := by dsimp only [Target]; ring
      have hTlrn_bd : T_lrn ((n, S), r) ≤ CB * Target + CB := by
        dsimp only [T_lrn]
        have h1 : 25 * (K + 1) + A * C0 ≤ CB := by linarith only [hK1_X, hAC0_X, hCB_def]
        have h2 : A * (C0 + 1) + 8 ≤ CB := by
          have hc : A * (C0 + 1) ≤ 2 * (A * C0) := by
            have := Nat.mul_le_mul_left A (by omega : C0 + 1 ≤ 2 * C0)
            linarith only [this]
          linarith only [hc, hAC0_X, hCB_def]
        have hdist : A * (C0 * Target + C0 + 1) = (A * C0) * Target + A * (C0 + 1) := by ring
        have hmul1 := Nat.mul_le_mul_right Target h1
        have heq1 : (25 * (K + 1) + A * C0) * Target =
            25 * (K + 1) * Target + (A * C0) * Target := by ring
        linarith only [hLin, hTℓ_tar, hSk, hdist, hmul1, heq1, h2]
      have hOut_len : (alg.learn ((n, S), r)).length ≤ CB * Target + CB := by
        simp only [alg, unifLargeAlg, length_encPair, encUnary_apply, List.length_replicate,
          truncSample]
        have htr_le : (encList encBits (S.map fun e => e.1.take (idxBits E ℓ n) ++ [e.2])).length ≤
            S.length * (2 * (idxBits E ℓ n + 1) + 1) := by
          refine (length_encList_le encBits _ (b := idxBits E ℓ n + 1) fun w hw => ?_).trans ?_
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
            simp only [encBits_apply, List.length_append, List.length_singleton]
            have := List.length_take_le (idxBits E ℓ n) e.1; omega
          · rw [List.length_map]
        have hk_tar : idxBits E ℓ n ≤ Target :=
          ((Nat.le_add_left ..).trans (Nat.le_succ _)).trans
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hS_tar2 : S.length ≤ (K + 1) * Target := by
          have h1 : S.length ≤ (K + 1) * (M_n + 1) := by rw [hS]; nlinarith only [hs]
          exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
        have htr_tar : (encList encBits (S.map fun e => e.1.take (idxBits E ℓ n) ++ [e.2])).length ≤
            3 * (K + 1) * Target := by
          have heq : S.length * (2 * (idxBits E ℓ n + 1) + 1) =
              2 * (S.length * (idxBits E ℓ n + 1)) + S.length := by ring
          linarith only [htr_le, heq, hSk, hS_tar2]
        have hCB_big : 4 * (K + 1) + 2 ≤ CB := by linarith only [hK1_X, hCB_def]
        have hmul_c := Nat.mul_le_mul_right Target hCB_big
        have heq_c : (4 * (K + 1) + 2) * Target = 4 * (K + 1) * Target + 2 * Target := by ring
        linarith only [htr_tar, hk_tar, hmul_c, heq_c, hCB_pos]
      exact ⟨hTlrn_bd, hTlrn_bd, hOut_len⟩
    · intro n S r x hS hdimS hr hx
      set M_n := ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊
      set Target := (unifDim E ℓ n + 1) * (M_n + 1)
      have hs := hsamp_le n
      have hSk : S.length * (idxBits E ℓ n + 1) ≤ (K + 1) * Target := by
        have h1 : S.length ≤ (K + 1) * (M_n + 1) := by rw [hS]; nlinarith only [hs]
        have h2 : idxBits E ℓ n + 1 ≤ unifDim E ℓ n + 1 := by rw [unifDim_eq_add]; omega
        calc S.length * (idxBits E ℓ n + 1) ≤ ((K + 1) * (M_n + 1)) * (unifDim E ℓ n + 1) :=
              Nat.mul_le_mul h1 h2
          _ = (K + 1) * Target := by dsimp only [Target]; ring
      have hhyp_le : (alg.learn ((n, S), r)).length ≤ 5 * (K + 1) * Target + 2 := by
        simp only [alg, unifLargeAlg, length_encPair, encUnary_apply, List.length_replicate,
          truncSample]
        have htr_le : (encList encBits (S.map fun e => e.1.take (idxBits E ℓ n) ++ [e.2])).length ≤
            S.length * (2 * (idxBits E ℓ n + 1) + 1) := by
          refine (length_encList_le encBits _ (b := idxBits E ℓ n + 1) fun w hw => ?_).trans ?_
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
            simp only [encBits_apply, List.length_append, List.length_singleton]
            have := List.length_take_le (idxBits E ℓ n) e.1; omega
          · rw [List.length_map]
        have hk_tar : idxBits E ℓ n ≤ Target :=
          ((Nat.le_add_left ..).trans (Nat.le_succ _)).trans
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hS_tar2 : S.length ≤ (K + 1) * Target := by
          have h1 : S.length ≤ (K + 1) * (M_n + 1) := by rw [hS]; nlinarith only [hs]
          exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
        have heq : S.length * (2 * (idxBits E ℓ n + 1) + 1) =
            2 * (S.length * (idxBits E ℓ n + 1)) + S.length := by ring
        have hK1_T : Target ≤ (K + 1) * Target := Nat.le_mul_of_pos_left Target (Nat.succ_pos K)
        linarith only [htr_le, heq, hSk, hS_tar2, hk_tar, hK1_T]
      have hEv : (encEvalIn ((n, alg.learn ((n, S), r)), x)).length ≤ CB * Target + CB := by
        rw [length_encEvalIn, hx]
        have hn : n ≤ Target :=
          ((Nat.le_add_right n _).trans (Nat.le_succ _)).trans
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hd : unifDim E ℓ n ≤ Target :=
          (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hCB_big : 10 * (K + 1) + 5 ≤ CB := by linarith only [hK1_X, hCB_def]
        have hmul_c := Nat.mul_le_mul_right Target hCB_big
        have heq_c : (10 * (K + 1) + 5) * Target = 10 * (K + 1) * Target + 5 * Target := by ring
        linarith only [hhyp_le, hn, hd, hmul_c, heq_c, hCB_pos]
      have hmono : Target ≤ (Target + 1) * (Nat.log 2 (Target + 1) + 1) :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have hEv' : (encEvalIn ((n, alg.learn ((n, S), r)), x)).length ≤
          CB * ((Target + 1) * (Nat.log 2 (Target + 1) + 1)) + CB :=
        hEv.trans (Nat.add_le_add_right (Nat.mul_le_mul_left CB hmono) CB)
      exact ⟨hEv', hEv'⟩
  exact ⟨alg, K, hsamp_le, hRuns, unifLargeLearner_learnsPAC E hε0 hδ0⟩

end Papers.arxiv_2507_13222
