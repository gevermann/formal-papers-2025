/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kord Eickmeyer, Georg Schindling, "Deciding
   Sparseness of Regular Languages of Finite Trees and Infinite Words", arXiv:2507.03465,
   https://arxiv.org/abs/2507.03465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.NA.Pair
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Cslib.Computability.Languages.RegularLanguage
public import Papers.arxiv_2507_03465.InfixComplete
public import Papers.arxiv_2507_03465.OmegaPrelims
import Mathlib.Data.Nat.Nth
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.Process.MarkovChain

/-!
# Sparseness and Positive Measure of Regular ω-Languages (Theorem 4.4)

This module completes Section 4 of Eickmeyer & Schindling (2025, `arXiv:2507.03465`):

* **DFA-induced Markov chains (`dfaMarkovKernel`, `dfaMarkovKernel_reaches_iff`,
  `hasLaw_dfa_run_markovChainLaw`, `main.tex:1209-1220`)**: feeding i.i.d. uniform letters into
  a finite DFA yields a finite-state Markov chain whose reachability relation coincides with DFA
  reachability.
* **Extended automaton `𝒜'` and counterexample cylinder (`exists_cylinder_ae_subset_hmul_omegaPow`,
  `main.tex:1154-1232`)**: if `U` is nonempty, `V` is regular, and `V∗` is infix complete, then
  there exists a finite prefix `x ∈ Σ*` such that `ℙ(x Σ^ω \ U V^ω) = 0`.
* **Theorem 4.4 (`thm_infwords`, `thm_infwords_counterexample_cylinder`,
  `cor_infwords_decidable_buchi`, `cor_infwords_decidable_union`, `main.tex:1126-1233`)**: a
  regular ω-language `L ⊆ Σ^ω` has `ℙ(L) > 0` if and only if `L` contains a rich ω-word,
  equivalently if and only if `L` covers some cylinder `x Σ^ω` almost surely; moreover,
  `ℙ(L) > 0` is decidable for finite Büchi automata and finite Staiger decompositions.
-/

public section

namespace Papers.arxiv_2507_03465

open Cslib Cslib.Automata Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Computability ENNReal

/-! ### Induced Markov Chain of a Deterministic Finite Automaton -/

/-- The Markov transition kernel induced by feeding i.i.d. uniform random letters from `α` into
a deterministic automaton `da` (`main.tex:1209-1216`). -/
noncomputable def dfaMarkovKernel {S α : Type*} [Fintype α] [Nonempty α] [Finite S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (da : DA S α) : Kernel S S :=
  Kernel.ofPMF fun s => (Cslib.Probability.PMF.uniformOfFintype α).map (da.tr s)

instance instIsMarkovKernelDfaMarkovKernel {S α : Type*} [Fintype α] [Nonempty α] [Finite S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (da : DA S α) :
    IsMarkovKernel (dfaMarkovKernel da) := by
  unfold dfaMarkovKernel
  infer_instance

theorem dfaMarkovKernel_apply_singleton {S α : Type*} [Fintype α] [Nonempty α] [Finite S]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (da : DA S α) (s t : S) :
    dfaMarkovKernel da s {t} =
      (Cslib.Probability.PMF.uniformOfFintype α).toMeasure { a : α | da.tr s a = t } := by
  rw [dfaMarkovKernel, Kernel.ofPMF_apply_singleton,
    ← PMF.toMeasure_apply_singleton _ t .of_discrete,
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete .of_discrete]
  rfl

private theorem ennreal_tsum_pos_iff {ι : Type*} {f : ι → ℝ≥0∞} :
    0 < ∑' i, f i ↔ ∃ i, 0 < f i := by
  rw [pos_iff_ne_zero, ne_eq, tsum_eq_zero_iff]
  push Not
  simp_rw [← pos_iff_ne_zero]

private theorem dfaMarkovKernel_apply_singleton_pos_iff {S α : Type*} [Fintype α] [Nonempty α]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S] (da : DA S α) (s t : S) :
    0 < dfaMarkovKernel da s {t} ↔ ∃ a : α, da.tr s a = t := by
  rw [dfaMarkovKernel, Kernel.ofPMF_apply_singleton, PMF.map_apply, ennreal_tsum_pos_iff]
  constructor
  · rintro ⟨a, ha⟩
    by_cases h : t = da.tr s a
    · exact ⟨a, h.symm⟩
    · simp [h] at ha
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    simp only [↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- Reachability in the DFA Markov chain equals reachability in the underlying DFA
(`main.tex:1216-1220`). -/
theorem dfaMarkovKernel_reaches_iff {S α : Type*} [Fintype α] [Nonempty α] [Finite S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (da : DA S α) (s₁ s₂ : S) :
    (dfaMarkovKernel da).Reaches s₁ s₂ ↔ DfaReach da s₁ s₂ := by
  classical
  have hpow : ∀ (n : ℕ) (x y : S),
      0 < ((dfaMarkovKernel da) ^ n) x {y} ↔ ∃ w : List α, w.length = n ∧ da.mtr x w = y := by
    intro n
    induction n with
    | zero =>
      intro x y
      rw [pow_zero]
      have hone : ((1 : Kernel S S) x) {y} = if y = x then 1 else 0 := by
        change (Kernel.id x) {y} = _
        rw [Kernel.id_apply, Measure.dirac_apply' _ .of_discrete]
        simp [Set.indicator, eq_comm]
      rw [hone]
      constructor
      · intro h
        by_cases hxy : y = x
        · exact ⟨[], rfl, hxy.symm⟩
        · simp [hxy] at h
      · rintro ⟨w, hlen, hw⟩
        have hnil : w = [] := List.length_eq_zero_iff.mp hlen
        subst hnil
        have hxy : y = x := hw.symm
        simp [hxy]
    | succ n ih =>
      intro x y
      rw [show n + 1 = 1 + n by omega, Kernel.pow_add_apply_singleton, ennreal_tsum_pos_iff]
      constructor
      · rintro ⟨z, hz⟩
        have h1 : 0 < dfaMarkovKernel da x {z} := by
          rw [pow_one] at hz
          exact pos_of_mul_pos_left hz bot_le
        have h2 : 0 < ((dfaMarkovKernel da) ^ n) z {y} := by
          rw [pow_one] at hz
          exact pos_of_mul_pos_right hz bot_le
        obtain ⟨a, ha⟩ := (dfaMarkovKernel_apply_singleton_pos_iff da x z).mp h1
        obtain ⟨w, hlen, hw⟩ := (ih z y).mp h2
        exact ⟨a :: w, by simp [hlen]; omega, by simpa [FLTS.mtr, ha] using hw⟩
      · rintro ⟨w, hlen, hw⟩
        cases w with
        | nil => simp at hlen; omega
        | cons a rest =>
          refine ⟨da.tr x a, ?_⟩
          rw [pow_one]
          have h1 : 0 < dfaMarkovKernel da x {da.tr x a} :=
            (dfaMarkovKernel_apply_singleton_pos_iff da x _).mpr ⟨a, rfl⟩
          have h2 : 0 < ((dfaMarkovKernel da) ^ n) (da.tr x a) {y} :=
            (ih _ y).mpr ⟨rest, by simp at hlen; omega, hw⟩
          exact ENNReal.mul_pos h1.ne' h2.ne'
  rw [Kernel.reaches_def, dfaReach_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨w, _, hw⟩ := (hpow n s₁ s₂).mp hn
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.length, (hpow w.length s₁ s₂).mpr ⟨w, rfl, hw⟩⟩

/-- Feeding an i.i.d. uniform Bernoulli ω-word into a finite DFA `da` produces a Markov chain
with law `markovChainLaw (Measure.dirac da.start) (dfaMarkovKernel da)` (`main.tex:1209-1215`). -/
theorem hasLaw_dfa_run_markovChainLaw {S α : Type*} [Fintype α] [Nonempty α] [Finite S]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (da : DA S α) :
    HasLaw (fun (ξ : ℕ → α) (t : ℕ) => da.run (ξ : ωSequence α) t)
      (markovChainLaw (Measure.dirac da.start) (dfaMarkovKernel da))
      (bernoulliWordMeasure α) := by
  have hmeas : ∀ t : ℕ, Measurable (fun ξ : ℕ → α => da.run (ξ : ωSequence α) t) := by
    intro t
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      have hEq : (fun ξ : ℕ → α => da.run (ξ : ωSequence α) (t + 1)) =
          (fun p : S × α => da.tr p.1 p.2) ∘
            (fun ξ : ℕ → α => (da.run (ξ : ωSequence α) t, ξ t)) := rfl
      rw [hEq]
      exact Measurable.of_discrete.comp (ih.prodMk (measurable_pi_apply t))
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (μ := bernoulliWordMeasure α) (ν := Measure.dirac da.start) (κ := dfaMarkovKernel da)
    (X := fun t ξ => da.run (ξ : ωSequence α) t) (fun t => (hmeas t).aemeasurable)]
  intro n w
  rw [prefixLaw_singleton_eq_measure (μ := bernoulliWordMeasure α)
    (X := fun t ξ => da.run (ξ : ωSequence α) t) (fun t => (hmeas t).aemeasurable)]
  by_cases h0 : w 0 = da.start
  · have hdirac : (Measure.dirac da.start) {w 0} = 1 := by
      simp [h0]
    rw [hdirac, one_mul]
    have hrect : { ξ : ℕ → α | ∀ i : Fin (n + 1), da.run (ξ : ωSequence α) i.1 = w i } =
        Set.pi (Finset.range n : Set ℕ)
          (fun i => if h : i < n then
            { a : α | da.tr (w ⟨i, by omega⟩) a = w ⟨i + 1, by omega⟩ } else Set.univ) := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro h i hi
        simp only [hi, ↓reduceDIte, Set.mem_ofPred_eq]
        have h1 := h ⟨i, by omega⟩
        have h2 := h ⟨i + 1, by omega⟩
        rw [← h1, ← h2]
        rfl
      · intro h ⟨i, hi⟩
        induction i with
        | zero => exact h0.symm
        | succ i ih =>
          have hstep := h i (by omega)
          simp only [show i < n by omega, ↓reduceDIte, Set.mem_ofPred_eq] at hstep
          change da.tr (da.run (ξ : ωSequence α) i) (ξ i) = _
          rw [ih (by omega)]
          exact hstep
    rw [hrect, bernoulliWordMeasure_pi, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [i.isLt, ↓reduceDIte]
    exact (dfaMarkovKernel_apply_singleton da (w i.castSucc) (w i.succ)).symm
  · have hemp : { ξ : ℕ → α | ∀ i : Fin (n + 1), da.run (ξ : ωSequence α) i.1 = w i } = ∅ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact h0 (h 0).symm
    have hdirac : (Measure.dirac da.start) {w 0} = 0 := by
      simp [Measure.dirac_apply' _ .of_discrete, Ne.symm h0]
    rw [hemp, measure_empty, hdirac, zero_mul]

/-! ### Extended Automaton `𝒜'` and Positive-Measure Counterexample Cylinder -/

/-- The extended DFA `𝒜'` on `Q ⊕ Fin w.length` from the proof of Theorem 4.4
(`main.tex:1170-1190`), where `Sum.inr i` represents `q'_{i+1}` for `0 ≤ i < ℓ` and
`Sum.inr ⟨ℓ - 1, _⟩` is `q'_ℓ`. -/
private noncomputable def extDFA {Q α : Type*} (da : DA.FinAcc Q α)
    (qTilde : Q) (w : List α) (hw : 0 < w.length) : DA (Q ⊕ Fin w.length) α where
  tr s a :=
    let _ := Classical.propDecidable
    match s with
    | Sum.inl q =>
      if q = qTilde ∧ a = w[0]'hw then Sum.inr ⟨0, hw⟩
      else Sum.inl (da.tr q a)
    | Sum.inr i =>
      if h : i.1 + 1 < w.length then
        if a = w[i.1 + 1]'h then Sum.inr ⟨i.1 + 1, h⟩
        else Sum.inl (da.mtr qTilde (w.take (i.1 + 1) ++ [a]))
      else
        Sum.inl (da.tr (da.mtr da.start w) a)
  start := Sum.inl da.start

private theorem extDFA_tr_qLast {Q α : Type*} (da : DA.FinAcc Q α)
    (qTilde : Q) (w : List α) (hw : 0 < w.length) (a : α) :
    (extDFA da qTilde w hw).tr (Sum.inr ⟨w.length - 1, by omega⟩) a =
      Sum.inl (da.tr (da.mtr da.start w) a) := by
  have hnot : ¬ (w.length - 1 + 1 < w.length) := by omega
  simp [extDFA, hnot]

/-- Projection from `Q ⊕ Fin w.length` back to `Q` tracking `da` between visits to `q'_ℓ`. -/
private def extProj {Q α : Type*} (da : DA.FinAcc Q α) (qTilde : Q) (w : List α) :
    Q ⊕ Fin w.length → Q
  | Sum.inl q => q
  | Sum.inr i => da.mtr qTilde (w.take (i.1 + 1))

private theorem extDFA_proj_step {Q α : Type*} (da : DA.FinAcc Q α)
    (qTilde : Q) (w : List α) (hw : 0 < w.length)
    (s : Q ⊕ Fin w.length) (a : α)
    (hs : s ≠ Sum.inr ⟨w.length - 1, by omega⟩)
    (hnext : (extDFA da qTilde w hw).tr s a ≠ Sum.inr ⟨w.length - 1, by omega⟩) :
    extProj da qTilde w ((extDFA da qTilde w hw).tr s a) = da.tr (extProj da qTilde w s) a := by
  classical
  cases s with
  | inl q =>
    simp only [extDFA] at hnext ⊢
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [extProj]
      have htake1 : w.take 1 = [w[0]'hw] := by
        cases w with
        | nil => simp at hw
        | cons b bs => rfl
      rw [htake1]
      rfl
    · rfl
  | inr i =>
    have hi_lt : i.1 + 1 < w.length := by
      have : i.1 ≠ w.length - 1 := fun h => hs (congrArg Sum.inr (Fin.ext h))
      omega
    simp only [extDFA, hi_lt, ↓reduceDIte] at hnext ⊢
    split_ifs with ha
    · subst ha
      simp only [extProj]
      have htake : w.take (i.1 + 1 + 1) = w.take (i.1 + 1) ++ [w[i.1 + 1]'hi_lt] :=
        List.take_add_one (l := w) (i := i.1 + 1) ▸ by
          simp [List.getElem?_eq_getElem hi_lt]
      rw [htake, FLTS.mtr_concat_eq]
    · simp only [extProj, FLTS.mtr_concat_eq]

private theorem extDFA_visit_qLast_backtrack {Q α : Type*} (da : DA.FinAcc Q α)
    (qTilde : Q) (w : List α) (hw : 0 < w.length) (ξ : ωSequence α)
    {k : ℕ} (hk : (extDFA da qTilde w hw).run ξ k = Sum.inr ⟨w.length - 1, by omega⟩) :
    w.length ≤ k ∧
    (extDFA da qTilde w hw).run ξ (k - w.length) = Sum.inl qTilde ∧
    (∀ j : Fin w.length,
      (extDFA da qTilde w hw).run ξ (k - w.length + 1 + j.1) = Sum.inr j ∧
      ξ (k - w.length + j.1) = w[j]) := by
  classical
  have hstep_inr : ∀ (t : ℕ) (j : Fin w.length),
      (extDFA da qTilde w hw).run ξ t = Sum.inr j →
      0 < t ∧
      (if hj : j.1 = 0 then
        (extDFA da qTilde w hw).run ξ (t - 1) = Sum.inl qTilde ∧ ξ (t - 1) = w[0]'hw
       else
        (extDFA da qTilde w hw).run ξ (t - 1) = Sum.inr ⟨j.1 - 1, by omega⟩ ∧
        ξ (t - 1) = w[j]) := by
    intro t j ht
    cases t with
    | zero =>
      simp [DA.run_zero, extDFA] at ht
    | succ t =>
      refine ⟨Nat.succ_pos t, ?_⟩
      rw [DA.run_succ] at ht
      cases hp : (extDFA da qTilde w hw).run ξ t with
      | inl q =>
        rw [hp] at ht
        simp only [extDFA] at ht
        by_cases hcond : q = qTilde ∧ ξ t = w[0]'hw
        · simp only [hcond] at ht
          have hj0 : j.1 = 0 := (congrArg Fin.val (Sum.inr.inj ht)).symm
          simp only [hj0, ↓reduceDIte, Nat.add_sub_cancel, hp, hcond.1, hcond.2, and_self]
        · simp only [hcond, ↓reduceIte, reduceCtorEq] at ht
      | inr i =>
        rw [hp] at ht
        simp only [extDFA] at ht
        by_cases hilt : i.1 + 1 < w.length
        · simp only [hilt, ↓reduceDIte] at ht
          by_cases ha : ξ t = w[i.1 + 1]'hilt
          · simp only [ha, ↓reduceIte] at ht
            have hij : i.1 + 1 = j.1 := congrArg Fin.val (Sum.inr.inj ht)
            have hjne : ¬ j.1 = 0 := by omega
            simp only [hjne, ↓reduceDIte, Nat.add_sub_cancel, hp]
            refine ⟨congrArg Sum.inr (Fin.ext (by change i.1 = j.1 - 1; omega)), ?_⟩
            simpa [hij] using ha
          · simp only [ha, ↓reduceIte, reduceCtorEq] at ht
        · simp only [hilt, ↓reduceDIte, reduceCtorEq] at ht
  have hback : ∀ (d : ℕ) (hd : d < w.length) (t : ℕ),
      (extDFA da qTilde w hw).run ξ t = Sum.inr ⟨d, hd⟩ →
      d + 1 ≤ t ∧
      (extDFA da qTilde w hw).run ξ (t - (d + 1)) = Sum.inl qTilde ∧
      (∀ r : ℕ, (hr : r ≤ d) →
        (extDFA da qTilde w hw).run ξ (t - (d + 1) + 1 + r) = Sum.inr ⟨r, by omega⟩ ∧
        ξ (t - (d + 1) + r) = w[r]'(by omega)) := by
    intro d
    induction d with
    | zero =>
      intro hd t ht
      obtain ⟨htpos, h0⟩ := hstep_inr t ⟨0, hd⟩ ht
      simp only [↓reduceDIte] at h0
      refine ⟨htpos, h0.1, fun r hr => ?_⟩
      have hr0 : r = 0 := by omega
      subst hr0
      refine ⟨?_, by simpa using h0.2⟩
      have hidx : t - 1 + 1 + 0 = t := by omega
      rw [hidx]
      exact ht
    | succ d ih =>
      intro hd t ht
      obtain ⟨htpos, h1⟩ := hstep_inr t ⟨d + 1, hd⟩ ht
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at h1
      obtain ⟨hprev_le, hprev_start, hprev_all⟩ := ih (by omega) (t - 1) h1.1
      have heq_sub : t - 1 - (d + 1) = t - (d + 2) := by omega
      refine ⟨by omega, by rwa [← heq_sub], fun r hr => ?_⟩
      by_cases hrd : r ≤ d
      · simpa [heq_sub] using hprev_all r hrd
      · have hr_eq : r = d + 1 := by omega
        subst hr_eq
        refine ⟨?_, ?_⟩
        · have hidx : t - (d + 2) + 1 + (d + 1) = t := by omega
          rw [hidx]
          exact ht
        · have hidx : t - (d + 2) + (d + 1) = t - 1 := by omega
          rw [hidx]
          exact h1.2
  obtain ⟨hle, hstart, hall⟩ := hback (w.length - 1) (by omega) k hk
  have hsub : w.length - 1 + 1 = w.length := by omega
  rw [hsub] at hle hstart
  refine ⟨hle, hstart, fun j => ?_⟩
  have := hall j.1 (by omega)
  simpa [hsub] using this

private theorem extDFA_closed_class {Q α : Type*} [Nonempty α] (da : DA.FinAcc Q α)
    {qTilde : Q} (hC : IsClosedDfaClass da.toDA (dfaClass da.toDA qTilde))
    (w : List α) (hw : 0 < w.length) (hw_eq : da.mtr da.start w = qTilde) :
    let qLast : Q ⊕ Fin w.length := Sum.inr ⟨w.length - 1, by omega⟩
    let C' : Set (Q ⊕ Fin w.length) := (Sum.inl '' dfaClass da.toDA qTilde) ∪ Set.range Sum.inr
    dfaClass (extDFA da qTilde w hw) qLast = C' ∧
    IsClosedDfaClass (extDFA da qTilde w hw) C' := by
  classical
  intro qLast C'
  let da' := extDFA da qTilde w hw
  have hqTilde_C : qTilde ∈ dfaClass da.toDA qTilde :=
    mem_dfaClass_iff.mpr (dfaCommunicates_iff.mpr ⟨dfaReach_refl da.toDA qTilde,
      dfaReach_refl da.toDA qTilde⟩)
  have hclosed_C' : ∀ s ∈ C', ∀ a : α, da'.tr s a ∈ C' := by
    intro s hs a
    rcases hs with ⟨q, hqC, rfl⟩ | ⟨i, rfl⟩
    · simp only [da', extDFA]
      split_ifs
      · exact Or.inr ⟨⟨0, hw⟩, rfl⟩
      · exact Or.inl ⟨da.tr q a, (isClosedDfaClass_iff.mp hC).2 q hqC a, rfl⟩
    · simp only [da', extDFA]
      split_ifs with hlt ha
      · exact Or.inr ⟨⟨i.1 + 1, hlt⟩, rfl⟩
      · exact Or.inl ⟨da.mtr qTilde (w.take (i.1 + 1) ++ [a]),
          mem_of_isClosedDfaClass_of_reach hC hqTilde_C (dfaReach_iff.mpr ⟨_, rfl⟩), rfl⟩
      · rw [hw_eq]
        exact Or.inl ⟨da.tr qTilde a, (isClosedDfaClass_iff.mp hC).2 qTilde hqTilde_C a, rfl⟩
  have hreach_inr : ∀ j : Fin w.length,
      da'.mtr (Sum.inl qTilde) (w.take (j.1 + 1)) = Sum.inr j := by
    rintro ⟨j, hj⟩
    induction j with
    | zero =>
      have htake1 : w.take 1 = [w[0]'hw] := by
        cases w with
        | nil => simp at hw
        | cons b bs => rfl
      rw [htake1]
      simp [da', extDFA, FLTS.mtr]
    | succ j ih =>
      have htake : w.take (j + 1 + 1) = w.take (j + 1) ++ [w[j + 1]'hj] :=
        List.take_add_one (l := w) (i := j + 1) ▸ by
          simp [List.getElem?_eq_getElem hj]
      rw [htake, FLTS.mtr_concat_eq, ih (by omega)]
      simp [da', extDFA, hj]
  have hreach_qLast_from_inr : ∀ i : Fin w.length, DfaReach da' (Sum.inr i) qLast := by
    rintro ⟨i, hi⟩
    have hback : ∀ d : ℕ, (hd : i + d < w.length) →
        DfaReach da' (Sum.inr ⟨i, hi⟩) (Sum.inr ⟨i + d, hd⟩) := by
      intro d
      induction d with
      | zero => intro hd; exact dfaReach_refl da' _
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hlt : i + d + 1 < w.length := by omega
        have hstep : da'.tr (Sum.inr ⟨i + d, by omega⟩) (w[i + d + 1]'hlt) =
            Sum.inr ⟨i + (d + 1), hd⟩ := by
          simp only [da', extDFA, hlt, ↓reduceDIte, ↓reduceIte]
          exact congrArg Sum.inr (Fin.ext (by change i + d + 1 = i + (d + 1); omega))
        exact dfaReach_trans h1
          (dfaReach_iff.mpr ⟨[w[i + d + 1]'hlt], by simpa [FLTS.mtr] using hstep⟩)
    have hres := hback (w.length - 1 - i) (by omega)
    have hfin : (⟨i + (w.length - 1 - i), by omega⟩ : Fin w.length) = ⟨w.length - 1, by omega⟩ :=
      Fin.ext (by change i + (w.length - 1 - i) = w.length - 1; omega)
    rwa [hfin] at hres
  have hreach_qTilde_from_inl : ∀ q ∈ dfaClass da.toDA qTilde,
      DfaReach da' (Sum.inl q) (Sum.inl qTilde) := by
    intro q hqC
    obtain ⟨u, hu⟩ := dfaReach_iff.mp (dfaCommunicates_iff.mp (mem_dfaClass_iff.mp hqC)).2
    have hmin : ∀ (n : ℕ) (r : Q) (v : List α), v.length ≤ n → da.mtr r v = qTilde →
        DfaReach da' (Sum.inl r) (Sum.inl qTilde) := by
      intro n
      induction n with
      | zero =>
        intro r v hv hrv
        cases v with
        | nil => subst hrv; exact dfaReach_refl da' _
        | cons _ _ => simp at hv
      | succ n ih =>
        intro r v hv hrv
        by_cases hr : r = qTilde
        · subst hr; exact dfaReach_refl da' _
        · cases v with
          | nil => exact absurd hrv hr
          | cons a rest =>
            have hstep : da'.tr (Sum.inl r) a = Sum.inl (da.tr r a) := by
              simp [da', extDFA, hr]
            exact dfaReach_trans (dfaReach_iff.mpr ⟨[a], by simpa [FLTS.mtr] using hstep⟩)
              (ih (da.tr r a) rest (by simpa using hv) hrv)
    exact hmin u.length q u le_rfl hu
  have hqLast_to_qTilde : DfaReach da' qLast (Sum.inl qTilde) := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hstep : da'.tr qLast a₀ = Sum.inl (da.tr qTilde a₀) := by
      rw [extDFA_tr_qLast, hw_eq]
    exact dfaReach_trans (dfaReach_iff.mpr ⟨[a₀], by simpa [FLTS.mtr] using hstep⟩)
      (hreach_qTilde_from_inl _ ((isClosedDfaClass_iff.mp hC).2 qTilde hqTilde_C a₀))
  have hqLast_to_inl : ∀ q ∈ dfaClass da.toDA qTilde, DfaReach da' qLast (Sum.inl q) := by
    intro q hqC
    by_cases hqq : q = qTilde
    · subst hqq; exact hqLast_to_qTilde
    · obtain ⟨u, hu⟩ := dfaReach_iff.mp (dfaCommunicates_iff.mp (mem_dfaClass_iff.mp hqC)).1
      have hmin : ∀ (n : ℕ) (v : List α), v.length ≤ n → da.mtr qTilde v = q →
          DfaReach da' qLast (Sum.inl q) := by
        intro n
        induction n with
        | zero =>
          intro v hv hqv
          cases v with
          | nil => exact absurd hqv.symm hqq
          | cons _ _ => simp at hv
        | succ n ih =>
          intro v hv hqv
          cases v with
          | nil => exact absurd hqv.symm hqq
          | cons a rest =>
            have hwalk : ∀ (m : ℕ) (r : Q) (s : List α), s.length ≤ m → m ≤ n →
                r ≠ qTilde → da.mtr r s = q →
                DfaReach da' (Sum.inl r) (Sum.inl q) ∨
                  ∃ v' : List α, v'.length ≤ n ∧ da.mtr qTilde v' = q := by
              intro m
              induction m with
              | zero =>
                intro r s hs _ _ hrs
                cases s with
                | nil => subst hrs; exact Or.inl (dfaReach_refl da' _)
                | cons _ _ => simp at hs
              | succ m ihm =>
                intro r s hs hmn hr hrs
                cases s with
                | nil => subst hrs; exact Or.inl (dfaReach_refl da' _)
                | cons b rest' =>
                  by_cases hnext : da.tr r b = qTilde
                  · refine Or.inr ⟨rest', by simp at hs; omega, ?_⟩
                    simpa [FLTS.mtr, hnext] using hrs
                  · have hstep : da'.tr (Sum.inl r) b = Sum.inl (da.tr r b) := by
                      simp [da', extDFA, hr]
                    rcases ihm (da.tr r b) rest' (by simpa using hs) (by omega) hnext hrs with
                        hok | hsh
                    · exact Or.inl (dfaReach_trans
                        (dfaReach_iff.mpr ⟨[b], by simpa [FLTS.mtr] using hstep⟩) hok)
                    · exact Or.inr hsh
            by_cases h1 : da.tr qTilde a = qTilde
            · exact ih rest (by simpa using hv) (by simpa [FLTS.mtr, h1] using hqv)
            · rcases hwalk rest.length (da.tr qTilde a) rest le_rfl (by simpa using hv) h1 hqv with
                  hok | ⟨v', hle, hv'⟩
              · have hstep : da'.tr qLast a = Sum.inl (da.tr qTilde a) := by
                  rw [extDFA_tr_qLast, hw_eq]
                exact dfaReach_trans
                  (dfaReach_iff.mpr ⟨[a], by simpa [FLTS.mtr] using hstep⟩) hok
              · exact ih v' hle hv'
      exact hmin u.length u le_rfl hu
  have htake_w : w.take (w.length - 1 + 1) = w := by
    rw [show w.length - 1 + 1 = w.length by omega, List.take_length]
  have hEq : dfaClass da' qLast = C' := by
    ext s
    rw [mem_dfaClass_iff, dfaCommunicates_iff]
    constructor
    · intro hs
      have hqLast_C' : qLast ∈ C' := Or.inr ⟨⟨w.length - 1, by omega⟩, rfl⟩
      obtain ⟨v, hv⟩ := dfaReach_iff.mp hs.1
      have hreach_closed : ∀ (u : List α) (x : Q ⊕ Fin w.length), x ∈ C' → da'.mtr x u ∈ C' := by
        intro u
        induction u with
        | nil => intro x hx; exact hx
        | cons a rest ih => intro x hx; exact ih _ (hclosed_C' x hx a)
      rw [← hv]
      exact hreach_closed v qLast hqLast_C'
    · intro hs
      rcases hs with ⟨q, hqC, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨hqLast_to_inl q hqC, dfaReach_trans (hreach_qTilde_from_inl q hqC) ?_⟩
        refine dfaReach_iff.mpr ⟨w, ?_⟩
        have h := hreach_inr ⟨w.length - 1, by omega⟩
        simpa [htake_w] using h
      · exact ⟨dfaReach_trans hqLast_to_qTilde (dfaReach_iff.mpr ⟨w.take (i.1 + 1), hreach_inr i⟩),
          hreach_qLast_from_inr i⟩
  exact ⟨hEq, isClosedDfaClass_iff.mpr ⟨⟨qLast, hEq.symm⟩, hclosed_C'⟩⟩

/-- Every infinite word whose run in `𝒜'` visits `q'_ℓ` infinitely often lies in `L(𝒜)^ω`
(`main.tex:1192-1208`). -/
private theorem mem_omegaPow_of_infinite_visits_qLast {Q α : Type*} [Inhabited α]
    (da : DA.FinAcc Q α) {qTilde : Q} (hqAcc : qTilde ∈ da.accept)
    (w : List α) (hw : 0 < w.length) (ξ : ℕ → α)
    (hinf : { t : ℕ | (extDFA da qTilde w hw).run (ξ : ωSequence α) t =
      Sum.inr ⟨w.length - 1, by omega⟩ }.Infinite) :
    (ξ : ωSequence α) ∈ (Acceptor.language da)^ω := by
  let da' := extDFA da qTilde w hw
  let qLast : Q ⊕ Fin w.length := Sum.inr ⟨w.length - 1, by omega⟩
  let P : ℕ → Prop := fun t => da'.run (ξ : ωSequence α) t = qLast
  have hPinf : (Set.ofPred P).Infinite := hinf
  let k : ℕ → ℕ := Nat.nth P
  have hk_mem : ∀ m : ℕ, P (k m) := fun m => Nat.nth_mem_of_infinite hPinf m
  have hk_mono : StrictMono k := Nat.nth_strictMono hPinf
  have hk_none_before : ∀ t < k 0, ¬ P t := by
    intro t ht hPt
    have hleast := (Nat.isLeast_nth_of_infinite hPinf 0).2
      (show t ∈ _ from ⟨hPt, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    change k 0 ≤ t at hleast
    omega
  have hk_none_between : ∀ m t, k m < t → t < k (m + 1) → ¬ P t := by
    intro m t h1 h2 hPt
    have hleast := (Nat.isLeast_nth_of_infinite hPinf (m + 1)).2
      (show t ∈ _ from ⟨hPt, fun r hr => by
        have hrm : r ≤ m := by omega
        exact lt_of_le_of_lt (hk_mono.monotone hrm) h1⟩)
    change k (m + 1) ≤ t at hleast
    omega
  have htrack : ∀ (s₀ : Q) (t₀ : ℕ) (d : ℕ),
      extProj da qTilde w (da'.run (ξ : ωSequence α) t₀) = s₀ →
      (∀ t, t₀ ≤ t → t ≤ t₀ + d → ¬ P t) →
      extProj da qTilde w (da'.run (ξ : ωSequence α) (t₀ + d)) =
        da.mtr s₀ ((ξ : ωSequence α).extract t₀ (t₀ + d)) := by
    intro s₀ t₀ d
    induction d with
    | zero =>
      intro h0 _
      simpa [ωSequence.extract, ωSequence.take] using h0
    | succ d ih =>
      intro h0 havoid
      have hprev := ih h0 (fun t h1 h2 => havoid t h1 (by omega))
      have hstep_proj := extDFA_proj_step da qTilde w hw
        (da'.run (ξ : ωSequence α) (t₀ + d)) (ξ (t₀ + d))
        (havoid (t₀ + d) (by omega) (by omega))
        (havoid (t₀ + d + 1) (by omega) le_rfl)
      have hex_succ : (ξ : ωSequence α).extract t₀ (t₀ + d + 1) =
          (ξ : ωSequence α).extract t₀ (t₀ + d) ++ [ξ (t₀ + d)] := by
        have hcat := extract_append_extract (ξ : ωSequence α) (Nat.le_add_right t₀ d)
          (Nat.le_succ (t₀ + d))
        rw [← hcat]
        congr 1
        have h1 : t₀ + d + 1 - (t₀ + d) = 1 := by omega
        change ((ξ : ωSequence α).drop (t₀ + d)).take (t₀ + d + 1 - (t₀ + d)) = [ξ (t₀ + d)]
        rw [h1]
        simp [ωSequence.take, ωSequence.drop, ωSequence.head]
      rw [show t₀ + (d + 1) = t₀ + d + 1 by omega, DA.run_succ]
      change extProj da qTilde w (da'.tr (da'.run (ξ : ωSequence α) (t₀ + d)) (ξ (t₀ + d))) = _
      rw [hstep_proj, hprev, hex_succ, FLTS.mtr_concat_eq]
  have hback : ∀ m : ℕ, w.length ≤ k m ∧
      da'.run (ξ : ωSequence α) (k m - w.length) = Sum.inl qTilde ∧
      (ξ : ωSequence α).extract (k m - w.length) (k m) = w := by
    intro m
    obtain ⟨hle, hst, hall⟩ := extDFA_visit_qLast_backtrack da qTilde w hw
      (ξ : ωSequence α) (hk_mem m)
    refine ⟨hle, hst, ?_⟩
    have htake : ((ξ : ωSequence α).drop (k m - w.length)).take w.length = w :=
      (mem_cylinderOfPrefix_iff_take (x := w) (ξ := fun n => ξ (n + (k m - w.length)))).mp
        (mem_cylinderOfPrefix_iff.mpr fun j => by simpa [Nat.add_comm] using (hall j).2)
    have hsub : k m - (k m - w.length) = w.length := by omega
    change ((ξ : ωSequence α).drop (k m - w.length)).take (k m - (k m - w.length)) = w
    rwa [hsub]
  have hgap : ∀ m : ℕ, k m + 1 ≤ k (m + 1) - w.length := by
    intro m
    have hlt : k m < k (m + 1) := hk_mono (Nat.lt_succ_self m)
    obtain ⟨hle', _, hall'⟩ := extDFA_visit_qLast_backtrack da qTilde w hw
      (ξ : ωSequence α) (hk_mem (m + 1))
    have hnext_inl : ∃ q : Q, da'.run (ξ : ωSequence α) (k m + 1) = Sum.inl q := by
      rw [DA.run_succ, hk_mem m]
      exact ⟨da.tr (da.mtr da.start w) (ξ (k m)), extDFA_tr_qLast da qTilde w hw _⟩
    by_contra hlt_bad
    have hge : k (m + 1) - w.length + 1 ≤ k m + 1 := by omega
    let j : Fin w.length := ⟨k m + 1 - (k (m + 1) - w.length + 1), by omega⟩
    have hidx : k (m + 1) - w.length + 1 + j.1 = k m + 1 := by dsimp [j]; omega
    have hinr := (hall' j).1
    rw [hidx] at hinr
    obtain ⟨q, hq⟩ := hnext_inl
    rw [hq] at hinr
    simp at hinr
  have hfactor_mem : ∀ m : ℕ,
      (ξ : ωSequence α).extract (k m - w.length) (k (m + 1) - w.length) ∈ Acceptor.language da := by
    intro m
    obtain ⟨_, _, hex_w⟩ := hback m
    obtain ⟨_, hst2, _⟩ := hback (m + 1)
    have hgapm := hgap m
    have hsplit := extract_append_extract (ξ : ωSequence α) (Nat.sub_le (k m) w.length)
      (by omega : k m ≤ k (m + 1) - w.length)
    have hsplit2 := extract_append_extract (ξ : ωSequence α) (Nat.le_succ (k m)) hgapm
    have h1 : (ξ : ωSequence α).extract (k m) (k m + 1) = [ξ (k m)] := by
      change ((ξ : ωSequence α).drop (k m)).take (k m + 1 - k m) = [ξ (k m)]
      rw [Nat.add_sub_cancel_left]
      simp [ωSequence.take, ωSequence.drop, ωSequence.head]
    have hrun_succ : da'.run (ξ : ωSequence α) (k m + 1) =
        Sum.inl (da.tr (da.mtr da.start w) (ξ (k m))) := by
      rw [DA.run_succ, hk_mem m]
      exact extDFA_tr_qLast da qTilde w hw _
    have htr := htrack (da.tr (da.mtr da.start w) (ξ (k m))) (k m + 1)
      (k (m + 1) - w.length - (k m + 1))
      (by rw [hrun_succ]; rfl)
      (fun t h1t h2t => hk_none_between m t (by omega) (by omega))
    have hadd_eq : k m + 1 + (k (m + 1) - w.length - (k m + 1)) = k (m + 1) - w.length := by omega
    rw [hadd_eq, hst2] at htr
    rw [Acceptor.mem_language]
    change da.mtr da.start ((ξ : ωSequence α).extract (k m - w.length) (k (m + 1) - w.length)) ∈
      da.accept
    rw [← hsplit, hex_w, ← hsplit2, h1, FLTS.mtr_append_eq, FLTS.mtr_append_eq]
    change da.mtr (da.tr (da.mtr da.start w) (ξ (k m))) _ ∈ da.accept
    rw [← htr]
    exact hqAcc
  rw [ωLanguage.omegaPow_seq_prop]
  by_cases hk0 : k 0 = w.length
  · refine ⟨fun m => k m - w.length, ?_, by dsimp; omega, hfactor_mem⟩
    intro a b hab
    dsimp
    have hle_a := (hback a).1
    have hle_b := (hback b).1
    have hlt := hk_mono hab
    omega
  · have hk0_gt : w.length < k 0 := by have := (hback 0).1; omega
    have hfirst_mem : (ξ : ωSequence α).extract 0 (k 0 - w.length) ∈ Acceptor.language da := by
      have htr := htrack da.start 0 (k 0 - w.length) rfl
        (fun t _ h2t => hk_none_before t (by omega))
      rw [Nat.zero_add, (hback 0).2.1] at htr
      rw [Acceptor.mem_language]
      change da.mtr da.start ((ξ : ωSequence α).extract 0 (k 0 - w.length)) ∈ da.accept
      rw [← htr]
      exact hqAcc
    let f : ℕ → ℕ := fun m => match m with | 0 => 0 | m + 1 => k m - w.length
    refine ⟨f, ?_, rfl, ?_⟩
    · intro a b hab
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b =>
          dsimp [f]
          have h0b := hk_mono.monotone (Nat.zero_le b)
          omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          dsimp [f]
          have hlt := hk_mono (show a < b by omega)
          have hle_a := (hback a).1
          omega
    · intro m
      cases m with
      | zero => exact hfirst_mem
      | succ m => exact hfactor_mem m

/-- If `U` is nonempty, `V` is regular, and `V∗` is infix complete, then there exists a finite
prefix `x : List α` such that `U * V^ω` covers the cylinder `x · Σ^ω` almost surely
(`main.tex:1154-1232`). -/
theorem exists_cylinder_ae_subset_hmul_omegaPow {α : Type*} [Fintype α] [Inhabited α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {U V : Language α} (hU : ∃ u : List α, u ∈ U) (hV : V.IsRegular)
    (hinc : IsInfixComplete (V∗)) :
    ∃ x : List α,
      bernoulliWordMeasure α (cylinderOfPrefix x \ omegaLangEvent (U * V^ω)) = 0 := by
  obtain ⟨u, huU⟩ := hU
  have hVstar : (V∗).IsRegular := hV.kstar
  obtain ⟨Q, hfinQ, da₀, hda₀⟩ := Language.IsRegular.iff_dfa.mp hVstar
  let da := dfaReduce da₀
  have hda_lang : Acceptor.language da = V∗ := (language_dfaReduce da₀).trans hda₀
  have hda_reach : DfaAllReachable da.toDA := dfaAllReachable_dfaReduce da₀
  have hda_inc : IsInfixComplete (Acceptor.language da) := hda_lang.symm ▸ hinc
  obtain ⟨C, hC, qTilde, hqTildeC, hqTildeAcc⟩ := (lem_infixautomaton da hda_reach).1.mp hda_inc
  have hC_eq : C = dfaClass da.toDA qTilde := by
    obtain ⟨⟨q₀, rfl⟩, _⟩ := isClosedDfaClass_iff.mp hC
    ext r
    simp only [mem_dfaClass_iff, dfaCommunicates_iff] at hqTildeC ⊢
    exact ⟨fun hr => ⟨dfaReach_trans hqTildeC.2 hr.1, dfaReach_trans hr.2 hqTildeC.1⟩,
      fun hr => ⟨dfaReach_trans hqTildeC.1 hr.1, dfaReach_trans hr.2 hqTildeC.2⟩⟩
  rw [hC_eq] at hC
  let a₀ : α := default
  obtain ⟨w₀, hw₀⟩ := dfaReach_iff.mp (dfaAllReachable_iff.mp hda_reach qTilde)
  have hqTilde_C : qTilde ∈ dfaClass da.toDA qTilde :=
    mem_dfaClass_iff.mpr (dfaCommunicates_iff.mpr ⟨dfaReach_refl _ qTilde,
      dfaReach_refl _ qTilde⟩)
  obtain ⟨w₁, hw₁⟩ :=
    dfaReach_iff.mp (dfaCommunicates_iff.mp (mem_dfaClass_iff.mp
      ((isClosedDfaClass_iff.mp hC).2 qTilde hqTilde_C a₀))).2
  let w : List α := w₀ ++ (a₀ :: w₁)
  have hw_pos : 0 < w.length := by simp [w]
  have hw_eq : da.mtr da.start w = qTilde := by
    simp only [w, FLTS.mtr_append_eq]
    rw [hw₀]
    exact hw₁
  let da' := extDFA da qTilde w hw_pos
  let qLast : { q : Q // DfaReach da₀.toDA da₀.start q } ⊕ Fin w.length :=
    Sum.inr ⟨w.length - 1, by omega⟩
  let _ : MeasurableSpace ({ q : Q // DfaReach da₀.toDA da₀.start q } ⊕ Fin w.length) := ⊤
  have : DiscreteMeasurableSpace ({ q : Q // DfaReach da₀.toDA da₀.start q } ⊕ Fin w.length) :=
    ⟨fun _ => trivial⟩
  let κ := dfaMarkovKernel da'
  have hC'_dfa := extDFA_closed_class da hC w hw_pos hw_eq
  let C' : Set ({ q : Q // DfaReach da₀.toDA da₀.start q } ⊕ Fin w.length) :=
    (Sum.inl '' dfaClass da.toDA qTilde) ∪ Set.range Sum.inr
  have hclass_eq : κ.communicatingClass qLast = C' := by
    change κ.communicatingClass qLast = (Sum.inl '' dfaClass da.toDA qTilde) ∪ Set.range Sum.inr
    rw [← hC'_dfa.1]
    ext s
    rw [κ.mem_communicatingClass_iff, κ.communicates_def, dfaMarkovKernel_reaches_iff,
      dfaMarkovKernel_reaches_iff, mem_dfaClass_iff, dfaCommunicates_iff]
  have hclosed_κ : κ.IsClosedSet (κ.communicatingClass qLast) := by
    rw [κ.isClosedSet_iff_forall_reaches_mem, hclass_eq]
    intro x hx y hxy
    rw [dfaMarkovKernel_reaches_iff] at hxy
    exact mem_of_isClosedDfaClass_of_reach hC'_dfa.2 hx hxy
  have hentry : ∀ ζ : ℕ → α, ζ ∈ cylinderOfPrefix w →
      ∃ t : ℕ, da'.run (ζ : ωSequence α) t ∈ κ.communicatingClass qLast := by
    intro ζ hζ
    rw [hclass_eq]
    by_cases hhit : ∃ t ≤ w.length, da'.run (ζ : ωSequence α) t = qLast
    · obtain ⟨t, _, ht⟩ := hhit
      exact ⟨t, ht ▸ Or.inr ⟨⟨w.length - 1, by omega⟩, rfl⟩⟩
    · push Not at hhit
      refine ⟨w.length, ?_⟩
      have htrack : ∀ d ≤ w.length,
          extProj da qTilde w (da'.run (ζ : ωSequence α) d) =
            da.mtr da.start ((ζ : ωSequence α).take d) := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          have hstep := extDFA_proj_step da qTilde w hw_pos
            (da'.run (ζ : ωSequence α) d) (ζ d) (hhit d (by omega)) (hhit (d + 1) hd)
          have htake_succ : (ζ : ωSequence α).take (d + 1) =
              (ζ : ωSequence α).take d ++ [ζ d] := by
            have hcat := extract_append_extract (ζ : ωSequence α) (Nat.zero_le d) (Nat.le_succ d)
            have h0d : ∀ m, (ζ : ωSequence α).extract 0 m = (ζ : ωSequence α).take m := fun m => by
              simp [ωSequence.extract, ωSequence.drop]
            rw [h0d, h0d] at hcat
            rw [← hcat]
            congr 1
            change ((ζ : ωSequence α).drop d).take (d + 1 - d) = [ζ d]
            rw [Nat.add_sub_cancel_left]
            simp [ωSequence.take, ωSequence.drop, ωSequence.head]
          rw [DA.run_succ]
          change extProj da qTilde w (da'.tr (da'.run (ζ : ωSequence α) d) (ζ d)) = _
          rw [hstep, ih (by omega), htake_succ, FLTS.mtr_concat_eq]
      have hproj_end := htrack w.length le_rfl
      rw [mem_cylinderOfPrefix_iff_take.mp hζ, hw_eq] at hproj_end
      cases hrun : da'.run (ζ : ωSequence α) w.length with
      | inl q =>
        rw [hrun] at hproj_end
        change q = qTilde at hproj_end
        rw [hproj_end]
        exact Or.inl ⟨qTilde, hqTilde_C, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
  have hlaw := hasLaw_dfa_run_markovChainLaw (α := α) da'
  have hae_mc := cor_markovrecurr_ae κ (Measure.dirac da'.start) hclosed_κ
    (by rw [κ.mem_communicatingClass_iff]; exact Kernel.Communicates.refl qLast)
  have hnull_mc : markovChainLaw (Measure.dirac da'.start) κ
      { ω | ¬ ((∃ t, ω t ∈ κ.communicatingClass qLast) → {t | ω t = qLast}.Infinite) } = 0 :=
    ae_iff.mp hae_mc
  have hnull_w : bernoulliWordMeasure α (cylinderOfPrefix w \ omegaLangEvent (V^ω)) = 0 := by
    let runMap : (ℕ → α) → (ℕ → _) := fun ζ t => da'.run (ζ : ωSequence α) t
    have hrunMeas : Measurable runMap := by
      refine measurable_pi_iff.mpr fun t => ?_
      induction t with
      | zero => exact measurable_const
      | succ t ih =>
        have hEq : (fun ζ : ℕ → α => runMap ζ (t + 1)) =
            (fun p : _ × α => da'.tr p.1 p.2) ∘ (fun ζ => (runMap ζ t, ζ t)) := rfl
        rw [hEq]
        exact Measurable.of_discrete.comp (ih.prodMk (measurable_pi_apply t))
    let bad : Set (ℕ → _) :=
      { ω | ¬ ((∃ t, ω t ∈ κ.communicatingClass qLast) → {t | ω t = qLast}.Infinite) }
    have hbad_meas : MeasurableSet bad := by
      have hEq : bad = (⋃ t, (fun ω : ℕ → _ => ω t) ⁻¹' κ.communicatingClass qLast) ∩
          (⋃ N : ℕ, ⋂ t : ℕ, ⋂ (_ : N ≤ t), (fun ω : ℕ → _ => ω t) ⁻¹' ({qLast}ᶜ)) := by
        ext ω
        simp only [bad, Set.mem_ofPred_eq, not_imp, Set.mem_inter_iff, Set.mem_iUnion,
          Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [Set.not_infinite]
        constructor
        · rintro ⟨h1, hfin⟩
          obtain ⟨N, hN⟩ := hfin.bddAbove
          exact ⟨h1, N + 1, fun t ht htq => by have := hN htq; omega⟩
        · rintro ⟨h1, N, hN⟩
          refine ⟨h1, Set.Finite.subset (Set.finite_lt_nat N) fun t ht => ?_⟩
          change t < N
          by_contra hge
          exact hN t (by omega) ht
      rw [hEq]
      exact (MeasurableSet.iUnion fun t =>
          MeasurableSet.of_discrete.preimage (measurable_pi_apply t)).inter
        (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun t =>
          MeasurableSet.iInter fun _ => MeasurableSet.of_discrete.preimage (measurable_pi_apply t))
    have hsub : cylinderOfPrefix w \ omegaLangEvent (V^ω) ⊆ runMap ⁻¹' bad := by
      rintro ζ ⟨hζw, hζnot⟩ h
      apply hζnot
      have hinf := h (hentry ζ hζw)
      have hmem := mem_omegaPow_of_infinite_visits_qLast da hqTildeAcc w hw_pos ζ hinf
      rw [hda_lang, ωLanguage.kstar_omegaPow_eq_omegaPow] at hmem
      exact mem_omegaLangEvent.mpr hmem
    refine le_antisymm ?_ bot_le
    calc
      bernoulliWordMeasure α (cylinderOfPrefix w \ omegaLangEvent (V^ω))
        ≤ bernoulliWordMeasure α (runMap ⁻¹' bad) := measure_mono hsub
      _ = ((bernoulliWordMeasure α).map runMap) bad := (Measure.map_apply hrunMeas hbad_meas).symm
      _ = markovChainLaw (Measure.dirac da'.start) κ bad := by rw [hlaw.map_eq]
      _ = 0 := hnull_mc
  refine ⟨u ++ w, ?_⟩
  let sh : (ℕ → α) → (ℕ → α) := fun ξ n => ξ (n + u.length)
  have hsh_meas : Measurable sh :=
    measurable_pi_iff.mpr fun n => measurable_pi_apply (n + u.length)
  have hV_meas : MeasurableSet (omegaLangEvent (V^ω)) :=
    measurableSet_omegaLangEvent_of_isRegular (ωLanguage.IsRegular.omegaPow hV)
  have hsub_uw : cylinderOfPrefix (u ++ w) \ omegaLangEvent (U * V^ω) ⊆
      sh ⁻¹' (cylinderOfPrefix w \ omegaLangEvent (V^ω)) := by
    rintro ξ ⟨hξuw, hξnot⟩
    have hξu : (ξ : ωSequence α).take u.length = u := by
      apply (mem_cylinderOfPrefix_iff_take (x := u) (ξ := ξ)).mp
      refine mem_cylinderOfPrefix_iff.mpr fun i => ?_
      have h := mem_cylinderOfPrefix_iff.mp hξuw ⟨i.1, by simp; omega⟩
      simpa [List.getElem_append_left i.2] using h
    have hsh_w : sh ξ ∈ cylinderOfPrefix w := by
      refine mem_cylinderOfPrefix_iff.mpr fun i => ?_
      have h := mem_cylinderOfPrefix_iff.mp hξuw ⟨u.length + i.1, by simp⟩
      have hr : (u ++ w)[u.length + i.1]'(by simp) = w[i] := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      simpa [sh, Nat.add_comm, hr] using h
    refine ⟨hsh_w, fun hVmem => hξnot ?_⟩
    rw [mem_omegaLangEvent, ωLanguage.hmul_seq_prop]
    exact ⟨u.length, hξu.symm ▸ huU, mem_omegaLangEvent.mp hVmem⟩
  have hdiff_meas : MeasurableSet (cylinderOfPrefix w \ omegaLangEvent (V^ω)) :=
    (measurableSet_cylinderOfPrefix w).diff hV_meas
  refine le_antisymm ?_ bot_le
  calc
    bernoulliWordMeasure α (cylinderOfPrefix (u ++ w) \ omegaLangEvent (U * V^ω))
      ≤ bernoulliWordMeasure α (sh ⁻¹' (cylinderOfPrefix w \ omegaLangEvent (V^ω))) :=
        measure_mono hsub_uw
    _ = ((bernoulliWordMeasure α).map sh) (cylinderOfPrefix w \ omegaLangEvent (V^ω)) :=
        (Measure.map_apply hsh_meas hdiff_meas).symm
    _ = bernoulliWordMeasure α (cylinderOfPrefix w \ omegaLangEvent (V^ω)) := by
        rw [bernoulliWordMeasure_map_shift]
    _ = 0 := hnull_w

/-! ### Theorem 4.4 (`thm:infwords`): Main Characterization and Decidability -/

/-- **Theorem 4.4 (counterexample-cylinder characterization)** (`thm:infwords`,
`main.tex:1126-1233`): a regular ω-language `L ⊆ Σ^ω` has positive Bernoulli measure if and only
if there is a finite prefix `x ∈ Σ*` whose cylinder `x Σ^ω` is covered by `L` almost surely. -/
theorem thm_infwords_counterexample_cylinder {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {L : ωLanguage α} (hL : L.IsRegular) :
    0 < bernoulliWordMeasure α (omegaLangEvent L) ↔
      ∃ x : List α, bernoulliWordMeasure α (cylinderOfPrefix x \ omegaLangEvent L) = 0 := by
  let _ : Inhabited α := Classical.inhabited_of_nonempty ‹_›
  constructor
  · intro hpos
    obtain ⟨k, U, V, hreg, rfl⟩ := (thm_omegareg L).mp hL
    have hex_i : ∃ i : Fin k, 0 < bernoulliWordMeasure α (omegaLangEvent (U i * (V i)^ω)) := by
      by_contra hall
      push Not at hall
      have hzero : bernoulliWordMeasure α (omegaLangEvent (⨆ i, U i * (V i)^ω)) = 0 := by
        rw [omegaLangEvent_iSup]
        exact measure_iUnion_null fun i => le_antisymm (hall i) bot_le
      exact hpos.ne' hzero
    obtain ⟨i, hi_pos⟩ := hex_i
    have hrich_i : ∃ ξ : ωSequence α, ξ ∈ U i * (V i)^ω ∧ IsRich ξ := by
      by_contra hno
      push Not at hno
      have hsub : omegaLangEvent (U i * (V i)^ω) ⊆
          { ξ : ℕ → α | ¬ IsRich (ξ : ωSequence α) } :=
        fun ξ hξ => hno _ (mem_omegaLangEvent.mp hξ)
      have h0 : bernoulliWordMeasure α (omegaLangEvent (U i * (V i)^ω)) = 0 :=
        measure_mono_null hsub bernoulliWordMeasure_not_isRich
      exact hi_pos.ne' h0
    obtain ⟨ξ, hξUV, hξrich⟩ := hrich_i
    rw [ωLanguage.hmul_seq_prop] at hξUV
    obtain ⟨m, hmU, hmV⟩ := hξUV
    have hU_ne : ∃ u : List α, u ∈ U i := ⟨ξ.take m, hmU⟩
    have hinc_i : IsInfixComplete ((V i)∗) :=
      (exists_rich_omegaPow_iff_infixComplete_kstar (V i)).mp
        ⟨ξ.drop m, hmV, isRich_drop hξrich m⟩
    obtain ⟨x, hx⟩ := exists_cylinder_ae_subset_hmul_omegaPow hU_ne (hreg i).2 hinc_i
    refine ⟨x, measure_mono_null (Set.sdiff_subset_sdiff_right ?_) hx⟩
    intro ζ hζ
    rw [omegaLangEvent_iSup]
    exact Set.mem_iUnion.mpr ⟨i, hζ⟩
  · rintro ⟨x, hx⟩
    have hcyl_pos : 0 < bernoulliWordMeasure α (cylinderOfPrefix x) :=
      bernoulliWordMeasure_cylinderOfPrefix_pos x
    have hcov : cylinderOfPrefix x ⊆
        omegaLangEvent L ∪ (cylinderOfPrefix x \ omegaLangEvent L) := by
      intro ξ hξ
      by_cases h : ξ ∈ omegaLangEvent L
      · exact Or.inl h
      · exact Or.inr ⟨hξ, h⟩
    have hle : bernoulliWordMeasure α (cylinderOfPrefix x) ≤
        bernoulliWordMeasure α (omegaLangEvent L) := by
      calc
        bernoulliWordMeasure α (cylinderOfPrefix x)
          ≤ bernoulliWordMeasure α (omegaLangEvent L ∪ (cylinderOfPrefix x \ omegaLangEvent L)) :=
            measure_mono hcov
        _ ≤ bernoulliWordMeasure α (omegaLangEvent L) +
              bernoulliWordMeasure α (cylinderOfPrefix x \ omegaLangEvent L) :=
            measure_union_le _ _
        _ = bernoulliWordMeasure α (omegaLangEvent L) := by rw [hx, add_zero]
    exact lt_of_lt_of_le hcyl_pos hle

/-- **Theorem 4.4 (rich-word characterization)** (`thm:infwords`, `main.tex:1126-1131`): a regular
ω-language `L ⊆ Σ^ω` has `ℙ(L) > 0` if and only if `L` contains a rich ω-word. -/
theorem thm_infwords {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {L : ωLanguage α} (hL : L.IsRegular) :
    0 < bernoulliWordMeasure α (omegaLangEvent L) ↔
      ∃ ξ : ωSequence α, ξ ∈ L ∧ IsRich ξ := by
  let _ : Inhabited α := Classical.inhabited_of_nonempty ‹_›
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have h0 : bernoulliWordMeasure α (omegaLangEvent L) = 0 :=
      measure_mono_null (fun ξ hξ => hno _ (mem_omegaLangEvent.mp hξ))
        bernoulliWordMeasure_not_isRich
    exact hpos.ne' h0
  · rintro ⟨ξ, hξL, hξrich⟩
    obtain ⟨k, U, V, hreg, hEq⟩ := (thm_omegareg L).mp hL
    rw [hEq] at hξL ⊢
    simp only [ωLanguage.mem_iSup] at hξL
    obtain ⟨i, hi⟩ := hξL
    rw [ωLanguage.hmul_seq_prop] at hi
    obtain ⟨m, hmU, hmV⟩ := hi
    have hinc : IsInfixComplete ((V i)∗) :=
      (exists_rich_omegaPow_iff_infixComplete_kstar (V i)).mp
        ⟨ξ.drop m, hmV, isRich_drop hξrich m⟩
    obtain ⟨x, hx⟩ := exists_cylinder_ae_subset_hmul_omegaPow ⟨ξ.take m, hmU⟩ (hreg i).2 hinc
    refine (thm_infwords_counterexample_cylinder (hEq ▸ hL)).mpr ⟨x, ?_⟩
    refine measure_mono_null (Set.sdiff_subset_sdiff_right ?_) hx
    intro ζ hζ
    rw [omegaLangEvent_iSup]
    exact Set.mem_iUnion.mpr ⟨i, hζ⟩

/-- **Theorem 4.4 (decidability for finite Büchi automata)** (`thm:infwords`, `main.tex:1130`):
given a finite-state Büchi automaton `na` over a finite nonempty alphabet `α`, it is decidable
whether `ℙ(L(na)) > 0`. -/
def cor_infwords_decidable_buchi {Q α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype Q] [DecidableEq Q]
    (na : NA.Buchi Q α)
    [∀ q a q', Decidable (na.Tr q a q')]
    [DecidablePred (· ∈ na.start)] [DecidablePred (· ∈ na.accept)] :
    Decidable (0 < bernoulliWordMeasure α (omegaLangEvent (ωAcceptor.language na))) := by
  let pairNFA : Q → Q → NA.FinAcc Q α := fun s t =>
    { Tr := na.Tr, start := {s}, accept := {t} }
  have hiff : 0 < bernoulliWordMeasure α (omegaLangEvent (ωAcceptor.language na)) ↔
      ∃ s : Q, s ∈ na.start ∧ ∃ t : Q, t ∈ na.accept ∧
        t ∈ ltsReachFinset na.toLTS s ∧
        IsInfixComplete (Acceptor.language (nfaToFinsetDFA (pairNFA t t))) := by
    let _ : Inhabited α := Classical.inhabited_of_nonempty ‹_›
    let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    let naFin : NA.Buchi (Fin (Fintype.card Q)) α :=
      { Tr := fun q a q' => na.Tr (e.symm q) a (e.symm q')
        start := e.symm ⁻¹' na.start
        accept := e.symm ⁻¹' na.accept }
    have hMTr_fin : ∀ (q q' : Q) (w : List α),
        naFin.MTr (e q) w (e q') ↔ na.MTr q w q' := by
      intro q q' w
      induction w generalizing q with
      | nil =>
        simp only [LTS.MTr.nil_iff, EmbeddingLike.apply_eq_iff_eq]
      | cons a rest ih =>
        simp only [LTS.MTr.cons_iff]
        constructor
        · rintro ⟨r, hqr, hrq'⟩
          refine ⟨e.symm r, ?_, (ih (e.symm r)).mp (by simpa using hrq')⟩
          simpa [naFin] using hqr
        · rintro ⟨r, hqr, hrq'⟩
          refine ⟨e r, ?_, (ih r).mpr hrq'⟩
          simpa [naFin] using hqr
    have hlang_fin : ωAcceptor.language naFin = ωAcceptor.language na := by
      apply ωLanguage.mem_ext
      intro ξ
      simp only [ωAcceptor.mem_language]
      constructor
      · rintro ⟨ss, ⟨h0, htr⟩, hinf⟩
        refine ⟨ss.map e.symm, ⟨h0, fun n => htr n⟩, ?_⟩
        exact hinf.mono fun n hn => hn
      · rintro ⟨ss, ⟨h0, htr⟩, hinf⟩
        refine ⟨ss.map e, ⟨?_, fun n => ?_⟩, ?_⟩
        · simpa [naFin, ωSequence.map] using h0
        · simpa [naFin, ωSequence.map] using htr n
        · exact hinf.mono fun n hn => by simpa [naFin, ωSequence.map] using hn
    have hpair_lang : ∀ s t : Q,
        Acceptor.language (pairNFA s t) = naFin.toLTS.pairLang (e s) (e t) := by
      intro s t
      ext w
      rw [Acceptor.mem_language, LTS.mem_pairLang, hMTr_fin]
      change (∃ q ∈ ({s} : Set Q), ∃ q' ∈ ({t} : Set Q), na.MTr q w q') ↔ na.MTr s w t
      simp
    have hpair_kstar : ∀ t : Q,
        (naFin.toLTS.pairLang (e t) (e t))∗ = naFin.toLTS.pairLang (e t) (e t) := by
      intro t
      ext w
      constructor
      · intro hw
        rw [Language.mem_kstar] at hw
        obtain ⟨L, rfl, hL⟩ := hw
        induction L with
        | nil => exact LTS.MTr.refl
        | cons x xs ih =>
          exact LTS.pairLang_append (hL x (by simp)) (ih fun y hy => hL y (by simp [hy]))
      · intro hw
        exact Language.mem_kstar.mpr ⟨[w], by simp, by simpa⟩
    have hreg : (ωAcceptor.language na).IsRegular :=
      ωLanguage.isRegular_iff.mpr ⟨Fin (Fintype.card Q), inferInstance, naFin, hlang_fin⟩
    rw [thm_infwords hreg, ← hlang_fin, NA.Buchi.language_eq_fin_iSup_hmul_omegaPow naFin]
    constructor
    · rintro ⟨ξ, hξ, hrich⟩
      simp only [ωLanguage.mem_iSup] at hξ
      obtain ⟨sf, hs, tf, ht, hst⟩ := hξ
      rw [ωLanguage.hmul_seq_prop] at hst
      obtain ⟨m, hmU, hmV⟩ := hst
      have hs' : e.symm sf ∈ na.start := hs
      have ht' : e.symm tf ∈ na.accept := ht
      have hst_mtr : na.MTr (e.symm sf) (ξ.take m) (e.symm tf) := by
        have hmU' : naFin.MTr sf (ξ.take m) tf := hmU
        exact (hMTr_fin (e.symm sf) (e.symm tf) (ξ.take m)).mp (by simpa using hmU')
      refine ⟨e.symm sf, hs', e.symm tf, ht',
        (mem_ltsReachFinset_iff na.toLTS _ _).mpr ⟨ξ.take m, hst_mtr⟩, ?_⟩
      rw [language_nfaToFinsetDFA, hpair_lang, ← hpair_kstar (e.symm tf)]
      simp only [Equiv.apply_symm_apply]
      exact (exists_rich_omegaPow_iff_infixComplete_kstar _).mp
        ⟨ξ.drop m, hmV, isRich_drop hrich m⟩
    · rintro ⟨s, hs, t, ht, hreach, hinc⟩
      obtain ⟨u, hu⟩ := (mem_ltsReachFinset_iff na.toLTS s t).mp hreach
      rw [language_nfaToFinsetDFA, hpair_lang, ← hpair_kstar t] at hinc
      obtain ⟨ζ, hζV, hζrich⟩ := (exists_rich_omegaPow_iff_infixComplete_kstar _).mpr hinc
      refine ⟨u ++ω ζ, ?_, isRich_append_of_isRich u hζrich⟩
      simp only [ωLanguage.mem_iSup]
      refine ⟨e s, by simpa [naFin] using hs, e t, by simpa [naFin] using ht, ?_⟩
      exact ⟨u, (hMTr_fin s t u).mpr hu, ζ, hζV, rfl⟩
  let _ : ∀ t : Q, DecidablePred (· ∈ (nfaToFinsetDFA (pairNFA t t)).accept) := fun t S =>
    decidable_of_iff (∃ q ∈ S, q ∈ (pairNFA t t).accept) (mem_nfaToFinsetDFA_accept _ S).symm
  let _ : ∀ t : Q, Decidable (IsInfixComplete (Acceptor.language (nfaToFinsetDFA (pairNFA t t)))) :=
    fun t => cor_infix_complete_decidable (nfaToFinsetDFA (pairNFA t t))
  exact decidable_of_iff' _ hiff

/-- **Theorem 4.4 (decidability for finite Staiger unions)** (`thm:infwords`, `main.tex:1130`):
given finite DFAs `U_i, V_i` (`i : Fin k`), it is decidable whether
`ℙ(⋃ᵢ L(U_i) L(V_i)^ω) > 0`. -/
def cor_infwords_decidable_union {Q α : Type*} [Fintype α] [Inhabited α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype Q] [DecidableEq Q]
    {k : ℕ} (U V : Fin k → DA.FinAcc Q α)
    [∀ i, DecidablePred (· ∈ (U i).accept)] [∀ i, DecidablePred (· ∈ (V i).accept)] :
    Decidable (0 < bernoulliWordMeasure α (omegaLangEvent
      (⨆ i : Fin k, Acceptor.language (U i) * (Acceptor.language (V i))^ω))) := by
  have hiff : 0 < bernoulliWordMeasure α (omegaLangEvent
        (⨆ i : Fin k, Acceptor.language (U i) * (Acceptor.language (V i))^ω)) ↔
      ∃ i : Fin k,
        (∃ q ∈ dfaReachFromFinset (U i).toDA (U i).start, q ∈ (U i).accept) ∧
        IsInfixComplete (Acceptor.language (dfaKStar (V i))) := by
    have hreg_da : ∀ da : DA.FinAcc Q α, (Acceptor.language da).IsRegular := by
      intro da
      obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
      let da' : DA.FinAcc (Fin n) α :=
        { tr := fun q a => e (da.tr (e.symm q) a)
          start := e da.start
          accept := e.symm ⁻¹' da.accept }
      have hmtr : ∀ (q : Q) (w : List α), da'.mtr (e q) w = e (da.mtr q w) := by
        intro q w
        induction w generalizing q with
        | nil => rfl
        | cons a rest ih =>
          change da'.mtr (e (da.tr (e.symm (e q)) a)) rest = _
          rw [Equiv.symm_apply_apply]
          exact ih (da.tr q a)
      have hlang : Acceptor.language da' = Acceptor.language da := by
        ext w
        simp only [Acceptor.mem_language]
        change e.symm (da'.mtr (e da.start) w) ∈ da.accept ↔ da.mtr da.start w ∈ da.accept
        rw [hmtr, Equiv.symm_apply_apply]
      exact Language.IsRegular.iff_dfa.mpr ⟨Fin n, inferInstance, da', hlang⟩
    have hreg_L : (⨆ i : Fin k, Acceptor.language (U i) * (Acceptor.language (V i))^ω).IsRegular :=
      (thm_omegareg _).mpr ⟨k, fun i => Acceptor.language (U i), fun i => Acceptor.language (V i),
        fun i => ⟨hreg_da (U i), hreg_da (V i)⟩, rfl⟩
    rw [thm_infwords hreg_L]
    constructor
    · rintro ⟨ξ, hξ, hrich⟩
      simp only [ωLanguage.mem_iSup] at hξ
      obtain ⟨i, hi⟩ := hξ
      rw [ωLanguage.hmul_seq_prop] at hi
      obtain ⟨m, hmU, hmV⟩ := hi
      refine ⟨i, ⟨(U i).mtr (U i).start (ξ.take m),
        (mem_dfaReachFromFinset_iff _ _ _).mpr (dfaReach_iff.mpr ⟨ξ.take m, rfl⟩),
        (Acceptor.mem_language (U i) _).mp hmU⟩, ?_⟩
      rw [language_dfaKStar]
      exact (exists_rich_omegaPow_iff_infixComplete_kstar _).mp
        ⟨ξ.drop m, hmV, isRich_drop hrich m⟩
    · rintro ⟨i, ⟨q, hqReach, hqAcc⟩, hinc⟩
      obtain ⟨u, hu⟩ := dfaReach_iff.mp ((mem_dfaReachFromFinset_iff _ _ _).mp hqReach)
      have huU : u ∈ Acceptor.language (U i) := by
        rw [Acceptor.mem_language]
        change (U i).mtr (U i).start u ∈ (U i).accept
        rwa [hu]
      rw [language_dfaKStar] at hinc
      obtain ⟨ζ, hζV, hζrich⟩ := (exists_rich_omegaPow_iff_infixComplete_kstar _).mpr hinc
      refine ⟨u ++ω ζ, ?_, isRich_append_of_isRich u hζrich⟩
      simp only [ωLanguage.mem_iSup]
      exact ⟨i, ⟨u, huU, ζ, hζV, rfl⟩⟩
  let _ : ∀ i : Fin k, DecidablePred (· ∈ (dfaKStar (V i)).accept) := fun i S =>
    decidable_of_iff (none ∈ S) (mem_dfaKStar_accept (V i) S).symm
  let _ : ∀ i : Fin k, Decidable (IsInfixComplete (Acceptor.language (dfaKStar (V i)))) :=
    fun i => cor_infix_complete_decidable (dfaKStar (V i))
  exact decidable_of_iff' _ hiff

end Papers.arxiv_2507_03465
