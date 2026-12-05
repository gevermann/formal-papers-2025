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

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Converse Bounds for the Binary Beampointing Wiretap Channel with Feedback

Information-theoretic converse inequalities for the binary beampointing (BBP) wiretap channel with
in-block memory and causal feedback (`arXiv:2508.20980v1`):
- Code marginal independence, base-2 Fano inequality, and conditional entropy chain rules.
- Single-block Kuhn conditional telescoping reduction.
- Equivalence `equivocationUpperBound = mainInfoCapacity` and main-channel converse.
- Universal feedback secrecy converse $C_s \le 1 - 1/K + (\log_2 K)/L$.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2508_20980

public section

/-! ### Helper Entropy Identities and Code Marginals -/

private lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private lemma pmf_sum_coe {α : Type*} [Fintype α] (p : PMF α) : ∑ x : α, p x = 1 := by
  rw [← tsum_fintype (L := .unconditional α)]
  exact p.tsum_coe

private lemma measure_eq_of_singleton_eq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  rw [← μ.toPMF_toMeasure, ← ν.toPMF_toMeasure, PMF.toMeasure_inj]
  ext x
  rw [Measure.toPMF_apply, Measure.toPMF_apply, h x]

private lemma bitCondEntropyRV_comp {Ω₁ Ω₂ X Y : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω₁} (φ : Ω₁ → Ω₂) (hφ : AEMeasurable φ μ)
    (U : Ω₂ → X) (V : Ω₂ → Y) (hU : Measurable U) (hV : Measurable V) :
    bitCondEntropyRV (U ∘ φ) (V ∘ φ) μ = bitCondEntropyRV U V (μ.map φ) := by
  rw [bitCondEntropyRV_def, bitCondEntropyRV_def, condEntropyRVReal_def, condEntropyRVReal_def,
    AEMeasurable.map_map_of_aemeasurable (hU.prodMk hV).aemeasurable hφ]
  rfl

private lemma bitCondEntropyRV_le_add_bitCondEntropyRV {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {Y' : Ω → Y} {V : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y' P)
    (hV : AEMeasurable V P) :
    bitCondEntropyRV U V P ≤
      bitCondEntropyRV Y' V P + bitCondEntropyRV U (fun ω ↦ (Y' ω, V ω)) P := by
  rw [bitCondEntropyRV_def, bitCondEntropyRV_def, bitCondEntropyRV_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  have h1 : condEntropyRVReal U V P ≤ condEntropyRVReal (fun ω ↦ (Y' ω, U ω)) V P := by
    rw [condEntropyRVReal_prod_left hY hU hV]
    exact le_add_of_nonneg_right (condEntropyRVReal_nonneg _ _ _)
  have h2 : condEntropyRVReal (fun ω ↦ (Y' ω, U ω)) V P =
      condEntropyRVReal (fun ω ↦ (U ω, Y' ω)) V P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, Y' ω)) V P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hU.prodMk hY) hV
  linarith [condEntropyRVReal_prod_left hU hY hV]

/-- Subadditivity of base-2 conditional entropy over a `Fin n`-indexed family. -/
theorem bitCondEntropyRV_pi_le_sum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ k : Fin n, Ω → α k} {V : Ω → β}
    (hU : ∀ k, AEMeasurable (U k) P) (hV : AEMeasurable V P) :
    bitCondEntropyRV (fun ω k ↦ U k ω) V P ≤ ∑ k : Fin n, bitCondEntropyRV (U k) V P := by
  rw [bitCondEntropyRV_def]
  simp_rw [bitCondEntropyRV_def, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  induction n with
  | zero =>
    have huniq : Unique (∀ k : Fin 0, α k) := inferInstance
    rw [show (fun ω (k : Fin 0) ↦ U k ω) = fun _ ↦ default from
      funext fun _ ↦ Subsingleton.elim _ _, condEntropyRVReal_const_left _ hV,
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
        e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω := by
      funext ω; ext1 <;> [rfl; (funext j; rfl)]
    have hm1 : condEntropyRVReal (fun ω (k : Fin (m + 1)) ↦ U k ω) V P =
        condEntropyRVReal (fun ω (j : Fin m) ↦ U j.castSucc ω) V P +
          condEntropyRVReal (U (Fin.last m))
            (fun ω ↦ (fun j : Fin m ↦ U j.castSucc ω, V ω)) P := by
      rw [← condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hV, ← hcomp,
        condEntropyRVReal_prod_left (hU (Fin.last m))
          (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hV]
    have hdrop := condEntropyRVReal_prod_right_le (hU (Fin.last m))
      (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hV
    have hih := ih (fun j : Fin m ↦ hU j.castSucc)
    rw [hm1, Fin.sum_univ_castSucc]
    linarith

/-- Exact additive chain rule for base-2 conditional entropy over a `Fin L`-indexed family. -/
theorem bitCondEntropyRV_pi_eq_sum {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} {α : Fin L → Type*}
    [∀ j, Fintype (α j)] [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ j : Fin L, Ω → α j} {V : Ω → β}
    (hU : ∀ j, AEMeasurable (U j) P) (hV : AEMeasurable V P) :
    bitCondEntropyRV (fun ω (j : Fin L) ↦ U j ω) V P = ∑ j : Fin L,
      bitCondEntropyRV (U j)
        (fun ω ↦ (V ω, fun u : Fin j.val ↦ U ⟨u.val, u.isLt.trans j.isLt⟩ ω)) P := by
  rw [bitCondEntropyRV_def]
  simp_rw [bitCondEntropyRV_def, ← Finset.sum_div]
  congr 1
  induction L with
  | zero =>
    have huniq : Unique (∀ k : Fin 0, α k) := inferInstance
    rw [show (fun ω (k : Fin 0) ↦ U k ω) = fun _ ↦ default from
      funext fun _ ↦ Subsingleton.elim _ _, condEntropyRVReal_const_left _ hV,
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
        e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω := by
      funext ω; ext1 <;> [rfl; (funext j; rfl)]
    have hswap : condEntropyRVReal (U (Fin.last m))
        (fun ω ↦ (fun j : Fin m ↦ U j.castSucc ω, V ω)) P =
        condEntropyRVReal (U (Fin.last m))
          (fun ω ↦ (V ω, fun u : Fin (Fin.last m).val ↦
            U ⟨u.val, u.isLt.trans (Fin.last m).isLt⟩ ω)) P := by
      change condEntropyRVReal (U (Fin.last m)) _ P =
        condEntropyRVReal (U (Fin.last m)) (MeasurableEquiv.prodComm ∘
          fun ω ↦ (fun j : Fin m ↦ U j.castSucc ω, V ω)) P
      exact (condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
        (hU (Fin.last m))
        ((AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc).prodMk hV)).symm
    rw [← condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hV, ← hcomp,
      condEntropyRVReal_prod_left (hU (Fin.last m))
        (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hV,
      ih (fun j : Fin m ↦ hU j.castSucc), hswap, Fin.sum_univ_castSucc]
    rfl

private lemma map_w_codeJointPMF {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    (codeJointPMF hM hK hL C).map (·.w) =
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      PMF.uniformFintype (Fin M) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [show (fun ω : BBPSample M K ℓ L B ↦ ω.w) =
      Prod.fst ∘ (fun ω ↦ (ω.w, ω.sL, ω.sE)) from rfl,
    ← PMF.map_comp, map_wSLSE_codeJointPMF, PMF.map_bind]
  have hconst : (fun w : Fin M ↦ ((PMF.uniformFintype (Fin ℓ → Fin K)).bind fun sL ↦
      (PMF.uniformFintype (Fin ℓ → Fin K)).map fun sE ↦ (w, sL, sE)).map Prod.fst) =
      PMF.pure := funext fun w ↦ by
    rw [PMF.map_bind]
    have h1 : (fun sL : Fin ℓ → Fin K ↦
        ((PMF.uniformFintype (Fin ℓ → Fin K)).map fun sE ↦ (w, sL, sE)).map Prod.fst) =
        fun _ ↦ PMF.pure w := funext fun sL ↦ by
      rw [PMF.map_comp]; exact PMF.map_const _ w
    rw [h1, PMF.bind_const]
  rw [hconst, PMF.bind_pure]

private lemma map_sL_codeJointPMF {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    (codeJointPMF hM hK hL C).map (·.sL) =
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      PMF.uniformFintype (Fin ℓ → Fin K) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [show (fun ω : BBPSample M K ℓ L B ↦ ω.sL) =
      (fun z : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) ↦ z.2.1) ∘
        (fun ω ↦ (ω.w, ω.sL, ω.sE)) from rfl,
    ← PMF.map_comp, map_wSLSE_codeJointPMF, PMF.map_bind]
  have hinner : ∀ w : Fin M,
      ((PMF.uniformFintype (Fin ℓ → Fin K)).bind fun sL ↦
        (PMF.uniformFintype (Fin ℓ → Fin K)).map fun sE ↦ (w, sL, sE)).map
          (fun z ↦ z.2.1) = PMF.uniformFintype (Fin ℓ → Fin K) := fun w ↦ by
    rw [PMF.map_bind]
    have h1 : (fun sL : Fin ℓ → Fin K ↦
        ((PMF.uniformFintype (Fin ℓ → Fin K)).map fun sE ↦ (w, sL, sE)).map
          (fun z ↦ z.2.1)) = PMF.pure := funext fun sL ↦ by
      rw [PMF.map_comp]; exact PMF.map_const _ sL
    rw [h1, PMF.bind_pure]
  simp_rw [hinner, PMF.bind_const]

/-- Marginal law of message `W` under `codeMeasure` is uniform on `Fin M`. -/
theorem codeMeasure_w_apply {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) (w : Fin M) :
    ((codeMeasure hM hK hL C).map (·.w)) {w} = (M : ℝ≥0∞)⁻¹ := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [codeMeasure_def, PMF.toMeasure_map _ _ Measurable.of_discrete, map_w_codeJointPMF,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
    Fintype.card_fin]

/-- Message `W` and legitimate CSI `S^{(l)}` are independent under `codeMeasure`. -/
theorem codeMeasure_w_sL_indep {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    (fun ω : BBPSample M K ℓ L B ↦ ω.w) ⟂ᵢ[codeMeasure hM hK hL C] (·.sL) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  refine measure_eq_of_singleton_eq fun ⟨w, sL⟩ ↦ ?_
  have h1 : ((codeMeasure hM hK hL C).map fun ω ↦ (ω.w, ω.sL)) {(w, sL)} =
      (M : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) ^ ℓ)⁻¹ := by
    rw [codeMeasure_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      show (fun ω : BBPSample M K ℓ L B ↦ (ω.w, ω.sL)) =
        (fun z : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) ↦ (z.1, z.2.1)) ∘
          (fun ω ↦ (ω.w, ω.sL, ω.sE)) from rfl,
      ← PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, map_wSLSE_codeJointPMF_apply]
    classical
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single sL]
      · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
        rw [mul_left_comm ((K : ℝ≥0∞) ^ ℓ) (M : ℝ≥0∞)⁻¹,
          ← mul_assoc ((K : ℝ≥0∞) ^ ℓ), ENNReal.mul_inv_cancel
            (pow_ne_zero ℓ (Nat.cast_ne_zero.2 hK.ne'))
            (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)), one_mul]
      · exact fun _ _ hsL' ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (congrArg Prod.snd h).symm hsL'
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · exact fun _ _ hw' ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h).symm hw'
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have h2 : (((codeMeasure hM hK hL C).map (·.w)).prod
      ((codeMeasure hM hK hL C).map (·.sL))) {(w, sL)} =
      (M : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) ^ ℓ)⁻¹ := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, codeMeasure_w_apply, codeMeasure_def,
      PMF.toMeasure_map _ _ Measurable.of_discrete, map_sL_codeJointPMF,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact h1.trans h2.symm

private lemma bitEntropyRV_w {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    bitEntropyRV (·.w) (codeMeasure hM hK hL C) = Real.logb 2 M := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [bitEntropyRV_def, shannonEntropyRVReal_def, codeMeasure_def,
    PMF.toMeasure_map _ _ Measurable.of_discrete, map_w_codeJointPMF,
    shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_fin, Real.logb]

private lemma bitEntropyRV_sL {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    bitEntropyRV (·.sL) (codeMeasure hM hK hL C) = (ℓ : ℝ) * Real.logb 2 K := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  simp only [bitEntropyRV_def, shannonEntropyRVReal_def, codeMeasure_def,
    PMF.toMeasure_map _ _ Measurable.of_discrete, map_sL_codeJointPMF,
    shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, mul_div_assoc, Real.logb]

/-- Fano inequality for `BBPFeedbackCode`:
$H(W \mid Y^{(l),n}, \underline{S}^{(l),\ell}) \le 1 + P_e^{(n)} \log_2 M$. -/
theorem bitCondEntropyRV_w_le_fano {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) :
    bitCondEntropyRV (·.w) (fun ω ↦ (sampleYL hL ω, ω.sL)) (codeMeasure hM hK hL C) ≤
      1 + codeErrorProb hM hK hL C * Real.logb 2 M := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with hM1 | hM2
  · have hsub : Subsingleton (Fin M) := by rw [← hM1]; infer_instance
    have hconst : (fun ω : BBPSample M K ℓ L B ↦ ω.w) = fun _ ↦ ⟨0, hM⟩ :=
      funext fun _ ↦ Subsingleton.elim _ _
    have hM_real : (M : ℝ) = 1 := by exact_mod_cast hM1.symm
    rw [bitCondEntropyRV_def, hconst,
      condEntropyRVReal_const_left _ Measurable.of_discrete.aemeasurable, zero_div,
      hM_real, Real.logb_one, mul_zero, add_zero]
    norm_num
  · have hcard : 2 ≤ Fintype.card (Fin M) := by rw [Fintype.card_fin]; exact hM2
    let μ := codeMeasure hM hK hL C
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error
      (U := (·.w)) (V := fun ω ↦ (sampleYL hL ω, ω.sL)) (P := μ)
      hcard Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (gHat := fun p : (Fin (ℓ * L) → Bool) × (Fin ℓ → Fin K) ↦ C.decoder p.2 p.1)
      Measurable.of_discrete
    have hset : μ.real {ω | C.decoder ω.sL (sampleYL hL ω) ≠ ω.w} = codeErrorProb hM hK hL C :=
      (codeErrorProb_def hM hK hL C).symm
    rw [hset, Fintype.card_fin] at hfano
    have hM2_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hlog : Real.log ((M : ℝ) - 1) ≤ Real.log M :=
      Real.log_le_log (by linarith) (by linarith)
    have herr_nn : 0 ≤ codeErrorProb hM hK hL C := by
      rw [codeErrorProb_def]; exact measureReal_nonneg
    have hmul : codeErrorProb hM hK hL C * Real.log ((M : ℝ) - 1) ≤
        codeErrorProb hM hK hL C * Real.log M :=
      mul_le_mul_of_nonneg_left hlog herr_nn
    have hdiv : bitCondEntropyRV (·.w) (fun ω ↦ (sampleYL hL ω, ω.sL)) μ ≤
        (Real.log 2 + codeErrorProb hM hK hL C * Real.log M) / Real.log 2 := by
      rw [bitCondEntropyRV_def]
      exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le
    rw [add_div, div_self log_two_pos.ne', mul_div_assoc, ← Real.logb] at hdiv
    exact hdiv

/-- Fano rate bound for any `BBPFeedbackCode`:
$(1 - P_e^{(n)}) \log_2 M \le \ell L + 1$. -/
theorem one_sub_errorProb_mul_logb_le {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) :
    (1 - codeErrorProb hM hK hL C) * Real.logb 2 M ≤ ((ℓ * L : ℕ) : ℝ) + 1 := by
  let μ := codeMeasure hM hK hL C
  have hind := (condEntropyRVReal_eq_shannonEntropyRVReal_iff
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).2
    (codeMeasure_w_sL_indep hM hK hL C)
  have hW : Real.logb 2 M = bitCondEntropyRV (·.w) (·.sL) μ := by
    rw [← bitEntropyRV_w hM hK hL C, bitEntropyRV_def, bitCondEntropyRV_def, hind]
  have hchain := bitCondEntropyRV_le_add_bitCondEntropyRV (U := (·.w)) (Y' := sampleYL hL)
    (V := (·.sL)) (P := μ) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hYL : bitCondEntropyRV (sampleYL hL) (·.sL) μ ≤ ((ℓ * L : ℕ) : ℝ) := by
    have hsub := bitCondEntropyRV_pi_le_sum (U := fun t ω ↦ sampleYL hL ω t) (V := (·.sL))
      (P := μ) (fun _ ↦ Measurable.of_discrete.aemeasurable) Measurable.of_discrete.aemeasurable
    have hle1 : ∀ t : Fin (ℓ * L), bitCondEntropyRV (fun ω ↦ sampleYL hL ω t) (·.sL) μ ≤ 1 :=
      fun t ↦ by
        refine (bitCondEntropyRV_le_bitEntropyRV Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable).trans ?_
        have hcard := bitEntropyRV_le_logb_card (fun ω ↦ sampleYL hL ω t) μ
          Measurable.of_discrete.aemeasurable
        simpa [Fintype.card_bool] using hcard
    calc bitCondEntropyRV (sampleYL hL) (·.sL) μ
        ≤ ∑ t : Fin (ℓ * L), bitCondEntropyRV (fun ω ↦ sampleYL hL ω t) (·.sL) μ := hsub
      _ ≤ ∑ _t : Fin (ℓ * L), (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ hle1 t
      _ = ((ℓ * L : ℕ) : ℝ) := by simp
  have hfano := bitCondEntropyRV_w_le_fano hM hK hL C
  nlinarith

/-! ### Single-Block Marginal Reduction and Lemma 1 (`lemma:Ce`, `eq:RelessCe`) -/

private def kuhnTelescopingPMF {K L : ℕ} {B : ℝ} {Obs : Type}
    (xDefault : AllowedInput K B) (yDefault : Obs)
    (Q : ∀ m : ℕ, m ≤ L → (Fin m → AllowedInput K B × Obs) → ℝ≥0∞)
    (hQ_le : ∀ m hm hist, Q m hm hist ≤ 1)
    (hQ_sum : ∀ m (hm : m + 1 ≤ L) hist (y0 : Obs),
      ∑ x : AllowedInput K B, Q (m + 1) hm (Fin.snoc hist (x, y0)) = Q m (Nat.le_of_lt hm) hist) :
    ∀ j : Fin L, (Fin j.val → AllowedInput K B × Obs) → PMF (AllowedInput K B) :=
  fun j hist ↦
    let q0 := Q j.val (Nat.le_of_lt j.isLt) hist
    if hq0 : q0 = 0 then PMF.pure xDefault
    else
      ⟨fun x ↦ Q (j.val + 1) j.isLt (Fin.snoc hist (x, yDefault)) * q0⁻¹, by
        classical
        have hsum : ∑ x : AllowedInput K B,
            Q (j.val + 1) j.isLt (Fin.snoc hist (x, yDefault)) * q0⁻¹ = 1 := by
          rw [← Finset.sum_mul, hQ_sum]
          exact ENNReal.mul_inv_cancel hq0 (ne_top_of_le_ne_top ENNReal.one_ne_top (hQ_le _ _ _))
        exact hsum ▸ hasSum_fintype _⟩

private lemma kuhnTelescopingPMF_prod_eq {K L : ℕ} {B : ℝ} {Obs : Type}
    (xDefault : AllowedInput K B) (yDefault : Obs)
    (Q : ∀ m : ℕ, m ≤ L → (Fin m → AllowedInput K B × Obs) → ℝ≥0∞)
    (hQ0 : ∀ hist, Q 0 (Nat.zero_le L) hist = 1)
    (hQ_le : ∀ m hm hist, Q m hm hist ≤ 1)
    (hQ_sum : ∀ m (hm : m + 1 ≤ L) hist (y0 : Obs),
      ∑ x : AllowedInput K B, Q (m + 1) hm (Fin.snoc hist (x, y0)) = Q m (Nat.le_of_lt hm) hist)
    (hQ_indep : ∀ m (hm : m + 1 ≤ L) hist x y₁ y₂,
      Q (m + 1) hm (Fin.snoc hist (x, y₁)) = Q (m + 1) hm (Fin.snoc hist (x, y₂)))
    (x : Fin L → AllowedInput K B) (y : Fin L → Obs) :
    ∀ (m : ℕ) (hm : m ≤ L),
      ∏ r : Fin m, kuhnTelescopingPMF xDefault yDefault Q hQ_le hQ_sum
          ⟨r.val, r.isLt.trans_le hm⟩
          (fun u : Fin r.val ↦ (x ⟨u.val, u.isLt.trans (r.isLt.trans_le hm)⟩,
            y ⟨u.val, u.isLt.trans (r.isLt.trans_le hm)⟩))
          (x ⟨r.val, r.isLt.trans_le hm⟩) =
        Q m hm (fun r : Fin m ↦ (x ⟨r.val, r.isLt.trans_le hm⟩, y ⟨r.val, r.isLt.trans_le hm⟩))
  | 0, _ => by simp [hQ0]
  | m + 1, hm => by
    classical
    let hist_m : Fin m → AllowedInput K B × Obs :=
      fun r ↦ (x ⟨r.val, r.isLt.trans_le (Nat.le_of_lt hm)⟩,
        y ⟨r.val, r.isLt.trans_le (Nat.le_of_lt hm)⟩)
    let hist_succ : Fin (m + 1) → AllowedInput K B × Obs :=
      fun r ↦ (x ⟨r.val, r.isLt.trans_le hm⟩, y ⟨r.val, r.isLt.trans_le hm⟩)
    have hsnoc : Fin.snoc hist_m (x ⟨m, hm⟩, y ⟨m, hm⟩) = hist_succ := by
      funext r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp [Fin.snoc_last, hist_succ]
      · simp [Fin.snoc_castSucc, hist_m, hist_succ]
    have hih := kuhnTelescopingPMF_prod_eq xDefault yDefault Q hQ0 hQ_le hQ_sum hQ_indep x y m
      (Nat.le_of_lt hm)
    rw [Fin.prod_univ_castSucc]
    have hleft : (∏ i : Fin m, kuhnTelescopingPMF xDefault yDefault Q hQ_le hQ_sum
        ⟨i.castSucc.val, i.castSucc.isLt.trans_le hm⟩
        (fun u : Fin i.castSucc.val ↦
          (x ⟨u.val, u.isLt.trans (i.castSucc.isLt.trans_le hm)⟩,
            y ⟨u.val, u.isLt.trans (i.castSucc.isLt.trans_le hm)⟩))
        (x ⟨i.castSucc.val, i.castSucc.isLt.trans_le hm⟩)) = Q m (Nat.le_of_lt hm) hist_m := by
      simpa only [Fin.val_castSucc] using hih
    rw [hleft]
    change Q m (Nat.le_of_lt hm) hist_m *
        kuhnTelescopingPMF xDefault yDefault Q hQ_le hQ_sum ⟨m, hm⟩ hist_m (x ⟨m, hm⟩) =
      Q (m + 1) hm hist_succ
    by_cases hq0 : Q m (Nat.le_of_lt hm) hist_m = 0
    · rw [hq0, zero_mul]
      have hsum0 := hQ_sum m hm hist_m (y ⟨m, hm⟩)
      rw [hq0] at hsum0
      have hle : Q (m + 1) hm (Fin.snoc hist_m (x ⟨m, hm⟩, y ⟨m, hm⟩)) ≤ 0 :=
        hsum0 ▸ Finset.single_le_sum
          (f := fun x' ↦ Q (m + 1) hm (Fin.snoc hist_m (x', y ⟨m, hm⟩)))
          (fun _ _ ↦ zero_le) (Finset.mem_univ (x ⟨m, hm⟩))
      rw [← hsnoc]
      exact (le_antisymm hle zero_le).symm
    · have happ : kuhnTelescopingPMF xDefault yDefault Q hQ_le hQ_sum ⟨m, hm⟩ hist_m (x ⟨m, hm⟩) =
          Q (m + 1) hm (Fin.snoc hist_m (x ⟨m, hm⟩, yDefault)) *
            (Q m (Nat.le_of_lt hm) hist_m)⁻¹ := by
        simp [kuhnTelescopingPMF, hq0]; rfl
      rw [happ, hQ_indep m hm hist_m (x ⟨m, hm⟩) yDefault (y ⟨m, hm⟩), hsnoc, mul_comm, mul_assoc,
        ENNReal.inv_mul_cancel hq0
          (ne_top_of_le_ne_top ENNReal.one_ne_top (hQ_le _ _ _)), mul_one]

private def finCoordEquiv {ℓ K : ℕ} (i : Fin ℓ) (hK : 0 < K) :
    (Fin K × {s : Fin ℓ → Fin K // s i = ⟨0, hK⟩}) ≃ (Fin ℓ → Fin K) where
  toFun p := Function.update p.2.1 i p.1
  invFun s := (s i, ⟨Function.update s i ⟨0, hK⟩, Function.update_self _ _ _⟩)
  left_inv p := by ext1 <;> [simp; (ext j; by_cases hj : j = i <;> simp [hj, p.2.2])]
  right_inv s := by ext j; by_cases hj : j = i <;> simp [hj]

/-- Single-block Kuhn conditional telescoping reduction: the block-`i`
marginal of `(S_i^{(l)}, S_i^{(e)}, X_i^L)` under any `BBPFeedbackCode` is realized by a
single-block `CausalJointInput`. -/
theorem exists_causalJointInput_block_marginal {M K ℓ L : ℕ} {B : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) (i : Fin ℓ) :
    ∃ P : CausalJointInput K L B,
      (codeJointPMF hM hK hL C).map
          (fun ω ↦ (ω.sL i, ω.sE i, fun j : Fin L ↦ ω.x (bbpFlatIdx i j))) =
        blockJointPMF hK P := by
  classical
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt i.isLt
  have hpos : 0 < ℓ * L := Nat.mul_pos hℓ hL
  let xDefault : AllowedInput K B :=
    (C.encoder ⟨0, hpos⟩ ⟨0, hM⟩
      (fun r ↦ False.elim (Nat.not_lt_zero _ r.isLt))).support_nonempty.some
  let k0 : ℕ := i.val * L
  let kMax : ℕ := k0 + L
  have hkMax_eq : kMax = (i.val + 1) * L := by simp [kMax, k0, Nat.succ_mul]
  have hkMax : kMax ≤ ℓ * L := by rw [hkMax_eq]; exact Nat.mul_le_mul_right L i.isLt
  have hk0 : k0 ≤ ℓ * L := le_trans (Nat.le_add_right k0 L) hkMax
  let π0 := (codeJointPMF hM hK hL C).map
    fun ω ↦ (ω.w, ω.sL, ω.sE, fun u : Fin k0 ↦ ω.x ⟨u.val, u.isLt.trans_le hk0⟩)
  let πMax := (codeJointPMF hM hK hL C).map
    fun ω ↦ (ω.w, ω.sL, ω.sE, fun u : Fin kMax ↦ ω.x ⟨u.val, u.isLt.trans_le hkMax⟩)
  let PreState := Fin M × {s : Fin ℓ → Fin K // s i = ⟨0, hK⟩} ×
    {s : Fin ℓ → Fin K // s i = ⟨0, hK⟩} × (Fin k0 → AllowedInput K B)
  let wPre : PreState → ℝ≥0∞ :=
    fun a ↦ (K : ℝ≥0∞) * (K : ℝ≥0∞) * π0 (a.1, a.2.1.1, a.2.2.1.1, a.2.2.2)
  have hblock_ne : ∀ (u : ℕ) (hu : u < k0),
      bbpBlockIdx hL ⟨u, hu.trans_le hk0⟩ ≠ i := fun u hu h ↦ by
    have hlt : u / L < i.val := Nat.div_lt_of_lt_mul (by simpa [k0, mul_comm] using hu)
    have hv := congrArg Fin.val h
    rw [bbpBlockIdx_def] at hv
    exact hlt.ne hv
  have hπ0_indep : ∀ (a : PreState) (sL0 sE0 : Fin K),
      π0 (a.1, Function.update a.2.1.1 i sL0, Function.update a.2.2.1.1 i sE0, a.2.2.2) =
        π0 (a.1, a.2.1.1, a.2.2.1.1, a.2.2.2) := fun a sL0 sE0 ↦ by
    simp only [π0, map_prefix_codeJointPMF hM hK hL C k0 hk0]
    congr 1; refine Finset.prod_congr rfl fun u _ ↦ ?_
    congr 2; funext r
    have hr : r.val < k0 := r.isLt.trans u.isLt
    simp [Function.update_of_ne (hblock_ne r.val hr)]
  have hwPre_sum : ∑ a : PreState, wPre a = 1 := by
    let eSt : (Fin K × Fin K × PreState) ≃
        Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin k0 → AllowedInput K B) :=
      { toFun := fun ⟨sL0, sE0, a⟩ ↦
          (a.1, finCoordEquiv i hK (sL0, a.2.1), finCoordEquiv i hK (sE0, a.2.2.1), a.2.2.2)
        invFun := fun ⟨w, sL, sE, x⟩ ↦
          let pL := (finCoordEquiv i hK).symm sL
          let pE := (finCoordEquiv i hK).symm sE
          (pL.1, pE.1, (w, pL.2, pE.2, x))
        left_inv := fun ⟨sL0, sE0, ⟨w, sL', sE', x⟩⟩ ↦ by
          simp [(finCoordEquiv i hK).symm_apply_apply]
        right_inv := fun ⟨w, sL, sE, x⟩ ↦ by simp [(finCoordEquiv i hK).apply_symm_apply] }
    have h1 : ∑ st : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin k0 → AllowedInput K B),
        π0 st = 1 := pmf_sum_coe π0
    rw [← Fintype.sum_equiv eSt (fun p ↦ π0 (eSt p)) (fun st ↦ π0 st) (fun _ ↦ rfl)] at h1
    simp_rw [Fintype.sum_prod_type] at h1
    have h2 : ∑ sL0 : Fin K, ∑ sE0 : Fin K, ∑ a : PreState, π0 (eSt (sL0, sE0, a)) =
        ∑ a : PreState, wPre a := by
      have hterm : ∀ (sL0 sE0 : Fin K) (a : PreState),
          π0 (eSt (sL0, sE0, a)) = π0 (a.1, a.2.1.1, a.2.2.1.1, a.2.2.2) := fun sL0 sE0 a ↦
        hπ0_indep a sL0 sE0
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc (K : ℝ≥0∞) (K : ℝ≥0∞), Finset.mul_sum]
    exact h2.symm.trans h1
  let spliceHist : PreState → ∀ (m : ℕ), m ≤ L →
      (Fin m → AllowedInput K B × Bool × Bool) →
      (Fin (k0 + m) → AllowedInput K B × Bool × Bool) :=
    fun a m hm tr u ↦
      if hu : u.val < k0 then
        let t' : Fin (ℓ * L) := ⟨u.val, hu.trans_le hk0⟩
        let u0 : Fin k0 := ⟨u.val, hu⟩
        (a.2.2.2 u0, bbpOutput (a.2.1.1 (bbpBlockIdx hL t')) (a.2.2.2 u0).1,
          bbpOutput (a.2.2.1.1 (bbpBlockIdx hL t')) (a.2.2.2 u0).1)
      else
        tr ⟨u.val - k0, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hu) u.isLt⟩
  let prefW : PreState → ∀ (m : ℕ), m ≤ L →
      (Fin m → AllowedInput K B × Bool × Bool) → ℝ≥0∞ :=
    fun a m hm tr ↦ ∏ r : Fin m,
      C.encoder ⟨k0 + r.val, by
        have := Nat.add_lt_add_left (r.isLt.trans_le hm) k0; exact this.trans_le hkMax⟩
        a.1 (spliceHist a r.val (r.isLt.trans_le hm).le
          (fun u ↦ tr ⟨u.val, u.isLt.trans r.isLt⟩))
        (tr r).1
  let Q : ∀ (m : ℕ), m ≤ L → (Fin m → AllowedInput K B × Bool × Bool) → ℝ≥0∞ :=
    fun m hm tr ↦ ∑ a : PreState, wPre a * prefW a m hm tr
  have hprefW_succ : ∀ a m (hm : m + 1 ≤ L) tr (z : AllowedInput K B × Bool × Bool),
      prefW a (m + 1) hm (Fin.snoc tr z) =
        prefW a m (Nat.le_of_lt hm) tr *
          C.encoder ⟨k0 + m, (Nat.add_lt_add_left hm k0).trans_le hkMax⟩ a.1
            (spliceHist a m (Nat.le_of_lt hm) tr) z.1 := fun a m hm tr z ↦ by
    let sn : Fin (m + 1) → AllowedInput K B × Bool × Bool :=
      Fin.snoc (α := fun _ ↦ AllowedInput K B × Bool × Bool) tr z
    rw [show prefW a (m + 1) hm sn =
        (∏ r : Fin m, C.encoder ⟨k0 + r.val, _⟩ a.1
          (spliceHist a r.val (r.isLt.trans_le (Nat.le_of_lt hm)).le
            (fun u ↦ sn ⟨u.val, u.isLt.trans (Nat.lt_succ_of_lt r.isLt)⟩))
          (sn r.castSucc).1) *
        C.encoder ⟨k0 + m, _⟩ a.1
          (spliceHist a m (Nat.le_of_lt hm) (fun u ↦ sn u.castSucc))
          (sn (Fin.last m)).1 from Fin.prod_univ_castSucc _]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp only [sn]
      rw [show (fun u : Fin r.val ↦
          Fin.snoc (α := fun _ ↦ AllowedInput K B × Bool × Bool) tr z
            ⟨u.val, u.isLt.trans (Nat.lt_succ_of_lt r.isLt)⟩) =
        fun u : Fin r.val ↦ tr ⟨u.val, u.isLt.trans r.isLt⟩ from
        funext fun u ↦ Fin.snoc_castSucc (α := fun _ ↦ AllowedInput K B × Bool × Bool)
          z tr ⟨u.val, u.isLt.trans r.isLt⟩,
        Fin.snoc_castSucc (α := fun _ ↦ AllowedInput K B × Bool × Bool) z tr r]
    · dsimp only [sn]
      rw [show (fun u : Fin m ↦
          Fin.snoc (α := fun _ ↦ AllowedInput K B × Bool × Bool) tr z u.castSucc) = tr from
        funext fun u ↦ Fin.snoc_castSucc (α := fun _ ↦ AllowedInput K B × Bool × Bool) z tr u,
        Fin.snoc_last (α := fun _ ↦ AllowedInput K B × Bool × Bool) z tr]
  have hQ0 : ∀ hist, Q 0 (Nat.zero_le L) hist = 1 := fun hist ↦ by
    simp [Q, prefW, hwPre_sum]
  have hQ_le : ∀ m hm hist, Q m hm hist ≤ 1 := fun m hm hist ↦ by
    calc Q m hm hist
        ≤ ∑ a : PreState, wPre a * 1 := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (Finset.prod_le_one fun r _ ↦ PMF.coe_le_one _ _) zero_le
      _ = 1 := by simp [hwPre_sum]
  have hQ_sum : ∀ m (hm : m + 1 ≤ L) hist (y0 : Bool × Bool),
      ∑ x : AllowedInput K B, Q (m + 1) hm (Fin.snoc hist (x, y0)) =
        Q m (Nat.le_of_lt hm) hist := fun m hm hist y0 ↦ by
    simp_rw [Q, hprefW_succ, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum, pmf_sum_coe, mul_one]
  have hQ_indep : ∀ m (hm : m + 1 ≤ L) hist x y₁ y₂,
      Q (m + 1) hm (Fin.snoc hist (x, y₁)) = Q (m + 1) hm (Fin.snoc hist (x, y₂)) :=
    fun m hm hist x y₁ y₂ ↦ by simp_rw [Q, hprefW_succ]
  let P : CausalJointInput K L B :=
    kuhnTelescopingPMF xDefault (false, false) Q hQ_le hQ_sum
  refine ⟨P, PMF.ext fun ⟨sL0, sE0, xB⟩ ↦ ?_⟩
  let projMax : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin kMax → AllowedInput K B) →
      Fin K × Fin K × (Fin L → AllowedInput K B) :=
    fun st ↦ (st.2.1 i, st.2.2.1 i, fun j : Fin L ↦
      st.2.2.2 ⟨k0 + j.val, Nat.add_lt_add_left j.isLt k0⟩)
  have hflat_val : ∀ j : Fin L, (bbpFlatIdx i j).val = k0 + j.val := fun j ↦ by
    rw [bbpFlatIdx_def]
    change j.val + L * i.val = i.val * L + j.val
    ring
  have hcomp_proj :
      (fun ω : BBPSample M K ℓ L B ↦
        (ω.sL i, ω.sE i, fun j : Fin L ↦ ω.x (bbpFlatIdx i j))) =
      projMax ∘
        fun ω : BBPSample M K ℓ L B ↦
          (ω.w, ω.sL, ω.sE, fun u : Fin kMax ↦ ω.x ⟨u.val, u.isLt.trans_le hkMax⟩) := by
    funext ω
    refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
    exact congrArg ω.x (Fin.ext (hflat_val j))
  rw [hcomp_proj, ← PMF.map_comp]
  change (πMax.map projMax) (sL0, sE0, xB) = blockJointPMF hK P (sL0, sE0, xB)
  let mkSt : PreState →
      {st : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin kMax → AllowedInput K B) //
        projMax st = (sL0, sE0, xB)} := fun a ↦
    ⟨(a.1, Function.update a.2.1.1 i sL0, Function.update a.2.2.1.1 i sE0,
      fun u : Fin kMax ↦ if hu : u.val < k0 then a.2.2.2 ⟨u.val, hu⟩
        else xB ⟨u.val - k0, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hu) u.isLt⟩),
      by
        ext1
        · simp [projMax]
        · ext1
          · simp [projMax]
          · funext j; simp [projMax]⟩
  let eFib : PreState ≃
      {st : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) × (Fin kMax → AllowedInput K B) //
        projMax st = (sL0, sE0, xB)} :=
    { toFun := mkSt
      invFun := fun ⟨st, _⟩ ↦
        (st.1, ⟨Function.update st.2.1 i ⟨0, hK⟩, Function.update_self _ _ _⟩,
          ⟨Function.update st.2.2.1 i ⟨0, hK⟩, Function.update_self _ _ _⟩,
          fun u : Fin k0 ↦ st.2.2.2 ⟨u.val, u.isLt.trans (Nat.lt_add_of_pos_right hL)⟩)
      left_inv := fun a ↦ by
        rcases a with ⟨w, sL', sE', xPre⟩
        ext1
        · rfl
        · ext1
          · ext j; by_cases hj : j = i <;> simp [hj, sL'.2, mkSt]
          · ext1
            · ext j; by_cases hj : j = i <;> simp [hj, sE'.2, mkSt]
            · funext u; simp [mkSt, u.isLt]
      right_inv := fun ⟨⟨w, sL, sE, x⟩, h⟩ ↦ by
        have hsL : sL i = sL0 := congrArg Prod.fst h
        have hsE : sE i = sE0 := congrArg (fun z ↦ z.2.1) h
        have hx : ∀ j : Fin L, x ⟨k0 + j.val, Nat.add_lt_add_left j.isLt k0⟩ = xB j :=
          congrFun (congrArg (fun z ↦ z.2.2) h)
        refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · ext j; by_cases hj : j = i <;> simp [hj, hsL, mkSt]
        · ext j; by_cases hj : j = i <;> simp [hj, hsE, mkSt]
        · funext u
          by_cases hu : u.val < k0
          · simp [mkSt, hu]
          · simp only [mkSt, hu, ↓reduceDIte]
            rw [← hx ⟨u.val - k0, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hu) u.isLt⟩]
            exact congrArg x (Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hu))) }
  rw [PMF.map_apply, tsum_fintype]
  have hfilter :
      (∑ st ∈ Finset.univ.filter (fun st ↦ (sL0, sE0, xB) = projMax st), πMax st) =
      ∑ a : PreState, πMax (mkSt a).1 := by
    refine (Finset.sum_bij (fun a _ ↦ (mkSt a).1) ?_ ?_ ?_ ?_).symm
    · exact fun a _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (mkSt a).2.symm⟩
    · exact fun _ _ _ _ h ↦ eFib.injective (Subtype.ext h)
    · intro st hst
      obtain ⟨a, ha⟩ := eFib.surjective ⟨st, (Finset.mem_filter.1 hst).2.symm⟩
      exact ⟨a, Finset.mem_univ _, congrArg Subtype.val ha⟩
    · exact fun _ _ ↦ rfl
  refine Eq.trans (b := ∑ a : PreState, πMax (mkSt a).1) ?_ ?_
  · rw [← hfilter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun st _ ↦ by split_ifs <;> rfl
  have hπMax_eq : ∀ a : PreState, πMax (mkSt a).1 =
      (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ * (wPre a *
        prefW a L le_rfl (fun j : Fin L ↦
          (xB j, bbpOutput sL0 (xB j).1, bbpOutput sE0 (xB j).1))) := fun a ↦ by
    have hsplit : πMax (mkSt a).1 =
        π0 (a.1, Function.update a.2.1.1 i sL0, Function.update a.2.2.1.1 i sE0, a.2.2.2) *
          prefW a L le_rfl (fun j : Fin L ↦
            (xB j, bbpOutput sL0 (xB j).1, bbpOutput sE0 (xB j).1)) := by
      simp only [πMax, π0, mkSt, map_prefix_codeJointPMF hM hK hL C kMax hkMax,
        map_prefix_codeJointPMF hM hK hL C k0 hk0]
      rw [Fin.prod_univ_add (a := k0) (b := L), ← mul_assoc]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        simp only [Fin.val_castAdd, u.isLt, ↓reduceDIte]
        congr 2; funext r
        simp [r.isLt.trans u.isLt]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hnot : ¬ k0 + j.val < k0 := Nat.not_lt.2 (Nat.le_add_right k0 j.val)
        simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
        congr 2; funext r
        by_cases hr : r.val < k0
        · simp [spliceHist, hr, Function.update_of_ne (hblock_ne r.val hr)]
        · have hr' : r.val - k0 < j.val := by omega
          have hblk : bbpBlockIdx hL ⟨r.val, by omega⟩ = i := by
            ext; rw [bbpBlockIdx_def]
            change r.val / L = i.val
            have h1 : k0 + (r.val - k0) = r.val := Nat.add_sub_cancel' (Nat.le_of_not_lt hr)
            have hr_eq : r.val = L * i.val + (r.val - k0) :=
              h1.symm.trans (congrArg (· + (r.val - k0)) (Nat.mul_comm i.val L))
            exact (congrArg (· / L) hr_eq).trans
              (by rw [Nat.mul_add_div hL, Nat.div_eq_of_lt (hr'.trans j.isLt), add_zero])
          simp [spliceHist, hr, hblk]
    rw [hsplit, hπ0_indep a sL0 sE0]
    simp only [wPre]
    have hinv := ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hK.ne') (ENNReal.natCast_ne_top K)
    calc π0 (a.1, a.2.1.1, a.2.2.1.1, a.2.2.2) *
          prefW a L le_rfl (fun j : Fin L ↦
            (xB j, bbpOutput sL0 (xB j).1, bbpOutput sE0 (xB j).1))
        = ((K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)) * ((K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)) *
            (π0 (a.1, a.2.1.1, a.2.2.1.1, a.2.2.2) *
              prefW a L le_rfl (fun j : Fin L ↦
                (xB j, bbpOutput sL0 (xB j).1, bbpOutput sE0 (xB j).1))) := by
          rw [hinv, one_mul, one_mul]
      _ = _ := by ring
  simp_rw [hπMax_eq, ← Finset.mul_sum]
  rw [blockJointPMF_apply]
  congr 1
  exact (kuhnTelescopingPMF_prod_eq xDefault (false, false) Q hQ0 hQ_le hQ_sum hQ_indep xB
    (fun j ↦ (bbpOutput sL0 (xB j).1, bbpOutput sE0 (xB j).1)) L le_rfl).symm

/-- Every single-block normalized conditional output entropy `blockLegitEntropy hK P / L` is
at most `1`. -/
theorem bddAbove_range_blockLegitEntropy (K L : ℕ) (B : ℝ) (hK : 0 < K) :
    BddAbove (Set.range fun P : CausalJointInput K L B ↦ blockLegitEntropy hK P / (L : ℝ)) := by
  refine ⟨1, fun y ⟨P, hy⟩ ↦ ?_⟩
  subst hy
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [blockLegitEntropy_def]
  · rw [div_le_one (by positivity), blockLegitEntropy_def]
    calc ∑ j : Fin L, bitCondEntropyRV
          (fun st : Fin K × Fin K × (Fin L → AllowedInput K B) ↦ bbpOutput st.1 (st.2.2 j).1)
          (fun st ↦ (st.1, fun u : Fin j.val ↦
            bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1))
          (blockJointPMF hK P).toMeasure
        ≤ ∑ _j : Fin L, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          refine (bitCondEntropyRV_le_bitEntropyRV Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aemeasurable).trans ?_
          simpa [Fintype.card_bool] using bitEntropyRV_le_logb_card
            (fun st : Fin K × Fin K × (Fin L → AllowedInput K B) ↦ bbpOutput st.1 (st.2.2 j).1)
            (blockJointPMF hK P).toMeasure Measurable.of_discrete.aemeasurable
      _ = (L : ℝ) := by simp

/-- Single-code upper bound on `H(Y^{(l),n} | S^{(l),\ell})` by `(ℓ * L) * C_e`. -/
theorem bitCondEntropyRV_sampleYL_le_equivocationUpperBound {M K ℓ L : ℕ} {B : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) :
    bitCondEntropyRV (sampleYL hL) (·.sL) (codeMeasure hM hK hL C) ≤
      ((ℓ * L : ℕ) : ℝ) * equivocationUpperBound K L B hK := by
  let μ := codeMeasure hM hK hL C
  let e : (Fin (ℓ * L) → Bool) ≃ᵐ (Fin ℓ → Fin L → Bool) :=
    { toFun := fun y i j ↦ y (bbpFlatIdx i j)
      invFun := fun z t ↦ z (bbpBlockIdx hL t) (bbpStepIdx hL t)
      left_inv := fun y ↦ funext fun t ↦ congrArg y <| Fin.ext <| by
        rw [bbpFlatIdx_def]
        change t.val % L + L * (t.val / L) = t.val
        exact (Nat.add_comm (t.val % L) (L * (t.val / L))).trans (Nat.div_add_mod t.val L)
      right_inv := fun z ↦ funext fun i ↦ funext fun j ↦ by simp
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  let YL_blk : Fin ℓ → BBPSample M K ℓ L B → Fin L → Bool :=
    fun i ω j ↦ bbpOutput (ω.sL i) (ω.x (bbpFlatIdx i j)).1
  have hcomp_YL : (fun ω (i : Fin ℓ) ↦ YL_blk i ω) = e ∘ sampleYL hL := by
    funext ω i j
    simp [e, YL_blk, sampleYL_def]
  have h1 : bitCondEntropyRV (sampleYL hL) (·.sL) μ ≤
      ∑ i : Fin ℓ, bitCondEntropyRV (YL_blk i) (·.sL) μ := by
    rw [bitCondEntropyRV_def,
      ← condEntropyRVReal_comp_equiv_left e Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable,
      ← hcomp_YL, ← bitCondEntropyRV_def]
    exact bitCondEntropyRV_pi_le_sum (fun _ ↦ Measurable.of_discrete.aemeasurable)
      Measurable.of_discrete.aemeasurable
  have h2 : ∀ i : Fin ℓ,
      bitCondEntropyRV (YL_blk i) (·.sL) μ ≤ (L : ℝ) * equivocationUpperBound K L B hK := by
    intro i
    have hproj : bitCondEntropyRV (YL_blk i) (·.sL) μ ≤
        bitCondEntropyRV (YL_blk i) (fun ω ↦ ω.sL i) μ :=
      bitCondEntropyRV_le_comp_right Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable (h := fun sL : Fin ℓ → Fin K ↦ sL i)
        Measurable.of_discrete
    have hchain := bitCondEntropyRV_pi_eq_sum (U := fun j ω ↦ YL_blk i ω j)
      (V := fun ω ↦ ω.sL i) (P := μ) (fun _ ↦ Measurable.of_discrete.aemeasurable)
      Measurable.of_discrete.aemeasurable
    obtain ⟨P_i, hP_i⟩ := exists_causalJointInput_block_marginal hM hK hL C i
    let φ : BBPSample M K ℓ L B → Fin K × Fin K × (Fin L → AllowedInput K B) :=
      fun ω ↦ (ω.sL i, ω.sE i, fun j ↦ ω.x (bbpFlatIdx i j))
    have hφ : μ.map φ = (blockJointPMF hK P_i).toMeasure := by
      dsimp only [μ]
      rw [codeMeasure_def, PMF.toMeasure_map _ _ Measurable.of_discrete, hP_i]
    have hblk : ∑ j : Fin L, bitCondEntropyRV (fun ω ↦ YL_blk i ω j)
        (fun ω ↦ (ω.sL i, fun u : Fin j.val ↦
          YL_blk i ω ⟨u.val, u.isLt.trans j.isLt⟩)) μ = blockLegitEntropy hK P_i := by
      rw [blockLegitEntropy_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hφ]
      exact bitCondEntropyRV_comp φ Measurable.of_discrete.aemeasurable
        (fun st ↦ bbpOutput st.1 (st.2.2 j).1)
        (fun st ↦ (st.1, fun u : Fin j.val ↦
          bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1))
        Measurable.of_discrete Measurable.of_discrete
    have hsup : blockLegitEntropy hK P_i / (L : ℝ) ≤ equivocationUpperBound K L B hK := by
      rw [equivocationUpperBound_def]
      exact le_csSup (bddAbove_range_blockLegitEntropy K L B hK) ⟨P_i, rfl⟩
    have hleL : blockLegitEntropy hK P_i ≤ (L : ℝ) * equivocationUpperBound K L B hK := by
      have hLpos : (0 : ℝ) < L := by positivity
      rw [mul_comm, ← div_le_iff₀ hLpos]
      exact hsup
    exact hproj.trans ((hchain.trans hblk).le.trans hleL)
  calc bitCondEntropyRV (sampleYL hL) (·.sL) μ
      ≤ ∑ i : Fin ℓ, bitCondEntropyRV (YL_blk i) (·.sL) μ := h1
    _ ≤ ∑ _i : Fin ℓ, (L : ℝ) * equivocationUpperBound K L B hK :=
        Finset.sum_le_sum fun i _ ↦ h2 i
    _ = ((ℓ * L : ℕ) : ℝ) * equivocationUpperBound K L B hK := by
        simp [Nat.cast_mul, mul_assoc]

/-- Lemma 1: equivocation rate upper bound for any `BBPFeedbackCode`. -/
theorem equivocationRate_le_equivocationUpperBound_add {M K ℓ L : ℕ} {B : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hL : 0 < L) (hℓ : 0 < ℓ) (C : BBPFeedbackCode M K ℓ L B) :
    equivocationRate hM hK hL C ≤ equivocationUpperBound K L B hK +
      (1 + codeErrorProb hM hK hL C * Real.logb 2 M) / ((ℓ * L : ℕ) : ℝ) := by
  let μ := codeMeasure hM hK hL C
  have hden : (0 : ℝ) < ((ℓ * L : ℕ) : ℝ) := by positivity
  have hind := (condEntropyRVReal_eq_shannonEntropyRVReal_iff
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).2
    (codeMeasure_w_sL_indep hM hK hL C)
  have h1 : bitCondEntropyRV (·.w) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ ≤
      bitCondEntropyRV (·.w) (·.sL) μ := by
    refine (bitCondEntropyRV_le_bitEntropyRV Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).trans_eq ?_
    rw [bitEntropyRV_def, bitCondEntropyRV_def, hind]
  have h2 := bitCondEntropyRV_le_add_bitCondEntropyRV (U := (·.w)) (Y' := sampleYL hL)
    (V := (·.sL)) (P := μ) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hYL := bitCondEntropyRV_sampleYL_le_equivocationUpperBound hM hK hL C
  have hfano := bitCondEntropyRV_w_le_fano hM hK hL C
  rw [equivocationRate_def]
  calc bitCondEntropyRV (·.w) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ / ((ℓ * L : ℕ) : ℝ)
      ≤ (((ℓ * L : ℕ) : ℝ) * equivocationUpperBound K L B hK +
          (1 + codeErrorProb hM hK hL C * Real.logb 2 M)) / ((ℓ * L : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
    _ = equivocationUpperBound K L B hK +
          (1 + codeErrorProb hM hK hL C * Real.logb 2 M) / ((ℓ * L : ℕ) : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hden.ne']

private lemma one_sub_errorProb_mul_logb_div_le_equivocationUpperBound {M K ℓ L : ℕ} {B : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hL : 0 < L) (hℓ : 0 < ℓ) (C : BBPFeedbackCode M K ℓ L B) :
    (1 - codeErrorProb hM hK hL C) * (Real.logb 2 M / ((ℓ * L : ℕ) : ℝ)) ≤
      equivocationUpperBound K L B hK + 1 / ((ℓ * L : ℕ) : ℝ) := by
  let μ := codeMeasure hM hK hL C
  have hden : (0 : ℝ) < ((ℓ * L : ℕ) : ℝ) := by positivity
  have hind := (condEntropyRVReal_eq_shannonEntropyRVReal_iff
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).2
    (codeMeasure_w_sL_indep hM hK hL C)
  have hW : Real.logb 2 M = bitCondEntropyRV (·.w) (·.sL) μ := by
    rw [← bitEntropyRV_w hM hK hL C, bitEntropyRV_def, bitCondEntropyRV_def, hind]
  have hchain := bitCondEntropyRV_le_add_bitCondEntropyRV (U := (·.w)) (Y' := sampleYL hL)
    (V := (·.sL)) (P := μ) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hYL := bitCondEntropyRV_sampleYL_le_equivocationUpperBound hM hK hL C
  have hfano := bitCondEntropyRV_w_le_fano hM hK hL C
  have hnum : (1 - codeErrorProb hM hK hL C) * Real.logb 2 M ≤
      ((ℓ * L : ℕ) : ℝ) * equivocationUpperBound K L B hK + 1 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hnum hden.le
  rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hden.ne'] at hdiv
  exact hdiv

private lemma exists_nat_inv_mul_le {L : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) (ℓ₀ : ℕ) :
    ∃ ℓ ≥ ℓ₀, 0 < ℓ ∧ 1 / ((ℓ * L : ℕ) : ℝ) ≤ ε := by
  let ℓ := max ℓ₀ (Nat.ceil (1 / ε) + 1)
  refine ⟨ℓ, le_max_left _ _, Nat.lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _), ?_⟩
  have hℓ_ceil : 1 / ε ≤ (ℓ : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (Nat.le_succ _).trans (le_max_right ℓ₀ (Nat.ceil (1 / ε) + 1)))
  have hmul : 1 / ε ≤ ((ℓ * L : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hℓ_ceil.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hL))
  rw [div_le_iff₀ hε] at hmul
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma le_of_feedback_asymptotic {K L : ℕ} {B R target : ℝ} (hR0 : 0 ≤ R)
    (hK : 0 < K) (hL : 0 < L)
    (hbound : ∀ (hK' : 0 < K) (hL' : 0 < L) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ ℓ ≥ 1, ∃ (M : ℕ) (hM : 0 < M) (C : BBPFeedbackCode M K ℓ L B),
        R ≤ Real.logb 2 M / ((ℓ * L : ℕ) : ℝ) ∧
        codeErrorProb hM hK' hL' C ≤ ε ∧
        1 / ((ℓ * L : ℕ) : ℝ) ≤ ε ∧
        (1 - codeErrorProb hM hK' hL' C) * (Real.logb 2 M / ((ℓ * L : ℕ) : ℝ)) ≤
          target + 1 / ((ℓ * L : ℕ) : ℝ)) :
    R ≤ target := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min (1 / 2) (δ / (R + 1))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε_R : ε * (R + 1) ≤ δ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq
      (div_mul_cancel₀ _ (by linarith))
  obtain ⟨ℓ, hℓ1, M, hM, C, hRM, hPe, hinv, hup⟩ := hbound hK hL ε hε (min_le_left _ _)
  have h1mPe_le : (1 - ε) * R ≤
      (1 - codeErrorProb hM hK hL C) * (Real.logb 2 M / ((ℓ * L : ℕ) : ℝ)) :=
    mul_le_mul (by linarith) hRM hR0 (by linarith [min_le_left (1 / 2 : ℝ) (δ / (R + 1))])
  nlinarith

/-- Any achievable secrecy rate is bounded above by `equivocationUpperBound`. -/
theorem isAchievableSecrecyRate_le_equivocationUpperBound {K L : ℕ} {B R : ℝ}
    (hR : IsAchievableSecrecyRate K L B R) (hK : 0 < K) :
    R ≤ equivocationUpperBound K L B hK := by
  rw [isAchievableSecrecyRate_def] at hR
  rcases hR with ⟨hR0, _, hL, _, hach⟩
  refine le_of_feedback_asymptotic (B := B) hR0 hK hL fun hK' hL' ε hε _ ↦ ?_
  obtain ⟨ℓ₀, hℓ₀, hcodes⟩ := hach hK' hL' ε hε
  obtain ⟨ℓ, hℓ_ge, hℓ_pos, hinv⟩ := exists_nat_inv_mul_le hL' hε ℓ₀
  obtain ⟨M, hM, C, hRM, hPe, _⟩ := hcodes ℓ hℓ_ge
  exact ⟨ℓ, hℓ_pos, M, hM, C, hRM, hPe, hinv,
    one_sub_errorProb_mul_logb_div_le_equivocationUpperBound hM hK' hL' hℓ_pos C⟩

/-- The set of achievable secrecy rates is bounded above. -/
theorem bddAbove_isAchievableSecrecyRate {K L : ℕ} (hK : 0 < K) (_hL : 0 < L) {B : ℝ}
    (_hB : 0 ≤ B) : BddAbove {R : ℝ | IsAchievableSecrecyRate K L B R} :=
  ⟨equivocationUpperBound K L B hK, fun _ hR ↦
    isAchievableSecrecyRate_le_equivocationUpperBound hR hK⟩

/-- `eq:RelessCe`: secrecy capacity with feedback is upper bounded by `equivocationUpperBound`. -/
theorem secrecyCapacity_le_equivocationUpperBound {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {B : ℝ}
    (hB : 0 ≤ B) : secrecyCapacity K L B ≤ equivocationUpperBound K L B hK := by
  rw [secrecyCapacity_def]
  exact csSup_le ⟨0, isAchievableSecrecyRate_zero hK hL hB⟩ fun _ hR ↦
    isAchievableSecrecyRate_le_equivocationUpperBound hR hK

/-! ### Equivalence `C_e = C` and Main-Channel Converse -/

/-- Averaging out eavesdropper feedback from any `CausalJointInput` produces a `CausalLegitInput`
with the exact same `(S^{(l)}, X^L)` marginal and the exact same `blockLegitEntropy`. -/
theorem exists_causalLegitInput_same_legitMarginal {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalJointInput K L B) :
    ∃ P' : CausalLegitInput K L B,
      (blockJointPMF hK (embedLegit P')).map (fun st ↦ (st.1, st.2.2)) =
        (blockJointPMF hK P).map (fun st ↦ (st.1, st.2.2)) ∧
      blockLegitEntropy hK P = blockLegitEntropy hK (embedLegit P') := by
  by_cases hL : 0 < L
  · let xDefault : AllowedInput K B :=
      (P ⟨0, hL⟩ (fun r ↦ False.elim (Nat.not_lt_zero _ r.isLt))).support_nonempty.some
    let liftHist : Fin K → ∀ (m : ℕ), (Fin m → AllowedInput K B × Bool) →
        (Fin m → AllowedInput K B × Bool × Bool) :=
      fun sE _ hist u ↦ ((hist u).1, (hist u).2, bbpOutput sE (hist u).1.1)
    let prefJ : Fin K → ∀ (m : ℕ), m ≤ L → (Fin m → AllowedInput K B × Bool) → ℝ≥0∞ :=
      fun sE m hm hist ↦ ∏ r : Fin m,
        P ⟨r.val, r.isLt.trans_le hm⟩
          (liftHist sE r.val (fun u ↦ hist ⟨u.val, u.isLt.trans r.isLt⟩)) (hist r).1
    let Q : ∀ (m : ℕ), m ≤ L → (Fin m → AllowedInput K B × Bool) → ℝ≥0∞ :=
      fun m hm hist ↦ ∑ sE : Fin K, (K : ℝ≥0∞)⁻¹ * prefJ sE m hm hist
    have hprefJ_succ : ∀ sE m (hm : m + 1 ≤ L) hist (z : AllowedInput K B × Bool),
        prefJ sE (m + 1) hm (Fin.snoc hist z) =
          prefJ sE m (Nat.le_of_lt hm) hist *
            P ⟨m, hm⟩ (liftHist sE m hist) z.1 := fun sE m hm hist z ↦ by
      let sn : Fin (m + 1) → AllowedInput K B × Bool :=
        Fin.snoc (α := fun _ ↦ AllowedInput K B × Bool) hist z
      rw [show prefJ sE (m + 1) hm sn =
          (∏ r : Fin m, P ⟨r.val, r.isLt.trans_le (Nat.le_of_lt hm)⟩
            (liftHist sE r.val
              (fun u ↦ sn ⟨u.val, u.isLt.trans (Nat.lt_succ_of_lt r.isLt)⟩))
            (sn r.castSucc).1) *
          P ⟨m, hm⟩ (liftHist sE m (fun u ↦ sn u.castSucc))
            (sn (Fin.last m)).1 from Fin.prod_univ_castSucc _]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        dsimp only [sn]
        rw [show (fun u : Fin r.val ↦
            Fin.snoc (α := fun _ ↦ AllowedInput K B × Bool) hist z
              ⟨u.val, u.isLt.trans (Nat.lt_succ_of_lt r.isLt)⟩) =
          fun u : Fin r.val ↦ hist ⟨u.val, u.isLt.trans r.isLt⟩ from
          funext fun u ↦ Fin.snoc_castSucc (α := fun _ ↦ AllowedInput K B × Bool)
            z hist ⟨u.val, u.isLt.trans r.isLt⟩,
          Fin.snoc_castSucc (α := fun _ ↦ AllowedInput K B × Bool) z hist r]
      · dsimp only [sn]
        rw [show (fun u : Fin m ↦
            Fin.snoc (α := fun _ ↦ AllowedInput K B × Bool) hist z u.castSucc) = hist from
          funext fun u ↦ Fin.snoc_castSucc (α := fun _ ↦ AllowedInput K B × Bool) z hist u,
          Fin.snoc_last (α := fun _ ↦ AllowedInput K B × Bool) z hist]
    have hQ0 : ∀ hist, Q 0 (Nat.zero_le L) hist = 1 := fun hist ↦ by
      simp [Q, prefJ, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hK.ne') (ENNReal.natCast_ne_top _)]
    have hQ_le : ∀ m hm hist, Q m hm hist ≤ 1 := fun m hm hist ↦ by
      calc Q m hm hist
          ≤ ∑ _sE : Fin K, (K : ℝ≥0∞)⁻¹ * 1 := Finset.sum_le_sum fun sE _ ↦
            mul_le_mul_of_nonneg_left (Finset.prod_le_one fun r _ ↦ PMF.coe_le_one _ _) zero_le
        _ = 1 := by
            simp [Finset.sum_const, nsmul_eq_mul,
              ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hK.ne') (ENNReal.natCast_ne_top _)]
    have hQ_sum : ∀ m (hm : m + 1 ≤ L) hist (y0 : Bool),
        ∑ x : AllowedInput K B, Q (m + 1) hm (Fin.snoc hist (x, y0)) =
          Q m (Nat.le_of_lt hm) hist := fun m hm hist y0 ↦ by
      classical
      simp_rw [Q, hprefJ_succ, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sE _ ↦ ?_
      rw [← Finset.mul_sum, pmf_sum_coe, mul_one]
    have hQ_indep : ∀ m (hm : m + 1 ≤ L) hist x y₁ y₂,
        Q (m + 1) hm (Fin.snoc hist (x, y₁)) = Q (m + 1) hm (Fin.snoc hist (x, y₂)) :=
      fun m hm hist x y₁ y₂ ↦ by simp_rw [Q, hprefJ_succ]
    let P' : CausalLegitInput K L B := kuhnTelescopingPMF xDefault false Q hQ_le hQ_sum
    have hmarg : (blockJointPMF hK (embedLegit P')).map (fun st ↦ (st.1, st.2.2)) =
        (blockJointPMF hK P).map (fun st ↦ (st.1, st.2.2)) := by
      refine PMF.ext fun ⟨sL, x⟩ ↦ ?_
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      simp_rw [Fintype.sum_prod_type]
      have hsplit : ∀ (Q_in : CausalJointInput K L B),
          (∑ sL' : Fin K, ∑ sE : Fin K, ∑ x' : Fin L → AllowedInput K B,
            if (sL, x) = (sL', x') then blockJointPMF hK Q_in (sL', sE, x') else 0) =
          ∑ sE : Fin K, blockJointPMF hK Q_in (sL, sE, x) := fun Q_in ↦ by
        rw [Finset.sum_eq_single sL]
        · rw [Finset.sum_comm, Finset.sum_eq_single x]
          · simp
          · exact fun x' _ hx' ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦
              absurd (congrArg Prod.snd h).symm hx'
          · exact fun h ↦ False.elim (h (Finset.mem_univ _))
        · exact fun sL' _ hsL' ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h).symm hsL'
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      refine Eq.trans (by convert hsplit (embedLegit P'))
        (Eq.trans ?_ (by convert (hsplit P).symm))
      simp_rw [blockJointPMF_apply]
      have hP'_indep : ∀ sE : Fin K,
          ∏ j : Fin L, (embedLegit P') j (blockHistory sL sE x j) (x j) =
            Q L le_rfl (fun j : Fin L ↦ (x j, bbpOutput sL (x j).1)) := fun sE ↦ by
        exact kuhnTelescopingPMF_prod_eq xDefault false Q hQ0 hQ_le hQ_sum hQ_indep x
          (fun j ↦ bbpOutput sL (x j).1) L le_rfl
      simp_rw [hP'_indep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc (K : ℝ≥0∞), ← mul_assoc (K : ℝ≥0∞),
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hK.ne') (ENNReal.natCast_ne_top _), one_mul]
      simp_rw [mul_assoc ((K : ℝ≥0∞)⁻¹)]
      rw [← Finset.mul_sum]
      congr 1
    refine ⟨P', hmarg, ?_⟩
    rw [blockLegitEntropy_def, blockLegitEntropy_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlaw : ((blockJointPMF hK (embedLegit P')).toMeasure).map (fun st ↦ (st.1, st.2.2)) =
        ((blockJointPMF hK P).toMeasure).map (fun st ↦ (st.1, st.2.2)) := by
      rw [PMF.toMeasure_map _ _ Measurable.of_discrete,
        PMF.toMeasure_map _ _ Measurable.of_discrete, hmarg]
    have hcomp1 := bitCondEntropyRV_comp (μ := (blockJointPMF hK P).toMeasure)
      (fun st : Fin K × Fin K × (Fin L → AllowedInput K B) ↦ (st.1, st.2.2))
      Measurable.of_discrete.aemeasurable
      (fun p : Fin K × (Fin L → AllowedInput K B) ↦ bbpOutput p.1 (p.2 j).1)
      (fun p ↦ (p.1, fun u : Fin j.val ↦ bbpOutput p.1 (p.2 ⟨u.val, u.isLt.trans j.isLt⟩).1))
      Measurable.of_discrete Measurable.of_discrete
    have hcomp2 := bitCondEntropyRV_comp (μ := (blockJointPMF hK (embedLegit P')).toMeasure)
      (fun st : Fin K × Fin K × (Fin L → AllowedInput K B) ↦ (st.1, st.2.2))
      Measurable.of_discrete.aemeasurable
      (fun p : Fin K × (Fin L → AllowedInput K B) ↦ bbpOutput p.1 (p.2 j).1)
      (fun p ↦ (p.1, fun u : Fin j.val ↦ bbpOutput p.1 (p.2 ⟨u.val, u.isLt.trans j.isLt⟩).1))
      Measurable.of_discrete Measurable.of_discrete
    exact (hcomp1.trans (congrArg _ hlaw.symm)).trans hcomp2.symm
  · obtain rfl : L = 0 := Nat.eq_zero_of_not_pos hL
    let P' : CausalLegitInput K 0 B := fun j ↦ absurd j.isLt (Nat.not_lt_zero _)
    have heq : embedLegit P' = P := by funext j; exact absurd j.isLt (Nat.not_lt_zero _)
    exact ⟨P', by rw [heq], by rw [heq]⟩

/-- Equivalence `C_e = C` (`equivocationUpperBound = mainInfoCapacity`): eavesdropper feedback
does not increase the single-block conditional entropy bound. -/
theorem equivocationUpperBound_eq_mainInfoCapacity (K L : ℕ) (B : ℝ) (hK : 0 < K)
    (_hL : 0 < L) (hB : 0 ≤ B) :
    equivocationUpperBound K L B hK = mainInfoCapacity K L B hK := by
  let P0 : CausalLegitInput K L B := fun _ _ ↦ PMF.pure (zeroAllowedInput K hB)
  have hne_main : (Set.range fun P : CausalLegitInput K L B ↦
      blockLegitEntropy hK (embedLegit P) / (L : ℝ)).Nonempty := ⟨_, ⟨P0, rfl⟩⟩
  have hne_joint : (Set.range fun P : CausalJointInput K L B ↦
      blockLegitEntropy hK P / (L : ℝ)).Nonempty := ⟨_, ⟨embedLegit P0, rfl⟩⟩
  have hbdd_main : BddAbove (Set.range fun P : CausalLegitInput K L B ↦
      blockLegitEntropy hK (embedLegit P) / (L : ℝ)) := by
    obtain ⟨M, hM⟩ := bddAbove_range_blockLegitEntropy K L B hK
    exact ⟨M, fun y ⟨P, hy⟩ ↦ hy ▸ hM ⟨embedLegit P, rfl⟩⟩
  rw [equivocationUpperBound_def, mainInfoCapacity_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_joint fun y ⟨P, hy⟩ ↦ ?_
    subst hy
    obtain ⟨P', _, hent⟩ := exists_causalLegitInput_same_legitMarginal hK P
    dsimp only
    rw [hent]
    exact le_csSup hbdd_main ⟨P', rfl⟩
  · refine csSup_le hne_main fun y ⟨P, hy⟩ ↦ ?_
    subst hy
    exact le_csSup (bddAbove_range_blockLegitEntropy K L B hK) ⟨embedLegit P, rfl⟩

/-- Any achievable main-channel rate is upper bounded by `mainInfoCapacity`. -/
theorem isAchievableMainRate_le_mainInfoCapacity {K L : ℕ} {B R : ℝ}
    (hR : IsAchievableMainRate K L B R) (hK : 0 < K) :
    R ≤ mainInfoCapacity K L B hK := by
  rw [isAchievableMainRate_def] at hR
  rcases hR with ⟨hR0, _, hL, hB, hach⟩
  rw [← equivocationUpperBound_eq_mainInfoCapacity K L B hK hL hB]
  refine le_of_feedback_asymptotic (B := B) hR0 hK hL fun hK' hL' ε hε _ ↦ ?_
  obtain ⟨ℓ₀, hℓ₀, hcodes⟩ := hach hK' hL' ε hε
  obtain ⟨ℓ, hℓ_ge, hℓ_pos, hinv⟩ := exists_nat_inv_mul_le hL' hε ℓ₀
  obtain ⟨M, hM, C, hRM, hPe⟩ := hcodes ℓ hℓ_ge
  refine ⟨ℓ, hℓ_pos, M, hM, C.toFeedbackCode, hRM, ?_, hinv,
    one_sub_errorProb_mul_logb_div_le_equivocationUpperBound hM hK' hL' hℓ_pos C.toFeedbackCode⟩
  rwa [← mainErrorProb_def]

/-- The set of achievable main-channel rates is bounded above. -/
theorem bddAbove_isAchievableMainRate {K L : ℕ} (hK : 0 < K) (_hL : 0 < L) {B : ℝ}
    (_hB : 0 ≤ B) : BddAbove {R : ℝ | IsAchievableMainRate K L B R} :=
  ⟨mainInfoCapacity K L B hK, fun _ hR ↦ isAchievableMainRate_le_mainInfoCapacity hR hK⟩

/-- Main-channel operational capacity is upper bounded by `mainInfoCapacity`. -/
theorem mainChannelCapacity_le_mainInfoCapacity {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {B : ℝ}
    (hB : 0 ≤ B) : mainChannelCapacity K L B ≤ mainInfoCapacity K L B hK := by
  rw [mainChannelCapacity_def]
  exact csSup_le ⟨0, isAchievableMainRate_zero hK hL hB⟩ fun _ hR ↦
    isAchievableMainRate_le_mainInfoCapacity hR hK

/-- Secrecy capacity is upper bounded by `mainInfoCapacity` (`\label{eq:RelessC}` converse). -/
theorem secrecyCapacity_le_mainInfoCapacity {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {B : ℝ}
    (hB : 0 ≤ B) : secrecyCapacity K L B ≤ mainInfoCapacity K L B hK :=
  (secrecyCapacity_le_equivocationUpperBound hK hL hB).trans_eq
    (equivocationUpperBound_eq_mainInfoCapacity K L B hK hL hB)

/-! ### Universal Feedback Secrecy Converse -/

private lemma bin_sum_mul_log_div_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c = a + b) :
    a * Real.log (c / a) + b * Real.log (c / b) ≤ c * Real.log 2 := by
  subst hc
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp only [zero_mul, zero_add, div_self hb0, Real.log_one, mul_zero]
      exact mul_nonneg hb (Real.log_pos (by norm_num)).le
  by_cases hb0 : b = 0
  · subst hb0
    simp only [zero_mul, add_zero, div_self ha0, Real.log_one, mul_zero]
    exact mul_nonneg ha (Real.log_pos (by norm_num)).le
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hc_pos : 0 < a + b := add_pos ha_pos hb_pos
  have h1m : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  have hbin := Real.binEntropy_le_log_two (p := a / (a + b))
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1m, Real.negMulLog, Real.negMulLog]
    at hbin
  have hmul := mul_le_mul_of_nonneg_left hbin hc_pos.le
  have hid : (a + b) * (-(a / (a + b)) * Real.log (a / (a + b)) +
      -(b / (a + b)) * Real.log (b / (a + b))) =
      a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b) := by
    rw [Real.log_div ha_pos.ne' hc_pos.ne', Real.log_div hb_pos.ne' hc_pos.ne',
      Real.log_div hc_pos.ne' ha_pos.ne', Real.log_div hc_pos.ne' hb_pos.ne']
    field_simp
    ring
  linarith

private lemma codeMeasure_sLi_sEi_apply {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) (i : Fin ℓ) (sL0 sE0 : Fin K) :
    ((codeMeasure hM hK hL C).map fun ω ↦ (ω.sL i, ω.sE i)) {(sL0, sE0)} =
      ((K : ℝ≥0∞) * (K : ℝ≥0∞))⁻¹ := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let f : (Fin ℓ → Fin K) → Fin K := fun s ↦ s i
  have hcoord : ∀ s0 : Fin K, (PMF.uniformFintype (Fin ℓ → Fin K)).map f s0 =
      (PMF.uniformFintype (Fin ℓ → Fin K)).map f ⟨0, hK⟩ := fun s0 ↦ by
    let sw : (Fin ℓ → Fin K) ≃ (Fin ℓ → Fin K) :=
      { toFun := fun s ↦ Function.update s i (Equiv.swap s0 ⟨0, hK⟩ (s i))
        invFun := fun s ↦ Function.update s i (Equiv.swap s0 ⟨0, hK⟩ (s i))
        left_inv := fun s ↦ by ext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun s ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Fintype.sum_equiv sw _ _ fun s ↦ ?_
    have hiff : (s0 = s i) ↔ (⟨0, hK⟩ = Equiv.swap s0 ⟨0, hK⟩ (s i)) := by
      rw [eq_comm (a := (⟨0, hK⟩ : Fin K)), Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      exact eq_comm
    simp only [PMF.uniformFintype_apply, sw, Equiv.coe_fn_mk, f, Function.update_self]
    by_cases h1 : s0 = s i
    · simp only [eq_true h1, eq_true (hiff.mp h1), ↓reduceIte]
    · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ↓reduceIte]
  have hcard : ∀ s0 : Fin K, (PMF.uniformFintype (Fin ℓ → Fin K)).map f s0 = (K : ℝ≥0∞)⁻¹ := by
    have hsum1 : ∑ s0 : Fin K, (PMF.uniformFintype (Fin ℓ → Fin K)).map f s0 = 1 :=
      pmf_sum_coe _
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
    intro s0
    rw [hcoord s0, ← one_mul ((PMF.uniformFintype (Fin ℓ → Fin K)).map f ⟨0, hK⟩),
      ← ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hK.ne') (ENNReal.natCast_ne_top _),
      mul_assoc, hsum1, mul_one]
  rw [codeMeasure_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    show (fun ω : BBPSample M K ℓ L B ↦ (ω.sL i, ω.sE i)) =
      (fun z : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) ↦ (f z.2.1, f z.2.2)) ∘
        (fun ω ↦ (ω.w, ω.sL, ω.sE)) from rfl,
    ← PMF.map_comp, map_wSLSE_codeJointPMF]
  rw [PMF.map_bind]
  have hinner : ∀ w : Fin M,
      ((PMF.uniformFintype (Fin ℓ → Fin K)).bind fun sL ↦
        (PMF.uniformFintype (Fin ℓ → Fin K)).map fun sE ↦ (w, sL, sE)).map
          (fun z ↦ (f z.2.1, f z.2.2)) (sL0, sE0) =
      ((K : ℝ≥0∞) * (K : ℝ≥0∞))⁻¹ := fun w ↦ by
    rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
    have hterm : ∀ sL : Fin ℓ → Fin K,
        (((PMF.uniformFintype (Fin ℓ → Fin K)).map fun sE ↦ (w, sL, sE)).map
          (fun z ↦ (f z.2.1, f z.2.2))) (sL0, sE0) =
        if sL0 = f sL then (K : ℝ≥0∞)⁻¹ else 0 := fun sL ↦ by
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
      by_cases hsL : sL0 = f sL
      · simp only [Function.comp_apply, Prod.mk.injEq, hsL, true_and, ↓reduceIte]
        rw [← hcard sE0, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun sE _ ↦ ?_
        split_ifs <;> rfl
      · simp only [Function.comp_apply, Prod.mk.injEq, hsL, false_and, ↓reduceIte,
          Finset.sum_const_zero]
    simp_rw [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hsum : ∑ sL : Fin ℓ → Fin K,
        ((K : ℝ≥0∞) ^ ℓ)⁻¹ *
          (((PMF.uniformFintype (Fin ℓ → Fin K)).map fun sE ↦ (w, sL, sE)).map
            (fun z ↦ (f z.2.1, f z.2.2))) (sL0, sE0) =
        (K : ℝ≥0∞)⁻¹ * ∑ sL : Fin ℓ → Fin K,
          if sL0 = f sL then ((K : ℝ≥0∞) ^ ℓ)⁻¹ else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sL _ ↦ ?_
      rw [hterm sL]
      split_ifs <;> [exact mul_comm _ _; simp]
    have hcard_sL0 :
        (∑ sL : Fin ℓ → Fin K, if sL0 = f sL then ((K : ℝ≥0∞) ^ ℓ)⁻¹ else 0) =
        (PMF.uniformFintype (Fin ℓ → Fin K)).map f sL0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun sL _ ↦ ?_
      by_cases hsL : sL0 = f sL <;>
        simp [hsL, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_pow]
    rw [hsum, hcard_sL0, hcard sL0,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 hK.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hinner, ← Finset.sum_mul, PMF.uniformFintype_apply, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hM.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- Per-symbol conditional entropy of Bob's output given `(Y_t^{(e)}, S_i^{(l)}, S_i^{(e)})`:
$H(Y_t^{(l)} \mid Y_t^{(e)}, \underline{S}_i^{(l)}, \underline{S}_i^{(e)}) \le 1 - 1/K$. -/
theorem bitCondEntropyRV_bbpOutput_le_one_sub_inv {M K ℓ L : ℕ} {B : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) (t : Fin (ℓ * L)) :
    let i := bbpBlockIdx hL t
    bitCondEntropyRV (fun ω ↦ sampleYL hL ω t)
      (fun ω ↦ (sampleYE hL ω t, ω.sL i, ω.sE i)) (codeMeasure hM hK hL C) ≤ 1 - 1 / (K : ℝ) := by
  intro i
  let μ := codeMeasure hM hK hL C
  let ρ : Measure (Bool × (Bool × Fin K × Fin K)) :=
    μ.map fun ω ↦ (sampleYL hL ω t, (sampleYE hL ω t, ω.sL i, ω.sE i))
  have hsnd_sum : ∀ y : Bool × Fin K × Fin K,
      ρ.snd.real {y} = ρ.real {(false, y)} + ρ.real {(true, y)} := fun y ↦ by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
      show (Prod.snd ⁻¹' ({y} : Set (Bool × Fin K × Fin K)) :
          Set (Bool × Bool × Fin K × Fin K)) =
        {(false, y)} ∪ {(true, y)} by ext ⟨b, y'⟩; cases b <;> simp [eq_comm],
      measure_union (by simp) (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Measure.real, Measure.real]
  have hdiag : ∀ (ye : Bool) (s : Fin K),
      ∑ x : Bool, ρ.real {(x, (ye, s, s))} *
        Real.log (ρ.snd.real {(ye, s, s)} / ρ.real {(x, (ye, s, s))}) = 0 := fun ye s ↦ by
    have hzero : ∀ x : Bool, x ≠ ye → ρ.real {(x, (ye, s, s))} = 0 := fun x hne ↦ by
      have hempty : (fun ω : BBPSample M K ℓ L B ↦
          (sampleYL hL ω t, (sampleYE hL ω t, ω.sL i, ω.sE i))) ⁻¹' {(x, (ye, s, s))} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2 hsL hsE
        apply hne
        rw [← h1, ← h2, sampleYL_def, sampleYE_def]
        dsimp only
        change bbpOutput (ω.sL i) _ = bbpOutput (ω.sE i) _
        rw [hsL, hsE]
      rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        hempty, measure_empty, ENNReal.toReal_zero]
    rw [hsnd_sum (ye, s, s)]
    cases ye <;> [simp [hzero true (by decide)]; simp [hzero false (by decide)]]
  have hoff : ∀ (ye : Bool) (sL0 sE0 : Fin K),
      ∑ x : Bool, ρ.real {(x, (ye, sL0, sE0))} *
        Real.log (ρ.snd.real {(ye, sL0, sE0)} / ρ.real {(x, (ye, sL0, sE0))}) ≤
      ρ.snd.real {(ye, sL0, sE0)} * Real.log 2 := fun ye sL0 sE0 ↦ by
    rw [Fintype.sum_bool]
    exact bin_sum_mul_log_div_le measureReal_nonneg measureReal_nonneg
      ((hsnd_sum (ye, sL0, sE0)).trans (add_comm _ _))
  have hye_sum : ∀ sL0 sE0 : Fin K,
      ∑ ye : Bool, ρ.snd.real {(ye, sL0, sE0)} = ((K : ℝ) * (K : ℝ))⁻¹ := fun sL0 sE0 ↦ by
    have hmap_snd : ρ.snd = μ.map fun ω ↦ (sampleYE hL ω t, ω.sL i, ω.sE i) := by
      rw [Measure.snd, Measure.map_map measurable_snd Measurable.of_discrete]; rfl
    have hsing : ∀ ye : Bool, ρ.snd.real {(ye, sL0, sE0)} =
        μ.real {ω | sampleYE hL ω t = ye ∧ ω.sL i = sL0 ∧ ω.sE i = sE0} := fun ye ↦ by
      rw [hmap_snd, Measure.real, Measure.real,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      congr 2; ext ω; simp
    simp_rw [hsing, Fintype.sum_bool]
    have hdisj : Disjoint {ω : BBPSample M K ℓ L B | sampleYE hL ω t = false ∧ ω.sL i = sL0 ∧
        ω.sE i = sE0} {ω | sampleYE hL ω t = true ∧ ω.sL i = sL0 ∧ ω.sE i = sE0} := by
      rw [Set.disjoint_left]; intro ω h1 h2; exact Bool.false_ne_true (h1.1.symm.trans h2.1)
    have hunion : {ω : BBPSample M K ℓ L B | sampleYE hL ω t = false ∧ ω.sL i = sL0 ∧
        ω.sE i = sE0} ∪ {ω | sampleYE hL ω t = true ∧ ω.sL i = sL0 ∧ ω.sE i = sE0} =
        {ω | ω.sL i = sL0 ∧ ω.sE i = sE0} := by
      ext ω; cases h : sampleYE hL ω t <;> simp [h]
    rw [add_comm (μ.real _), ← measureReal_union hdisj MeasurableSet.of_discrete, hunion,
      show μ.real {ω : BBPSample M K ℓ L B | ω.sL i = sL0 ∧ ω.sE i = sE0} =
        ((μ.map fun ω ↦ (ω.sL i, ω.sE i)) {(sL0, sE0)}).toReal by
        rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
        congr 2; ext ω; simp,
      codeMeasure_sLi_sEi_apply hM hK hL C i sL0 sE0, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  rw [bitCondEntropyRV_def, condEntropyRVReal_def]
  change condEntropyReal ρ / Real.log 2 ≤ 1 - 1 / (K : ℝ)
  rw [condEntropyReal_def, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∑ sL0 : Fin K, ∑ sE0 : Fin K, ∑ ye : Bool, ∑ x : Bool,
      ρ.real {(x, (ye, sL0, sE0))} *
        Real.log (ρ.snd.real {(ye, sL0, sE0)} / ρ.real {(x, (ye, sL0, sE0))}) ≤
      (1 - 1 / (K : ℝ)) * Real.log 2 := by
    calc ∑ sL0 : Fin K, ∑ sE0 : Fin K, ∑ ye : Bool, ∑ x : Bool,
          ρ.real {(x, (ye, sL0, sE0))} *
            Real.log (ρ.snd.real {(ye, sL0, sE0)} / ρ.real {(x, (ye, sL0, sE0))})
        = ∑ sL0 : Fin K, ∑ sE0 : Fin K, if sL0 = sE0 then 0 else
            ∑ ye : Bool, ∑ x : Bool, ρ.real {(x, (ye, sL0, sE0))} *
              Real.log (ρ.snd.real {(ye, sL0, sE0)} / ρ.real {(x, (ye, sL0, sE0))}) := by
          refine Finset.sum_congr rfl fun sL0 _ ↦ Finset.sum_congr rfl fun sE0 _ ↦ ?_
          split_ifs with h
          · subst h; exact Finset.sum_eq_zero fun ye _ ↦ hdiag ye sL0
          · rfl
      _ ≤ ∑ sL0 : Fin K, ∑ sE0 : Fin K, if sL0 = sE0 then 0 else
            ((K : ℝ) * (K : ℝ))⁻¹ * Real.log 2 := by
          refine Finset.sum_le_sum fun sL0 _ ↦ Finset.sum_le_sum fun sE0 _ ↦ ?_
          split_ifs with h
          · exact le_rfl
          · calc ∑ ye : Bool, ∑ x : Bool, _
                ≤ ∑ ye : Bool, ρ.snd.real {(ye, sL0, sE0)} * Real.log 2 :=
                  Finset.sum_le_sum fun ye _ ↦ hoff ye sL0 sE0
              _ = ((K : ℝ) * (K : ℝ))⁻¹ * Real.log 2 := by rw [← Finset.sum_mul, hye_sum]
      _ = (1 - 1 / (K : ℝ)) * Real.log 2 := by
          have hrow : ∀ sL0 : Fin K,
              (∑ sE0 : Fin K, if sL0 = sE0 then (0 : ℝ) else
                  ((K : ℝ) * (K : ℝ))⁻¹ * Real.log 2) =
                ((K : ℝ) - 1) * (((K : ℝ) * (K : ℝ))⁻¹ * Real.log 2) := fun sL0 ↦ by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sL0),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
            have hsum_er : ∑ sE0 ∈ Finset.univ.erase sL0,
                (if sL0 = sE0 then (0 : ℝ) else ((K : ℝ) * (K : ℝ))⁻¹ * Real.log 2) =
                ∑ _sE0 ∈ Finset.univ.erase sL0, ((K : ℝ) * (K : ℝ))⁻¹ * Real.log 2 :=
              Finset.sum_congr rfl fun sE0 hsE0 ↦
                ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hsE0)
            rw [hsum_er, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ sL0),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hK, Nat.cast_one]
          simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hK0 : (K : ℝ) ≠ 0 := by positivity
          field_simp
  have h1' : (∑ ye : Bool, ∑ sL0 : Fin K, ∑ sE0 : Fin K, ∑ x : Bool,
      ρ.real {(x, (ye, sL0, sE0))} *
        Real.log (ρ.snd.real {(ye, sL0, sE0)} / ρ.real {(x, (ye, sL0, sE0))})) ≤
      (1 - 1 / (K : ℝ)) * Real.log 2 := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans_le h1
  exact (div_le_div_of_nonneg_right h1' log_two_pos.le).trans_eq
    (mul_div_cancel_right₀ _ log_two_pos.ne')

/-- Universal single-code equivocation rate bound:
$R_e \le 1 - 1/K + (\log_2 K)/L + (1 + P_e^{(n)} \log_2 M)/(\ell L)$. -/
theorem equivocationRate_le_one_sub_inv_add_logb {M K ℓ L : ℕ} {B : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hL : 0 < L) (hℓ : 0 < ℓ) (C : BBPFeedbackCode M K ℓ L B) :
    equivocationRate hM hK hL C ≤ (1 - 1 / (K : ℝ)) + Real.logb 2 K / (L : ℝ) +
      (1 + codeErrorProb hM hK hL C * Real.logb 2 M) / ((ℓ * L : ℕ) : ℝ) := by
  let μ := codeMeasure hM hK hL C
  have h1 : bitCondEntropyRV (·.w) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ ≤
      bitCondEntropyRV (·.sL) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ +
        bitCondEntropyRV (·.w) (fun ω ↦ (ω.sL, (sampleYE hL ω, ω.sE))) μ := by
    rw [bitCondEntropyRV_def, bitCondEntropyRV_def, bitCondEntropyRV_def, ← add_div]
    refine div_le_div_of_nonneg_right ?_ log_two_pos.le
    have hle : condEntropyRVReal (·.w) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ ≤
        condEntropyRVReal (fun ω ↦ (ω.w, ω.sL)) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ := by
      have hswap : condEntropyRVReal (fun ω ↦ (ω.w, ω.sL)) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ =
          condEntropyRVReal (fun ω ↦ (ω.sL, ω.w)) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ := by
        change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (ω.sL, ω.w)) _ μ = _
        exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      rw [hswap, condEntropyRVReal_prod_left Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      exact le_add_of_nonneg_right (condEntropyRVReal_nonneg _ _ _)
    have hprod := condEntropyRVReal_prod_left (U := (·.w)) (V := (·.sL))
      (W := fun ω ↦ (sampleYE hL ω, ω.sE)) (P := μ)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
    linarith
  have hsL_bound : bitCondEntropyRV (·.sL) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ ≤
      (ℓ : ℝ) * Real.logb 2 K :=
    (bitCondEntropyRV_le_bitEntropyRV Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).trans_eq (bitEntropyRV_sL hM hK hL C)
  have hW_split := bitCondEntropyRV_le_add_bitCondEntropyRV (U := (·.w)) (Y' := sampleYL hL)
    (V := fun ω ↦ (ω.sL, (sampleYE hL ω, ω.sE))) (P := μ)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hW_fano : bitCondEntropyRV (·.w)
      (fun ω ↦ (sampleYL hL ω, (ω.sL, (sampleYE hL ω, ω.sE)))) μ ≤
      1 + codeErrorProb hM hK hL C * Real.logb 2 M := by
    have hdrop : bitCondEntropyRV (·.w)
        (fun ω ↦ (sampleYL hL ω, (ω.sL, (sampleYE hL ω, ω.sE)))) μ ≤
        bitCondEntropyRV (·.w) (fun ω ↦ (sampleYL hL ω, ω.sL)) μ :=
      bitCondEntropyRV_le_comp_right Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable
        (h := fun p : (Fin (ℓ * L) → Bool) × ((Fin ℓ → Fin K) ×
          ((Fin (ℓ * L) → Bool) × (Fin ℓ → Fin K))) ↦ (p.1, p.2.1))
        Measurable.of_discrete
    exact hdrop.trans (bitCondEntropyRV_w_le_fano hM hK hL C)
  have hYL_bound : bitCondEntropyRV (sampleYL hL) (fun ω ↦ (ω.sL, (sampleYE hL ω, ω.sE))) μ ≤
      ((ℓ * L : ℕ) : ℝ) * (1 - 1 / (K : ℝ)) := by
    have hpi := bitCondEntropyRV_pi_le_sum (U := fun t ω ↦ sampleYL hL ω t)
      (V := fun ω ↦ (ω.sL, (sampleYE hL ω, ω.sE))) (P := μ)
      (fun _ ↦ Measurable.of_discrete.aemeasurable) Measurable.of_discrete.aemeasurable
    have hterm : ∀ t : Fin (ℓ * L),
        bitCondEntropyRV (fun ω ↦ sampleYL hL ω t) (fun ω ↦ (ω.sL, (sampleYE hL ω, ω.sE))) μ ≤
          1 - 1 / (K : ℝ) := fun t ↦ by
      have hdrop : bitCondEntropyRV (fun ω ↦ sampleYL hL ω t)
          (fun ω ↦ (ω.sL, (sampleYE hL ω, ω.sE))) μ ≤
          bitCondEntropyRV (fun ω ↦ sampleYL hL ω t)
            (fun ω ↦ (sampleYE hL ω t, ω.sL (bbpBlockIdx hL t), ω.sE (bbpBlockIdx hL t))) μ :=
        bitCondEntropyRV_le_comp_right Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable
          (h := fun p : (Fin ℓ → Fin K) × ((Fin (ℓ * L) → Bool) × (Fin ℓ → Fin K)) ↦
            (p.2.1 t, p.1 (bbpBlockIdx hL t), p.2.2 (bbpBlockIdx hL t)))
          Measurable.of_discrete
      exact hdrop.trans (bitCondEntropyRV_bbpOutput_le_one_sub_inv hM hK hL C t)
    calc bitCondEntropyRV (sampleYL hL) (fun ω ↦ (ω.sL, (sampleYE hL ω, ω.sE))) μ
        ≤ ∑ t : Fin (ℓ * L), _ := hpi
      _ ≤ ∑ _t : Fin (ℓ * L), (1 - 1 / (K : ℝ)) := Finset.sum_le_sum fun t _ ↦ hterm t
      _ = ((ℓ * L : ℕ) : ℝ) * (1 - 1 / (K : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hden : (0 : ℝ) < ((ℓ * L : ℕ) : ℝ) := by positivity
  have hℓpos : (0 : ℝ) < ℓ := by positivity
  rw [equivocationRate_def]
  calc bitCondEntropyRV (·.w) (fun ω ↦ (sampleYE hL ω, ω.sE)) μ / ((ℓ * L : ℕ) : ℝ)
      ≤ ((ℓ : ℝ) * Real.logb 2 K + ((ℓ * L : ℕ) : ℝ) * (1 - 1 / (K : ℝ)) +
          (1 + codeErrorProb hM hK hL C * Real.logb 2 M)) / ((ℓ * L : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
    _ = (1 - 1 / (K : ℝ)) + Real.logb 2 K / (L : ℝ) +
          (1 + codeErrorProb hM hK hL C * Real.logb 2 M) / ((ℓ * L : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; field_simp; ring

/-- Universal feedback secrecy rate converse: every achievable secrecy rate satisfies
$R_s \le 1 - 1/K + (\log_2 K)/L$. -/
theorem isAchievableSecrecyRate_le_one_sub_inv_add_logb {K L : ℕ} {B R : ℝ}
    (hK : 0 < K) (hL : 0 < L) (_hB : 0 ≤ B) (hR : IsAchievableSecrecyRate K L B R) :
    R ≤ 1 - 1 / (K : ℝ) + Real.logb 2 K / (L : ℝ) := by
  rw [isAchievableSecrecyRate_def] at hR
  rcases hR with ⟨_, _, _, _, hach⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min (1 / 2) (δ / 6)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  obtain ⟨ℓ₀, _, hcodes⟩ := hach hK hL ε hε
  obtain ⟨ℓ, hℓ_ge, hℓ_pos, hinv⟩ := exists_nat_inv_mul_le hL hε ℓ₀
  obtain ⟨M, hM, C, _, hPe, hRe⟩ := hcodes ℓ hℓ_ge
  have hden : (0 : ℝ) < ((ℓ * L : ℕ) : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.logb 2 M / ((ℓ * L : ℕ) : ℝ) :=
    div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)) hden.le
  have hfano_rate : (1 - ε) * (Real.logb 2 M / ((ℓ * L : ℕ) : ℝ)) ≤ 1 + ε := by
    have h1 := div_le_div_of_nonneg_right (one_sub_errorProb_mul_logb_le hM hK hL C) hden.le
    rw [mul_div_assoc, add_div, div_self hden.ne'] at h1
    calc (1 - ε) * (Real.logb 2 M / ((ℓ * L : ℕ) : ℝ))
        ≤ (1 - codeErrorProb hM hK hL C) * (Real.logb 2 M / ((ℓ * L : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_nn
      _ ≤ 1 + ε := by linarith
  have hlog_le3 : Real.logb 2 M / ((ℓ * L : ℕ) : ℝ) ≤ 3 := by
    have : (1 / 2 : ℝ) * (Real.logb 2 M / ((ℓ * L : ℕ) : ℝ)) ≤ 3 / 2 := by nlinarith
    linarith
  have hRe_ub := equivocationRate_le_one_sub_inv_add_logb hM hK hL hℓ_pos C
  rw [add_div, mul_div_assoc] at hRe_ub
  have hPe_nn : 0 ≤ codeErrorProb hM hK hL C := codeErrorProb_def hM hK hL C ▸ measureReal_nonneg
  have hprod_le : codeErrorProb hM hK hL C * (Real.logb 2 M / ((ℓ * L : ℕ) : ℝ)) ≤ 3 * ε :=
    (mul_le_mul hPe hlog_le3 hlog_nn (by linarith)).trans_eq (mul_comm _ _)
  have h6 : 6 * ε ≤ δ := by linarith [min_le_right (1 / 2 : ℝ) (δ / 6)]
  linarith

/-- Universal feedback secrecy capacity converse:
$C_s \le 1 - 1/K + (\log_2 K)/L$. -/
theorem secrecyCapacity_le_one_sub_inv_add_logb {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {B : ℝ}
    (hB : 0 ≤ B) : secrecyCapacity K L B ≤ 1 - 1 / (K : ℝ) + Real.logb 2 K / (L : ℝ) := by
  rw [secrecyCapacity_def]
  exact csSup_le ⟨0, isAchievableSecrecyRate_zero hK hL hB⟩ fun _ hR ↦
    isAchievableSecrecyRate_le_one_sub_inv_add_logb hK hL hB hR

end

end Papers.arxiv_2508_20980

end
