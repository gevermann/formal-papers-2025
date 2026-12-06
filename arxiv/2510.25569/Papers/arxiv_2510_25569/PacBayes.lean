module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Leblanc, Pascal Germain, "A
   Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes",
   arXiv:2510.25569, https://arxiv.org/abs/2510.25569. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BinaryKL
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2510_25569.GeneralBounds
public import Papers.arxiv_2510_25569.Maurer
import CslibFrontier.MachineLearning.PACBayes.Basic
import CslibFrontier.Probability.ChangeOfMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical and Conditional PAC-Bayes-kl Theorems

This module formalizes Theorems 1 and 2 of Benjamin Leblanc and Pascal Germain, *"A Framework
for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes"*
(`arXiv:2510.25569`, `main.tex:313-322, 805-810`, proofs in `main.tex:854-895`), on arbitrary
(possibly uncountable) measurable hypothesis spaces under standard Lean axioms.

## Main results

* `classical_pacBayes_kl`: Theorem 2 (`theo:classical_kl`, `main.tex:805-810`, Seeger 2002 /
  Maurer 2004) with the sharp `log(2√m / δ)` complexity term for all `m ≥ 1` and arbitrary
  measurable hypothesis spaces.
* `conditional_pacBayes_event`, `conditional_pacBayes_correct`, `conditional_pacBayes_error`,
  `conditional_pacBayes`: Theorem 1 (`prop:conditional_PB`, `main.tex:313-322`), proved via an
  exact `2^m`-rectangle decomposition of `D^m` over all realizations of the conditional index set
  `S_{(h, a)}`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Set Real
open Cslib.Probability Cslib.MachineLearning.PACBayes
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_25569

section SharedHelpers

variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]

/-- Joint measurability of `binaryKL` composed with two measurable real-valued functions. -/
theorem measurable_binaryKL_comp {α : Type*} [MeasurableSpace α] {q p : α → ℝ}
    (hqm : Measurable q) (hpm : Measurable p) :
    Measurable fun x => binaryKL (q x) (p x) := by
  have hfun : (fun x => binaryKL (q x) (p x)) =
      fun x => p x * klFun (q x / p x) + (1 - p x) * klFun ((1 - q x) / (1 - p x)) := by
    ext x; rw [binaryKL_def]
  rw [hfun]
  exact (hpm.mul (measurable_klFun.comp (hqm.div hpm))).add
    ((measurable_const.sub hpm).mul
      (measurable_klFun.comp ((measurable_const.sub hqm).div (measurable_const.sub hpm))))

/-- Core Donsker–Varadhan change-of-measure and a.e.-boundary Jensen step shared across
Theorems 1, 2, and 3. -/
theorem changeOfMeasure_binaryKL_step {P Q : Measure H}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : klDiv Q P ≠ ⊤) {q p : H → ℝ}
    (hq : ∀ h', q h' ∈ Icc (0 : ℝ) 1) (hp : ∀ h', p h' ∈ Icc (0 : ℝ) 1)
    (hqm : Measurable q) (hpm : Measurable p)
    (h0 : ∀ᵐ h' ∂P, p h' = 0 → q h' = 0) (h1 : ∀ᵐ h' ∂P, p h' = 1 → q h' = 1)
    {t B : ℝ} (ht : 0 < t)
    (hB : ∫⁻ h', ENNReal.ofReal (Real.exp (t * binaryKL (q h') (p h'))) ∂P < ENNReal.ofReal B) :
    t * binaryKL (∫ h', q h' ∂Q) (∫ h', p h' ∂Q) ≤ (klDiv Q P).toReal + Real.log B := by
  have hac : Q ≪ P := (klDiv_ne_top_iff.1 hQP).1
  set f : H → ℝ := fun h' => t * binaryKL (q h') (p h')
  have hfm : Measurable f := measurable_const.mul (measurable_binaryKL_comp hqm hpm)
  have hkl0 (h' : H) : 0 ≤ binaryKL (q h') (p h') := binaryKL_nonneg (hq h') (hp h')
  have hf0 (h' : H) : 0 ≤ f h' := mul_nonneg ht.le (hkl0 h')
  have hfQ : Integrable f Q :=
    integrable_of_lintegral_exp_ne_top hQP hfm hf0 (hB.trans ENNReal.ofReal_lt_top).ne
  have hexpP : Integrable (fun h' => Real.exp (f h')) P :=
    ⟨hfm.exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2
        (hB.trans ENNReal.ofReal_lt_top)⟩
  have hcm := integral_le_toReal_klDiv_add_log_integral_exp hQP hfQ hexpP
  have hpos : 0 < ∫ h', Real.exp (f h') ∂P := integral_exp_pos hexpP
  rw [← ofReal_integral_eq_lintegral_ofReal hexpP (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpos.le] at hB
  have hlog : Real.log (∫ h', Real.exp (f h') ∂P) ≤ Real.log B :=
    (Real.log_lt_log hpos hB).le
  have hklQ : Integrable (fun h' => binaryKL (q h') (p h')) Q := by
    simpa [f, ← mul_assoc, inv_mul_cancel₀ ht.ne'] using hfQ.const_mul t⁻¹
  have hj := binaryKL_integral_le_integral_ae (μ := Q) hq hp
    (hac.ae_le h0) (hac.ae_le h1) hqm.aemeasurable hpm.aemeasurable hklQ
  rw [integral_const_mul] at hcm
  linarith [mul_le_mul_of_nonneg_left hj ht.le]

omit [MeasurableSpace H] in
/-- Single-hypothesis a.e. boundary preservation for `empiricalRisk`. -/
theorem ae_empiricalRisk_boundary_single {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} {h' : H} (hℓ : Measurable (ℓ h'))
    (hℓ01 : ∀ z, ℓ h' z ∈ Icc (0 : ℝ) 1) {m : ℕ} (hm : 0 < m) :
    ∀ᵐ S ∂Measure.pi (fun _ : Fin m => D),
      (deterministicRisk ℓ D h' = 0 → empiricalRisk ℓ S h' = 0) ∧
        (deterministicRisk ℓ D h' = 1 → empiricalRisk ℓ S h' = 1) := by
  have hint : Integrable (ℓ h') D :=
    Integrable.of_mem_Icc 0 1 hℓ.aemeasurable (ae_of_all _ hℓ01)
  by_cases h0 : deterministicRisk ℓ D h' = 0
  · have h0ae : ∀ᵐ z ∂D, ℓ h' z = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => (hℓ01 z).1) hint).1
        (by simpa only [deterministicRisk_eq_integral] using h0)
    filter_upwards [ae_all_iff.2 fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => D) (i := j)).eventually h0ae] with S hS
    refine ⟨fun _ => ?_, fun h1 => absurd (h0.symm.trans h1) zero_ne_one⟩
    simp [empiricalRisk_eq_sum_div, hS]
  by_cases h1 : deterministicRisk ℓ D h' = 1
  · have h1ae : ∀ᵐ z ∂D, ℓ h' z = 1 :=
      ((integral_eq_zero_iff_of_nonneg (fun z => sub_nonneg.2 (hℓ01 z).2)
        ((integrable_const 1).sub hint)).1
        (by simp [integral_sub (integrable_const 1) hint,
          show ∫ z, ℓ h' z ∂D = 1 from by
            simpa only [deterministicRisk_eq_integral] using h1])).mono
        fun _ h => (sub_eq_zero.1 h).symm
    filter_upwards [ae_all_iff.2 fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => D) (i := j)).eventually h1ae] with S hS
    refine ⟨fun h => absurd h h0, fun _ => ?_⟩
    simp [empiricalRisk_eq_sum_div, hS, hm.ne']
  · exact ae_of_all _ fun S => ⟨fun h => absurd h h0, fun h => absurd h h1⟩

/-- Tonelli-based prior-a.e. boundary preservation on arbitrary (uncountable) measurable
hypothesis spaces: for `D^m`-a.e. sample `S`, `P`-a.e. hypothesis `h'` satisfies
`L_D(h') = 0 → L_S(h') = 0` and `L_D(h') = 1 → L_S(h') = 1`. -/
theorem ae_prior_boundary_empiricalRisk {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) {m : ℕ} (hm : 0 < m)
    (P : Measure H) [IsProbabilityMeasure P] :
    ∀ᵐ S ∂Measure.pi (fun _ : Fin m => D), ∀ᵐ h' ∂P,
      (deterministicRisk ℓ D h' = 0 → empiricalRisk ℓ S h' = 0) ∧
        (deterministicRisk ℓ D h' = 1 → empiricalRisk ℓ S h' = 1) := by
  set μS := Measure.pi (fun _ : Fin m => D)
  have htr_m : Measurable (deterministicRisk ℓ D) := measurable_trueRisk_of_measurable hℓ hℓ01
  have hemp_m : Measurable (fun q : (Fin m → Z) × H => empiricalRisk ℓ q.1 q.2) :=
    measurable_empiricalRisk_prod hℓ m
  let B : Set ((Fin m → Z) × H) :=
    {q | (deterministicRisk ℓ D q.2 = 0 ∧ empiricalRisk ℓ q.1 q.2 ≠ 0) ∨
      (deterministicRisk ℓ D q.2 = 1 ∧ empiricalRisk ℓ q.1 q.2 ≠ 1)}
  have hBm : MeasurableSet B :=
    ((htr_m.comp measurable_snd <| measurableSet_singleton 0).inter
      (hemp_m <| measurableSet_singleton 0).compl).union
    ((htr_m.comp measurable_snd <| measurableSet_singleton 1).inter
      (hemp_m <| measurableSet_singleton 1).compl)
  let χ : (Fin m → Z) → H → ℝ≥0∞ := fun S h' => B.indicator (fun _ => (1 : ℝ≥0∞)) (S, h')
  have hχm : Measurable (Function.uncurry χ) := measurable_const.indicator hBm
  have hswap : ∫⁻ S, (∫⁻ h', χ S h' ∂P) ∂μS = 0 := by
    rw [lintegral_lintegral_swap hχm.aemeasurable]
    refine (lintegral_eq_zero_iff hχm.lintegral_prod_left).mpr ?_
    exact ae_of_all _ fun h' => by
      have hℓi : Measurable (ℓ h') := hℓ.comp (measurable_const.prodMk measurable_id)
      have hae := ae_empiricalRisk_boundary_single (D := D) hℓi (hℓ01 h') hm
      refine (lintegral_eq_zero_iff (hχm.comp (measurable_id.prodMk measurable_const))).mpr ?_
      filter_upwards [hae] with S ⟨h0, h1⟩
      have hnot : (S, h') ∉ B := by
        simp only [B, Set.mem_ofPred_eq, not_or, not_and, not_not]
        exact ⟨h0, h1⟩
      simp [χ, Set.indicator_of_notMem hnot]
  have hzero_S : ∀ᵐ S ∂μS, ∫⁻ h', χ S h' ∂P = 0 :=
    (lintegral_eq_zero_iff hχm.lintegral_prod_right).1 hswap
  filter_upwards [hzero_S] with S hS
  have hzero_h : ∀ᵐ h' ∂P, χ S h' = 0 :=
    (lintegral_eq_zero_iff (hχm.comp (measurable_const.prodMk measurable_id))).1 hS
  filter_upwards [hzero_h] with h' hh'
  have hnot : (S, h') ∉ B := by
    intro hmem
    simp [χ, Set.indicator_of_mem hmem] at hh'
  simp only [B, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnot
  exact hnot

end SharedHelpers

section ClassicalPACBayes

variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]

/-- **Theorem 2 (Seeger–Maurer PAC-Bayes-kl bound, `theo:classical_kl`, `main.tex:805-810`)**:
for any data distribution `D`, arbitrary (possibly uncountable) measurable hypothesis space `H`,
jointly measurable `[0, 1]`-valued loss `ℓ`, prior `P`, sample size `m ≥ 1`, and `δ > 0`, the
samples on which some posterior `Q` with `KL(Q ‖ P) < ∞` violates
`kl(𝔼_Q L_S ‖ 𝔼_Q L_D) ≤ (KL(Q ‖ P) + log(2√m / δ)) / m` have probability at most `δ`. -/
theorem classical_pacBayes_kl {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) {m : ℕ} (hm : 0 < m)
    (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D) {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧
      klDiv Q P ≠ ⊤ ∧ ((klDiv Q P).toReal + Real.log (2 * √m / δ)) / m <
        binaryKL (∫ h', empiricalRisk ℓ S h' ∂Q) (stochasticRisk ℓ D Q)} ≤
      ENNReal.ofReal δ := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have htr_m : Measurable (deterministicRisk ℓ D) := measurable_trueRisk_of_measurable hℓ hℓ01
  set F : (Fin m → Z) → H → ℝ≥0∞ := fun S h' =>
    ENNReal.ofReal (Real.exp (m * binaryKL (empiricalRisk ℓ S h') (deterministicRisk ℓ D h')))
  have hFm : Measurable (Function.uncurry F) := by
    have hklm : Measurable (fun q : (Fin m → Z) × H =>
        binaryKL (empiricalRisk ℓ q.1 q.2) (deterministicRisk ℓ D q.2)) :=
      measurable_binaryKL_comp (measurable_empiricalRisk_prod hℓ m) (htr_m.comp measurable_snd)
    exact (measurable_const.mul hklm).exp.ennreal_ofReal
  have hB : ∀ h' : H, ∫⁻ S, F S h' ∂Measure.pi (fun _ : Fin m => D) ≤ ENNReal.ofReal (2 * √m) := by
    intro h'
    have hℓi : Measurable (ℓ h') := hℓ.comp (measurable_const.prodMk measurable_id)
    have h := lintegral_exp_mul_binaryKL_sum_div_le_two_sqrt (ι := Fin m) (μ := D)
      (by simpa using hm) hℓi (hℓ01 h')
    simp only [Fintype.card_fin] at h
    simpa only [F, empiricalRisk_eq_sum_div, deterministicRisk_eq_integral] using h
  have hmarkov := measure_ofReal_div_le_lintegral_le_of_measurable
    (Measure.pi fun _ : Fin m => D) P hFm hB (by positivity) hδ
  refine le_trans (measure_mono_ae ?_) hmarkov
  filter_upwards [ae_prior_boundary_empiricalRisk hℓ hℓ01 hm P] with S hS hbad
  obtain ⟨Q, hQ, hQP, hlt⟩ := hbad
  by_contra hltB
  rw [not_le] at hltB
  have hcm := changeOfMeasure_binaryKL_step hQP
    (fun h' => Cslib.MachineLearning.empiricalRisk_mem_Icc ℓ S (hℓ01 h'))
    (fun h' => Cslib.MachineLearning.trueRisk_mem_Icc ℓ D (hℓ01 h'))
    (measurable_empiricalRisk_arg hℓ S) htr_m
    (hS.mono fun _ hx => hx.1) (hS.mono fun _ hx => hx.2) hmR hltB
  rw [stochasticRisk_eq_integral] at hlt
  rw [div_lt_iff₀ hmR] at hlt
  linarith

/-- **Theorem 2 (Seeger–Maurer PAC-Bayes-kl bound, `1 - δ` probability form,
`theo:classical_kl`, `main.tex:805-810`)**: with probability at least `1 - δ` over `S ∼ D^m`,
every posterior `Q` with `KL(Q ‖ P) < ∞` satisfies the PAC-Bayes-kl bound. -/
theorem classical_pacBayes_kl_prob {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) {m : ℕ} (hm : 0 < m)
    (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ Q : Measure H, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        binaryKL (∫ h', empiricalRisk ℓ S h' ∂Q) (stochasticRisk ℓ D Q) ≤
          ((klDiv Q P).toReal + Real.log (2 * √m / δ)) / m} := by
  have hge := prob_compl_ge_one_sub_of_le (μ := Measure.pi (fun _ : Fin m => D)) hδ.le
    (classical_pacBayes_kl (D := D) hℓ hℓ01 hm P hδ)
  refine hge.trans (measure_mono fun S hS Q hQ hQP => ?_)
  by_contra hnot
  exact hS ⟨Q, hQ, hQP, lt_of_not_ge hnot⟩

end ClassicalPACBayes

section ConditionalPACBayes

variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]

/-- Scaling a product measure on a finite index set scales by the cardinality power. -/
private theorem measure_pi_smul {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (ν : Measure α) [IsProbabilityMeasure ν] :
    Measure.pi (fun _ : ι => c • ν) = c ^ Fintype.card ι • Measure.pi (fun _ : ι => ν) := by
  have hfin : ∀ _ : ι, IsFiniteMeasure (c • ν) := fun _ =>
    ⟨by simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one] using
      hc.lt_top⟩
  refine Measure.pi_eq fun s hs => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

omit [MeasurableSpace Z] in
/-- Cylinder-set description of `{S | condIndices A S = J}`. -/
private theorem setOf_condIndices_eq_pi {m : ℕ} (A : Set Z) (J : Finset (Fin m)) :
    {S : Fin m → Z | condIndices A S = J} =
      Set.univ.pi fun j => if j ∈ J then A else Aᶜ := by
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.ext_iff,
    mem_condIndices_iff]
  constructor
  · intro h j
    by_cases hj : j ∈ J
    · simpa [hj] using (h j).2 hj
    · simpa [hj] using mt (h j).1 hj
  · intro h j
    by_cases hj : j ∈ J
    · simpa [hj] using h j
    · have hnot : S j ∉ A := by simpa [hj] using h j
      simp [hj, hnot]

/-- Measurability of `{S | condIndices A S = J}` when `A` is measurable. -/
private theorem measurableSet_condIndices_eq {m : ℕ} {A : Set Z} (hAm : MeasurableSet A)
    (J : Finset (Fin m)) :
    MeasurableSet {S : Fin m → Z | condIndices A S = J} := by
  rw [setOf_condIndices_eq_pi]
  exact MeasurableSet.univ_pi fun j => by split_ifs; exacts [hAm, hAm.compl]

/-- Product-measure rectangle identity for the conditional index set `condIndices A S = J`. -/
private theorem setLIntegral_condIndices_eq {D : Measure Z} [IsProbabilityMeasure D]
    {A : Set Z} (hA0 : D A ≠ 0) {m : ℕ} (J : Finset (Fin m))
    {g : ({j : Fin m // j ∈ J} → Z) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ S in {S : Fin m → Z | condIndices A S = J}, g (fun j => S j.1)
        ∂Measure.pi (fun _ : Fin m => D) =
      (D A) ^ #J * (D Aᶜ) ^ (m - #J) *
        ∫⁻ S' : ({j : Fin m // j ∈ J} → Z), g S' ∂Measure.pi (fun _ => D[|A]) := by
  have : IsProbabilityMeasure (D[|A]) := cond_isProbabilityMeasure hA0
  rw [setOf_condIndices_eq_pi, Measure.restrict_pi_pi]
  set μJ : Fin m → Measure Z := fun j => D.restrict (if j ∈ J then A else Aᶜ)
  have hmp := measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin m => Z) (μ := μJ)
    (fun j => j ∈ J)
  have hcomp : ∫⁻ S : Fin m → Z, g (fun j => S j.1) ∂Measure.pi μJ =
      ∫⁻ p : ({j : Fin m // j ∈ J} → Z) × ({j : Fin m // j ∉ J} → Z), g p.1
        ∂((Measure.pi fun i : {j : Fin m // j ∈ J} => μJ i.1).prod
          (Measure.pi fun i : {j : Fin m // j ∉ J} => μJ i.1)) := by
    convert hmp.lintegral_comp (hg.comp measurable_fst) using 2
    · rfl
    · congr 1
      exact congrArg (fun inst => @Measure.pi {j : Fin m // j ∈ J} (fun _ => Z) inst _
        (fun i => μJ i.1)) (Subsingleton.elim _ _)
    · rfl
  rw [hcomp]
  have hprod_eval : ∫⁻ p : ({j : Fin m // j ∈ J} → Z) × ({j : Fin m // j ∉ J} → Z), g p.1
      ∂((Measure.pi fun i : {j : Fin m // j ∈ J} => μJ i.1).prod
        (Measure.pi fun i : {j : Fin m // j ∉ J} => μJ i.1)) =
      (∫⁻ S' : ({j : Fin m // j ∈ J} → Z), g S'
        ∂Measure.pi fun i : {j : Fin m // j ∈ J} => μJ i.1) *
      (Measure.pi fun i : {j : Fin m // j ∉ J} => μJ i.1) Set.univ := by
    rw [lintegral_prod (fun p => g p.1) (hg.comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, lintegral_mul_const _ hg]
  rw [hprod_eval]
  have hμ1 : (fun i : {j : Fin m // j ∈ J} => μJ i.1) = fun _ => (D A) • D[|A] := by
    ext i
    simp only [μJ, i.2, ite_true, ProbabilityTheory.cond, smul_smul,
      ENNReal.mul_inv_cancel hA0 (measure_ne_top D A), one_smul]
  have hμ2 : (fun i : {j : Fin m // j ∉ J} => μJ i.1) = fun _ => D.restrict Aᶜ := by
    ext i
    simp only [μJ, i.2, ite_false]
  rw [hμ1, hμ2, measure_pi_smul (D A) (measure_ne_top D A) (D[|A]), lintegral_smul_measure,
    smul_eq_mul]
  have hcard1 : Fintype.card {j : Fin m // j ∈ J} = #J := Fintype.card_coe J
  have hmass2 : (Measure.pi fun _ : {j : Fin m // j ∉ J} => D.restrict Aᶜ) Set.univ =
      (D Aᶜ) ^ (m - #J) := by
    rw [show (Set.univ : Set ({j : Fin m // j ∉ J} → Z)) = Set.univ.pi (fun _ => Set.univ) by
      ext; simp, Measure.pi_pi]
    simp only [Measure.restrict_apply_univ, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hcard1, hmass2]
  ring

/-- Binomial identity in `ℝ≥0∞`: `∑ J : Finset (Fin m), a^#J * b^(m - #J) = (a + b)^m`. -/
private theorem sum_pow_card_mul_pow_sub_ennreal (a b : ℝ≥0∞) (m : ℕ) :
    ∑ J : Finset (Fin m), a ^ #J * b ^ (m - #J) = (a + b) ^ m := by
  have h := Fintype.prod_add (fun _ : Fin m => a) (fun _ : Fin m => b)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Finset.card_compl, Fintype.card_fin]

/-- Measurability of `(S, h') ↦ condCount A S * binaryKL (condEmpiricalRisk ℓ A S h') (p h')`. -/
private theorem measurable_condCount_mul_binaryKL {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {A : Set Z} (hAm : MeasurableSet A)
    {p : H → ℝ} (hpm : Measurable p) (m : ℕ) :
    Measurable fun q : (Fin m → Z) × H =>
      (condCount A q.1 : ℝ) * binaryKL (condEmpiricalRisk ℓ A q.1 q.2) (p q.2) := by
  have hcount_m : Measurable (fun S : Fin m → Z => (condCount A S : ℝ)) := by
    have hfun : (fun S : Fin m → Z => (condCount A S : ℝ)) =
        fun S => ∑ j : Fin m, A.indicator (fun _ => (1 : ℝ)) (S j) := by
      classical
      ext S
      rw [condCount_eq_card, Finset.card_eq_sum_ones, Nat.cast_sum,
        show condIndices A S = Finset.univ.filter (fun j => S j ∈ A) from
          Finset.ext fun j => by simp [mem_condIndices_iff],
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by simp [Set.indicator]
    rw [hfun]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const.indicator hAm).comp (measurable_pi_apply j)
  have hsum_m : Measurable (fun q : (Fin m → Z) × H =>
      ∑ j ∈ condIndices A q.1, ℓ q.2 (q.1 j)) := by
    have hfun : (fun q : (Fin m → Z) × H => ∑ j ∈ condIndices A q.1, ℓ q.2 (q.1 j)) =
        fun q => ∑ j : Fin m, A.indicator (fun _ => (1 : ℝ)) (q.1 j) * ℓ q.2 (q.1 j) := by
      classical
      ext ⟨S, h'⟩
      rw [show condIndices A S = Finset.univ.filter (fun j => S j ∈ A) from
          Finset.ext fun j => by simp [mem_condIndices_iff],
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by
        by_cases hj : S j ∈ A <;> simp [Set.indicator, hj]
    rw [hfun]
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_const.indicator hAm).comp ((measurable_pi_apply j).comp measurable_fst)).mul
        (hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst)))
  have hemp_m : Measurable (fun q : (Fin m → Z) × H => condEmpiricalRisk ℓ A q.1 q.2) := by
    have hfun : (fun q : (Fin m → Z) × H => condEmpiricalRisk ℓ A q.1 q.2) =
        fun q => (∑ j ∈ condIndices A q.1, ℓ q.2 (q.1 j)) / (condCount A q.1 : ℝ) := by
      ext ⟨S, h'⟩; rw [condEmpiricalRisk_eq_sum_div]
    rw [hfun]
    exact hsum_m.div (hcount_m.comp measurable_fst)
  exact (hcount_m.comp measurable_fst).mul
    (measurable_binaryKL_comp hemp_m (hpm.comp measurable_snd))

omit [MeasurableSpace H] in
/-- Exponential-moment bound for the conditional empirical risk (`main.tex:880-891`):
`𝔼_{S ∼ D^m}[exp(m_A(S) · kl(L_{S_A}(h') ‖ L_{D[|A]}(h')))] ≤ 2√m` for all `m ≥ 1`. -/
private theorem lintegral_condEmpiricalRisk_exp_le_two_sqrt {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} {h' : H} (hℓ : Measurable (ℓ h'))
    (hℓ01 : ∀ z, ℓ h' z ∈ Icc (0 : ℝ) 1) {A : Set Z} (hAm : MeasurableSet A) (hA0 : D A ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    ∫⁻ S, ENNReal.ofReal (Real.exp ((condCount A S : ℝ) *
        binaryKL (condEmpiricalRisk ℓ A S h') (deterministicRisk ℓ (D[|A]) h')))
      ∂Measure.pi (fun _ : Fin m => D) ≤ ENNReal.ofReal (2 * √m) := by
  have : IsProbabilityMeasure (D[|A]) := cond_isProbabilityMeasure hA0
  set μS := Measure.pi (fun _ : Fin m => D)
  set F : (Fin m → Z) → ℝ≥0∞ := fun S =>
    ENNReal.ofReal (Real.exp ((condCount A S : ℝ) *
      binaryKL (condEmpiricalRisk ℓ A S h') (deterministicRisk ℓ (D[|A]) h')))
  have hpart : (Set.univ : Set (Fin m → Z)) =
      ⋃ J : Finset (Fin m), {S : Fin m → Z | condIndices A S = J} := by
    ext S; simp
  have hmeas_rect : ∀ J : Finset (Fin m),
      MeasurableSet {S : Fin m → Z | condIndices A S = J} :=
    measurableSet_condIndices_eq hAm
  have hdisj : Pairwise fun J₁ J₂ : Finset (Fin m) =>
      Disjoint {S : Fin m → Z | condIndices A S = J₁}
        {S : Fin m → Z | condIndices A S = J₂} := by
    intro J₁ J₂ hne
    rw [Set.disjoint_left]
    intro S h1 h2
    exact hne (h1.symm.trans h2)
  have hdecomp : ∫⁻ S, F S ∂μS =
      ∑ J : Finset (Fin m), ∫⁻ S in {S | condIndices A S = J}, F S ∂μS := by
    rw [← setLIntegral_univ, hpart, lintegral_iUnion hmeas_rect hdisj, tsum_fintype]
  rw [hdecomp]
  have hterm : ∀ J : Finset (Fin m),
      ∫⁻ S in {S | condIndices A S = J}, F S ∂μS ≤
        (D A) ^ #J * (D Aᶜ) ^ (m - #J) * ENNReal.ofReal (2 * √m) := by
    intro J
    let gJ : ({j : Fin m // j ∈ J} → Z) → ℝ≥0∞ := fun S' =>
      ENNReal.ofReal (Real.exp ((#J : ℝ) *
        binaryKL ((∑ j : {j : Fin m // j ∈ J}, ℓ h' (S' j)) / (#J : ℝ))
          (deterministicRisk ℓ (D[|A]) h')))
    have hgJ_meas : Measurable gJ := by
      have hsum : Measurable fun S' : {j : Fin m // j ∈ J} → Z =>
          (∑ j : {j : Fin m // j ∈ J}, ℓ h' (S' j)) / (#J : ℝ) :=
        (Finset.measurable_sum _ fun j _ => hℓ.comp (measurable_pi_apply j)).div_const _
      exact (measurable_const.mul
        (measurable_binaryKL_comp hsum measurable_const)).exp.ennreal_ofReal
    have hcongr : ∫⁻ S in {S | condIndices A S = J}, F S ∂μS =
        ∫⁻ S in {S | condIndices A S = J}, gJ (fun j => S j.1) ∂μS := by
      refine setLIntegral_congr_fun (hmeas_rect J) fun S hS => ?_
      rw [Set.mem_ofPred_eq] at hS
      simp only [F, gJ, condCount_eq_card, condEmpiricalRisk_eq_sum_div, hS]
      rw [Finset.sum_coe_sort J (fun j => ℓ h' (S j))]
    rw [hcongr, setLIntegral_condIndices_eq hA0 J hgJ_meas]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rcases Nat.eq_zero_or_pos #J with hJ0 | hJpos
    · have h1 : gJ = fun _ => 1 := by
        ext S'; simp [gJ, hJ0]
      rw [h1, lintegral_const, measure_univ, mul_one]
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
      have hsq : (1 : ℝ) ≤ √m := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hcard : Fintype.card {j : Fin m // j ∈ J} = #J := Fintype.card_coe J
      have hmaurer := lintegral_exp_mul_binaryKL_sum_div_le_two_sqrt
        (ι := {j : Fin m // j ∈ J}) (μ := D[|A]) (hcard ▸ hJpos) hℓ hℓ01
      rw [hcard] at hmaurer
      have hmaurer' : ∫⁻ S' : {j : Fin m // j ∈ J} → Z, gJ S' ∂Measure.pi (fun _ => D[|A]) ≤
          ENNReal.ofReal (2 * √(#J : ℝ)) := by
        simpa only [gJ, deterministicRisk_eq_integral] using hmaurer
      have hJm : (#J : ℝ) ≤ m :=
        Nat.cast_le.mpr ((Finset.card_le_univ J).trans_eq (Fintype.card_fin m))
      exact hmaurer'.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJm) (by norm_num)))
  calc ∑ J : Finset (Fin m), ∫⁻ S in {S | condIndices A S = J}, F S ∂μS
      ≤ ∑ J : Finset (Fin m), (D A) ^ #J * (D Aᶜ) ^ (m - #J) * ENNReal.ofReal (2 * √m) :=
        Finset.sum_le_sum fun J _ => hterm J
    _ = (∑ J : Finset (Fin m), (D A) ^ #J * (D Aᶜ) ^ (m - #J)) * ENNReal.ofReal (2 * √m) := by
        rw [← Finset.sum_mul]
    _ = (D A + D Aᶜ) ^ m * ENNReal.ofReal (2 * √m) := by
        rw [sum_pow_card_mul_pow_sub_ennreal]
    _ = ENNReal.ofReal (2 * √m) := by
        rw [measure_add_measure_compl hAm, measure_univ, one_pow, one_mul]

/-- Prior-a.e. boundary preservation for conditional empirical risks on arbitrary measurable `H`. -/
private theorem ae_prior_boundary_condEmpiricalRisk {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) {A : Set Z} (hAm : MeasurableSet A) (hA0 : D A ≠ 0)
    (m : ℕ) (P : Measure H) [IsProbabilityMeasure P] :
    ∀ᵐ S ∂Measure.pi (fun _ : Fin m => D), 0 < condCount A S → ∀ᵐ h' ∂P,
      (deterministicRisk ℓ (D[|A]) h' = 0 → condEmpiricalRisk ℓ A S h' = 0) ∧
        (deterministicRisk ℓ (D[|A]) h' = 1 → condEmpiricalRisk ℓ A S h' = 1) := by
  have : IsProbabilityMeasure (D[|A]) := cond_isProbabilityMeasure hA0
  set μS := Measure.pi (fun _ : Fin m => D)
  have htr_m : Measurable (deterministicRisk ℓ (D[|A])) :=
    measurable_trueRisk_of_measurable hℓ hℓ01
  have hcount_m : Measurable (fun S : Fin m → Z => (condCount A S : ℝ)) := by
    have hfun : (fun S : Fin m → Z => (condCount A S : ℝ)) =
        fun S => ∑ j : Fin m, A.indicator (fun _ => (1 : ℝ)) (S j) := by
      classical
      ext S
      rw [condCount_eq_card, Finset.card_eq_sum_ones, Nat.cast_sum,
        show condIndices A S = Finset.univ.filter (fun j => S j ∈ A) from
          Finset.ext fun j => by simp [mem_condIndices_iff],
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by simp [Set.indicator]
    rw [hfun]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const.indicator hAm).comp (measurable_pi_apply j)
  have hemp_m : Measurable (fun q : (Fin m → Z) × H => condEmpiricalRisk ℓ A q.1 q.2) := by
    have hsum_m : Measurable (fun q : (Fin m → Z) × H =>
        ∑ j ∈ condIndices A q.1, ℓ q.2 (q.1 j)) := by
      have hfun : (fun q : (Fin m → Z) × H => ∑ j ∈ condIndices A q.1, ℓ q.2 (q.1 j)) =
          fun q => ∑ j : Fin m, A.indicator (fun _ => (1 : ℝ)) (q.1 j) * ℓ q.2 (q.1 j) := by
        classical
        ext ⟨S, h'⟩
        rw [show condIndices A S = Finset.univ.filter (fun j => S j ∈ A) from
            Finset.ext fun j => by simp [mem_condIndices_iff],
          Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by
          by_cases hj : S j ∈ A <;> simp [Set.indicator, hj]
      rw [hfun]
      exact Finset.measurable_sum _ fun j _ =>
        ((measurable_const.indicator hAm).comp ((measurable_pi_apply j).comp measurable_fst)).mul
          (hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst)))
    have hfun : (fun q : (Fin m → Z) × H => condEmpiricalRisk ℓ A q.1 q.2) =
        fun q => (∑ j ∈ condIndices A q.1, ℓ q.2 (q.1 j)) / (condCount A q.1 : ℝ) := by
      ext ⟨S, h'⟩; rw [condEmpiricalRisk_eq_sum_div]
    rw [hfun]
    exact hsum_m.div (hcount_m.comp measurable_fst)
  let B : Set ((Fin m → Z) × H) :=
    {q | (0 : ℝ) < (condCount A q.1 : ℝ) ∧
      ((deterministicRisk ℓ (D[|A]) q.2 = 0 ∧ condEmpiricalRisk ℓ A q.1 q.2 ≠ 0) ∨
        (deterministicRisk ℓ (D[|A]) q.2 = 1 ∧ condEmpiricalRisk ℓ A q.1 q.2 ≠ 1))}
  have hBm : MeasurableSet B :=
    (measurableSet_lt measurable_const (hcount_m.comp measurable_fst)).inter
      (((htr_m.comp measurable_snd <| measurableSet_singleton 0).inter
        (hemp_m <| measurableSet_singleton 0).compl).union
       ((htr_m.comp measurable_snd <| measurableSet_singleton 1).inter
        (hemp_m <| measurableSet_singleton 1).compl))
  let χ : (Fin m → Z) → H → ℝ≥0∞ := fun S h' => B.indicator (fun _ => (1 : ℝ≥0∞)) (S, h')
  have hχm : Measurable (Function.uncurry χ) := measurable_const.indicator hBm
  have hslice : ∀ h' : H, ∫⁻ S, χ S h' ∂μS = 0 := by
    intro h'
    have hℓi : Measurable (ℓ h') := hℓ.comp (measurable_const.prodMk measurable_id)
    have hint_A : Integrable (ℓ h') (D[|A]) :=
      Integrable.of_mem_Icc 0 1 hℓi.aemeasurable (ae_of_all _ (hℓ01 h'))
    have hpart : (Set.univ : Set (Fin m → Z)) =
        ⋃ J : Finset (Fin m), {S : Fin m → Z | condIndices A S = J} := by ext S; simp
    have hmeas_rect : ∀ J : Finset (Fin m),
        MeasurableSet {S : Fin m → Z | condIndices A S = J} :=
      measurableSet_condIndices_eq hAm
    have hdisj : Pairwise fun J₁ J₂ : Finset (Fin m) =>
        Disjoint {S : Fin m → Z | condIndices A S = J₁}
          {S : Fin m → Z | condIndices A S = J₂} := by
      intro J₁ J₂ hne; rw [Set.disjoint_left]; intro S h1 h2; exact hne (h1.symm.trans h2)
    rw [← setLIntegral_univ, hpart, lintegral_iUnion hmeas_rect hdisj, tsum_fintype]
    refine Finset.sum_eq_zero fun J _ => ?_
    rcases Nat.eq_zero_or_pos #J with hJ0 | hJpos
    · refine setLIntegral_eq_zero (hmeas_rect J) ?_
      intro S hS
      rw [Set.mem_ofPred_eq] at hS
      have hnot : (S, h') ∉ B := by
        simp [B, condCount_eq_card, hS, Finset.card_eq_zero.mp hJ0]
      simp [χ, Set.indicator_of_notMem hnot]
    · let BJ : Set ({j : Fin m // j ∈ J} → Z) :=
        {S' | (deterministicRisk ℓ (D[|A]) h' = 0 ∧
                (∑ j : {j : Fin m // j ∈ J}, ℓ h' (S' j)) / (#J : ℝ) ≠ 0) ∨
              (deterministicRisk ℓ (D[|A]) h' = 1 ∧
                (∑ j : {j : Fin m // j ∈ J}, ℓ h' (S' j)) / (#J : ℝ) ≠ 1)}
      have hBJm : MeasurableSet BJ := by
        have havg : Measurable fun S' : {j : Fin m // j ∈ J} → Z =>
            (∑ j : {j : Fin m // j ∈ J}, ℓ h' (S' j)) / (#J : ℝ) :=
          (Finset.measurable_sum _ fun j _ => hℓi.comp (measurable_pi_apply j)).div_const _
        exact ((MeasurableSet.const _).inter (havg <| measurableSet_singleton 0).compl).union
          ((MeasurableSet.const _).inter (havg <| measurableSet_singleton 1).compl)
      have hcongr : ∫⁻ S in {S | condIndices A S = J}, χ S h' ∂μS =
          ∫⁻ S in {S | condIndices A S = J},
            BJ.indicator (fun _ => (1 : ℝ≥0∞)) (fun j => S j.1) ∂μS := by
        refine setLIntegral_congr_fun (hmeas_rect J) fun S hS => ?_
        rw [Set.mem_ofPred_eq] at hS
        have hiff : (S, h') ∈ B ↔ (fun j : {j : Fin m // j ∈ J} => S j.1) ∈ BJ := by
          have hsum_eq : (∑ j ∈ J, ℓ h' (S j)) =
              ∑ j : {j : Fin m // j ∈ J}, ℓ h' (S j.1) :=
            (Finset.sum_coe_sort J (fun j => ℓ h' (S j))).symm
          simp only [B, BJ, Set.mem_ofPred_eq, condCount_eq_card, condEmpiricalRisk_eq_sum_div,
            hS, Nat.cast_pos.2 hJpos, true_and, hsum_eq]
        by_cases hmem : (S, h') ∈ B
        · simp [χ, Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
        · simp [χ, Set.indicator_of_notMem hmem,
            Set.indicator_of_notMem (mt hiff.mpr hmem)]
      rw [hcongr, setLIntegral_condIndices_eq hA0 J (measurable_const.indicator hBJm)]
      have hzero_J : ∫⁻ S' : {j : Fin m // j ∈ J} → Z,
          BJ.indicator (fun _ => (1 : ℝ≥0∞)) S' ∂Measure.pi (fun _ => D[|A]) = 0 := by
        refine (lintegral_eq_zero_iff (measurable_const.indicator hBJm)).mpr ?_
        by_cases h0 : deterministicRisk ℓ (D[|A]) h' = 0
        · have h0ae : ∀ᵐ z ∂(D[|A]), ℓ h' z = 0 :=
            (integral_eq_zero_iff_of_nonneg (fun z => (hℓ01 h' z).1) hint_A).1
              (by simpa only [deterministicRisk_eq_integral] using h0)
          filter_upwards [ae_all_iff.2 fun j : {j : Fin m // j ∈ J} =>
            (Measure.tendsto_eval_ae_ae (μ := fun _ : {j : Fin m // j ∈ J} => D[|A])
              (i := j)).eventually h0ae] with S' hS'
          have hnot : S' ∉ BJ := by
            simp only [BJ, Set.mem_ofPred_eq, not_or, not_and, not_not]
            exact ⟨fun _ => by simp [hS'], fun h1 => absurd (h0.symm.trans h1) zero_ne_one⟩
          simp [Set.indicator_of_notMem hnot]
        by_cases h1 : deterministicRisk ℓ (D[|A]) h' = 1
        · have h1ae : ∀ᵐ z ∂(D[|A]), ℓ h' z = 1 :=
            ((integral_eq_zero_iff_of_nonneg (fun z => sub_nonneg.2 (hℓ01 h' z).2)
              ((integrable_const 1).sub hint_A)).1
              (by simp [integral_sub (integrable_const 1) hint_A,
                show ∫ z, ℓ h' z ∂(D[|A]) = 1 from by
                  simpa only [deterministicRisk_eq_integral] using h1])).mono
              fun _ h => (sub_eq_zero.1 h).symm
          filter_upwards [ae_all_iff.2 fun j : {j : Fin m // j ∈ J} =>
            (Measure.tendsto_eval_ae_ae (μ := fun _ : {j : Fin m // j ∈ J} => D[|A])
              (i := j)).eventually h1ae] with S' hS'
          have hnot : S' ∉ BJ := by
            simp only [BJ, Set.mem_ofPred_eq, not_or, not_and, not_not]
            refine ⟨fun h => absurd h h0, fun _ => ?_⟩
            simp [hS', (Nat.cast_pos.2 hJpos).ne']
          simp [Set.indicator_of_notMem hnot]
        · exact ae_of_all _ fun S' => by
            have hnot : S' ∉ BJ := by simp [BJ, h0, h1]
            simp [Set.indicator_of_notMem hnot]
      rw [hzero_J, mul_zero]
  have hswap : ∫⁻ S, (∫⁻ h', χ S h' ∂P) ∂μS = 0 := by
    rw [lintegral_lintegral_swap hχm.aemeasurable]
    simp [hslice]
  have hzero_S : ∀ᵐ S ∂μS, ∫⁻ h', χ S h' ∂P = 0 :=
    (lintegral_eq_zero_iff hχm.lintegral_prod_right).1 hswap
  filter_upwards [hzero_S] with S hS hcnt
  have hzero_h : ∀ᵐ h' ∂P, χ S h' = 0 :=
    (lintegral_eq_zero_iff (hχm.comp (measurable_const.prodMk measurable_id))).1 hS
  filter_upwards [hzero_h] with h' hh'
  have hnot : (S, h') ∉ B := by
    intro hmem
    simp [χ, Set.indicator_of_mem hmem] at hh'
  simp only [B, Set.mem_ofPred_eq, not_and, not_or, not_not] at hnot
  exact hnot (Nat.cast_pos.2 hcnt)

/-- General event form of **Theorem 1 (Conditional PAC-Bayes, `prop:conditional_PB`,
`main.tex:313-322`)**: for any measurable conditioning event `A` with `D A ≠ 0`, `m ≥ 1`, prior
`P` over an arbitrary measurable hypothesis space `H`, and `δ > 0`, the samples on which some
posterior `Q` with `KL(Q ‖ P) < ∞` violates
`m_A(S) · kl(𝔼_Q L_{S_A} ‖ 𝔼_{D[|A]} 𝔼_Q ℓ) ≤ KL(Q ‖ P) + log(2√m / δ)`
have probability at most `δ`. -/
theorem conditional_pacBayes_event {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) {A : Set Z} (hAm : MeasurableSet A) (hA0 : D A ≠ 0)
    {m : ℕ} (hm : 0 < m) (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D) {S | ∃ Q : Measure H, IsProbabilityMeasure Q ∧
      klDiv Q P ≠ ⊤ ∧ (klDiv Q P).toReal + Real.log (2 * √m / δ) <
        (condCount A S : ℝ) * binaryKL (∫ h', condEmpiricalRisk ℓ A S h' ∂Q)
          (∫ z, pointwiseStochasticRisk ℓ Q z ∂(D[|A]))} ≤
      ENNReal.ofReal δ := by
  have : IsProbabilityMeasure (D[|A]) := cond_isProbabilityMeasure hA0
  have htr_m : Measurable (deterministicRisk ℓ (D[|A])) :=
    measurable_trueRisk_of_measurable hℓ hℓ01
  set F : (Fin m → Z) → H → ℝ≥0∞ := fun S h' =>
    ENNReal.ofReal (Real.exp ((condCount A S : ℝ) *
      binaryKL (condEmpiricalRisk ℓ A S h') (deterministicRisk ℓ (D[|A]) h')))
  have hFm : Measurable (Function.uncurry F) :=
    (measurable_condCount_mul_binaryKL hℓ hAm htr_m m).exp.ennreal_ofReal
  have hB : ∀ h' : H, ∫⁻ S, F S h' ∂Measure.pi (fun _ : Fin m => D) ≤ ENNReal.ofReal (2 * √m) :=
    fun h' => lintegral_condEmpiricalRisk_exp_le_two_sqrt (ℓ := ℓ) (h' := h')
      (hℓ.comp (measurable_const.prodMk measurable_id)) (hℓ01 h') hAm hA0 hm
  have hmarkov := measure_ofReal_div_le_lintegral_le_of_measurable
    (Measure.pi fun _ : Fin m => D) P hFm hB (by positivity) hδ
  refine le_trans (measure_mono_ae ?_) hmarkov
  filter_upwards [ae_prior_boundary_condEmpiricalRisk hℓ hℓ01 hAm hA0 m P] with S hS hbad
  obtain ⟨Q, hQ, hQP, hlt⟩ := hbad
  by_contra hltB
  rw [not_le] at hltB
  rcases Nat.eq_zero_or_pos (condCount A S) with hc0 | hcpos
  · have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ h', F S h' ∂P := by
      have heq : (fun h' : H => F S h') = fun _ => 1 := by ext h'; simp [F, hc0]
      rw [heq, lintegral_const, measure_univ, mul_one]
    have hBgt1 : (1 : ℝ) < 2 * √m / δ := by
      have h1lt : ENNReal.ofReal 1 < ENNReal.ofReal (2 * √m / δ) := by
        simpa only [ENNReal.ofReal_one] using h1.trans_lt hltB
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1lt
    have hlog0 : 0 ≤ Real.log (2 * √m / δ) := Real.log_nonneg hBgt1.le
    rw [hc0, Nat.cast_zero, zero_mul] at hlt
    linarith [ENNReal.toReal_nonneg (a := klDiv Q P)]
  · have hcond_m : Measurable (fun h' : H => condEmpiricalRisk ℓ A S h') := by
      have hfun : (fun h' : H => condEmpiricalRisk ℓ A S h') =
          fun h' => (∑ j ∈ condIndices A S, ℓ h' (S j)) / (condCount A S : ℝ) := by
        ext h'; rw [condEmpiricalRisk_eq_sum_div]
      rw [hfun]
      exact (Finset.measurable_sum _ fun j _ =>
        hℓ.comp (measurable_id.prodMk measurable_const)).div_const _
    have hcm := changeOfMeasure_binaryKL_step hQP
      (fun h' => condEmpiricalRisk_mem_Icc A S (hℓ01 h'))
      (fun h' => Cslib.MachineLearning.trueRisk_mem_Icc ℓ (D[|A]) (hℓ01 h'))
      hcond_m htr_m
      ((hS hcpos).mono fun _ hx => hx.1) ((hS hcpos).mono fun _ hx => hx.2)
      (Nat.cast_pos.2 hcpos) hltB
    have hsw : ∫ h', deterministicRisk ℓ (D[|A]) h' ∂Q =
        ∫ z, pointwiseStochasticRisk ℓ Q z ∂(D[|A]) := by
      rw [← stochasticRisk_eq_integral, stochasticRisk_eq_integral_pointwise hℓ hℓ01 (D[|A]) Q]
    rw [hsw] at hcm
    linarith

/-- **Theorem 1, part 1 (Conditional PAC-Bayes on `b_D^Q(h)`, `prop:conditional_PB`,
`main.tex:316`)**: for any fixed hypothesis `h` with `D {ℓ(h, z) = 0} ≠ 0`, `m ≥ 1`, and `δ > 0`,
with probability at least `1 - δ` over `S ∼ D^m`, every posterior `Q` with `KL(Q ‖ P) < ∞`
satisfies `kl(b̂_S^Q(h) ‖ b_D^Q(h)) ≤ (KL(Q ‖ P) + log(2√m / δ)) / m_{(h, 0)}` whenever
`m_{(h, 0)} > 0`. -/
theorem conditional_pacBayes_correct {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) (h : H)
    (hpos0 : D (correctSet ℓ h) ≠ 0) {m : ℕ} (hm : 0 < m)
    (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D) {S | 0 < condCount (correctSet ℓ h) S ∧
      ∃ Q : Measure H, IsProbabilityMeasure Q ∧ klDiv Q P ≠ ⊤ ∧
        ((klDiv Q P).toReal + Real.log (2 * √m / δ)) / condCount (correctSet ℓ h) S <
          binaryKL (empiricalCorrectCondRisk ℓ S Q h) (correctCondRisk ℓ D Q h)} ≤
      ENNReal.ofReal δ := by
  have hAm : MeasurableSet (correctSet ℓ h) :=
    measurableSet_correctSet (hℓ.comp (measurable_const.prodMk measurable_id))
  refine (measure_mono fun S hS => ?_).trans
    (conditional_pacBayes_event hℓ hℓ01 hAm hpos0 hm P hδ)
  obtain ⟨hcpos, Q, hQ, hQP, hlt⟩ := hS
  refine ⟨Q, hQ, hQP, ?_⟩
  rw [empiricalCorrectCondRisk_eq_integral, correctCondRisk_eq_integral] at hlt
  rw [div_lt_iff₀ (Nat.cast_pos.2 hcpos)] at hlt
  linarith

/-- **Theorem 1, part 2 (Conditional PAC-Bayes on `c_D^Q(h)`, `prop:conditional_PB`,
`main.tex:317`)**: for any fixed hypothesis `h` with `D {ℓ(h, z) = 1} ≠ 0`, `m ≥ 1`, and `δ > 0`,
with probability at least `1 - δ` over `S ∼ D^m`, every posterior `Q` with `KL(Q ‖ P) < ∞`
satisfies `kl(ĉ_S^Q(h) ‖ c_D^Q(h)) ≤ (KL(Q ‖ P) + log(2√m / δ)) / m_{(h, 1)}` whenever
`m_{(h, 1)} > 0`. -/
theorem conditional_pacBayes_error {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) (h : H)
    (hpos1 : D (errorSet ℓ h) ≠ 0) {m : ℕ} (hm : 0 < m)
    (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D) {S | 0 < condCount (errorSet ℓ h) S ∧
      ∃ Q : Measure H, IsProbabilityMeasure Q ∧ klDiv Q P ≠ ⊤ ∧
        ((klDiv Q P).toReal + Real.log (2 * √m / δ)) / condCount (errorSet ℓ h) S <
          binaryKL (empiricalErrorCondRisk ℓ S Q h) (errorCondRisk ℓ D Q h)} ≤
      ENNReal.ofReal δ := by
  have hAm : MeasurableSet (errorSet ℓ h) :=
    measurableSet_errorSet (hℓ.comp (measurable_const.prodMk measurable_id))
  refine (measure_mono fun S hS => ?_).trans
    (conditional_pacBayes_event hℓ hℓ01 hAm hpos1 hm P hδ)
  obtain ⟨hcpos, Q, hQ, hQP, hlt⟩ := hS
  refine ⟨Q, hQ, hQP, ?_⟩
  rw [empiricalErrorCondRisk_eq_integral, errorCondRisk_eq_integral] at hlt
  rw [div_lt_iff₀ (Nat.cast_pos.2 hcpos)] at hlt
  linarith

/-- **Theorem 1 (Conditional PAC-Bayes, combined statement, `prop:conditional_PB`,
`main.tex:313-322`)**: both the `b_D^Q(h)` and `c_D^Q(h)` PAC-Bayes-kl bounds hold individually
with probability at least `1 - δ` for all `Q` over `H` simultaneously. -/
theorem conditional_pacBayes {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) (h : H)
    (hpos0 : D (correctSet ℓ h) ≠ 0) (hpos1 : D (errorSet ℓ h) ≠ 0)
    {m : ℕ} (hm : 0 < m) (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D) {S | 0 < condCount (correctSet ℓ h) S ∧
      ∃ Q : Measure H, IsProbabilityMeasure Q ∧ klDiv Q P ≠ ⊤ ∧
        ((klDiv Q P).toReal + Real.log (2 * √m / δ)) / condCount (correctSet ℓ h) S <
          binaryKL (empiricalCorrectCondRisk ℓ S Q h) (correctCondRisk ℓ D Q h)} ≤
        ENNReal.ofReal δ ∧
    Measure.pi (fun _ : Fin m => D) {S | 0 < condCount (errorSet ℓ h) S ∧
      ∃ Q : Measure H, IsProbabilityMeasure Q ∧ klDiv Q P ≠ ⊤ ∧
        ((klDiv Q P).toReal + Real.log (2 * √m / δ)) / condCount (errorSet ℓ h) S <
          binaryKL (empiricalErrorCondRisk ℓ S Q h) (errorCondRisk ℓ D Q h)} ≤
        ENNReal.ofReal δ :=
  ⟨conditional_pacBayes_correct hℓ hℓ01 h hpos0 hm P hδ,
   conditional_pacBayes_error hℓ hℓ01 h hpos1 hm P hδ⟩

/-- **Theorem 1, general event `1 - δ` form (`prop:conditional_PB`, `main.tex:313-322`)**:
with probability at least `1 - δ` over `S ∼ D^m`, every posterior `Q` with `KL(Q ‖ P) < ∞`
satisfies `m_A(S) · kl(𝔼_Q L_{S_A} ‖ 𝔼_{D[|A]} 𝔼_Q ℓ) ≤ KL(Q ‖ P) + log(2√m / δ)`. -/
theorem conditional_pacBayes_event_prob {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) {A : Set Z} (hAm : MeasurableSet A) (hA0 : D A ≠ 0)
    {m : ℕ} (hm : 0 < m) (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | ∀ Q : Measure H, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        (condCount A S : ℝ) * binaryKL (∫ h', condEmpiricalRisk ℓ A S h' ∂Q)
          (∫ z, pointwiseStochasticRisk ℓ Q z ∂(D[|A])) ≤
            (klDiv Q P).toReal + Real.log (2 * √m / δ)} := by
  have hge := prob_compl_ge_one_sub_of_le (μ := Measure.pi (fun _ : Fin m => D)) hδ.le
    (conditional_pacBayes_event (D := D) hℓ hℓ01 hAm hA0 hm P hδ)
  refine hge.trans (measure_mono fun S hS Q hQ hQP => ?_)
  by_contra hnot
  exact hS ⟨Q, hQ, hQP, lt_of_not_ge hnot⟩

/-- **Theorem 1, part 1 (`1 - δ` form on `b_D^Q(h)`, `prop:conditional_PB`,
`main.tex:316`)**: with probability at least `1 - δ` over `S ∼ D^m`, whenever `m_{(h, 0)} > 0`,
every posterior `Q` with `KL(Q ‖ P) < ∞` satisfies the conditional `b_D^Q(h)` bound. -/
theorem conditional_pacBayes_correct_prob {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) (h : H)
    (hpos0 : D (correctSet ℓ h) ≠ 0) {m : ℕ} (hm : 0 < m)
    (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | 0 < condCount (correctSet ℓ h) S →
        ∀ Q : Measure H, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
          binaryKL (empiricalCorrectCondRisk ℓ S Q h) (correctCondRisk ℓ D Q h) ≤
            ((klDiv Q P).toReal + Real.log (2 * √m / δ)) /
              condCount (correctSet ℓ h) S} := by
  have hge := prob_compl_ge_one_sub_of_le (μ := Measure.pi (fun _ : Fin m => D)) hδ.le
    (conditional_pacBayes_correct (D := D) hℓ hℓ01 h hpos0 hm P hδ)
  refine hge.trans (measure_mono fun S hS hc Q hQ hQP => ?_)
  by_contra hnot
  exact hS ⟨hc, Q, hQ, hQP, lt_of_not_ge hnot⟩

/-- **Theorem 1, part 2 (`1 - δ` form on `c_D^Q(h)`, `prop:conditional_PB`,
`main.tex:317`)**: with probability at least `1 - δ` over `S ∼ D^m`, whenever `m_{(h, 1)} > 0`,
every posterior `Q` with `KL(Q ‖ P) < ∞` satisfies the conditional `c_D^Q(h)` bound. -/
theorem conditional_pacBayes_error_prob {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) (h : H)
    (hpos1 : D (errorSet ℓ h) ≠ 0) {m : ℕ} (hm : 0 < m)
    (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | 0 < condCount (errorSet ℓ h) S →
        ∀ Q : Measure H, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
          binaryKL (empiricalErrorCondRisk ℓ S Q h) (errorCondRisk ℓ D Q h) ≤
            ((klDiv Q P).toReal + Real.log (2 * √m / δ)) /
              condCount (errorSet ℓ h) S} := by
  have hge := prob_compl_ge_one_sub_of_le (μ := Measure.pi (fun _ : Fin m => D)) hδ.le
    (conditional_pacBayes_error (D := D) hℓ hℓ01 h hpos1 hm P hδ)
  refine hge.trans (measure_mono fun S hS hc Q hQ hQP => ?_)
  by_contra hnot
  exact hS ⟨hc, Q, hQ, hQP, lt_of_not_ge hnot⟩

/-- **Theorem 1 (`1 - δ` combined statement, `prop:conditional_PB`, `main.tex:313-322`)**:
both conditional PAC-Bayes-kl bounds hold individually with probability at least `1 - δ`. -/
theorem conditional_pacBayes_prob {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) (h : H)
    (hpos0 : D (correctSet ℓ h) ≠ 0) (hpos1 : D (errorSet ℓ h) ≠ 0)
    {m : ℕ} (hm : 0 < m) (P : Measure H) [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | 0 < condCount (correctSet ℓ h) S →
        ∀ Q : Measure H, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
          binaryKL (empiricalCorrectCondRisk ℓ S Q h) (correctCondRisk ℓ D Q h) ≤
            ((klDiv Q P).toReal + Real.log (2 * √m / δ)) /
              condCount (correctSet ℓ h) S} ∧
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => D)
      {S | 0 < condCount (errorSet ℓ h) S →
        ∀ Q : Measure H, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
          binaryKL (empiricalErrorCondRisk ℓ S Q h) (errorCondRisk ℓ D Q h) ≤
            ((klDiv Q P).toReal + Real.log (2 * √m / δ)) /
              condCount (errorSet ℓ h) S} :=
  ⟨conditional_pacBayes_correct_prob hℓ hℓ01 h hpos0 hm P hδ,
   conditional_pacBayes_error_prob hℓ hℓ01 h hpos1 hm P hδ⟩

end ConditionalPACBayes

end Papers.arxiv_2510_25569
