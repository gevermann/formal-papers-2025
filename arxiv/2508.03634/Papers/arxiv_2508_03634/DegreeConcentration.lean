module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Teng Liu, Aleksa Milojević,
   Benny Sudakov, "Cyclic Subsets of Tournaments", arXiv:2508.03634,
   https://arxiv.org/abs/2508.03634v1, DOI: https://doi.org/10.1002/rsa.70056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Probability.Distributions.SetBernoulli

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.Probability.Combinatorics.SchwartzJanson
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.ChernoffKL
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Degree Concentration Under Vertex Sampling in Digraphs and Tournaments (`arXiv:2508.03634`)

This module formalizes the vertex-sampling degree-concentration and `o(1)` error-sequence lifting
infrastructure for `p`-biased random induced subdigraphs and subtournaments under Mathlib's
set-Bernoulli measure `setBer((Set.univ : Set V), p)` from Hunter, Liu, Milojević, and Sudakov,
*Cyclic subsets of tournaments* (`arXiv:2508.03634`, Section 3 and Section 4):

1. **Induced-digraph degree bridges and set-Bernoulli bijection transport**:
   identities `inDegree_induce_eq_ncard` and `outDegree_induce_eq_ncard` relating
   degrees in `D.induce U` to `(D.inNeighborSet v.1 ∩ U).ncard` and
   `(D.outNeighborSet v.1 ∩ U).ncard`, plus `setBernoulli_real_equiv_image_eq` transporting
   `setBer(Set.univ, p)` probabilities along arbitrary vertex bijections `V ≃ W`.
2. **Additive Hoeffding / binary-KL binomial concentration under `setBer(Set.univ, p)`**:
   subset-relative one-sided and two-sided exponential tail bounds
   (`setBernoulli_real_ncard_inter_ge_add_le_exp`,
   `setBernoulli_real_ncard_inter_le_sub_le_exp`,
   `setBernoulli_real_abs_ncard_inter_sub_ge_finset_le`) for `(S ∩ U).ncard` when
   `U ⊆ (W : Set V)`, and the `[Fintype V]` specialization
   `setBernoulli_real_abs_ncard_inter_sub_ge_card_le`, proved from
   `ProbabilityTheory.hasLaw_ncard_inter_setBernoulli`, binary-KL Chernoff bounds, and binary
   Pinsker (`2 * (q - p) ^ 2 ≤ binaryKLDiv q p`), handling `U = ∅` cleanly with zero `/ 0`.
3. **Reusable `ε`-`N` to `o(1)` tournament sequence lifts**:
   `IsTournament.exists_tendsto_zero_le_of_eventually` and
   `IsTournament.exists_two_tendsto_zero_le_of_eventually`, lifting universal `∀ σ > 0,
   ∃ N : ℕ, ...` bounds on finite tournaments to explicit `ℕ → ℝ` sequences tending to `0` at
   `Filter.atTop` via transport along `Fintype.equivFin V` to the finite set of tournaments on
   `Fin n`.
4. **Sampled degree-ratio concentration and low-indegree vertex counts**:
   subset-restricted simultaneous indegree/outdegree ratio concentration
   `eventually_setBernoulli_induce_degree_ratio_sub_le` (applicable to both `T` and
   `T[A]`, `T[B]`), full-digraph two-sided concentration
   `eventually_setBernoulli_degree_ratio_sub_le`, tournament quantitative and `o(1)` forms
   `IsTournament.eventually_setBernoulli_inDegree_ratio_sub_le`,
   `IsTournament.eventually_setBernoulli_forall_inDegree_ratio_sub_le`, and
   `IsTournament.exists_tendsto_zero_inDegree_ratio_sub_le`, low-indegree vertex-count
   transfers `IsTournament.eventually_setBernoulli_low_inDegree_ncard_le` and
   `IsTournament.exists_tendsto_zero_low_inDegree_ncard_le`, and the joint `[Nontrivial]`
   witness `exists_nontrivial_tournament_degree_concentration_witness`.

## Main declarations

- `inDegree_induce_eq_ncard`, `outDegree_induce_eq_ncard`,
  `setBernoulli_real_equiv_image_eq`
- `setBernoulli_real_ncard_inter_ge_add_le_exp`,
  `setBernoulli_real_ncard_inter_le_sub_le_exp`,
  `setBernoulli_real_abs_ncard_inter_sub_ge_finset_le`,
  `setBernoulli_real_abs_ncard_inter_sub_ge_card_le`
- `IsTournament.exists_tendsto_zero_le_of_eventually`,
  `IsTournament.exists_two_tendsto_zero_le_of_eventually`
- `eventually_setBernoulli_induce_degree_ratio_sub_le`,
  `eventually_setBernoulli_degree_ratio_sub_le`,
  `IsTournament.eventually_setBernoulli_inDegree_ratio_sub_le`,
  `IsTournament.eventually_setBernoulli_forall_inDegree_ratio_sub_le`,
  `IsTournament.exists_tendsto_zero_inDegree_ratio_sub_le`
- `IsTournament.eventually_setBernoulli_low_inDegree_ncard_le`,
  `IsTournament.exists_tendsto_zero_low_inDegree_ncard_le`,
  `exists_nontrivial_tournament_degree_concentration_witness`

## Source correspondence

- `main.tex`:
  - Lines 358–363 and 381–383 (additive Chernoff–Hoeffding concentration for sampled vertex sets
    and neighborhoods): `setBernoulli_real_ncard_inter_ge_add_le_exp`,
    `setBernoulli_real_ncard_inter_le_sub_le_exp`,
    `setBernoulli_real_abs_ncard_inter_sub_ge_finset_le`,
    `setBernoulli_real_abs_ncard_inter_sub_ge_card_le`.
  - `\label{claim:controlling the degrees 1}` (lines 351–368) and subset-induced applications to
    `T[A]`, `T[B]`, and `T` (lines 419–420 and 483–491):
    `inDegree_induce_eq_ncard`, `outDegree_induce_eq_ncard`,
    `eventually_setBernoulli_induce_degree_ratio_sub_le`,
    `eventually_setBernoulli_degree_ratio_sub_le`,
    `IsTournament.eventually_setBernoulli_inDegree_ratio_sub_le`,
    `IsTournament.eventually_setBernoulli_forall_inDegree_ratio_sub_le`,
    `IsTournament.exists_tendsto_zero_le_of_eventually`,
    `IsTournament.exists_two_tendsto_zero_le_of_eventually`,
    `IsTournament.exists_tendsto_zero_inDegree_ratio_sub_le`.
  - `\label{claim:controlling the degrees 2}` (lines 371–386):
    `IsTournament.eventually_setBernoulli_low_inDegree_ncard_le`,
    `IsTournament.exists_tendsto_zero_low_inDegree_ncard_le`,
    `exists_nontrivial_tournament_degree_concentration_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03634

open Digraph Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

universe u

/-! ### 1. Induced-Digraph Degree Bridges and Set-Bernoulli Bijection Transport -/

section InducedDegreesAndTransport

/-- In an induced subdigraph `D.induce U` on a finite vertex subset `U : Set V`, the indegree of
`v : U` equals `(D.inNeighborSet v.1 ∩ U).ncard`. -/
theorem inDegree_induce_eq_ncard {V : Type*} (D : Digraph V) (U : Set V) [Fintype U] (v : U) :
    (D.induce U).inDegree v = (D.inNeighborSet v.1 ∩ U).ncard := by
  rw [inDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext u
  simp only [Set.mem_image, mem_inNeighborSet_iff, induce_adj, Set.mem_inter_iff]
  exact ⟨fun ⟨x, hx, hxu⟩ ↦ ⟨hxu ▸ hx, hxu ▸ x.2⟩, fun ⟨huv, huU⟩ ↦ ⟨⟨u, huU⟩, huv, rfl⟩⟩

/-- In an induced subdigraph `D.induce U` on a finite vertex subset `U : Set V`, the outdegree of
`v : U` equals `(D.outNeighborSet v.1 ∩ U).ncard`. -/
theorem outDegree_induce_eq_ncard {V : Type*} (D : Digraph V) (U : Set V) [Fintype U] (v : U) :
    (D.induce U).outDegree v = (D.outNeighborSet v.1 ∩ U).ncard := by
  rw [← inDegree_reverse, reverse_induce, inDegree_induce_eq_ncard, inNeighborSet_reverse]

/-- Transporting `setBer((Set.univ : Set V), p)` along any bijection `e : V ≃ W` onto a finite type
`W` preserves the real probability of any subset property `Q : Set W → Prop`. -/
theorem setBernoulli_real_equiv_image_eq {V W : Type*} [Finite W] (e : V ≃ W)
    (p : unitInterval) (Q : Set W → Prop) :
    (setBer((Set.univ : Set V), p)).real {S : Set V | Q (e '' S)} =
      (setBer((Set.univ : Set W), p)).real {S' : Set W | Q S'} := by
  have huniv : e '' (Set.univ : Set V) = (Set.univ : Set W) := by
    ext w
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm w, trivial, e.apply_symm_apply w⟩⟩
  have hmap : (setBer((Set.univ : Set V), p)).map (Set.image e) =
      setBer((Set.univ : Set W), p) := by
    rw [ProbabilityTheory.map_image_setBernoulli_of_injective e.injective _ p, huniv]
  have hm_img : Measurable (Set.image e) :=
    ProbabilityTheory.measurable_image_set_of_injective e.injective
  have hm_Q : MeasurableSet {S' : Set W | Q S'} := (Set.toFinite _).countable.measurableSet
  rw [← hmap, Measure.real, Measure.real, Measure.map_apply hm_img hm_Q]
  rfl

end InducedDegreesAndTransport

/-! ### 2. Additive Hoeffding / Binary-KL Binomial Concentration Under `setBer` -/

section AdditiveBinomialConcentration

/-- Scalar binary Pinsker inequality `2 * (q - p) ^ 2 ≤ binaryKLDiv q p` for `q ∈ [0, 1]` and
`p ∈ (0, 1)`. -/
private lemma two_mul_sq_sub_le_binaryKLDiv {q p : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    2 * (q - p) ^ 2 ≤ InformationTheory.binaryKLDiv q p := by
  let qu : unitInterval := ⟨q, hq₀, hq₁⟩
  let pu : unitInterval := ⟨p, hp₀.le, hp₁.le⟩
  have hpin := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL qu pu
  rw [InformationTheory.binaryKL_of_pos_of_lt_one qu hp₀ hp₁] at hpin
  change ENNReal.ofReal (2 * (q - p) ^ 2) ≤
    ENNReal.ofReal (InformationTheory.binaryKLDiv q p) at hpin
  exact (ENNReal.ofReal_le_ofReal_iff
    (InformationTheory.binaryKLDiv_nonneg ⟨hq₀, hq₁⟩ ⟨hp₀, hp₁⟩)).mp hpin

/-- Upper-tail Hoeffding inequality on `Bin(m, p)` relative to an ambient bound `m ≤ w`. -/
private lemma binomial_real_ge_add_le_exp_of_le {m w : ℕ} (hmw : m ≤ w) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    Bin(m, p).real {k : ℕ | (p : ℝ) * (m : ℝ) + ε * (w : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (w : ℝ)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw_pos
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  · let μ : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, p)
    let X : Fin m → (Fin m → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
    have hsum_law : HasLaw (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, ω i) Bin(m, p) μ := by
      simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin m) p
    rw [← hsum_law.measureReal_eq
      (p := fun k : ℕ ↦ (p : ℝ) * (m : ℝ) + ε * (w : ℝ) ≤ (k : ℝ)) .of_discrete]
    have hset : {ω : Fin m → ℕ | (p : ℝ) * (m : ℝ) + ε * (w : ℝ) ≤ ((∑ i : Fin m, ω i : ℕ) : ℝ)} =
        {ω : Fin m → ℕ | (p : ℝ) * (m : ℝ) + ε * (w : ℝ) ≤ ∑ i : Fin m, X i ω} := by
      ext ω; simp [X]
    rw [hset]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hw_real : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
      have hempty : {ω : Fin 0 → ℕ |
          (p : ℝ) * ((0 : ℕ) : ℝ) + ε * (w : ℝ) ≤ ∑ i : Fin 0, X i ω} = ∅ := by
        ext ω
        simp only [Nat.cast_zero, mul_zero, zero_add, Finset.univ_eq_empty, Finset.sum_empty,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact mul_pos hε hw_real
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
    · have hindep : iIndepFun X μ := by
        simpa [X, μ, Function.comp_def] using
          (iIndepFun_eval_pi_bernoulliMeasure (Fin m) p).comp
            (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
      have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (X i) μ := fun i _ ↦
        (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ p) i).aemeasurable
      have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
        fun i _ ↦ by
          have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ p) i
          have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
            measurableSet_setOfPred.mp isClosed_Icc.measurableSet
          rw [hlaw.ae_iff hm, ae_iff]
          exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
            (by simp) (by simp)
      have hmean : (∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, X i ω ∂μ) = (m : ℝ) * (p : ℝ) := by
        have hcoord : ∀ i : Fin m, ∫ ω, X i ω ∂μ = (p : ℝ) := fun i ↦
          TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
            (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ p) i)
        simp [hcoord]
      have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hmw_real : (m : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hmw
      set q : ℝ := (p : ℝ) + ε * (w : ℝ) / (m : ℝ)
      have hqm : q * ((Finset.univ : Finset (Fin m)).card : ℝ) =
          (p : ℝ) * (m : ℝ) + ε * (w : ℝ) := by
        rw [Finset.card_fin]
        dsimp only [q]
        field_simp [hm_real.ne']
      rw [← hqm]
      by_cases hq1 : q ≤ 1
      · have hpq : (p : ℝ) ≤ q := by
          dsimp only [q]
          linarith [div_pos (mul_pos hε (Nat.cast_pos.mpr hw_pos)) hm_real]
        have hkl := hindep.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
          hmeas hbdd hp₀ hp₁ (by simpa [Finset.card_fin] using hmean.le) hpq hq1
        refine hkl.trans (Real.exp_le_exp.mpr ?_)
        rw [Finset.card_fin]
        have hpin := two_mul_sq_sub_le_binaryKLDiv (hp₀.le.trans hpq) hq1 hp₀ hp₁
        have hqp : q - (p : ℝ) = ε * (w : ℝ) / (m : ℝ) := by dsimp only [q]; ring
        rw [hqp] at hpin
        have hmul_pin : 2 * ε ^ 2 * (w : ℝ) * ((w : ℝ) / (m : ℝ)) ≤
            (m : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ) := by
          calc
            2 * ε ^ 2 * (w : ℝ) * ((w : ℝ) / (m : ℝ))
              = (m : ℝ) * (2 * (ε * (w : ℝ) / (m : ℝ)) ^ 2) := by field_simp [hm_real.ne']
            _ ≤ (m : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ) :=
              mul_le_mul_of_nonneg_left hpin hm_real.le
        have hratio_ge : 1 ≤ (w : ℝ) / (m : ℝ) := (one_le_div hm_real).mpr hmw_real
        have hw_nn : 0 ≤ 2 * ε ^ 2 * (w : ℝ) := by positivity
        have hbase : 2 * ε ^ 2 * (w : ℝ) ≤ 2 * ε ^ 2 * (w : ℝ) * ((w : ℝ) / (m : ℝ)) :=
          le_mul_of_one_le_right hw_nn hratio_ge
        linarith
      · push Not at hq1
        have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩
        rw [measureReal_sum_ge_eq_zero_of_one_lt hne hq1
          (fun i hi ↦ (hbdd i hi).mono fun _ hω ↦ hω.2)]
        exact (Real.exp_pos _).le

/-- Lower-tail Hoeffding inequality on `Bin(m, p)` relative to an ambient bound `m ≤ w`. -/
private lemma binomial_real_le_sub_le_exp_of_le {m w : ℕ} (hmw : m ≤ w) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    Bin(m, p).real {k : ℕ | (k : ℝ) ≤ (p : ℝ) * (m : ℝ) - ε * (w : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (w : ℝ)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw_pos
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  · let μ : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, p)
    let X : Fin m → (Fin m → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
    have hsum_law : HasLaw (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, ω i) Bin(m, p) μ := by
      simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin m) p
    rw [← hsum_law.measureReal_eq
      (p := fun k : ℕ ↦ (k : ℝ) ≤ (p : ℝ) * (m : ℝ) - ε * (w : ℝ)) .of_discrete]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hw_real : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
      have hempty : {ω : Fin 0 → ℕ |
          ((∑ i : Fin 0, ω i : ℕ) : ℝ) ≤ (p : ℝ) * ((0 : ℕ) : ℝ) - ε * (w : ℝ)} = ∅ := by
        ext ω
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_sub,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, neg_lt_zero]
        exact mul_pos hε hw_real
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
    · have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hmw_real : (m : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hmw
      set q : ℝ := (p : ℝ) - ε * (w : ℝ) / (m : ℝ)
      by_cases hq0 : 0 ≤ q
      · have hset : {ω : Fin m → ℕ |
            ((∑ i : Fin m, ω i : ℕ) : ℝ) ≤ (p : ℝ) * (m : ℝ) - ε * (w : ℝ)} =
            {ω : Fin m → ℕ |
              ∑ i : Fin m, X i ω ≤ q * ((Finset.univ : Finset (Fin m)).card : ℝ)} := by
          ext ω
          have hqm : q * (m : ℝ) = (p : ℝ) * (m : ℝ) - ε * (w : ℝ) := by
            dsimp only [q]; field_simp [hm_real.ne']
          simp [X, hqm]
        rw [hset]
        have hindep : iIndepFun X μ := by
          simpa [X, μ, Function.comp_def] using
            (iIndepFun_eval_pi_bernoulliMeasure (Fin m) p).comp
              (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
        have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (X i) μ := fun i _ ↦
          (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ p) i).aemeasurable
        have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
          fun i _ ↦ by
            have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ p) i
            have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
              measurableSet_setOfPred.mp isClosed_Icc.measurableSet
            rw [hlaw.ae_iff hm, ae_iff]
            exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
              (by simp) (by simp)
        have hmean : (∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, X i ω ∂μ) = (m : ℝ) * (p : ℝ) := by
          have hcoord : ∀ i : Fin m, ∫ ω, X i ω ∂μ = (p : ℝ) := fun i ↦
            TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
              (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ p) i)
          simp [hcoord]
        have hqp : q ≤ (p : ℝ) := by
          dsimp only [q]
          linarith [div_pos (mul_pos hε (Nat.cast_pos.mpr hw_pos)) hm_real]
        have hkl := hindep.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
          hmeas hbdd hp₀ hp₁ (by simpa [Finset.card_fin] using hmean.symm.le) hq0 hqp
        refine hkl.trans (Real.exp_le_exp.mpr ?_)
        rw [Finset.card_fin]
        have hpin := two_mul_sq_sub_le_binaryKLDiv hq0 (hqp.trans hp₁.le) hp₀ hp₁
        have hqp_eq : (q - (p : ℝ)) ^ 2 = (ε * (w : ℝ) / (m : ℝ)) ^ 2 := by
          dsimp only [q]; ring
        rw [hqp_eq] at hpin
        have hmul_pin : 2 * ε ^ 2 * (w : ℝ) * ((w : ℝ) / (m : ℝ)) ≤
            (m : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ) := by
          calc
            2 * ε ^ 2 * (w : ℝ) * ((w : ℝ) / (m : ℝ))
              = (m : ℝ) * (2 * (ε * (w : ℝ) / (m : ℝ)) ^ 2) := by field_simp [hm_real.ne']
            _ ≤ (m : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ) :=
              mul_le_mul_of_nonneg_left hpin hm_real.le
        have hratio_ge : 1 ≤ (w : ℝ) / (m : ℝ) := (one_le_div hm_real).mpr hmw_real
        have hw_nn : 0 ≤ 2 * ε ^ 2 * (w : ℝ) := by positivity
        have hbase : 2 * ε ^ 2 * (w : ℝ) ≤ 2 * ε ^ 2 * (w : ℝ) * ((w : ℝ) / (m : ℝ)) :=
          le_mul_of_one_le_right hw_nn hratio_ge
        linarith
      · push Not at hq0
        have hneg : (p : ℝ) * (m : ℝ) - ε * (w : ℝ) < 0 := by
          have hqm : q * (m : ℝ) = (p : ℝ) * (m : ℝ) - ε * (w : ℝ) := by
            dsimp only [q]; field_simp [hm_real.ne']
          rw [← hqm]
          exact mul_neg_of_neg_of_pos hq0 hm_real
        have hempty : {ω : Fin m → ℕ |
            ((∑ i : Fin m, ω i : ℕ) : ℝ) ≤ (p : ℝ) * (m : ℝ) - ε * (w : ℝ)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact hneg.trans_le (Nat.cast_nonneg _)
        rw [hempty, measureReal_empty]
        exact (Real.exp_pos _).le

/-- Subset-relative upper-tail Hoeffding inequality under `setBer((Set.univ : Set V), p)`: for any
finite subset `W : Finset V`, any `U ⊆ (W : Set V)`, `p ∈ (0, 1)`, and `ε > 0`, the probability
that `(S ∩ U).ncard` exceeds `p * U.ncard + ε * W.card` is at most
`exp (-2 * ε ^ 2 * W.card)`. -/
theorem setBernoulli_real_ncard_inter_ge_add_le_exp {V : Type*} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {W : Finset V} {U : Set V}
    (hUW : U ⊆ (W : Set V)) {ε : ℝ} (hε : 0 < ε) :
    (setBer((Set.univ : Set V), p)).real
      {S : Set V | (p : ℝ) * (U.ncard : ℝ) + ε * (W.card : ℝ) ≤ ((S ∩ U).ncard : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (W.card : ℝ)) := by
  have hU_fin : U.Finite := W.finite_toSet.subset hUW
  let T : Finset V := hU_fin.toFinset
  have hTU : (T : Set V) = U := hU_fin.coe_toFinset
  have hcardT : T.card = U.ncard := by rw [← Set.ncard_coe_finset, hTU]
  have hTW : T.card ≤ W.card := by
    rw [hcardT, ← Set.ncard_coe_finset W]
    exact Set.ncard_le_ncard hUW W.finite_toSet
  have hlaw := ProbabilityTheory.hasLaw_ncard_inter_setBernoulli p (Set.subset_univ (T : Set V))
  rw [hTU, hcardT] at hlaw
  rw [hlaw.measureReal_eq
    (p := fun k : ℕ ↦ (p : ℝ) * (U.ncard : ℝ) + ε * (W.card : ℝ) ≤ (k : ℝ)) .of_discrete]
  exact binomial_real_ge_add_le_exp_of_le (hcardT ▸ hTW) hp₀ hp₁ hε

/-- Subset-relative lower-tail Hoeffding inequality under `setBer((Set.univ : Set V), p)`: for any
finite subset `W : Finset V`, any `U ⊆ (W : Set V)`, `p ∈ (0, 1)`, and `ε > 0`, the probability
that `(S ∩ U).ncard` is at most `p * U.ncard - ε * W.card` is at most
`exp (-2 * ε ^ 2 * W.card)`. -/
theorem setBernoulli_real_ncard_inter_le_sub_le_exp {V : Type*} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {W : Finset V} {U : Set V}
    (hUW : U ⊆ (W : Set V)) {ε : ℝ} (hε : 0 < ε) :
    (setBer((Set.univ : Set V), p)).real
      {S : Set V | ((S ∩ U).ncard : ℝ) ≤ (p : ℝ) * (U.ncard : ℝ) - ε * (W.card : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (W.card : ℝ)) := by
  have hU_fin : U.Finite := W.finite_toSet.subset hUW
  let T : Finset V := hU_fin.toFinset
  have hTU : (T : Set V) = U := hU_fin.coe_toFinset
  have hcardT : T.card = U.ncard := by rw [← Set.ncard_coe_finset, hTU]
  have hTW : T.card ≤ W.card := by
    rw [hcardT, ← Set.ncard_coe_finset W]
    exact Set.ncard_le_ncard hUW W.finite_toSet
  have hlaw := ProbabilityTheory.hasLaw_ncard_inter_setBernoulli p (Set.subset_univ (T : Set V))
  rw [hTU, hcardT] at hlaw
  rw [hlaw.measureReal_eq
    (p := fun k : ℕ ↦ (k : ℝ) ≤ (p : ℝ) * (U.ncard : ℝ) - ε * (W.card : ℝ)) .of_discrete]
  exact binomial_real_le_sub_le_exp_of_le (hcardT ▸ hTW) hp₀ hp₁ hε

/-- Subset-relative two-sided Hoeffding inequality under `setBer((Set.univ : Set V), p)`: for any
finite subset `W : Finset V`, any `U ⊆ (W : Set V)`, `p ∈ (0, 1)`, and `ε > 0`, the probability
that `|((S ∩ U).ncard : ℝ) - p * U.ncard| ≥ ε * W.card` is at most
`2 * exp (-2 * ε ^ 2 * W.card)`. -/
theorem setBernoulli_real_abs_ncard_inter_sub_ge_finset_le {V : Type*} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {W : Finset V} {U : Set V}
    (hUW : U ⊆ (W : Set V)) {ε : ℝ} (hε : 0 < ε) :
    (setBer((Set.univ : Set V), p)).real
      {S : Set V | ε * (W.card : ℝ) ≤ |((S ∩ U).ncard : ℝ) - (p : ℝ) * (U.ncard : ℝ)|} ≤
      2 * Real.exp (-2 * ε ^ 2 * (W.card : ℝ)) := by
  have hsub :
      {S : Set V | ε * (W.card : ℝ) ≤ |((S ∩ U).ncard : ℝ) - (p : ℝ) * (U.ncard : ℝ)|} ⊆
        {S : Set V | ((S ∩ U).ncard : ℝ) ≤ (p : ℝ) * (U.ncard : ℝ) - ε * (W.card : ℝ)} ∪
          {S : Set V | (p : ℝ) * (U.ncard : ℝ) + ε * (W.card : ℝ) ≤ ((S ∩ U).ncard : ℝ)} := by
    intro S hS
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hS ⊢
    rcases le_abs.mp hS with hhi | hlo
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  calc
    (setBer((Set.univ : Set V), p)).real
        {S : Set V | ε * (W.card : ℝ) ≤ |((S ∩ U).ncard : ℝ) - (p : ℝ) * (U.ncard : ℝ)|}
      ≤ (setBer((Set.univ : Set V), p)).real
          ({S : Set V | ((S ∩ U).ncard : ℝ) ≤ (p : ℝ) * (U.ncard : ℝ) - ε * (W.card : ℝ)} ∪
            {S : Set V | (p : ℝ) * (U.ncard : ℝ) + ε * (W.card : ℝ) ≤ ((S ∩ U).ncard : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (setBer((Set.univ : Set V), p)).real
          {S : Set V | ((S ∩ U).ncard : ℝ) ≤ (p : ℝ) * (U.ncard : ℝ) - ε * (W.card : ℝ)} +
        (setBer((Set.univ : Set V), p)).real
          {S : Set V | (p : ℝ) * (U.ncard : ℝ) + ε * (W.card : ℝ) ≤ ((S ∩ U).ncard : ℝ)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * ε ^ 2 * (W.card : ℝ)) + Real.exp (-2 * ε ^ 2 * (W.card : ℝ)) :=
        add_le_add (setBernoulli_real_ncard_inter_le_sub_le_exp hp₀ hp₁ hUW hε)
          (setBernoulli_real_ncard_inter_ge_add_le_exp hp₀ hp₁ hUW hε)
    _ = 2 * Real.exp (-2 * ε ^ 2 * (W.card : ℝ)) := (two_mul _).symm

/-- Global two-sided Hoeffding inequality under `setBer((Set.univ : Set V), p)` on a finite vertex
type `V`: for any `U : Set V`, `p ∈ (0, 1)`, and `ε > 0`, the probability that
`|((S ∩ U).ncard : ℝ) - p * U.ncard| ≥ ε * Fintype.card V` is at most
`2 * exp (-2 * ε ^ 2 * Fintype.card V)`. -/
theorem setBernoulli_real_abs_ncard_inter_sub_ge_card_le {V : Type*} [Fintype V]
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (U : Set V)
    {ε : ℝ} (hε : 0 < ε) :
    (setBer((Set.univ : Set V), p)).real
      {S : Set V |
        ε * (Fintype.card V : ℝ) ≤ |((S ∩ U).ncard : ℝ) - (p : ℝ) * (U.ncard : ℝ)|} ≤
      2 * Real.exp (-2 * ε ^ 2 * (Fintype.card V : ℝ)) := by
  have h := setBernoulli_real_abs_ncard_inter_sub_ge_finset_le hp₀ hp₁
    (W := (Finset.univ : Finset V)) (U := U) (by simp) hε
  simpa [Finset.card_univ] using h

end AdditiveBinomialConcentration

/-! ### 3. Reusable `ε`-`N` to `o(1)` Tournament Sequence Lifts -/

section AsymptoticSequenceLift

/-- Digraph on `ULift.{u} (Fin n)` encoded by a Boolean adjacency matrix `Fin n → Fin n → Bool`. -/
private def ofFinBoolRel {n : ℕ} (b : Fin n → Fin n → Bool) : Digraph (ULift.{u} (Fin n)) where
  Adj x y := b x.down y.down = true

/-- **Reusable `ε`-`N` to `o(1)` sequence lift for finite tournaments**: if `P` is an isomorphism-
invariant tournament property and `f` is an isomorphism-invariant real functional satisfying a
universal `∀ σ > 0, ∃ N : ℕ, ... f T ≤ σ` bound across `Type u`, then taking the maximum over the
finite set of tournaments on `Fin n` (transported along `Fintype.equivFin V`) produces an explicit
nonnegative sequence `err : ℕ → ℝ` with `err n → 0` as `n → ∞` such that
`f T ≤ err (Fintype.card V)` holds for all finite vertex types `V` and all tournaments `T` on `V`
satisfying `P T`. -/
theorem IsTournament.exists_tendsto_zero_le_of_eventually
    {P : ∀ {V : Type u} [Fintype V], Digraph V → Prop}
    {f : ∀ {V : Type u} [Fintype V], Digraph V → ℝ}
    (hP_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → P D → P E)
    (hf_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → f D = f E)
    (hev : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ (V : Type u) [Fintype V],
      N ≤ Fintype.card V → ∀ (T : Digraph V), T.IsTournament → P T → f T ≤ σ) :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V),
        T.IsTournament → P T → f T ≤ err (Fintype.card V) := by
  classical
  let S_bool (n : ℕ) : Finset (Fin n → Fin n → Bool) :=
    Finset.univ.filter fun b ↦
      (ofFinBoolRel.{u} b).IsTournament ∧ P (ofFinBoolRel.{u} b)
  let vals (n : ℕ) : Finset ℝ :=
    insert (0 : ℝ) ((S_bool n).image fun b ↦ f (ofFinBoolRel.{u} b))
  let err (n : ℕ) : ℝ := (vals n).max' (Finset.insert_nonempty _ _)
  have herr_nn : ∀ n : ℕ, 0 ≤ err n := fun n ↦
    Finset.le_max' (vals n) 0 (Finset.mem_insert_self 0 _)
  have herr_tend : Filter.Tendsto err Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hev (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : err n ≤ ε / 2 := by
      refine Finset.max'_le (vals n) (Finset.insert_nonempty _ _) (ε / 2) fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx_img
      · exact (half_pos hε).le
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx_img
        obtain ⟨-, hb_tour, hb_P⟩ := Finset.mem_filter.mp hb
        have hcard : N ≤ Fintype.card (ULift.{u} (Fin n)) := by simpa using hn
        exact hN (ULift.{u} (Fin n)) hcard (ofFinBoolRel.{u} b) hb_tour hb_P
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nn n)]
    linarith
  refine ⟨err, herr_tend, herr_nn, fun V _ T hT hPT ↦ ?_⟩
  set n : ℕ := Fintype.card V
  let e : V ≃ ULift.{u} (Fin n) := (Fintype.equivFin V).trans Equiv.ulift.symm
  let b : Fin n → Fin n → Bool :=
    fun i j ↦ decide (T.Adj (e.symm (ULift.up i)) (e.symm (ULift.up j)))
  let φ : T.Iso (ofFinBoolRel.{u} b) :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        simp only [ofFinBoolRel, b, decide_eq_true_eq]
        change T.Adj (e.symm (e x)) (e.symm (e y)) ↔ T.Adj x y
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  have hb_mem : b ∈ S_bool n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, φ.isTournament_iff.mp hT, hP_iso φ hPT⟩
  have hf_mem : f (ofFinBoolRel.{u} b) ∈ vals n :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb_mem)
  rw [hf_iso φ]
  exact Finset.le_max' (vals n) _ hf_mem

/-- Strictly increasing threshold sequence extracted from `M : ℕ → ℕ`. -/
private def monoThreshold (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | k + 1 => max (monoThreshold M k + 1) (M (k + 1))

private lemma le_monoThreshold (M : ℕ → ℕ) (k : ℕ) : M k ≤ monoThreshold M k := by
  cases k with
  | zero => exact le_rfl
  | succ j => exact le_max_right (monoThreshold M j + 1) (M (j + 1))

private lemma strictMono_monoThreshold (M : ℕ → ℕ) : StrictMono (monoThreshold M) :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (le_max_left (monoThreshold M k + 1) (M (k + 1)))

/-- **Two-sequence `ε`-`N` to `o(1)` lift for finite tournaments**: if `P` is an isomorphism-
invariant tournament property and `g T σ` is an isomorphism-invariant real functional satisfying
`∀ σ > 0, ∃ N : ℕ, ... g T σ ≤ σ`, then there exist sequences `err₁, err₂ : ℕ → ℝ` both tending to
`0` at `Filter.atTop` (with `0 < err₁ n` and `0 ≤ err₂ n`) such that
`g T (err₁ (Fintype.card V)) ≤ err₂ (Fintype.card V)` for all finite vertex types `V` and all
tournaments `T` on `V` satisfying `P T`. -/
theorem IsTournament.exists_two_tendsto_zero_le_of_eventually
    {P : ∀ {V : Type u} [Fintype V], Digraph V → Prop}
    {g : ∀ {V : Type u} [Fintype V], Digraph V → ℝ → ℝ}
    (hP_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → P D → P E)
    (hg_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
      (σ : ℝ), D.Iso E → g D σ = g E σ)
    (hev : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ (V : Type u) [Fintype V],
      N ≤ Fintype.card V → ∀ (T : Digraph V), T.IsTournament → P T → g T σ ≤ σ) :
    ∃ err₁ err₂ : ℕ → ℝ,
      Filter.Tendsto err₁ Filter.atTop (nhds 0) ∧
      Filter.Tendsto err₂ Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 < err₁ n) ∧
      (∀ n : ℕ, 0 ≤ err₂ n) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V),
        T.IsTournament → P T → g T (err₁ (Fintype.card V)) ≤ err₂ (Fintype.card V) := by
  classical
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ (V : Type u) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament → P T →
        g T (1 / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) :=
    fun k ↦ hev (1 / ((k : ℝ) + 1)) (by positivity)
  let M : ℕ → ℕ := fun k ↦ Classical.choose (hstep k)
  have hM : ∀ (k : ℕ) (V : Type u) [Fintype V], M k ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament → P T →
        g T (1 / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) :=
    fun k ↦ Classical.choose_spec (hstep k)
  let Nseq : ℕ → ℕ := monoThreshold M
  have hN_strict : StrictMono Nseq := strictMono_monoThreshold M
  let idx (n : ℕ) : ℕ := Nat.findGreatest (fun k ↦ Nseq k ≤ n) n
  let err₁ (n : ℕ) : ℝ := if n < Nseq 0 then 1 else 1 / ((idx n : ℝ) + 1)
  have herr₁_pos : ∀ n : ℕ, 0 < err₁ n := fun n ↦ by
    dsimp only [err₁]
    split_ifs <;> positivity
  have herr₁_tend : Filter.Tendsto err₁ Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨Nseq K, fun n hn ↦ ?_⟩
    have hN0_le : ¬ n < Nseq 0 := not_lt.mpr ((hN_strict.monotone (Nat.zero_le K)).trans hn)
    have hKn : K ≤ n := (hN_strict.id_le K).trans hn
    have hK_idx : K ≤ idx n := Nat.le_findGreatest hKn hn
    have hval : err₁ n = 1 / ((idx n : ℝ) + 1) := ite_eq_right_iff.mpr fun h ↦ (hN0_le h).elim
    rw [Real.dist_eq, sub_zero, abs_of_pos (herr₁_pos n), hval]
    have hden_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hle_K : 1 / ((idx n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le hden_pos (by exact_mod_cast Nat.add_le_add_right hK_idx 1)
    have hlt_ε : 1 / ((K : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hden_pos]
      have hmul : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      linarith
    exact hle_K.trans_lt hlt_ε
  let f : ∀ {V : Type u} [Fintype V], Digraph V → ℝ :=
    fun {V} _ T ↦ g T (err₁ (Fintype.card V))
  have hf_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → f D = f E := fun {V W} _ _ {D E} φ ↦ by
    have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
    dsimp only [f]
    rw [hcard]
    exact hg_iso _ φ
  have hf_ev : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ (V : Type u) [Fintype V],
      N ≤ Fintype.card V → ∀ (T : Digraph V), T.IsTournament → P T → f T ≤ σ := by
    intro σ hσ
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / σ)
    refine ⟨Nseq K, fun V _ hn T hT hPT ↦ ?_⟩
    set n : ℕ := Fintype.card V
    have hN0_le : ¬ n < Nseq 0 := not_lt.mpr ((hN_strict.monotone (Nat.zero_le K)).trans hn)
    have hKn : K ≤ n := (hN_strict.id_le K).trans hn
    have hK_idx : K ≤ idx n := Nat.le_findGreatest hKn hn
    have hN_idx : Nseq (idx n) ≤ n :=
      Nat.findGreatest_spec (P := fun k ↦ Nseq k ≤ n) (Nat.zero_le n) (not_lt.mp hN0_le)
    have hM_idx : M (idx n) ≤ n := (le_monoThreshold M (idx n)).trans hN_idx
    have hval : err₁ n = 1 / ((idx n : ℝ) + 1) := ite_eq_right_iff.mpr fun h ↦ (hN0_le h).elim
    dsimp only [f]
    change g T (err₁ n) ≤ σ
    rw [hval]
    have hg_le := hM (idx n) V hM_idx T hT hPT
    have hden_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hle_K : 1 / ((idx n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le hden_pos (by exact_mod_cast Nat.add_le_add_right hK_idx 1)
    have hlt_σ : 1 / ((K : ℝ) + 1) < σ := by
      rw [div_lt_iff₀ hden_pos]
      have hmul : 1 < (K : ℝ) * σ := (div_lt_iff₀ hσ).mp hK
      linarith
    exact hg_le.trans (hle_K.trans hlt_σ.le)
  obtain ⟨err₂, herr₂_tend, herr₂_nn, herr₂_le⟩ :=
    IsTournament.exists_tendsto_zero_le_of_eventually hP_iso hf_iso hf_ev
  exact ⟨err₁, err₂, herr₁_tend, herr₂_tend, herr₁_pos, herr₂_nn, herr₂_le⟩

end AsymptoticSequenceLift

/-! ### 4. Sampled Degree-Ratio Concentration -/

section DegreeRatioConcentration

/-- Elementary exponential decay bound `(1 + 2 * n) * (2 * exp (-c * n)) ≤ σ` for all sufficiently
large `n`. -/
private lemma exists_nat_linear_mul_exp_neg_le {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (1 + 2 * (n : ℝ)) * (2 * Real.exp (-c * (n : ℝ))) ≤ σ := by
  let N : ℕ := max 1 (Nat.ceil (24 / (c ^ 2 * σ)))
  refine ⟨N, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_ceil : Nat.ceil (24 / (c ^ 2 * σ)) ≤ n := (le_max_right 1 _).trans hn
  have hn_real1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_real1
  have hn_bound : 24 / (c ^ 2 * σ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_ceil)
  set x : ℝ := c * (n : ℝ)
  have hx_pos : 0 < x := mul_pos hc hn_pos
  have hexp_half : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp (x / 2)
  have hexp_sq : x ^ 2 / 4 ≤ Real.exp x := by
    have hsq : (x / 2 + 1) * (x / 2 + 1) ≤ Real.exp (x / 2) * Real.exp (x / 2) :=
      mul_self_le_mul_self (by positivity) hexp_half
    rw [← Real.exp_add, add_halves] at hsq
    linarith [show (x / 2 + 1) * (x / 2 + 1) = x ^ 2 / 4 + x + 1 by ring]
  have hexp_inv : Real.exp (-x) * (x ^ 2 / 4) ≤ 1 := by
    calc
      Real.exp (-x) * (x ^ 2 / 4) ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left hexp_sq (Real.exp_pos (-x)).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_le : Real.exp (-c * (n : ℝ)) ≤ 4 / (c ^ 2 * (n : ℝ) ^ 2) := by
    have heq : -c * (n : ℝ) = -x := by dsimp only [x]; ring
    rw [heq, le_div_iff₀ (by positivity)]
    have hx2 : c ^ 2 * (n : ℝ) ^ 2 = x ^ 2 := by dsimp only [x]; ring
    rw [hx2]
    linarith
  have hlin_le : 1 + 2 * (n : ℝ) ≤ 3 * (n : ℝ) := by linarith
  calc
    (1 + 2 * (n : ℝ)) * (2 * Real.exp (-c * (n : ℝ)))
      ≤ (3 * (n : ℝ)) * (2 * (4 / (c ^ 2 * (n : ℝ) ^ 2))) := by
        gcongr
    _ = 24 / (c ^ 2 * (n : ℝ)) := by field_simp [hc.ne', hn_pos.ne']; ring
    _ ≤ σ := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ (by positivity)).mp hn_bound
        linarith [show (n : ℝ) * (c ^ 2 * σ) = σ * (c ^ 2 * (n : ℝ)) by ring]

/-- Deterministic ratio perturbation: if `|x - p * u| ≤ η * p * w`, `|s - p * w| ≤ η * p * w`,
`0 ≤ u ≤ w`, `w > 0`, `p > 0`, `0 < η ≤ 1 / 2`, and `4 * η ≤ σ`, then `s > 0` and
`|x / s - u / w| ≤ σ`. -/
private lemma abs_div_sub_div_le_of_abs_sub_le {p η σ w s u x : ℝ}
    (hp : 0 < p) (hw : 0 < w) (hη₀ : 0 < η) (hη_half : η ≤ 1 / 2) (hησ : 4 * η ≤ σ)
    (hu₀ : 0 ≤ u) (huw : u ≤ w)
    (hs : |s - p * w| ≤ η * p * w) (hx : |x - p * u| ≤ η * p * w) :
    0 < s ∧ |x / s - u / w| ≤ σ := by
  have hpw_pos : 0 < p * w := mul_pos hp hw
  have hs_lo : (1 / 2) * (p * w) ≤ s := by
    have h1 := (abs_le.mp hs).1
    have h2 : η * (p * w) ≤ (1 / 2) * (p * w) := mul_le_mul_of_nonneg_right hη_half hpw_pos.le
    linarith [show η * p * w = η * (p * w) by ring]
  have hs_pos : 0 < s := (mul_pos (by norm_num) hpw_pos).trans_le hs_lo
  refine ⟨hs_pos, ?_⟩
  have hsw_pos : 0 < s * w := mul_pos hs_pos hw
  rw [div_sub_div _ _ hs_pos.ne' hw.ne', abs_div, abs_of_pos hsw_pos, div_le_iff₀ hsw_pos]
  have hid : x * w - s * u = (x - p * u) * w + u * (p * w - s) := by ring
  have habs_ps : |p * w - s| = |s - p * w| := abs_sub_comm _ _
  have htri : |x * w - s * u| ≤ |x - p * u| * w + u * |s - p * w| := by
    rw [hid]
    calc
      |(x - p * u) * w + u * (p * w - s)|
        ≤ |(x - p * u) * w| + |u * (p * w - s)| := abs_add_le _ _
      _ = |x - p * u| * w + u * |s - p * w| := by
        rw [abs_mul, abs_of_pos hw, abs_mul, abs_of_nonneg hu₀, habs_ps]
  have hnum : |x - p * u| * w + u * |s - p * w| ≤ 2 * η * p * w * w := by
    have h1 : |x - p * u| * w ≤ (η * p * w) * w := mul_le_mul_of_nonneg_right hx hw.le
    have h2 : u * |s - p * w| ≤ w * (η * p * w) :=
      mul_le_mul huw hs (abs_nonneg _) hw.le
    linarith
  have hden : 2 * η * p * w * w ≤ σ * (s * w) := by
    have hsw_lo : (1 / 2) * p * w * w ≤ s * w := by
      have h := mul_le_mul_of_nonneg_right hs_lo hw.le
      linarith [show (1 / 2) * (p * w) * w = (1 / 2) * p * w * w by ring]
    calc
      2 * η * p * w * w = (4 * η) * ((1 / 2) * p * w * w) := by ring
      _ ≤ σ * (s * w) := mul_le_mul hησ hsw_lo (by positivity) (by linarith)
  exact (htri.trans hnum).trans hden

/-- **Subset-restricted simultaneous degree-ratio concentration**: for every `p ∈ (0, 1)` and
`σ > 0`, there exists `N : ℕ` (depending only on `p` and `σ`) such that for every finite vertex
type `V`, every digraph `D : Digraph V`, and every `W : Finset V` with `N ≤ W.card`, with
`setBer((Set.univ : Set V), p)`-probability at least `1 - σ`, `(W : Set V) ∩ S` is nonempty and
every vertex `v ∈ (W : Set V) ∩ S` has both its sampled induced indegree ratio and sampled induced
outdegree ratio within `σ` of their respective ratios in `W`. -/
theorem eventually_setBernoulli_induce_degree_ratio_sub_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V] (D : Digraph V) (W : Finset V), N ≤ W.card →
      1 - σ ≤ (setBer((Set.univ : Set V), p)).real
        {S : Set V | ((W : Set V) ∩ S).Nonempty ∧
          ∀ v ∈ (W : Set V) ∩ S,
            |(((D.inNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ) /
                (((W : Set V) ∩ S).ncard : ℝ)) -
              ((D.inNeighborSet v ∩ (W : Set V)).ncard : ℝ) / (W.card : ℝ)| ≤ σ ∧
            |(((D.outNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ) /
                (((W : Set V) ∩ S).ncard : ℝ)) -
              ((D.outNeighborSet v ∩ (W : Set V)).ncard : ℝ) / (W.card : ℝ)| ≤ σ} := by
  let η : ℝ := min (1 / 2) (σ / 4)
  have hη₀ : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hησ : 4 * η ≤ σ := by linarith [min_le_right (1 / 2 : ℝ) (σ / 4)]
  let ε : ℝ := η * (p : ℝ)
  have hε : 0 < ε := mul_pos hη₀ hp₀
  obtain ⟨N, hN₁, hN_exp⟩ :=
    exists_nat_linear_mul_exp_neg_le (c := 2 * ε ^ 2) (by positivity) hσ
  refine ⟨N, fun V _ D W hNW ↦ ?_⟩
  set μ := setBer((Set.univ : Set V), p)
  set w : ℝ := (W.card : ℝ)
  have hw_pos : 0 < w := Nat.cast_pos.mpr (hN₁.trans hNW)
  let B₀ : Set (Set V) :=
    {S : Set V | ε * w ≤ |((S ∩ (W : Set V)).ncard : ℝ) - (p : ℝ) * ((W : Set V).ncard : ℝ)|}
  let B_in (v : V) : Set (Set V) :=
    {S : Set V | ε * w ≤
      |((S ∩ (D.inNeighborSet v ∩ (W : Set V))).ncard : ℝ) -
        (p : ℝ) * ((D.inNeighborSet v ∩ (W : Set V)).ncard : ℝ)|}
  let B_out (v : V) : Set (Set V) :=
    {S : Set V | ε * w ≤
      |((S ∩ (D.outNeighborSet v ∩ (W : Set V))).ncard : ℝ) -
        (p : ℝ) * ((D.outNeighborSet v ∩ (W : Set V)).ncard : ℝ)|}
  let B : Set (Set V) := B₀ ∪ (⋃ v ∈ W, B_in v ∪ B_out v)
  let G : Set (Set V) :=
    {S : Set V | ((W : Set V) ∩ S).Nonempty ∧
      ∀ v ∈ (W : Set V) ∩ S,
        |(((D.inNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ) /
            (((W : Set V) ∩ S).ncard : ℝ)) -
          ((D.inNeighborSet v ∩ (W : Set V)).ncard : ℝ) / w| ≤ σ ∧
        |(((D.outNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ) /
            (((W : Set V) ∩ S).ncard : ℝ)) -
          ((D.outNeighborSet v ∩ (W : Set V)).ncard : ℝ) / w| ≤ σ}
  have hGc_sub : Gᶜ ⊆ B := by
    intro S hS
    by_contra hnotB
    apply hS
    simp only [B, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnotB
    obtain ⟨hnotB₀, hnot_v⟩ := hnotB
    have hSW_eq : ((W : Set V) ∩ S).ncard = (S ∩ (W : Set V)).ncard := by
      rw [Set.inter_comm]
    have hW_ncard : ((W : Set V).ncard : ℝ) = w := by simp [w]
    have hs_bound : |(((W : Set V) ∩ S).ncard : ℝ) - (p : ℝ) * w| ≤ η * (p : ℝ) * w := by
      have hlt : |((S ∩ (W : Set V)).ncard : ℝ) - (p : ℝ) * ((W : Set V).ncard : ℝ)| < ε * w :=
        not_le.mp hnotB₀
      rw [← hSW_eq, hW_ncard] at hlt
      exact hlt.le
    have hs_pos : 0 < (((W : Set V) ∩ S).ncard : ℝ) := by
      have h1 := (abs_le.mp hs_bound).1
      have hpw : 0 < (p : ℝ) * w := mul_pos hp₀ hw_pos
      have h2 : η * ((p : ℝ) * w) ≤ (1 / 2) * ((p : ℝ) * w) :=
        mul_le_mul_of_nonneg_right hη_half hpw.le
      linarith [show η * (p : ℝ) * w = η * ((p : ℝ) * w) by ring]
    have hSW_ne : ((W : Set V) ∩ S).Nonempty :=
      (Set.ncard_pos (W.finite_toSet.inter_of_left S)).mp (Nat.cast_pos.mp hs_pos)
    refine ⟨hSW_ne, fun v hv ↦ ?_⟩
    have hvW : v ∈ W := Finset.mem_coe.mp hv.1
    obtain ⟨hnot_in, hnot_out⟩ := hnot_v v hvW
    have hin_eq : D.inNeighborSet v ∩ ((W : Set V) ∩ S) =
        S ∩ (D.inNeighborSet v ∩ (W : Set V)) := by
      ext x
      simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
    have hout_eq : D.outNeighborSet v ∩ ((W : Set V) ∩ S) =
        S ∩ (D.outNeighborSet v ∩ (W : Set V)) := by
      ext x
      simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
    have hin_le_w : ((D.inNeighborSet v ∩ (W : Set V)).ncard : ℝ) ≤ w := by
      rw [← hW_ncard]
      exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right W.finite_toSet
    have hout_le_w : ((D.outNeighborSet v ∩ (W : Set V)).ncard : ℝ) ≤ w := by
      rw [← hW_ncard]
      exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right W.finite_toSet
    have hin_bound :
        |(((D.inNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ)) -
          (p : ℝ) * ((D.inNeighborSet v ∩ (W : Set V)).ncard : ℝ)| ≤ η * (p : ℝ) * w := by
      rw [hin_eq]
      exact (not_le.mp hnot_in).le
    have hout_bound :
        |(((D.outNeighborSet v ∩ ((W : Set V) ∩ S)).ncard : ℝ)) -
          (p : ℝ) * ((D.outNeighborSet v ∩ (W : Set V)).ncard : ℝ)| ≤ η * (p : ℝ) * w := by
      rw [hout_eq]
      exact (not_le.mp hnot_out).le
    exact ⟨(abs_div_sub_div_le_of_abs_sub_le hp₀ hw_pos hη₀ hη_half hησ
        (Nat.cast_nonneg _) hin_le_w hs_bound hin_bound).2,
      (abs_div_sub_div_le_of_abs_sub_le hp₀ hw_pos hη₀ hη_half hησ
        (Nat.cast_nonneg _) hout_le_w hs_bound hout_bound).2⟩
  set tail : ℝ := 2 * Real.exp (-2 * ε ^ 2 * w)
  have hB₀_le : μ.real B₀ ≤ tail :=
    setBernoulli_real_abs_ncard_inter_sub_ge_finset_le hp₀ hp₁ Subset.rfl hε
  have hBv_le : ∀ v ∈ W, μ.real (B_in v ∪ B_out v) ≤ 2 * tail := fun v _ ↦ by
    calc
      μ.real (B_in v ∪ B_out v) ≤ μ.real (B_in v) + μ.real (B_out v) := measureReal_union_le _ _
      _ ≤ tail + tail := add_le_add
        (setBernoulli_real_abs_ncard_inter_sub_ge_finset_le hp₀ hp₁ Set.inter_subset_right hε)
        (setBernoulli_real_abs_ncard_inter_sub_ge_finset_le hp₀ hp₁ Set.inter_subset_right hε)
      _ = 2 * tail := (two_mul tail).symm
  have hB_le : μ.real B ≤ σ := by
    calc
      μ.real B ≤ μ.real B₀ + μ.real (⋃ v ∈ W, B_in v ∪ B_out v) := measureReal_union_le _ _
      _ ≤ tail + ∑ v ∈ W, μ.real (B_in v ∪ B_out v) :=
        add_le_add hB₀_le (measureReal_biUnion_finset_le W _)
      _ ≤ tail + ∑ _v ∈ W, 2 * tail := add_le_add le_rfl (Finset.sum_le_sum hBv_le)
      _ = (1 + 2 * w) * tail := by simp [w]; ring
      _ = (1 + 2 * (W.card : ℝ)) * (2 * Real.exp (-(2 * ε ^ 2) * (W.card : ℝ))) := by
        dsimp only [tail, w]; ring_nf
      _ ≤ σ := hN_exp W.card hNW
  have hGc_le : μ.real Gᶜ ≤ σ := (measureReal_mono hGc_sub (measure_ne_top _ _)).trans hB_le
  have hcompl : μ.real Gᶜ = 1 - μ.real G :=
    probReal_compl_eq_one_sub (Set.toFinite G).countable.measurableSet
  linarith

/-- **Full-digraph two-sided degree-ratio concentration**: for every `p ∈ (0, 1)` and `σ > 0`,
there exists `N : ℕ` such that for every finite vertex type `V` with `N ≤ Fintype.card V` and
every digraph `D : Digraph V`, with `setBer((Set.univ : Set V), p)`-probability at least `1 - σ`,
`S` is nonempty and every vertex `v ∈ S` has both its sampled indegree ratio and sampled outdegree
ratio within `σ` of `D.inDegree v / Fintype.card V` and `D.outDegree v / Fintype.card V`. -/
theorem eventually_setBernoulli_degree_ratio_sub_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V → ∀ (D : Digraph V),
      1 - σ ≤ (setBer((Set.univ : Set V), p)).real
        {S : Set V | S.Nonempty ∧
          ∀ v ∈ S,
            |(((D.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
              (D.inDegree v : ℝ) / (Fintype.card V : ℝ)| ≤ σ ∧
            |(((D.outNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
              (D.outDegree v : ℝ) / (Fintype.card V : ℝ)| ≤ σ} := by
  obtain ⟨N, hN⟩ := eventually_setBernoulli_induce_degree_ratio_sub_le hp₀ hp₁ hσ
  refine ⟨N, fun V _ hcard D ↦ ?_⟩
  have hW := hN V D (Finset.univ : Finset V) (by simpa [Finset.card_univ] using hcard)
  simpa [Finset.coe_univ, Set.univ_inter, Set.inter_univ, Finset.card_univ,
    ← inDegree_eq_ncard, ← outDegree_eq_ncard] using hW

/-- **Tournament sampled indegree-ratio concentration (with nonemptiness)**: for every `p ∈ (0, 1)`
and `σ > 0`, there exists `N : ℕ` such that for every finite vertex type `V` with
`N ≤ Fintype.card V` and every tournament `T : Digraph V`, with
`setBer((Set.univ : Set V), p)`-probability at least `1 - σ`, `S` is nonempty and every `v ∈ S`
satisfies `|((T.inNeighborSet v ∩ S).ncard : ℝ) / S.ncard - T.inDegree v / Fintype.card V| ≤ σ`. -/
theorem IsTournament.eventually_setBernoulli_inDegree_ratio_sub_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        1 - σ ≤ (setBer((Set.univ : Set V), p)).real
          {S : Set V | S.Nonempty ∧
            ∀ v ∈ S,
              |(((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
                (T.inDegree v : ℝ) / (Fintype.card V : ℝ)| ≤ σ} := by
  obtain ⟨N, hN⟩ := eventually_setBernoulli_degree_ratio_sub_le hp₀ hp₁ hσ
  refine ⟨N, fun V _ hcard T ↦ imp_intro ?_⟩
  exact (hN V hcard T).trans <|
    measureReal_mono (fun S ⟨hne, hv⟩ ↦ ⟨hne, fun v hvs ↦ (hv v hvs).1⟩) (measure_ne_top _ _)

/-- **Tournament sampled indegree-ratio concentration (unconditional vertex quantifier)**: for
every `p ∈ (0, 1)` and `σ > 0`, there exists `N : ℕ` such that for every finite vertex type `V`
with `N ≤ Fintype.card V` and every tournament `T : Digraph V`, with
`setBer((Set.univ : Set V), p)`-probability at least `1 - σ`, every `v ∈ S` satisfies
`|((T.inNeighborSet v ∩ S).ncard : ℝ) / S.ncard - T.inDegree v / Fintype.card V| ≤ σ`. -/
theorem IsTournament.eventually_setBernoulli_forall_inDegree_ratio_sub_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        1 - σ ≤ (setBer((Set.univ : Set V), p)).real
          {S : Set V | ∀ v ∈ S,
            |(((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
              (T.inDegree v : ℝ) / (Fintype.card V : ℝ)| ≤ σ} := by
  obtain ⟨N, hN⟩ := IsTournament.eventually_setBernoulli_inDegree_ratio_sub_le hp₀ hp₁ hσ
  exact ⟨N, fun V _ hcard T hT ↦ (hN V hcard T hT).trans <|
    measureReal_mono (fun _ hS ↦ hS.2) (measure_ne_top _ _)⟩

/-- **Tournament sampled indegree-ratio concentration (`o(1)` sequence form)**: for every
`p ∈ (0, 1)`, there exist sequences `err₁, err₂ : ℕ → ℝ` tending to `0` at `Filter.atTop` such that
for every finite vertex type `V` and every tournament `T : Digraph V`, with
`setBer((Set.univ : Set V), p)`-probability at least `1 - err₂ (Fintype.card V)`, every `v ∈ S`
satisfies
`|((T.inNeighborSet v ∩ S).ncard : ℝ) / S.ncard - T.inDegree v / Fintype.card V| ≤
  err₁ (Fintype.card V)`. -/
theorem IsTournament.exists_tendsto_zero_inDegree_ratio_sub_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∃ err₁ err₂ : ℕ → ℝ,
      Filter.Tendsto err₁ Filter.atTop (nhds 0) ∧
      Filter.Tendsto err₂ Filter.atTop (nhds 0) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        1 - err₂ (Fintype.card V) ≤
          (setBer((Set.univ : Set V), p)).real
            {S : Set V | ∀ v ∈ S,
              |(((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
                (T.inDegree v : ℝ) / (Fintype.card V : ℝ)| ≤ err₁ (Fintype.card V)} := by
  let g : ∀ {V : Type u} [Fintype V], Digraph V → ℝ → ℝ := fun {V} _ D σ ↦
    1 - (setBer((Set.univ : Set V), p)).real
      {S : Set V | ∀ v ∈ S,
        |(((D.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
          (D.inDegree v : ℝ) / (Fintype.card V : ℝ)| ≤ σ}
  have hg_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
      (σ : ℝ), D.Iso E → g D σ = g E σ := by
    intro V W _ _ D E σ φ
    dsimp only [g]
    congr 1
    rw [← setBernoulli_real_equiv_image_eq φ.toEquiv p]
    congr 1
    ext S
    have hcard_eq : Fintype.card W = Fintype.card V := Fintype.card_congr φ.toEquiv.symm
    have hS_ncard : (φ.toEquiv '' S).ncard = S.ncard :=
      Set.ncard_image_of_injective S φ.toEquiv.injective
    have hin_ncard : ∀ v : V,
        (E.inNeighborSet (φ v) ∩ (φ.toEquiv '' S)).ncard = (D.inNeighborSet v ∩ S).ncard := by
      intro v
      have himg : E.inNeighborSet (φ v) ∩ (φ.toEquiv '' S) =
          φ.toEquiv '' (D.inNeighborSet v ∩ S) := by
        ext w
        simp only [Set.mem_inter_iff, mem_inNeighborSet_iff, Set.mem_image]
        refine ⟨fun ⟨hw, u, huS, hφu⟩ ↦ ?_, fun ⟨u, ⟨huv, huS⟩, hφu⟩ ↦ ?_⟩
        · refine ⟨u, ⟨?_, huS⟩, hφu⟩
          exact φ.map_rel_iff.mp (hφu ▸ hw)
        · exact ⟨hφu ▸ φ.map_rel_iff.mpr huv, u, huS, hφu⟩
      rw [himg, Set.ncard_image_of_injective _ φ.toEquiv.injective]
    simp only [Set.mem_ofPred_eq, hcard_eq, hS_ncard]
    refine ⟨fun hall w hw ↦ ?_, fun hall v hvS ↦ ?_⟩
    · obtain ⟨v, hvS, rfl⟩ := hw
      have hdeg := φ.inDegree_eq v
      have hin := hin_ncard v
      change |(((E.inNeighborSet (φ v) ∩ (φ.toEquiv '' S)).ncard : ℝ) / (S.ncard : ℝ)) -
        (E.inDegree (φ v) : ℝ) / (Fintype.card V : ℝ)| ≤ σ
      rw [hin, hdeg]
      exact hall v hvS
    · have hw := hall (φ v) ⟨v, hvS, rfl⟩
      have hdeg := φ.inDegree_eq v
      have hin := hin_ncard v
      change |(((E.inNeighborSet (φ v) ∩ (φ.toEquiv '' S)).ncard : ℝ) / (S.ncard : ℝ)) -
        (E.inDegree (φ v) : ℝ) / (Fintype.card V : ℝ)| ≤ σ at hw
      rwa [hin, hdeg] at hw
  have hev : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ (V : Type u) [Fintype V],
      N ≤ Fintype.card V → ∀ (T : Digraph V), T.IsTournament → True → g T σ ≤ σ := by
    intro σ hσ
    obtain ⟨N, hN⟩ := IsTournament.eventually_setBernoulli_forall_inDegree_ratio_sub_le hp₀ hp₁ hσ
    exact ⟨N, fun V _ hcard T hT _ ↦ by dsimp only [g]; linarith [hN V hcard T hT]⟩
  obtain ⟨err₁, err₂, herr₁, herr₂, -, -, hbound⟩ :=
    IsTournament.exists_two_tendsto_zero_le_of_eventually (P := fun _ ↦ True)
      (fun _ _ ↦ trivial) hg_iso hev
  exact ⟨err₁, err₂, herr₁, herr₂, fun V _ T hT ↦ by
    have h := hbound V T hT trivial
    dsimp only [g] at h
    linarith⟩

end DegreeRatioConcentration

/-! ### 5. Low-Indegree Vertex-Count Concentration Under Sampling -/

section LowInDegreeConcentration

/-- **Sampled low-indegree vertex-count bound (quantitative form)**: for all `p ∈ (0, 1)`,
`α, β, δ ∈ (0, 1)`, and `σ > 0`, there exists `N : ℕ` such that for every finite vertex type `V`
with `N ≤ Fintype.card V` and every tournament `T : Digraph V` having at most
`α * Fintype.card V` vertices of indegree at most `β * Fintype.card V`, with
`setBer((Set.univ : Set V), p)`-probability at least `1 - σ`, `S` contains at most
`(α + σ) * S.ncard` vertices `v ∈ S` satisfying
`((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * S.ncard`. -/
theorem IsTournament.eventually_setBernoulli_low_inDegree_ncard_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {α β δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        ({v : V | (T.inDegree v : ℝ) ≤ β * (Fintype.card V : ℝ)}.ncard : ℝ) ≤
          α * (Fintype.card V : ℝ) →
        1 - σ ≤ (setBer((Set.univ : Set V), p)).real
          {S : Set V |
            ({v ∈ S |
              ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
              (α + σ) * (S.ncard : ℝ)} := by
  let σ' : ℝ := min σ 1
  have hσ'_pos : 0 < σ' := lt_min hσ one_pos
  have hσ'_le1 : σ' ≤ 1 := min_le_right _ _
  have hσ'_leσ : σ' ≤ σ := min_le_left _ _
  let margin : ℝ := min (α * (1 - α)) (min (β * (1 - β)) (δ * (1 - δ) / 2))
  have hmargin_pos : 0 < margin :=
    lt_min (mul_pos hα₀ (sub_pos.mpr hα₁))
      (lt_min (mul_pos hβ₀ (sub_pos.mpr hβ₁))
        (div_pos (mul_pos hδ₀ (sub_pos.mpr hδ₁)) two_pos))
  let τ : ℝ := min margin (σ' / 4)
  have hτ_pos : 0 < τ := lt_min hmargin_pos (by positivity)
  have hτ_le_σ4 : τ ≤ σ' / 4 := min_le_right _ _
  have hτ_lt_δ : τ < δ := by
    have hm_le : margin ≤ δ * (1 - δ) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hle : τ ≤ δ * (1 - δ) / 2 := (min_le_left _ _).trans hm_le
    have hδ_prod : δ * (1 - δ) ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ₀.le
    linarith
  let η₁ : ℝ := min τ (σ' / 3)
  have hη₁_pos : 0 < η₁ := lt_min hτ_pos (by positivity)
  obtain ⟨N₁, hN₁⟩ := IsTournament.eventually_setBernoulli_inDegree_ratio_sub_le hp₀ hp₁ hη₁_pos
  let ε : ℝ := τ * (p : ℝ)
  have hε_pos : 0 < ε := mul_pos hτ_pos hp₀
  obtain ⟨N₂, hN₂_one, hN₂_exp⟩ :=
    exists_nat_linear_mul_exp_neg_le (c := 2 * ε ^ 2) (by positivity) (σ := σ' / 3) (by positivity)
  refine ⟨max N₁ N₂, fun V _ hcard T hT hX_le ↦ ?_⟩
  have hcard₁ : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hcard
  have hcard₂ : N₂ ≤ Fintype.card V := (le_max_right _ _).trans hcard
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (hN₂_one.trans hcard₂)
  set μ := setBer((Set.univ : Set V), p)
  let X : Set V := {v : V | (T.inDegree v : ℝ) ≤ β * n}
  let E₁ : Set (Set V) :=
    {S : Set V | S.Nonempty ∧
      ∀ v ∈ S,
        |(((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
          (T.inDegree v : ℝ) / n| ≤ η₁}
  let B₂ : Set (Set V) :=
    {S : Set V |
      ε * n ≤ |((S ∩ (Set.univ : Set V)).ncard : ℝ) - (p : ℝ) * ((Set.univ : Set V).ncard : ℝ)|}
  let B₃ : Set (Set V) :=
    {S : Set V | ε * n ≤ |((S ∩ X).ncard : ℝ) - (p : ℝ) * (X.ncard : ℝ)|}
  let G : Set (Set V) :=
    {S : Set V |
      ({v ∈ S | ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
        (α + σ) * (S.ncard : ℝ)}
  have htail_le : 2 * Real.exp (-2 * ε ^ 2 * n) ≤ σ' / 3 := by
    have hexp_nn : 0 ≤ 2 * Real.exp (-(2 * ε ^ 2) * (Fintype.card V : ℝ)) := by positivity
    have hmul := hN₂_exp (Fintype.card V) hcard₂
    have h1 : 1 * (2 * Real.exp (-(2 * ε ^ 2) * (Fintype.card V : ℝ))) ≤
        (1 + 2 * (Fintype.card V : ℝ)) *
          (2 * Real.exp (-(2 * ε ^ 2) * (Fintype.card V : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) hexp_nn
    have h2 : 2 * Real.exp (-2 * ε ^ 2 * n) =
        1 * (2 * Real.exp (-(2 * ε ^ 2) * (Fintype.card V : ℝ))) := by
      dsimp only [n]; ring_nf
    linarith
  have hB₂_le : μ.real B₂ ≤ σ' / 3 :=
    (setBernoulli_real_abs_ncard_inter_sub_ge_card_le hp₀ hp₁ Set.univ hε_pos).trans htail_le
  have hB₃_le : μ.real B₃ ≤ σ' / 3 :=
    (setBernoulli_real_abs_ncard_inter_sub_ge_card_le hp₀ hp₁ X hε_pos).trans htail_le
  have hE₁c_le : μ.real E₁ᶜ ≤ σ' / 3 := by
    have hprob := hN₁ V hcard₁ T hT
    have hcompl : μ.real E₁ᶜ = 1 - μ.real E₁ :=
      probReal_compl_eq_one_sub (Set.toFinite E₁).countable.measurableSet
    have hη_le : η₁ ≤ σ' / 3 := min_le_right _ _
    linarith
  have hGc_sub : Gᶜ ⊆ E₁ᶜ ∪ (B₂ ∪ B₃) := by
    intro S hS
    by_contra hgood
    apply hS
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hgood
    obtain ⟨hSE₁, hnotB₂, hnotB₃⟩ := hgood
    obtain ⟨hS_ne, hS_deg⟩ := hSE₁
    have hs_pos : 0 < (S.ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite S)).mpr hS_ne)
    have hX_sub :
        {v ∈ S | ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)} ⊆ S ∩ X := by
      rintro v ⟨hvS, hv_in⟩
      refine ⟨hvS, ?_⟩
      have hdiv_le : ((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ) ≤ β - δ :=
        (div_le_iff₀ hs_pos).mpr hv_in
      have hdiff_le : (T.inDegree v : ℝ) / n -
          ((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ) ≤ η₁ := by
        have habs := (abs_le.mp (hS_deg v hvS)).1
        linarith
      have hη₁_le_τ : η₁ ≤ τ := min_le_left _ _
      have hdeg_div : (T.inDegree v : ℝ) / n ≤ β := by linarith
      exact (div_le_iff₀ hn_pos).mp hdeg_div
    have hncard_le_SX :
        ({v ∈ S | ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
          ((S ∩ X).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hX_sub (Set.toFinite _)
    have hs_lo : (1 - τ) * ((p : ℝ) * n) ≤ (S.ncard : ℝ) := by
      have hlt : |((S ∩ (Set.univ : Set V)).ncard : ℝ) -
          (p : ℝ) * ((Set.univ : Set V).ncard : ℝ)| < ε * n := not_le.mp hnotB₂
      have huniv : ((Set.univ : Set V).ncard : ℝ) = n := by
        simp [n, Set.ncard_univ, Nat.card_eq_fintype_card]
      rw [Set.inter_univ, huniv] at hlt
      have h1 := (abs_lt.mp hlt).1
      dsimp only [ε] at h1
      linarith [show (1 - τ) * ((p : ℝ) * n) = (p : ℝ) * n - τ * (p : ℝ) * n by ring]
    have hSX_hi : ((S ∩ X).ncard : ℝ) ≤ (α + τ) * ((p : ℝ) * n) := by
      have hlt : |((S ∩ X).ncard : ℝ) - (p : ℝ) * (X.ncard : ℝ)| < ε * n := not_le.mp hnotB₃
      have h2 := (abs_lt.mp hlt).2
      dsimp only [ε] at h2
      have hmulX : (p : ℝ) * (X.ncard : ℝ) ≤ (p : ℝ) * (α * n) :=
        mul_le_mul_of_nonneg_left hX_le hp₀.le
      linarith [show (α + τ) * ((p : ℝ) * n) = (p : ℝ) * (α * n) + τ * (p : ℝ) * n by ring]
    have h1_sub_pos : 0 < 1 - τ := by linarith
    have hpn_le : (p : ℝ) * n ≤ (S.ncard : ℝ) / (1 - τ) :=
      (le_div_iff₀ h1_sub_pos).mpr (by linarith)
    have hratio_le : (α + τ) / (1 - τ) ≤ α + σ' := by
      rw [div_le_iff₀ h1_sub_pos]
      have h3τ : (1 + α + σ') * τ ≤ 3 * τ :=
        mul_le_mul_of_nonneg_right (by linarith) hτ_pos.le
      linarith [show (α + σ') * (1 - τ) - (α + τ) = σ' - (1 + α + σ') * τ by ring]
    calc
      ({v ∈ S | ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)}.ncard : ℝ)
        ≤ ((S ∩ X).ncard : ℝ) := hncard_le_SX
      _ ≤ (α + τ) * ((p : ℝ) * n) := hSX_hi
      _ ≤ (α + τ) * ((S.ncard : ℝ) / (1 - τ)) :=
          mul_le_mul_of_nonneg_left hpn_le (by positivity)
      _ = ((α + τ) / (1 - τ)) * (S.ncard : ℝ) := by ring
      _ ≤ (α + σ') * (S.ncard : ℝ) := mul_le_mul_of_nonneg_right hratio_le hs_pos.le
      _ ≤ (α + σ) * (S.ncard : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
  have hGc_le : μ.real Gᶜ ≤ σ' := by
    calc
      μ.real Gᶜ ≤ μ.real (E₁ᶜ ∪ (B₂ ∪ B₃)) := measureReal_mono hGc_sub (measure_ne_top _ _)
      _ ≤ μ.real E₁ᶜ + μ.real (B₂ ∪ B₃) := measureReal_union_le _ _
      _ ≤ μ.real E₁ᶜ + (μ.real B₂ + μ.real B₃) := add_le_add le_rfl (measureReal_union_le _ _)
      _ ≤ σ' / 3 + (σ' / 3 + σ' / 3) := add_le_add hE₁c_le (add_le_add hB₂_le hB₃_le)
      _ = σ' := by ring
  have hcompl : μ.real Gᶜ = 1 - μ.real G :=
    probReal_compl_eq_one_sub (Set.toFinite G).countable.measurableSet
  linarith

/-- **Sampled low-indegree vertex-count bound (`o(1)` sequence form)**: for all `p ∈ (0, 1)` and
`α, β, δ ∈ (0, 1)`, there exist sequences `err₁, err₂ : ℕ → ℝ` tending to `0` at `Filter.atTop`
such that for every finite vertex type `V` and every tournament `T : Digraph V` having at most
`α * Fintype.card V` vertices of indegree at most `β * Fintype.card V`, with
`setBer((Set.univ : Set V), p)`-probability at least `1 - err₂ (Fintype.card V)`, `S` contains at
most `(α + err₁ (Fintype.card V)) * S.ncard` vertices `v ∈ S` satisfying
`((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * S.ncard`. -/
theorem IsTournament.exists_tendsto_zero_low_inDegree_ncard_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {α β δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ err₁ err₂ : ℕ → ℝ,
      Filter.Tendsto err₁ Filter.atTop (nhds 0) ∧
      Filter.Tendsto err₂ Filter.atTop (nhds 0) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        ({v : V | (T.inDegree v : ℝ) ≤ β * (Fintype.card V : ℝ)}.ncard : ℝ) ≤
          α * (Fintype.card V : ℝ) →
        1 - err₂ (Fintype.card V) ≤
          (setBer((Set.univ : Set V), p)).real
            {S : Set V |
              ({v ∈ S |
                ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
                (α + err₁ (Fintype.card V)) * (S.ncard : ℝ)} := by
  let P : ∀ {V : Type u} [Fintype V], Digraph V → Prop := fun {V} _ D ↦
    ({v : V | (D.inDegree v : ℝ) ≤ β * (Fintype.card V : ℝ)}.ncard : ℝ) ≤
      α * (Fintype.card V : ℝ)
  let g : ∀ {V : Type u} [Fintype V], Digraph V → ℝ → ℝ := fun {V} _ D σ ↦
    1 - (setBer((Set.univ : Set V), p)).real
      {S : Set V |
        ({v ∈ S |
          ((D.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
          (α + σ) * (S.ncard : ℝ)}
  have hP_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → P D → P E := by
    intro V W _ _ D E φ hPD
    dsimp only [P] at hPD ⊢
    have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr φ.toEquiv.symm
    have hset : {w : W | (E.inDegree w : ℝ) ≤ β * (Fintype.card W : ℝ)} =
        φ.toEquiv '' {v : V | (D.inDegree v : ℝ) ≤ β * (Fintype.card V : ℝ)} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image, hcard]
      refine ⟨fun hw ↦ ?_, fun ⟨v, hv, hφv⟩ ↦ ?_⟩
      · obtain ⟨v, rfl⟩ := φ.surjective w
        exact ⟨v, by rwa [φ.inDegree_eq v] at hw, rfl⟩
      · subst hφv
        change (E.inDegree (φ v) : ℝ) ≤ β * (Fintype.card V : ℝ)
        rwa [φ.inDegree_eq v]
    rw [hset, Set.ncard_image_of_injective _ φ.toEquiv.injective, hcard]
    exact hPD
  have hg_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
      (σ : ℝ), D.Iso E → g D σ = g E σ := by
    intro V W _ _ D E σ φ
    dsimp only [g]
    congr 1
    rw [← setBernoulli_real_equiv_image_eq φ.toEquiv p]
    congr 1
    ext S
    have hS_ncard : (φ.toEquiv '' S).ncard = S.ncard :=
      Set.ncard_image_of_injective S φ.toEquiv.injective
    have hlow_eq :
        {w ∈ φ.toEquiv '' S |
          ((E.inNeighborSet w ∩ (φ.toEquiv '' S)).ncard : ℝ) ≤
            (β - δ) * ((φ.toEquiv '' S).ncard : ℝ)} =
          φ.toEquiv ''
            {v ∈ S | ((D.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)} := by
      ext w
      have hin_ncard : ∀ v : V,
          (E.inNeighborSet (φ v) ∩ (φ.toEquiv '' S)).ncard = (D.inNeighborSet v ∩ S).ncard := by
        intro v
        have himg : E.inNeighborSet (φ v) ∩ (φ.toEquiv '' S) =
            φ.toEquiv '' (D.inNeighborSet v ∩ S) := by
          ext y
          simp only [Set.mem_inter_iff, mem_inNeighborSet_iff, Set.mem_image]
          refine ⟨fun ⟨hy, u, huS, hφu⟩ ↦ ⟨u, ⟨φ.map_rel_iff.mp (hφu ▸ hy), huS⟩, hφu⟩,
            fun ⟨u, ⟨huv, huS⟩, hφu⟩ ↦ ⟨hφu ▸ φ.map_rel_iff.mpr huv, u, huS, hφu⟩⟩
        rw [himg, Set.ncard_image_of_injective _ φ.toEquiv.injective]
      simp only [Set.mem_ofPred_eq, Set.mem_image, hS_ncard]
      refine ⟨fun ⟨⟨v, hvS, hφv⟩, hw⟩ ↦ ?_, fun ⟨v, ⟨hvS, hv⟩, hφv⟩ ↦ ?_⟩
      · subst hφv
        change ((E.inNeighborSet (φ v) ∩ (φ.toEquiv '' S)).ncard : ℝ) ≤
          (β - δ) * (S.ncard : ℝ) at hw
        rw [hin_ncard v] at hw
        exact ⟨v, ⟨hvS, hw⟩, rfl⟩
      · subst hφv
        refine ⟨⟨v, hvS, rfl⟩, ?_⟩
        change ((E.inNeighborSet (φ v) ∩ (φ.toEquiv '' S)).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)
        rwa [hin_ncard v]
    dsimp only [Set.mem_ofPred_eq]
    rw [hlow_eq, Set.ncard_image_of_injective _ φ.toEquiv.injective, hS_ncard]
  have hev : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ (V : Type u) [Fintype V],
      N ≤ Fintype.card V → ∀ (T : Digraph V), T.IsTournament → P T → g T σ ≤ σ := by
    intro σ hσ
    obtain ⟨N, hN⟩ := IsTournament.eventually_setBernoulli_low_inDegree_ncard_le
      hp₀ hp₁ hα₀ hα₁ hβ₀ hβ₁ hδ₀ hδ₁ hσ
    exact ⟨N, fun V _ hcard T hT hPT ↦ by dsimp only [g]; linarith [hN V hcard T hT hPT]⟩
  obtain ⟨err₁, err₂, herr₁, herr₂, -, -, hbound⟩ :=
    IsTournament.exists_two_tendsto_zero_le_of_eventually hP_iso hg_iso hev
  exact ⟨err₁, err₂, herr₁, herr₂, fun V _ T hT hPT ↦ by
    have h := hbound V T hT hPT
    dsimp only [g] at h
    linarith⟩

/-- **Joint `[Nontrivial]` non-vacuity witness** on transitive tournaments `ofLinearOrder` over
`Fin n` (`6 ≤ n`) under `p = 1 / 2`: all hypotheses of both degree-concentration theorems hold
simultaneously with nonempty low-indegree set `{v | inDegree v ≤ (1 / 3) * n}` bounded above by
`(1 / 2) * n`, and both sampled events hold simultaneously with probability strictly exceeding
`3 / 4`. -/
theorem exists_nontrivial_tournament_degree_concentration_witness :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (T : Digraph (Fin n)) (p : unitInterval),
      6 ≤ n ∧
      T.IsTournament ∧
      (p : ℝ) = 1 / 2 ∧
      {v : Fin n | (T.inDegree v : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ)}.Nonempty ∧
      ({v : Fin n | (T.inDegree v : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ)}.ncard : ℝ) ≤
        (1 / 2 : ℝ) * (n : ℝ) ∧
      (3 / 4 : ℝ) < (setBer((Set.univ : Set (Fin n)), p)).real
        {S : Set (Fin n) | S.Nonempty ∧
          (∀ v ∈ S,
            |(((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
              (T.inDegree v : ℝ) / (n : ℝ)| ≤ 1 / 10) ∧
          ({v ∈ S |
            ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (1 / 6 : ℝ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
            (3 / 5 : ℝ) * (S.ncard : ℝ)} := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp₀ : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp₁ : (p : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨N₁, hN₁⟩ := IsTournament.eventually_setBernoulli_inDegree_ratio_sub_le
    hp₀ hp₁ (σ := 1 / 10) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := IsTournament.eventually_setBernoulli_low_inDegree_ncard_le
    hp₀ hp₁ (α := 1 / 2) (β := 1 / 3) (δ := 1 / 6) (σ := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let n : ℕ := max 6 (max N₁ N₂)
  have hn6 : 6 ≤ n := le_max_left _ _
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hnt : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  let T : Digraph (Fin n) := ofLinearOrder inferInstance
  have hT : T.IsTournament := isTournament_ofLinearOrder _
  have hinDeg : ∀ v : Fin n, T.inDegree v = v.val := by
    classical
    intro v
    rw [inDegree_eq_card_filter]
    have hfilt : (Finset.univ.filter fun u : Fin n ↦ T.Adj u v) = Finset.Iio v := by
      ext u; simp [T]
    rw [hfilt, Fin.card_Iio]
  have hlow_ne : {v : Fin n | (T.inDegree v : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ)}.Nonempty :=
    ⟨⟨0, by omega⟩, by simp [hinDeg]⟩
  have hlow_le : ({v : Fin n | (T.inDegree v : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ)}.ncard : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) := by
    let k : ℕ := n / 3 + 1
    have hk_le_n : k ≤ n := by omega
    have hsub : {v : Fin n | (T.inDegree v : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ)} ⊆
        (fun i : Fin k ↦ (⟨i.val, i.isLt.trans_le hk_le_n⟩ : Fin n)) '' Set.univ := by
      intro v hv
      simp only [Set.mem_ofPred_eq, hinDeg] at hv
      have hv_lt : v.val < k := by
        have h3 : 3 * v.val ≤ n := by
          have hr : (3 : ℝ) * (v.val : ℝ) ≤ (n : ℝ) := by linarith
          exact_mod_cast hr
        omega
      exact ⟨⟨v.val, hv_lt⟩, Set.mem_univ _, Fin.ext rfl⟩
    have hncard_le : {v : Fin n | (T.inDegree v : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ)}.ncard ≤ k := by
      calc
        {v : Fin n | (T.inDegree v : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ)}.ncard
          ≤ ((fun i : Fin k ↦ (⟨i.val, i.isLt.trans_le hk_le_n⟩ : Fin n)) '' Set.univ).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_image_le Set.finite_univ
        _ = k := by simp [Set.ncard_univ]
    have hk_real : (k : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have hk2 : 2 * k ≤ n := by omega
      have hr : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
      linarith
    exact (Nat.cast_le.mpr hncard_le).trans hk_real
  have hprob₁ := hN₁ (Fin n) (by simpa using hnN₁) T hT
  have hprob₂ := hN₂ (Fin n) (by simpa using hnN₂) T hT (by simpa using hlow_le)
  set μ := setBer((Set.univ : Set (Fin n)), p)
  let A₁ : Set (Set (Fin n)) :=
    {S : Set (Fin n) | S.Nonempty ∧
      ∀ v ∈ S,
        |(((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
          (T.inDegree v : ℝ) / (n : ℝ)| ≤ 1 / 10}
  let A₂ : Set (Set (Fin n)) :=
    {S : Set (Fin n) |
      ({v ∈ S | ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (1 / 6 : ℝ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
        (3 / 5 : ℝ) * (S.ncard : ℝ)}
  have hA₁ : 1 - (1 / 10 : ℝ) ≤ μ.real A₁ := by simpa [A₁] using hprob₁
  have hA₂ : 1 - (1 / 10 : ℝ) ≤ μ.real A₂ := by
    have hA₂_eq : {S : Set (Fin n) |
        ({v ∈ S | ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤
          (1 / 3 - 1 / 6 : ℝ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
          (1 / 2 + 1 / 10 : ℝ) * (S.ncard : ℝ)} = A₂ := by
      ext S
      dsimp only [A₂]
      norm_num
    rwa [hA₂_eq] at hprob₂
  have hA₁c : μ.real A₁ᶜ ≤ 1 / 10 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite A₁).countable.measurableSet]; linarith
  have hA₂c : μ.real A₂ᶜ ≤ 1 / 10 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite A₂).countable.measurableSet]; linarith
  have hinter_c : μ.real (A₁ ∩ A₂)ᶜ ≤ 2 / 10 := by
    rw [Set.compl_inter]
    calc
      μ.real (A₁ᶜ ∪ A₂ᶜ) ≤ μ.real A₁ᶜ + μ.real A₂ᶜ := measureReal_union_le _ _
      _ ≤ 1 / 10 + 1 / 10 := add_le_add hA₁c hA₂c
      _ = 2 / 10 := by norm_num
  have hinter : 8 / 10 ≤ μ.real (A₁ ∩ A₂) := by
    have hc := probReal_compl_eq_one_sub (μ := μ) (Set.toFinite (A₁ ∩ A₂)).countable.measurableSet
    linarith
  refine ⟨n, hnt, T, p, hn6, hT, rfl, hlow_ne, hlow_le, ?_⟩
  have hset_eq : {S : Set (Fin n) | S.Nonempty ∧
      (∀ v ∈ S,
        |(((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
          (T.inDegree v : ℝ) / (n : ℝ)| ≤ 1 / 10) ∧
      ({v ∈ S |
        ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (1 / 6 : ℝ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
        (3 / 5 : ℝ) * (S.ncard : ℝ)} = A₁ ∩ A₂ := by
    ext S; simp [A₁, A₂, and_assoc]
  rw [hset_eq]
  linarith

end LowInDegreeConcentration

end Papers.arxiv_2508_03634
