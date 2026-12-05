module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.Defs
public import Papers.arxiv_2507_14626.DeterministicSA

import PaperLib.Analysis.Polynomial.Bernstein
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ConditionalExpectation

/-!
# Almost Sure Convergence Engine for With-Replacement Elephant Random Walks

Formalizes the conditional expectation identity, almost-sure convergence of the weighted
martingale noise series, and the general martingale-noise stochastic approximation engine for the
with-replacement multiple-extraction elephant random walk (`\S\ref{subsec:proofs_with}`).

## Main declarations

* `Papers.arxiv_2507_14626.condExp_step_withReplacement`: conditional expectation
  `\mathbb{E}[X_{n+1} \mid \mathcal{F}_n] = H_{k(n)}(S_n / n)` (`\eqref{C_{n}^{+}_cond_dist}`,
  `\eqref{cond_exp_constant_sample_size_with_replacement}`,
  `\eqref{X_{n+1}_cond_exp_growing_sample_size}`).
* `Papers.arxiv_2507_14626.ae_tendsto_weightedNoiseSum_withReplacement`,
  `Papers.arxiv_2507_14626.ae_tendsto_noiseSeries_const_withReplacement`: almost-sure
  convergence of `\sum_{n=1}^{\infty} (n + 1)^{-1} (X_{n+1} - H_{k(n)}(S_n / n))` for general
  and constant sample sizes (martingale noise-series convergence lemma at
  `Revision_first_draft.tex:360-362`).
* `Papers.arxiv_2507_14626.ae_tendsto_sa_with_martingaleNoise`: general almost-sure convergence
  engine combining `IsMartingaleDifference.ae_exists_tendsto_weightedNoiseSum_on_event` with
  `duflo_prop_1_2_3_real`.

## Source correspondence

* `Revision_first_draft.tex`:
  - `\eqref{C_{n}^{+}_cond_dist}`, `\eqref{cond_exp_constant_sample_size_with_replacement}`,
    `\eqref{X_{n+1}_cond_exp_growing_sample_size}`: `condExp_step_withReplacement`.
  - Martingale noise-series convergence lemma (`Revision_first_draft.tex:360-362`,
    `\S\ref{subsec:proofs_with}`): `ae_tendsto_weightedNoiseSum_withReplacement`,
    `ae_tendsto_noiseSeries_const_withReplacement`.
  - `\label{thm:gen_stoch_approx_a.s.}` (combined Duflo Prop. 1.2.3 + martingale noise
    convergence engine): `ae_tendsto_sa_with_martingaleNoise`.

## Formalization notes

None in this module; see `Papers/arxiv_2507_14626/README.md` for paper-level statement notes.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Combinatorial Tuple Counting and Conditional Expectation (`\eqref{C_{n}^{+}_cond_dist}`) -/

private lemma card_piFinset_filter_count {A B : Finset ℕ} (hdisj : Disjoint A B) :
    ∀ (m i : ℕ), i ≤ m →
      ((Fintype.piFinset fun _ : Fin m ↦ A ∪ B).filter
        (fun u : Fin m → ℕ ↦ (Finset.univ.filter fun r ↦ u r ∈ A).card = i)).card =
      m.choose i * A.card ^ i * B.card ^ (m - i) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    have huniv : ((Fintype.piFinset fun _ : Fin 0 ↦ A ∪ B).filter
        (fun u : Fin 0 → ℕ ↦ (Finset.univ.filter fun r ↦ u r ∈ A).card = 0)) =
        {fun r : Fin 0 ↦ Fin.elim0 r} := by
      ext u
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext r; exact Fin.elim0 r
      · rintro rfl; exact ⟨fun r ↦ Fin.elim0 r, by simp⟩
    rw [huniv, Finset.card_singleton]
    simp
  | succ m ih =>
    intro i hi
    let S_all := (Fintype.piFinset fun _ : Fin (m + 1) ↦ A ∪ B).filter
      (fun u : Fin (m + 1) → ℕ ↦ (Finset.univ.filter fun r ↦ u r ∈ A).card = i)
    let P_set := (A ∪ B) ×ˢ (Fintype.piFinset fun _ : Fin m ↦ A ∪ B)
    have hbij : S_all.card = (P_set.filter fun p : ℕ × (Fin m → ℕ) ↦
        (if p.1 ∈ A then 1 else 0) + (Finset.univ.filter fun r ↦ p.2 r ∈ A).card = i).card := by
      refine Finset.card_bij (fun u _ ↦ (u 0, Fin.tail u)) ?_ ?_ ?_
      · intro u hu
        simp only [S_all, Finset.mem_filter, Fintype.mem_piFinset] at hu
        simp only [P_set, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
        refine ⟨⟨hu.1 0, fun r ↦ hu.1 r.succ⟩, ?_⟩
        have hsplit : (Finset.univ.filter fun r : Fin (m + 1) ↦ u r ∈ A).card =
            (if u 0 ∈ A then 1 else 0) +
              (Finset.univ.filter fun r : Fin m ↦ u r.succ ∈ A).card := by
          rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
        rw [← hu.2]
        exact hsplit.symm
      · intro u₁ _ u₂ _ h
        ext r
        refine Fin.cases ?_ ?_ r
        · exact congrArg Prod.fst h
        · intro j; exact congrFun (congrArg Prod.snd h) j
      · intro p hp
        simp only [P_set, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp
        refine ⟨Fin.cons p.1 p.2, ?_, by ext <;> simp [Fin.tail]⟩
        simp only [S_all, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun r ↦ Fin.cases hp.1.1 hp.1.2 r, ?_⟩
        rw [Finset.card_filter, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.card_filter]
        exact hp.2
    rw [hbij]
    have hpart : (P_set.filter fun p : ℕ × (Fin m → ℕ) ↦
        (if p.1 ∈ A then 1 else 0) + (Finset.univ.filter fun r ↦ p.2 r ∈ A).card = i) =
        (P_set.filter fun p ↦ p.1 ∈ A ∧
          (if p.1 ∈ A then 1 else 0) + (Finset.univ.filter fun r ↦ p.2 r ∈ A).card = i) ∪
        (P_set.filter fun p ↦ p.1 ∉ A ∧
          (if p.1 ∈ A then 1 else 0) + (Finset.univ.filter fun r ↦ p.2 r ∈ A).card = i) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [hpart, Finset.card_union_of_disjoint]
    swap
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2; exact hp2.2.1 hp1.2.1
    have hA_term : (P_set.filter fun p : ℕ × (Fin m → ℕ) ↦ p.1 ∈ A ∧
        (if p.1 ∈ A then 1 else 0) + (Finset.univ.filter fun r ↦ p.2 r ∈ A).card = i).card =
        if 1 ≤ i then A.card * (m.choose (i - 1) * A.card ^ (i - 1) * B.card ^ (m - (i - 1)))
        else 0 := by
      split_ifs with hi1
      · have heq : (P_set.filter fun p : ℕ × (Fin m → ℕ) ↦ p.1 ∈ A ∧
            (if p.1 ∈ A then 1 else 0) + (Finset.univ.filter fun r ↦ p.2 r ∈ A).card = i) =
            A ×ˢ ((Fintype.piFinset fun _ : Fin m ↦ A ∪ B).filter
              (fun v : Fin m → ℕ ↦ (Finset.univ.filter fun r ↦ v r ∈ A).card = i - 1)) := by
          ext p
          simp only [P_set, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
          constructor
          · rintro ⟨⟨_, hv⟩, ha, hcnt⟩
            simp only [ha, ↓reduceIte] at hcnt
            exact ⟨ha, hv, by omega⟩
          · rintro ⟨ha, hv, hcnt⟩
            refine ⟨⟨Or.inl ha, hv⟩, ha, ?_⟩
            simp only [ha, ↓reduceIte]
            omega
        rw [heq, Finset.card_product, ih (i - 1) (by omega)]
      · apply Finset.card_eq_zero.mpr; ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ ha hcnt; simp only [ha, ↓reduceIte] at hcnt; omega
    have hB_term : (P_set.filter fun p : ℕ × (Fin m → ℕ) ↦ p.1 ∉ A ∧
        (if p.1 ∈ A then 1 else 0) + (Finset.univ.filter fun r ↦ p.2 r ∈ A).card = i).card =
        if i ≤ m then B.card * (m.choose i * A.card ^ i * B.card ^ (m - i)) else 0 := by
      split_ifs with him
      · have heq : (P_set.filter fun p : ℕ × (Fin m → ℕ) ↦ p.1 ∉ A ∧
            (if p.1 ∈ A then 1 else 0) + (Finset.univ.filter fun r ↦ p.2 r ∈ A).card = i) =
            B ×ˢ ((Fintype.piFinset fun _ : Fin m ↦ A ∪ B).filter
              (fun v : Fin m → ℕ ↦ (Finset.univ.filter fun r ↦ v r ∈ A).card = i)) := by
          ext p
          simp only [P_set, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
          constructor
          · rintro ⟨⟨hab, hv⟩, hna, hcnt⟩
            simp only [hna, ↓reduceIte, zero_add] at hcnt
            exact ⟨hab.resolve_left hna, hv, hcnt⟩
          · rintro ⟨hb, hv, hcnt⟩
            have hna : p.1 ∉ A := Finset.disjoint_right.mp hdisj hb
            refine ⟨⟨Or.inr hb, hv⟩, hna, ?_⟩
            simp only [hna, ↓reduceIte, zero_add]
            exact hcnt
        rw [heq, Finset.card_product, ih i him]
      · apply Finset.card_eq_zero.mpr; ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hna hcnt
        simp only [hna, ↓reduceIte, zero_add] at hcnt
        have hle := (Finset.card_filter_le Finset.univ (fun r : Fin m ↦ p.2 r ∈ A)).trans
          (by simp : (Finset.univ : Finset (Fin m)).card ≤ m)
        omega
    rw [hA_term, hB_term]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [Nat.choose_zero_right]
      ring
    · rcases lt_or_eq_of_le hi with hilt | rfl
      · have him : i ≤ m := Nat.lt_succ_iff.mp hilt
        have hi1 : 1 ≤ i := hipos
        simp only [hi1, him, ↓reduceIte]
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
        simp only [Nat.succ_sub_one]
        have hsub1 : m + 1 - (i' + 1) = m - i' := Nat.succ_sub_succ m i'
        have hsubB : m - i' = (m - (i' + 1)) + 1 := by omega
        rw [hsub1, hsubB, pow_succ, pow_succ, Nat.choose_succ_succ m i']
        ring
      · have hnot : ¬ (m + 1 ≤ m) := Nat.not_succ_le_self m
        have hi1 : 1 ≤ m + 1 := Nat.succ_pos m
        simp only [hi1, hnot, ↓reduceIte, add_zero, Nat.succ_sub_one, Nat.choose_self,
          Nat.sub_self, pow_zero, mul_one, one_mul]
        ring

private lemma card_Icc_filter_eq_one {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (n : ℕ) (ω : Ω) :
    (((Finset.Icc 1 n).filter (fun m ↦ X m ω = 1)).card : ℝ) = (walkPosition X n ω + n) / 2 ∧
    (((Finset.Icc 1 n).filter (fun m ↦ X m ω ≠ 1)).card : ℝ) = (n - walkPosition X n ω) / 2 := by
  classical
  have hsum_add : (((Finset.Icc 1 n).filter (fun m ↦ X m ω = 1)).card : ℝ) +
      (((Finset.Icc 1 n).filter (fun m ↦ X m ω ≠ 1)).card : ℝ) = n := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_add_distrib]
    have h1 : ∀ m ∈ Finset.Icc 1 n,
        (if X m ω = 1 then (1 : ℝ) else 0) + (if X m ω ≠ 1 then (1 : ℝ) else 0) = 1 := by
      intro m _
      by_cases hm : X m ω = 1 <;> simp [hm]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
  have hsum_sub : (((Finset.Icc 1 n).filter (fun m ↦ X m ω = 1)).card : ℝ) -
      (((Finset.Icc 1 n).filter (fun m ↦ X m ω ≠ 1)).card : ℝ) = walkPosition X n ω := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_sub_distrib, walkPosition_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm1)
    rcases hX m' ω with h1 | hm1'
    · simp [h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [hm1', hne]
  exact ⟨by linarith, by linarith⟩

private lemma condExp_finset_sum_ae {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {ι : Type*} (S : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ S, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ S, P[f i | m] ω := by
  classical
  have hint_sum : ∀ (T : Finset ι), (∀ i ∈ T, Integrable (f i) P) →
      Integrable (fun ω ↦ ∑ i ∈ T, f i ω) P := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact integrable_zero Ω ℝ P
    | @insert a T ha ihT =>
      intro hT
      have hsum_eq : (fun ω ↦ ∑ i ∈ insert a T, f i ω) = fun ω ↦ f a ω + ∑ i ∈ T, f i ω :=
        funext fun ω ↦ Finset.sum_insert ha
      rw [hsum_eq]
      exact (hT a (Finset.mem_insert_self a T)).add
        (ihT fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ae_of_all P fun ω ↦ congrFun (condExp_const hm (0 : ℝ)) ω
  | @insert a S ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a S)
    have hfS : Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P :=
      hint_sum S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun ω ↦ ∑ i ∈ insert a S, f i ω) = fun ω ↦ f a ω + ∑ i ∈ S, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [hsum_eq]
    have hadd := condExp_add hfa hfS m
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    filter_upwards [hadd, hih] with ω h1 h2
    have h1' : P[fun ω ↦ f a ω + ∑ i ∈ S, f i ω | m] ω =
        P[f a | m] ω + P[fun ω ↦ ∑ i ∈ S, f i ω | m] ω := h1
    rw [h1', h2, Finset.sum_insert ha]

/-- Conditional expectation identity `\eqref{cond_exp_constant_sample_size_with_replacement}` and
`\eqref{X_{n+1}_cond_exp_growing_sample_size}` for the with-replacement elephant random walk:
for every `n ≥ 1`, `\mathbb{E}[X_{n+1} \mid \mathcal{F}_n] = H_{k(n)}(S_n / n)`. -/
theorem condExp_step_withReplacement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)}
    {p q : ℝ} {f : ℝ → ℝ} (h : IsWithReplacementERW P ℱ X k U p q f)
    {n : ℕ} (hn : 1 ≤ n) :
    P[X (n + 1) | ℱ n] =ᵐ[P]
      fun ω ↦ driftPoly (k n) p f (walkPosition X n ω / n) := by
  have hX_meas : ∀ j, StronglyMeasurable[ℱ j] (X j) := h.adapted_X
  have hX_bdd : ∀ j ω, |X j ω| ≤ 1 := by
    intro j ω
    rcases j with _ | j
    · simp [h.step_zero ω]
    · rcases h.step_pm_one j ω with h1 | h1 <;> simp [h1]
  have hX_int : ∀ j, Integrable (X j) P := fun j ↦
    Integrable.mono' (integrable_const (1 : ℝ))
      ((hX_meas j).mono (ℱ.le j)).aestronglyMeasurable (ae_of_all _ (hX_bdd j))
  let 𝒢 : MeasurableSpace Ω := ℱ n ⊔ MeasurableSpace.comap (U n) inferInstance
  have h𝒢_le : 𝒢 ≤ mΩ := sup_le (ℱ.le n) (by
    intro s hs; obtain ⟨t, ht, rfl⟩ := hs; exact (ℱ.le (n + 1)) _ (h.measurable_U n ht))
  have htower : P[fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] =ᵐ[P]
      P[P[fun ω ↦ (X (n + 1) ω + 1) / 2 | 𝒢] | ℱ n] :=
    (condExp_condExp_of_le (le_sup_left : ℱ n ≤ 𝒢) h𝒢_le).symm
  let S_tup : Finset (Fin (k n) → ℕ) := Fintype.piFinset fun _ : Fin (k n) ↦ Finset.Icc 1 n
  let g_u : (Fin (k n) → ℕ) → Ω → ℝ := fun u ω ↦
    reinforcementProb p f ((samplePlusCount X (k n) u ω : ℝ) / (k n))
  let I_u : (Fin (k n) → ℕ) → Ω → ℝ := fun u ↦
    {ω : Ω | U n ω = u}.indicator (fun _ ↦ (1 : ℝ))
  have hU_meas_set : ∀ u : Fin (k n) → ℕ, MeasurableSet[MeasurableSpace.comap (U n) inferInstance]
      {ω : Ω | U n ω = u} := fun u ↦ ⟨{u}, measurableSet_singleton u, rfl⟩
  have hU_mΩ : ∀ u : Fin (k n) → ℕ, MeasurableSet[mΩ] {ω : Ω | U n ω = u} := fun u ↦
    (ℱ.le (n + 1)) _ (h.measurable_U n (measurableSet_singleton u))
  have hU_ae : ∀ᵐ ω ∂P, U n ω ∈ S_tup := by
    have hdisj : PairwiseDisjoint (S_tup : Set (Fin (k n) → ℕ)) (fun u ↦ {ω : Ω | U n ω = u}) := by
      intro u _ v _ huv; rw [Function.onFun, Set.disjoint_left]
      intro ω hu hv; exact huv (hu.symm.trans hv)
    have hunion_prob : P (⋃ u ∈ S_tup, {ω : Ω | U n ω = u}) = 1 := by
      rw [measure_biUnion_finset (μ := P) hdisj (fun u _ ↦ hU_mΩ u)]
      have hterm : ∀ u ∈ S_tup, P {ω : Ω | U n ω = u} = ENNReal.ofReal (((n : ℝ)⁻¹) ^ (k n)) := by
        intro u hu
        have hu_mem : ∀ j, u j ∈ Finset.Icc 1 n := Fintype.mem_piFinset.mp hu
        have hr := h.sample_law n hn u
        split_ifs at hr
        rw [measureReal_def] at hr
        rw [← hr, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : S_tup.card = n ^ (k n) := by
        simp [S_tup, Fintype.card_piFinset, Nat.card_Icc]
      have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
        ← mul_pow, mul_inv_cancel₀ hnpos, one_pow, ENNReal.ofReal_one]
    have hcompl : P ((⋃ u ∈ S_tup, {ω : Ω | U n ω = u})ᶜ) = 0 := by
      rw [prob_compl_eq_one_sub (Finset.measurableSet_biUnion _ fun u _ ↦ hU_mΩ u), hunion_prob,
        tsub_self]
    rw [ae_iff]
    refine measure_mono_null (fun ω hnot ↦ ?_) hcompl
    intro hunion
    apply hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hunion
    obtain ⟨u, hu, heq⟩ := hunion
    exact heq ▸ hu
  have hΦ_eq : (fun ω ↦ reinforcementProb p f
      ((samplePlusCount X (k n) (U n ω) ω : ℝ) / (k n))) =ᵐ[P]
      fun ω ↦ ∑ u ∈ S_tup, I_u u ω * g_u u ω := by
    filter_upwards [hU_ae] with ω hω
    have hterm : ∀ u ∈ S_tup, I_u u ω * g_u u ω =
        if u = U n ω then reinforcementProb p f ((samplePlusCount X (k n) u ω : ℝ) / (k n))
        else 0 := by
      intro u _
      by_cases heq : u = U n ω
      · simp [I_u, g_u, heq]
      · have hne : U n ω ≠ u := Ne.symm heq
        simp [I_u, heq, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [hω, ↓reduceIte]
  have hgu_meas : ∀ u ∈ S_tup, StronglyMeasurable[ℱ n] (g_u u) := by
    intro u hu
    have hu_mem : ∀ j, u j ∈ Finset.Icc 1 n := Fintype.mem_piFinset.mp hu
    have hcnt : Measurable[ℱ n] (fun ω ↦ samplePlusCount X (k n) u ω) := by
      rw [show (fun ω ↦ samplePlusCount X (k n) u ω) =
          fun ω ↦ ∑ i : Fin (k n), if X (u i) ω = 1 then (1 : ℕ) else 0 from
        funext fun ω ↦ samplePlusCount_def X (k n) u ω]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hjle : u j ≤ n := (Finset.mem_Icc.mp (hu_mem j)).2
      have hXj : Measurable[ℱ n] (X (u j)) := ((hX_meas (u j)).mono (ℱ.mono hjle)).measurable
      exact Measurable.ite (hXj (measurableSet_singleton 1)) measurable_const measurable_const
    let φ : ℕ → ℝ := fun i ↦ reinforcementProb p f ((i : ℝ) / (k n))
    exact ((measurable_of_countable φ).comp hcnt).stronglyMeasurable
  have hgu_bdd : ∀ u ∈ S_tup, ∃ C : ℝ, ∀ ω, ‖g_u u ω‖ ≤ C := by
    intro u _
    let φ_abs : ℕ → ℝ := fun i ↦ |reinforcementProb p f ((i : ℝ) / (k n))|
    refine ⟨∑ i ∈ Finset.range (k n + 1), φ_abs i, fun ω ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have hle : samplePlusCount X (k n) u ω ≤ k n := samplePlusCount_le X (k n) u ω
    have hmem : samplePlusCount X (k n) u ω ∈ Finset.range (k n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    exact Finset.single_le_sum (f := φ_abs) (fun i _ ↦ abs_nonneg _) hmem
  have hterm_ce : ∀ u ∈ S_tup,
      P[fun ω ↦ I_u u ω * g_u u ω | ℱ n] =ᵐ[P]
        fun ω ↦ ((n : ℝ)⁻¹) ^ (k n) * g_u u ω := by
    intro u hu
    obtain ⟨C, hC⟩ := hgu_bdd u hu
    have hIu_meas : StronglyMeasurable[MeasurableSpace.comap (U n) inferInstance] (I_u u) :=
      stronglyMeasurable_const.indicator (hU_meas_set u)
    have hIu_int : Integrable (I_u u) P :=
      (integrable_const (1 : ℝ)).indicator (hU_mΩ u)
    have hprod_int : Integrable (fun ω ↦ g_u u ω * I_u u ω) P :=
      Integrable.bdd_mul hIu_int ((hgu_meas u hu).mono (ℱ.le n)).aestronglyMeasurable
        (ae_of_all _ hC)
    have hcomm : (fun ω ↦ I_u u ω * g_u u ω) = fun ω ↦ g_u u ω * I_u u ω :=
      funext fun ω ↦ mul_comm _ _
    have hpull := condExp_mul_of_stronglyMeasurable_left (hgu_meas u hu) hprod_int hIu_int
    have hind := condExp_indep_eq
      (show MeasurableSpace.comap (U n) inferInstance ≤ mΩ by
        intro s hs; obtain ⟨t, ht, rfl⟩ := hs; exact (ℱ.le (n + 1)) _ (h.measurable_U n ht))
      (ℱ.le n) hIu_meas (h.sample_indep n hn)
    have hint_val : P[I_u u] = ((n : ℝ)⁻¹) ^ (k n) := by
      dsimp [I_u]
      rw [integral_indicator_const (1 : ℝ) (hU_mΩ u), smul_eq_mul, mul_one]
      have hu_mem : ∀ j, u j ∈ Finset.Icc 1 n := Fintype.mem_piFinset.mp hu
      have hr := h.sample_law n hn u
      split_ifs at hr
      exact hr
    rw [hcomm]
    filter_upwards [hpull, hind] with ω h1 h2
    have h1' : P[fun ω ↦ g_u u ω * I_u u ω | ℱ n] ω = g_u u ω * P[I_u u | ℱ n] ω := h1
    rw [h1', h2, hint_val, mul_comm]
  have hsum_ce : P[fun ω ↦ ∑ u ∈ S_tup, I_u u ω * g_u u ω | ℱ n] =ᵐ[P]
      fun ω ↦ ∑ u ∈ S_tup, ((n : ℝ)⁻¹) ^ (k n) * g_u u ω := by
    have hint_u : ∀ u ∈ S_tup, Integrable (fun ω ↦ I_u u ω * g_u u ω) P := by
      intro u hu
      obtain ⟨C, hC⟩ := hgu_bdd u hu
      have hcomm : (fun ω ↦ I_u u ω * g_u u ω) = fun ω ↦ g_u u ω * I_u u ω :=
        funext fun ω ↦ mul_comm _ _
      rw [hcomm]
      exact Integrable.bdd_mul ((integrable_const (1 : ℝ)).indicator (hU_mΩ u))
        ((hgu_meas u hu).mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ hC)
    have hlin := condExp_finset_sum_ae (ℱ n) (ℱ.le n) S_tup hint_u
    have hall := (ae_ball_iff S_tup.countable_toSet).mpr hterm_ce
    filter_upwards [hlin, hall] with ω hω hallω
    rw [hω]
    exact Finset.sum_congr rfl fun u hu ↦ hallω u hu
  have hce_half : P[fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] =ᵐ[P]
      fun ω ↦ ∑ u ∈ S_tup, ((n : ℝ)⁻¹) ^ (k n) * g_u u ω := by
    have hcongr1 : P[P[fun ω ↦ (X (n + 1) ω + 1) / 2 | 𝒢] | ℱ n] =ᵐ[P]
        P[fun ω ↦ reinforcementProb p f
          ((samplePlusCount X (k n) (U n ω) ω : ℝ) / (k n)) | ℱ n] :=
      condExp_congr_ae (h.cond_step_law n hn)
    have hcongr2 : P[fun ω ↦ reinforcementProb p f
        ((samplePlusCount X (k n) (U n ω) ω : ℝ) / (k n)) | ℱ n] =ᵐ[P]
        P[fun ω ↦ ∑ u ∈ S_tup, I_u u ω * g_u u ω | ℱ n] :=
      condExp_congr_ae hΦ_eq
    exact htower.trans (hcongr1.trans (hcongr2.trans hsum_ce))
  have hX_split : (X (n + 1) : Ω → ℝ) =
      (2 : ℝ) • (fun ω ↦ (X (n + 1) ω + 1) / 2) - (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [smul_eq_mul]; ring
  have hhalf_int : Integrable (fun ω ↦ (X (n + 1) ω + 1) / 2) P :=
    ((hX_int (n + 1)).add (integrable_const (1 : ℝ))).div_const 2
  have hce_X : P[X (n + 1) | ℱ n] =ᵐ[P]
      fun ω ↦ 2 * P[fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] ω - 1 := by
    nth_rw 1 [hX_split]
    have hsub := condExp_sub (hhalf_int.smul (2 : ℝ)) (integrable_const (1 : ℝ)) (ℱ n)
    have hmul : P[(2 : ℝ) • fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] =ᵐ[P]
        (2 : ℝ) • P[fun ω ↦ (X (n + 1) ω + 1) / 2 | ℱ n] :=
      condExp_smul (2 : ℝ) (fun ω ↦ (X (n + 1) ω + 1) / 2) (ℱ n)
    have hc := condExp_const (μ := P) (ℱ.le n) (1 : ℝ)
    filter_upwards [hsub, hmul] with ω h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, congrFun hc ω]
  filter_upwards [hce_X, hce_half] with ω h1 h2
  rw [h1, h2, driftPoly_def]
  let A := (Finset.Icc 1 n).filter (fun m ↦ X m ω = 1)
  let B := (Finset.Icc 1 n).filter (fun m ↦ X m ω ≠ 1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    exact (Finset.mem_filter.mp hm2).2 (Finset.mem_filter.mp hm1).2
  have hunion : A ∪ B = Finset.Icc 1 n := by
    ext m; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
  have hfib : ∀ u ∈ S_tup, samplePlusCount X (k n) u ω ∈ Finset.range (k n + 1) := fun u _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (samplePlusCount_le X (k n) u ω))
  have hgroup : ∑ u ∈ S_tup, g_u u ω =
      ∑ i ∈ Finset.range (k n + 1),
        ∑ u ∈ S_tup.filter (fun u ↦ samplePlusCount X (k n) u ω = i), g_u u ω :=
    (Finset.sum_fiberwise_of_maps_to hfib (fun u ↦ g_u u ω)).symm
  have hfiber_val : ∀ i ∈ Finset.range (k n + 1),
      (∑ u ∈ S_tup.filter (fun u ↦ samplePlusCount X (k n) u ω = i), g_u u ω) =
      reinforcementProb p f ((i : ℝ) / (k n)) * ((k n).choose i : ℝ) *
        (A.card : ℝ) ^ i * (B.card : ℝ) ^ (k n - i) := by
    intro i hi
    have hik : i ≤ k n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcongr : ∑ u ∈ S_tup.filter (fun u ↦ samplePlusCount X (k n) u ω = i), g_u u ω =
        ∑ _u ∈ S_tup.filter (fun u ↦ samplePlusCount X (k n) u ω = i),
          reinforcementProb p f ((i : ℝ) / (k n)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have heq := (Finset.mem_filter.mp hu).2
      simp [g_u, heq]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hfilter_eq : S_tup.filter (fun u ↦ samplePlusCount X (k n) u ω = i) =
        (Fintype.piFinset fun _ : Fin (k n) ↦ A ∪ B).filter
          (fun u : Fin (k n) → ℕ ↦ (Finset.univ.filter fun r ↦ u r ∈ A).card = i) := by
      rw [hunion]
      ext u
      simp only [S_tup, Finset.mem_filter, Fintype.mem_piFinset]
      refine and_congr_right fun hu ↦ ?_
      have hcnt_eq : samplePlusCount X (k n) u ω = (Finset.univ.filter fun r ↦ u r ∈ A).card := by
        rw [samplePlusCount_def, Finset.card_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr_mem : u r ∈ Finset.Icc 1 n := hu r
        simp [A, hr_mem]
      rw [hcnt_eq]
    rw [hfilter_eq, card_piFinset_filter_count hdisj (k n) i hik]
    push_cast
    ring
  rw [← Finset.mul_sum, hgroup, Finset.sum_congr rfl hfiber_val]
  obtain ⟨hA_card, hB_card⟩ := card_Icc_filter_eq_one h.step_pm_one n ω
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k : (2 : ℝ) ^ ((1 : ℤ) - ((k n : ℕ) : ℤ)) = 2 * ((2 : ℝ) ^ (k n))⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one, zpow_neg, zpow_natCast]
  rw [h2k, mul_assoc (2 : ℝ),
    Finset.mul_sum (a := ((n : ℝ)⁻¹) ^ (k n)),
    Finset.mul_sum (a := ((2 : ℝ) ^ (k n))⁻¹)]
  refine congrArg (fun s ↦ 2 * s - 1) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hik : i ≤ k n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hA_card, hB_card]
  have h1p : (walkPosition X n ω + (n : ℝ)) / 2 = (n : ℝ) * ((1 + walkPosition X n ω / n) / 2) := by
    field_simp [hnpos]; ring
  have h1m : ((n : ℝ) - walkPosition X n ω) / 2 = (n : ℝ) * ((1 - walkPosition X n ω / n) / 2) := by
    field_simp [hnpos]
  rw [h1p, h1m, mul_pow, mul_pow, div_pow, div_pow, div_eq_mul_inv _ ((2 : ℝ) ^ i)]
  have h2pow : ((2 : ℝ) ^ i)⁻¹ * ((2 : ℝ) ^ (k n - i))⁻¹ = ((2 : ℝ) ^ (k n))⁻¹ := by
    rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hik]
  have hnpow : ((n : ℝ)⁻¹) ^ (k n) * ((n : ℝ) ^ i * (n : ℝ) ^ (k n - i)) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hik, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hnpos)]
  calc ((n : ℝ)⁻¹) ^ (k n) *
        (reinforcementProb p f ((i : ℝ) / (k n)) * ((k n).choose i : ℝ) *
          ((n : ℝ) ^ i * ((1 + walkPosition X n ω / n) ^ i * ((2 : ℝ) ^ i)⁻¹)) *
          ((n : ℝ) ^ (k n - i) *
            ((1 - walkPosition X n ω / n) ^ (k n - i) * ((2 : ℝ) ^ (k n - i))⁻¹)))
      = (((n : ℝ)⁻¹) ^ (k n) * ((n : ℝ) ^ i * (n : ℝ) ^ (k n - i))) *
          (((2 : ℝ) ^ i)⁻¹ * ((2 : ℝ) ^ (k n - i))⁻¹) *
          (reinforcementProb p f ((i : ℝ) / (k n)) * ((k n).choose i : ℝ) *
            (1 + walkPosition X n ω / n) ^ i * (1 - walkPosition X n ω / n) ^ (k n - i)) := by
          ring
    _ = _ := by rw [hnpow, h2pow, one_mul]

/-! ### Almost-Sure Convergence of the Martingale Noise Series -/

private lemma ae_tendsto_stepDiff_noiseSeries {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX_adapt : StronglyAdapted ℱ X) (hX_bdd : ∀ n ω, |X n ω| ≤ 1) :
    ∀ᵐ ω ∂P, ∃ s : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        ((n : ℝ) + 1)⁻¹ * (X (n + 1) ω - P[X (n + 1) | ℱ n] ω)) atTop (𝓝 s) := by
  let d : ℕ → Ω → ℝ := fun n ω ↦ X (n + 1) ω - P[X (n + 1) | ℱ n] ω
  have hX_int : ∀ n, Integrable (X n) P := fun n ↦
    Integrable.mono' (integrable_const (1 : ℝ))
      ((hX_adapt n).mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ (hX_bdd n))
  have hd_md : IsMartingaleDifference d ℱ P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun n ↦ (hX_adapt (n + 1)).sub
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ n))),
      fun n ↦ (hX_int (n + 1)).sub integrable_condExp, fun n ↦ ?_⟩
    have hint_ce : Integrable P[X (n + 1) | ℱ n] P := integrable_condExp
    have hsub := condExp_sub (hX_int (n + 1)) hint_ce (ℱ n)
    have hce : P[P[X (n + 1) | ℱ n] | ℱ n] =ᵐ[P] P[X (n + 1) | ℱ n] :=
      condExp_condExp_of_le (le_rfl : ℱ n ≤ ℱ n) (ℱ.le n)
    filter_upwards [hsub, hce] with ω h1 h2
    change P[X (n + 1) - P[X (n + 1) | ℱ n] | ℱ n] ω = 0
    rw [h1, Pi.sub_apply, h2, sub_self]
  have hce_bdd : ∀ n, ∀ᵐ ω ∂P, |P[X (n + 1) | ℱ n] ω| ≤ 1 := fun n ↦
    ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ (hX_bdd (n + 1)))
  have hd_bdd : ∀ n, ∀ᵐ ω ∂P, |d n ω| ≤ 2 := by
    intro n
    filter_upwards [hce_bdd n] with ω hω
    calc |X (n + 1) ω - P[X (n + 1) | ℱ n] ω|
        ≤ |X (n + 1) ω| + |P[X (n + 1) | ℱ n] ω| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hX_bdd (n + 1) ω) hω
      _ = 2 := by norm_num
  have hd_L2 : ∀ n, MemLp (d n) 2 P := by
    intro n
    refine MemLp.of_bound
      ((hd_md.stronglyMeasurable_succ n).mono (ℱ.le (n + 1))).aestronglyMeasurable 2 ?_
    filter_upwards [hd_bdd n] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have hquad_bdd : ∀ n, ∀ᵐ ω ∂P, P[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω ≤ 4 := by
    intro n
    have hsq_bdd : ∀ᵐ ω' ∂P, ‖d n ω'‖ ^ 2 ≤ (4 : ℝ) := by
      filter_upwards [hd_bdd n] with ω' hω'
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (d n ω')]
    have hsq_int : Integrable (fun ω' ↦ ‖d n ω'‖ ^ 2) P := by
      simpa using (hd_L2 n).integrable_norm_rpow (by norm_num) (by norm_num)
    have hmono : P[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ≤ᵐ[P] P[fun _ ↦ (4 : ℝ) | ℱ n] :=
      condExp_mono hsq_int (integrable_const (4 : ℝ)) hsq_bdd
    have hc : P[fun _ : Ω ↦ (4 : ℝ) | ℱ n] = fun _ ↦ (4 : ℝ) :=
      condExp_const (ℱ.le n) (4 : ℝ)
    filter_upwards [hmono] with ω h1
    have h2 := congrFun hc ω
    linarith
  have hquad_all : ∀ᵐ ω ∂P, ∀ n, P[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω ≤ 4 :=
    ae_all_iff.mpr hquad_bdd
  have hquad_nonneg : ∀ᵐ ω ∂P, ∀ n, 0 ≤ P[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω :=
    ae_all_iff.mpr fun n ↦ condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg _)
  have hw_adapt : StronglyAdapted ℱ (fun n _ ↦ ((n : ℝ) + 1)⁻¹) :=
    fun _ ↦ stronglyMeasurable_const
  have hnoise_conv := hd_md.ae_exists_tendsto_weightedNoiseSum_on_event hd_L2 hw_adapt
  have hsum_inv_sq : Summable (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2 * 4) := by
    have hbase : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
      have hp : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      simpa using (summable_nat_add_iff 1).mpr hp
    refine (hbase.mul_right 4).congr fun n ↦ ?_
    rw [one_div, inv_pow]
  filter_upwards [hquad_all, hquad_nonneg, hnoise_conv] with ω hqω hq0ω hnoiseω
  have hsummable_w : Summable (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2 *
      P[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) := by
    refine Summable.of_nonneg_of_le (fun n : ℕ ↦ mul_nonneg (sq_nonneg _) (hq0ω n))
      (fun n : ℕ ↦ mul_le_mul_of_nonneg_left (hqω n) (sq_nonneg _)) hsum_inv_sq
  obtain ⟨s, hs_conv⟩ := hnoiseω hsummable_w
  refine ⟨s, ?_⟩
  simpa [weightedNoiseSum_def, smul_eq_mul] using hs_conv

/-- Almost sure convergence of the weighted martingale noise series
`∑ n ≥ 1, (n + 1)⁻¹ * (X (n + 1) - H_{k(n)}(S_n / n))` for a with-replacement elephant random
walk with general sample-size schedule `k`. -/
theorem ae_tendsto_weightedNoiseSum_withReplacement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)}
    {p q : ℝ} {f : ℝ → ℝ} (h : IsWithReplacementERW P ℱ X k U p q f) :
    ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) + 1)⁻¹ * (X (n + 1) ω - driftPoly (k n) p f (walkPosition X n ω / n)))
        atTop (𝓝 L) := by
  have hX_bdd : ∀ n ω, |X n ω| ≤ 1 := by
    intro n ω
    rcases n with _ | n
    · simp [h.step_zero ω]
    · rcases h.step_pm_one n ω with h1 | h1 <;> simp [h1]
  have hs_all := ae_tendsto_stepDiff_noiseSeries (P := P) h.adapted_X hX_bdd
  have hce_all : ∀ᵐ ω ∂P, ∀ n ≥ 1,
      P[X (n + 1) | ℱ n] ω = driftPoly (k n) p f (walkPosition X n ω / n) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [condExp_step_withReplacement h hn] with ω hω _
      exact hω
    · exact ae_of_all P fun _ h1 ↦ absurd h1 hn
  filter_upwards [hs_all, hce_all] with ω ⟨s, hs⟩ hce
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ * (X (n + 1) ω - P[X (n + 1) | ℱ n] ω)
  have hs_shift : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), g n) atTop (𝓝 s) :=
    hs.comp (tendsto_add_atTop_nat 1)
  refine ⟨s - g 0, (hs_shift.sub_const (g 0)).congr fun N ↦ ?_⟩
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), add_sub_cancel_left]
  rw [show Finset.Ico (0 + 1) N.succ = Finset.Icc 1 N from Finset.Ico_succ_right_eq_Icc 1 N]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  dsimp only [g]
  rw [hce n (Finset.mem_Icc.mp hn).1]

/-- Almost sure convergence of the weighted martingale noise series
`∑ n ≥ 1, (n + 1)⁻¹ * (X (n + 1) - H_k(S_n / n))` for a with-replacement elephant random walk
with constant sample size `k`. -/
theorem ae_tendsto_noiseSeries_const_withReplacement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} {U : (n : ℕ) → Ω → (Fin k → ℕ)}
    {p q : ℝ} {f : ℝ → ℝ} (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f) :
    ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) + 1)⁻¹ * (X (n + 1) ω - driftPoly k p f (walkPosition X n ω / n)))
        atTop (𝓝 L) :=
  ae_tendsto_weightedNoiseSum_withReplacement h

/-! ### General Almost-Sure Stochastic Approximation Engine -/

/-- General almost-sure convergence engine combining Durrett's L² martingale convergence theorem
(`IsMartingaleDifference.ae_exists_tendsto_weightedNoiseSum_on_event`) with Duflo's deterministic
stochastic approximation theorem (`duflo_prop_1_2_3_real`). -/
theorem ae_tendsto_sa_with_martingaleNoise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X Y D : ℕ → Ω → ℝ} {F : ℝ → ℝ} {xStar K : ℝ} {n₀ : ℕ}
    (hX_adapt : StronglyAdapted ℱ X)
    (hX_bdd : ∀ n ω, |X n ω| ≤ 1)
    (hF_cont : Continuous F)
    (hF_attr : ∀ y : ℝ, y ≠ xStar → F y * (y - xStar) < 0)
    (hF_bdd : ∀ y : ℝ, |F y| ≤ K * (1 + |y|))
    (hK : 0 < K)
    (hD_conv : ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * D n ω) atTop (𝓝 L))
    (hY_rec : ∀ n ≥ n₀, ∀ ω,
      Y (n + 1) ω = Y n ω + ((n : ℝ) + 1)⁻¹ *
        (F (Y n ω) + D n ω + (X (n + 1) ω - P[X (n + 1) | ℱ n] ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 xStar) := by
  let d : ℕ → Ω → ℝ := fun n ω ↦ X (n + 1) ω - P[X (n + 1) | ℱ n] ω
  have hs_all := ae_tendsto_stepDiff_noiseSeries (P := P) hX_adapt hX_bdd
  filter_upwards [hD_conv, hs_all] with ω ⟨LD, hLD⟩ ⟨s, hs_conv'⟩
  have htot_conv : Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * (D n ω + d n ω)) atTop (𝓝 (LD + s)) := by
    have hadd := hLD.add hs_conv'
    refine hadd.congr fun N ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  let L_shift := (LD + s) - ∑ n ∈ Finset.range n₀, ((n : ℝ) + 1)⁻¹ * (D n ω + d n ω)
  have hshift_conv : Tendsto
      (fun M ↦ ∑ m ∈ Finset.range M, ((n₀ + m : ℝ) + 1)⁻¹ * (D (n₀ + m) ω + d (n₀ + m) ω))
      atTop (𝓝 L_shift) := by
    have hcomp : Tendsto
        (fun M ↦ (∑ n ∈ Finset.range (M + n₀), ((n : ℝ) + 1)⁻¹ * (D n ω + d n ω)) -
          ∑ n ∈ Finset.range n₀, ((n : ℝ) + 1)⁻¹ * (D n ω + d n ω)) atTop (𝓝 L_shift) :=
      (htot_conv.comp (tendsto_add_atTop_nat n₀)).sub_const _
    refine hcomp.congr fun M ↦ ?_
    rw [Nat.add_comm M n₀, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right n₀ M),
      add_sub_cancel_left]
    have hIco : Finset.Ico n₀ (n₀ + M) = Finset.Ico (0 + n₀) (M + n₀) := by congr 1 <;> omega
    rw [hIco, ← Finset.sum_Ico_add (f := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (D n ω + d n ω)) 0 M n₀,
      Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; ring
  have hduflo := duflo_prop_1_2_3_real (F := F) (α := 0) (xStar := xStar) (K := K)
    (γ := fun m ↦ ((n₀ + m : ℝ) + 1)⁻¹)
    (ε := fun m ↦ if m = 0 then 0 else D (n₀ + (m - 1)) ω + d (n₀ + (m - 1)) ω)
    (x := fun m ↦ Y (n₀ + m) ω)
    hF_cont (by simpa using hF_attr) hF_bdd hK
    (fun m ↦ by positivity)
    (by
      have h1 : Tendsto (fun m : ℕ ↦ ((n₀ + m : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1
          (tendsto_atTop_add_const_left atTop (n₀ : ℝ) tendsto_natCast_atTop_atTop)
      exact tendsto_inv_atTop_zero.comp h1)
    (by
      intro hsum
      have hbase : ¬ Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) := by
        intro hb
        have hnat : Summable (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
          rw [← summable_nat_add_iff 1]
          refine hb.congr fun m ↦ ?_
          push_cast; ring
        exact Real.not_summable_natCast_inv hnat
      have hshift : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) := by
        rw [← summable_nat_add_iff n₀]
        exact hsum.congr fun m ↦ by push_cast; ring
      exact hbase hshift)
    ⟨L_shift, by simpa using hshift_conv⟩
    (fun m ↦ by
      have hrec := hY_rec (n₀ + m) (Nat.le_add_right n₀ m) ω
      have hidx : n₀ + (m + 1) = n₀ + m + 1 := by omega
      rw [hidx, hrec]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        sub_zero, d]
      push_cast
      ring)
  exact (tendsto_add_atTop_iff_nat n₀).mp (hduflo.congr fun m ↦ by rw [Nat.add_comm n₀ m])

end

end Papers.arxiv_2507_14626
