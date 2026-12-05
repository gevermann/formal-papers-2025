module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth O. Roberts, Jeffrey S. Rosenthal,
   "Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms",
   arXiv:2501.16506, https://arxiv.org/abs/2501.16506. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16506.CycleIndependence
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Regenerative Coupling and Path Law Identity (Lemma 8)

This module proves that the canonical interleaved regenerative path `dbdRegenPath` on
`(DbdRegenOmega, dbdRegenMeasure ν₀ A B C)` has exact path law equal to the double-birth-death
Markov chain started from `ν₀.prod (Measure.dirac true)` (`hasLaw_dbdRegenPath`). Combining this
with the i.i.d. cycle decomposition from `CycleIndependence`, it establishes Lemma 8
(`\label{difflemma}`) of Roberts and Rosenthal (`arXiv:2501.16506`).

## Main declarations

* `Papers.«arxiv-2501.16506».hasLaw_dbdRegenPath`: the explicit regenerative construction
  `dbdRegenPath` realizes `markovChainLaw (ν₀.prod (Measure.dirac true)) (dbdKernel A B C hABC)`.
* `Papers.«arxiv-2501.16506».exists_regen_coupling_markovChainLaw`: existence of an i.i.d.
  geometric/step decomposition `(G, H, E, F)` and stopping times `T_n` satisfying the exact cycle
  displacement identity of Lemma 8 with law `markovChainLaw (ν₀.prod (Measure.dirac true)) ...`.
* `Papers.«arxiv-2501.16506».markovChainLaw_dbdRegenPath_eq`: pushforward invariance of the
  regenerative path law along `dbdRegenPath`.

## Source correspondence

* `nonrevtemp.tex`, Section 6 (`\label{sec-proof}`): Lemma 8
  (`\label{difflemma}`, lines 817–865).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_16506

private theorem geometricMeasure_dbdStopProb_Ici {A B C : ℝ≥0} (hABC : A + B + C = 1)
    (hC : 0 < C) (m : ℕ) :
    geometricMeasure (dbdStopProb C) {n | m ≤ n} = (1 - (C : ℝ≥0∞)) ^ m := by
  have hC1 : C ≤ 1 := by rw [← hABC]; exact le_add_self
  by_cases hC_lt : C < 1
  · have hr := geometricMeasure_real_Ici (dbdStopProb_ne_zero hC hC1) m
    rw [dbdStopProb_coe_of_le_one hC1] at hr
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_pow,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, NNReal.coe_sub hC1, NNReal.coe_one,
      ← hr, ofReal_measureReal]
  · have hC_eq : C = 1 := le_antisymm hC1 (not_lt.1 hC_lt)
    rw [dbdStopProb_eq_one_of_eq_one hC_eq, geometricMeasure_one, hC_eq, ENNReal.coe_one, tsub_self]
    cases m <;> simp [Measure.dirac_apply']

private theorem geometricMeasure_dbdStopProb_singleton {A B C : ℝ≥0} (hABC : A + B + C = 1)
    (hC : 0 < C) (k : ℕ) :
    geometricMeasure (dbdStopProb C) {k} = (C : ℝ≥0∞) * (1 - (C : ℝ≥0∞)) ^ k := by
  have hC1 : C ≤ 1 := by rw [← hABC]; exact le_add_self
  by_cases hC_lt : C < 1
  · have hr := geometricMeasure_real_singleton (dbdStopProb_ne_zero hC hC1) k
    rw [dbdStopProb_coe_of_le_one hC1] at hr
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_pow, ← ENNReal.coe_mul,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_sub hC1,
      NNReal.coe_one, mul_comm, ← hr, ofReal_measureReal]
  · have hC_eq : C = 1 := le_antisymm hC1 (not_lt.1 hC_lt)
    rw [dbdStopProb_eq_one_of_eq_one hC_eq, geometricMeasure_one, hC_eq, ENNReal.coe_one, tsub_self]
    cases k <;> simp [Measure.dirac_apply']

private theorem one_sub_C_mul_dbdStepLaw {A B C : ℝ≥0} (hABC : A + B + C = 1)
    (u v : ℤ) (b : Bool) :
    (1 - (C : ℝ≥0∞)) * dbdStepLaw A B C {(if b then (1 : ℤ) else -1) * (v - u)} =
      dbdKernel A B C hABC (u, b) {(v, b)} := by
  have hC1 : C ≤ 1 := by rw [← hABC]; exact le_add_self
  by_cases hC : C < 1
  · have hmul : ∀ X : ℝ≥0, (1 - (C : ℝ≥0∞)) * ((X / (1 - C) : ℝ≥0) : ℝ≥0∞) = X := fun X ↦ by
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_mul,
        mul_div_cancel₀ _ (tsub_pos_of_lt hC).ne']
    rcases eq_or_ne v (u + 1) with rfl | h1
    · cases b <;> simp [dbdKernel_apply_singleton, dbdStepLaw_apply_neg_one hABC hC,
        dbdStepLaw_apply_one hABC hC, hmul]
    · rcases eq_or_ne v (u - 1) with rfl | h2
      · cases b <;> simp [dbdKernel_apply_singleton, show ¬ (u - 1 = u + 1) by omega,
          dbdStepLaw_apply_one hABC hC, dbdStepLaw_apply_neg_one hABC hC, hmul]
      · rw [dbdStepLaw_apply_singleton_of_ne (by cases b <;> simp <;> omega)
          (by cases b <;> simp <;> omega), mul_zero]
        cases b <;> simp [dbdKernel_apply_singleton, h1, h2]
  · have hC_eq : C = 1 := le_antisymm hC1 (not_lt.1 hC)
    have hAB0 : A = 0 ∧ B = 0 := by
      have h := hABC; rw [hC_eq, add_eq_right, add_eq_zero] at h; exact h
    rcases hAB0 with ⟨rfl, rfl⟩; subst hC_eq
    cases b <;> simp [dbdKernel_apply_singleton]

private theorem indepFun_zero_shift_infinitePi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    IndepFun (fun u : ℕ → α ↦ u 0) (fun u : ℕ → α ↦ fun n ↦ u (n + 1))
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega
  have h1 : Measurable (fun x : ↑({0} : Set ℕ) → α ↦ x ⟨0, rfl⟩) :=
    measurable_pi_apply (⟨0, rfl⟩ : ↑({0} : Set ℕ))
  have h2 : Measurable (fun x : ↑(Set.Ici 1) → α ↦ fun n : ℕ ↦ x ⟨n + 1, by simp⟩) :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply (⟨n + 1, by simp⟩ : ↑(Set.Ici 1))
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ) hdisj).comp h1 h2

private theorem infinitePi_range_pi {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (m : ℕ) (d : Fin m → α) :
    (Measure.infinitePi fun _ : ℕ ↦ μ) {u | ∀ j : Fin m, u j.1 = d j} = ∏ j : Fin m, μ {d j} := by
  let B : ℕ → Set α := fun i ↦ if h : i < m then {d ⟨i, h⟩} else Set.univ
  have hB : ∀ i ∈ Finset.range m, MeasurableSet (B i) := fun i hi ↦ by
    simp only [Finset.mem_range] at hi; simp [B, hi]
  have heq : {u : ℕ → α | ∀ j : Fin m, u j.1 = d j} = ((Finset.range m : Set ℕ).pi B) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, B]
    exact ⟨fun h i hi ↦ by simp [hi, h ⟨i, hi⟩], fun h ⟨i, hi⟩ ↦ by simpa [hi] using h i hi⟩
  rw [heq, Measure.infinitePi_pi _ hB, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [B, hi]

private abbrev HalfOmega := (ℕ → ℕ) × (ℕ → ℕ → ℤ)

private def halfMeasure (A B C : ℝ≥0) : Measure HalfOmega :=
  (dbdGeomSeqMeasure C).prod (dbdStepMatMeasure A B C)

private instance (A B C : ℝ≥0) : IsProbabilityMeasure (halfMeasure A B C) := by
  unfold halfMeasure; infer_instance

private theorem measurable_halfCyclePath (k : ℕ) :
    ∀ (x : ℤ) (b : Bool), Measurable (fun p : HalfOmega ↦ halfCyclePath x b p.1 p.2 k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x b
    rw [measurable_iff_comap_le]; rintro _ ⟨t, _, rfl⟩
    let sgn : ℤ := if b then 1 else -1
    have hset : (fun p : HalfOmega ↦ halfCyclePath x b p.1 p.2 k) ⁻¹' t =
        ({p : HalfOmega | k ≤ p.1 0} ∩
          {p : HalfOmega | (x + sgn * ∑ i ∈ Finset.range k, p.2 0 i, b) ∈ t}) ∪
        ⋃ (g₀ : Fin k) (x' : ℤ),
          ({p : HalfOmega | p.1 0 = g₀.1} ∩
            {p : HalfOmega | x + sgn * ∑ i ∈ Finset.range g₀.1, p.2 0 i = x'} ∩
            ((fun p : HalfOmega ↦ (fun n ↦ p.1 (n + 1), fun n ↦ p.2 (n + 1))) ⁻¹'
              ((fun q : HalfOmega ↦ halfCyclePath x' (!b) q.1 q.2 (k - (g₀.1 + 1))) ⁻¹' t))) := by
      ext p; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion]
      by_cases hk : k ≤ p.1 0
      · rw [halfCyclePath_of_le _ _ _ _ hk]
        exact ⟨fun h ↦ Or.inl ⟨hk, h⟩, by rintro (⟨_, h⟩ | ⟨g₀, _, h1, _⟩); exacts [h, by omega]⟩
      · have hgt : p.1 0 < k := not_le.1 hk
        rw [halfCyclePath_of_gt _ _ _ _ hgt]
        exact ⟨fun h ↦ Or.inr ⟨⟨p.1 0, hgt⟩,
          x + sgn * ∑ i ∈ Finset.range (p.1 0), p.2 0 i, ⟨rfl, rfl⟩, h⟩,
          by rintro (⟨h1, _⟩ | ⟨g₀, x', ⟨hg0, hx'⟩, h⟩)
             · exact False.elim (hk h1)
             · dsimp only [sgn] at hx'; rw [← hx', ← hg0] at h; exact h⟩
    rw [hset]
    exact ((measurableSet_Ici.preimage (measurable_pi_apply 0 |>.comp measurable_fst)).inter
      ((MeasurableSet.of_discrete).preimage (by fun_prop))).union
      (MeasurableSet.iUnion fun g₀ ↦ MeasurableSet.iUnion fun x' ↦
        (((measurableSet_singleton _).preimage (measurable_pi_apply 0 |>.comp measurable_fst)).inter
          ((measurableSet_singleton _).preimage (by fun_prop))).inter
          (((MeasurableSet.of_discrete).preimage
            (ih (k - (g₀.1 + 1)) (by omega) x' (!b))).preimage (by fun_prop)))

private theorem halfCyclePath_segment_iff {m : ℕ} (x₀ : ℤ) (b : Bool)
    (w : Fin (m + 1) → ℤ × Bool) (hw0 : w 0 = (x₀, b)) (r : ℕ) (hrm : r ≤ m)
    (hb : ∀ k : Fin (m + 1), k.1 ≤ r → (w k).2 = b) (g : ℕ → ℕ) (e : ℕ → ℕ → ℤ)
    (hrg : r ≤ g 0) :
    (∀ k : Fin (m + 1), k.1 ≤ r → halfCyclePath x₀ b g e k.1 = w k) ↔
      (∀ j : Fin r, e 0 j.1 =
        (if b then (1 : ℤ) else -1) * ((w ⟨j.1 + 1, by omega⟩).1 - (w ⟨j.1, by omega⟩).1)) := by
  let sgn : ℤ := if b then 1 else -1
  have hsgn : sgn * sgn = 1 := by cases b <;> simp [sgn]
  constructor
  · intro hp j
    have h1 := congrArg Prod.fst (hp ⟨j.1, by omega⟩ j.2.le)
    have h2 := congrArg Prod.fst (hp ⟨j.1 + 1, by omega⟩ j.2)
    rw [halfCyclePath_of_le _ _ _ _ (le_trans j.2.le hrg)] at h1
    rw [halfCyclePath_of_le _ _ _ _ (le_trans j.2 hrg)] at h2
    simp only [Finset.sum_range_succ, mul_add] at h2
    have hsub : (w ⟨j.1 + 1, by omega⟩).1 - (w ⟨j.1, by omega⟩).1 = sgn * e 0 j.1 := by linarith
    calc e 0 j.1 = (sgn * sgn) * e 0 j.1 := by rw [hsgn, one_mul]
      _ = sgn * (sgn * e 0 j.1) := by ring
      _ = _ := by rw [← hsub]
  · intro hd k hk; have hk' : k.1 ≤ r := hk
    rw [halfCyclePath_of_le _ _ _ _ (le_trans hk hrg)]
    have hfst : x₀ + sgn * ∑ i ∈ Finset.range k.1, e 0 i = (w k).1 := by
      rcases k with ⟨kv, hkv⟩; change kv ≤ r at hk'
      induction kv with
      | zero => rw [show (⟨0, hkv⟩ : Fin (m + 1)) = 0 from Fin.ext rfl, hw0]; simp
      | succ kv ihk =>
        have hprev : x₀ + sgn * ∑ i ∈ Finset.range kv, e 0 i = (w ⟨kv, by omega⟩).1 := by
          simpa using ihk (by omega) (by simp; omega) (by omega)
        have hdk : e 0 kv = sgn * ((w ⟨kv + 1, hkv⟩).1 - (w ⟨kv, by omega⟩).1) :=
          hd ⟨kv, by omega⟩
        simp only [Finset.sum_range_succ, mul_add]
        have hstep : sgn * e 0 kv = (w ⟨kv + 1, hkv⟩).1 - (w ⟨kv, by omega⟩).1 := by
          calc sgn * e 0 kv = (sgn * sgn) * ((w ⟨kv + 1, hkv⟩).1 - (w ⟨kv, by omega⟩).1) := by
                rw [hdk]; ring
            _ = _ := by rw [hsgn, one_mul]
        linarith
    exact Prod.ext hfst (hb k hk).symm

private theorem halfCyclePath_flip_time_eq {m : ℕ} (x₀ : ℤ) (b : Bool)
    (w : Fin (m + 1) → ℤ × Bool) (g₀ : ℕ) (hg₀ : g₀ < m)
    (hle : ∀ k : Fin (m + 1), k.1 ≤ g₀ → (w k).2 = b) (hk₁ : (w ⟨g₀ + 1, by omega⟩).2 ≠ b)
    (g : ℕ → ℕ) (e : ℕ → ℕ → ℤ)
    (hp : ∀ k : Fin (m + 1), halfCyclePath x₀ b g e k.1 = w k) : g 0 = g₀ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := congrArg Prod.snd (hp ⟨g 0 + 1, by omega⟩)
    rw [halfCyclePath_of_gt _ _ _ _ (Nat.lt_succ_self (g 0))] at h1
    have hsub0 : (⟨g 0 + 1, by omega⟩ : Fin (m + 1)).1 - (g 0 + 1) = 0 := Nat.sub_self _
    rw [hsub0, halfCyclePath_zero] at h1
    have h2 := hle ⟨g 0 + 1, by omega⟩ hlt
    cases b <;> simp_all
  · have h1 := congrArg Prod.snd (hp ⟨g₀ + 1, by omega⟩)
    rw [halfCyclePath_of_le _ _ _ _ hgt] at h1
    exact hk₁ (h1.symm.trans rfl)

private theorem halfMeasure_split_first (A B C : ℝ≥0) {s₀ : Set ℕ} (hs₀ : MeasurableSet s₀)
    {u₀ : Set (ℕ → ℤ)} (hu₀ : MeasurableSet u₀) {S : Set HalfOmega} (hS : MeasurableSet S) :
    halfMeasure A B C
      {p : HalfOmega | p.1 0 ∈ s₀ ∧ p.2 0 ∈ u₀ ∧
        (fun n ↦ p.1 (n + 1), fun n ↦ p.2 (n + 1)) ∈ S} =
      geometricMeasure (dbdStopProb C) s₀ *
        (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) u₀ * halfMeasure A B C S := by
  let E := {p : HalfOmega | p.1 0 ∈ s₀ ∧ p.2 0 ∈ u₀ ∧
    (fun n ↦ p.1 (n + 1), fun n ↦ p.2 (n + 1)) ∈ S}
  have hEm : MeasurableSet E := (hs₀.preimage (measurable_pi_apply 0 |>.comp measurable_fst)).inter
    ((hu₀.preimage (measurable_pi_apply 0 |>.comp measurable_snd)).inter
      (hS.preimage (by fun_prop)))
  let fg : (ℕ → ℕ) → ℝ≥0∞ := fun g ↦ s₀.indicator 1 (g 0)
  let fe : (ℕ → ℕ → ℤ) → ℝ≥0∞ := fun e ↦ u₀.indicator 1 (e 0)
  let fS : (ℕ → ℕ) → (ℕ → ℕ → ℤ) → ℝ≥0∞ :=
    fun g e ↦ S.indicator 1 (fun n ↦ g (n + 1), fun n ↦ e (n + 1))
  have hfg : Measurable fg :=
    (measurable_indicator_const_iff 1).2 hs₀ |>.comp (measurable_pi_apply 0)
  have hfe : Measurable fe :=
    (measurable_indicator_const_iff 1).2 hu₀ |>.comp (measurable_pi_apply 0)
  have hfS : Measurable (fun p : HalfOmega ↦ fS p.1 p.2) :=
    (measurable_indicator_const_iff 1).2 hS |>.comp (by fun_prop)
  have hset : ∀ p : HalfOmega,
      E.indicator (1 : HalfOmega → ℝ≥0∞) p = fg p.1 * (fe p.2 * fS p.1 p.2) := fun ⟨g, e⟩ ↦ by
    by_cases hg : g 0 ∈ s₀ <;> by_cases he : e 0 ∈ u₀ <;>
      by_cases hSp : (fun n ↦ g (n + 1), fun n ↦ e (n + 1)) ∈ S <;>
      simp [E, fg, fe, fS, hg, he, hSp]
  rw [← lintegral_indicator_one hEm, lintegral_congr hset, halfMeasure,
    lintegral_prod _ (by fun_prop)]
  have hinner : ∀ g : ℕ → ℕ,
      ∫⁻ e : ℕ → ℕ → ℤ, fg g * (fe e * fS g e) ∂dbdStepMatMeasure A B C =
        (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) u₀ *
          (fg g * ∫⁻ e' : ℕ → ℕ → ℤ, S.indicator 1 (fun n ↦ g (n + 1), e')
            ∂dbdStepMatMeasure A B C) := fun g ↦ by
    let ψ : (ℕ → ℕ → ℤ) → ℝ≥0∞ := fun e' ↦ S.indicator 1 (fun n ↦ g (n + 1), e')
    have hψ : Measurable ψ :=
      (measurable_indicator_const_iff 1).2 hS |>.comp measurable_prodMk_left
    have hφm : Measurable (u₀.indicator (1 : (ℕ → ℤ) → ℝ≥0∞)) :=
      (measurable_indicator_const_iff 1).2 hu₀
    have hcm : (∫⁻ e : ℕ → ℕ → ℤ, fg g * (fe e * fS g e) ∂dbdStepMatMeasure A B C) =
        fg g * ∫⁻ e : ℕ → ℕ → ℤ,
          u₀.indicator (1 : (ℕ → ℤ) → ℝ≥0∞) (e 0) * ψ (fun n ↦ e (n + 1))
          ∂dbdStepMatMeasure A B C :=
      lintegral_const_mul (fg g) (hfe.mul (hfS.comp measurable_prodMk_left))
    have hi : (∫⁻ e : ℕ → ℕ → ℤ,
          u₀.indicator (1 : (ℕ → ℤ) → ℝ≥0∞) (e 0) * ψ (fun n ↦ e (n + 1))
          ∂dbdStepMatMeasure A B C) =
        (∫⁻ ω, (u₀.indicator (1 : (ℕ → ℤ) → ℝ≥0∞) ∘ fun u ↦ u 0) ω ∂dbdStepMatMeasure A B C) *
        ∫⁻ ω, (ψ ∘ fun u n ↦ u (n + 1)) ω ∂dbdStepMatMeasure A B C := by
      rw [dbdStepMatMeasure_def]
      exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hφm.comp (measurable_pi_apply 0))
        (hψ.comp (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)))
        ((indepFun_zero_shift_infinitePi (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)).comp
          hφm hψ)
    have hmap0 : (∫⁻ ω : ℕ → ℕ → ℤ, (u₀.indicator (1 : (ℕ → ℤ) → ℝ≥0∞) ∘ fun u ↦ u 0) ω
          ∂dbdStepMatMeasure A B C) = (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) u₀ := by
      change (∫⁻ u : ℕ → ℕ → ℤ, u₀.indicator (1 : (ℕ → ℤ) → ℝ≥0∞) (u 0)
        ∂dbdStepMatMeasure A B C) = _
      rw [← lintegral_map hφm (measurable_pi_apply 0),
        dbdStepMatMeasure_def, (measurePreserving_eval_infinitePi _ 0).map_eq,
        lintegral_indicator_one hu₀]
    have hmapS : (∫⁻ ω : ℕ → ℕ → ℤ, (ψ ∘ fun u n ↦ u (n + 1)) ω ∂dbdStepMatMeasure A B C) =
        ∫⁻ e' : ℕ → ℕ → ℤ, ψ e' ∂dbdStepMatMeasure A B C := by
      change (∫⁻ u : ℕ → ℕ → ℤ, ψ (fun n ↦ u (n + 1)) ∂dbdStepMatMeasure A B C) = _
      rw [← lintegral_map hψ (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)),
        dbdStepMatMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]
    rw [hcm, hi, hmap0, hmapS]; ring
  simp_rw [hinner]
  let gInt : (ℕ → ℕ) → ℝ≥0∞ := fun g' ↦
    ∫⁻ e' : ℕ → ℕ → ℤ, S.indicator 1 (g', e') ∂dbdStepMatMeasure A B C
  have hgInt : Measurable gInt :=
    Measurable.lintegral_prod_right' ((measurable_indicator_const_iff 1).2 hS)
  have hsm : Measurable (s₀.indicator (1 : ℕ → ℝ≥0∞)) :=
    (measurable_indicator_const_iff 1).2 hs₀
  have hcm2 : (∫⁻ g : ℕ → ℕ, (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) u₀ *
        (fg g * ∫⁻ e' : ℕ → ℕ → ℤ, S.indicator 1 (fun n ↦ g (n + 1), e')
          ∂dbdStepMatMeasure A B C) ∂dbdGeomSeqMeasure C) =
      (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) u₀ *
        ∫⁻ g : ℕ → ℕ, s₀.indicator (1 : ℕ → ℝ≥0∞) (g 0) * gInt (fun n ↦ g (n + 1))
          ∂dbdGeomSeqMeasure C :=
    lintegral_const_mul _
      (hfg.mul (hgInt.comp (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1))))
  have hi2 : (∫⁻ g : ℕ → ℕ, s₀.indicator (1 : ℕ → ℝ≥0∞) (g 0) * gInt (fun n ↦ g (n + 1))
        ∂dbdGeomSeqMeasure C) =
      (∫⁻ ω, (s₀.indicator (1 : ℕ → ℝ≥0∞) ∘ fun u ↦ u 0) ω ∂dbdGeomSeqMeasure C) *
      ∫⁻ ω, (gInt ∘ fun u n ↦ u (n + 1)) ω ∂dbdGeomSeqMeasure C := by
    rw [dbdGeomSeqMeasure_def]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      hfg (hgInt.comp (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)))
      ((indepFun_zero_shift_infinitePi (geometricMeasure (dbdStopProb C))).comp hsm hgInt)
  have hmapG0 : (∫⁻ ω : ℕ → ℕ, (s₀.indicator (1 : ℕ → ℝ≥0∞) ∘ fun u ↦ u 0) ω
        ∂dbdGeomSeqMeasure C) = geometricMeasure (dbdStopProb C) s₀ := by
    change (∫⁻ u : ℕ → ℕ, s₀.indicator (1 : ℕ → ℝ≥0∞) (u 0) ∂dbdGeomSeqMeasure C) = _
    rw [← lintegral_map hsm (measurable_pi_apply 0),
      dbdGeomSeqMeasure_def, (measurePreserving_eval_infinitePi _ 0).map_eq,
      lintegral_indicator_one hs₀]
  have hmapGS : (∫⁻ ω : ℕ → ℕ, (gInt ∘ fun u n ↦ u (n + 1)) ω ∂dbdGeomSeqMeasure C) =
      ∫⁻ g' : ℕ → ℕ, gInt g' ∂dbdGeomSeqMeasure C := by
    change (∫⁻ u : ℕ → ℕ, gInt (fun n ↦ u (n + 1)) ∂dbdGeomSeqMeasure C) = _
    rw [← lintegral_map hgInt (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)),
      dbdGeomSeqMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]
  have hprodS : ∫⁻ g' : ℕ → ℕ, gInt g' ∂dbdGeomSeqMeasure C =
      ((dbdGeomSeqMeasure C).prod (dbdStepMatMeasure A B C)) S := by
    dsimp only [gInt]
    symm
    rw [← lintegral_indicator_one hS]
    exact lintegral_prod _ ((measurable_indicator_const_iff 1).2 hS).aemeasurable
  rw [hcm2, hi2, hmapG0, hmapGS, hprodS]
  ring

private theorem halfMeasure_prefix_singleton (A B C : ℝ≥0) (hABC : A + B + C = 1) (hC : 0 < C)
    (m : ℕ) :
    ∀ (x₀ : ℤ) (b : Bool) (w : Fin (m + 1) → ℤ × Bool),
      halfMeasure A B C {p : HalfOmega | ∀ k : Fin (m + 1), halfCyclePath x₀ b p.1 p.2 k = w k} =
        (Measure.dirac (x₀, b)) {w 0} *
          ∏ k : Fin m, dbdKernel A B C hABC (w k.castSucc) {w k.succ} := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x₀ b w
    by_cases hw0 : w 0 = (x₀, b)
    · rw [hw0, Measure.dirac_apply, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
        one_mul]
      let flipFinset : Finset (Fin (m + 1)) := Finset.univ.filter (fun k ↦ (w k).2 ≠ b)
      by_cases hflip : flipFinset.Nonempty
      · let k₁ : Fin (m + 1) := flipFinset.min' hflip
        have hk₁_ne : (w k₁).2 ≠ b := (Finset.mem_filter.1 (Finset.min'_mem flipFinset hflip)).2
        have hk₁_b : (w k₁).2 = !b := by cases b <;> cases h : (w k₁).2 <;> simp_all
        have hk₁_pos : 0 < k₁.1 :=
          Nat.pos_of_ne_zero fun h0 ↦ hk₁_ne (by rw [show k₁ = 0 from Fin.ext h0, hw0])
        let g₀ : ℕ := k₁.1 - 1
        have hg₀_eq : k₁.1 = g₀ + 1 := by omega
        have hg₀_lt : g₀ < m := by omega
        let k₀ : Fin (m + 1) := ⟨g₀, by omega⟩
        have hle_b : ∀ k : Fin (m + 1), k.1 ≤ g₀ → (w k).2 = b := fun k hk ↦ by
          by_contra hne
          have hle := Finset.min'_le flipFinset k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
          change k₁.1 ≤ k.1 at hle; omega
        have hk₀_b : (w k₀).2 = b := hle_b k₀ le_rfl
        have hk₁_ne' : (w ⟨g₀ + 1, by omega⟩).2 ≠ b := by
          simpa [show (⟨g₀ + 1, by omega⟩ : Fin (m + 1)) = k₁ from Fin.ext hg₀_eq.symm] using hk₁_ne
        by_cases hx1 : (w k₁).1 = (w k₀).1
        · let m' : ℕ := m - (g₀ + 1)
          let w' : Fin (m' + 1) → ℤ × Bool := fun s ↦ w ⟨g₀ + 1 + s.1, by omega⟩
          have hw'0 : w' 0 = ((w k₀).1, !b) := by
            ext <;> simp [w', ← hx1, ← hk₁_b,
              show (⟨g₀ + 1 + 0, _⟩ : Fin (m + 1)) = k₁ from Fin.ext hg₀_eq.symm]
          let d : Fin g₀ → ℤ := fun j ↦
            (if b then (1 : ℤ) else -1) * ((w ⟨j.1 + 1, by omega⟩).1 - (w ⟨j.1, by omega⟩).1)
          let S_tail : Set HalfOmega :=
            {q : HalfOmega | ∀ s : Fin (m' + 1), halfCyclePath (w k₀).1 (!b) q.1 q.2 s.1 = w' s}
          have hset : {p : HalfOmega | ∀ k : Fin (m + 1), halfCyclePath x₀ b p.1 p.2 k = w k} =
              {p : HalfOmega | p.1 0 ∈ ({g₀} : Set ℕ) ∧
                p.2 0 ∈ {u : ℕ → ℤ | ∀ j : Fin g₀, u j.1 = d j} ∧
                (fun n ↦ p.1 (n + 1), fun n ↦ p.2 (n + 1)) ∈ S_tail} := by
            ext ⟨g, e⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, S_tail]
            constructor
            · intro hp
              have hg0 := halfCyclePath_flip_time_eq x₀ b w g₀ hg₀_lt hle_b hk₁_ne' g e hp
              have hxend := congrArg Prod.fst (hp k₀)
              rw [halfCyclePath_of_le _ _ _ _ (by simp [k₀, hg0])] at hxend
              have hxend' : x₀ + (if b then (1 : ℤ) else -1) * ∑ i ∈ Finset.range g₀, e 0 i =
                  (w k₀).1 := hxend
              refine ⟨hg0, (halfCyclePath_segment_iff x₀ b w hw0 g₀ (by omega) hle_b g e
                (by omega)).1 (fun k _ ↦ hp k), fun s ↦ ?_⟩
              have h1 := hp ⟨g₀ + 1 + s.1, by omega⟩
              have hgt1 : g 0 < (⟨g₀ + 1 + s.1, by omega⟩ : Fin (m + 1)).1 := by simp [hg0]; omega
              rw [halfCyclePath_of_gt _ _ _ _ hgt1] at h1
              have hsub1 : (⟨g₀ + 1 + s.1, by omega⟩ : Fin (m + 1)).1 - (g 0 + 1) = s.1 := by
                simp [hg0]
              rw [hsub1, hg0, hxend'] at h1
              exact h1
            · rintro ⟨hg0, hd, hs⟩ k
              by_cases hk : k.1 ≤ g₀
              · exact (halfCyclePath_segment_iff x₀ b w hw0 g₀ (by omega) hle_b g e
                  (by omega)).2 hd k hk
              · have h1 := hs ⟨k.1 - (g₀ + 1), by omega⟩
                have hk_eq : (⟨g₀ + 1 + (k.1 - (g₀ + 1)), by omega⟩ : Fin (m + 1)) = k :=
                  Fin.ext (by simp; omega)
                change halfCyclePath (w k₀).1 (!b) (fun n ↦ g (n + 1)) (fun n ↦ e (n + 1))
                  (k.1 - (g₀ + 1)) = w ⟨g₀ + 1 + (k.1 - (g₀ + 1)), by omega⟩ at h1
                rw [hk_eq] at h1
                have hxend := congrArg Prod.fst ((halfCyclePath_segment_iff x₀ b w hw0 g₀
                  (by omega) hle_b g e (by omega)).2 hd k₀ le_rfl)
                rw [halfCyclePath_of_le _ _ _ _ (by simp [k₀, hg0])] at hxend
                have hxend' : x₀ + (if b then (1 : ℤ) else -1) * ∑ i ∈ Finset.range g₀, e 0 i =
                    (w k₀).1 := hxend
                rw [halfCyclePath_of_gt _ _ _ _ (by omega : g 0 < k.1), hg0, hxend']
                exact h1
          have hStm : MeasurableSet S_tail := by
            rw [show S_tail = ⋂ s : Fin (m' + 1),
                (fun q : HalfOmega ↦ halfCyclePath (w k₀).1 (!b) q.1 q.2 s.1) ⁻¹' {w' s} from by
              ext q; simp [S_tail]]
            exact MeasurableSet.iInter fun s ↦
              (measurableSet_singleton (w' s)).preimage (measurable_halfCyclePath s.1 (w k₀).1 (!b))
          have hE0m : MeasurableSet {u : ℕ → ℤ | ∀ j : Fin g₀, u j.1 = d j} := by
            rw [show {u : ℕ → ℤ | ∀ j : Fin g₀, u j.1 = d j} =
                ⋂ j : Fin g₀, (fun u : ℕ → ℤ ↦ u j.1) ⁻¹' {d j} from by ext u; simp]
            exact MeasurableSet.iInter fun j ↦
              (measurableSet_singleton (d j)).preimage (measurable_pi_apply j.1)
          rw [hset, halfMeasure_split_first A B C (measurableSet_singleton g₀) hE0m hStm,
            infinitePi_range_pi, geometricMeasure_dbdStopProb_singleton hABC hC g₀]
          have ih_tail := ih m' (by omega) (w k₀).1 (!b) w'
          rw [hw'0, Measure.dirac_apply, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
            one_mul] at ih_tail
          change halfMeasure A B C S_tail = _ at ih_tail
          rw [ih_tail]
          have hseg1 : (1 - (C : ℝ≥0∞)) ^ g₀ * (∏ j : Fin g₀, dbdStepLaw A B C {d j}) =
              ∏ j : Fin g₀, dbdKernel A B C hABC (w ⟨j.1, by omega⟩) {w ⟨j.1 + 1, by omega⟩} := by
            rw [show (1 - (C : ℝ≥0∞)) ^ g₀ = ∏ _ : Fin g₀, (1 - (C : ℝ≥0∞)) by simp,
              ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [show w ⟨j.1, by omega⟩ = ((w ⟨j.1, by omega⟩).1, b) from
                Prod.ext rfl (hle_b ⟨j.1, by omega⟩ j.2.le),
              show w ⟨j.1 + 1, by omega⟩ = ((w ⟨j.1 + 1, by omega⟩).1, b) from
                Prod.ext rfl (hle_b ⟨j.1 + 1, by omega⟩ j.2)]
            exact one_sub_C_mul_dbdStepLaw hABC (w ⟨j.1, by omega⟩).1 (w ⟨j.1 + 1, by omega⟩).1 b
          have hmid : (C : ℝ≥0∞) = dbdKernel A B C hABC (w k₀) {w k₁} := by
            rw [show w k₀ = ((w k₀).1, b) from Prod.ext rfl hk₀_b,
              show w k₁ = ((w k₀).1, !b) from Prod.ext hx1 hk₁_b]
            cases b <;> simp [dbdKernel_apply_singleton]
          let stepP : ℕ → ℝ≥0∞ := fun i ↦
            if h : i < m then dbdKernel A B C hABC (w ⟨i, by omega⟩) {w ⟨i + 1, by omega⟩} else 1
          have hfull_prod :
              ∏ k : Fin m, dbdKernel A B C hABC (w k.castSucc) {w k.succ} =
                (∏ j : Fin g₀, dbdKernel A B C hABC (w ⟨j.1, by omega⟩) {w ⟨j.1 + 1, by omega⟩}) *
                dbdKernel A B C hABC (w k₀) {w k₁} *
                (∏ s : Fin m', dbdKernel A B C hABC (w' s.castSucc) {w' s.succ}) := by
            have hL : (∏ k : Fin m, dbdKernel A B C hABC (w k.castSucc) {w k.succ}) =
                ∏ i ∈ Finset.range m, stepP i := by
              rw [← Fin.prod_univ_eq_prod_range]
              refine Finset.prod_congr rfl fun k _ ↦ ?_
              simp only [stepP, k.2, ↓reduceDIte]
              rw [show k.castSucc = ⟨k.1, by omega⟩ from Fin.ext rfl,
                show k.succ = ⟨k.1 + 1, by omega⟩ from Fin.ext rfl]
            rw [hL]; conv_lhs => rw [show m = g₀ + 1 + m' by omega]
            rw [Finset.prod_range_add, Finset.prod_range_succ]
            congr 1
            · congr 1
              · rw [← Fin.prod_univ_eq_prod_range]
                exact Finset.prod_congr rfl fun j _ ↦ by simp [stepP, show j.1 < m by omega]
              · simp only [stepP, hg₀_lt, ↓reduceDIte]
                rw [show (⟨g₀, by omega⟩ : Fin (m + 1)) = k₀ from Fin.ext rfl,
                  show (⟨g₀ + 1, by omega⟩ : Fin (m + 1)) = k₁ from Fin.ext hg₀_eq.symm]
            · rw [← Fin.prod_univ_eq_prod_range]
              refine Finset.prod_congr rfl fun s _ ↦ ?_
              simp only [stepP, show g₀ + 1 + s.1 < m by omega, ↓reduceDIte, w']
              congr 1
          rw [hfull_prod, ← hseg1, ← hmid]; ring
        · have hzero_set :
              {p : HalfOmega | ∀ k : Fin (m + 1), halfCyclePath x₀ b p.1 p.2 k = w k} = ∅ := by
            ext ⟨g, e⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hp
            have hg0 := halfCyclePath_flip_time_eq x₀ b w g₀ hg₀_lt hle_b hk₁_ne' g e hp
            have h1 := congrArg Prod.fst (hp k₀)
            have h2 := congrArg Prod.fst (hp k₁)
            rw [halfCyclePath_of_le _ _ _ _ (by simp [k₀, hg0])] at h1
            rw [halfCyclePath_of_gt _ _ _ _ (by omega : g 0 < k₁.1),
              show k₁.1 - (g 0 + 1) = 0 by omega, halfCyclePath_zero, hg0] at h2
            exact hx1 (h2.symm.trans h1)
          rw [hzero_set, measure_empty, eq_comm, Finset.prod_eq_zero (Finset.mem_univ ⟨g₀, hg₀_lt⟩)]
          have hker0 : dbdKernel A B C hABC (w k₀) {w k₁} = 0 := by
            rw [show w k₀ = ((w k₀).1, b) from Prod.ext rfl hk₀_b,
              show w k₁ = ((w k₁).1, !b) from Prod.ext rfl hk₁_b]
            cases b <;> simp [dbdKernel_apply_singleton, hx1]
          rw [show (⟨g₀, hg₀_lt⟩ : Fin m).castSucc = k₀ from Fin.ext rfl,
            show (⟨g₀, hg₀_lt⟩ : Fin m).succ = k₁ from Fin.ext hg₀_eq.symm, hker0]
      · have hnoflip : ∀ k : Fin (m + 1), (w k).2 = b := fun k ↦ by
          by_contra hne; exact hflip ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩
        let d : Fin m → ℤ :=
          fun j ↦ (if b then (1 : ℤ) else -1) * ((w j.succ).1 - (w j.castSucc).1)
        have hset : {p : HalfOmega | ∀ k : Fin (m + 1), halfCyclePath x₀ b p.1 p.2 k = w k} =
            {g : ℕ → ℕ | m ≤ g 0} ×ˢ {e : ℕ → ℕ → ℤ | ∀ j : Fin m, e 0 j.1 = d j} := by
          ext ⟨g, e⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod]
          refine ⟨fun hp ↦ ?_, fun ⟨hmg, hd⟩ k ↦
            (halfCyclePath_segment_iff x₀ b w hw0 m le_rfl (fun k _ ↦ hnoflip k)
              g e hmg).2 hd k (Fin.is_le k)⟩
          have hmg : m ≤ g 0 := by
            by_contra hlt; have hgt : g 0 < m := not_le.1 hlt
            have h1 := congrArg Prod.snd (hp ⟨g 0 + 1, by omega⟩)
            rw [halfCyclePath_of_gt _ _ _ _ (by omega : g 0 < g 0 + 1),
              Nat.sub_self, halfCyclePath_zero] at h1
            have h2 := hnoflip ⟨g 0 + 1, by omega⟩
            cases b <;> simp_all
          exact ⟨hmg, (halfCyclePath_segment_iff x₀ b w hw0 m le_rfl (fun k _ ↦ hnoflip k)
            g e hmg).1 (fun k _ ↦ hp k)⟩
        rw [hset, halfMeasure, Measure.prod_prod]
        have hg_meas : dbdGeomSeqMeasure C {g : ℕ → ℕ | m ≤ g 0} = (1 - (C : ℝ≥0∞)) ^ m := by
          rw [show {g : ℕ → ℕ | m ≤ g 0} = (fun g : ℕ → ℕ ↦ g 0) ⁻¹' Set.Ici m from rfl,
            ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ici,
            dbdGeomSeqMeasure_def, (measurePreserving_eval_infinitePi _ 0).map_eq]
          exact geometricMeasure_dbdStopProb_Ici hABC hC m
        have he_meas : dbdStepMatMeasure A B C {e : ℕ → ℕ → ℤ | ∀ j : Fin m, e 0 j.1 = d j} =
            ∏ j : Fin m, dbdStepLaw A B C {d j} := by
          have hum : MeasurableSet {u : ℕ → ℤ | ∀ j : Fin m, u j.1 = d j} := by
            rw [show {u : ℕ → ℤ | ∀ j : Fin m, u j.1 = d j} =
                ⋂ j : Fin m, (fun u : ℕ → ℤ ↦ u j.1) ⁻¹' {d j} from by ext u; simp]
            exact MeasurableSet.iInter fun j ↦
              (measurableSet_singleton (d j)).preimage (measurable_pi_apply j.1)
          rw [show {e : ℕ → ℕ → ℤ | ∀ j : Fin m, e 0 j.1 = d j} =
              (fun e : ℕ → ℕ → ℤ ↦ e 0) ⁻¹' {u : ℕ → ℤ | ∀ j : Fin m, u j.1 = d j} from rfl,
            ← Measure.map_apply (measurable_pi_apply 0) hum, dbdStepMatMeasure_def,
            (measurePreserving_eval_infinitePi _ 0).map_eq, infinitePi_range_pi]
        rw [hg_meas, he_meas, show (1 - (C : ℝ≥0∞)) ^ m = ∏ _ : Fin m, (1 - (C : ℝ≥0∞)) by simp,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [show w j.castSucc = ((w j.castSucc).1, b) from Prod.ext rfl (hnoflip j.castSucc),
          show w j.succ = ((w j.succ).1, b) from Prod.ext rfl (hnoflip j.succ)]
        exact one_sub_C_mul_dbdStepLaw hABC (w j.castSucc).1 (w j.succ).1 b
    · have hzero : {p : HalfOmega | ∀ k : Fin (m + 1), halfCyclePath x₀ b p.1 p.2 k = w k} = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hp
        have h0 := hp ⟨0, Nat.zero_lt_succ m⟩
        change halfCyclePath x₀ b p.1 p.2 0 = w 0 at h0
        rw [halfCyclePath_zero] at h0; exact hw0 h0.symm
      rw [hzero, measure_empty, Measure.dirac_apply,
        Set.indicator_of_notMem (by simp [Ne.symm hw0]), zero_mul]

private theorem hasLaw_halfCyclePath (A B C : ℝ≥0) (hABC : A + B + C = 1) (hC : 0 < C)
    (x₀ : ℤ) (b : Bool) :
    HasLaw (fun p : HalfOmega ↦ halfCyclePath x₀ b p.1 p.2)
      (markovChainLaw (Measure.dirac (x₀, b)) (dbdKernel A B C hABC))
      (halfMeasure A B C) := by
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (Measure.dirac (x₀, b)) (dbdKernel A B C hABC)
    (X := fun k (p : HalfOmega) ↦ halfCyclePath x₀ b p.1 p.2 k) ?_).2 ?_
  · intro k; exact (measurable_halfCyclePath k x₀ b).aemeasurable
  · intro m w
    have hpm : Measurable (fun (p : HalfOmega) (i : Fin (m + 1)) ↦
        halfCyclePath x₀ b p.1 p.2 i.1) :=
      measurable_pi_iff.2 fun i ↦ measurable_halfCyclePath i.1 x₀ b
    rw [prefixLaw_def, blockLaw_def, Measure.map_apply hpm (measurableSet_singleton w),
      show (fun (p : HalfOmega) (i : Fin (m + 1)) ↦ halfCyclePath x₀ b p.1 p.2 i.1) ⁻¹' {w} =
        {p : HalfOmega | ∀ k : Fin (m + 1), halfCyclePath x₀ b p.1 p.2 k = w k} from by
        ext p; simp [funext_iff],
      halfMeasure_prefix_singleton A B C hABC hC m x₀ b w]

private theorem map_interleaveSeq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map
      (fun p ↦ interleaveSeq p.1 p.2) = Measure.infinitePi fun _ : ℕ ↦ μ := by
  refine Measure.eq_infinitePi _ fun s B hB ↦ ?_
  rw [Measure.map_apply (measurable_interleaveSeq measurable_fst measurable_snd)
    (.pi s.countable_toSet fun i _ ↦ hB i)]
  let s₀ : Finset ℕ := s.filter (· % 2 = 0)
  let s₁ : Finset ℕ := s.filter (fun k ↦ ¬ k % 2 = 0)
  have hpre : (fun p : (ℕ → α) × (ℕ → α) ↦ interleaveSeq p.1 p.2) ⁻¹' ((s : Set ℕ).pi B) =
      ((s₀.image (· / 2) : Set ℕ).pi (fun j ↦ B (2 * j))) ×ˢ
      ((s₁.image (· / 2) : Set ℕ).pi (fun j ↦ B (2 * j + 1))) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_image]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rintro j ⟨k, hk, hkj⟩
        simp only [s₀, Finset.mem_filter] at hk
        have h2 : 2 * j = k := by omega
        rw [h2, ← interleaveSeq_two_mul u v j, h2]
        exact h k hk.1
      · rintro j ⟨k, hk, hkj⟩
        simp only [s₁, Finset.mem_filter] at hk
        have h2 : 2 * j + 1 = k := by omega
        rw [h2, ← interleaveSeq_two_mul_add_one u v j, h2]
        exact h k hk.1
    · rintro ⟨h0, h1⟩ k hk
      by_cases hk2 : k % 2 = 0
      · have hku := h0 (k / 2) ⟨k, Finset.mem_filter.2 ⟨hk, hk2⟩, rfl⟩
        have h2 : 2 * (k / 2) = k := by omega
        rw [← h2, interleaveSeq_two_mul]
        exact hku
      · have hkv := h1 (k / 2) ⟨k, Finset.mem_filter.2 ⟨hk, hk2⟩, rfl⟩
        have h2 : 2 * (k / 2) + 1 = k := by omega
        rw [← h2, interleaveSeq_two_mul_add_one]
        exact hkv
  have hB0 : ∀ j ∈ s₀.image (· / 2), MeasurableSet (B (2 * j)) := by
    intro j hj
    rcases Finset.mem_image.1 hj with ⟨k, hk, hkj⟩
    simp only [s₀, Finset.mem_filter] at hk
    have h2 : 2 * j = k := by omega
    rw [h2]; exact hB k
  have hB1 : ∀ j ∈ s₁.image (· / 2), MeasurableSet (B (2 * j + 1)) := by
    intro j hj
    rcases Finset.mem_image.1 hj with ⟨k, hk, hkj⟩
    simp only [s₁, Finset.mem_filter] at hk
    have h2 : 2 * j + 1 = k := by omega
    rw [h2]; exact hB k
  have hinj0 : Set.InjOn (· / 2) s₀ := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    omega
  have hinj1 : Set.InjOn (· / 2) s₁ := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    omega
  have hP0 : (∏ j ∈ s₀.image (· / 2), μ (B (2 * j))) = ∏ k ∈ s₀, μ (B k) := by
    rw [Finset.prod_image hinj0]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [show 2 * (k / 2) = k by omega]
  have hP1 : (∏ j ∈ s₁.image (· / 2), μ (B (2 * j + 1))) = ∏ k ∈ s₁, μ (B k) := by
    rw [Finset.prod_image hinj1]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [show 2 * (k / 2) + 1 = k by omega]
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ hB0, Measure.infinitePi_pi _ hB1,
    hP0, hP1]
  simpa only [s₀, s₁] using
    Finset.prod_filter_mul_prod_filter_not s (fun k ↦ k % 2 = 0) (fun k ↦ μ (B k))

private theorem map_prod4_interleave {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ₁ : Measure α) (μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {f : α × α → γ} {g : β × β → δ}
    (hf : Measurable f) (hg : Measurable g) :
    (μ₁.prod (μ₁.prod (μ₂.prod μ₂))).map (fun q ↦ (f (q.1, q.2.1), g (q.2.2.1, q.2.2.2))) =
      ((μ₁.prod μ₁).map f).prod ((μ₂.prod μ₂).map g) := by
  symm; refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hΦ : Measurable (fun q : α × α × β × β ↦ (f (q.1, q.2.1), g (q.2.2.1, q.2.2.2))) :=
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hg.comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  rw [Measure.map_apply hΦ (hs.prod ht), Measure.map_apply hf hs, Measure.map_apply hg ht]
  have hfn : ∀ q : α × α × β × β,
      ((fun q ↦ (f (q.1, q.2.1), g (q.2.2.1, q.2.2.2))) ⁻¹' (s ×ˢ t)).indicator
        (1 : α × α × β × β → ℝ≥0∞) q =
      s.indicator 1 (f (q.1, q.2.1)) * t.indicator 1 (g (q.2.2.1, q.2.2.2)) :=
    fun ⟨a₁, a₂, b₁, b₂⟩ ↦ by
      by_cases h1 : f (a₁, a₂) ∈ s <;> by_cases h2 : g (b₁, b₂) ∈ t <;> simp [h1, h2]
  have hms : Measurable (fun p : α × α ↦ s.indicator (1 : γ → ℝ≥0∞) (f p)) :=
    (measurable_indicator_const_iff 1).2 hs |>.comp hf
  have hmt : Measurable (fun p : β × β ↦ t.indicator (1 : δ → ℝ≥0∞) (g p)) :=
    (measurable_indicator_const_iff 1).2 ht |>.comp hg
  rw [← lintegral_indicator_one ((hs.prod ht).preimage hΦ), lintegral_congr hfn,
    lintegral_prod _ (by fun_prop)]
  have hin : ∀ a₁ : α,
      ∫⁻ r : α × (β × β), s.indicator 1 (f (a₁, r.1)) * t.indicator 1 (g (r.2.1, r.2.2))
        ∂(μ₁.prod (μ₂.prod μ₂)) =
      (∫⁻ a₂ : α, s.indicator 1 (f (a₁, a₂)) ∂μ₁) * (μ₂.prod μ₂) (g ⁻¹' t) := fun a₁ ↦ by
    have hind : (fun y : β × β ↦ t.indicator (1 : δ → ℝ≥0∞) (g y)) = (g ⁻¹' t).indicator 1 := rfl
    calc ∫⁻ r : α × (β × β), s.indicator 1 (f (a₁, r.1)) * t.indicator 1 (g (r.2.1, r.2.2))
          ∂(μ₁.prod (μ₂.prod μ₂))
        = ∫⁻ x : α, ∫⁻ y : β × β, s.indicator 1 (f (a₁, x)) * t.indicator 1 (g y)
            ∂(μ₂.prod μ₂) ∂μ₁ := lintegral_prod _ (by fun_prop)
      _ = ∫⁻ x : α, s.indicator 1 (f (a₁, x)) * ∫⁻ y : β × β, t.indicator 1 (g y)
            ∂(μ₂.prod μ₂) ∂μ₁ := lintegral_congr fun x ↦ lintegral_const_mul _ hmt
      _ = (∫⁻ x : α, s.indicator 1 (f (a₁, x)) ∂μ₁) *
            ∫⁻ y : β × β, t.indicator 1 (g y) ∂(μ₂.prod μ₂) :=
          lintegral_mul_const _ (hms.comp measurable_prodMk_left)
      _ = _ := by rw [hind, lintegral_indicator_one (ht.preimage hg)]
  simp_rw [hin]
  have hmeas_l : Measurable (fun a₁ : α ↦ ∫⁻ a₂ : α, s.indicator 1 (f (a₁, a₂)) ∂μ₁) :=
    hms.lintegral_prod_right'
  have hind_f : (fun z : α × α ↦ s.indicator (1 : γ → ℝ≥0∞) (f z)) = (f ⁻¹' s).indicator 1 := rfl
  calc ∫⁻ a₁ : α, (∫⁻ a₂ : α, s.indicator 1 (f (a₁, a₂)) ∂μ₁) * (μ₂.prod μ₂) (g ⁻¹' t) ∂μ₁
      = (∫⁻ a₁ : α, ∫⁻ a₂ : α, s.indicator 1 (f (a₁, a₂)) ∂μ₁ ∂μ₁) *
          (μ₂.prod μ₂) (g ⁻¹' t) := lintegral_mul_const _ hmeas_l
    _ = _ := by
        rw [← lintegral_prod _ hms.aemeasurable, hind_f, lintegral_indicator_one (hs.preimage hf)]

/-- **Path-law equality for the regenerative double-birth-death construction.** -/
theorem hasLaw_dbdRegenPath (ν₀ : Measure ℤ)
    (A B C : ℝ≥0) (hABC : A + B + C = 1) (hC : 0 < C) :
    HasLaw
      (fun (ω : DbdRegenOmega) (t : ℕ) ↦
        dbdRegenPath dbdRegenX₀ (fun n ω ↦ dbdRegenG ω n) (fun n ω ↦ dbdRegenH ω n)
          (fun n i ω ↦ dbdRegenE ω n i) (fun n i ω ↦ dbdRegenF ω n i) t ω)
      (markovChainLaw (ν₀.prod (Measure.dirac true)) (dbdKernel A B C hABC))
      (dbdRegenMeasure ν₀ A B C) := by
  let Φ : DbdRegenOmega → ℕ → ℤ × Bool := fun ω t ↦
    dbdRegenPath dbdRegenX₀ (fun n ω ↦ dbdRegenG ω n) (fun n ω ↦ dbdRegenH ω n)
      (fun n i ω ↦ dbdRegenE ω n i) (fun n i ω ↦ dbdRegenF ω n i) t ω
  have hΦ_eq : Φ = fun ω t ↦
      halfCyclePath ω.1 true (interleaveSeq ω.2.1 ω.2.2.1)
        (interleaveSeq ω.2.2.2.1 ω.2.2.2.2) t := by
    funext ω t
    exact dbdRegenPath_def dbdRegenX₀ (fun n ω ↦ dbdRegenG ω n) (fun n ω ↦ dbdRegenH ω n)
      (fun n i ω ↦ dbdRegenE ω n i) (fun n i ω ↦ dbdRegenF ω n i) t ω
  have hΦ : Measurable Φ := by
    rw [hΦ_eq]
    refine measurable_pi_iff.2 fun t ↦ ?_
    let ψ : DbdRegenOmega → ℤ × HalfOmega := fun ω ↦
      (ω.1, interleaveSeq ω.2.1 ω.2.2.1, interleaveSeq ω.2.2.2.1 ω.2.2.2.2)
    have hψ : Measurable ψ := measurable_fst.prodMk (Measurable.prodMk
      (measurable_interleaveSeq (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      (measurable_interleaveSeq
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    have hm_left : Measurable (fun p : ℤ × HalfOmega ↦ halfCyclePath p.1 true p.2.1 p.2.2 t) := by
      rw [measurable_iff_comap_le]; rintro _ ⟨s, _, rfl⟩
      have hpre_eq : (fun p : ℤ × HalfOmega ↦ halfCyclePath p.1 true p.2.1 p.2.2 t) ⁻¹' s =
          ⋃ y ∈ s, (fun p : ℤ × HalfOmega ↦ halfCyclePath p.1 true p.2.1 p.2.2 t) ⁻¹' {y} := by
        ext p; simp
      rw [hpre_eq]
      refine MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ ?_
      rw [show (fun p : ℤ × HalfOmega ↦ halfCyclePath p.1 true p.2.1 p.2.2 t) ⁻¹' {y} =
          ⋃ x : ℤ, ({x} : Set ℤ) ×ˢ
            ((fun q : HalfOmega ↦ halfCyclePath x true q.1 q.2 t) ⁻¹' {y}) from by
        ext ⟨x, q⟩; simp [eq_comm]]
      exact MeasurableSet.iUnion fun x ↦
        (measurableSet_singleton x).prod ((measurableSet_singleton y).preimage
          (measurable_halfCyclePath t x true))
    exact hm_left.comp hψ
  refine ⟨hΦ.aemeasurable, ?_⟩
  let splitQ : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ) → HalfOmega :=
    fun q ↦ (interleaveSeq q.1 q.2.1, interleaveSeq q.2.2.1 q.2.2.2)
  have hsplitQ_meas : Measurable splitQ :=
    (measurable_interleaveSeq measurable_fst (measurable_fst.comp measurable_snd)).prodMk
      (measurable_interleaveSeq (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hsplitQ : ((dbdGeomSeqMeasure C).prod ((dbdGeomSeqMeasure C).prod
      ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C)))).map splitQ =
      halfMeasure A B C := by
    rw [map_prod4_interleave (dbdGeomSeqMeasure C) (dbdStepMatMeasure A B C)
      (measurable_interleaveSeq measurable_fst measurable_snd)
      (measurable_interleaveSeq measurable_fst measurable_snd)]
    rw [dbdGeomSeqMeasure_def, dbdStepMatMeasure_def, halfMeasure, dbdGeomSeqMeasure_def,
      dbdStepMatMeasure_def, map_interleaveSeq, map_interleaveSeq]
  have hQ₀ : ∀ x₀ : ℤ,
      ((dbdGeomSeqMeasure C).prod ((dbdGeomSeqMeasure C).prod
        ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C)))).map
        (fun q ↦ halfCyclePath x₀ true
          (interleaveSeq q.1 q.2.1) (interleaveSeq q.2.2.1 q.2.2.2)) =
      markovChainLaw (Measure.dirac (x₀, true)) (dbdKernel A B C hABC) := fun x₀ ↦ by
    have hcomp : (fun q ↦ halfCyclePath x₀ true
        (interleaveSeq q.1 q.2.1) (interleaveSeq q.2.2.1 q.2.2.2)) =
        (fun p : HalfOmega ↦ halfCyclePath x₀ true p.1 p.2) ∘ splitQ := rfl
    rw [hcomp, ← Measure.map_map (by
      refine measurable_pi_iff.2 fun t ↦ measurable_halfCyclePath t x₀ true) hsplitQ_meas,
      hsplitQ, (hasLaw_halfCyclePath A B C hABC hC x₀ true).map_eq]
  ext S hS
  rw [Measure.map_apply hΦ hS, dbdRegenMeasure_def, Measure.prod_apply (hS.preimage hΦ)]
  have hL : ∀ x₀ : ℤ,
      ((dbdGeomSeqMeasure C).prod ((dbdGeomSeqMeasure C).prod
        ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C))))
        (Prod.mk x₀ ⁻¹' (Φ ⁻¹' S)) =
      markovChainLaw (Measure.dirac (x₀, true)) (dbdKernel A B C hABC) S := fun x₀ ↦ by
    have hpre : Prod.mk x₀ ⁻¹' (Φ ⁻¹' S) =
        (fun q ↦ halfCyclePath x₀ true
          (interleaveSeq q.1 q.2.1) (interleaveSeq q.2.2.1 q.2.2.2)) ⁻¹' S := by
      rw [hΦ_eq]; rfl
    rw [hpre, ← Measure.map_apply (by
      refine measurable_pi_iff.2 fun t ↦
        (measurable_halfCyclePath t x₀ true).comp hsplitQ_meas) hS, hQ₀ x₀]
  simp_rw [hL]
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hS (Kernel.aemeasurable _),
    lintegral_prod _ (Kernel.measurable_coe _ hS).aemeasurable]
  refine lintegral_congr fun x₀ ↦ ?_
  rw [lintegral_dirac]
  simp [Kernel.markovChainKernel_apply]

/-- Pushforward invariance statement for `hasLaw_dbdRegenPath`. -/
theorem markovChainLaw_dbdRegenPath_eq (ν₀ : Measure ℤ)
    (A B C : ℝ≥0) (hABC : A + B + C = 1) (hC : 0 < C) :
    (dbdRegenMeasure ν₀ A B C).map (fun (ω : DbdRegenOmega) (t : ℕ) ↦
        dbdRegenPath dbdRegenX₀ (fun n ω ↦ dbdRegenG ω n) (fun n ω ↦ dbdRegenH ω n)
          (fun n i ω ↦ dbdRegenE ω n i) (fun n i ω ↦ dbdRegenF ω n i) t ω) =
      markovChainLaw (ν₀.prod (Measure.dirac true)) (dbdKernel A B C hABC) :=
  (hasLaw_dbdRegenPath ν₀ A B C hABC hC).map_eq

/-- **Lemma 8 (`\label{difflemma}`)** of Roberts and Rosenthal (`arXiv:2501.16506`):
for any initial horizontal law `ν₀` on `ℤ` and transition parameters `A + B + C = 1` with `0 < C`,
there exists a probability space `(Ω, P)` carrying a double-birth-death Markov chain `(X, Y)`
started from `ν₀.prod (Measure.dirac true)` together with i.i.d. geometric excursion waiting times
`G_n, H_n ~ Geom(C)` and conditional `±1` step increments `E_{n,i}, F_{n,i} ~ μ` such that for
`T_0 = 0` and `T_{n+1} = T_n + G_n + H_n + 2`, every cycle displacement satisfies
`X_{T_{n+1}} - X_{T_n} = ∑ i < G_n, E_{n,i} - ∑ i < H_n, F_{n,i}`. -/
theorem exists_regen_coupling_markovChainLaw (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) (hABC : A + B + C = 1) (hC : 0 < C) :
    ∃ (G H : ℕ → DbdRegenOmega → ℕ) (E F : ℕ → ℕ → DbdRegenOmega → ℤ)
      (X : ℕ → DbdRegenOmega → ℤ) (Y : ℕ → DbdRegenOmega → Bool),
      HasLaw (fun ω t ↦ (X t ω, Y t ω))
        (markovChainLaw (ν₀.prod (Measure.dirac true)) (dbdKernel A B C hABC))
        (dbdRegenMeasure ν₀ A B C) ∧
      iIndepFun (fun n ω ↦ (G n ω, H n ω, fun i ↦ E n i ω, fun i ↦ F n i ω))
        (dbdRegenMeasure ν₀ A B C) ∧
      iIndepFun G (dbdRegenMeasure ν₀ A B C) ∧
      iIndepFun H (dbdRegenMeasure ν₀ A B C) ∧
      (∀ n, HasLaw (G n) (geometricMeasure (dbdStopProb C)) (dbdRegenMeasure ν₀ A B C)) ∧
      (∀ n, HasLaw (H n) (geometricMeasure (dbdStopProb C)) (dbdRegenMeasure ν₀ A B C)) ∧
      (∀ n, HasLaw (fun ω i ↦ E n i ω) (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)
        (dbdRegenMeasure ν₀ A B C)) ∧
      (∀ n, HasLaw (fun ω i ↦ F n i ω) (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)
        (dbdRegenMeasure ν₀ A B C)) ∧
      (∀ n ω,
        X (dbdRegenCycleStop G H (n + 1) ω) ω - X (dbdRegenCycleStop G H n ω) ω =
          (∑ i ∈ Finset.range (G n ω), E n i ω) - (∑ i ∈ Finset.range (H n ω), F n i ω)) := by
  refine ⟨fun n ω ↦ dbdRegenG ω n, fun n ω ↦ dbdRegenH ω n, fun n i ω ↦ dbdRegenE ω n i,
    fun n i ω ↦ dbdRegenF ω n i,
    fun t ω ↦ (dbdRegenPath dbdRegenX₀ (fun n ω ↦ dbdRegenG ω n) (fun n ω ↦ dbdRegenH ω n)
      (fun n i ω ↦ dbdRegenE ω n i) (fun n i ω ↦ dbdRegenF ω n i) t ω).1,
    fun t ω ↦ (dbdRegenPath dbdRegenX₀ (fun n ω ↦ dbdRegenG ω n) (fun n ω ↦ dbdRegenH ω n)
      (fun n i ω ↦ dbdRegenE ω n i) (fun n i ω ↦ dbdRegenF ω n i) t ω).2,
    ?_, ?_, iIndepFun_dbdRegenG ν₀ A B C, iIndepFun_dbdRegenH ν₀ A B C,
    hasLaw_dbdRegenG ν₀ A B C, hasLaw_dbdRegenH ν₀ A B C,
    hasLaw_dbdRegenE ν₀ A B C, hasLaw_dbdRegenF ν₀ A B C, ?_⟩
  · simpa using hasLaw_dbdRegenPath ν₀ A B C hABC hC
  · simpa only [funext fun n ↦ funext fun ω ↦ dbdRegenCycle_def n ω] using
      iIndepFun_dbdRegenCycle ν₀ A B C
  · intro n ω
    exact dbdRegenPath_cycle_diff dbdRegenX₀ (fun n ω ↦ dbdRegenG ω n)
      (fun n ω ↦ dbdRegenH ω n) (fun n i ω ↦ dbdRegenE ω n i) (fun n i ω ↦ dbdRegenF ω n i) n ω

end Papers.arxiv_2501_16506

end
