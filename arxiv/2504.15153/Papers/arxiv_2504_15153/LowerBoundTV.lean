module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinki Pradhan, Sampriti Roy, "Distribution
   Testing Meets Sum Estimation", arXiv:2504.15153, https://arxiv.org/abs/2504.15153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2504_15153.LowerBoundSetup

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subsection 3.2: Binary Transcript Total Variation Bound ([ACK15], Theorem 7)

Core total variation distance bound for Theorem 7 (`main.tex:313-316`): at any unblocked scale
`k ∉ badScales A`, the real binary-universe transcript distribution under `Bern(p)^n` (for any
`p ∈ [8^k / n, 8^(k+1) / n]`) lies within total variation distance `1 / 10` of the scale-`k`
ideal uniform transcript distribution (which is independent of `p`).
-/

public section

namespace Papers.arxiv_2504_15153

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Real vs. Ideal Binary Transcript Total Variation Distance -/

/-- Binary-universe conditional oracle step returning `Option (Fin n)` (eliminating the constant
weight `1` so the transcript space `Fin q → Option (Fin n)` is finite). -/
public noncomputable def binOracleStep {n : ℕ} (b : Fin n → Bool) (S : Finset (Fin n)) :
    PMF (Option (Fin n)) := by
  classical
  exact if hS : (S.filter fun i => b i = true).Nonempty then
    (uniformSubsetPMF (S.filter fun i => b i = true) hS).map some
  else
    PMF.pure none

/-- On binary universes, `condOracleStep (boolWeight b)` lifts `binOracleStep b` by attaching
constant weight `1`. -/
public lemma condOracleStep_boolWeight_eq_map {n : ℕ} (b : Fin n → Bool) (S : Finset (Fin n)) :
    condOracleStep (boolWeight b) (boolWeight_nonneg b) S =
      (binOracleStep b S).map (fun o => o.map fun i => (i, (1 : ℝ))) := by
  classical
  have hiff : 0 < subsetWeight (boolWeight b) S ↔ (S.filter fun i => b i = true).Nonempty := by
    rw [subsetWeight_boolWeight, boolCount_eq_card]
    simp [Finset.card_pos]
  by_cases hne : (S.filter fun i => b i = true).Nonempty
  · have hpos : 0 < subsetWeight (boolWeight b) S := hiff.mpr hne
    rw [condOracleStep_of_pos _ hpos]
    unfold binOracleStep
    simp only [hne, ↓reduceDIte, PMF.map_comp]
    have hcond_eq :
        condWeightPMF (boolWeight b) S (fun i _ => boolWeight_nonneg b i) hpos =
        uniformSubsetPMF (S.filter fun i => b i = true) hne := by
      ext i
      have h1 :
          (condWeightPMF (boolWeight b) S (fun i _ => boolWeight_nonneg b i) hpos i).toReal =
          (uniformSubsetPMF (S.filter fun i => b i = true) hne i).toReal := by
        rw [condWeightPMF_apply_toReal, uniformSubsetPMF_apply_toReal, subsetWeight_boolWeight,
          boolCount_eq_card]
        by_cases hi : i ∈ S
        · by_cases hbi : b i = true
          · simp [hi, hbi, boolWeight_apply]
          · simp [hi, hbi, boolWeight_apply]
        · simp [hi]
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h1
    rw [hcond_eq]
    refine map_congr_on_support _ _ _ fun i hi => ?_
    have hmem := (mem_support_uniformOfFinset_iff hne i).mp hi
    have hbi : b i = true := (Finset.mem_filter.mp hmem).2
    simp [boolWeight_apply, hbi]
  · have hnot : ¬ 0 < subsetWeight (boolWeight b) S := by rwa [hiff]
    rw [condOracleStep_of_not_pos _ hnot]
    unfold binOracleStep
    simp [hne]

/-- Real binary transcript distribution under `b ~ bernVecPMF n p`. -/
public noncomputable def realBinTranscriptPMF {n q : ℕ} (A : NonAdaptiveCondAlg n q)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin q → Option (Fin n)) :=
  (bernVecPMF n p hp0 hp1).bind fun b => piFin fun r => binOracleStep b (A.queries r)

/-- Semantic bind formula for `realBinTranscriptPMF`. -/
public lemma realBinTranscriptPMF_eq {n q : ℕ} (A : NonAdaptiveCondAlg n q)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    realBinTranscriptPMF A p hp0 hp1 =
      (bernVecPMF n p hp0 hp1).bind fun b => piFin fun r => binOracleStep b (A.queries r) := by
  rfl

/-- Ideal scale-`k` binary transcript distribution (independent of `p`!): draws uniformly from
`A.queries r` when `queryScale < k`, and outputs `none` otherwise. -/
public noncomputable def idealBinTranscriptPMF {n q : ℕ} (A : NonAdaptiveCondAlg n q) (k : ℕ) :
    PMF (Fin q → Option (Fin n)) :=
  piFin fun r =>
    if queryScale n (A.queries r) (A.queries_nonempty r) < k then
      (uniformSubsetPMF (A.queries r) (A.queries_nonempty r)).map some
    else
      PMF.pure none

/-- Elementary product lower bound: `1 - ∑ x ∈ s, a x ≤ ∏ x ∈ s, 1 / (1 + a x)` for `a x ≥ 0`. -/
private lemma one_sub_sum_le_prod_inv_one_add {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    1 - ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 : ℝ) / (1 + a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hih := ih fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have hinv : 1 - a x ≤ 1 / (1 + a x) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hprod_nn : 0 ≤ ∏ y ∈ s, (1 : ℝ) / (1 + a y) :=
      Finset.prod_nonneg fun y hy => by have := ha y (Finset.mem_insert_of_mem hy); positivity
    have hsum_nn : 0 ≤ ∑ y ∈ s, a y :=
      Finset.sum_nonneg fun y hy => ha y (Finset.mem_insert_of_mem hy)
    by_cases h1 : 1 - ∑ y ∈ s, a y ≤ 0
    · have : 1 - (a x + ∑ y ∈ s, a y) ≤ 0 := by linarith
      have : 0 ≤ (1 / (1 + a x)) * ∏ y ∈ s, (1 : ℝ) / (1 + a y) :=
        mul_nonneg (by positivity) hprod_nn
      linarith
    · push Not at h1
      by_cases h2 : 1 - a x ≤ 0
      · have : 1 - (a x + ∑ y ∈ s, a y) ≤ 0 := by linarith
        have : 0 ≤ (1 / (1 + a x)) * ∏ y ∈ s, (1 : ℝ) / (1 + a y) :=
          mul_nonneg (by positivity) hprod_nn
        linarith
      · push Not at h2
        have hmul : (1 - a x) * (1 - ∑ y ∈ s, a y) ≤
            (1 / (1 + a x)) * ∏ y ∈ s, (1 : ℝ) / (1 + a y) :=
          mul_le_mul hinv hih h1.le (by positivity)
        nlinarith

private noncomputable def tvQbig {n q : ℕ} (A : NonAdaptiveCondAlg n q) (k : ℕ) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun r => queryScale n (A.queries r) (A.queries_nonempty r) < k

private noncomputable def tvQsmall {n q : ℕ} (A : NonAdaptiveCondAlg n q) (k : ℕ) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun r => k < queryScale n (A.queries r) (A.queries_nonempty r)

private noncomputable def tvActiveSet {n q : ℕ} (A : NonAdaptiveCondAlg n q) (k : ℕ)
    (τ : Fin q → Option (Fin n)) : Finset (Fin n) := by
  classical
  exact (tvQbig A k).biUnion fun r => match τ r with | some a => {a} | none => ∅

private noncomputable def tvOverlapScore {n q : ℕ} (A : NonAdaptiveCondAlg n q) (k : ℕ) (p : ℝ)
    (τ : Fin q → Option (Fin n)) : ℝ :=
  ∑ r ∈ tvQbig A k,
    (((A.queries r ∩ tvActiveSet A k τ).card : ℝ) / (p * ((A.queries r).card : ℝ)))

private def tvGoodT {n q : ℕ} (A : NonAdaptiveCondAlg n q) (k : ℕ) (p : ℝ) :
    Set (Fin q → Option (Fin n)) :=
  {τ | τ ∈ (idealBinTranscriptPMF A k).support ∧
    (∀ r₁ ∈ tvQbig A k, ∀ r₂ ∈ tvQbig A k, r₁ ≠ r₂ → τ r₁ ≠ τ r₂) ∧
    (∀ r ∈ tvQsmall A k, Disjoint (A.queries r) (tvActiveSet A k τ)) ∧
    tvOverlapScore A k p τ ≤ 1 / 50}

private lemma tv_bad_coll_le {n q : ℕ} (A : NonAdaptiveCondAlg n q) (k : ℕ)
    {p : ℝ} (hp1 : p ≤ 1)
    (hsum_ubig :
      ∑ r ∈ tvQbig A k, (1 : ℝ) / (2 : ℝ) ^ (k - queryScale n (A.queries r) (A.queries_nonempty r) -
        1) ≤
        1 / 4096)
    (hμ_big_lb : ∀ r ∈ tvQbig A k,
      ((2 : ℝ) ^ (k - queryScale n (A.queries r) (A.queries_nonempty r) - 1)) ^ 3 ≤
        p * ((A.queries r).card : ℝ)) :
    ((idealBinTranscriptPMF A k).toOuterMeasure
      {τ | ∃ r₁ ∈ tvQbig A k, ∃ r₂ ∈ tvQbig A k, r₁ ≠ r₂ ∧ τ r₁ = τ r₂}).toReal ≤ 1 / 4096 := by
  classical
  let sc : Fin q → ℕ := fun r => queryScale n (A.queries r) (A.queries_nonempty r)
  let Qbig : Finset (Fin q) := tvQbig A k
  let uBig : Fin q → ℝ := fun r => (2 : ℝ) ^ (k - sc r - 1)
  change ((idealBinTranscriptPMF A k).toOuterMeasure
    {τ | ∃ r₁ ∈ Qbig, ∃ r₂ ∈ Qbig, r₁ ≠ r₂ ∧ τ r₁ = τ r₂}).toReal ≤ 1 / 4096
  let pairBad : Fin q × Fin q → Set (Fin q → Option (Fin n)) := fun pr =>
    if pr.1 ∈ Qbig ∧ pr.2 ∈ Qbig ∧ pr.1 ≠ pr.2 then {τ | τ pr.1 = τ pr.2} else ∅
  have hsub :
      {τ : Fin q → Option (Fin n) | ∃ r₁ ∈ Qbig, ∃ r₂ ∈ Qbig, r₁ ≠ r₂ ∧ τ r₁ = τ r₂} ⊆
        ⋃ pr ∈ (Finset.univ : Finset (Fin q × Fin q)), pairBad pr := by
    intro τ hτ
    rcases hτ with ⟨r₁, hr₁, r₂, hr₂, hne, heq⟩
    refine Set.mem_biUnion (Finset.mem_univ (r₁, r₂)) ?_
    simp [pairBad, hr₁, hr₂, hne, heq]
  have hpair_prob : ∀ pr : Fin q × Fin q,
      ((idealBinTranscriptPMF A k).toOuterMeasure (pairBad pr)).toReal ≤
        if pr.1 ∈ Qbig ∧ pr.2 ∈ Qbig then (1 / uBig pr.1) * (1 / uBig pr.2) else 0 := by
    intro ⟨r₁, r₂⟩
    by_cases hcond : r₁ ∈ Qbig ∧ r₂ ∈ Qbig ∧ r₁ ≠ r₂
    · rcases hcond with ⟨hr₁, hr₂, hne⟩
      have hpair_eq : pairBad (r₁, r₂) = {τ | τ r₁ = τ r₂} := by
        dsimp only [pairBad]
        split_ifs with h
        · rfl
        · exact absurd ⟨hr₁, hr₂, hne⟩ h
      rw [hpair_eq]
      simp only [hr₁, hr₂, and_self, ↓reduceIte]
      have hlt₁ : sc r₁ < k := by simpa [Qbig, tvQbig] using hr₁
      have hlt₂ : sc r₂ < k := by simpa [Qbig, tvQbig] using hr₂
      -- Compute exact collision probability `|(S₁ ∩ S₂)| / (|S₁| * |S₂|)`.
      have hcoll_eq :
          ((idealBinTranscriptPMF A k).toOuterMeasure {τ | τ r₁ = τ r₂}).toReal ≤
            1 / max ((A.queries r₁).card : ℝ) ((A.queries r₂).card : ℝ) := by
        -- Express via `∑ a ∈ S₁, Pr[τ r₁ = some a ∧ τ r₂ = some a]`.
        have hpi_eq : idealBinTranscriptPMF A k =
            pi (fun r : Fin q =>
              if sc r < k then (uniformSubsetPMF (A.queries r) (A.queries_nonempty r)).map some
              else PMF.pure none) := by
          ext τ; rw [idealBinTranscriptPMF, piFin_apply, pi_apply]
        have hsingle : ∀ a : Fin n,
            ((idealBinTranscriptPMF A k).toOuterMeasure {τ | τ r₁ = some a ∧
              τ r₂ = some a}).toReal =
              (if a ∈ A.queries r₁ then (1 : ℝ) / (A.queries r₁).card else 0) *
              (if a ∈ A.queries r₂ then (1 : ℝ) / (A.queries r₂).card else 0) := by
          intro a
          rw [hpi_eq, toOuterMeasure_pi_pair _ hne]
          simp only [hlt₁, hlt₂, ↓reduceIte, map_some_apply]
          rw [uniformSubsetPMF_apply_toReal, uniformSubsetPMF_apply_toReal]
        have hsub_u :
            {τ : Fin q → Option (Fin n) | τ r₁ = τ r₂} ∩ (idealBinTranscriptPMF A k).support ⊆
              ⋃ a ∈ A.queries r₁, {τ | τ r₁ = some a ∧ τ r₂ = some a} := by
          intro τ ⟨heq, hsupp⟩
          rw [idealBinTranscriptPMF, mem_support_piFin_iff] at hsupp
          have h1 := hsupp r₁
          simp only [sc] at hlt₁
          simp only [hlt₁, ↓reduceIte, PMF.mem_support_map_iff] at h1
          rcases h1 with ⟨a, ha, haeq⟩
          have haS : a ∈ A.queries r₁ :=
            (mem_support_uniformOfFinset_iff (A.queries_nonempty r₁) a).mp ha
          exact Set.mem_biUnion haS ⟨haeq.symm, heq.symm.trans haeq.symm⟩
        have hmeas_supp :
            (idealBinTranscriptPMF A k).toOuterMeasure {τ | τ r₁ = τ r₂} =
              (idealBinTranscriptPMF A k).toOuterMeasure
                ({τ | τ r₁ = τ r₂} ∩ (idealBinTranscriptPMF A k).support) := by
          rw [toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator]
          refine tsum_congr fun τ => ?_
          by_cases hsupp : τ ∈ (idealBinTranscriptPMF A k).support
          · by_cases hmem : τ r₁ = τ r₂
            · simp [hsupp, hmem]
            · simp [hmem]
          · have h0 : idealBinTranscriptPMF A k τ = 0 := by
              rwa [PMF.mem_support_iff, not_not] at hsupp
            simp [h0]
        have hle_sum :
            ((idealBinTranscriptPMF A k).toOuterMeasure {τ | τ r₁ = τ r₂}).toReal ≤
              ∑ a ∈ A.queries r₁,
                ((idealBinTranscriptPMF A k).toOuterMeasure {τ | τ r₁ = some a ∧
                  τ r₂ = some a}).toReal := by
          rw [hmeas_supp]
          have henn :
              (idealBinTranscriptPMF A k).toOuterMeasure
                ({τ | τ r₁ = τ r₂} ∩ (idealBinTranscriptPMF A k).support) ≤
              ∑ a ∈ A.queries r₁,
                (idealBinTranscriptPMF A k).toOuterMeasure {τ | τ r₁ = some a ∧ τ r₂ = some a} :=
            le_trans ((idealBinTranscriptPMF A k).toOuterMeasure.mono hsub_u)
              (toOuterMeasure_biUnion_finset_le _ _ _)
          have hne_top : ∀ a ∈ A.queries r₁,
              (idealBinTranscriptPMF A k).toOuterMeasure {τ | τ r₁ = some a ∧
                τ r₂ = some a} ≠ ⊤ :=
            fun _ _ => toOuterMeasure_ne_top _ _
          rw [← ENNReal.toReal_sum hne_top]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne_top) henn
        have hcard1_pos : (0 : ℝ) < ((A.queries r₁).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (A.queries_nonempty r₁)
        have hcard2_pos : (0 : ℝ) < ((A.queries r₂).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (A.queries_nonempty r₂)
        have hsum_val :
            ∑ a ∈ A.queries r₁,
              ((idealBinTranscriptPMF A k).toOuterMeasure {τ | τ r₁ = some a ∧
                τ r₂ = some a}).toReal =
            ((A.queries r₁ ∩ A.queries r₂).card : ℝ) /
              (((A.queries r₁).card : ℝ) * ((A.queries r₂).card : ℝ)) := by
          simp_rw [hsingle]
          have h1 :
              ∑ a ∈ A.queries r₁,
                (if a ∈ A.queries r₁ then (1 : ℝ) / (A.queries r₁).card else 0) *
                  (if a ∈ A.queries r₂ then (1 : ℝ) / (A.queries r₂).card else 0) =
              ∑ a ∈ A.queries r₁ ∩ A.queries r₂,
                ((1 : ℝ) / (A.queries r₁).card) * ((1 : ℝ) / (A.queries r₂).card) := by
            rw [← Finset.sum_ite_mem]
            refine Finset.sum_congr rfl fun a ha => ?_
            by_cases ha2 : a ∈ A.queries r₂ <;> simp [ha, ha2]
          rw [h1, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hsum_val] at hle_sum
        refine le_trans hle_sum ?_
        have hle1 : ((A.queries r₁ ∩ A.queries r₂).card : ℝ) ≤ ((A.queries r₁).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        have hle2 : ((A.queries r₁ ∩ A.queries r₂).card : ℝ) ≤ ((A.queries r₂).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        rw [div_le_div_iff₀ (by positivity) (lt_of_lt_of_le hcard1_pos (le_max_left _ _)),
          one_mul]
        rcases le_total ((A.queries r₁).card : ℝ) ((A.queries r₂).card : ℝ) with h12 | h21
        · rw [max_eq_right h12]; nlinarith
        · rw [max_eq_left h21]; nlinarith
      -- Now bound `1 / max(|S₁|, |S₂|) ≤ (1 / uBig r₁) * (1 / uBig r₂)`.
      have hcard_ge_u : ∀ r ∈ Qbig, (uBig r) ^ 2 ≤ ((A.queries r).card : ℝ) := by
        intro r hr
        have h1 := hμ_big_lb r hr
        have hge1 : (1 : ℝ) ≤ uBig r := one_le_pow₀ (by norm_num)
        have hcu : (uBig r) ^ 3 ≤ ((A.queries r).card : ℝ) := by nlinarith
        nlinarith
      have h1u : (uBig r₁) ^ 2 ≤ max ((A.queries r₁).card : ℝ) ((A.queries r₂).card : ℝ) :=
        le_trans (hcard_ge_u r₁ hr₁) (le_max_left _ _)
      have h2u : (uBig r₂) ^ 2 ≤ max ((A.queries r₁).card : ℝ) ((A.queries r₂).card : ℝ) :=
        le_trans (hcard_ge_u r₂ hr₂) (le_max_right _ _)
      have hprod_le : uBig r₁ * uBig r₂ ≤
        max ((A.queries r₁).card : ℝ) ((A.queries r₂).card : ℝ) := by
        rcases le_total (uBig r₁) (uBig r₂) with h | h
        · nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k - sc r₁ - 1)]
        · nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k - sc r₂ - 1)]
      refine le_trans hcoll_eq ?_
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) hprod_le
    · have hnot : ¬ (r₁ ∈ Qbig ∧ r₂ ∈ Qbig ∧ r₁ ≠ r₂) := hcond
      simp only [pairBad, hnot, ↓reduceIte]
      have hempty : (idealBinTranscriptPMF A k).toOuterMeasure ∅ = 0 := by simp
      rw [hempty, ENNReal.toReal_zero]
      split_ifs
      · positivity
      · exact le_rfl
  have hunion_enn :
      (idealBinTranscriptPMF A k).toOuterMeasure
        {τ | ∃ r₁ ∈ Qbig, ∃ r₂ ∈ Qbig, r₁ ≠ r₂ ∧ τ r₁ = τ r₂} ≤
      ∑ pr : Fin q × Fin q, (idealBinTranscriptPMF A k).toOuterMeasure (pairBad pr) :=
    le_trans ((idealBinTranscriptPMF A k).toOuterMeasure.mono hsub)
      (toOuterMeasure_biUnion_finset_le _ Finset.univ pairBad)
  have hne_top : ∀ pr ∈ (Finset.univ : Finset (Fin q × Fin q)),
      (idealBinTranscriptPMF A k).toOuterMeasure (pairBad pr) ≠ ⊤ :=
    fun _ _ => toOuterMeasure_ne_top _ _
  calc
    ((idealBinTranscriptPMF A k).toOuterMeasure
        {τ | ∃ r₁ ∈ Qbig, ∃ r₂ ∈ Qbig, r₁ ≠ r₂ ∧ τ r₁ = τ r₂}).toReal
      ≤ ∑ pr : Fin q × Fin q,
        ((idealBinTranscriptPMF A k).toOuterMeasure (pairBad pr)).toReal := by
          rw [← ENNReal.toReal_sum hne_top]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne_top) hunion_enn
    _ ≤ ∑ pr : Fin q × Fin q,
          if pr.1 ∈ Qbig ∧ pr.2 ∈ Qbig then (1 / uBig pr.1) * (1 / uBig pr.2) else 0 :=
          Finset.sum_le_sum fun pr _ => hpair_prob pr
    _ = (∑ r₁ ∈ Qbig, 1 / uBig r₁) * (∑ r₂ ∈ Qbig, 1 / uBig r₂) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          trans (∑ r₁ : Fin q, if r₁ ∈ Qbig then ∑ r₂ : Fin q,
              if r₂ ∈ Qbig then (1 / uBig r₁) * (1 / uBig r₂) else 0 else 0)
          · refine Finset.sum_congr rfl fun r₁ _ => ?_
            by_cases hr₁ : r₁ ∈ Qbig
            · simp [hr₁]
            · simp [hr₁]
          · simp [Finset.sum_ite_mem]
    _ ≤ (1 / 4096) * (1 / 4096) :=
          mul_le_mul hsum_ubig hsum_ubig (Finset.sum_nonneg fun _ _ => by positivity)
            (by norm_num)
    _ ≤ 1 / 4096 := by norm_num

private lemma tv_bad_small_hit_le {n q : ℕ} (hn : 0 < n) (A : NonAdaptiveCondAlg n q) (k : ℕ)
    (hsum_ubig :
      ∑ r ∈ tvQbig A k, (1 : ℝ) / (2 : ℝ) ^ (k - queryScale n (A.queries r) (A.queries_nonempty r) -
        1) ≤
        1 / 4096)
    (hsum_usmall :
      ∑ r ∈ tvQsmall A k,
        (1 : ℝ) / (2 : ℝ) ^ (queryScale n (A.queries r) (A.queries_nonempty r) - k - 1) ≤
        1 / 4096) :
    ((idealBinTranscriptPMF A k).toOuterMeasure
      {τ | ∃ r_s ∈ tvQsmall A k, ¬ Disjoint (A.queries r_s) (tvActiveSet A k τ)}).toReal ≤
      1 / 4096 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let sc : Fin q → ℕ := fun r => queryScale n (A.queries r) (A.queries_nonempty r)
  let Qbig : Finset (Fin q) := tvQbig A k
  let Qsmall : Finset (Fin q) := tvQsmall A k
  let uBig : Fin q → ℝ := fun r => (2 : ℝ) ^ (k - sc r - 1)
  let uSmall : Fin q → ℝ := fun r => (2 : ℝ) ^ (sc r - k - 1)
  let activeSet : (Fin q → Option (Fin n)) → Finset (Fin n) := tvActiveSet A k
  have hideal_eval : ∀ r : Fin q,
      (idealBinTranscriptPMF A k).map (fun τ => τ r) =
        if sc r < k then (uniformSubsetPMF (A.queries r) (A.queries_nonempty r)).map some
        else PMF.pure none :=
    fun r => piFin_map_eval _ r
  change ((idealBinTranscriptPMF A k).toOuterMeasure
    {τ | ∃ r_s ∈ Qsmall, ¬ Disjoint (A.queries r_s) (activeSet τ)}).toReal ≤ 1 / 4096
  let hitBad : Fin q × Fin q → Set (Fin q → Option (Fin n)) := fun pr =>
    if pr.1 ∈ Qbig ∧ pr.2 ∈ Qsmall then
      {τ | ∃ a ∈ A.queries pr.2, τ pr.1 = some a}
    else ∅
  have hsub :
      {τ : Fin q → Option (Fin n) | ∃ r_s ∈ Qsmall, ¬ Disjoint (A.queries r_s) (activeSet τ)} ⊆
        ⋃ pr ∈ (Finset.univ : Finset (Fin q × Fin q)), hitBad pr := by
    intro τ hτ
    rcases hτ with ⟨r_s, hr_s, hndisj⟩
    rw [Finset.not_disjoint_iff] at hndisj
    rcases hndisj with ⟨a, ha_s, ha_act⟩
    rcases Finset.mem_biUnion.mp (by simpa [activeSet, tvActiveSet] using ha_act) with ⟨r_b, hr_b,
      ha_match⟩
    change r_b ∈ Qbig at hr_b
    refine Set.mem_biUnion (Finset.mem_univ (r_b, r_s)) ?_
    simp only [hitBad, hr_b, hr_s, and_self, ↓reduceIte, Set.mem_ofPred_eq]
    cases hτr : τ r_b with
    | none => simp [hτr] at ha_match
    | some x =>
      simp only [hτr, Finset.mem_singleton] at ha_match
      subst ha_match
      exact ⟨a, ha_s, rfl⟩
  have hpair_prob : ∀ pr : Fin q × Fin q,
      ((idealBinTranscriptPMF A k).toOuterMeasure (hitBad pr)).toReal ≤
        if pr.1 ∈ Qbig ∧ pr.2 ∈ Qsmall then (1 / uBig pr.1) * (1 / uSmall pr.2) else 0 := by
    intro ⟨r_b, r_s⟩
    by_cases hcond : r_b ∈ Qbig ∧ r_s ∈ Qsmall
    · rcases hcond with ⟨hr_b, hr_s⟩
      simp only [hitBad, hr_b, hr_s, and_self, ↓reduceIte]
      have hlt : sc r_b < k := by simpa [Qbig, tvQbig] using hr_b
      have hgt : k < sc r_s := by simpa [Qsmall, tvQsmall] using hr_s
      have hpre :
          {τ : Fin q → Option (Fin n) | ∃ a ∈ A.queries r_s, τ r_b = some a} =
            (fun τ : Fin q → Option (Fin n) => τ r_b) ⁻¹'
              (some '' (A.queries r_s : Set (Fin n))) := by
        ext τ; simp [eq_comm]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hideal_eval r_b]
      simp only [hlt, ↓reduceIte]
      rw [PMF.toOuterMeasure_map_apply]
      have hpre2 : some ⁻¹' (some '' (A.queries r_s : Set (Fin n))) =
        (A.queries r_s : Set (Fin n)) :=
        Set.preimage_image_eq _ (Option.some_injective (Fin n))
      rw [hpre2, uniformSubsetPMF_toOuterMeasure_finset_toReal]
      have hle_ratio :
          (((A.queries r_s ∩ A.queries r_b).card : ℝ) / ((A.queries r_b).card : ℝ)) ≤
            ((A.queries r_s).card : ℝ) / ((A.queries r_b).card : ℝ) :=
        div_le_div_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (Nat.cast_nonneg _)
      refine le_trans hle_ratio ?_
      have hs_ub : ((A.queries r_s).card : ℝ) ≤ (n : ℝ) / (8 : ℝ) ^ (sc r_s) :=
        (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (queryScale_spec n _ _).1)
      have hb_lb : (n : ℝ) / (8 : ℝ) ^ (sc r_b + 1) < ((A.queries r_b).card : ℝ) :=
        (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast (queryScale_spec n _ _).2)
      have hratio_le :
          ((A.queries r_s).card : ℝ) / ((A.queries r_b).card : ℝ) ≤
            (8 : ℝ) ^ (sc r_b + 1) / (8 : ℝ) ^ (sc r_s) := by
        calc
          ((A.queries r_s).card : ℝ) / ((A.queries r_b).card : ℝ)
            ≤ ((n : ℝ) / (8 : ℝ) ^ (sc r_s)) / ((n : ℝ) / (8 : ℝ) ^ (sc r_b + 1)) :=
                div_le_div₀ (by positivity) hs_ub (by positivity) hb_lb.le
          _ = (8 : ℝ) ^ (sc r_b + 1) / (8 : ℝ) ^ (sc r_s) := by field_simp
      refine le_trans hratio_le ?_
      rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h82 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [h82, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      omega
    · simp only [hitBad, hcond, ↓reduceIte]
      have hempty : (idealBinTranscriptPMF A k).toOuterMeasure ∅ = 0 := by simp
      rw [hempty, ENNReal.toReal_zero]
  have hunion_enn :
      (idealBinTranscriptPMF A k).toOuterMeasure
        {τ | ∃ r_s ∈ Qsmall, ¬ Disjoint (A.queries r_s) (activeSet τ)} ≤
      ∑ pr : Fin q × Fin q, (idealBinTranscriptPMF A k).toOuterMeasure (hitBad pr) :=
    le_trans ((idealBinTranscriptPMF A k).toOuterMeasure.mono hsub)
      (toOuterMeasure_biUnion_finset_le _ Finset.univ hitBad)
  have hne_top : ∀ pr ∈ (Finset.univ : Finset (Fin q × Fin q)),
      (idealBinTranscriptPMF A k).toOuterMeasure (hitBad pr) ≠ ⊤ :=
    fun _ _ => toOuterMeasure_ne_top _ _
  calc
    ((idealBinTranscriptPMF A k).toOuterMeasure
        {τ | ∃ r_s ∈ Qsmall, ¬ Disjoint (A.queries r_s) (activeSet τ)}).toReal
      ≤ ∑ pr : Fin q × Fin q,
        ((idealBinTranscriptPMF A k).toOuterMeasure (hitBad pr)).toReal := by
          rw [← ENNReal.toReal_sum hne_top]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne_top) hunion_enn
    _ ≤ ∑ pr : Fin q × Fin q,
          if pr.1 ∈ Qbig ∧ pr.2 ∈ Qsmall then (1 / uBig pr.1) * (1 / uSmall pr.2) else 0 :=
          Finset.sum_le_sum fun pr _ => hpair_prob pr
    _ = (∑ r₁ ∈ Qbig, 1 / uBig r₁) * (∑ r₂ ∈ Qsmall, 1 / uSmall r₂) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          trans (∑ r₁ : Fin q, if r₁ ∈ Qbig then ∑ r₂ : Fin q,
              if r₂ ∈ Qsmall then (1 / uBig r₁) * (1 / uSmall r₂) else 0 else 0)
          · refine Finset.sum_congr rfl fun r₁ _ => ?_
            by_cases hr₁ : r₁ ∈ Qbig <;> simp [hr₁]
          · simp [Finset.sum_ite_mem]
    _ ≤ (1 / 4096) * (1 / 4096) :=
          mul_le_mul hsum_ubig hsum_usmall (Finset.sum_nonneg fun _ _ => by positivity)
            (by norm_num)
    _ ≤ 1 / 4096 := by norm_num

private lemma tv_bad_overlap_le {n q : ℕ} (hn : 0 < n) (A : NonAdaptiveCondAlg n q) (k : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p)
    (hsum_ubig :
      ∑ r ∈ tvQbig A k, (1 : ℝ) / (2 : ℝ) ^ (k - queryScale n (A.queries r) (A.queries_nonempty r) -
        1) ≤
        1 / 4096)
    (hμ_big_lb : ∀ r ∈ tvQbig A k,
      ((2 : ℝ) ^ (k - queryScale n (A.queries r) (A.queries_nonempty r) - 1)) ^ 3 ≤
        p * ((A.queries r).card : ℝ)) :
    ((idealBinTranscriptPMF A k).toOuterMeasure
      {τ | ¬ tvOverlapScore A k p τ ≤ 1 / 50}).toReal ≤ 1 / 50 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let sc : Fin q → ℕ := fun r => queryScale n (A.queries r) (A.queries_nonempty r)
  let Qbig : Finset (Fin q) := tvQbig A k
  let uBig : Fin q → ℝ := fun r => (2 : ℝ) ^ (k - sc r - 1)
  let activeSet : (Fin q → Option (Fin n)) → Finset (Fin n) := tvActiveSet A k
  let overlapScore : (Fin q → Option (Fin n)) → ℝ := tvOverlapScore A k p
  have hideal_eval : ∀ r : Fin q,
      (idealBinTranscriptPMF A k).map (fun τ => τ r) =
        if sc r < k then (uniformSubsetPMF (A.queries r) (A.queries_nonempty r)).map some
        else PMF.pure none :=
    fun r => piFin_map_eval _ r
  change ((idealBinTranscriptPMF A k).toOuterMeasure {τ | ¬ overlapScore τ ≤ 1 / 50}).toReal ≤
    1 / 50
  have hexpect :
      ∑ τ : Fin q → Option (Fin n), ((idealBinTranscriptPMF A k) τ).toReal * overlapScore τ ≤
        1 / 2500 := by
    -- For each `τ`, `(A.queries r ∩ activeSet τ).card ≤ ∑ r' ∈ Qbig, 1_{τ r' ∈ some '' A.queries
    -- r}`.
    have hcard_le : ∀ (τ : Fin q → Option (Fin n)) (r : Fin q),
        ((A.queries r ∩ activeSet τ).card : ℝ) ≤
          ∑ r' ∈ Qbig, if ∃ a ∈ A.queries r, τ r' = some a then (1 : ℝ) else 0 := by
      intro τ r
      have hsub : A.queries r ∩ activeSet τ ⊆
          (Qbig.filter fun r' => ∃ a ∈ A.queries r, τ r' = some a).biUnion
            (fun r' => match τ r' with | some a => {a} | none => ∅) := by
        intro a ha
        rw [Finset.mem_inter] at ha
        rcases Finset.mem_biUnion.mp ha.2 with ⟨r', hr', hma⟩
        refine Finset.mem_biUnion.mpr ⟨r', Finset.mem_filter.mpr ⟨hr', ?_⟩, hma⟩
        cases hτr : τ r' with
        | none => simp [hτr] at hma
        | some x =>
          simp only [hτr, Finset.mem_singleton] at hma
          subst hma
          exact ⟨a, ha.1, rfl⟩
      have hcard_nat :
          (A.queries r ∩ activeSet τ).card ≤
            (Qbig.filter fun r' => ∃ a ∈ A.queries r, τ r' = some a).card := by
        calc
          (A.queries r ∩ activeSet τ).card
            ≤ ((Qbig.filter fun r' => ∃ a ∈ A.queries r, τ r' = some a).biUnion
                (fun r' => match τ r' with | some a => {a} | none => ∅)).card :=
                Finset.card_le_card hsub
          _ ≤ ∑ r' ∈ Qbig.filter (fun r' => ∃ a ∈ A.queries r, τ r' = some a),
                (match τ r' with | some a => ({a} : Finset (Fin n)) | none => ∅).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _r' ∈ Qbig.filter (fun r' => ∃ a ∈ A.queries r, τ r' = some a), 1 := by
                refine Finset.sum_le_sum fun r' _ => ?_
                cases τ r' <;> simp
          _ = (Qbig.filter fun r' => ∃ a ∈ A.queries r, τ r' = some a).card := by simp
      have hcast : ((A.queries r ∩ activeSet τ).card : ℝ) ≤
          ((Qbig.filter fun r' => ∃ a ∈ A.queries r, τ r' = some a).card : ℝ) := by
        exact_mod_cast hcard_nat
      simpa [Finset.sum_boole] using hcast
    -- Bound per-pair contribution `Pr[τ r' ∈ S_r] / μ_r ≤ 8 / (uBig r * uBig r')`.
    have hpair_ov : ∀ r ∈ Qbig, ∀ r' ∈ Qbig,
        ((idealBinTranscriptPMF A k).toOuterMeasure
          {τ | ∃ a ∈ A.queries r, τ r' = some a}).toReal / (p * ((A.queries r).card : ℝ)) ≤
          8 * ((1 / uBig r) * (1 / uBig r')) := by
      intro r hr r' hr'
      have hlt' : sc r' < k := by simpa [Qbig, tvQbig] using hr'
      have hlt : sc r < k := by simpa [Qbig, tvQbig] using hr
      have hpre :
          {τ : Fin q → Option (Fin n) | ∃ a ∈ A.queries r, τ r' = some a} =
            (fun τ : Fin q → Option (Fin n) => τ r') ⁻¹'
              (some '' (A.queries r : Set (Fin n))) := by
        ext τ; simp [eq_comm]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hideal_eval r']
      simp only [hlt', ↓reduceIte]
      rw [PMF.toOuterMeasure_map_apply,
        Set.preimage_image_eq _ (Option.some_injective (Fin n)),
        uniformSubsetPMF_toOuterMeasure_finset_toReal]
      have hμ_lb := hμ_big_lb r hr
      have hμ_pos : 0 < p * ((A.queries r).card : ℝ) := lt_of_lt_of_le (by positivity) hμ_lb
      by_cases hsc_le : sc r ≤ sc r'
      · -- `uBig r ≥ uBig r'`: numerator `≤ 1`, denominator `≥ uBig r ^ 3 ≥ uBig r * uBig r'`.
        have hprob1 : ((A.queries r ∩ A.queries r').card : ℝ) / ((A.queries r').card : ℝ) ≤
          1 := by
          rw [div_le_one (by exact_mod_cast Finset.card_pos.mpr (A.queries_nonempty r'))]
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        have hu_ge : uBig r' ≤ uBig r := pow_le_pow_right₀ (by norm_num) (by omega)
        have hu_ge1 : (1 : ℝ) ≤ uBig r := one_le_pow₀ (by norm_num)
        have hden : uBig r * uBig r' ≤ (uBig r) ^ 3 := by
          have : uBig r * uBig r' ≤ uBig r * uBig r :=
            mul_le_mul_of_nonneg_left hu_ge (by positivity)
          nlinarith
        calc
          (((A.queries r ∩ A.queries r').card : ℝ) / ((A.queries r').card : ℝ)) /
              (p * ((A.queries r).card : ℝ))
            ≤ 1 / (uBig r) ^ 3 := div_le_div₀ zero_le_one hprob1 (by positivity) hμ_lb
          _ ≤ 1 / (uBig r * uBig r') := one_div_le_one_div_of_le (by positivity) hden
          _ ≤ 8 * ((1 / uBig r) * (1 / uBig r')) := by
              rw [one_div_mul_one_div]; nlinarith [show (0 : ℝ) ≤
                1 / (uBig r * uBig r') by positivity]
      · -- `sc r' < sc r`: `uBig r < uBig r'` and `|S_r| / |S_{r'}| ≤ 8 (uBig r / uBig r')^3`.
        push Not at hsc_le
        have hprob_ratio :
            ((A.queries r ∩ A.queries r').card : ℝ) / ((A.queries r').card : ℝ) ≤
              ((A.queries r).card : ℝ) / ((A.queries r').card : ℝ) :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (Nat.cast_nonneg _)
        have hr_ub : ((A.queries r).card : ℝ) ≤ (n : ℝ) / (8 : ℝ) ^ (sc r) :=
          (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (queryScale_spec n _ _).1)
        have hr'_lb : (n : ℝ) / (8 : ℝ) ^ (sc r' + 1) < ((A.queries r').card : ℝ) :=
          (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast (queryScale_spec n _ _).2)
        have hratio8 :
            ((A.queries r).card : ℝ) / ((A.queries r').card : ℝ) ≤
              8 * ((uBig r) ^ 3 / (uBig r') ^ 3) := by
          have h1 : ((A.queries r).card : ℝ) / ((A.queries r').card : ℝ) ≤
              (8 : ℝ) ^ (sc r' + 1) / (8 : ℝ) ^ (sc r) := by
            calc
              ((A.queries r).card : ℝ) / ((A.queries r').card : ℝ)
                ≤ ((n : ℝ) / (8 : ℝ) ^ (sc r)) / ((n : ℝ) / (8 : ℝ) ^ (sc r' + 1)) :=
                    div_le_div₀ (by positivity) hr_ub (by positivity) hr'_lb.le
              _ = (8 : ℝ) ^ (sc r' + 1) / (8 : ℝ) ^ (sc r) := by field_simp
          have heq8 : (8 : ℝ) ^ (sc r' + 1) / (8 : ℝ) ^ (sc r) =
              8 * ((uBig r) ^ 3 / (uBig r') ^ 3) := by
            have h82 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            have hsub : (sc r - sc r') + (k - sc r - 1) = k - sc r' - 1 := by omega
            have h1' : (uBig r') ^ 3 = (8 : ℝ) ^ (k - sc r' - 1) := by
              simp only [uBig, h82, ← pow_mul, mul_comm 3]
            have h2' : (uBig r) ^ 3 = (8 : ℝ) ^ (k - sc r - 1) := by
              simp only [uBig, h82, ← pow_mul, mul_comm 3]
            rw [h1', h2']
            have hpow_r : (8 : ℝ) ^ (sc r) = (8 : ℝ) ^ (sc r') * (8 : ℝ) ^ (sc r - sc r') := by
              rw [← pow_add, Nat.add_sub_of_le hsc_le.le]
            have hpow_u : (8 : ℝ) ^ (k - sc r' - 1) =
                (8 : ℝ) ^ (sc r - sc r') * (8 : ℝ) ^ (k - sc r - 1) := by
              rw [← pow_add, hsub]
            rw [pow_succ, hpow_r, hpow_u]
            field_simp
          linarith
        have hu_lt : uBig r ≤ uBig r' := pow_le_pow_right₀ (by norm_num) (by omega)
        have hu_ge1 : (1 : ℝ) ≤ uBig r' := one_le_pow₀ (by norm_num)
        have hden : uBig r * uBig r' ≤ (uBig r') ^ 3 := by
          have : uBig r * uBig r' ≤ uBig r' * uBig r' :=
            mul_le_mul_of_nonneg_right hu_lt (by positivity)
          nlinarith
        calc
          (((A.queries r ∩ A.queries r').card : ℝ) / ((A.queries r').card : ℝ)) /
              (p * ((A.queries r).card : ℝ))
            ≤ (8 * ((uBig r) ^ 3 / (uBig r') ^ 3)) / (uBig r) ^ 3 :=
                div_le_div₀ (by positivity) (le_trans hprob_ratio hratio8) (by positivity) hμ_lb
          _ = 8 / (uBig r') ^ 3 := by
              have hu : uBig r ≠ 0 := by positivity
              field_simp [hu]
          _ ≤ 8 / (uBig r * uBig r') :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          _ = 8 * ((1 / uBig r) * (1 / uBig r')) := by ring
    -- Sum over all `τ`, `r`, `r'`.
    have hstep1 :
        ∑ τ : Fin q → Option (Fin n), ((idealBinTranscriptPMF A k) τ).toReal * overlapScore τ ≤
          ∑ r ∈ Qbig, ∑ r' ∈ Qbig,
            ((idealBinTranscriptPMF A k).toOuterMeasure
              {τ | ∃ a ∈ A.queries r, τ r' = some a}).toReal /
              (p * ((A.queries r).card : ℝ)) := by
      have hpoint : ∀ τ : Fin q → Option (Fin n),
          ((idealBinTranscriptPMF A k) τ).toReal * overlapScore τ ≤
            ∑ r ∈ Qbig, ∑ r' ∈ Qbig,
              ((idealBinTranscriptPMF A k) τ).toReal *
                ((if ∃ a ∈ A.queries r, τ r' = some a then (1 : ℝ) else 0) /
                  (p * ((A.queries r).card : ℝ))) := by
        intro τ
        unfold overlapScore
        change ((idealBinTranscriptPMF A k) τ).toReal *
            ∑ r ∈ Qbig, (((A.queries r ∩ activeSet τ).card : ℝ) / (p * ((A.queries r).card : ℝ))) ≤
              _
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        rw [← Finset.mul_sum, ← Finset.sum_div]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hμ_pos : 0 < p * ((A.queries r).card : ℝ) :=
          lt_of_lt_of_le (by positivity) (hμ_big_lb r hr)
        exact div_le_div_of_nonneg_right (hcard_le τ r) hμ_pos.le
      calc
        ∑ τ, ((idealBinTranscriptPMF A k) τ).toReal * overlapScore τ
          ≤ ∑ τ, ∑ r ∈ Qbig, ∑ r' ∈ Qbig,
              ((idealBinTranscriptPMF A k) τ).toReal *
                ((if ∃ a ∈ A.queries r, τ r' = some a then (1 : ℝ) else 0) /
                  (p * ((A.queries r).card : ℝ))) :=
            Finset.sum_le_sum fun τ _ => hpoint τ
        _ = ∑ r ∈ Qbig, ∑ r' ∈ Qbig, ∑ τ,
              ((idealBinTranscriptPMF A k) τ).toReal *
                ((if ∃ a ∈ A.queries r, τ r' = some a then (1 : ℝ) else 0) /
                  (p * ((A.queries r).card : ℝ))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ r ∈ Qbig, ∑ r' ∈ Qbig,
              ((idealBinTranscriptPMF A k).toOuterMeasure
                {τ | ∃ a ∈ A.queries r, τ r' = some a}).toReal /
                (p * ((A.queries r).card : ℝ)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
            rw [toOuterMeasure_apply_toReal, Finset.sum_div]
            refine Finset.sum_congr rfl fun τ _ => ?_
            by_cases h : ∃ a ∈ A.queries r, τ r' = some a
            · simp only [Set.mem_ofPred_eq, h, ↓reduceIte]
              ring
            · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, zero_div, mul_zero]
    calc
      ∑ τ, ((idealBinTranscriptPMF A k) τ).toReal * overlapScore τ
        ≤ ∑ r ∈ Qbig, ∑ r' ∈ Qbig, 8 * ((1 / uBig r) * (1 / uBig r')) :=
            le_trans hstep1 (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' =>
              hpair_ov r hr r' hr')
      _ = 8 * ((∑ r ∈ Qbig, 1 / uBig r) * (∑ r' ∈ Qbig, 1 / uBig r')) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      _ ≤ 8 * ((1 / 4096) * (1 / 4096)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsum_ubig hsum_ubig (Finset.sum_nonneg fun _ _ => by positivity)
                (by norm_num)) (by norm_num)
      _ ≤ 1 / 2500 := by norm_num
  -- Markov inequality: `(1/50) * Pr[overlapScore > 1/50] ≤ E[overlapScore] ≤ 1/2500`.
  have hmarkov :
      (1 / 50 : ℝ) * ((idealBinTranscriptPMF A k).toOuterMeasure
        {τ | ¬ overlapScore τ ≤ 1 / 50}).toReal ≤ 1 / 2500 := by
    rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine le_trans ?_ hexpect
    refine Finset.sum_le_sum fun τ _ => ?_
    by_cases hτ : τ ∈ {τ | ¬ overlapScore τ ≤ 1 / 50}
    · simp only [hτ, ↓reduceIte]
      rw [Set.mem_ofPred_eq, not_le] at hτ
      nlinarith [ENNReal.toReal_nonneg (a := idealBinTranscriptPMF A k τ)]
    · simp only [hτ, ↓reduceIte, mul_zero]
      refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => ?_)
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hp0 (Nat.cast_nonneg _))
  linarith

private lemma tv_pointwise_ge_ideal {n q : ℕ} (A : NonAdaptiveCondAlg n q) (k : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hne_k : ∀ r : Fin q, queryScale n (A.queries r) (A.queries_nonempty r) ≠ k)
    (hsum_ubig :
      ∑ r ∈ tvQbig A k, (1 : ℝ) / (2 : ℝ) ^ (k - queryScale n (A.queries r) (A.queries_nonempty r) -
        1) ≤
        1 / 4096)
    (hsum_usmall :
      ∑ r ∈ tvQsmall A k,
        (1 : ℝ) / (2 : ℝ) ^ (queryScale n (A.queries r) (A.queries_nonempty r) - k - 1) ≤
        1 / 4096)
    (hμ_big_lb : ∀ r ∈ tvQbig A k,
      ((2 : ℝ) ^ (k - queryScale n (A.queries r) (A.queries_nonempty r) - 1)) ^ 3 ≤
        p * ((A.queries r).card : ℝ))
    (hμ_big_ub : ∀ r ∈ tvQbig A k,
      p * ((A.queries r).card : ℝ) ≤
        64 * ((2 : ℝ) ^ (k - queryScale n (A.queries r) (A.queries_nonempty r) - 1)) ^ 3)
    (hsmall_hit_le : ∀ r ∈ tvQsmall A k,
      p * ((A.queries r).card : ℝ) ≤
        1 / (2 : ℝ) ^ (queryScale n (A.queries r) (A.queries_nonempty r) - k - 1)) :
    ∀ τ ∈ tvGoodT A k p,
      (95 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal ≤
        ((realBinTranscriptPMF A p hp0 hp1) τ).toReal := by
  classical
  let sc : Fin q → ℕ := fun r => queryScale n (A.queries r) (A.queries_nonempty r)
  let Qbig : Finset (Fin q) := tvQbig A k
  let Qsmall : Finset (Fin q) := tvQsmall A k
  let uBig : Fin q → ℝ := fun r => (2 : ℝ) ^ (k - sc r - 1)
  let uSmall : Fin q → ℝ := fun r => (2 : ℝ) ^ (sc r - k - 1)
  let activeSet : (Fin q → Option (Fin n)) → Finset (Fin n) := tvActiveSet A k
  let overlapScore : (Fin q → Option (Fin n)) → ℝ := tvOverlapScore A k p
  let GoodT : Set (Fin q → Option (Fin n)) := tvGoodT A k p
  change ∀ τ ∈ GoodT,
    (95 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal ≤
      ((realBinTranscriptPMF A p hp0 hp1) τ).toReal
  intro τ hτ
  rcases hτ with ⟨hsupp, hdist_big, hdisj_small, hov_le⟩
  rw [idealBinTranscriptPMF, mem_support_piFin_iff] at hsupp
  -- Extract the exact value `a r ∈ A.queries r` for each `r ∈ Qbig`, and `τ r = none` for `r ∈
  -- Qsmall`.
  have hbig_some : ∀ r ∈ Qbig, ∃ a ∈ A.queries r, τ r = some a := by
    intro r hr
    have h1 := hsupp r
    have hlt : sc r < k :=
      by simpa [Qbig, tvQbig] using hr
    simp only [sc] at hlt
    simp only [hlt, ↓reduceIte, PMF.mem_support_map_iff] at h1
    rcases h1 with ⟨a, ha, haeq⟩
    exact ⟨a, (mem_support_uniformOfFinset_iff (A.queries_nonempty r) a).mp ha, haeq.symm⟩
  have hsmall_none : ∀ r ∈ Qsmall, τ r = none := by
    intro r hr
    have h1 := hsupp r
    have hgt : k < sc r :=
      by simpa [Qsmall, tvQsmall] using hr
    have hnot : ¬ queryScale n (A.queries r) (A.queries_nonempty r) < k := by
      simp only [sc] at hgt; omega
    simp only [hnot, ↓reduceIte, PMF.mem_support_pure_iff] at h1
    exact h1
  set T := activeSet τ
  have hT_card : T.card = Qbig.card := by
    have hpair_disj : Set.PairwiseDisjoint (Qbig : Set (Fin q))
        (fun r => match τ r with | some a => ({a} : Finset (Fin n)) | none => ∅) := by
      intro r₁ hr₁ r₂ hr₂ hne
      rcases hbig_some r₁ hr₁ with ⟨a₁, _, h₁⟩
      rcases hbig_some r₂ hr₂ with ⟨a₂, _, h₂⟩
      simp only [Function.onFun, h₁, h₂, Finset.disjoint_singleton]
      intro heq
      exact hdist_big r₁ hr₁ r₂ hr₂ hne (by rw [h₁, h₂, heq])
    change (Qbig.biUnion fun r =>
        match τ r with | some a => ({a} : Finset (Fin n)) | none => ∅).card = Qbig.card
    rw [Finset.card_biUnion hpair_disj]
    have h1 : ∀ r ∈ Qbig, (match τ r with | some a => ({a} : Finset (Fin n)) | none => ∅).card =
      1 := by
      intro r hr
      rcases hbig_some r hr with ⟨a, _, ha⟩
      simp [ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  -- Compute `((idealBinTranscriptPMF A k) τ).toReal = ∏ r ∈ Qbig, 1 / |S_r|`.
  have hideal_val :
      ((idealBinTranscriptPMF A k) τ).toReal =
        ∏ r ∈ Qbig, (1 : ℝ) / ((A.queries r).card : ℝ) := by
    rw [idealBinTranscriptPMF, piFin_apply, ENNReal.toReal_prod]
    have hsplit : (Finset.univ : Finset (Fin q)) = Qbig ∪ Qsmall := by
      ext r; simp only [Finset.mem_univ, Finset.mem_union, Qbig, Qsmall, tvQbig, tvQsmall,
        Finset.mem_filter,
        true_and, true_iff]
      have := hne_k r
      omega
    have hdisj : Disjoint Qbig Qsmall := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := by simpa [Qbig, tvQbig] using hr1
      have h2 := by simpa [Qsmall, tvQsmall] using hr2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hsmall_one :
        ∏ r ∈ Qsmall, ((if sc r < k then
          (uniformSubsetPMF (A.queries r) (A.queries_nonempty r)).map some
          else PMF.pure none) (τ r)).toReal = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hgt : k < sc r :=
        by simpa [Qsmall, tvQsmall] using hr
      have hnot : ¬ sc r < k := by omega
      simp [hnot, hsmall_none r hr]
    rw [hsmall_one, mul_one]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hlt : sc r < k :=
      by simpa [Qbig, tvQbig] using hr
    simp only [sc] at hlt
    rcases hbig_some r hr with ⟨a, haS, haeq⟩
    simp only [hlt, ↓reduceIte, haeq, map_some_apply]
    rw [uniformSubsetPMF_apply_toReal]
    simp [haS]
  -- Express `(realBinTranscriptPMF A p τ).toReal` via `bernVec_override_sum`.
  have hreal_lb :
      p ^ T.card *
        (∑ b' : Fin n → Bool, (bernVecPMF n p hp0 hp1 b').toReal *
          ∏ r : Fin q, (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal) ≤
      ((realBinTranscriptPMF A p hp0 hp1) τ).toReal := by
    unfold realBinTranscriptPMF
    rw [bind_apply_toReal]
    rw [← bernVec_override_sum hp0 hp1 T
      (fun b => ∏ r : Fin q, (binOracleStep b (A.queries r) (τ r)).toReal)]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [piFin_apply, ENNReal.toReal_prod]
    split_ifs
    · exact le_rfl
    · simp only [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  -- Define good `b'` event where every `r ∈ Qsmall` has `boolCount S_r b' = 0` AND every `r ∈
  -- Qbig`
  -- has `boolCount (S_r \ T) b' ≤ p * |S_r| + uBig r ^ 2`.
  let GoodB : Set (Fin n → Bool) :=
    {b' | (∀ r ∈ Qsmall, boolCount (A.queries r) b' = 0) ∧
      (∀ r ∈ Qbig, (boolCount (A.queries r \ T) b' : ℝ) ≤
        p * ((A.queries r).card : ℝ) + (uBig r) ^ 2)}
  -- Step 2a: Show `Pr_{b'}[GoodB] ≥ 98 / 100`.
  have hGoodB_ge : (98 : ℝ) / 100 ≤ ((bernVecPMF n p hp0 hp1).toOuterMeasure GoodB).toReal := by
    let badB : Fin q → Set (Fin n → Bool) := fun r =>
      if r ∈ Qsmall then {b' | 0 < boolCount (A.queries r) b'}
      else {b' | (uBig r) ^ 2 ≤ |(boolCount (A.queries r \ T) b' : ℝ) -
        p * (((A.queries r \ T).card : ℝ))|}
    have hsubB : GoodBᶜ ⊆ ⋃ r ∈ (Finset.univ : Finset (Fin q)), badB r := by
      intro b' hb'
      simp only [GoodB, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall] at hb'
      rcases hb' with ⟨r, hr, hne0⟩ | ⟨r, hr, hgt⟩
      · refine Set.mem_biUnion (Finset.mem_univ r) ?_
        simp only [badB, hr, ↓reduceIte, Set.mem_ofPred_eq]
        omega
      · refine Set.mem_biUnion (Finset.mem_univ r) ?_
        have hnot : r ∉ Qsmall := by
          intro hs
          have h1 := by simpa [Qbig, tvQbig] using hr
          have h2 := by simpa [Qsmall, tvQsmall] using hs
          omega
        simp only [badB, hnot, ↓reduceIte, Set.mem_ofPred_eq]
        have hcard_le : ((A.queries r \ T).card : ℝ) ≤ ((A.queries r).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        have hsub_le : p * ((A.queries r \ T).card : ℝ) ≤ p * ((A.queries r).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_le hp0
        have hdiff : (uBig r) ^ 2 ≤ (boolCount (A.queries r \ T) b' : ℝ) -
            p * ((A.queries r \ T).card : ℝ) := by linarith
        exact le_trans hdiff (le_abs_self _)
    have hbadB_prob : ∀ r : Fin q,
        ((bernVecPMF n p hp0 hp1).toOuterMeasure (badB r)).toReal ≤
          if r ∈ Qsmall then 1 / uSmall r else 64 / uBig r := by
      intro r
      by_cases hs : r ∈ Qsmall
      · simp only [badB, hs, ↓reduceIte]
        exact le_trans (bernVec_hit_le hp0 hp1 (A.queries r)) (hsmall_hit_le r hs)
      · simp only [badB, hs, ↓reduceIte]
        have hb : r ∈ Qbig := by
          simp only [Qbig, tvQbig, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Qsmall, tvQsmall, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
          have := hne_k r
          omega
        have hcheb := bernVec_chebyshev hp0 hp1 (A.queries r \ T)
          (show (0 : ℝ) < (uBig r) ^ 2 by positivity)
        refine le_trans hcheb ?_
        have hcard_le : ((A.queries r \ T).card : ℝ) ≤ ((A.queries r).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        have hμ_ub := hμ_big_ub r hb
        have hnum : p * ((A.queries r \ T).card : ℝ) ≤ 64 * (uBig r) ^ 3 :=
          le_trans (mul_le_mul_of_nonneg_left hcard_le hp0) hμ_ub
        calc
          p * ((A.queries r \ T).card : ℝ) / ((uBig r) ^ 2) ^ 2
            ≤ (64 * (uBig r) ^ 3) / ((uBig r) ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 64 / uBig r := by field_simp
    have hunion_enn :
        (bernVecPMF n p hp0 hp1).toOuterMeasure GoodBᶜ ≤
          ∑ r : Fin q, (bernVecPMF n p hp0 hp1).toOuterMeasure (badB r) :=
      le_trans ((bernVecPMF n p hp0 hp1).toOuterMeasure.mono hsubB)
        (toOuterMeasure_biUnion_finset_le _ Finset.univ badB)
    have hne_top : ∀ r ∈ (Finset.univ : Finset (Fin q)),
        (bernVecPMF n p hp0 hp1).toOuterMeasure (badB r) ≠ ⊤ :=
      fun _ _ => toOuterMeasure_ne_top _ _
    have hbadB_tot : ((bernVecPMF n p hp0 hp1).toOuterMeasure GoodBᶜ).toReal ≤ 2 / 100 := by
      have hsplit : (Finset.univ : Finset (Fin q)) = Qbig ∪ Qsmall := by
        ext r; simp only [Finset.mem_univ, Finset.mem_union, Qbig, Qsmall, tvQbig, tvQsmall,
          Finset.mem_filter,
          true_and, true_iff]
        have := hne_k r; omega
      have hdisj : Disjoint Qbig Qsmall := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        have h1 := by simpa [Qbig, tvQbig] using hr1
        have h2 := by simpa [Qsmall, tvQsmall] using hr2
        omega
      calc
        ((bernVecPMF n p hp0 hp1).toOuterMeasure GoodBᶜ).toReal
          ≤ ∑ r : Fin q, ((bernVecPMF n p hp0 hp1).toOuterMeasure (badB r)).toReal := by
              rw [← ENNReal.toReal_sum hne_top]
              exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne_top) hunion_enn
        _ ≤ ∑ r : Fin q, if r ∈ Qsmall then 1 / uSmall r else 64 / uBig r :=
              Finset.sum_le_sum fun r _ => hbadB_prob r
        _ = (∑ r ∈ Qbig, 64 / uBig r) + (∑ r ∈ Qsmall, 1 / uSmall r) := by
              rw [hsplit, Finset.sum_union hdisj]
              congr 1
              · refine Finset.sum_congr rfl fun r hr => ?_
                have hnot : r ∉ Qsmall := Finset.disjoint_left.mp hdisj hr
                simp [hnot]
              · refine Finset.sum_congr rfl fun r hr => ?_
                simp [hr]
        _ = 64 * (∑ r ∈ Qbig, 1 / uBig r) + ∑ r ∈ Qsmall, 1 / uSmall r := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 64 * (1 / 4096) + 1 / 4096 := by linarith
        _ ≤ 2 / 100 := by norm_num
    linarith [toOuterMeasure_toReal_add_compl (bernVecPMF n p hp0 hp1) GoodB]
  -- Step 2b: For every `b' ∈ GoodB`, lower bound `p ^ T.card * ∏ r, binOracleStep`.
  have hprod_lb : ∀ b' ∈ GoodB,
      (97 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal ≤
        p ^ T.card * ∏ r : Fin q,
          (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal := by
    intro b' hb'
    rcases hb' with ⟨hsmall0, hbig_ub⟩
    have hsplit : (Finset.univ : Finset (Fin q)) = Qbig ∪ Qsmall := by
      ext r; simp only [Finset.mem_univ, Finset.mem_union, Qbig, Qsmall, tvQbig, tvQsmall,
        Finset.mem_filter,
        true_and, true_iff]
      have := hne_k r; omega
    have hdisj : Disjoint Qbig Qsmall := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := by simpa [Qbig, tvQbig] using hr1
      have h2 := by simpa [Qsmall, tvQsmall] using hr2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    -- On `Qsmall`, `overrideTrue T b'` has count 0 on `A.queries r`, so `binOracleStep = 1`.
    have hsmall_one :
        ∏ r ∈ Qsmall, (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hcnt0 : boolCount (A.queries r) (overrideTrue T b') = 0 := by
        rw [boolCount_overrideTrue, Finset.disjoint_iff_inter_eq_empty.mp (hdisj_small r hr),
          Finset.card_empty, zero_add]
        have hsub : A.queries r \ T = A.queries r :=
          Finset.sdiff_eq_self_of_disjoint (hdisj_small r hr)
        rw [hsub, hsmall0 r hr]
      have hnot_ne : ¬ ((A.queries r).filter fun i => overrideTrue T b' i = true).Nonempty := by
        rw [← Finset.card_pos]
        rw [boolCount_eq_card] at hcnt0
        omega
      simp [binOracleStep, hnot_ne, hsmall_none r hr]
    rw [hsmall_one, mul_one, hideal_val, hT_card]
    -- Pull `p ^ Qbig.card` inside the product over `Qbig`.
    have hpull :
        p ^ Qbig.card * ∏ r ∈ Qbig,
          (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal =
          ∏ r ∈ Qbig, (p * (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hpull]
    let δ : Fin q → ℝ := fun r =>
      (((A.queries r ∩ T).card : ℝ) / (p * ((A.queries r).card : ℝ))) + 1 / uBig r
    have hδ_nn : ∀ r ∈ Qbig, 0 ≤ δ r := fun r _ =>
      add_nonneg
        (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hp0 (Nat.cast_nonneg _)))
        (div_nonneg zero_le_one (pow_nonneg (by norm_num) _))
    have hterm_ge : ∀ r ∈ Qbig,
        ((1 : ℝ) / (1 + δ r)) * ((1 : ℝ) / ((A.queries r).card : ℝ)) ≤
          p * (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal := by
      intro r hr
      rcases hbig_some r hr with ⟨a, haS, haeq⟩
      have haT : a ∈ T := by
        change a ∈ Qbig.biUnion fun r =>
          match τ r with | some a => ({a} : Finset (Fin n)) | none => ∅
        exact Finset.mem_biUnion.mpr ⟨r, hr, by simp [haeq]⟩
      have hba : overrideTrue T b' a = true := by simp [overrideTrue_apply, haT]
      have hne : ((A.queries r).filter fun i => overrideTrue T b' i = true).Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨haS, hba⟩⟩
      have hstep_val :
          (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal =
            1 / (boolCount (A.queries r) (overrideTrue T b') : ℝ) := by
        simp only [binOracleStep, hne, ↓reduceDIte, haeq, map_some_apply]
        rw [uniformSubsetPMF_apply_toReal]
        have hmem_f :
            a ∈ (A.queries r).filter (fun i => overrideTrue T b' i = true) :=
          Finset.mem_filter.mpr ⟨haS, hba⟩
        simp only [hmem_f, ↓reduceIte, boolCount_eq_card]
      rw [hstep_val]
      have hcnt_pos : (0 : ℝ) < (boolCount (A.queries r) (overrideTrue T b') : ℝ) := by
        rw [boolCount_eq_card]
        exact_mod_cast Finset.card_pos.mpr hne
      have hμ_lb := hμ_big_lb r hr
      have hu_pos : (0 : ℝ) < uBig r := pow_pos (by norm_num) _
      have hμ_pos : 0 < p * ((A.queries r).card : ℝ) :=
        lt_of_lt_of_le (pow_pos hu_pos 3) hμ_lb
      have hcnt_ub :
          (boolCount (A.queries r) (overrideTrue T b') : ℝ) ≤
            (1 + δ r) * (p * ((A.queries r).card : ℝ)) := by
        rw [boolCount_overrideTrue, Nat.cast_add]
        have h1 := hbig_ub r hr
        have h2 : (uBig r) ^ 2 ≤ (1 / uBig r) * (p * ((A.queries r).card : ℝ)) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hu_pos]
          have : (uBig r) ^ 2 * uBig r = (uBig r) ^ 3 := by ring
          linarith
        have h3 : (1 + δ r) * (p * ((A.queries r).card : ℝ)) =
            p * ((A.queries r).card : ℝ) + ((A.queries r ∩ T).card : ℝ) +
              (1 / uBig r) * (p * ((A.queries r).card : ℝ)) := by
          dsimp only [δ]
          rw [add_mul, one_mul, add_mul, div_mul_cancel₀ _ hμ_pos.ne']
          ring
        linarith
      have hcard_pos : (0 : ℝ) < ((A.queries r).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (A.queries_nonempty r)
      have h1δ_pos : 0 < 1 + δ r := by linarith [hδ_nn r hr]
      have heq_p :
          ((1 : ℝ) / (1 + δ r)) * ((1 : ℝ) / ((A.queries r).card : ℝ)) =
            p / ((1 + δ r) * (p * ((A.queries r).card : ℝ))) := by
        rw [one_div_mul_one_div]
        have hden1 : (1 + δ r) * ((A.queries r).card : ℝ) ≠ 0 :=
          mul_ne_zero h1δ_pos.ne' hcard_pos.ne'
        have hden2 : (1 + δ r) * (p * ((A.queries r).card : ℝ)) ≠ 0 :=
          mul_ne_zero h1δ_pos.ne' hμ_pos.ne'
        rw [div_eq_div_iff hden1 hden2]
        ring
      calc
        ((1 : ℝ) / (1 + δ r)) * ((1 : ℝ) / ((A.queries r).card : ℝ))
          = p / ((1 + δ r) * (p * ((A.queries r).card : ℝ))) := heq_p
        _ ≤ p / (boolCount (A.queries r) (overrideTrue T b') : ℝ) :=
            div_le_div_of_nonneg_left hp0 hcnt_pos hcnt_ub
        _ = p * (1 / (boolCount (A.queries r) (overrideTrue T b') : ℝ)) := by ring
    have hprod_ge :
        (∏ r ∈ Qbig, (1 : ℝ) / (1 + δ r)) * (∏ r ∈ Qbig, (1 : ℝ) / ((A.queries r).card : ℝ)) ≤
          ∏ r ∈ Qbig, (p * (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal) := by
      rw [← Finset.prod_mul_distrib]
      have hnn : ∀ r ∈ Qbig,
          0 ≤ ((1 : ℝ) / (1 + δ r)) * ((1 : ℝ) / ((A.queries r).card : ℝ)) := fun r hr =>
        mul_nonneg (div_nonneg zero_le_one (by linarith [hδ_nn r hr]))
          (div_nonneg zero_le_one (Nat.cast_nonneg _))
      exact Finset.prod_le_prod₀ hnn hterm_ge
    have hsum_δ : ∑ r ∈ Qbig, δ r ≤ 3 / 100 := by
      have hrew : ∑ r ∈ Qbig, δ r = overlapScore τ + ∑ r ∈ Qbig, 1 / uBig r := by
        simp only [δ, T, Qbig, overlapScore, tvOverlapScore, activeSet, Finset.sum_add_distrib]
      linarith
    have h97 : (97 : ℝ) / 100 ≤ ∏ r ∈ Qbig, (1 : ℝ) / (1 + δ r) :=
      le_trans (by linarith) (one_sub_sum_le_prod_inv_one_add Qbig δ hδ_nn)
    have hideal_nn : 0 ≤ ∏ r ∈ Qbig, (1 : ℝ) / ((A.queries r).card : ℝ) :=
      Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_right h97 hideal_nn) hprod_ge
  -- Combine Step 2a and Step 2b inside `hreal_lb`.
  have hsum_ge :
      ((98 : ℝ) / 100) * ((97 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal) ≤
        p ^ T.card * ∑ b' : Fin n → Bool, (bernVecPMF n p hp0 hp1 b').toReal *
          ∏ r : Fin q, (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal := by
    rw [Finset.mul_sum]
    calc
      ((98 : ℝ) / 100) * ((97 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal)
        ≤ ((bernVecPMF n p hp0 hp1).toOuterMeasure GoodB).toReal *
            ((97 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal) :=
          mul_le_mul_of_nonneg_right hGoodB_ge
            (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      _ = ∑ b' : Fin n → Bool,
            (if b' ∈ GoodB then (bernVecPMF n p hp0 hp1 b').toReal else 0) *
              ((97 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal) := by
          rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => ?_
          by_cases hb' : b' ∈ GoodB <;> simp [hb']
      _ ≤ ∑ b' : Fin n → Bool,
            p ^ T.card * ((bernVecPMF n p hp0 hp1 b').toReal *
              ∏ r : Fin q, (binOracleStep (overrideTrue T b') (A.queries r) (τ r)).toReal) := by
          refine Finset.sum_le_sum fun b' _ => ?_
          by_cases hb' : b' ∈ GoodB
          · simp only [hb', ↓reduceIte]
            have h := hprod_lb b' hb'
            have hnn : 0 ≤ (bernVecPMF n p hp0 hp1 b').toReal := ENNReal.toReal_nonneg
            nlinarith
          · simp only [hb', ↓reduceIte, zero_mul]
            exact mul_nonneg (pow_nonneg hp0 _)
              (mul_nonneg ENNReal.toReal_nonneg
                (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg))
  have h95 : (95 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal ≤
      ((98 : ℝ) / 100) * ((97 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal) := by
    nlinarith [ENNReal.toReal_nonneg (a := idealBinTranscriptPMF A k τ)]
  exact le_trans h95 (le_trans hsum_ge hreal_lb)

/-- Core indistinguishability lemma: whenever `k ∉ badScales A` and `p ∈ [8^k / n, 8^(k+1) / n]`
with `p ≤ 1`, the real binary transcript distribution `realBinTranscriptPMF A p` is within total
variation distance `1/10` of `idealBinTranscriptPMF A k`. -/
public lemma dist_real_ideal_le {n q : ℕ} (hn : 0 < n) (A : NonAdaptiveCondAlg n q) {k : ℕ}
    (hk : k ∉ badScales A) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp_lb : (8 : ℝ) ^ k / (n : ℝ) ≤ p) (hp_ub : p ≤ (8 : ℝ) ^ (k + 1) / (n : ℝ)) :
    dist (realBinTranscriptPMF A p hp0 hp1) (idealBinTranscriptPMF A k) ≤ 1 / 10 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let sc : Fin q → ℕ := fun r => queryScale n (A.queries r) (A.queries_nonempty r)
  let Qbig : Finset (Fin q) := tvQbig A k
  let Qsmall : Finset (Fin q) := tvQsmall A k
  have hgeom := unblocked_geom_sums A hk
  have hne_k : ∀ r : Fin q, sc r ≠ k := hgeom.1
  have hsum_ubig : ∑ r ∈ Qbig, (1 : ℝ) / (2 : ℝ) ^ (k - sc r - 1) ≤ 1 / 4096 := hgeom.2.1
  have hsum_usmall : ∑ r ∈ Qsmall, (1 : ℝ) / (2 : ℝ) ^ (sc r - k - 1) ≤ 1 / 4096 := hgeom.2.2
  let uBig : Fin q → ℝ := fun r => (2 : ℝ) ^ (k - sc r - 1)
  let uSmall : Fin q → ℝ := fun r => (2 : ℝ) ^ (sc r - k - 1)
  -- Scale inequalities for `r ∈ Qbig` and `r ∈ Qsmall`.
  have hμ_big_lb : ∀ r ∈ Qbig, (uBig r) ^ 3 ≤ p * ((A.queries r).card : ℝ) := by
    intro r hr
    have hlt : sc r < k :=
      by simpa [Qbig, tvQbig] using hr
    have hspec := (queryScale_spec n (A.queries r) (A.queries_nonempty r)).2
    have hspec_r : (n : ℝ) < ((A.queries r).card : ℝ) * (8 : ℝ) ^ (sc r + 1) := by
      exact_mod_cast hspec
    have hcard_lb : (n : ℝ) / (8 : ℝ) ^ (sc r + 1) < ((A.queries r).card : ℝ) :=
      (div_lt_iff₀ (by positivity)).mpr hspec_r
    have h8eq : (8 : ℝ) ^ k / (8 : ℝ) ^ (sc r + 1) = (uBig r) ^ 3 := by
      have hexp : k = (sc r + 1) + (k - sc r - 1) := by omega
      have h82 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      conv_lhs => rw [hexp, pow_add]
      rw [mul_div_cancel_left₀ _ (by positivity), h82, ← pow_mul, mul_comm 3, pow_mul]
    calc
      (uBig r) ^ 3 = ((8 : ℝ) ^ k / (n : ℝ)) * ((n : ℝ) / (8 : ℝ) ^ (sc r + 1)) := by
          rw [← h8eq]; field_simp
      _ ≤ p * ((A.queries r).card : ℝ) :=
          mul_le_mul hp_lb hcard_lb.le (by positivity) hp0
  have hμ_big_ub : ∀ r ∈ Qbig, p * ((A.queries r).card : ℝ) ≤ 64 * (uBig r) ^ 3 := by
    intro r hr
    have hlt : sc r < k :=
      by simpa [Qbig, tvQbig] using hr
    have hspec := (queryScale_spec n (A.queries r) (A.queries_nonempty r)).1
    have hspec_r : ((A.queries r).card : ℝ) * (8 : ℝ) ^ (sc r) ≤ (n : ℝ) := by
      exact_mod_cast hspec
    have hcard_ub : ((A.queries r).card : ℝ) ≤ (n : ℝ) / (8 : ℝ) ^ (sc r) :=
      (le_div_iff₀ (by positivity)).mpr hspec_r
    have h8eq : (8 : ℝ) ^ (k + 1) / (8 : ℝ) ^ (sc r) = 64 * (uBig r) ^ 3 := by
      have hexp : k + 1 = sc r + (k - sc r - 1) + 2 := by omega
      have h82 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      conv_lhs => rw [hexp, pow_add, pow_add]
      rw [mul_assoc, mul_div_cancel_left₀ _ (by positivity), h82, ← pow_mul, mul_comm 3, pow_mul]
      norm_num; ring
    calc
      p * ((A.queries r).card : ℝ)
        ≤ ((8 : ℝ) ^ (k + 1) / (n : ℝ)) * ((n : ℝ) / (8 : ℝ) ^ (sc r)) :=
          mul_le_mul hp_ub hcard_ub (Nat.cast_nonneg _) (by positivity)
      _ = (8 : ℝ) ^ (k + 1) / (8 : ℝ) ^ (sc r) := by field_simp
      _ = 64 * (uBig r) ^ 3 := h8eq
  have hsmall_hit_le : ∀ r ∈ Qsmall, p * ((A.queries r).card : ℝ) ≤ 1 / uSmall r := by
    intro r hr
    have hgt : k < sc r :=
      by simpa [Qsmall, tvQsmall] using hr
    have hspec := (queryScale_spec n (A.queries r) (A.queries_nonempty r)).1
    have hspec_r : ((A.queries r).card : ℝ) * (8 : ℝ) ^ (sc r) ≤ (n : ℝ) := by
      exact_mod_cast hspec
    have hcard_ub : ((A.queries r).card : ℝ) ≤ (n : ℝ) / (8 : ℝ) ^ (sc r) :=
      (le_div_iff₀ (by positivity)).mpr hspec_r
    have h8le : (8 : ℝ) ^ (k + 1) / (8 : ℝ) ^ (sc r) ≤ 1 / uSmall r := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h82 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [h82, ← pow_mul, ← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      omega
    calc
      p * ((A.queries r).card : ℝ)
        ≤ ((8 : ℝ) ^ (k + 1) / (n : ℝ)) * ((n : ℝ) / (8 : ℝ) ^ (sc r)) :=
          mul_le_mul hp_ub hcard_ub (Nat.cast_nonneg _) (by positivity)
      _ = (8 : ℝ) ^ (k + 1) / (8 : ℝ) ^ (sc r) := by field_simp
      _ ≤ 1 / uSmall r := h8le
  -- Set of active elements extracted from a transcript `τ`.
  let activeSet : (Fin q → Option (Fin n)) → Finset (Fin n) := tvActiveSet A k
  let overlapScore : (Fin q → Option (Fin n)) → ℝ := tvOverlapScore A k p
  let GoodT : Set (Fin q → Option (Fin n)) := tvGoodT A k p
  have hbad_coll :
      ((idealBinTranscriptPMF A k).toOuterMeasure
        {τ | ∃ r₁ ∈ Qbig, ∃ r₂ ∈ Qbig, r₁ ≠ r₂ ∧ τ r₁ = τ r₂}).toReal ≤ 1 / 4096 :=
    tv_bad_coll_le A k hp1 hsum_ubig hμ_big_lb
  have hbad_small_hit :
      ((idealBinTranscriptPMF A k).toOuterMeasure
        {τ | ∃ r_s ∈ Qsmall, ¬ Disjoint (A.queries r_s) (activeSet τ)}).toReal ≤ 1 / 4096 :=
    tv_bad_small_hit_le hn A k hsum_ubig hsum_usmall
  have hbad_overlap :
      ((idealBinTranscriptPMF A k).toOuterMeasure {τ | ¬ overlapScore τ ≤ 1 / 50}).toReal ≤
        1 / 50 :=
    tv_bad_overlap_le hn A k hp0 hsum_ubig hμ_big_lb
  have hpointwise : ∀ τ ∈ GoodT,
      (95 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal ≤
        ((realBinTranscriptPMF A p hp0 hp1) τ).toReal :=
    tv_pointwise_ge_ideal A k hp0 hp1 hne_k hsum_ubig hsum_usmall hμ_big_lb hμ_big_ub hsmall_hit_le
  -- Step 3: Conclude `dist (realBinTranscriptPMF A p) (idealBinTranscriptPMF A k) ≤ 1 / 10`.
  rw [dist_comm, dist_eq_sum_filter_lt]
  have hsum_le :
      ∑ τ ∈ Finset.univ.filter (fun τ =>
          ((realBinTranscriptPMF A p hp0 hp1) τ).toReal < ((idealBinTranscriptPMF A k) τ).toReal),
        (((idealBinTranscriptPMF A k) τ).toReal - ((realBinTranscriptPMF A p hp0 hp1) τ).toReal) ≤
      ((idealBinTranscriptPMF A k).toOuterMeasure GoodTᶜ).toReal + (5 : ℝ) / 100 := by
    have hterm : ∀ τ : Fin q → Option (Fin n),
        (if ((realBinTranscriptPMF A p hp0 hp1) τ).toReal < ((idealBinTranscriptPMF A k) τ).toReal
         then ((idealBinTranscriptPMF A k) τ).toReal - ((realBinTranscriptPMF A p hp0 hp1) τ).toReal
         else 0) ≤
        (if τ ∈ GoodTᶜ then ((idealBinTranscriptPMF A k) τ).toReal else 0) +
          (5 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal := by
      intro τ
      by_cases hlt :
          ((realBinTranscriptPMF A p hp0 hp1) τ).toReal < ((idealBinTranscriptPMF A k) τ).toReal
      · simp only [hlt, ↓reduceIte]
        by_cases hG : τ ∈ GoodT
        · have hpt := hpointwise τ hG
          have hnot : τ ∉ GoodTᶜ := fun h => h hG
          simp only [hnot, ↓reduceIte, zero_add]
          linarith
        · have hmem : τ ∈ GoodTᶜ := hG
          simp only [hmem, ↓reduceIte]
          nlinarith [ENNReal.toReal_nonneg (a := realBinTranscriptPMF A p hp0 hp1 τ),
            ENNReal.toReal_nonneg (a := idealBinTranscriptPMF A k τ)]
      · simp only [hlt, ↓reduceIte]
        have h1 : 0 ≤ (if τ ∈ GoodTᶜ then ((idealBinTranscriptPMF A k) τ).toReal else 0) := by
          by_cases h : τ ∈ GoodTᶜ <;> simp [h, ENNReal.toReal_nonneg]
        have h2 : 0 ≤ (5 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal := by
          nlinarith [ENNReal.toReal_nonneg (a := idealBinTranscriptPMF A k τ)]
        linarith
    calc
      ∑ τ ∈ Finset.univ.filter (fun τ =>
          ((realBinTranscriptPMF A p hp0 hp1) τ).toReal < ((idealBinTranscriptPMF A k) τ).toReal),
        (((idealBinTranscriptPMF A k) τ).toReal - ((realBinTranscriptPMF A p hp0 hp1) τ).toReal)
        = ∑ τ : Fin q → Option (Fin n),
            if ((realBinTranscriptPMF A p hp0 hp1) τ).toReal <
                ((idealBinTranscriptPMF A k) τ).toReal
            then ((idealBinTranscriptPMF A k) τ).toReal -
              ((realBinTranscriptPMF A p hp0 hp1) τ).toReal
            else 0 := by rw [Finset.sum_filter]
      _ ≤ ∑ τ : Fin q → Option (Fin n),
            ((if τ ∈ GoodTᶜ then ((idealBinTranscriptPMF A k) τ).toReal else 0) +
              (5 : ℝ) / 100 * ((idealBinTranscriptPMF A k) τ).toReal) :=
            Finset.sum_le_sum fun τ _ => hterm τ
      _ = ((idealBinTranscriptPMF A k).toOuterMeasure GoodTᶜ).toReal +
            (5 : ℝ) / 100 * ∑ τ, ((idealBinTranscriptPMF A k) τ).toReal := by
            rw [Finset.sum_add_distrib, toOuterMeasure_apply_toReal, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun τ _ => ?_
            by_cases h : τ ∈ GoodTᶜ <;> simp [h]
      _ = ((idealBinTranscriptPMF A k).toOuterMeasure GoodTᶜ).toReal + (5 : ℝ) / 100 := by
            rw [sum_toReal, mul_one]
  -- Bound `P_ideal(GoodTᶜ)` by union of the 3 bad events (support complement has mass 0).
  have hGoodT_compl :
      ((idealBinTranscriptPMF A k).toOuterMeasure GoodTᶜ).toReal ≤
        1 / 4096 + 1 / 4096 + 1 / 50 := by
    let E₀ : Set (Fin q → Option (Fin n)) := ((idealBinTranscriptPMF A k).support)ᶜ
    let E₁ : Set (Fin q → Option (Fin n)) := {τ | ∃ r₁ ∈ Qbig, ∃ r₂ ∈ Qbig, r₁ ≠ r₂ ∧ τ r₁ = τ r₂}
    let E₂ : Set (Fin q → Option (Fin n)) :=
      {τ | ∃ r_s ∈ Qsmall, ¬ Disjoint (A.queries r_s) (activeSet τ)}
    let E₃ : Set (Fin q → Option (Fin n)) := {τ | ¬ overlapScore τ ≤ 1 / 50}
    have hsub : GoodTᶜ ⊆ E₀ ∪ E₁ ∪ E₂ ∪ E₃ := by
      intro τ hτ
      simp only [GoodT, tvGoodT, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall] at hτ
      rcases hτ with h0 | ⟨r₁, hr₁, r₂, hr₂, hne, heq⟩ | ⟨r_s, hr_s, hnd⟩ | hov
      · exact Or.inl (Or.inl (Or.inl h0))
      · exact Or.inl (Or.inl (Or.inr ⟨r₁, hr₁, r₂, hr₂, hne, Classical.not_not.mp heq⟩))
      · exact Or.inl (Or.inr ⟨r_s, hr_s, hnd⟩)
      · exact Or.inr hov
    have hE₀ : (idealBinTranscriptPMF A k).toOuterMeasure E₀ = 0 := by
      rw [toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_eq_zero_iff.mpr fun τ => ?_
      by_cases h : τ ∈ (idealBinTranscriptPMF A k).support
      · simp [E₀, h]
      · have h0 : idealBinTranscriptPMF A k τ = 0 := by rwa [PMF.mem_support_iff, not_not] at h
        simp [h0]
    have hle_enn :
        (idealBinTranscriptPMF A k).toOuterMeasure GoodTᶜ ≤
          (idealBinTranscriptPMF A k).toOuterMeasure E₁ +
          (idealBinTranscriptPMF A k).toOuterMeasure E₂ +
          (idealBinTranscriptPMF A k).toOuterMeasure E₃ := by
      have h1 := (idealBinTranscriptPMF A k).toOuterMeasure.mono hsub
      have h2 := MeasureTheory.measure_union_le (μ := (idealBinTranscriptPMF A k).toOuterMeasure)
        (E₀ ∪ E₁ ∪ E₂) E₃
      have h3 := MeasureTheory.measure_union_le (μ := (idealBinTranscriptPMF A k).toOuterMeasure)
        (E₀ ∪ E₁) E₂
      have h4 := MeasureTheory.measure_union_le (μ := (idealBinTranscriptPMF A k).toOuterMeasure)
        E₀ E₁
      rw [hE₀, zero_add] at h4
      exact le_trans h1 (le_trans h2 (add_le_add (le_trans h3 (add_le_add h4 le_rfl)) le_rfl))
    have hne1 := toOuterMeasure_ne_top (idealBinTranscriptPMF A k) E₁
    have hne2 := toOuterMeasure_ne_top (idealBinTranscriptPMF A k) E₂
    have hne3 := toOuterMeasure_ne_top (idealBinTranscriptPMF A k) E₃
    have hle_real :
        ((idealBinTranscriptPMF A k).toOuterMeasure GoodTᶜ).toReal ≤
          ((idealBinTranscriptPMF A k).toOuterMeasure E₁).toReal +
          ((idealBinTranscriptPMF A k).toOuterMeasure E₂).toReal +
          ((idealBinTranscriptPMF A k).toOuterMeasure E₃).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩,
        hne3⟩) hle_enn
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hne3,
        ENNReal.toReal_add hne1 hne2] at h
    linarith
  linarith


end Papers.arxiv_2504_15153
