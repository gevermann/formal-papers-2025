module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, Supratim Shit, "A Simple PTAS
   for Weighted $k$-means and Sensor Coverage", arXiv:2508.06460,
   https://arxiv.org/abs/2508.06460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2508_06460.Defs
public import Papers.arxiv_2508_06460.IrreducibleAnalysis
public import Papers.arxiv_2508_06460.Sampling
public import Papers.arxiv_2508_06460.VirtualMultiset
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Weighted $k$-Means PTAS via Weighted $D^2$-Sampling

This module proves the headline $k$-means PTAS theorems of Akash Pareek and Supratim Shit,
*"A Simple PTAS for Weighted $k$-means and Sensor Coverage"* (`arXiv:2508.06460`) unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Best-of-independent-trials `PMF` combinators (`pmf_toOuterMeasure_toReal_mono`,
  `bestOfTwoPMF`, `bestOfFinPMF`, `bestOfRepeatPMF`)**: Exact `ENNReal` failure-probability
  multiplication and event monotonicity on arbitrary normed spaces (without requiring finiteness
  of `E`).
* **Irreducible weighted $D^2$-sampling PTAS (`jksBranchPMF`, `jksIrreduciblePMF`)**: Using the
  virtual-multiset single-step guarantee `jks_step_progress` from `VirtualMultiset.lean`, each
  trial achieves a `(1 + ε / 20)`-approximation with probability at least `(3 / 4) ^ k`, amplified
  over `2 ^ k` trials to at least `1 - exp (-1)`.
* **Irreducibility reduction (`one_add_eps_div_pow_le`, `exists_irreducible_level`,
  `weightedKMeansPTASPMF`)**: Eliminates the `(k, ε)`-irreducibility hypothesis at accuracy
  `ε' = min (ε / ((1 + ε / 2) * k)) (1 / 2)`.
* **Headline theorems**: Proves **Theorem `thm:thm1`** (`main.tex:966-968`), **Theorem `thm:thm2`**
  (`main.tex:970-972`), **Theorem `thm:mainptaskmeans`** (`main.tex:976-978`), and
  **Theorem `thm:ptaskmeans`** (`main.tex:642-646`) together with an explicit
  `O(n d · 2^{\tilde{O}(k² / ε)})` operation-count bound (`weightedKMeansPTASOps_le_bound`).
-/

public section

namespace Papers.arxiv_2508_06460

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

section GeneralPMFHelpers

/-- For any `PMF α` and event `S : Set α`, `μ.toOuterMeasure S ≤ 1`. -/
private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≤ 1 := by
  calc
    μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ S)
    _ = 1 := by
          rw [PMF.toOuterMeasure_apply]
          simp [μ.tsum_coe]

/-- For any `PMF α` and event `S : Set α`, `μ.toOuterMeasure S ≠ ⊤`. -/
private theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ S)

/-- Complement identity for any `PMF α`: `μ.toOuterMeasure S + μ.toOuterMeasure Sᶜ = 1`. -/
private theorem pmf_toOuterMeasure_add_compl {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S + μ.toOuterMeasure Sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  have hsum :
      (fun a ↦ Set.indicator S (fun x ↦ μ x) a + Set.indicator Sᶜ (fun x ↦ μ x) a) =
        fun a ↦ μ a := by
    funext a
    by_cases ha : a ∈ S <;> simp [ha]
  rw [hsum, μ.tsum_coe]

/-- Real-valued complement identity for any `PMF α`. -/
private theorem pmf_toOuterMeasure_toReal_add_compl {α : Type*} (μ : PMF α) (S : Set α) :
    (μ.toOuterMeasure S).toReal + (μ.toOuterMeasure Sᶜ).toReal = 1 := by
  rw [← ENNReal.toReal_add (pmf_toOuterMeasure_ne_top μ S) (pmf_toOuterMeasure_ne_top μ Sᶜ),
    pmf_toOuterMeasure_add_compl, ENNReal.toReal_one]

/-- Monotonicity of `(μ.toOuterMeasure ·).toReal` on arbitrary types `α`. -/
theorem pmf_toOuterMeasure_toReal_mono {α : Type*} (μ : PMF α) {S T : Set α} (hST : S ⊆ T) :
    (μ.toOuterMeasure S).toReal ≤ (μ.toOuterMeasure T).toReal :=
  ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ T) (μ.toOuterMeasure.mono hST)

/-- Whenever a `PMF α` assigns positive real probability to `S`, `S` meets `μ.support`. -/
private theorem exists_mem_support_of_toOuterMeasure_pos {α : Type*} (μ : PMF α) {S : Set α}
    (hpos : 0 < (μ.toOuterMeasure S).toReal) :
    ∃ a ∈ μ.support, a ∈ S := by
  have hne : μ.toOuterMeasure S ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [PMF.toOuterMeasure_apply] at hne
  by_contra h
  push Not at h
  apply hne
  refine tsum_eq_zero_iff.mpr fun a ↦ ?_
  by_cases ha : a ∈ S
  · have hnsupp : a ∉ μ.support := fun hs ↦ h a hs ha
    simp [Set.indicator_of_mem ha, (PMF.apply_eq_zero_iff μ a).mpr hnsupp]
  · simp [Set.indicator_of_notMem ha]

/-- Positive lower bound `0 < 1 - exp (-1)`. -/
private theorem one_sub_exp_neg_one_pos : (0 : ℝ) < 1 - Real.exp (-1) := by
  have h : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  linarith

end GeneralPMFHelpers

section BestOfCombinators

variable {E : Type*} [NormedAddCommGroup E]

/-- Reindexing centers by `Fin.cast` preserves `weightedCost`. -/
private theorem weightedCost_comp_finCast {P : Finset E} {w : E → ℝ} {a b : ℕ}
    [NeZero a] [NeZero b] (h : a = b) (C : Fin b → E) :
    weightedCost P w (fun j : Fin a ↦ C (Fin.cast h j)) = weightedCost P w C := by
  rw [weightedCost_eq_sum, weightedCost_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_eq_pointDistSq p C
    rw [hj]
    exact pointDistSq_le p (fun i ↦ C (Fin.cast h i)) (Fin.cast h.symm j)
  · obtain ⟨j, hj⟩ := exists_eq_pointDistSq p (fun i ↦ C (Fin.cast h i))
    rw [hj]
    exact pointDistSq_le p C (Fin.cast h j)

/-- Pad a `j`-center tuple (`1 ≤ j ≤ k`) to a `k`-center tuple by duplicating center `0`. -/
noncomputable def padCenters {j k : ℕ} [NeZero j] (C : Fin j → E) : Fin k → E :=
  fun i ↦ if h : i.1 < j then C ⟨i.1, h⟩ else C ⟨0, NeZero.pos j⟩

/-- Padding centers does not increase `weightedCost`. -/
theorem weightedCost_padCenters_le {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {j k : ℕ} [NeZero j] [NeZero k] (hjk : j ≤ k) (C : Fin j → E) :
    weightedCost P w (padCenters (k := k) C) ≤ weightedCost P w C := by
  refine weightedCost_le_of_subset_range hw C (padCenters (k := k) C) fun i ↦ ?_
  refine ⟨⟨i.1, lt_of_lt_of_le i.2 hjk⟩, ?_⟩
  simp [padCenters, i.2]

/-- Deterministic minimum-cost selector between two `k`-center tuples. -/
noncomputable def pickBetter (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k]
    (C₁ C₂ : Fin k → E) : Fin k → E := by
  classical
  exact if weightedCost P w C₁ ≤ weightedCost P w C₂ then C₁ else C₂

/-- Draw independently from `μ₁` and `μ₂` and return the lower-cost `k`-center tuple. -/
noncomputable def bestOfTwoPMF (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k]
    (μ₁ μ₂ : PMF (Fin k → E)) : PMF (Fin k → E) :=
  μ₁.bind fun C₁ ↦ μ₂.map fun C₂ ↦ pickBetter P w C₁ C₂

/-- Every tuple in `(bestOfTwoPMF P w μ₁ μ₂).support` lies in `μ₁.support ∪ μ₂.support`. -/
private theorem bestOfTwoPMF_support {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k]
    (μ₁ μ₂ : PMF (Fin k → E)) {C : Fin k → E}
    (hC : C ∈ (bestOfTwoPMF P w μ₁ μ₂).support) :
    C ∈ μ₁.support ∨ C ∈ μ₂.support := by
  classical
  simp only [bestOfTwoPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hC
  obtain ⟨C₁, hC₁, C₂, hC₂, hEq⟩ := hC
  dsimp [pickBetter] at hEq
  split_ifs at hEq
  · left; exact hEq ▸ hC₁
  · right; exact hEq ▸ hC₂

/-- Exact failure-probability multiplication for `bestOfTwoPMF`:
`P(cost > B) = P₁(cost > B) * P₂(cost > B)`. -/
private theorem bestOfTwoPMF_toOuterMeasure_bad {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k]
    (μ₁ μ₂ : PMF (Fin k → E)) (B : ℝ) :
    (bestOfTwoPMF P w μ₁ μ₂).toOuterMeasure {C | B < weightedCost P w C} =
      μ₁.toOuterMeasure {C | B < weightedCost P w C} *
        μ₂.toOuterMeasure {C | B < weightedCost P w C} := by
  classical
  let Bad : Set (Fin k → E) := {C | B < weightedCost P w C}
  change (bestOfTwoPMF P w μ₁ μ₂).toOuterMeasure Bad =
    μ₁.toOuterMeasure Bad * μ₂.toOuterMeasure Bad
  rw [bestOfTwoPMF, PMF.toOuterMeasure_bind_apply]
  have hstep : ∀ C₁ : Fin k → E,
      μ₁ C₁ * ((μ₂.map (pickBetter P w C₁)).toOuterMeasure Bad) =
        Set.indicator Bad (fun x ↦ μ₁ x) C₁ * μ₂.toOuterMeasure Bad := fun C₁ ↦ by
    rw [PMF.toOuterMeasure_map_apply]
    by_cases h1 : C₁ ∈ Bad
    · have hpre : pickBetter P w C₁ ⁻¹' Bad = Bad := by
        ext C₂
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bad, pickBetter]
        split_ifs with hle
        · exact ⟨fun _ ↦ lt_of_lt_of_le h1 hle, fun _ ↦ h1⟩
        · rfl
      rw [hpre, Set.indicator_of_mem h1]
    · have hpre : pickBetter P w C₁ ⁻¹' Bad = ∅ := by
        ext C₂
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_lt, Bad, pickBetter] at h1 ⊢
        split_ifs with hle
        · exact h1
        · exact le_of_lt (lt_of_lt_of_le (not_le.mp hle) h1)
      simp [hpre, Set.indicator_of_notMem h1]
  simp_rw [hstep, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]

/-- Minimum-cost selector over a nonempty list of independent `PMF (Fin k → E)` distributions. -/
noncomputable def bestOfListPMF (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k] :
    (l : List (PMF (Fin k → E))) → l ≠ [] → PMF (Fin k → E)
  | [], h => absurd rfl h
  | [μ], _ => μ
  | μ :: μ' :: l, _ => bestOfTwoPMF P w μ (bestOfListPMF P w (μ' :: l) (List.cons_ne_nil _ _))

/-- Every tuple in `(bestOfListPMF P w l hl).support` lies in `μ.support` for some `μ ∈ l`. -/
private theorem bestOfListPMF_support {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k] :
    ∀ (l : List (PMF (Fin k → E))) (hl : l ≠ []) {C : Fin k → E},
      C ∈ (bestOfListPMF P w l hl).support → ∃ μ ∈ l, C ∈ μ.support
  | [], hl, _, _ => absurd rfl hl
  | [μ], _, _, hC => ⟨μ, List.mem_singleton_self μ, hC⟩
  | μ :: μ' :: l, _, _, hC => by
      rcases bestOfTwoPMF_support μ _ hC with h1 | h2
      · exact ⟨μ, List.mem_cons_self, h1⟩
      · obtain ⟨ν, hν, hCν⟩ := bestOfListPMF_support (μ' :: l) (List.cons_ne_nil _ _) h2
        exact ⟨ν, List.mem_cons_of_mem μ hν, hCν⟩

/-- Failure probability of `bestOfListPMF` is at most that of every constituent `μ ∈ l`. -/
private theorem bestOfListPMF_toOuterMeasure_bad_le {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k]
    (B : ℝ) :
    ∀ (l : List (PMF (Fin k → E))) (hl : l ≠ []) (μ : PMF (Fin k → E)),
      μ ∈ l →
        (bestOfListPMF P w l hl).toOuterMeasure {C | B < weightedCost P w C} ≤
          μ.toOuterMeasure {C | B < weightedCost P w C}
  | [], hl, _, _ => absurd rfl hl
  | [μ'], _, μ, hmem => by
      rw [List.mem_singleton.mp hmem]
      exact le_rfl
  | μ₁ :: μ₂ :: l, _, μ, hmem => by
      dsimp only [bestOfListPMF]
      rw [bestOfTwoPMF_toOuterMeasure_bad]
      rcases List.mem_cons.mp hmem with rfl | htail
      · calc
          μ.toOuterMeasure {C | B < weightedCost P w C} *
              (bestOfListPMF P w (μ₂ :: l) (List.cons_ne_nil _ _)).toOuterMeasure
                {C | B < weightedCost P w C}
              ≤ μ.toOuterMeasure {C | B < weightedCost P w C} * 1 :=
                mul_le_mul' le_rfl (pmf_toOuterMeasure_le_one _ _)
          _ = μ.toOuterMeasure {C | B < weightedCost P w C} := mul_one _
      · have ih := bestOfListPMF_toOuterMeasure_bad_le (P := P) (w := w) B
          (μ₂ :: l) (List.cons_ne_nil _ _) μ htail
        calc
          μ₁.toOuterMeasure {C | B < weightedCost P w C} *
              (bestOfListPMF P w (μ₂ :: l) (List.cons_ne_nil _ _)).toOuterMeasure
                {C | B < weightedCost P w C}
              ≤ 1 * μ.toOuterMeasure {C | B < weightedCost P w C} :=
                mul_le_mul' (pmf_toOuterMeasure_le_one _ _) ih
          _ = μ.toOuterMeasure {C | B < weightedCost P w C} := one_mul _

/-- Minimum-cost selector over a finite nonempty indexed family `μ : ι → PMF (Fin k → E)`. -/
noncomputable def bestOfFinPMF {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k] (μ : ι → PMF (Fin k → E)) : PMF (Fin k → E) :=
  bestOfListPMF P w (Finset.univ.toList.map μ) <| by
    intro h
    have hemp : Finset.univ.toList = [] := List.map_eq_nil_iff.mp h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hmem : i₀ ∈ Finset.univ.toList := Finset.mem_toList.mpr (Finset.mem_univ i₀)
    rw [hemp] at hmem
    exact List.not_mem_nil hmem

/-- Every tuple in `(bestOfFinPMF P w μ).support` lies in `(μ i).support` for some `i : ι`. -/
private theorem bestOfFinPMF_support {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k] (μ : ι → PMF (Fin k → E)) {C : Fin k → E}
    (hC : C ∈ (bestOfFinPMF P w μ).support) :
    ∃ i : ι, C ∈ (μ i).support := by
  obtain ⟨ν, hν, hCν⟩ := bestOfListPMF_support _ _ hC
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hν
  exact ⟨i, hCν⟩

/-- Success probability of `bestOfFinPMF` is at least that of any single coordinate `μ i₀`. -/
private theorem bestOfFinPMF_toOuterMeasure_good_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k] (μ : ι → PMF (Fin k → E)) (i₀ : ι) (B : ℝ) :
    ((μ i₀).toOuterMeasure {C | weightedCost P w C ≤ B}).toReal ≤
      ((bestOfFinPMF P w μ).toOuterMeasure {C | weightedCost P w C ≤ B}).toReal := by
  have hcompl : ({C : Fin k → E | weightedCost P w C ≤ B})ᶜ =
      {C : Fin k → E | B < weightedCost P w C} := by
    ext C; simp [not_le]
  have hmem : μ i₀ ∈ Finset.univ.toList.map μ :=
    List.mem_map.mpr ⟨i₀, Finset.mem_toList.mpr (Finset.mem_univ i₀), rfl⟩
  have hbad_le :
      ((bestOfFinPMF P w μ).toOuterMeasure {C | B < weightedCost P w C}).toReal ≤
        ((μ i₀).toOuterMeasure {C | B < weightedCost P w C}).toReal :=
    ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      (bestOfListPMF_toOuterMeasure_bad_le B _ _ (μ i₀) hmem)
  have h1 := pmf_toOuterMeasure_toReal_add_compl (bestOfFinPMF P w μ)
    {C | weightedCost P w C ≤ B}
  have h2 := pmf_toOuterMeasure_toReal_add_compl (μ i₀) {C | weightedCost P w C ≤ B}
  rw [hcompl] at h1 h2
  linarith

/-- Independent repetition of a single `PMF (Fin k → E)` `T ≥ 1` times, returning the lowest-cost
outcome. -/
noncomputable def bestOfRepeatPMF (P : Finset E) (w : E → ℝ) {k : ℕ} [NeZero k]
    (μ : PMF (Fin k → E)) : (T : ℕ) → 0 < T → PMF (Fin k → E)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => μ
  | T + 2, _ => bestOfTwoPMF P w μ (bestOfRepeatPMF P w μ (T + 1) (Nat.succ_pos T))

/-- Exact failure-probability power law for `bestOfRepeatPMF`:
`P(cost > B) = P₁(cost > B) ^ T`. -/
private theorem bestOfRepeatPMF_toOuterMeasure_bad {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k]
    (μ : PMF (Fin k → E)) (B : ℝ) :
    ∀ (T : ℕ) (hT : 0 < T),
      (bestOfRepeatPMF P w μ T hT).toOuterMeasure {C | B < weightedCost P w C} =
        (μ.toOuterMeasure {C | B < weightedCost P w C}) ^ T
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp [bestOfRepeatPMF]
  | T + 2, _ => by
      dsimp only [bestOfRepeatPMF]
      rw [bestOfTwoPMF_toOuterMeasure_bad,
        bestOfRepeatPMF_toOuterMeasure_bad μ B (T + 1) (Nat.succ_pos T), ← pow_succ']

/-- Amplification lemma: repeating `μ` independently `T ≥ 1` times and keeping the minimum-cost
tuple boosts single-trial success probability `p ∈ [0, 1]` to at least `1 - exp (-T * p)`. -/
private theorem bestOfRepeatPMF_amplification {P : Finset E} {w : E → ℝ} {k : ℕ} [NeZero k]
    (μ : PMF (Fin k → E)) {B p : ℝ} (hp1 : p ≤ 1) (T : ℕ) (hT : 0 < T)
    (hsingle : p ≤ (μ.toOuterMeasure {C | weightedCost P w C ≤ B}).toReal) :
    1 - Real.exp (-(T : ℝ) * p) ≤
      ((bestOfRepeatPMF P w μ T hT).toOuterMeasure {C | weightedCost P w C ≤ B}).toReal := by
  have hcompl : ({C : Fin k → E | weightedCost P w C ≤ B})ᶜ =
      {C : Fin k → E | B < weightedCost P w C} := by
    ext C; simp [not_le]
  have hbad_pow :
      ((bestOfRepeatPMF P w μ T hT).toOuterMeasure {C | B < weightedCost P w C}).toReal =
        ((μ.toOuterMeasure {C | B < weightedCost P w C}).toReal) ^ T := by
    rw [bestOfRepeatPMF_toOuterMeasure_bad, ENNReal.toReal_pow]
  have hfail1 : (μ.toOuterMeasure {C | B < weightedCost P w C}).toReal ≤ 1 - p := by
    have hadd := pmf_toOuterMeasure_toReal_add_compl μ {C | weightedCost P w C ≤ B}
    rw [hcompl] at hadd
    linarith
  have hexp : (1 - p) ^ T ≤ Real.exp (-(T : ℝ) * p) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc
      (1 - p) ^ T ≤ (Real.exp (-p)) ^ T := pow_le_pow_left₀ (by linarith) h1 T
      _ = Real.exp ((T : ℝ) * (-p)) := (Real.exp_nat_mul (-p) T).symm
      _ = Real.exp (-(T : ℝ) * p) := by ring_nf
  have hbad_le :
      ((bestOfRepeatPMF P w μ T hT).toOuterMeasure {C | B < weightedCost P w C}).toReal ≤
        Real.exp (-(T : ℝ) * p) := by
    rw [hbad_pow]
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hfail1 T).trans hexp
  have hadd := pmf_toOuterMeasure_toReal_add_compl (bestOfRepeatPMF P w μ T hT)
    {C | weightedCost P w C ≤ B}
  rw [hcompl] at hadd
  linarith

end BestOfCombinators

section JKSAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Recursive branching-tree weighted $D^2$-sampling algorithm for irreducible weighted $k$-means:
at each remaining step `rem`, draws `N` samples via `jksStepSamplePMF`, branches over all
`σ : Fin M → Fin N ⊕ Fin m` candidate unweighted means, and retains the minimum-cost `k`-center
tuple via `bestOfFinPMF`. -/
noncomputable def jksBranchPMF (P : Finset E) (w : E → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    (N M : ℕ) [NeZero N] :
    (rem m : ℕ) → (Fin m → E) → [NeZero (m + rem)] → PMF (Fin (m + rem) → E)
  | 0, m, C, _ => PMF.pure C
  | rem + 1, m, C, hne =>
      have : NeZero (m + 1 + rem) := ⟨by have := hne.out; omega⟩
      have : Nonempty (Fin M → Fin N ⊕ Fin m) := ⟨fun _ ↦ Sum.inl ⟨0, NeZero.pos N⟩⟩
      (pi (fun _ : Fin N ↦ jksStepSamplePMF P w hw hW m C)).bind fun S ↦
        bestOfFinPMF P w fun σ : Fin M → Fin N ⊕ Fin m ↦
          (jksBranchPMF P w hw hW N M rem (m + 1) (Fin.snoc C (evalCandidate S C σ))).map
            (fun C' j ↦ C' (Fin.cast (by omega) j))

/-- Every tuple in the support of `jksBranchPMF` extends the prefix `C`. -/
private theorem jksBranchPMF_support_extends (P : Finset E) (w : E → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    (N M : ℕ) [NeZero N] :
    ∀ (rem m : ℕ) (C : Fin m → E) [NeZero (m + rem)] (C' : Fin (m + rem) → E),
      C' ∈ (jksBranchPMF P w hw hW N M rem m C).support →
        ∀ i : Fin m, ∃ j : Fin (m + rem), C' j = C i
  | 0, m, C, _, C', hC', i => by
      simp only [jksBranchPMF, PMF.support_pure, Set.mem_singleton_iff] at hC'
      exact ⟨i, by rw [hC']⟩
  | rem + 1, m, C, hne, C', hC', i => by
      have : NeZero (m + 1 + rem) := ⟨by have := hne.out; omega⟩
      have : Nonempty (Fin M → Fin N ⊕ Fin m) := ⟨fun _ ↦ Sum.inl ⟨0, NeZero.pos N⟩⟩
      simp only [jksBranchPMF, PMF.mem_support_bind_iff] at hC'
      obtain ⟨S, _, hC'supp⟩ := hC'
      obtain ⟨σ₀, hσ₀⟩ := bestOfFinPMF_support _ hC'supp
      rw [PMF.mem_support_map_iff] at hσ₀
      obtain ⟨C'', hC''supp, rfl⟩ := hσ₀
      obtain ⟨j, hj⟩ := jksBranchPMF_support_extends P w hw hW N M rem (m + 1)
        (Fin.snoc C (evalCandidate S C σ₀)) C'' hC''supp i.castSucc
      refine ⟨Fin.cast (by omega) j, ?_⟩
      simpa [Fin.snoc_castSucc] using hj

/-- Inductive step combiner for `jksBranchPMF`: combines a `3 / 4` single-step hit probability
with a `(3 / 4) ^ rem` continuation guarantee on the successful branch. -/
private theorem jksBranchPMF_step_combine {P : Finset E} {w : E → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    {N M rem m : ℕ} [NeZero N] [NeZero (m + (rem + 1))] (C : Fin m → E) (B : ℝ)
    (GoodS : Set (Fin N → {p // p ∈ P}))
    (hstep : (3 / 4 : ℝ) ≤
      ((pi (fun _ : Fin N ↦ jksStepSamplePMF P w hw hW m C)).toOuterMeasure GoodS).toReal)
    (hcont : ∀ S ∈ GoodS, ∃ σ₀ : Fin M → Fin N ⊕ Fin m,
      have : NeZero (m + 1 + rem) := ⟨by have := NeZero.ne (m + (rem + 1)); omega⟩
      (3 / 4 : ℝ) ^ rem ≤
        ((jksBranchPMF P w hw hW N M rem (m + 1) (Fin.snoc C (evalCandidate S C σ₀))).toOuterMeasure
          {C' | weightedCost P w C' ≤ B}).toReal) :
    (3 / 4 : ℝ) ^ (rem + 1) ≤
      ((jksBranchPMF P w hw hW N M (rem + 1) m C).toOuterMeasure
        {C_out | weightedCost P w C_out ≤ B}).toReal := by
  classical
  have hne1 : NeZero (m + 1 + rem) := ⟨by have := NeZero.ne (m + (rem + 1)); omega⟩
  have hnon : Nonempty (Fin M → Fin N ⊕ Fin m) := ⟨fun _ ↦ Sum.inl ⟨0, NeZero.pos N⟩⟩
  let Target : Set (Fin (m + (rem + 1)) → E) := {C_out | weightedCost P w C_out ≤ B}
  let pS := pi (fun _ : Fin N ↦ jksStepSamplePMF P w hw hW m C)
  let branchPMF (S : Fin N → {p // p ∈ P}) : PMF (Fin (m + (rem + 1)) → E) :=
    bestOfFinPMF P w fun σ : Fin M → Fin N ⊕ Fin m ↦
      (jksBranchPMF P w hw hW N M rem (m + 1) (Fin.snoc C (evalCandidate S C σ))).map
        (fun C' j ↦ C' (Fin.cast (by omega) j))
  have hbranch : ∀ S ∈ GoodS,
      (3 / 4 : ℝ) ^ rem ≤ ((branchPMF S).toOuterMeasure Target).toReal := by
    intro S hS
    obtain ⟨σ₀, hσ₀⟩ := hcont S hS
    have hmap_eq :
        (((jksBranchPMF P w hw hW N M rem (m + 1) (Fin.snoc C (evalCandidate S C σ₀))).map
          (fun C' j ↦ C' (Fin.cast (by omega) j))).toOuterMeasure Target).toReal =
        ((jksBranchPMF P w hw hW N M rem (m + 1)
            (Fin.snoc C (evalCandidate S C σ₀))).toOuterMeasure
          {C' | weightedCost P w C' ≤ B}).toReal := by
      rw [PMF.toOuterMeasure_map_apply]
      congr 2
      ext C'
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Target, weightedCost_comp_finCast]
    have hbest := bestOfFinPMF_toOuterMeasure_good_ge (P := P) (w := w)
      (fun σ : Fin M → Fin N ⊕ Fin m ↦
        (jksBranchPMF P w hw hW N M rem (m + 1) (Fin.snoc C (evalCandidate S C σ))).map
          (fun C' (j : Fin (m + (rem + 1))) ↦ C' (Fin.cast (by omega) j))) σ₀ B
    exact (hσ₀.trans (le_of_eq hmap_eq.symm)).trans hbest
  have hbind_eq :
      ((jksBranchPMF P w hw hW N M (rem + 1) m C).toOuterMeasure Target).toReal =
        ∑ S : Fin N → {p // p ∈ P},
          (pS S).toReal * ((branchPMF S).toOuterMeasure Target).toReal := by
    have hdef : jksBranchPMF P w hw hW N M (rem + 1) m C = pS.bind branchPMF := rfl
    rw [hdef, PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun S _ ↦ ENNReal.toReal_mul
    · intro S _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top pS S) (pmf_toOuterMeasure_ne_top _ _)
  rw [hbind_eq]
  calc
    (3 / 4 : ℝ) ^ (rem + 1) = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ rem := by ring
    _ ≤ (pS.toOuterMeasure GoodS).toReal * (3 / 4 : ℝ) ^ rem :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
    _ = ∑ S : Fin N → {p // p ∈ P},
          if S ∈ GoodS then (pS S).toReal * (3 / 4 : ℝ) ^ rem else 0 := by
          rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
    _ ≤ ∑ S : Fin N → {p // p ∈ P},
          (pS S).toReal * ((branchPMF S).toOuterMeasure Target).toReal := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          by_cases hS : S ∈ GoodS
          · simp only [hS, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (hbranch S hS) ENNReal.toReal_nonneg
          · simp only [hS, ↓reduceIte]
            exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Inductive invariant preservation for `jksBranchPMF` under `(k, ε)`-irreducibility
(`0 < ε ≤ 1 / 2`): if `C : Fin m → E` approximates `m` optimal clusters in `M'` within factor
`1 + ε / 20`, then `jksBranchPMF` completes `C` to a `k`-center tuple of cost at most
`(1 + ε / 20) * optWeightedCost P w k` with probability at least `(3 / 4) ^ rem`. -/
private theorem jksBranchPMF_success_prob {P : Finset E} {w : E → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    {k : ℕ} [NeZero k] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hirr : IsWeightedIrreducible P w k ε) (oc : OptimalClustering P w k) :
    let N := jksN k ε
    let M := jksM ε
    have : NeZero N := ⟨(jksN_pos k ε).ne'⟩
    ∀ (rem m : ℕ) (hmk : m + rem = k) (C : Fin m → E) (M' : Finset (Fin k)),
      M'.card = m →
      (∀ l ∈ M', ∃ i : Fin m,
        weightedCostOne (oc.cluster l) w (C i) ≤
          (1 + ε / 20) * weightedCostOne (oc.cluster l) w (oc.centroid l)) →
      have : NeZero (m + rem) := ⟨by rw [hmk]; exact NeZero.ne k⟩
      (3 / 4 : ℝ) ^ rem ≤
        ((jksBranchPMF P w hw hW N M rem m C).toOuterMeasure
          {C_out : Fin (m + rem) → E |
            weightedCost P w C_out ≤ (1 + ε / 20) * optWeightedCost P w k}).toReal := by
  classical
  intro N M hN
  have hk2 : 2 ≤ k := hirr.two_le
  have hk1 : 1 ≤ k := by omega
  intro rem
  induction rem with
  | zero =>
    intro m hmk C M' hM'card hinv hne
    have hM'univ : M' = Finset.univ := Finset.eq_univ_of_card M' (by simp [hM'card]; omega)
    have hcost : weightedCost P w C ≤ (1 + ε / 20) * optWeightedCost P w k := by
      rw [← oc.sum_weightedCost_eq, ← oc.sum_weightedCostOne_centroid, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hlM : l ∈ M' := hM'univ ▸ Finset.mem_univ l
      obtain ⟨i, hi⟩ := hinv l hlM
      exact (weightedCost_le_weightedCostOne
        (fun p hp ↦ hw p (oc.cluster_subset l hp)) C i).trans hi
    simp [jksBranchPMF, PMF.toOuterMeasure_pure_apply, hcost]
  | succ rem ih =>
    intro m hmk C M' hM'card hinv hne
    cases m with
    | zero =>
      obtain ⟨m₀, _, hm₀max⟩ :=
        Finset.exists_max_image Finset.univ (fun l : Fin k ↦ oc.weight l) Finset.univ_nonempty
      have hshare : (1 : ℝ) / k ≤ oc.weight m₀ / weightedWeight P w := by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
        rw [div_le_div_iff₀ hkpos hW, one_mul, ← oc.sum_weight_eq]
        calc
          ∑ l : Fin k, oc.weight l ≤ ∑ _l : Fin k, oc.weight m₀ :=
            Finset.sum_le_sum fun l _ ↦ hm₀max l (Finset.mem_univ l)
          _ = oc.weight m₀ * (k : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      have hWm₀ : 0 < oc.weight m₀ := by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
        have h1 : 0 < (1 : ℝ) / k := by positivity
        exact (div_pos_iff_of_pos_right hW).mp (lt_of_lt_of_le h1 hshare)
      have hstep := jks_step_progress (oc.cluster_subset m₀) hw hW
        (by rwa [← oc.weight_eq m₀]) hk1 hε0 hε1 0 C (by simpa [oc.weight_eq] using hshare)
      have hM'empty : M' = ∅ := Finset.card_eq_zero.mp hM'card
      refine jksBranchPMF_step_combine hw hW C ((1 + ε / 20) * optWeightedCost P w k) _ hstep ?_
      intro S ⟨σ₀, hσ₀⟩
      refine ⟨σ₀, ?_⟩
      have hM'1 : (insert m₀ M').card = 1 := by simp [hM'empty]
      let C1 : Fin 1 → E := Fin.snoc C (evalCandidate S C σ₀)
      have hinv1 : ∀ l ∈ insert m₀ M', ∃ i : Fin 1,
          weightedCostOne (oc.cluster l) w (C1 i) ≤
            (1 + ε / 20) * weightedCostOne (oc.cluster l) w (oc.centroid l) := by
        intro l hl
        rw [hM'empty] at hl
        have hl' : l = m₀ := Finset.mem_singleton.mp hl
        subst hl'
        refine ⟨0, ?_⟩
        simpa [C1, Fin.snoc, oc.centroid_eq] using hσ₀
      exact ih 1 (by omega) C1 (insert m₀ M') hM'1 hinv1
    | succ m' =>
      by_cases hC0 : weightedCost P w C = 0
      · have hprob1 :
            ((jksBranchPMF P w hw hW N M (rem + 1) (m' + 1) C).toOuterMeasure
              {C_out | weightedCost P w C_out ≤ (1 + ε / 20) * optWeightedCost P w k}).toReal =
              1 := by
          have hbad0 :
              (jksBranchPMF P w hw hW N M (rem + 1) (m' + 1) C).toOuterMeasure
                ({C_out | weightedCost P w C_out ≤ (1 + ε / 20) * optWeightedCost P w k})ᶜ = 0 := by
            rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
            intro C_out
            by_cases hsupp : C_out ∈ (jksBranchPMF P w hw hW N M (rem + 1) (m' + 1) C).support
            · have hext := jksBranchPMF_support_extends P w hw hW N M (rem + 1) (m' + 1) C C_out
                hsupp
              have hle : weightedCost P w C_out ≤ weightedCost P w C :=
                weightedCost_le_of_subset_range hw C C_out hext
              have hoptnn : 0 ≤ optWeightedCost P w k := optWeightedCost_nonneg hw k
              have hmem : C_out ∈ {C_out |
                  weightedCost P w C_out ≤ (1 + ε / 20) * optWeightedCost P w k} := by
                change weightedCost P w C_out ≤ (1 + ε / 20) * optWeightedCost P w k
                nlinarith
              simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
            · by_cases hmem : C_out ∈
                  ({C_out | weightedCost P w C_out ≤ (1 + ε / 20) * optWeightedCost P w k})ᶜ
              · simp [Set.indicator_of_mem hmem, (PMF.apply_eq_zero_iff _ _).mpr hsupp]
              · simp [Set.indicator_of_notMem hmem]
          have hadd := pmf_toOuterMeasure_toReal_add_compl
            (jksBranchPMF P w hw hW N M (rem + 1) (m' + 1) C)
            {C_out | weightedCost P w C_out ≤ (1 + ε / 20) * optWeightedCost P w k}
          rw [hbad0, ENNReal.toReal_zero, add_zero] at hadd
          exact hadd
        rw [hprob1]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      · have hCpos : 0 < weightedCost P w C :=
          lt_of_le_of_ne (weightedCost_nonneg hw C) (Ne.symm hC0)
        have hM'compl : M'ᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have h1 := Finset.card_add_card_compl M'
          rw [hemp, Finset.card_empty, add_zero, Fintype.card_fin] at h1
          omega
        have hinvC : ∀ l ∈ M', weightedCost (oc.cluster l) w C ≤
            (1 + ε / 20) * weightedCostOne (oc.cluster l) w (oc.centroid l) := fun l hl ↦ by
          obtain ⟨i, hi⟩ := hinv l hl
          exact (weightedCost_le_weightedCostOne
            (fun p hp ↦ hw p (oc.cluster_subset l hp)) C i).trans hi
        obtain ⟨mᵢ, hmᵢ, hshare⟩ := exists_uncovered_cluster_ge_eps_div_two_k hw hε0.le
          (by linarith : ε ≤ 9 / 10) hirr oc (by omega : m' + 1 ≤ k - 1) C hCpos M' hM'compl hinvC
        have hWmᵢ : 0 < oc.weight mᵢ := by
          by_contra hle
          have hW0 : oc.weight mᵢ = 0 := by
            rw [oc.weight_eq mᵢ] at hle ⊢
            exact le_antisymm (not_lt.mp hle)
              (weightedWeight_nonneg fun p hp ↦ hw p (oc.cluster_subset mᵢ hp))
          have hzero : weightedCost (oc.cluster mᵢ) w C = 0 := by
            rw [weightedCost_eq_sum]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            rw [oc.weight_eq, weightedWeight_eq_sum] at hW0
            have hwp0 : w p = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
                hw q (oc.cluster_subset mᵢ hq)).mp hW0 p hp
            simp [hwp0]
          rw [hzero, zero_div] at hshare
          have : 0 < ε / (2 * k) := by positivity
          linarith
        have hstep := jks_step_progress (oc.cluster_subset mᵢ) hw hW
          (by rwa [← oc.weight_eq mᵢ]) hk1 hε0 hε1 (m' + 1) C ⟨hCpos, hshare⟩
        have hmᵢ_not : mᵢ ∉ M' := Finset.mem_compl.mp hmᵢ
        refine jksBranchPMF_step_combine hw hW C ((1 + ε / 20) * optWeightedCost P w k) _ hstep ?_
        intro S ⟨σ₀, hσ₀⟩
        refine ⟨σ₀, ?_⟩
        have hM'1 : (insert mᵢ M').card = m' + 2 := by
          rw [Finset.card_insert_of_notMem hmᵢ_not, hM'card]
        let Cnext : Fin (m' + 2) → E := Fin.snoc C (evalCandidate S C σ₀)
        have hinv1 : ∀ l ∈ insert mᵢ M', ∃ i : Fin (m' + 2),
            weightedCostOne (oc.cluster l) w (Cnext i) ≤
              (1 + ε / 20) * weightedCostOne (oc.cluster l) w (oc.centroid l) := by
          intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hlM
          · refine ⟨Fin.last (m' + 1), ?_⟩
            simpa [Cnext, Fin.snoc_last, oc.centroid_eq] using hσ₀
          · obtain ⟨i, hi⟩ := hinv l hlM
            refine ⟨i.castSucc, ?_⟩
            simpa [Cnext, Fin.snoc_castSucc] using hi
        exact ih (m' + 2) (by omega) Cnext (insert mᵢ M') hM'1 hinv1

/-- Amplified irreducible weighted $D^2$-sampling PTAS: runs `2 ^ k` independent trials of
`jksBranchPMF` and returns the minimum-cost `k`-center tuple. -/
noncomputable def jksIrreduciblePMF (P : Finset E) (w : E → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    (k : ℕ) [NeZero k] (ε : ℝ) : PMF (Fin k → E) :=
  let N := jksN k ε
  let M := jksM ε
  have : NeZero N := ⟨(jksN_pos k ε).ne'⟩
  have : NeZero (0 + k) := ⟨by simpa using NeZero.ne k⟩
  let single : PMF (Fin k → E) :=
    (jksBranchPMF P w hw hW N M k 0 Fin.elim0).map (fun C j ↦ C (Fin.cast (by omega) j))
  bestOfRepeatPMF P w single (2 ^ k) (Nat.two_pow_pos k)

/-- Irreducible weighted $D^2$-sampling PTAS guarantee: for any `(k, ε)`-irreducible `(P, w)` with
`0 < ε ≤ 1 / 2`, `jksIrreduciblePMF` achieves a `(1 + ε)`-approximation with probability at least
`1 - exp (-1)`. -/
theorem jksIrreduciblePMF_approx {P : Finset E} {w : E → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    {k : ℕ} [NeZero k] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hirr : IsWeightedIrreducible P w k ε) :
    1 - Real.exp (-1) ≤
      ((jksIrreduciblePMF P w hw hW k ε).toOuterMeasure
        {C : Fin k → E | weightedCost P w C ≤ (1 + ε) * optWeightedCost P w k}).toReal := by
  classical
  obtain ⟨oc⟩ := exists_optimalClustering P w hw k
  have hne0k : NeZero (0 + k) := ⟨by simpa using NeZero.ne k⟩
  have hN : NeZero (jksN k ε) := ⟨(jksN_pos k ε).ne'⟩
  have hbranch := jksBranchPMF_success_prob hw hW hε0 hε1 hirr oc k 0 (by omega) Fin.elim0 ∅
    Finset.card_empty (fun _ h ↦ absurd h (Finset.notMem_empty _))
  let single : PMF (Fin k → E) :=
    (jksBranchPMF P w hw hW (jksN k ε) (jksM ε) k 0 Fin.elim0).map
      (fun C j ↦ C (Fin.cast (by omega) j))
  have hsingle_ge : (1 / 2 : ℝ) ^ k ≤
      (single.toOuterMeasure
        {C : Fin k → E | weightedCost P w C ≤ (1 + ε) * optWeightedCost P w k}).toReal := by
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hmap_le :
        ((jksBranchPMF P w hw hW (jksN k ε) (jksM ε) k 0 Fin.elim0).toOuterMeasure
          {C_out : Fin (0 + k) → E |
            weightedCost P w C_out ≤ (1 + ε / 20) * optWeightedCost P w k}).toReal ≤
        (single.toOuterMeasure
          {C : Fin k → E | weightedCost P w C ≤ (1 + ε) * optWeightedCost P w k}).toReal := by
      dsimp only [single]
      rw [PMF.toOuterMeasure_map_apply]
      refine pmf_toOuterMeasure_toReal_mono _ fun C_out h1 ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, weightedCost_comp_finCast] at h1 ⊢
      have hoptnn : 0 ≤ optWeightedCost P w k := optWeightedCost_nonneg hw k
      nlinarith
    exact hpow_le.trans (hbranch.trans hmap_le)
  have hamp := bestOfRepeatPMF_amplification single
    (p := (1 / 2 : ℝ) ^ k) (pow_le_one₀ (by norm_num) (by norm_num)) (2 ^ k) (Nat.two_pow_pos k)
    hsingle_ge
  have hprod1 : -((2 ^ k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k = -1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, neg_mul,
      mul_inv_cancel₀ (pow_ne_zero k (by norm_num))]
  rw [hprod1] at hamp
  exact hamp

/-- **Irreducibility reduction exponent inequality**: for all `ε ≥ 0` and `k ≥ 1`,
`(1 + ε / ((1 + ε / 2) * k)) ^ k ≤ 1 + ε`. -/
theorem one_add_eps_div_pow_le {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    (1 + ε / ((1 + ε / 2) * k)) ^ k ≤ 1 + ε := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h1 : 1 + ε / ((1 + ε / 2) * k) ≤ Real.exp (ε / ((1 + ε / 2) * k)) := by
    linarith [Real.add_one_le_exp (ε / ((1 + ε / 2) * k))]
  have hpow : (1 + ε / ((1 + ε / 2) * k)) ^ k ≤ Real.exp (ε / (1 + ε / 2)) := by
    calc
      (1 + ε / ((1 + ε / 2) * k)) ^ k
          ≤ (Real.exp (ε / ((1 + ε / 2) * k))) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp ((k : ℝ) * (ε / ((1 + ε / 2) * k))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (ε / (1 + ε / 2)) := by
            congr 1
            field_simp [hkpos.ne']
  have hlog : ε / (1 + ε / 2) ≤ Real.log (1 + ε) := by
    have hle := Real.le_log_one_add_of_nonneg hε
    have heq : 2 * ε / (ε + 2) = ε / (1 + ε / 2) := by
      have hpos1 : (0 : ℝ) < ε + 2 := by linarith
      have hpos2 : (0 : ℝ) < 1 + ε / 2 := by linarith
      field_simp [hpos1.ne', hpos2.ne']
      ring
    rwa [heq] at hle
  calc
    (1 + ε / ((1 + ε / 2) * k)) ^ k ≤ Real.exp (ε / (1 + ε / 2)) := hpow
    _ ≤ Real.exp (Real.log (1 + ε)) := Real.exp_le_exp.mpr hlog
    _ = 1 + ε := Real.exp_log (by linarith)

omit [InnerProductSpace ℝ E] in
/-- Irreducibility reduction: for any `(P, w)`, `k ≥ 1`, and `ε' > 0`, there exists `j ∈ {1,…,k}`
such that `Δ_j^w(P) ≤ (1 + ε')^(k - j) Δ_k^w(P)` and either `j = 1` or `(P, w)` is
`(j, ε')`-irreducible. -/
theorem exists_irreducible_level (P : Finset E) (w : E → ℝ)
    (k : ℕ) [NeZero k] {ε' : ℝ} (hε' : 0 < ε') :
    ∃ j : ℕ, ∃ _ : 1 ≤ j, ∃ _ : j ≤ k,
      have : NeZero j := ⟨by omega⟩
      optWeightedCost P w j ≤ (1 + ε') ^ (k - j) * optWeightedCost P w k ∧
        (j = 1 ∨ IsWeightedIrreducible P w j ε') := by
  suffices h : ∀ n : ℕ, 1 ≤ n →
      ∃ j : ℕ, ∃ _ : 1 ≤ j, ∃ _ : j ≤ n,
        have : NeZero j := ⟨by omega⟩
        have : NeZero n := ⟨by omega⟩
        optWeightedCost P w j ≤ (1 + ε') ^ (n - j) * optWeightedCost P w n ∧
          (j = 1 ∨ IsWeightedIrreducible P w j ε') by
    obtain ⟨j, hj1, hjk, hbound, hdisj⟩ := h k (Nat.succ_le_of_lt (NeZero.pos k))
    exact ⟨j, hj1, hjk, hbound, hdisj⟩
  intro n
  induction n with
  | zero => intro h0; omega
  | succ k' ih =>
    intro _
    cases k' with
    | zero =>
      refine ⟨1, le_rfl, le_rfl, ?_, Or.inl rfl⟩
      simp
    | succ k'' =>
      have hk2 : 2 ≤ k'' + 2 := by omega
      have hne_prev : NeZero (k'' + 1) := ⟨by omega⟩
      have hne_curr : NeZero (k'' + 2) := ⟨by omega⟩
      by_cases hirr : IsWeightedIrreducible P w (k'' + 2) ε'
      · refine ⟨k'' + 2, by omega, le_rfl, ?_, Or.inr hirr⟩
        simp
      · have hlt : optWeightedCost P w (k'' + 1) < (1 + ε') * optWeightedCost P w (k'' + 2) := by
          have : NeZero (k'' + 2 - 1) := hne_prev
          rw [isWeightedIrreducible_iff P w hk2 ε'] at hirr
          simpa using not_le.mp hirr
        obtain ⟨j, hj1, hjk', hbound, hdisj⟩ := ih (by omega)
        have hnej : NeZero j := ⟨by omega⟩
        refine ⟨j, hj1, by omega, ?_, hdisj⟩
        have hexp : k'' + 2 - j = (k'' + 1 - j) + 1 := by omega
        rw [hexp, pow_succ, mul_assoc]
        exact hbound.trans (mul_le_mul_of_nonneg_left hlt.le (by positivity))

/-- General weighted $k$-means PTAS `PMF` (without irreducibility): runs the exact 1-means
centroid at `j = 1` and `jksIrreduciblePMF` at each `j ∈ {2, …, k}` with reduced parameter
`ε' = min (ε / ((1 + ε / 2) * k)) (1 / 2)`, pads to `k` centers, and selects the best tuple via
`bestOfFinPMF`. -/
noncomputable def weightedKMeansPTASPMF (P : Finset E) (w : E → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    (k : ℕ) [NeZero k] (ε : ℝ) : PMF (Fin k → E) :=
  let ε' := min (ε / ((1 + ε / 2) * k)) (1 / 2)
  have : Nonempty (Fin k) := ⟨⟨0, NeZero.pos k⟩⟩
  let levelPMF (j0 : Fin k) : PMF (Fin k → E) :=
    let j := j0.1 + 1
    have : NeZero j := ⟨Nat.succ_ne_zero _⟩
    if j0.1 = 0 then
      PMF.pure (fun _ : Fin k ↦ weightedCentroid P w)
    else
      (jksIrreduciblePMF P w hw hW j ε').map (padCenters (k := k))
  bestOfFinPMF P w levelPMF

/-- Unconditional probabilistic `(1 + ε)`-approximation guarantee of `weightedKMeansPTASPMF`:
for every finite weighted point set `(P, w)` (`0 ≤ w p`, `0 < W_P`), every `k ≥ 1`, and every
`ε > 0`, `weightedKMeansPTASPMF` outputs a `k`-center tuple `C` with
`Δ^w(P, C) ≤ (1 + ε) Δ_k^w(P)` with probability at least `1 - exp (-1)`. -/
theorem weightedKMeansPTASPMF_approx {P : Finset E} {w : E → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
    (k : ℕ) [NeZero k] {ε : ℝ} (hε0 : 0 < ε) :
    1 - Real.exp (-1) ≤
      ((weightedKMeansPTASPMF P w hw hW k ε).toOuterMeasure
        {C : Fin k → E | weightedCost P w C ≤ (1 + ε) * optWeightedCost P w k}).toReal := by
  classical
  set ε' := min (ε / ((1 + ε / 2) * k)) (1 / 2)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hε'pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'le : ε' ≤ ε / ((1 + ε / 2) * k) := min_le_left _ _
  obtain ⟨j, hj1, hjk, hbound, hdisj⟩ := exists_irreducible_level P w k hε'pos
  have hnej : NeZero j := ⟨by omega⟩
  let j0 : Fin k := ⟨j - 1, by omega⟩
  have hj0_succ : j0.1 + 1 = j := by dsimp [j0]; omega
  let levelPMF (idx : Fin k) : PMF (Fin k → E) :=
    let l := idx.1 + 1
    have : NeZero l := ⟨Nat.succ_ne_zero _⟩
    if idx.1 = 0 then
      PMF.pure (fun _ : Fin k ↦ weightedCentroid P w)
    else
      (jksIrreduciblePMF P w hw hW l ε').map (padCenters (k := k))
  let Good : Set (Fin k → E) :=
    {C | weightedCost P w C ≤ (1 + ε) * optWeightedCost P w k}
  have hpow_le : (1 + ε') ^ (k - j + 1) ≤ 1 + ε := by
    have hle1 : (1 + ε') ^ (k - j + 1) ≤ (1 + ε') ^ k :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hle2 : (1 + ε') ^ k ≤ (1 + ε / ((1 + ε / 2) * k)) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    exact hle1.trans (hle2.trans (one_add_eps_div_pow_le hε0.le (by omega)))
  have hlevel_ok : 1 - Real.exp (-1) ≤ ((levelPMF j0).toOuterMeasure Good).toReal := by
    rcases hdisj with rfl | hirr
    · have hj0_eq : j0.1 = 0 := by dsimp [j0]
      have hpure : levelPMF j0 = PMF.pure (fun _ : Fin k ↦ weightedCentroid P w) := by
        dsimp only [levelPMF]
        simp only [hj0_eq, ↓reduceIte]
      rw [hpure]
      have hmem : (fun _ : Fin k ↦ weightedCentroid P w) ∈ Good := by
        dsimp [Good]
        have hcost1 : weightedCost P w (fun _ : Fin k ↦ weightedCentroid P w) =
            optWeightedCost P w 1 := by
          rw [optWeightedCost_one hw, weightedCost_eq_sum, weightedCostOne_eq_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 1
          apply le_antisymm
          · exact pointDistSq_le p _ ⟨0, NeZero.pos k⟩
          · obtain ⟨j', hj'⟩ := exists_eq_pointDistSq p (fun _ : Fin k ↦ weightedCentroid P w)
            rw [hj']
        rw [hcost1]
        have hoptnn : 0 ≤ optWeightedCost P w k := optWeightedCost_nonneg hw k
        have h1 : (1 + ε') ^ (k - 1) ≤ (1 + ε') ^ (k - 1 + 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        exact hbound.trans (mul_le_mul_of_nonneg_right (h1.trans hpow_le) hoptnn)
      simp only [PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_one]
      linarith [Real.exp_pos (-1)]
    · have hj2 : 2 ≤ j := hirr.two_le
      have hjne0 : j0.1 ≠ 0 := by dsimp [j0]; omega
      have hlvl : levelPMF j0 = (jksIrreduciblePMF P w hw hW (j0.1 + 1) ε').map
          (padCenters (k := k)) := by
        dsimp only [levelPMF]
        simp only [hjne0, ↓reduceIte]
      rw [hlvl, PMF.toOuterMeasure_map_apply]
      have hirr' : IsWeightedIrreducible P w (j0.1 + 1) ε' := by rwa [hj0_succ]
      have happrox := jksIrreduciblePMF_approx hw hW hε'pos hε'half hirr'
      refine happrox.trans (pmf_toOuterMeasure_toReal_mono _ fun Cj h1 ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Good] at h1 ⊢
      have hpad := weightedCost_padCenters_le hw (by omega : j0.1 + 1 ≤ k) Cj
      have h1' : weightedCost P w Cj ≤ (1 + ε') * optWeightedCost P w j := by
        simpa only [hj0_succ] using h1
      have hoptnn : 0 ≤ optWeightedCost P w k := optWeightedCost_nonneg hw k
      calc
        weightedCost P w (padCenters (k := k) Cj) ≤ weightedCost P w Cj := hpad
        _ ≤ (1 + ε') * optWeightedCost P w j := h1'
        _ ≤ (1 + ε') * ((1 + ε') ^ (k - j) * optWeightedCost P w k) :=
              mul_le_mul_of_nonneg_left hbound (by linarith)
        _ = (1 + ε') ^ (k - j + 1) * optWeightedCost P w k := by rw [pow_succ']; ring
        _ ≤ (1 + ε) * optWeightedCost P w k := mul_le_mul_of_nonneg_right hpow_le hoptnn
  have : Nonempty (Fin k) := ⟨⟨0, NeZero.pos k⟩⟩
  have hdef : weightedKMeansPTASPMF P w hw hW k ε = bestOfFinPMF P w levelPMF := rfl
  rw [hdef]
  exact hlevel_ok.trans (bestOfFinPMF_toOuterMeasure_good_ge levelPMF j0 _)

end JKSAlgorithm

section ComplexityAndHeadlineTheorems

/-- Exact arithmetic/distance operation count for the irreducible weighted $D^2$-sampling
algorithm `jksIrreduciblePMF`: `2 ^ k` trials, `(jksN k ε + k) ^ (k * jksM ε)` candidate
branching paths, and `n * d * k` coordinate operations per candidate evaluation. -/
noncomputable def jksIrreducibleOps (n d k : ℕ) (ε : ℝ) : ℕ :=
  2 ^ k * (jksN k ε + k) ^ (k * jksM ε) * (n * d * k)

/-- Exact operation count for the general weighted $k$-means PTAS `weightedKMeansPTASPMF`:
runs the 1-means centroid (`n * d` ops) plus `jksIrreducibleOps` at each `j ∈ {2, …, k}` with
reduced accuracy `ε' = min (ε / ((1 + ε / 2) * k)) (1 / 2)`. -/
noncomputable def weightedKMeansPTASOps (n d k : ℕ) (ε : ℝ) : ℕ :=
  let ε' := min (ε / ((1 + ε / 2) * k)) (1 / 2)
  n * d + ∑ j ∈ Finset.Icc 2 k, jksIrreducibleOps n d j ε'

/-- Helper inequality: for `b ≥ 1`, `b ^ e ≤ 2 ^ (2 * e * log (2 + b))`. -/
private theorem nat_pow_le_rpow_two_log (b e : ℕ) (hb : 1 ≤ b) :
    ((b : ℝ) ^ e) ≤ (2 : ℝ) ^ (2 * (e : ℝ) * Real.log (2 + (b : ℝ))) := by
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have h2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    norm_num at h
    linarith
  have hblog : Real.log (b : ℝ) ≤ 2 * Real.log 2 * Real.log (2 + (b : ℝ)) := by
    have h1 : Real.log (b : ℝ) ≤ Real.log (2 + (b : ℝ)) :=
      Real.log_le_log hbpos (by linarith)
    have h2 : 0 ≤ Real.log (2 + (b : ℝ)) := Real.log_nonneg (by linarith)
    nlinarith
  calc
    (b : ℝ) ^ e = Real.exp ((e : ℝ) * Real.log (b : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hbpos]
    _ ≤ Real.exp ((2 * (e : ℝ) * Real.log (2 + (b : ℝ))) * Real.log 2) := by
          refine Real.exp_le_exp.mpr ?_
          have henn : (0 : ℝ) ≤ e := Nat.cast_nonneg e
          nlinarith
    _ = (2 : ℝ) ^ (2 * (e : ℝ) * Real.log (2 + (b : ℝ))) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- Helper inequality: `1 ≤ Real.log 3`. -/
private theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
  norm_num at h
  linarith

/-- Explicit `O(n d · 2^{\tilde{O}(k / ε)})` bound on `jksIrreducibleOps` for `0 < ε ≤ 1 / 2`. -/
theorem jksIrreducibleOps_le_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d k : ℕ) {ε : ℝ}, 1 ≤ k → 0 < ε → ε ≤ 1 / 2 →
        (jksIrreducibleOps n d k ε : ℝ) ≤
          (n * d : ℝ) * (2 : ℝ) ^ (C * ((k : ℝ) / ε) * Real.log (2 + (k : ℝ) / ε)) := by
  refine ⟨30152, by norm_num, fun n d k ε hk hε0 hε1 ↦ ?_⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := (k : ℝ) / ε
  have hx_ge : (2 : ℝ) ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ hε0]
    linarith
  have hk_le_x : (k : ℝ) ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ hε0]
    nlinarith
  have hM_le : (jksM ε : ℝ) ≤ 1005 / ε := by
    rw [jksM_eq]
    have h5 : (5 : ℝ) ≤ 1005 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hc : (Nat.ceil (1000 / ε) : ℝ) ≤ 1005 / ε := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1000 / ε)).le
      have h2 : (1 : ℝ) ≤ 5 / ε := by rw [le_div_iff₀ hε0]; linarith
      have hsplit : (1005 : ℝ) / ε = 1000 / ε + 5 / ε := by ring
      linarith
    push_cast
    exact max_le h5 hc
  have hN_le : (jksN k ε : ℝ) ≤ 16100000 * x ^ 3 := by
    rw [jksN_eq]
    have hx3_ge : (8 : ℝ) ≤ x ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_ge 3
    have h1 : (1 : ℝ) ≤ 16100000 * x ^ 3 := by nlinarith
    have hc : (Nat.ceil (16000 * (k : ℝ) * (jksM ε : ℝ) / ε ^ 2) : ℝ) ≤
        16100000 * x ^ 3 := by
      have hceil := (Nat.ceil_lt_add_one (by positivity :
        (0 : ℝ) ≤ 16000 * (k : ℝ) * (jksM ε : ℝ) / ε ^ 2)).le
      have hinner : 16000 * (k : ℝ) * (jksM ε : ℝ) / ε ^ 2 ≤ 16080000 * x ^ 3 := by
        have hstep : 16000 * (k : ℝ) * (jksM ε : ℝ) / ε ^ 2 ≤
            16000 * (k : ℝ) * (1005 / ε) / ε ^ 2 := by gcongr
        have hke1 : (k : ℝ) / ε ^ 3 ≤ x ^ 3 := by
          dsimp [x]
          rw [div_pow]
          have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
            calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk1 (by norm_num)
          exact div_le_div_of_nonneg_right hk3 (by positivity)
        have heq : 16000 * (k : ℝ) * (1005 / ε) / ε ^ 2 = 16080000 * ((k : ℝ) / ε ^ 3) := by
          field_simp [hε0.ne']; ring
        rw [heq] at hstep
        nlinarith
      nlinarith
    push_cast
    exact max_le h1 hc
  have hbase_le : 2 + ((jksN k ε + k : ℕ) : ℝ) ≤ (2 + x) ^ 15 := by
    have hS : (4 : ℝ) ≤ 2 + x := by linarith
    have hpow3 : x ^ 3 ≤ (2 + x) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hpow12 : (4 : ℝ) ^ 12 ≤ (2 + x) ^ 12 := pow_le_pow_left₀ (by norm_num) hS 12
    have hx3_ge : (8 : ℝ) ≤ x ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_ge 3
    have hx_le_x3 : x ≤ x ^ 3 := by nlinarith
    have hsum_le : 2 + ((jksN k ε + k : ℕ) : ℝ) ≤ 16100002 * x ^ 3 := by
      push_cast
      nlinarith
    calc
      2 + ((jksN k ε + k : ℕ) : ℝ) ≤ 16100002 * x ^ 3 := hsum_le
      _ ≤ (4 : ℝ) ^ 12 * x ^ 3 := by
            have h12 : (16100002 : ℝ) ≤ (4 : ℝ) ^ 12 := by norm_num
            exact mul_le_mul_of_nonneg_right h12 (by positivity)
      _ ≤ (2 + x) ^ 12 * (2 + x) ^ 3 :=
            mul_le_mul hpow12 hpow3 (by positivity) (by positivity)
      _ = (2 + x) ^ 15 := by ring
  have hlog_base : Real.log (2 + ((jksN k ε + k : ℕ) : ℝ)) ≤ 15 * Real.log (2 + x) := by
    calc
      Real.log (2 + ((jksN k ε + k : ℕ) : ℝ))
          ≤ Real.log ((2 + x) ^ 15) := Real.log_le_log (by positivity) hbase_le
      _ = 15 * Real.log (2 + x) := by rw [Real.log_pow]; norm_num
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 + x) :=
    one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
  have hmain_pow :
      (((jksN k ε + k : ℕ) : ℝ) ^ (k * jksM ε)) ≤
        (2 : ℝ) ^ (30150 * x * Real.log (2 + x)) := by
    have h1 := nat_pow_le_rpow_two_log (jksN k ε + k) (k * jksM ε) (by omega)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hexp : 2 * ((k * jksM ε : ℕ) : ℝ) ≤ 2010 * x := by
      push_cast
      have hmul : (k : ℝ) * (jksM ε : ℝ) ≤ (k : ℝ) * (1005 / ε) :=
        mul_le_mul_of_nonneg_left hM_le hkpos.le
      have heq : (k : ℝ) * (1005 / ε) = 1005 * x := by dsimp [x]; ring
      linarith
    have hlog_nn : 0 ≤ Real.log (2 + ((jksN k ε + k : ℕ) : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (jksN k ε + k)])
    calc
      2 * ((k * jksM ε : ℕ) : ℝ) * Real.log (2 + ((jksN k ε + k : ℕ) : ℝ))
          ≤ (2010 * x) * (15 * Real.log (2 + x)) :=
            mul_le_mul hexp hlog_base hlog_nn (by positivity)
      _ = 30150 * x * Real.log (2 + x) := by ring
  have htwo_k : ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ (x * Real.log (2 + x)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  have hk_le_two_k : (k : ℝ) ≤ (2 : ℝ) ^ (x * Real.log (2 + x)) := by
    have hnat : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact hnat.trans htwo_k
  have hprod :
      ((2 : ℝ) ^ k) * (k : ℝ) * (((jksN k ε + k : ℕ) : ℝ) ^ (k * jksM ε)) ≤
        (2 : ℝ) ^ (30152 * x * Real.log (2 + x)) := by
    calc
      ((2 : ℝ) ^ k) * (k : ℝ) * (((jksN k ε + k : ℕ) : ℝ) ^ (k * jksM ε))
          ≤ (2 : ℝ) ^ (x * Real.log (2 + x)) * (2 : ℝ) ^ (x * Real.log (2 + x)) *
              (2 : ℝ) ^ (30150 * x * Real.log (2 + x)) := by
            refine mul_le_mul (mul_le_mul htwo_k hk_le_two_k (by positivity) (by positivity))
              hmain_pow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (x * Real.log (2 + x) + x * Real.log (2 + x) +
            30150 * x * Real.log (2 + x)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (2 : ℝ) ^ (30152 * x * Real.log (2 + x)) := by congr 1; ring
  have hcast :
      (jksIrreducibleOps n d k ε : ℝ) =
        (n * d : ℝ) * (((2 : ℝ) ^ k) * (k : ℝ) * (((jksN k ε + k : ℕ) : ℝ) ^ (k * jksM ε))) := by
    dsimp [jksIrreducibleOps]
    push_cast
    ring
  rw [hcast]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- Explicit `O(n d · 2^{\tilde{O}(k² / ε)})` bound on `weightedKMeansPTASOps` for `k ≥ 1`,
`0 < ε ≤ 1`. -/
theorem weightedKMeansPTASOps_le_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d k : ℕ) {ε : ℝ}, 1 ≤ k → 0 < ε → ε ≤ 1 →
        (weightedKMeansPTASOps n d k ε : ℝ) ≤
          (n * d : ℝ) * (2 : ℝ) ^ (C * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := jksIrreducibleOps_le_bound
  refine ⟨6 * C₀ + 2, by linarith, fun n d k ε hk hε0 hε1 ↦ ?_⟩
  set ε' := min (ε / ((1 + ε / 2) * k)) (1 / 2)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε'pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_ge : ε / (2 * k) ≤ ε' := by
    refine le_min ?_ ?_
    · refine div_le_div_of_nonneg_left hε0.le (by positivity) ?_
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 + (k : ℝ) / ε) := by
    have hke1 : (1 : ℝ) ≤ (k : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
    exact one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
  have hterm : ∀ j ∈ Finset.Icc 2 k,
      (jksIrreducibleOps n d j ε' : ℝ) ≤
        (n * d : ℝ) * (2 : ℝ) ^ (6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
    intro j hj
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have h1 := hC₀ n d j hj1 hε'pos hε'half
    refine h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity))
    have hje'_le : (j : ℝ) / ε' ≤ 2 * ((k : ℝ) ^ 2 / ε) := by
      have hdiv : (j : ℝ) / ε' ≤ (k : ℝ) / (ε / (2 * k)) :=
        div_le_div₀ hkpos.le hjk (by positivity) hε'_ge
      have heq : (k : ℝ) / (ε / (2 * k)) = 2 * ((k : ℝ) ^ 2 / ε) := by
        field_simp [hε0.ne', hkpos.ne']
      linarith
    have hlog_le : Real.log (2 + (j : ℝ) / ε') ≤ 3 * Real.log (2 + (k : ℝ) / ε) := by
      have hke_sq : (k : ℝ) ^ 2 / ε ≤ ((k : ℝ) / ε) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        exact mul_le_mul_of_nonneg_left hε2 (sq_nonneg _)
      have hpoly : 2 + (j : ℝ) / ε' ≤ (2 + (k : ℝ) / ε) ^ 3 := by
        have hke_nn : 0 ≤ (k : ℝ) / ε := by positivity
        have hexp : (2 + (k : ℝ) / ε) ^ 3 =
            8 + 12 * ((k : ℝ) / ε) + 6 * ((k : ℝ) / ε) ^ 2 + ((k : ℝ) / ε) ^ 3 := by ring
        nlinarith [sq_nonneg ((k : ℝ) / ε), pow_nonneg hke_nn 3]
      calc
        Real.log (2 + (j : ℝ) / ε')
            ≤ Real.log ((2 + (k : ℝ) / ε) ^ 3) := Real.log_le_log (by positivity) hpoly
        _ = 3 * Real.log (2 + (k : ℝ) / ε) := by rw [Real.log_pow]; norm_num
    have hlogj_nn : 0 ≤ Real.log (2 + (j : ℝ) / ε') :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (j : ℝ) / ε' by positivity])
    calc
      C₀ * ((j : ℝ) / ε') * Real.log (2 + (j : ℝ) / ε')
          ≤ C₀ * (2 * ((k : ℝ) ^ 2 / ε)) * (3 * Real.log (2 + (k : ℝ) / ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hje'_le hC₀pos.le)
              hlog_le hlogj_nn (by positivity)
      _ = 6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε) := by ring
  have hsum_le :
      (weightedKMeansPTASOps n d k ε : ℝ) ≤
        (n * d : ℝ) * ((k : ℝ) + 1) *
          (2 : ℝ) ^ (6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
    have hops_eq :
        (weightedKMeansPTASOps n d k ε : ℝ) =
          (n : ℝ) * d + ∑ j ∈ Finset.Icc 2 k, (jksIrreducibleOps n d j ε' : ℝ) := by
      dsimp [weightedKMeansPTASOps, ε']
      push_cast
      rfl
    rw [hops_eq]
    have hcard : ((Finset.Icc 2 k).card : ℝ) ≤ k := by
      have : (Finset.Icc 2 k).card ≤ k := by simp
      exact_mod_cast this
    have hexp_nn : 0 ≤ 6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε) :=
      mul_nonneg (by positivity) (by linarith)
    have hrpow_ge1 :
        (1 : ℝ) ≤ (2 : ℝ) ^ (6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) :=
      Real.one_le_rpow (by norm_num) hexp_nn
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hnd_le :
        (n : ℝ) * d ≤
          (n : ℝ) * d *
            (2 : ℝ) ^ (6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) :=
      le_mul_of_one_le_right (by positivity) hrpow_ge1
    have hcard_mul :
        ((Finset.Icc 2 k).card : ℝ) *
            ((n * d : ℝ) *
              (2 : ℝ) ^ (6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε))) ≤
          (k : ℝ) * ((n * d : ℝ) *
            (2 : ℝ) ^ (6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    nlinarith
  have hk1_le :
      (k : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
    have h1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
    have h2 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ)) := (Real.rpow_natCast 2 _).symm
    rw [h2] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε0]
      nlinarith
    push_cast
    nlinarith
  calc
    (weightedKMeansPTASOps n d k ε : ℝ)
        ≤ (n * d : ℝ) * ((k : ℝ) + 1) *
            (2 : ℝ) ^ (6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := hsum_le
    _ ≤ (n * d : ℝ) *
          ((2 : ℝ) ^ (2 * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) *
            (2 : ℝ) ^ (6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk1_le (by positivity)) (by positivity)
    _ = (n * d : ℝ) *
          (2 : ℝ) ^ ((6 * C₀ + 2) * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2
          ring

/-- **Theorem 1** (`thm:thm1`, `main.tex:966-968`, Jaiswal–Kumar–Sen 2012 Theorem 1, weighted
generalization): if `(P, w)` in `ℝ^d` is `(k, ε')`-irreducible for `ε' = ε / ((1 + ε / 2) * k)`
(`k ≥ 2`, `0 < ε ≤ 1`), then `jksIrreduciblePMF` yields a `(1 + ε')`-approximation with
probability at least `1 - exp (-1)` and operation count `O(n d · 2^{\tilde{O}(k² / ε)})`. -/
theorem theorem_thm1_weighted :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ)
        (hw : ∀ p ∈ P, 0 ≤ w p) (hW : 0 < weightedWeight P w)
        (k : ℕ) [NeZero k], 2 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        let ε' := ε / ((1 + ε / 2) * k)
        IsWeightedIrreducible P w k ε' →
          (1 - Real.exp (-1) ≤
            ((jksIrreduciblePMF P w hw hW k ε').toOuterMeasure
              {C : Fin k → EuclideanSpace ℝ (Fin d) |
                weightedCost P w C ≤ (1 + ε') * optWeightedCost P w k}).toReal) ∧
          (∃ C_out ∈ (jksIrreduciblePMF P w hw hW k ε').support,
            weightedCost P w C_out ≤ (1 + ε') * optWeightedCost P w k) ∧
          (jksIrreducibleOps P.card d k ε' : ℝ) ≤
            (P.card * d : ℝ) * (2 : ℝ) ^ (C * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := jksIrreducibleOps_le_bound
  refine ⟨6 * C₀, by positivity, ?_⟩
  intro d P w hw hW k _ hk2 ε hε0 hε1 ε' hirr
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hε'pos : 0 < ε' := by dsimp [ε']; positivity
  have hε'half : ε' ≤ 1 / 2 := by
    dsimp [ε']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    nlinarith
  have happrox := jksIrreduciblePMF_approx hw hW hε'pos hε'half hirr
  have hex := exists_mem_support_of_toOuterMeasure_pos _
    (lt_of_lt_of_le one_sub_exp_neg_one_pos happrox)
  have hops : (jksIrreducibleOps P.card d k ε' : ℝ) ≤
      (P.card * d : ℝ) *
        (2 : ℝ) ^ (6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
    have h1 := hC₀ P.card d k (by omega) hε'pos hε'half
    refine h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity))
    have hke' : (k : ℝ) / ε' ≤ 2 * ((k : ℝ) ^ 2 / ε) := by
      have heq : (k : ℝ) / ε' = (1 + ε / 2) * ((k : ℝ) ^ 2 / ε) := by
        dsimp [ε']; field_simp [hε0.ne', hkpos.ne']
      rw [heq]
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 / ε by positivity]
    have hlog_le : Real.log (2 + (k : ℝ) / ε') ≤ 3 * Real.log (2 + (k : ℝ) / ε) := by
      have hke_sq : (k : ℝ) ^ 2 / ε ≤ ((k : ℝ) / ε) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        exact mul_le_mul_of_nonneg_left hε2 (sq_nonneg _)
      have hpoly : 2 + (k : ℝ) / ε' ≤ (2 + (k : ℝ) / ε) ^ 3 := by
        have hke_nn : 0 ≤ (k : ℝ) / ε := by positivity
        have hexp : (2 + (k : ℝ) / ε) ^ 3 =
            8 + 12 * ((k : ℝ) / ε) + 6 * ((k : ℝ) / ε) ^ 2 + ((k : ℝ) / ε) ^ 3 := by ring
        nlinarith [sq_nonneg ((k : ℝ) / ε), pow_nonneg hke_nn 3]
      calc
        Real.log (2 + (k : ℝ) / ε')
            ≤ Real.log ((2 + (k : ℝ) / ε) ^ 3) := Real.log_le_log (by positivity) hpoly
        _ = 3 * Real.log (2 + (k : ℝ) / ε) := by rw [Real.log_pow]; norm_num
    have hlogk_nn : 0 ≤ Real.log (2 + (k : ℝ) / ε') :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (k : ℝ) / ε' by positivity])
    calc
      C₀ * ((k : ℝ) / ε') * Real.log (2 + (k : ℝ) / ε')
          ≤ C₀ * (2 * ((k : ℝ) ^ 2 / ε)) * (3 * Real.log (2 + (k : ℝ) / ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hke' hC₀pos.le) hlog_le hlogk_nn (by positivity)
      _ = 6 * C₀ * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε) := by ring
  exact ⟨happrox, hex, hops⟩

/-- **Theorem 1** (`thm:thm1`, `main.tex:966-968`, Jaiswal–Kumar–Sen 2012 Theorem 1, unweighted
$k$-means): if `P ⊂ ℝ^d` is `(k, ε / ((1 + ε / 2) * k))`-irreducible, there is a randomized
algorithm running in `O(n d · 2^{\tilde{O}(k² / ε)})` operations achieving a
`(1 + ε / ((1 + ε / 2) * k))`-approximation with probability at least `1 - exp (-1)`. -/
theorem theorem_thm1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : P.Nonempty)
        (k : ℕ) [NeZero k], 2 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        let ε' := ε / ((1 + ε / 2) * k)
        IsWeightedIrreducible P (fun _ ↦ 1) k ε' →
          have hW : 0 < weightedWeight P (fun _ ↦ 1) := by
            rw [weightedWeight_one]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr hP)
          (1 - Real.exp (-1) ≤
            ((jksIrreduciblePMF P (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hW k ε').toOuterMeasure
              {C : Fin k → EuclideanSpace ℝ (Fin d) |
                unweightedCost P C ≤ (1 + ε') * optUnweightedCost P k}).toReal) ∧
          (∃ C_out ∈ (jksIrreduciblePMF P (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hW k ε').support,
            unweightedCost P C_out ≤ (1 + ε') * optUnweightedCost P k) ∧
          (jksIrreducibleOps P.card d k ε' : ℝ) ≤
            (P.card * d : ℝ) * (2 : ℝ) ^ (C * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
  obtain ⟨C, hCpos, hC⟩ := theorem_thm1_weighted
  refine ⟨C, hCpos, ?_⟩
  intro d P hP k _ hk2 ε hε0 hε1 ε' hirr
  have hW : 0 < weightedWeight P (fun _ ↦ 1) := by
    rw [weightedWeight_one]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr hP)
  simpa only [unweightedCost_eq_weightedCost, optUnweightedCost_eq_optWeightedCost] using
    hC P (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hW k hk2 hε0 hε1 hirr

/-- **Theorem 2** (`thm:thm2`, `main.tex:970-972`, Jaiswal–Kumar–Sen 2012 Theorem 2):
there is an algorithm running in time `O(n d · 2^{\tilde{O}(k² / ε)})` giving a
`(1 + ε)`-approximation to the unweighted $k$-means objective (with probability
`≥ 1 - exp (-1)`). -/
theorem theorem_thm2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : P.Nonempty)
        (k : ℕ) [NeZero k] {ε : ℝ}, 0 < ε → ε ≤ 1 →
        have hW : 0 < weightedWeight P (fun _ ↦ 1) := by
          rw [weightedWeight_one]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr hP)
        (1 - Real.exp (-1) ≤
          ((weightedKMeansPTASPMF P (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hW k ε).toOuterMeasure
            {C : Fin k → EuclideanSpace ℝ (Fin d) |
              unweightedCost P C ≤ (1 + ε) * optUnweightedCost P k}).toReal) ∧
        (∃ C_out ∈ (weightedKMeansPTASPMF P (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hW k ε).support,
          unweightedCost P C_out ≤ (1 + ε) * optUnweightedCost P k) ∧
        (weightedKMeansPTASOps P.card d k ε : ℝ) ≤
          (P.card * d : ℝ) * (2 : ℝ) ^ (C * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
  obtain ⟨C, hCpos, hC⟩ := weightedKMeansPTASOps_le_bound
  refine ⟨C, hCpos, ?_⟩
  intro d P hP k _ ε hε0 hε1
  have hW : 0 < weightedWeight P (fun _ ↦ 1) := by
    rw [weightedWeight_one]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr hP)
  have happrox := weightedKMeansPTASPMF_approx (P := P) (w := fun _ ↦ 1)
    (fun _ _ ↦ zero_le_one) hW k hε0
  have hex := exists_mem_support_of_toOuterMeasure_pos _
    (lt_of_lt_of_le one_sub_exp_neg_one_pos happrox)
  have hops := hC P.card d k (Nat.succ_le_of_lt (NeZero.pos k)) hε0 hε1
  simpa only [unweightedCost_eq_weightedCost, optUnweightedCost_eq_optWeightedCost] using
    ⟨happrox, hex, hops⟩

/-- **Theorem `thm:mainptaskmeans`** (`main.tex:976-978`): for any nonempty finite point set
`P ⊂ ℝ^d` with finite weights `w_p ≥ 1`, any `k ≥ 1`, and any `ε ∈ (0, 1]`, the weighted
$D^2$-sampling PTAS `weightedKMeansPTASPMF` runs in `O(n d · 2^{\tilde{O}(k² / ε)})` operations
and outputs `k` centers `C` satisfying `Δ^w(P, C) ≤ (1 + ε) Δ_k^w(P)` with probability at least
`1 - exp (-1)` (and in particular there exists such `C` in its support). -/
theorem theorem_mainptaskmeans :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : P.Nonempty)
        (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : ∀ p ∈ P, (1 : ℝ) ≤ w p)
        (k : ℕ) [NeZero k] {ε : ℝ}, 0 < ε → ε ≤ 1 →
        have hwnn : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ by linarith [hw p hp]
        have hW : 0 < weightedWeight P w := by
          obtain ⟨p₀, hp₀⟩ := hP
          have hle := Finset.single_le_sum (f := w) hwnn hp₀
          rw [weightedWeight_eq_sum]
          linarith [hw p₀ hp₀]
        (1 - Real.exp (-1) ≤
          ((weightedKMeansPTASPMF P w hwnn hW k ε).toOuterMeasure
            {C_out : Fin k → EuclideanSpace ℝ (Fin d) |
              weightedCost P w C_out ≤ (1 + ε) * optWeightedCost P w k}).toReal) ∧
        (∃ C_out ∈ (weightedKMeansPTASPMF P w hwnn hW k ε).support,
          weightedCost P w C_out ≤ (1 + ε) * optWeightedCost P w k) ∧
        (weightedKMeansPTASOps P.card d k ε : ℝ) ≤
          (P.card * d : ℝ) * (2 : ℝ) ^ (C * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)) := by
  obtain ⟨C, hCpos, hC⟩ := weightedKMeansPTASOps_le_bound
  refine ⟨C, hCpos, ?_⟩
  intro d P hP w hw k _ ε hε0 hε1
  have hwnn : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ by linarith [hw p hp]
  have hW : 0 < weightedWeight P w := by
    obtain ⟨p₀, hp₀⟩ := hP
    have hle := Finset.single_le_sum (f := w) hwnn hp₀
    rw [weightedWeight_eq_sum]
    linarith [hw p₀ hp₀]
  have happrox := weightedKMeansPTASPMF_approx hwnn hW k hε0
  have hex := exists_mem_support_of_toOuterMeasure_pos _
    (lt_of_lt_of_le one_sub_exp_neg_one_pos happrox)
  exact ⟨happrox, hex, hC P.card d k (Nat.succ_le_of_lt (NeZero.pos k)) hε0 hε1⟩

/-- **Theorem `thm:ptaskmeans`** (`main.tex:642-646`): for fixed `k ≥ 1` and `ε ∈ (0, 1]`, there
is a constant `A > 0` such that for every dimension `d` and every nonempty weighted point set
`(P, w)` in `ℝ^d` with `w_p ≥ 1`, `weightedKMeansPTASPMF` runs in polynomial time `≤ A · n · d`
and produces a `k`-center set `C` with `Δ^w(P, C) ≤ (1 + ε) Δ_k^w(P)` (with probability at least
`1 - exp (-1)`). -/
theorem theorem_ptaskmeans (k : ℕ) [NeZero k] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : P.Nonempty)
        (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : ∀ p ∈ P, (1 : ℝ) ≤ w p),
        have hwnn : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ by linarith [hw p hp]
        have hW : 0 < weightedWeight P w := by
          obtain ⟨p₀, hp₀⟩ := hP
          have hle := Finset.single_le_sum (f := w) hwnn hp₀
          rw [weightedWeight_eq_sum]
          linarith [hw p₀ hp₀]
        (1 - Real.exp (-1) ≤
          ((weightedKMeansPTASPMF P w hwnn hW k ε).toOuterMeasure
            {C_out : Fin k → EuclideanSpace ℝ (Fin d) |
              weightedCost P w C_out ≤ (1 + ε) * optWeightedCost P w k}).toReal) ∧
        (∃ C_out ∈ (weightedKMeansPTASPMF P w hwnn hW k ε).support,
          weightedCost P w C_out ≤ (1 + ε) * optWeightedCost P w k) ∧
        (weightedKMeansPTASOps P.card d k ε : ℝ) ≤ A * (P.card * d : ℝ) := by
  obtain ⟨C, _, hC⟩ := theorem_mainptaskmeans
  refine ⟨(2 : ℝ) ^ (C * ((k : ℝ) ^ 2 / ε) * Real.log (2 + (k : ℝ) / ε)), by positivity, ?_⟩
  intro d P hP w hw
  obtain ⟨h1, h2, h3⟩ := hC P hP w hw k hε0 hε1
  exact ⟨h1, h2, by linarith⟩

/-- Non-vacuity witness for the headline weighted $k$-means PTAS theorems on a non-degenerate
3-point weighted instance in `ℝ²` (`k = 2`, `ε = 1 / 2`, distinct weights `w_p ≥ 1`). -/
theorem weightedKMeansPTAS_nonvacuous :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2) → ℝ),
      P.card = 3 ∧
      (∀ p ∈ P, (1 : ℝ) ≤ w p) ∧
      0 < optWeightedCost P w 2 := by
  classical
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hab : a ≠ b := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [a, b] at this
  have hac : a ≠ c := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [a, c] at this
  have hbc : b ≠ c := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [b, c] at this
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b, c}
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ if p = a then 2 else 1
  have hwnn : ∀ p ∈ P, 0 ≤ w p := fun p _ ↦ by dsimp [w]; split_ifs <;> norm_num
  refine ⟨P, w, ?_, fun p _ ↦ by dsimp [w]; split_ifs <;> norm_num, ?_⟩
  · simp [P, hab, hac, hbc]
  · suffices hge : (1 / 2 : ℝ) ≤ optWeightedCost P w 2 by linarith
    refine le_optWeightedCost fun C ↦ ?_
    obtain ⟨ia, hia⟩ := exists_eq_pointDistSq a C
    obtain ⟨ib, hib⟩ := exists_eq_pointDistSq b C
    obtain ⟨ic, hic⟩ := exists_eq_pointDistSq c C
    have hcost : weightedCost P w C =
        2 * ‖a - C ia‖ ^ 2 + ‖b - C ib‖ ^ 2 + ‖c - C ic‖ ^ 2 := by
      rw [weightedCost_eq_sum]
      simp only [P, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, hab, hac, hbc, or_self, not_false_eq_true, hia, hib, hic, w,
        ↓reduceIte, hab.symm, hac.symm, one_mul]
      ring
    rw [hcost]
    have hpig : ia = ib ∨ ia = ic ∨ ib = ic := by
      fin_cases ia <;> fin_cases ib <;> fin_cases ic <;> simp
    have hpar : ∀ x y z : EuclideanSpace ℝ (Fin 2),
        ‖x - y‖ ^ 2 / 2 ≤ ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 := fun x y z ↦ by
      have hsplit : x - y = (x - z) + (z - y) := by abel
      have h := norm_add_sq_le_two_mul (x - z) (z - y)
      rw [← hsplit, norm_sub_rev z y] at h
      linarith
    have hdist_ab : ‖a - b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [a, b, Fin.sum_univ_two]
    have hdist_ac : ‖a - c‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [a, c, Fin.sum_univ_two]
    have hdist_bc : ‖b - c‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [b, c, Fin.sum_univ_two]
      norm_num
    rcases hpig with rfl | rfl | rfl
    · have := hpar a b (C ia); rw [hdist_ab] at this
      nlinarith [sq_nonneg ‖a - C ia‖, sq_nonneg ‖c - C ic‖]
    · have := hpar a c (C ia); rw [hdist_ac] at this
      nlinarith [sq_nonneg ‖a - C ia‖, sq_nonneg ‖b - C ib‖]
    · have := hpar b c (C ib); rw [hdist_bc] at this
      nlinarith [sq_nonneg ‖a - C ia‖]

end ComplexityAndHeadlineTheorems

end Papers.arxiv_2508_06460
