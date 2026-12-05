module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.GrowthFunction

import CslibFrontier.MachineLearning.PACLearning.DoubleSample
import CslibFrontier.MachineLearning.PACLearning.EpsilonNet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.4 Infrastructure: Halfspace VC-Dimension, ε-Nets & Shallow Sampling

This module provides the VC-dimension and random-sampling foundations for the Shallow Cutting
Lemma (`Papers.arxiv_2504_05861.ShallowCutting`) and point-halfspace spanners
(`Papers.arxiv_2504_05861.HalfspaceSpanners`):

1. **Halfspace VC-dimension & growth function** (`linClassLe_vcDim`, `linClassLt_vcDim`,
   `growthFunction_simplexCross_le`): proves via linear dependence (Radon's argument) that `≤` and
   `<` linear threshold classes in `ℝ^k` have VC-dimension at most `k`, and bounds the growth
   function of strict simplex crossings.
2. **Halfspace `(1 / t)`-nets** (`exists_halfspace_epsNet`): applies `CslibFrontier`'s
   Haussler–Welzl ε-net theorem (`measure_pi_not_isEpsNet_le_of_vcSampleSize_le`) to construct
   `O_D(t log t)`-size `(1 / t)`-nets for halfspaces on finite point sets.
3. **Shallow random sampling** (`exists_shallow_sample`): combines `CslibFrontier`'s ε-net and
   `DoubleSample` symmetrization with an elementary exponential moment (`∑ 3^{|S|} = 4^u`) to
   find a sample `R` of size `O_D(r (log r + 1))` that is simultaneously a `(1 / r)`-net for
   strict simplex crossings and preserves low level (`≤ n / r` in `S` ⇒ `≤ O_D(log r + 1)` in `R`).

## Main results

* `linClassLe_vcDim`, `linClassLt_vcDim`: Radon VC-dimension bound for linear thresholds.
* `growthFunction_simplexCross_le`: polynomial growth bound for strict simplex crossings.
* `exists_halfspace_epsNet`: `O_D(t log t)`-size `(1 / t)`-net for halfspaces on finite `P`.
* `exists_shallow_sample`: `O_D(r (log r + 1))`-size sample for shallow cuttings.
-/

public section

namespace Papers.arxiv_2504_05861

open MeasureTheory Cslib.MachineLearning.PACLearning
open scoped ENNReal

/-! ### 2. Linear-Threshold VC-Dimension (Radon) & Simplex-Crossing Growth Function -/

/-- The concept class of non-strict linear thresholds `x ↦ decide (∑ i, a i * v x i ≤ 0)`
induced by a feature map `v : α → (Fin k → ℝ)`. -/
@[expose] def linClassLe {α : Type*} {k : ℕ} (v : α → (Fin k → ℝ)) : ConceptClass α Bool :=
  {c : α → Bool | ∃ a : Fin k → ℝ, ∀ x, c x = decide (∑ i : Fin k, a i * v x i ≤ 0)}

/-- The concept class of strict linear thresholds `x ↦ decide (∑ i, a i * v x i < 0)`. -/
@[expose] def linClassLt {α : Type*} {k : ℕ} (v : α → (Fin k → ℝ)) : ConceptClass α Bool :=
  {c : α → Bool | ∃ a : Fin k → ℝ, ∀ x, c x = decide (∑ i : Fin k, a i * v x i < 0)}

/-- **Radon VC-Dimension Bound (`≤`)**: every finite set shattered by `linClassLe v` has size
at most `k`. -/
lemma linClassLe_vcDim {α : Type*} {k : ℕ} (v : α → (Fin k → ℝ))
    (W : Finset α) (hW : SetShatters (linClassLe v) (W : Set α)) :
    W.card ≤ k := by
  classical
  by_contra hgt
  push Not at hgt
  have hdep : ¬ LinearIndependent ℝ (fun x : W ↦ v x.1) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_fin_fun] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c₀, hc₀_sum, x₀, hx₀_ne⟩ := hdep
  -- Flip sign if needed so that `c x₀ > 0`.
  let c : W → ℝ := if 0 < c₀ x₀ then c₀ else fun x ↦ -c₀ x
  have hc_sum : ∑ x : W, c x • v x.1 = 0 := by
    dsimp only [c]; split_ifs
    · exact hc₀_sum
    · have hneg : (∑ x : W, (-c₀ x) • v x.1) = -(∑ x : W, c₀ x • v x.1) := by
        simp [neg_smul, Finset.sum_neg_distrib]
      rw [hneg, hc₀_sum, neg_zero]
  have hx₀_pos : 0 < c x₀ := by
    dsimp only [c]; split_ifs with h
    · exact h
    · have : c₀ x₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hx₀_ne
      linarith
  let Wneg : Set α := {y ∈ (W : Set α) | ∃ h : y ∈ W, c ⟨y, h⟩ < 0}
  obtain ⟨f, ⟨a, hf⟩, hfeq⟩ := hW Wneg (fun _ h ↦ h.1)
  have hdot : ∑ x : W, c x * (∑ i : Fin k, a i * v x.1 i) = 0 := by
    have h0 : ∑ i : Fin k, a i * (∑ x : W, c x • v x.1) i = 0 := by rw [hc_sum]; simp
    calc ∑ x : W, c x * (∑ i : Fin k, a i * v x.1 i)
        = ∑ x : W, ∑ i : Fin k, a i * (c x * v x.1 i) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin k, ∑ x : W, a i * (c x * v x.1 i) := Finset.sum_comm
      _ = ∑ i : Fin k, a i * (∑ x : W, c x • v x.1) i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.mul_sum, Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul]
      _ = 0 := h0
  have hpos_sum : 0 < ∑ x : W, c x * (∑ i : Fin k, a i * v x.1 i) := by
    refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · by_cases hcx : c x < 0
      · have hxmem : x.1 ∈ f ⁻¹' {true} ∩ (W : Set α) := by
          rw [hfeq]; exact ⟨x.2, x.2, hcx⟩
        have hfx : f x.1 = true := hxmem.1
        rw [hf x.1, decide_eq_true_eq] at hfx
        nlinarith
      · push Not at hcx
        rcases eq_or_lt_of_le hcx with h0 | hpos
        · rw [← h0, zero_mul]
        · have hxnot : x.1 ∉ f ⁻¹' {true} ∩ (W : Set α) := by
            rw [hfeq]; rintro ⟨_, _, hneg⟩; linarith
          have hfx : f x.1 ≠ true := fun ht ↦ hxnot ⟨ht, x.2⟩
          rw [hf x.1, ne_eq, decide_eq_true_eq, not_le] at hfx
          exact mul_nonneg hpos.le hfx.le
    · have hxnot : x₀.1 ∉ f ⁻¹' {true} ∩ (W : Set α) := by
        rw [hfeq]; rintro ⟨_, _, hneg⟩; linarith
      have hfx : f x₀.1 ≠ true := fun ht ↦ hxnot ⟨ht, x₀.2⟩
      rw [hf x₀.1, ne_eq, decide_eq_true_eq, not_le] at hfx
      exact mul_pos hx₀_pos hfx
  linarith

/-- **Radon VC-Dimension Bound (`<`)**: every finite set shattered by `linClassLt v` has size
at most `k`. -/
lemma linClassLt_vcDim {α : Type*} {k : ℕ} (v : α → (Fin k → ℝ))
    (W : Finset α) (hW : SetShatters (linClassLt v) (W : Set α)) :
    W.card ≤ k := by
  classical
  by_contra hgt
  push Not at hgt
  have hdep : ¬ LinearIndependent ℝ (fun x : W ↦ v x.1) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_fin_fun] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c₀, hc₀_sum, x₀, hx₀_ne⟩ := hdep
  let c : W → ℝ := if 0 < c₀ x₀ then c₀ else fun x ↦ -c₀ x
  have hc_sum : ∑ x : W, c x • v x.1 = 0 := by
    dsimp only [c]; split_ifs
    · exact hc₀_sum
    · have hneg : (∑ x : W, (-c₀ x) • v x.1) = -(∑ x : W, c₀ x • v x.1) := by
        simp [neg_smul, Finset.sum_neg_distrib]
      rw [hneg, hc₀_sum, neg_zero]
  have hx₀_pos : 0 < c x₀ := by
    dsimp only [c]; split_ifs with h
    · exact h
    · have : c₀ x₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hx₀_ne
      linarith
  let Wpos : Set α := {y ∈ (W : Set α) | ∃ h : y ∈ W, 0 < c ⟨y, h⟩}
  obtain ⟨f, ⟨a, hf⟩, hfeq⟩ := hW Wpos (fun _ h ↦ h.1)
  have hdot : ∑ x : W, -(c x * (∑ i : Fin k, a i * v x.1 i)) = 0 := by
    have h0 : ∑ i : Fin k, a i * (∑ x : W, c x • v x.1) i = 0 := by rw [hc_sum]; simp
    have h1 : ∑ x : W, c x * (∑ i : Fin k, a i * v x.1 i) = 0 := by
      calc ∑ x : W, c x * (∑ i : Fin k, a i * v x.1 i)
          = ∑ x : W, ∑ i : Fin k, a i * (c x * v x.1 i) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin k, ∑ x : W, a i * (c x * v x.1 i) := Finset.sum_comm
        _ = ∑ i : Fin k, a i * (∑ x : W, c x • v x.1) i :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.mul_sum, Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul]
        _ = 0 := h0
    rw [Finset.sum_neg_distrib, h1, neg_zero]
  have hpos_sum : 0 < ∑ x : W, -(c x * (∑ i : Fin k, a i * v x.1 i)) := by
    refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · by_cases hcx : 0 < c x
      · have hxmem : x.1 ∈ f ⁻¹' {true} ∩ (W : Set α) := by
          rw [hfeq]; exact ⟨x.2, x.2, hcx⟩
        have hfx : f x.1 = true := hxmem.1
        rw [hf x.1, decide_eq_true_eq] at hfx
        nlinarith
      · push Not at hcx
        have hxnot : x.1 ∉ f ⁻¹' {true} ∩ (W : Set α) := by
          rw [hfeq]; rintro ⟨_, _, hpos⟩; linarith
        have hfx : f x.1 ≠ true := fun ht ↦ hxnot ⟨ht, x.2⟩
        rw [hf x.1, ne_eq, decide_eq_true_eq, not_lt] at hfx
        nlinarith
    · have hxmem : x₀.1 ∈ f ⁻¹' {true} ∩ (W : Set α) := by
        rw [hfeq]; exact ⟨x₀.2, x₀.2, hx₀_pos⟩
      have hfx : f x₀.1 = true := hxmem.1
      rw [hf x₀.1, decide_eq_true_eq] at hfx
      nlinarith
  linarith

/-- Growth function of any `s`-ary Boolean combination of concepts from classes `C j`. -/
private lemma growthFunction_boolCombo_le {α : Type*} {s : ℕ}
    (C : Fin s → ConceptClass α Bool) (Φ : (Fin s → Bool) → Bool)
    (G : ConceptClass α Bool)
    (hG : ∀ g ∈ G, ∃ f : Fin s → (α → Bool), (∀ j, f j ∈ C j) ∧
      ∀ x, g x = Φ (fun j ↦ f j x))
    (m : ℕ) :
    growthFunction G m ≤ ∏ j : Fin s, growthFunction (C j) m := by
  classical
  refine growthFunction_le fun x ↦ ?_
  let prodSet : Set (Fin s → Fin m → Bool) := Set.pi Set.univ fun j ↦ restriction (C j) x
  let mapFn : (Fin s → Fin m → Bool) → (Fin m → Bool) := fun F i ↦ Φ (fun j ↦ F j i)
  have hsub : restriction G x ⊆ mapFn '' prodSet := by
    intro v hv
    rw [mem_restriction] at hv
    obtain ⟨g, hg, hgv⟩ := hv
    obtain ⟨f, hfC, hgf⟩ := hG g hg
    refine ⟨fun j i ↦ f j (x i), fun j _ ↦ ?_, funext fun i ↦ ?_⟩
    · rw [mem_restriction]; exact ⟨f j, hfC j, fun _ ↦ rfl⟩
    · dsimp only [mapFn]; rw [← hgf, hgv i]
  have hfin : prodSet.Finite := Set.toFinite _
  have hcard_prod : prodSet.ncard = ∏ j : Fin s, (restriction (C j) x).ncard := by
    have heq : prodSet = ↑(Fintype.piFinset fun j : Fin s ↦ (restriction (C j) x).toFinset) := by
      ext F
      simp [prodSet]
    rw [heq, Set.ncard_coe_finset, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Set.ncard_eq_toFinset_card']
  calc (restriction G x).ncard
      ≤ (mapFn '' prodSet).ncard := Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ prodSet.ncard := Set.ncard_image_le hfin
    _ = ∏ j : Fin s, (restriction (C j) x).ncard := hcard_prod
    _ ≤ ∏ j : Fin s, growthFunction (C j) m :=
        Finset.prod_le_prod fun j _ ↦
          ncard_restriction_le_growthFunction (C j) x

/-- Concept class on `Fin n` (indexing halfspaces `S`) of strict simplex crossings:
`g v j = true` iff the bounding hyperplane of `S j` strictly separates the `D + 1` vertices
`v : Fin (D + 1) → (Fin D → ℝ)`. -/
@[expose] def simplexCrossClass {D n : ℕ} (S : Fin n → Halfspace D) :
    ConceptClass (Fin n) Bool :=
  {g : Fin n → Bool | ∃ v : Fin (D + 1) → (Fin D → ℝ), ∀ j : Fin n,
    g j = decide ((∃ r : Fin (D + 1), ∑ i : Fin D, (S j).normal i * v r i < (S j).offset) ∧
                  (∃ r : Fin (D + 1), (S j).offset < ∑ i : Fin D, (S j).normal i * v r i))}

lemma growthFunction_simplexCross_le {D n : ℕ} (S : Fin n → Halfspace D) (m : ℕ) :
    growthFunction (simplexCrossClass S) m ≤ (m + 1) ^ (2 * (D + 1) * (D + 1)) := by
  classical
  let feat : Fin n → (Fin (D + 1) → ℝ) := fun j ↦
    Fin.snoc (α := fun _ ↦ ℝ) (S j).normal (-(S j).offset)
  let C : Fin (2 * (D + 1)) → ConceptClass (Fin n) Bool := fun _ ↦ linClassLt feat
  let Φ : (Fin (2 * (D + 1)) → Bool) → Bool := fun b ↦
    decide ((∃ r : Fin (D + 1), b ⟨r.1, by omega⟩ = true) ∧
            (∃ r : Fin (D + 1), b ⟨(D + 1) + r.1, by omega⟩ = true))
  have hG : ∀ g ∈ simplexCrossClass S, ∃ f : Fin (2 * (D + 1)) → (Fin n → Bool),
      (∀ t, f t ∈ C t) ∧ ∀ j, g j = Φ (fun t ↦ f t j) := by
    rintro g ⟨v, hg⟩
    let f : Fin (2 * (D + 1)) → (Fin n → Bool) := fun t j ↦
      if ht : t.1 < D + 1 then
        decide (∑ i : Fin (D + 1), (Fin.snoc (α := fun _ ↦ ℝ) (v ⟨t.1, ht⟩) 1) i * feat j i < 0)
      else
        decide (∑ i : Fin (D + 1),
          (-(Fin.snoc (α := fun _ ↦ ℝ) (v ⟨t.1 - (D + 1), by omega⟩) 1)) i * feat j i < 0)
    refine ⟨f, fun t ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [C, linClassLt, f]
      by_cases ht : t.1 < D + 1
      · refine ⟨Fin.snoc (α := fun _ ↦ ℝ) (v ⟨t.1, ht⟩) 1, fun j ↦ by simp [ht]⟩
      · refine ⟨-(Fin.snoc (α := fun _ ↦ ℝ) (v ⟨t.1 - (D + 1), by omega⟩) 1), fun j ↦ by simp [ht]⟩
    · have hdot : ∀ (x : Fin D → ℝ) (j : Fin n),
          ∑ i : Fin (D + 1), (Fin.snoc (α := fun _ ↦ ℝ) x 1) i * feat j i =
            (∑ i : Fin D, (S j).normal i * x i) - (S j).offset := fun x j ↦ by
        rw [Fin.sum_univ_castSucc]
        simp only [feat, Fin.snoc_castSucc, Fin.snoc_last, one_mul]
        have hcomm : ∑ i : Fin D, x i * (S j).normal i = ∑ i : Fin D, (S j).normal i * x i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hcomm]; ring
      have hdot_neg : ∀ (x : Fin D → ℝ) (j : Fin n),
          ∑ i : Fin (D + 1), (-(Fin.snoc (α := fun _ ↦ ℝ) x 1)) i * feat j i =
            (S j).offset - (∑ i : Fin D, (S j).normal i * x i) := fun x j ↦ by
        have h1 : ∑ i : Fin (D + 1), (-(Fin.snoc (α := fun _ ↦ ℝ) x 1)) i * feat j i =
            -(∑ i : Fin (D + 1), (Fin.snoc (α := fun _ ↦ ℝ) x 1) i * feat j i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [Pi.neg_apply]
        rw [h1, hdot x j]; ring
      rw [hg j]
      dsimp only [Φ]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
        refine ⟨⟨r₁, ?_⟩, ⟨r₂, ?_⟩⟩
        · simp only [f, r₁.2, ↓reduceDIte, decide_eq_true_eq, hdot]; linarith
        · have hnot : ¬ ((D + 1) + r₂.1 < D + 1) := by omega
          have hsub : (D + 1) + r₂.1 - (D + 1) = r₂.1 := by omega
          simp only [f, hnot, ↓reduceDIte, decide_eq_true_eq, hdot_neg, hsub]; linarith
      · rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
        refine ⟨⟨r₁, ?_⟩, ⟨r₂, ?_⟩⟩
        · simp only [f, r₁.2, ↓reduceDIte, decide_eq_true_eq, hdot] at hr₁; linarith
        · have hnot : ¬ ((D + 1) + r₂.1 < D + 1) := by omega
          have hsub : (D + 1) + r₂.1 - (D + 1) = r₂.1 := by omega
          simp only [f, hnot, ↓reduceDIte, decide_eq_true_eq, hdot_neg, hsub] at hr₂; linarith
  calc growthFunction (simplexCrossClass S) m
      ≤ ∏ t : Fin (2 * (D + 1)), growthFunction (C t) m :=
        growthFunction_boolCombo_le C Φ _ hG m
    _ ≤ ∏ _t : Fin (2 * (D + 1)), (m + 1) ^ (D + 1) :=
        Finset.prod_le_prod fun _ _ ↦
          growthFunction_le_add_one_pow (linClassLt_vcDim feat) m
    _ = ((m + 1) ^ (D + 1)) ^ (2 * (D + 1)) := by simp
    _ = (m + 1) ^ (2 * (D + 1) * (D + 1)) := by rw [← pow_mul, mul_comm (D + 1)]

/-! ### 3. Uniform Measure on `Fin n` and Halfspace `(1 / t)`-Nets -/

/-- Uniform probability measure on `Fin n` (`n ≥ 1`). -/
private noncomputable def unifFinMeasure (n : ℕ) : Measure (Fin n) :=
  ((n : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_unifFinMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (unifFinMeasure n) := by
  constructor
  have hfin : (Set.univ : Set (Fin n)).Finite := Set.toFinite _
  simp only [unifFinMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_apply_finite _ hfin]
  have hcard : hfin.toFinset.card = n := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [hcard]
  have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top n)

private lemma unifFinMeasure_apply {n : ℕ} (s : Set (Fin n)) :
    unifFinMeasure n s = ((s.ncard : ℝ≥0∞) / (n : ℝ≥0∞)) := by
  have hfin : s.Finite := Set.toFinite s
  simp only [unifFinMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_apply_finite _ hfin, div_eq_mul_inv, mul_comm]
  rw [Set.ncard_eq_toFinset_card s hfin]

/-- **Halfspace `(1 / t)`-Net Theorem** (`main.tex:528`, Haussler–Welzl via `CslibFrontier`):
given `m ≥ 1` points `P` in `ℝ^D` and `t ≥ 1`, there exists `N ⊆ Fin m` of cardinality at most
`⌈8 * t * ((D + 1) * log (48 * t) + log 8)⌉₊` hitting every closed halfspace that contains at
least `m / t` points of `P`. -/
theorem exists_halfspace_epsNet {D m : ℕ} (hm : 1 ≤ m) (P : Fin m → (Fin D → ℝ))
    {t : ℝ} (ht : 1 ≤ t) :
    ∃ N : Finset (Fin m),
      (N.card : ℝ) ≤ 8 * t * ((D + 1 : ℝ) * Real.log (48 * t) + Real.log 8) + 1 ∧
      ∀ h : Halfspace D,
        (m : ℝ) / t ≤ (({i : Fin m | P i ∈ h.toSet}).ncard : ℝ) →
        ∃ i ∈ N, P i ∈ h.toSet := by
  classical
  have ht_pos : 0 < t := by linarith
  let ε : ℝ := 1 / t
  have hε_pos : 0 < ε := div_pos one_pos ht_pos
  have hε_le1 : ε ≤ 1 := (div_le_one ht_pos).mpr ht
  let μ : Measure (Fin m) := unifFinMeasure m
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unifFinMeasure hm
  let feat : Fin m → (Fin (D + 1) → ℝ) := fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) (P i) (-1)
  let G : ConceptClass (Fin m) Bool := linClassLe feat
  let k : ℕ := Nat.ceil (vcSampleSize (D + 1) ε (1 / 2))
  have hk_ge : vcSampleSize (D + 1) ε (1 / 2) ≤ (k : ℝ) := Nat.le_ceil _
  have hbad := measure_pi_not_isEpsNet_le_of_vcSampleSize_le μ (linClassLe_vcDim feat)
    hε_pos hε_le1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hk_ge
  have htot : Measure.pi (fun _ : Fin k ↦ μ) Set.univ = 1 := measure_univ
  have hlt1 : Measure.pi (fun _ : Fin k ↦ μ) {S | ¬ IsEpsNet μ G ε S} <
      Measure.pi (fun _ : Fin k ↦ μ) Set.univ := by
    rw [htot]
    calc Measure.pi (fun _ : Fin k ↦ μ) {S | ¬ IsEpsNet μ G ε S}
        ≤ ENNReal.ofReal (1 / 2) := hbad
      _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
      _ = 1 := ENNReal.ofReal_one
  have hex : ∃ S : Fin k → Fin m, IsEpsNet μ G ε S := by
    by_contra hnone
    push Not at hnone
    have huniv : {S : Fin k → Fin m | ¬ IsEpsNet μ G ε S} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hnone
    rw [huniv] at hlt1
    exact lt_irrefl _ hlt1
  obtain ⟨S, hSnet⟩ := hex
  refine ⟨Finset.univ.image S, ?_, ?_⟩
  · have hcard : ((Finset.univ.image S).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    have h48_eq : 48 / ε = 48 * t := by dsimp only [ε]; field_simp [ht_pos.ne']
    have h8_eq : 8 / ε = 8 * t := by dsimp only [ε]; field_simp [ht_pos.ne']
    have hceil : (k : ℝ) < vcSampleSize (D + 1) ε (1 / 2) + 1 := Nat.ceil_lt_add_one (by
      unfold vcSampleSize
      have h48 : 1 ≤ 48 / ε := by rw [h48_eq]; linarith
      have hlog48 : 0 ≤ Real.log (48 / ε) := Real.log_nonneg h48
      have hlog8 : 0 ≤ Real.log (4 / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
      positivity)
    have hvceq : vcSampleSize (D + 1) ε (1 / 2) =
        8 * t * ((D + 1 : ℝ) * Real.log (48 * t) + Real.log 8) := by
      unfold vcSampleSize; push_cast
      rw [h48_eq, h8_eq, show (4 : ℝ) / (1 / 2) = 8 by norm_num]
    linarith
  · intro h hdeep
    let g : Fin m → Bool := fun i ↦ decide (P i ∈ h.toSet)
    have hgG : g ∈ G := by
      refine ⟨Fin.snoc (α := fun _ ↦ ℝ) h.normal h.offset, fun i ↦ ?_⟩
      dsimp only [g, feat]
      congr 1; apply propext
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_neg, mul_one, Halfspace.mem_toSet]
      constructor <;> intro hh <;> linarith
    have hmeas : ENNReal.ofReal ε ≤ μ {i : Fin m | g i = true} := by
      dsimp only [μ]
      rw [unifFinMeasure_apply]
      have hset : {i : Fin m | g i = true} = {i : Fin m | P i ∈ h.toSet} := by
        ext i; simp [g]
      rw [hset]
      have hm_ne : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
      rw [ENNReal.le_div_iff_mul_le (Or.inl hm_ne) (Or.inl hm_top)]
      have h1 : ENNReal.ofReal ε * (m : ℝ≥0∞) = ENNReal.ofReal ((m : ℝ) / t) := by
        rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hε_pos.le]
        congr 1; dsimp only [ε]; ring
      rw [h1, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hdeep
    obtain ⟨r, hr⟩ := hSnet g hgG hmeas
    refine ⟨S r, Finset.mem_image_of_mem S (Finset.mem_univ r), ?_⟩
    simpa [g] using hr

/-! ### 4. Elementary Exponential Moment & Joint Shallow Random Sample -/

/-- Sum of `3^{|σ|}` over all Boolean vectors `σ : Fin u → Bool` equals `4^u`. -/
private lemma sum_three_pow_card_bool (u : ℕ) :
    ∑ σ : Fin u → Bool, (3 : ℝ) ^ (Finset.univ.filter fun i : Fin u ↦ σ i = true).card =
      (4 : ℝ) ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    let e : (Fin (u + 1) → Bool) ≃ Bool × (Fin u → Bool) :=
      { toFun := fun σ ↦ (σ 0, fun i ↦ σ i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun σ ↦ by ext i; cases i using Fin.cases <;> simp
        right_inv := fun ⟨b, τ⟩ ↦ by ext <;> simp }
    rw [Fintype.sum_equiv e _ (fun p ↦ (3 : ℝ) ^ ((if p.1 then 1 else 0) +
        (Finset.univ.filter fun i : Fin u ↦ p.2 i = true).card)) (fun σ ↦ by
      congr 1
      have hsplit : (Finset.univ.filter fun i : Fin (u + 1) ↦ σ i = true).card =
          (if σ 0 = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin u ↦ σ i.succ = true).card := by
        have h1 : (Finset.univ.filter fun i : Fin (u + 1) ↦ σ i = true).card =
            ∑ i : Fin (u + 1), if σ i = true then 1 else 0 := by simp
        have h2 : (Finset.univ.filter fun i : Fin u ↦ σ i.succ = true).card =
            ∑ i : Fin u, if σ i.succ = true then 1 else 0 := by simp
        rw [h1, h2, Fin.sum_univ_succ]
      simpa [e] using hsplit)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, zero_add, pow_add, pow_one, ← Finset.mul_sum, ih]
    ring

/-- Elementary binomial tail: at most `2^u * (16 / 27)^{u / 4}` Boolean vectors of length `u`
have at least `3/4` of their coordinates equal to `true`. -/
private lemma card_bool_three_quarters_le (u : ℕ) :
    (((Finset.univ : Finset (Fin u → Bool)).filter fun σ ↦
        3 * u ≤ 4 * (Finset.univ.filter fun i : Fin u ↦ σ i = true).card).card : ℝ) ≤
      (2 : ℝ) ^ u * ((16 / 27 : ℝ) ^ ((u : ℝ) / 4)) := by
  let good := (Finset.univ : Finset (Fin u → Bool)).filter fun σ ↦
    3 * u ≤ 4 * (Finset.univ.filter fun i : Fin u ↦ σ i = true).card
  let base : ℝ := (3 : ℝ) ^ ((3 : ℝ) / 4)
  have hbase_pos : 0 < base := by positivity
  have h1 : (good.card : ℝ) * base ^ u ≤ (4 : ℝ) ^ u := by
    calc (good.card : ℝ) * base ^ u
        = ∑ _σ ∈ good, base ^ u := by simp
      _ ≤ ∑ σ ∈ good, (3 : ℝ) ^ (Finset.univ.filter fun i : Fin u ↦ σ i = true).card := by
          refine Finset.sum_le_sum fun σ hσ ↦ ?_
          have hge := (Finset.mem_filter.mp hσ).2
          have hexp : ((3 : ℝ) / 4) * (u : ℝ) ≤
              ((Finset.univ.filter fun i : Fin u ↦ σ i = true).card : ℝ) := by
            have : (3 : ℝ) * (u : ℝ) ≤
                4 * ((Finset.univ.filter fun i : Fin u ↦ σ i = true).card : ℝ) := by
              exact_mod_cast hge
            linarith
          calc base ^ u = ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (u : ℝ) := (Real.rpow_natCast base u).symm
            _ = (3 : ℝ) ^ (((3 : ℝ) / 4) * (u : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
            _ ≤ (3 : ℝ) ^ ((Finset.univ.filter fun i : Fin u ↦ σ i = true).card : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            _ = (3 : ℝ) ^ (Finset.univ.filter fun i : Fin u ↦ σ i = true).card :=
                Real.rpow_natCast _ _
      _ ≤ ∑ σ : Fin u → Bool, (3 : ℝ) ^ (Finset.univ.filter fun i : Fin u ↦ σ i = true).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = (4 : ℝ) ^ u := sum_three_pow_card_bool u
  have hbase_eq : (4 : ℝ) / base = 2 * ((16 / 27 : ℝ) ^ ((1 : ℝ) / 4)) := by
    have h4 : ((4 : ℝ) / base) ^ 4 = (2 * ((16 / 27 : ℝ) ^ ((1 : ℝ) / 4))) ^ 4 := by
      have hb4 : base ^ 4 = 27 := by
        dsimp only [base]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hr4 : ((16 / 27 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 16 / 27 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [div_pow, hb4, mul_pow, hr4]; ring
    have hnn1 : 0 ≤ (4 : ℝ) / base := by positivity
    have hnn2 : 0 ≤ 2 * ((16 / 27 : ℝ) ^ ((1 : ℝ) / 4)) := by positivity
    exact (pow_left_inj₀ hnn1 hnn2 (by norm_num : 4 ≠ 0)).mp h4
  have hpow_eq : (4 : ℝ) ^ u / base ^ u = (2 : ℝ) ^ u * ((16 / 27 : ℝ) ^ ((u : ℝ) / 4)) := by
    rw [← div_pow, hbase_eq, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_eq_div]
  rw [← hpow_eq, le_div_iff₀ (pow_pos hbase_pos u)]
  exact h1

/-- Lifting the `Fin u` tail bound to `Fin m → Bool` when `u` coordinates are active. -/
private lemma card_swap_three_quarters_le {m : ℕ} (s : Finset (Fin m)) (target : Fin m → Bool) :
    (((Finset.univ : Finset (Fin m → Bool)).filter fun σ ↦
        3 * s.card ≤ 4 * (s.filter fun i ↦ σ i = target i).card).card : ℝ) ≤
      (2 : ℝ) ^ m * ((16 / 27 : ℝ) ^ ((s.card : ℝ) / 4)) := by
  classical
  -- Bijection `(Fin m → Bool) ≃ (Fin s.card → Bool) × ({i : Fin m // i ∉ s} → Bool)` shifting by
  -- `target`.
  let eS : s ≃ Fin s.card := s.equivFin
  let e : (Fin m → Bool) ≃ (Fin s.card → Bool) × ({i : Fin m // i ∉ s} → Bool) :=
    { toFun := fun σ ↦
        (fun r ↦ decide (σ (eS.symm r).1 = target (eS.symm r).1), fun i ↦ σ i.1)
      invFun := fun ⟨τ, ρ⟩ i ↦
        if hi : i ∈ s then
          if τ (eS ⟨i, hi⟩) then target i else !(target i)
        else ρ ⟨i, hi⟩
      left_inv := fun σ ↦ by
        ext i; by_cases hi : i ∈ s
        · simp only [hi, ↓reduceDIte, Equiv.symm_apply_apply]
          cases h1 : σ i <;> cases h2 : target i <;> simp
        · simp [hi]
      right_inv := fun ⟨τ, ρ⟩ ↦ by
        refine Prod.ext (funext fun r ↦ ?_) (funext fun i ↦ ?_)
        · simp only [(eS.symm r).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
          cases h1 : τ r <;> cases h2 : target (eS.symm r).1 <;> simp
        · simp [i.2] }
  let A : Finset (Fin s.card → Bool) :=
    Finset.univ.filter fun τ ↦ 3 * s.card ≤ 4 * (Finset.univ.filter fun r ↦ τ r = true).card
  let B : Finset ({i : Fin m // i ∉ s} → Bool) := Finset.univ
  have hbij : ((Finset.univ : Finset (Fin m → Bool)).filter fun σ ↦
        3 * s.card ≤ 4 * (s.filter fun i ↦ σ i = target i).card).card =
      (A ×ˢ B).card := by
    refine Finset.card_bij (fun σ _ ↦ e σ) (fun σ hσ ↦ ?_)
      (fun σ₁ _ σ₂ _ h ↦ e.injective h) (fun p hp ↦ ?_)
    · have hge := (Finset.mem_filter.mp hσ).2
      have hcnt : (Finset.univ.filter fun r : Fin s.card ↦ (e σ).1 r = true).card =
          (s.filter fun i ↦ σ i = target i).card := by
        refine Finset.card_bij (fun r _ ↦ (eS.symm r).1) (fun r hr ↦ ?_)
          (fun r₁ _ r₂ _ h ↦ eS.symm.injective (Subtype.ext h)) (fun i hi ↦ ?_)
        · have ht := (Finset.mem_filter.mp hr).2
          simp only [e, Equiv.coe_fn_mk, decide_eq_true_eq] at ht
          exact Finset.mem_filter.mpr ⟨(eS.symm r).2, ht⟩
        · obtain ⟨his, hti⟩ := Finset.mem_filter.mp hi
          refine ⟨eS ⟨i, his⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simp [e, hti]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt ▸ hge⟩,
        Finset.mem_univ _⟩
    · refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      have hge := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have hcnt : (Finset.univ.filter fun r : Fin s.card ↦ p.1 r = true).card =
          (s.filter fun i ↦ e.symm p i = target i).card := by
        refine Finset.card_bij (fun r _ ↦ (eS.symm r).1) (fun r hr ↦ ?_)
          (fun r₁ _ r₂ _ h ↦ eS.symm.injective (Subtype.ext h)) (fun i hi ↦ ?_)
        · have ht := (Finset.mem_filter.mp hr).2
          refine Finset.mem_filter.mpr ⟨(eS.symm r).2, ?_⟩
          simp [e, (eS.symm r).2, ht]
        · obtain ⟨his, hti⟩ := Finset.mem_filter.mp hi
          refine ⟨eS ⟨i, his⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simp only [e, Equiv.coe_fn_symm_mk, his, ↓reduceDIte] at hti
          cases hp1 : p.1 (eS ⟨i, his⟩)
          · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hti
            exact absurd hti (by cases target i <;> decide)
          · rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt ▸ hge⟩
  have hBcard : B.card = 2 ^ (m - s.card) := by
    have hcomp : Fintype.card {i : Fin m // i ∉ s} = m - s.card := by
      have h := Finset.card_compl s
      rw [Fintype.card_fin] at h
      simp [Fintype.card_subtype_compl, Fintype.card_fin]
    simp [B, hcomp]
  rw [hbij, Finset.card_product, hBcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hA := card_bool_three_quarters_le s.card
  have hsm : s.card ≤ m := by simpa using Finset.card_le_univ s
  calc (A.card : ℝ) * (2 : ℝ) ^ (m - s.card)
      ≤ ((2 : ℝ) ^ s.card * ((16 / 27 : ℝ) ^ ((s.card : ℝ) / 4))) * (2 : ℝ) ^ (m - s.card) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _ = ((2 : ℝ) ^ s.card * (2 : ℝ) ^ (m - s.card)) * ((16 / 27 : ℝ) ^ ((s.card : ℝ) / 4)) := by
        ring
    _ = (2 : ℝ) ^ m * ((16 / 27 : ℝ) ^ ((s.card : ℝ) / 4)) := by
        rw [← pow_add, Nat.add_sub_of_le hsm]

/-- Elementary log bound: `Real.log (27 / 16) > 1 / 2`. -/
private lemma one_half_lt_log_27_div_16 : (1 / 2 : ℝ) < Real.log (27 / 16) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp : Real.exp 1 < (27 / 16 : ℝ) ^ 2 := by
    have h1 := Real.exp_one_lt_d9
    linarith
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hlt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- **Joint Shallow Sample Theorem**: for every dimension `D ≥ 1`, there exists a constant
`C_samp > 0` (depending only on `D`) such that for every `n ≥ 1`, every `S : Fin n → Halfspace D`,
and every integer `r ≥ 2`, there exists a sample `R : Fin m → Fin n` of size
`m ≤ C_samp * r * (Nat.log 2 r + 1)` and a level cap `k' ≤ 10 * C_samp * (Nat.log 2 r + 1)` such
that:
1. **(1/r)-net for strict simplex crossings**: every simplex `v : Fin (D + 1) → (Fin D → ℝ)`
   strictly separated by at least `n / r` halfspaces of `S` is strictly separated by some `S (R i)`.
2. **Low-level preservation**: every point `x ∈ ℝ^D` belonging to at most `n / r` halfspaces of `S`
   belongs to at most `k'` sample halfspaces `S (R i)` (counted over `i : Fin m`). -/
theorem exists_shallow_sample (D : ℕ) :
    ∃ Csamp : ℕ, 1 ≤ Csamp ∧ ∀ {n r : ℕ}, 1 ≤ n → 2 ≤ r →
      ∀ (S : Fin n → Halfspace D),
        ∃ (m k' : ℕ) (R : Fin m → Fin n),
          1 ≤ m ∧ m ≤ Csamp * r * (Nat.log 2 r + 1) ∧
          k' ≤ 10 * Csamp * (Nat.log 2 r + 1) ∧
          (∀ v : Fin (D + 1) → (Fin D → ℝ),
            (n : ℝ) / (r : ℝ) ≤
              (({j : Fin n |
                (∃ q : Fin (D + 1), ∑ i : Fin D, (S j).normal i * v q i < (S j).offset) ∧
                (∃ q : Fin (D + 1), (S j).offset < ∑ i : Fin D, (S j).normal i * v q i)}).ncard :
                ℝ) →
            ∃ t : Fin m,
              (∃ q : Fin (D + 1), ∑ i : Fin D, (S (R t)).normal i * v q i < (S (R t)).offset) ∧
              (∃ q : Fin (D + 1), (S (R t)).offset < ∑ i : Fin D, (S (R t)).normal i * v q i)) ∧
          (∀ x : Fin D → ℝ,
            (({j : Fin n | x ∈ (S j).toSet}).ncard : ℝ) ≤ (n : ℝ) / (r : ℝ) →
            ({t : Fin m | x ∈ (S (R t)).toSet}).ncard ≤ k') := by
  classical
  let d0 : ℕ := 2 * (D + 1) * (D + 1)
  let logD : ℕ := Nat.log 2 (d0 + 1) + 10
  let Csamp : ℕ := 200 * (d0 + 1) * logD
  have hlogD_ge : 10 ≤ logD := by dsimp only [logD]; omega
  have hCsamp_ge : 2000 ≤ Csamp := by
    have h1 : 1 ≤ d0 + 1 := Nat.succ_pos _
    have h2 : 200 * 1 * 10 ≤ 200 * (d0 + 1) * logD :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 200 h1) hlogD_ge
    simpa [Csamp] using h2
  have hCsamp_pos : 1 ≤ Csamp := by omega
  refine ⟨Csamp, hCsamp_pos, fun {n r} hn hr S ↦ ?_⟩
  let Lr : ℕ := Nat.log 2 r + 1
  have hLr_pos : 1 ≤ Lr := by omega
  let m : ℕ := Csamp * r * Lr
  have hm_pos : 1 ≤ m :=
    Nat.mul_pos (Nat.mul_pos (by omega : 0 < Csamp) (by omega : 0 < r)) (by omega : 0 < Lr)
  let k' : ℕ := 8 * Csamp * Lr + 8
  have hk'_le : k' ≤ 10 * Csamp * Lr := by
    have h1 : 2 * 2000 * 1 ≤ 2 * Csamp * Lr :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hCsamp_ge) hLr_pos
    have h2 : 8 ≤ 2 * Csamp * Lr := le_trans (by norm_num) h1
    calc k' = 8 * Csamp * Lr + 8 := rfl
      _ ≤ 8 * Csamp * Lr + 2 * Csamp * Lr := Nat.add_le_add_left h2 _
      _ = 10 * Csamp * Lr := by ring
  let μ : Measure (Fin n) := unifFinMeasure n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unifFinMeasure hn
  let ν : Measure (Fin m → Fin n) := Measure.pi (fun _ : Fin m ↦ μ)
  have : IsProbabilityMeasure ν := inferInstance
  -- Common log upper bound on `2 * m + 1` in terms of `logD * Lr`!
  have hlog2m : Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) * (logD : ℝ) * (Lr : ℝ) := by
    have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ Lr := by
      have : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
      exact_mod_cast this.le
    have hLr_le : (Lr : ℝ) ≤ (2 : ℝ) ^ Lr := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Lr)).le
    have hCs_le : (Csamp : ℝ) ≤ (2 : ℝ) ^ (2 * logD) := by
      have hd1 : d0 + 1 ≤ 2 ^ (Nat.log 2 (d0 + 1) + 1) :=
        (Nat.lt_pow_succ_log_self (by norm_num) (d0 + 1)).le
      have hlogd : logD ≤ 2 ^ logD := (Nat.lt_two_pow_self).le
      have hnat : Csamp ≤ 2 ^ (2 * logD) := by
        dsimp only [Csamp]
        have h200 : 200 ≤ 2 ^ 8 := by norm_num
        calc 200 * (d0 + 1) * logD
            ≤ 2 ^ 8 * 2 ^ (Nat.log 2 (d0 + 1) + 1) * 2 ^ logD :=
              Nat.mul_le_mul (Nat.mul_le_mul h200 hd1) hlogd
          _ = 2 ^ (8 + (Nat.log 2 (d0 + 1) + 1) + logD) := by
              rw [← pow_add, ← pow_add]
          _ ≤ 2 ^ (2 * logD) := Nat.pow_le_pow_right (by norm_num) (by dsimp only [logD]; omega)
      exact_mod_cast hnat
    have h2m_le : ((2 * m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * logD + 2 * Lr + 2) := by
      have h1 : ((2 * m + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
        have : 2 * m + 1 ≤ 4 * m := by omega
        exact_mod_cast this
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (2 * logD) * (2 : ℝ) ^ Lr * (2 : ℝ) ^ Lr := by
        dsimp only [m]; push_cast
        exact mul_le_mul (mul_le_mul hCs_le hr_le (by positivity) (by positivity))
          hLr_le (by positivity) (by positivity)
      calc ((2 * m + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := h1
        _ ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * logD) * (2 : ℝ) ^ Lr * (2 : ℝ) ^ Lr) := by
            have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            rw [this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 : ℝ) ^ (2 * logD + 2 * Lr + 2) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hlog_le := Real.log_le_log (by positivity) h2m_le
    rw [Real.log_pow] at hlog_le
    have hcast : ((2 * logD + 2 * Lr + 2 : ℕ) : ℝ) ≤ (4 : ℝ) * (logD : ℝ) * (Lr : ℝ) := by
      have h1 : 2 * logD ≤ 2 * logD * Lr := Nat.le_mul_of_pos_right _ (by omega)
      have h2a : 2 * 10 * Lr ≤ 2 * logD * Lr :=
        Nat.mul_le_mul_right Lr (Nat.mul_le_mul_left 2 hlogD_ge)
      have h2b : 2 * Lr + 2 ≤ 2 * 10 * Lr := by omega
      have h2 : 2 * Lr + 2 ≤ 2 * logD * Lr := h2b.trans h2a
      have hnat : 2 * logD + 2 * Lr + 2 ≤ 4 * logD * Lr := by
        calc 2 * logD + (2 * Lr + 2) ≤ 2 * logD * Lr + 2 * logD * Lr := Nat.add_le_add h1 h2
          _ = 4 * logD * Lr := by ring
      exact_mod_cast hnat
    calc Real.log ((2 * m + 1 : ℕ) : ℝ)
        ≤ ((2 * logD + 2 * Lr + 2 : ℕ) : ℝ) * Real.log 2 := hlog_le
      _ ≤ ((2 * logD + 2 * Lr + 2 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le1 (by positivity)
      _ ≤ (4 : ℝ) * (logD : ℝ) * (Lr : ℝ) := by linarith
  -- **Event 1**: `R` fails to be a `(1 / r)`-net for `simplexCrossClass S` (probability `≤ 1 / 4`).
  let ε : ℝ := 1 / (r : ℝ)
  have hε_pos : 0 < ε := by positivity
  let Bad1 : Set (Fin m → Fin n) := {R | ¬ IsEpsNet μ (simplexCrossClass S) ε R}
  have hBad1 : ν Bad1 ≤ ENNReal.ofReal (1 / 4) := by
    have h8 : 8 ≤ ε * (m : ℝ) := by
      dsimp only [ε, m]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have h1 : 8 * r ≤ Csamp * r := Nat.mul_le_mul_right r (by omega)
      have h2 : Csamp * r ≤ Csamp * r * Lr := Nat.le_mul_of_pos_right _ (by omega)
      exact_mod_cast h1.trans h2
    have hgrow : 2 * (growthFunction (simplexCrossClass S) (m + m) : ℝ) ≤
        (1 / 4 : ℝ) * (2 : ℝ) ^ ⌈ε * (m : ℝ) / 2⌉₊ := by
      have hg1 : (growthFunction (simplexCrossClass S) (m + m) : ℝ) ≤
          ((2 * m + 1 : ℕ) : ℝ) ^ d0 := by
        have hnat : growthFunction (simplexCrossClass S) (m + m) ≤ (2 * m + 1) ^ d0 := by
          have := growthFunction_simplexCross_le S (m + m)
          rwa [show m + m + 1 = 2 * m + 1 by omega] at this
        exact_mod_cast hnat
      have hceil_ge : ((Csamp * Lr / 2 : ℕ) : ℝ) ≤ (⌈ε * (m : ℝ) / 2⌉₊ : ℝ) := by
        have h1 : ε * (m : ℝ) / 2 = ((Csamp * Lr : ℕ) : ℝ) / 2 := by
          dsimp only [ε, m]; push_cast
          field_simp [(show (r : ℝ) ≠ 0 by positivity)]
        have h2 : ((Csamp * Lr / 2 : ℕ) : ℝ) ≤ ((Csamp * Lr : ℕ) : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self (Csamp * Lr) 2
        exact h2.trans (h1 ▸ Nat.le_ceil _)
      have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
      have hlog_ineq : Real.log (8 * ((2 * m + 1 : ℕ) : ℝ) ^ d0) ≤
          Real.log ((2 : ℝ) ^ ⌈ε * (m : ℝ) / 2⌉₊) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
        have hlog8 : Real.log 8 ≤ 3 := by
          have h8e : (8 : ℝ) = 2 ^ 3 := by norm_num
          rw [h8e, Real.log_pow]
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
          push_cast; linarith
        let B : ℝ := ((d0 + 1 : ℕ) : ℝ) * (logD : ℝ) * (Lr : ℝ)
        have hB_ge3 : (3 : ℝ) ≤ B := by
          have h1 : 1 * 10 * 1 ≤ (d0 + 1) * logD * Lr :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos d0) hlogD_ge) hLr_pos
          have h3 : 3 ≤ (d0 + 1) * logD * Lr := le_trans (by norm_num) h1
          dsimp only [B]; exact_mod_cast h3
        have hlhs : Real.log 8 + (d0 : ℝ) * Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ 5 * B := by
          have hmul : (d0 : ℝ) * Real.log ((2 * m + 1 : ℕ) : ℝ) ≤
              (d0 : ℝ) * ((4 : ℝ) * (logD : ℝ) * (Lr : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2m (Nat.cast_nonneg d0)
          have hmul2 : (d0 : ℝ) * ((4 : ℝ) * (logD : ℝ) * (Lr : ℝ)) ≤ 4 * B := by
            dsimp only [B]
            have hd0le : (d0 : ℝ) ≤ ((d0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d0
            have hnn : 0 ≤ (4 : ℝ) * (logD : ℝ) * (Lr : ℝ) := by positivity
            calc (d0 : ℝ) * ((4 : ℝ) * (logD : ℝ) * (Lr : ℝ))
                ≤ ((d0 + 1 : ℕ) : ℝ) * ((4 : ℝ) * (logD : ℝ) * (Lr : ℝ)) :=
                  mul_le_mul_of_nonneg_right hd0le hnn
              _ = 4 * (((d0 + 1 : ℕ) : ℝ) * (logD : ℝ) * (Lr : ℝ)) := by ring
          linarith
        have hrhs : 50 * B ≤ (⌈ε * (m : ℝ) / 2⌉₊ : ℝ) * Real.log 2 := by
          have hhalf : 100 * (d0 + 1) * logD * Lr ≤ Csamp * Lr / 2 := by
            have heq : Csamp * Lr = 2 * (100 * (d0 + 1) * logD * Lr) := by dsimp only [Csamp]; ring
            rw [heq, Nat.mul_div_cancel_left _ (by norm_num)]
          have hhalfR : 100 * B ≤ (⌈ε * (m : ℝ) / 2⌉₊ : ℝ) := by
            have h1 : (100 * (d0 + 1) * logD * Lr : ℕ) ≤ Csamp * Lr / 2 := hhalf
            have h2 : ((100 * (d0 + 1) * logD * Lr : ℕ) : ℝ) ≤ ((Csamp * Lr / 2 : ℕ) : ℝ) := by
              exact_mod_cast h1
            have h3 : ((100 * (d0 + 1) * logD * Lr : ℕ) : ℝ) = 100 * B := by
              dsimp only [B]; push_cast; ring
            rw [h3] at h2
            exact h2.trans hceil_ge
          calc 50 * B = (100 * B) * (1 / 2) := by ring
            _ ≤ (⌈ε * (m : ℝ) / 2⌉₊ : ℝ) * Real.log 2 :=
                mul_le_mul hhalfR hlog2_gt (by norm_num) (Nat.cast_nonneg _)
        linarith
      have hexp_ineq : 8 * ((2 * m + 1 : ℕ) : ℝ) ^ d0 ≤ (2 : ℝ) ^ ⌈ε * (m : ℝ) / 2⌉₊ :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_ineq
      linarith
    exact measure_pi_not_isEpsNet_le_of_growthFunction_le μ (simplexCrossClass S) h8 hgrow
  -- **Event 2**: some `x ∈ ℝ^D` has `≤ n / r` halfspaces of `S` containing `x` yet `> k'` in `R`.
  let featP : Fin n → (Fin (D + 1) → ℝ) := fun j ↦
    Fin.snoc (α := fun _ ↦ ℝ) (S j).normal (-(S j).offset)
  let Gpt : ConceptClass (Fin n) Bool := linClassLe featP
  let countIn : (Fin m → Fin n) → (Fin n → Bool) → ℕ := fun R g ↦
    (Finset.univ.filter fun t : Fin m ↦ g (R t) = true).card
  let Bad2 : Set (Fin m → Fin n) :=
    {R | ∃ g ∈ Gpt, μ {j | g j = true} ≤ ENNReal.ofReal ε ∧ k' < countIn R g}
  have hBad2 : ν Bad2 ≤ ENNReal.ofReal (1 / 4) := by
    let J : Set ((Fin m → Fin n) × (Fin m → Fin n)) :=
      {z | ∃ g ∈ Gpt, k' < countIn z.1 g ∧ 4 * countIn z.2 g ≤ k'}
    have hJmeas : MeasurableSet J := Set.Finite.measurableSet (Set.toFinite J)
    -- Step 2a: for every `R ∈ Bad2`, `ν {R' | (R, R') ∈ J} ≥ 1 / 2` (by Markov's inequality!).
    have hfib : ∀ R ∈ Bad2, (1 / 2 : ℝ≥0∞) ≤ ν (Prod.mk R ⁻¹' J) := by
      rintro R ⟨g, hgG, hμg, hgt⟩
      -- By Markov on `R' ↦ countIn R' g`: `E[countIn R' g] = m * μ(g) ≤ m * ε = Csamp * Lr ≤ k' /
      -- 8`.
      have hexp : ∫⁻ R' : Fin m →
        Fin n, (countIn R' g : ℝ≥0∞) ∂ν ≤ ENNReal.ofReal (k' / 8 : ℝ) := by
        have hsum : ∀ R' : Fin m → Fin n, (countIn R' g : ℝ≥0∞) =
            ∑ t : Fin m, ({j : Fin n | g j = true}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (R' t)) := by
          intro R'
          dsimp only [countIn]
          rw [← Finset.sum_boole]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hgt' : g (R' t) = true <;> simp [hgt']
        simp_rw [hsum]
        have hlin_sum : ∀ (Sfin : Finset (Fin m)),
            ∫⁻ R' : Fin m → Fin n,
              (∑ t ∈ Sfin, ({j : Fin n | g j = true}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (R' t))) ∂ν =
            ∑ t ∈ Sfin, ∫⁻ R' : Fin m → Fin n,
              ({j : Fin n | g j = true}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (R' t)) ∂ν := by
          intro Sfin
          induction Sfin using Finset.induction with
          | empty => simp
          | @insert a Sfin ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hma : Measurable fun R' : Fin m → Fin n ↦
                ({j : Fin n | g j = true}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (R' a)) :=
              (Measurable.indicator measurable_const
                (Set.Finite.measurableSet (Set.toFinite _))).comp (measurable_pi_apply a)
            rw [lintegral_add_left hma, ih]
        rw [hlin_sum]
        have hterm : ∀ t : Fin m,
            ∫⁻ R' : Fin m → Fin n,
              ({j : Fin n | g j = true}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (R' t)) ∂ν =
            μ {j : Fin n | g j = true} := by
          intro t
          have hmp : MeasurePreserving (fun R' : Fin m → Fin n ↦ R' t) ν μ :=
            measurePreserving_eval (fun _ : Fin m ↦ μ) t
          rw [hmp.lintegral_comp (Measurable.indicator measurable_const
            (Set.Finite.measurableSet (Set.toFinite _)))]
          simp [lintegral_indicator (Set.Finite.measurableSet (Set.toFinite _))]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (m : ℝ≥0∞) * μ {j | g j = true}
            ≤ (m : ℝ≥0∞) * ENNReal.ofReal ε := mul_le_mul_of_nonneg_left hμg zero_le
          _ = ENNReal.ofReal ((m : ℝ) * ε) := by
              rw [← ENNReal.ofReal_natCast m, ENNReal.ofReal_mul (Nat.cast_nonneg m)]
          _ ≤ ENNReal.ofReal ((k' : ℝ) / 8) := ENNReal.ofReal_le_ofReal (by
              have hme : (m : ℝ) * ε = (Csamp * Lr : ℕ) := by
                dsimp only [m, ε]; push_cast
                field_simp [(show (r : ℝ) ≠ 0 by positivity)]
              rw [hme]; dsimp only [k']; push_cast; linarith)
      let badR' : Set (Fin m → Fin n) := {R' | k' < 4 * countIn R' g}
      have hbadR'_le : ν badR' ≤ 1 / 2 := by
        have hmarkov : ((k' / 4 : ℝ≥0∞)) * ν badR' ≤
            ∫⁻ R' : Fin m → Fin n, (countIn R' g : ℝ≥0∞) ∂ν := by
          have hsub : ∀ R' ∈ badR', ENNReal.ofReal ((k' : ℝ) / 4) ≤ (countIn R' g : ℝ≥0∞) := by
            intro R' hR'
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (by
              have h1 : (k' : ℝ) < 4 * (countIn R' g : ℝ) := by exact_mod_cast hR'
              linarith)
          have h1 := setLIntegral_le_lintegral (μ := ν) badR' (fun R' ↦ (countIn R' g : ℝ≥0∞))
          have h2 : ENNReal.ofReal ((k' : ℝ) / 4) * ν badR' ≤
              ∫⁻ R' in badR', (countIn R' g : ℝ≥0∞) ∂ν := by
            calc ENNReal.ofReal ((k' : ℝ) / 4) * ν badR'
                = ∫⁻ _ in badR', ENNReal.ofReal ((k' : ℝ) / 4) ∂ν := by
                  rw [setLIntegral_const]
              _ ≤ ∫⁻ R' in badR', (countIn R' g : ℝ≥0∞) ∂ν := setLIntegral_mono'
                  (Set.Finite.measurableSet (Set.toFinite _)) hsub
          have heq : ENNReal.ofReal ((k' : ℝ) / 4) = (k' : ℝ≥0∞) / 4 := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast,
              ENNReal.ofReal_ofNat]
          rw [← heq]; exact h2.trans h1
        have hle8 : (k' : ℝ≥0∞) / 4 * ν badR' ≤ (k' : ℝ≥0∞) / 8 := by
          have heq8 : ENNReal.ofReal ((k' : ℝ) / 8) = (k' : ℝ≥0∞) / 8 := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast,
              ENNReal.ofReal_ofNat]
          exact hmarkov.trans (hexp.trans_eq heq8)
        have hk'_ne : (k' : ℝ≥0∞) ≠ 0 := by dsimp only [k']; positivity
        have hk'_top : (k' : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k'
        have h4_ne : (k' : ℝ≥0∞) / 4 ≠ 0 :=
          ENNReal.div_ne_zero.mpr ⟨hk'_ne, ENNReal.ofNat_ne_top⟩
        have h4_top : (k' : ℝ≥0∞) / 4 ≠ ⊤ := ENNReal.div_ne_top hk'_top (by norm_num)
        have hrhs : (k' : ℝ≥0∞) / 8 = ((k' : ℝ≥0∞) / 4) * (1 / 2) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, one_div, mul_assoc,
            ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        rw [hrhs] at hle8
        exact (ENNReal.mul_le_mul_iff_right h4_ne h4_top).mp hle8
      have hcompl_sub : badR'ᶜ ⊆ Prod.mk R ⁻¹' J := by
        intro R' hR'
        exact ⟨g, hgG, hgt, not_lt.mp hR'⟩
      have hcompl_ge : (1 / 2 : ℝ≥0∞) ≤ ν badR'ᶜ := by
        rw [prob_compl_eq_one_sub (Set.Finite.measurableSet (Set.toFinite _))]
        have hsum : ν badR' + 1 / 2 ≤ 1 := by
          calc ν badR' + 1 / 2 ≤ 1 / 2 + 1 / 2 := add_le_add_left hbadR'_le _
            _ = 1 := ENNReal.add_halves 1
        exact ENNReal.le_sub_of_add_le_left (measure_ne_top ν badR') hsum
      exact hcompl_ge.trans (measure_mono hcompl_sub)
    -- Step 2b: symmetrization bound on every fixed `(R₁, R₂)` via `card_swap_three_quarters_le`!
    let Kbound : ℝ≥0∞ :=
      ENNReal.ofReal (((2 * m + 1 : ℕ) : ℝ) ^ (D + 1) *
        ((16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4)))
    have hKsym : ∀ z : (Fin m → Fin n) × (Fin m → Fin n),
        ((Finset.univ.filter fun σ : Fin m → Bool ↦ swapSamples σ z ∈ J).card : ℝ≥0∞) ≤
          2 ^ m * Kbound := by
      intro z
      -- Map each `g ∈ Gpt` to its restriction on the `2 * m` coordinates `Fin.append z.1 z.2`!
      let x2m : Fin (m + m) → Fin n := fun i ↦
        if hi : i.1 < m then z.1 ⟨i.1, hi⟩ else z.2 ⟨i.1 - m, by omega⟩
      let pats : Finset (Fin (m + m) → Bool) := (restriction Gpt x2m).toFinset
      have hpats_card : pats.card ≤ (2 * m + 1) ^ (D + 1) := by
        have h1 : (restriction Gpt x2m).ncard ≤ growthFunction Gpt (m + m) :=
          ncard_restriction_le_growthFunction Gpt x2m
        have h2 : growthFunction Gpt (m + m) ≤ (m + m + 1) ^ (D + 1) :=
          growthFunction_le_add_one_pow (linClassLe_vcDim featP) (m + m)
        rw [← Set.ncard_eq_toFinset_card']
        exact h1.trans (by simpa [two_mul] using h2)
      -- For each pattern `v ∈ pats`, bound the number of `σ` realizing `J` for `v`.
      let badFor : (Fin (m + m) → Bool) → Finset (Fin m → Bool) := fun v ↦
        Finset.univ.filter fun σ : Fin m → Bool ↦
          k' < (Finset.univ.filter fun t : Fin m ↦
              (if σ t then v ⟨m + t.1, by omega⟩ else v ⟨t.1, by omega⟩) = true).card ∧
          4 * (Finset.univ.filter fun t : Fin m ↦
              (if σ t then v ⟨t.1, by omega⟩ else v ⟨m + t.1, by omega⟩) = true).card ≤ k'
      have hcov : (Finset.univ.filter fun σ : Fin m → Bool ↦ swapSamples σ z ∈ J) ⊆
          pats.biUnion badFor := by
        intro σ hσ
        obtain ⟨g, hgG, hleft, hright⟩ := (Finset.mem_filter.mp hσ).2
        let v : Fin (m + m) → Bool := fun i ↦ g (x2m i)
        have hv_mem : v ∈ pats := by
          rw [Set.mem_toFinset, mem_restriction]; exact ⟨g, hgG, fun _ ↦ rfl⟩
        refine Finset.mem_biUnion.mpr ⟨v, hv_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_, ?_⟩⟩
        · convert hleft using 2
          ext t; simp [v, x2m, fst_swapSamples_apply]; split_ifs <;> simp
        · convert hright using 3
          ext t; simp [v, x2m, snd_swapSamples_apply]; split_ifs <;> simp
      have hpat_bound : ∀ v : Fin (m + m) → Bool,
          ((badFor v).card : ℝ) ≤ (2 : ℝ) ^ m * ((16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4)) := by
        intro v
        let vL : Fin m → Bool := fun t ↦ v ⟨t.1, by omega⟩
        let vR : Fin m → Bool := fun t ↦ v ⟨m + t.1, by omega⟩
        let unp : Finset (Fin m) := Finset.univ.filter fun t ↦ vL t ≠ vR t
        let both : Finset (Fin m) := Finset.univ.filter fun t ↦ vL t = true ∧ vR t = true
        let target : Fin m → Bool := fun t ↦ decide (vR t = true)
        by_cases hunp : 3 * k' ≤ 4 * unp.card
        · have hsub : badFor v ⊆ Finset.univ.filter fun σ : Fin m → Bool ↦
              3 * unp.card ≤ 4 * (unp.filter fun t ↦ σ t = target t).card := by
            intro σ hσ
            obtain ⟨hL, hR⟩ := (Finset.mem_filter.mp hσ).2
            let X := (unp.filter fun t ↦ σ t = target t).card
            let Y := (unp.filter fun t ↦ σ t ≠ target t).card
            have hXY : X + Y = unp.card := Finset.card_filter_add_card_filter_not _
            have hL_eq : (Finset.univ.filter fun t : Fin m ↦
                (if σ t then v ⟨m + t.1, by omega⟩ else v ⟨t.1, by omega⟩) = true).card =
                both.card + X := by
              have hdisj : Disjoint both (unp.filter fun t ↦ σ t = target t) := by
                rw [Finset.disjoint_left]; intro t h1 h2
                have hb := (Finset.mem_filter.mp h1).2
                have hu := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
                exact hu (hb.1.trans hb.2.symm)
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1; ext t
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
                both, unp, target]
              change (if σ t then vR t else vL t) = true ↔ _
              cases σ t <;> cases vL t <;> cases vR t <;> decide
            have hR_eq : (Finset.univ.filter fun t : Fin m ↦
                (if σ t then v ⟨t.1, by omega⟩ else v ⟨m + t.1, by omega⟩) = true).card =
                both.card + Y := by
              have hdisj : Disjoint both (unp.filter fun t ↦ σ t ≠ target t) := by
                rw [Finset.disjoint_left]; intro t h1 h2
                have hb := (Finset.mem_filter.mp h1).2
                have hu := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
                exact hu (hb.1.trans hb.2.symm)
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1; ext t
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
                both, unp, target]
              change (if σ t then vL t else vR t) = true ↔ _
              cases σ t <;> cases vL t <;> cases vR t <;> decide
            rw [hL_eq] at hL; rw [hR_eq] at hR
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, by omega⟩
          have hsubR : ((badFor v).card : ℝ) ≤
              (((Finset.univ : Finset (Fin m → Bool)).filter fun σ ↦
                3 * unp.card ≤ 4 * (unp.filter fun t ↦ σ t = target t).card).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have h1 : ((badFor v).card : ℝ) ≤
              (2 : ℝ) ^ m * ((16 / 27 : ℝ) ^ ((unp.card : ℝ) / 4)) :=
            hsubR.trans (card_swap_three_quarters_le unp target)
          have hexp : (3 * (k' : ℝ) / 4) / 4 ≤ (unp.card : ℝ) / 4 := by
            have : (3 : ℝ) * (k' : ℝ) ≤ 4 * (unp.card : ℝ) := by exact_mod_cast hunp
            linarith
          exact h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp) (by positivity))
        · -- If `4 * unp.card < 3 * k'`, then `badFor v = ∅`!
          have hemp : badFor v = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro σ hσ
            obtain ⟨hL, hR⟩ := (Finset.mem_filter.mp hσ).2
            have hdiff : (Finset.univ.filter fun t : Fin m ↦
                (if σ t then v ⟨m + t.1, by omega⟩ else v ⟨t.1, by omega⟩) = true).card ≤
                (Finset.univ.filter fun t : Fin m ↦
                  (if σ t then v ⟨t.1, by omega⟩ else v ⟨m + t.1, by omega⟩) = true).card +
                  unp.card := by
              have hsub : (Finset.univ.filter fun t : Fin m ↦
                  (if σ t then v ⟨m + t.1, by omega⟩ else v ⟨t.1, by omega⟩) = true) ⊆
                  (Finset.univ.filter fun t : Fin m ↦
                    (if σ t then v ⟨t.1, by omega⟩ else v ⟨m + t.1, by omega⟩) = true) ∪ unp := by
                intro t ht
                simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
                  unp] at ht ⊢
                change (if σ t then vR t else vL t) = true at ht
                change (if σ t then vL t else vR t) = true ∨ vL t ≠ vR t
                cases hst : σ t <;> cases h1 : vL t <;> cases h2 : vR t <;> simp_all
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            omega
          rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      have hreal : (((Finset.univ.filter fun σ : Fin m →
        Bool ↦ swapSamples σ z ∈ J).card : ℕ) : ℝ) ≤
          (2 : ℝ) ^ m * (((2 * m + 1 : ℕ) : ℝ) ^ (D + 1) *
            ((16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4))) := by
        calc (((Finset.univ.filter fun σ : Fin m → Bool ↦ swapSamples σ z ∈ J).card : ℕ) : ℝ)
            ≤ ((pats.biUnion badFor).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
          _ ≤ ∑ v ∈ pats, ((badFor v).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ pats, ((2 : ℝ) ^ m * ((16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4))) :=
              Finset.sum_le_sum fun v _ ↦ hpat_bound v
          _ = (pats.card : ℝ) * ((2 : ℝ) ^ m * ((16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4))) := by
              simp
          _ ≤ ((2 * m + 1 : ℕ) : ℝ) ^ (D + 1) *
                ((2 : ℝ) ^ m * ((16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hpats_card) (by positivity)
          _ = _ := by ring
      have hrhs_eq : (2 : ℝ≥0∞) ^ m * Kbound =
          ENNReal.ofReal ((2 : ℝ) ^ m * (((2 * m + 1 : ℕ) : ℝ) ^ (D + 1) *
            ((16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4)))) := by
        dsimp only [Kbound]
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
      rw [hrhs_eq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hreal
    -- Step 2c: combine `measure_le_two_mul_measure_prod` +
    -- `measure_prod_le_of_card_filter_swapSamples_mem_le`!
    have hprod := measure_prod_le_of_card_filter_swapSamples_mem_le μ hJmeas Kbound
      (fun z ↦ by convert hKsym z)
    have hstep1 := measure_le_two_mul_measure_prod ν ν Bad2 hJmeas hfib
    have hnum : (2 : ℝ) * (((2 * m + 1 : ℕ) : ℝ) ^ (D + 1) *
        ((16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4))) ≤ 1 / 4 := by
      have hlog_ineq : Real.log (8 * ((2 * m + 1 : ℕ) : ℝ) ^ (D + 1)) ≤
          Real.log ((27 / 16 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4)) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow (by norm_num)]
        have hlog8 : Real.log 8 ≤ 3 := by
          have h8e : (8 : ℝ) = 2 ^ 3 := by norm_num
          rw [h8e, Real.log_pow]
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
          push_cast; linarith
        have hD1_le : ((D + 1 : ℕ) : ℝ) ≤ (d0 : ℝ) := by
          have h1 : 1 ≤ 2 * (D + 1) := by omega
          have h2 : D + 1 ≤ 2 * (D + 1) * (D + 1) := Nat.le_mul_of_pos_left _ h1
          exact_mod_cast h2
        let B : ℝ := ((d0 + 1 : ℕ) : ℝ) * (logD : ℝ) * (Lr : ℝ)
        have hB_ge3 : (3 : ℝ) ≤ B := by
          have h1 : 1 * 10 * 1 ≤ (d0 + 1) * logD * Lr :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos d0) hlogD_ge) hLr_pos
          have h3 : 3 ≤ (d0 + 1) * logD * Lr := le_trans (by norm_num) h1
          dsimp only [B]; exact_mod_cast h3
        have hlhs : Real.log 8 + ((D + 1 : ℕ) : ℝ) * Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ 5 * B := by
          have hlog_nn : 0 ≤ Real.log ((2 * m + 1 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * m + 1 by omega))
          have hmul : ((D + 1 : ℕ) : ℝ) * Real.log ((2 * m + 1 : ℕ) : ℝ) ≤
              (d0 : ℝ) * ((4 : ℝ) * (logD : ℝ) * (Lr : ℝ)) :=
            mul_le_mul hD1_le hlog2m hlog_nn (Nat.cast_nonneg d0)
          have hmul2 : (d0 : ℝ) * ((4 : ℝ) * (logD : ℝ) * (Lr : ℝ)) ≤ 4 * B := by
            dsimp only [B]
            have hd0le : (d0 : ℝ) ≤ ((d0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d0
            have hnn : 0 ≤ (4 : ℝ) * (logD : ℝ) * (Lr : ℝ) := by positivity
            calc (d0 : ℝ) * ((4 : ℝ) * (logD : ℝ) * (Lr : ℝ))
                ≤ ((d0 + 1 : ℕ) : ℝ) * ((4 : ℝ) * (logD : ℝ) * (Lr : ℝ)) :=
                  mul_le_mul_of_nonneg_right hd0le hnn
              _ = 4 * (((d0 + 1 : ℕ) : ℝ) * (logD : ℝ) * (Lr : ℝ)) := by ring
          linarith
        have h16 : (Csamp : ℝ) * (Lr : ℝ) ≤ (3 * (k' : ℝ) / 4) / 4 := by
          have hk'R : (k' : ℝ) = 8 * (Csamp : ℝ) * (Lr : ℝ) + 8 := by
            dsimp only [k']; push_cast; ring
          rw [hk'R]
          have hnn : 0 ≤ (Csamp : ℝ) * (Lr : ℝ) := by positivity
          linarith
        have hrhs : 100 * B ≤ (3 * (k' : ℝ) / 4) / 4 * Real.log (27 / 16) := by
          have hCsR : (Csamp : ℝ) * (Lr : ℝ) = 200 * B := by
            dsimp only [Csamp, B]; push_cast; ring
          have hlog_gt := one_half_lt_log_27_div_16
          have h200 : 200 * B ≤ (3 * (k' : ℝ) / 4) / 4 := hCsR ▸ h16
          calc 100 * B = (200 * B) * (1 / 2) := by ring
            _ ≤ (3 * (k' : ℝ) / 4) / 4 * Real.log (27 / 16) :=
                mul_le_mul h200 hlog_gt.le (by norm_num) (by positivity)
        linarith
      have hexp := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_ineq
      have hinv : (16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4) =
          ((27 / 16 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4))⁻¹ := by
        rw [← Real.inv_rpow (by norm_num)]; norm_num
      rw [hinv]
      have hpos : 0 < (27 / 16 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4) := by positivity
      have hdiv : 8 * ((2 * m + 1 : ℕ) : ℝ) ^ (D + 1) *
          ((27 / 16 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4))⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hpos, one_mul]; exact hexp
      linarith
    calc ν Bad2 ≤ 2 * ν.prod ν J := hstep1
      _ ≤ 2 * Kbound := mul_le_mul_of_nonneg_left hprod zero_le
      _ = ENNReal.ofReal (2 * (((2 * m + 1 : ℕ) : ℝ) ^ (D + 1) *
            ((16 / 27 : ℝ) ^ ((3 * (k' : ℝ) / 4) / 4)))) := by
          dsimp only [Kbound]
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hnum
  -- Union bound: `ν (Bad1 ∪ Bad2) ≤ 1/4 + 1/4 = 1/2 < 1`, so a good sample `R` exists!
  have hunion : ν (Bad1 ∪ Bad2) < ν Set.univ := by
    rw [measure_univ]
    calc ν (Bad1 ∪ Bad2) ≤ ν Bad1 + ν Bad2 := measure_union_le Bad1 Bad2
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hBad1 hBad2
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
      _ = 1 := ENNReal.ofReal_one
  have hex : ∃ R : Fin m → Fin n, R ∉ Bad1 ∧ R ∉ Bad2 := by
    by_contra hnone
    push Not at hnone
    have huniv : Bad1 ∪ Bad2 = Set.univ := Set.eq_univ_iff_forall.mpr fun R ↦ by
      by_cases h1 : R ∈ Bad1
      · exact Or.inl h1
      · exact Or.inr (hnone R h1)
    rw [huniv] at hunion
    exact lt_irrefl _ hunion
  obtain ⟨R, hR1, hR2⟩ := hex
  refine ⟨m, k', R, hm_pos, le_rfl, hk'_le, ?_, ?_⟩
  · -- Event 1 holds for `R`
    have hnet : IsEpsNet μ (simplexCrossClass S) ε R := not_not.mp hR1
    intro v hheavy
    let g : Fin n → Bool := fun j ↦
      decide ((∃ q : Fin (D + 1), ∑ i : Fin D, (S j).normal i * v q i < (S j).offset) ∧
              (∃ q : Fin (D + 1), (S j).offset < ∑ i : Fin D, (S j).normal i * v q i))
    have hg_mem : g ∈ simplexCrossClass S := ⟨v, fun _ ↦ rfl⟩
    have hmeas : ENNReal.ofReal ε ≤ μ {j : Fin n | g j = true} := by
      dsimp only [μ]; rw [unifFinMeasure_apply]
      have hset : {j : Fin n | g j = true} =
          {j : Fin n |
            (∃ q : Fin (D + 1), ∑ i : Fin D, (S j).normal i * v q i < (S j).offset) ∧
            (∃ q : Fin (D + 1), (S j).offset < ∑ i : Fin D, (S j).normal i * v q i)} := by
        ext j; simp [g]
      rw [hset]
      have hn_ne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      rw [ENNReal.le_div_iff_mul_le (Or.inl hn_ne) (Or.inl hn_top)]
      have h1 : ENNReal.ofReal ε * (n : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) / (r : ℝ)) := by
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hε_pos.le]
        congr 1; dsimp only [ε]; ring
      rw [h1, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hheavy
    obtain ⟨t, ht⟩ := hnet g hg_mem hmeas
    exact ⟨t, by simpa [g] using ht⟩
  · -- Event 2 holds for `R`
    intro x hlow
    let g : Fin n → Bool := fun j ↦ decide (x ∈ (S j).toSet)
    have hgG : g ∈ Gpt := by
      refine ⟨Fin.snoc (α := fun _ ↦ ℝ) x 1, fun j ↦ ?_⟩
      dsimp only [g, featP]
      congr 1; apply propext
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul, Halfspace.mem_toSet]
      have hcomm : ∑ i : Fin D, x i * (S j).normal i = ∑ i : Fin D, (S j).normal i * x i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]; constructor <;> intro h <;> linarith
    have hμg : μ {j : Fin n | g j = true} ≤ ENNReal.ofReal ε := by
      dsimp only [μ]; rw [unifFinMeasure_apply]
      have hset : {j : Fin n | g j = true} = {j : Fin n | x ∈ (S j).toSet} := by
        ext j; simp [g]
      rw [hset]
      have hn_ne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      rw [ENNReal.div_le_iff_le_mul (Or.inl hn_ne) (Or.inl hn_top)]
      have h1 : ENNReal.ofReal ε * (n : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) / (r : ℝ)) := by
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hε_pos.le]
        congr 1; dsimp only [ε]; ring
      rw [h1, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hlow
    have hnotgt : ¬ k' < countIn R g := fun hgt ↦ hR2 ⟨g, hgG, hμg, hgt⟩
    have hcnt : ({t : Fin m | x ∈ (S (R t)).toSet}).ncard = countIn R g := by
      rw [Set.ncard_eq_toFinset_card']
      dsimp only [countIn]
      congr 1; ext t; simp [g]
    omega

end Papers.arxiv_2504_05861
