module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Fotakis, Andreas Kalavas, Ioannis
   Psarros, "A Query-Driven Approach to Space-Efficient Range Searching", arXiv:2502.13653,
   https://arxiv.org/abs/2502.13653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Papers.arxiv_2502_13653.Defs
public import Papers.arxiv_2502_13653.RingArrangement
public import Papers.arxiv_2502_13653.RingSeparator

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 3): Ring Trees in `ℓ₂` (Theorem 4.5)

This module formalizes Theorem 4.5 (`\label{T424}`, `main.tex:498-530`) of *A Query-Driven
Approach to Space-Efficient Range Searching* (`arXiv:2502.13653`):

- `buildRingTree`: recursive ring tree construction (Algorithm 1 with `findRingSeparator`).
- `RingTree.totalSubsetWork`, `RingTree.totalSubsetWork_le_height_mul`: layer-summed preprocessing
  work bound `≤ T.height * f P.card` for any superadditive per-node cost `f`.
- `ringTree_guarantees` & `ringTree_guarantees_pdf`: simultaneous `1 - δ` high-probability bounds
  on exact FRB correctness, tree height `≤ (c + 1) * log n`, space `≤ (2 * d + 1) * n`, expected
  visited nodes `≤ ((22 / 5) * n * α ^ (1 / (8 * d)) + 11 / 5) * ((c + 1) * log n + 1)`, and
  preprocessing work `≤ height * n ^ (d + 2)`.
- `uniformCubePDF`, `isSparsePDF_uniformCubePDF`, `ringTree_queryTime_literal_counterexample`:
  explicit sparse PDF on `[0, L]^d` and formalization-note witness refuting the literal
  `O(n α^{O(1/d)} c log n)` bound without an additive `Ω(1)` term as `α → 0⁺`.

## Main results

- `Papers.arxiv_2502_13653.buildRingTree`
- `Papers.arxiv_2502_13653.ringTree_guarantees`
- `Papers.arxiv_2502_13653.ringTree_guarantees_pdf`
- `Papers.arxiv_2502_13653.isSparsePDF_uniformCubePDF`
- `Papers.arxiv_2502_13653.ringTree_queryTime_literal_counterexample`
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Papers.arxiv_2502_13653

public section

/-! ### Theorem 4.5: Ring Trees in `ℓ₂` (`main.tex:498-530`) -/

/-- Recursive construction of a ring tree (Algorithm 1 instantiated with `findRingSeparator`,
Section 4.1 & Section 4.4, `main.tex:337-356, 498-530`): built solely from `(r, S, P)`. -/
noncomputable def buildRingTree {d m : ℕ} (r : ℝ)
    (S : Fin m → EuclideanSpace ℝ (Fin d))
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    RingTree (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if hcard : P.card ≤ 1 then
    RingTree.leaf P
  else
    let ϱ := findRingSeparator r P S
    let P₁ := P.filter fun x => dist x ϱ.center < ϱ.midRadius r
    let P₂ := P.filter fun x => ϱ.midRadius r ≤ dist x ϱ.center
    if hsplit : P₁.card < P.card ∧ P₂.card < P.card then
      RingTree.node ϱ (buildRingTree r S P₁) (buildRingTree r S P₂)
    else
      RingTree.leaf P
termination_by P.card
decreasing_by
  · exact hsplit.1
  · exact hsplit.2

/-- Total preprocessing work summed over all internal nodes of a ring tree when processing a
sub-pointset of size `k` costs `f k` (e.g. `f k = k` for partitioning splits and
`f k = k ^ (d + 2)` for pointset arrangement complexity, `main.tex:524-529`). -/
noncomputable def RingTree.totalSubsetWork {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    (f : ℕ → ℕ) (r : ℝ) : Finset M → RingTree M → ℕ
  | _, RingTree.leaf _ => 0
  | P, RingTree.node sep l rt => by
      classical
      let P₁ := P.filter fun x => dist x sep.center < sep.midRadius r
      let P₂ := P.filter fun x => sep.midRadius r ≤ dist x sep.center
      exact f P.card + l.totalSubsetWork f r P₁ + rt.totalSubsetWork f r P₂

/-- For any superadditive per-node cost `f` (`f a + f b ≤ f (a + b)`), the total preprocessing
work across all internal nodes of any ring tree is at most `T.height * f P.card`
(`main.tex:526-529`). -/
lemma RingTree.totalSubsetWork_le_height_mul {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {f : ℕ → ℕ} (hsuper : ∀ a b, f a + f b ≤ f (a + b)) (r : ℝ)
    (P : Finset M) (T : RingTree M) :
    T.totalSubsetWork f r P ≤ T.height * f P.card := by
  classical
  induction T generalizing P with
  | leaf pts => simp [RingTree.totalSubsetWork]
  | node sep l rt ihl ihr =>
    simp only [RingTree.totalSubsetWork, RingTree.height_node]
    set P₁ := P.filter fun x => dist x sep.center < sep.midRadius r
    set P₂ := P.filter fun x => sep.midRadius r ≤ dist x sep.center
    have hsum_card : P₁.card + P₂.card = P.card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := P) (p := fun x => dist x sep.center < sep.midRadius r)
      simpa only [not_lt] using h
    have hl := ihl P₁
    have hr := ihr P₂
    have hfl : l.height * f P₁.card ≤ max l.height rt.height * f P₁.card :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    have hfr : rt.height * f P₂.card ≤ max l.height rt.height * f P₂.card :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    have hcomb : max l.height rt.height * f P₁.card + max l.height rt.height * f P₂.card ≤
        max l.height rt.height * f P.card := by
      rw [← Nat.mul_add, ← hsum_card]
      exact Nat.mul_le_mul_left _ (hsuper P₁.card P₂.card)
    have hgoal : (1 + max l.height rt.height) * f P.card =
        f P.card + max l.height rt.height * f P.card := by ring
    omega

/-- Any power `k ↦ k ^ p` (`p ≥ 1`) is superadditive on `ℕ`. -/
private lemma pow_superadditive {p : ℕ} (hp : 1 ≤ p) (a b : ℕ) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  induction p with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero => simp
    | succ q' =>
      have hq := ih (by omega)
      have ha : a ^ (q' + 1) ≤ (a + b) ^ (q' + 1) := Nat.pow_le_pow_left (by omega) _
      have hb : b ^ (q' + 1) ≤ (a + b) ^ (q' + 1) := Nat.pow_le_pow_left (by omega) _
      calc a ^ (q' + 2) + b ^ (q' + 2)
          = a * a ^ (q' + 1) + b * b ^ (q' + 1) := by ring
        _ ≤ a * (a + b) ^ (q' + 1) + b * (a + b) ^ (q' + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left a ha) (Nat.mul_le_mul_left b hb)
        _ = (a + b) * (a + b) ^ (q' + 1) := by ring
        _ = (a + b) ^ (q' + 2) := by ring

/-- Deterministic structural properties of `buildRingTree r S P` for any `r > 0`:
validity, height `≤ (c + 1) * log |P|`, internal node count `≤ |P| - 1`, space
`≤ (2 * d + 1) * |P|`, and every separator in the tree is returned by `findRingSeparator` on a
subset of `P` of size `≥ 2`. -/
private lemma buildRingTree_structural {d m : ℕ} {r : ℝ} (hr : 0 < r)
    (S : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))), P.card = k →
      let T := buildRingTree r S P
      T.IsValid r P ∧
      (T.height : ℝ) ≤ ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) * Real.log P.card ∧
      T.numInternalNodes ≤ P.card - 1 ∧
      T.spaceWords d ≤ (2 * d + 1) * P.card ∧
      (∀ sep ∈ T.separators, ∃ Q : Finset (EuclideanSpace ℝ (Fin d)),
        Q ⊆ P ∧ 2 ≤ Q.card ∧ sep = findRingSeparator r Q S) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P hPk
    by_cases hcard : P.card ≤ 1
    · have hbuild : buildRingTree r S P = RingTree.leaf P := by
        rw [buildRingTree]; simp [hcard]
      rw [hbuild]
      refine ⟨RingTree.isValid_leaf_iff.2 rfl, ?_, ?_, ?_, ?_⟩
      · simp only [RingTree.height_leaf, Nat.cast_zero]
        have hlog_nn : 0 ≤ Real.log (P.card : ℝ) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
          · simp [h0]
          · simp [h1]
        positivity
      · simp
      · simp only [RingTree.spaceWords_leaf]
        have : d * P.card ≤ (2 * d + 1) * P.card := Nat.mul_le_mul_right _ (by omega)
        exact this
      · intro sep hsep; simp at hsep
    · have hP2 : 2 ≤ P.card := by omega
      set c : ℕ := doublingConst (EuclideanSpace ℝ (Fin d))
      have hc1 : 1 ≤ c := euclidean_doublingConst_pos d
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 (by omega)
      have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
      set ϱ := findRingSeparator r P S
      set P₁ := P.filter fun x => dist x ϱ.center < ϱ.midRadius r
      set P₂ := P.filter fun x => ϱ.midRadius r ≤ dist x ϱ.center
      have hbal := (findRingSeparator_spec hr P hP2 S).1
      rw [isBalancedSeparator_iff, ncard_coe_inter_eq_card_filter,
        ncard_coe_inter_eq_card_filter] at hbal
      simp only [RingSeparator.mem_innerSet, RingSeparator.mem_outerSet] at hbal
      have hsum : P₁.card + P₂.card = P.card := by
        have h := Finset.card_filter_add_card_filter_not
          (s := P) (p := fun x => dist x ϱ.center < ϱ.midRadius r)
        simpa only [not_lt] using h
      have hP1_ge : (P.card : ℝ) / ((c : ℝ) + 1) ≤ (P₁.card : ℝ) := hbal.2.1
      have hP2_ge : (P.card : ℝ) / ((c : ℝ) + 1) ≤ (P₂.card : ℝ) := hbal.2.2
      have hP1_pos : 1 ≤ P₁.card := by
        have h1 : (0 : ℝ) < (P₁.card : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hc1_pos) hP1_ge
        exact_mod_cast h1
      have hP2_pos : 1 ≤ P₂.card := by
        have h1 : (0 : ℝ) < (P₂.card : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hc1_pos) hP2_ge
        exact_mod_cast h1
      have hsplit : P₁.card < P.card ∧ P₂.card < P.card := ⟨by omega, by omega⟩
      have hbuild : buildRingTree r S P =
          RingTree.node ϱ (buildRingTree r S P₁) (buildRingTree r S P₂) := by
        rw [buildRingTree]
        simp only [hcard, ↓reduceDIte]
        split_ifs with hsp
        · rfl
        · exact absurd hsplit hsp
      obtain ⟨hv1, hh1, hn1, hs1, hsep1⟩ := ih P₁.card (by omega) P₁ rfl
      obtain ⟨hv2, hh2, hn2, hs2, hsep2⟩ := ih P₂.card (by omega) P₂ rfl
      rw [hbuild]
      have hP1_le_frac : (P₁.card : ℝ) ≤ ((c : ℝ) / ((c : ℝ) + 1)) * (P.card : ℝ) := by
        have hsumR : (P₁.card : ℝ) + (P₂.card : ℝ) = (P.card : ℝ) := by exact_mod_cast hsum
        have heq : (P.card : ℝ) - (P.card : ℝ) / ((c : ℝ) + 1) =
            ((c : ℝ) / ((c : ℝ) + 1)) * (P.card : ℝ) := by
          field_simp [hc1_pos.ne']; ring
        linarith
      have hP2_le_frac : (P₂.card : ℝ) ≤ ((c : ℝ) / ((c : ℝ) + 1)) * (P.card : ℝ) := by
        have hsumR : (P₁.card : ℝ) + (P₂.card : ℝ) = (P.card : ℝ) := by exact_mod_cast hsum
        have heq : (P.card : ℝ) - (P.card : ℝ) / ((c : ℝ) + 1) =
            ((c : ℝ) / ((c : ℝ) + 1)) * (P.card : ℝ) := by
          field_simp [hc1_pos.ne']; ring
        linarith
      have hlog_step : ∀ {m' : ℕ}, 1 ≤ m' →
          (m' : ℝ) ≤ ((c : ℝ) / ((c : ℝ) + 1)) * (P.card : ℝ) →
          1 + ((c : ℝ) + 1) * Real.log (m' : ℝ) ≤ ((c : ℝ) + 1) * Real.log (P.card : ℝ) := by
        intro m' hm' hle
        have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.2 (by omega)
        have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.2 (by omega)
        have hlog_le : Real.log (m' : ℝ) ≤
            Real.log ((c : ℝ) / ((c : ℝ) + 1)) + Real.log (P.card : ℝ) := by
          rw [← Real.log_mul (div_pos hc_pos hc1_pos).ne' hP_pos.ne']
          exact Real.log_le_log hm'_pos hle
        have hlog_c : Real.log ((c : ℝ) / ((c : ℝ) + 1)) ≤ -1 / ((c : ℝ) + 1) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hc_pos hc1_pos)
          have h2 : (c : ℝ) / ((c : ℝ) + 1) - 1 = -1 / ((c : ℝ) + 1) := by
            field_simp [hc1_pos.ne']; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left (show Real.log (m' : ℝ) ≤
            -1 / ((c : ℝ) + 1) + Real.log (P.card : ℝ) by linarith) hc1_pos.le
        have hcancel : ((c : ℝ) + 1) * (-1 / ((c : ℝ) + 1)) = -1 := by
          field_simp [hc1_pos.ne']
        nlinarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [RingTree.isValid_node_iff]
        exact ⟨P₁, P₂, fun x => by simp [P₁], fun x => by simp [P₂], hv1, hv2⟩
      · simp only [RingTree.height_node, Nat.cast_add, Nat.cast_one, Nat.cast_max]
        have hl' : 1 + ((buildRingTree r S P₁).height : ℝ) ≤ ((c : ℝ) + 1) * Real.log P.card := by
          have := hlog_step hP1_pos hP1_le_frac; linarith
        have hr' : 1 + ((buildRingTree r S P₂).height : ℝ) ≤ ((c : ℝ) + 1) * Real.log P.card := by
          have := hlog_step hP2_pos hP2_le_frac; linarith
        have hmax : max ((buildRingTree r S P₁).height : ℝ) ((buildRingTree r S P₂).height : ℝ) ≤
            ((c : ℝ) + 1) * Real.log (P.card : ℝ) - 1 :=
          max_le (by linarith) (by linarith)
        linarith
      · simp only [RingTree.numInternalNodes_node]
        omega
      · simp only [RingTree.spaceWords_node]
        -- Even tighter: spaceWords d T = d * |P| + (d + 1) * numInternalNodes ≤ (2d + 1) * |P|
        have hleaf_sp : ∀ (T : RingTree (EuclideanSpace ℝ (Fin d)))
            (Q : Finset (EuclideanSpace ℝ (Fin d))),
            T.IsValid r Q →
            T.spaceWords d = d * Q.card + (d + 1) * T.numInternalNodes := by
          intro T
          induction T with
          | leaf pts =>
            intro Q hQ
            rw [RingTree.isValid_leaf_iff.1 hQ]
            simp
          | node sep' l' rt' ihl' ihr' =>
            intro Q hQ
            obtain ⟨Q₁, Q₂, hQ1, hQ2, hvl', hvr'⟩ := RingTree.isValid_node_iff.1 hQ
            have hQ1eq : Q₁ = Q.filter fun x => dist x sep'.center < sep'.midRadius r := by
              ext x; simpa using hQ1 x
            have hQ2eq : Q₂ = Q.filter fun x => sep'.midRadius r ≤ dist x sep'.center := by
              ext x; simpa using hQ2 x
            have hQsum : Q₁.card + Q₂.card = Q.card := by
              rw [hQ1eq, hQ2eq]
              have h := Finset.card_filter_add_card_filter_not
                (s := Q) (p := fun x => dist x sep'.center < sep'.midRadius r)
              simpa only [not_lt] using h
            simp only [RingTree.spaceWords_node, RingTree.numInternalNodes_node,
              ihl' Q₁ hvl', ihr' Q₂ hvr']
            rw [← hQsum]
            ring
        have h1 := hleaf_sp (buildRingTree r S P₁) P₁ hv1
        have h2 := hleaf_sp (buildRingTree r S P₂) P₂ hv2
        rw [h1, h2]
        have hbound : 1 + (buildRingTree r S P₁).numInternalNodes +
            (buildRingTree r S P₂).numInternalNodes ≤ P.card := by omega
        calc (d + 1) + (d * P₁.card + (d + 1) * (buildRingTree r S P₁).numInternalNodes) +
              (d * P₂.card + (d + 1) * (buildRingTree r S P₂).numInternalNodes)
            = d * (P₁.card + P₂.card) + (d + 1) *
                (1 + (buildRingTree r S P₁).numInternalNodes +
                  (buildRingTree r S P₂).numInternalNodes) := by ring
          _ ≤ d * P.card + (d + 1) * P.card := by
              rw [hsum]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hbound) _
          _ = (2 * d + 1) * P.card := by ring
      · intro sep hsep
        simp only [RingTree.separators_node, List.mem_cons, List.mem_append] at hsep
        rcases hsep with rfl | h1 | h2
        · exact ⟨P, Finset.Subset.refl P, hP2, rfl⟩
        · obtain ⟨Q, hQP1, hQ2, hQeq⟩ := hsep1 sep h1
          exact ⟨Q, hQP1.trans (Finset.filter_subset _ P), hQ2, hQeq⟩
        · obtain ⟨Q, hQP2, hQ2, hQeq⟩ := hsep2 sep h2
          exact ⟨Q, hQP2.trans (Finset.filter_subset _ P), hQ2, hQeq⟩

/-- Measurability of `q ↦ (T.queryNodes r q : ℝ)` on a metric space. -/
private lemma measurable_queryNodes {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (r : ℝ) (T : RingTree M) :
    Measurable (fun q : M => (T.queryNodes r q : ℝ)) := by
  classical
  induction T with
  | leaf pts =>
    simp only [RingTree.queryNodes_leaf, Nat.cast_one]
    exact measurable_const
  | node sep l rt ihl ihr =>
    have h1 : MeasurableSet {q : M | dist q sep.center < sep.innerRadius} :=
      (continuous_id.dist continuous_const).measurable measurableSet_Iio
    have h2 : MeasurableSet {q : M | sep.outerRadius r < dist q sep.center} :=
      (continuous_id.dist continuous_const).measurable measurableSet_Ioi
    have heq : (fun q : M => ((RingTree.node sep l rt).queryNodes r q : ℝ)) =
        fun q => if dist q sep.center < sep.innerRadius then 1 + (l.queryNodes r q : ℝ)
        else if sep.outerRadius r < dist q sep.center then 1 + (rt.queryNodes r q : ℝ)
        else 1 + (l.queryNodes r q : ℝ) + (rt.queryNodes r q : ℝ) := by
      funext q
      rw [RingTree.queryNodes_node_eq]
      split_ifs <;> push_cast <;> rfl
    rw [heq]
    exact Measurable.ite h1 (measurable_const.add ihl)
      (Measurable.ite h2 (measurable_const.add ihr) ((measurable_const.add ihl).add ihr))

/-- Expected number of stabbed separators in a ring tree equals the sum of the separator ring
measures. -/
private lemma integral_stabbedSeparators {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ] (r : ℝ) (T : RingTree M) :
    ∫ q, (T.stabbedSeparators r q : ℝ) ∂μ =
      (T.separators.map fun sep => (μ (sep.ringSet r)).toReal).sum := by
  have hind_int : ∀ sep : RingSeparator M,
      Integrable (Set.indicator (sep.ringSet r) (fun _ => (1 : ℝ))) μ := fun sep =>
    (integrable_const (1 : ℝ)).indicator (sep.measurableSet_ringSet r)
  have hsum_int : ∀ L : List (RingSeparator M),
      Integrable (fun q => (L.map fun sep =>
        Set.indicator (sep.ringSet r) (fun _ => (1 : ℝ)) q).sum) μ := by
    intro L
    induction L with
    | nil => simp
    | cons sep rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hind_int sep).add ih
  have hlist : ∀ L : List (RingSeparator M),
      ∫ q, (L.map fun sep => Set.indicator (sep.ringSet r) (fun _ => (1 : ℝ)) q).sum ∂μ =
        (L.map fun sep => (μ (sep.ringSet r)).toReal).sum := by
    intro L
    induction L with
    | nil => simp
    | cons sep rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [integral_add (hind_int sep) (hsum_int rest), ih]
      congr 1
      change ∫ a, Set.indicator (sep.ringSet r) (1 : M → ℝ) a ∂μ = (μ (sep.ringSet r)).toReal
      rw [integral_indicator_one (sep.measurableSet_ringSet r)]
      rfl
  calc ∫ q, (T.stabbedSeparators r q : ℝ) ∂μ
      = ∫ q, (T.separators.map fun sep =>
          Set.indicator (sep.ringSet r) (fun _ => (1 : ℝ)) q).sum ∂μ := by
        congr 1; funext q; exact RingTree.stabbedSeparators_eq_sum_separators r q T
    _ = (T.separators.map fun sep => (μ (sep.ringSet r)).toReal).sum := hlist T.separators

/-- **Theorem 4.5 (`\label{T424}`, `main.tex:498-530`)**: let `μ` be an `(α, r)`-sparse Borel
probability measure on `ℝ^d` (`d ≥ 1`, `r > 0`, `0 < α`), let `δ ∈ (0, 1)`, and let `n : ℕ`
with `η := 1 / (max n 2 : ℝ)`. For any `m ≥ ringSampleSize d η δ` (note `m = O(n (d log n +
log(1/δ)))` for `n ≥ 2`), with probability at least `1 - δ` over `m` i.i.d. query samples `S ~ μ^m`,
for **every** pointset `P ⊂ ℝ^d` of size `|P| ≤ n`, `T := buildRingTree r S P` simultaneously
satisfies:
1. **Exact FRB correctness**: `T.IsValid r P` and `∀ q, T.query r q = P.filter (dist · q ≤ r)`.
2. **Expected query time**:
   `∫ q, (T.queryNodes r q : ℝ) ∂μ ≤ ((22 / 5) * |P| * α ^ (1 / (8 * d)) + 11 / 5) *`
   `((c + 1) * log |P| + 1)`.
3. **Space complexity**: `T.spaceWords d ≤ (2 * d + 1) * |P|`.
4. **Preprocessing work**: `T.totalSubsetWork (· ^ (d + 2)) r P ≤ T.height * |P| ^ (d + 2)`,
   `T.totalSubsetWork id r P ≤ T.height * |P|`, and `T.numInternalNodes ≤ |P| - 1` (each internal
   node selects from a candidate set of size `≤ (6 * (|P| + m) + 5) ^ (d + 2)`). -/
theorem ringTree_guarantees {d n m : ℕ} (hd : 1 ≤ d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {α r δ : ℝ}
    (hμ : IsSparseMeasure μ α r) (hr : 0 < r) (hα0 : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : ringSampleSize d (1 / (max n 2 : ℝ)) δ ≤ (m : ℝ)) :
    have : IsProbabilityMeasure μ := (isSparseMeasure_iff.1 hμ).1
    ENNReal.ofReal (1 - δ) ≤
      Measure.pi (fun _ : Fin m => μ)
        {S : Fin m → EuclideanSpace ℝ (Fin d) |
          ∀ P : Finset (EuclideanSpace ℝ (Fin d)), P.card ≤ n →
            let T := buildRingTree r S P
            T.IsValid r P ∧
            (∀ q : EuclideanSpace ℝ (Fin d),
              T.query r q = by classical exact P.filter fun p => dist p q ≤ r) ∧
            (T.height : ℝ) ≤
              ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) * Real.log P.card ∧
            T.numInternalNodes ≤ P.card - 1 ∧
            T.spaceWords d ≤ (2 * d + 1) * P.card ∧
            T.totalSubsetWork (fun k => k ^ (d + 2)) r P ≤ T.height * P.card ^ (d + 2) ∧
            T.totalSubsetWork id r P ≤ T.height * P.card ∧
            ∫ q, (T.queryNodes r q : ℝ) ∂μ ≤
              ((22 / 5 : ℝ) * (P.card : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + 11 / 5) *
                (((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) * Real.log P.card + 1)} := by
  classical
  have : IsProbabilityMeasure μ := (isSparseMeasure_iff.1 hμ).1
  set η : ℝ := 1 / (max n 2 : ℝ)
  have hmax_ge2 : (2 : ℝ) ≤ (max n 2 : ℝ) := by
    have : (2 : ℕ) ≤ max n 2 := le_max_right n 2
    exact_mod_cast this
  have hη0 : 0 < η := div_pos one_pos (by linarith)
  have hη1 : η < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hgood := ringSampleSize_borel (d := d) (m := m) (μ := μ) hη0 hη1 hδ0 hδ1 hm
  refine hgood.trans (measure_mono ?_)
  intro S hS P hPn
  dsimp only
  set T := buildRingTree r S P
  obtain ⟨hval, hht, hnum, hsp, hseps⟩ := buildRingTree_structural hr S P.card P rfl
  refine ⟨hval, fun q => RingTree.query_eq_filter hr.le hval q, hht, hnum, hsp,
    RingTree.totalSubsetWork_le_height_mul (pow_superadditive (by omega)) r P T,
    RingTree.totalSubsetWork_le_height_mul (fun _ _ => le_rfl) r P T, ?_⟩
  -- Expected query time bound via `queryNodes ≤ (stabbedSeparators + 1) * (height + 1)`
  have hpw : ∀ q : EuclideanSpace ℝ (Fin d),
      (T.queryNodes r q : ℝ) ≤
        ((T.stabbedSeparators r q : ℝ) + 1) * ((T.height : ℝ) + 1) := by
    intro q
    have h1 := RingTree.queryNodes_le_leaves_mul_height_add_one r q T
    have h2 := RingTree.queryLeaves_eq_badNodes_add_one r q T
    have h3 := RingTree.queryBadNodes_le_stabbedSeparators r q T
    have hnat : T.queryNodes r q ≤ (T.stabbedSeparators r q + 1) * (T.height + 1) :=
      h1.trans (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast hnat
  have hstab_le_num : ∀ q : EuclideanSpace ℝ (Fin d),
      (T.stabbedSeparators r q : ℝ) ≤ (T.numInternalNodes : ℝ) := by
    intro q
    rw [RingTree.stabbedSeparators_eq_sum_separators]
    have hlist : ∀ L : List (RingSeparator (EuclideanSpace ℝ (Fin d))),
        (L.map fun sep => Set.indicator (sep.ringSet r) (fun _ => (1 : ℝ)) q).sum ≤
          (L.length : ℝ) := by
      intro L
      induction L with
      | nil => simp
      | cons sep rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 : Set.indicator (sep.ringSet r) (fun _ => (1 : ℝ)) q ≤ 1 := by
          by_cases hq : q ∈ sep.ringSet r <;> simp [hq]
        linarith
    have := hlist T.separators
    rwa [RingTree.length_separators] at this
  have hint_q : Integrable (fun q => (T.queryNodes r q : ℝ)) μ := by
    refine Integrable.mono'
      (integrable_const (((T.numInternalNodes : ℝ) + 1) * ((T.height : ℝ) + 1)))
      (measurable_queryNodes r T).aestronglyMeasurable ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (hpw q).trans (mul_le_mul_of_nonneg_right
      (show (T.stabbedSeparators r q : ℝ) + 1 ≤ (T.numInternalNodes : ℝ) + 1 by
        linarith [hstab_le_num q]) (by positivity))
  have hint_stab : Integrable (fun q => (T.stabbedSeparators r q : ℝ)) μ := by
    have heq : (fun q => (T.stabbedSeparators r q : ℝ)) =
        fun q => (T.separators.map fun sep =>
          Set.indicator (sep.ringSet r) (fun _ => (1 : ℝ)) q).sum :=
      funext fun q => RingTree.stabbedSeparators_eq_sum_separators r q T
    rw [heq]
    have hind : ∀ L : List (RingSeparator (EuclideanSpace ℝ (Fin d))),
        Integrable (fun q => (L.map fun sep =>
          Set.indicator (sep.ringSet r) (fun _ => (1 : ℝ)) q).sum) μ := by
      intro L
      induction L with
      | nil => simp
      | cons sep rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact ((integrable_const (1 : ℝ)).indicator (sep.measurableSet_ringSet r)).add ih
    exact hind T.separators
  have hint_rhs : Integrable (fun q => ((T.stabbedSeparators r q : ℝ) + 1) * ((T.height : ℝ) + 1))
      μ :=
    (hint_stab.add (integrable_const 1)).mul_const _
  have hsep_mass : ∀ sep ∈ T.separators,
      (μ (sep.ringSet r)).toReal ≤
        (22 / 5 : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + (6 / 5 : ℝ) * η := by
    intro sep hsep
    obtain ⟨Q, _, hQ2, rfl⟩ := hseps sep hsep
    exact (computingRingSeparator hd hμ hr hα0 hη0 Q hQ2 S hS).2.2
  have hlist_sum_le : ∀ (L : List (RingSeparator (EuclideanSpace ℝ (Fin d)))) (B : ℝ),
      (∀ sep ∈ L, (μ (sep.ringSet r)).toReal ≤ B) →
      (L.map fun sep => (μ (sep.ringSet r)).toReal).sum ≤ (L.length : ℝ) * B := by
    intro L B hB
    induction L with
    | nil => simp
    | cons sep rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hB sep (List.mem_cons_self ..)
      have h2 := ih fun s hs => hB s (List.mem_cons_of_mem _ hs)
      linarith
  have hstab_int_le : ∫ q, (T.stabbedSeparators r q : ℝ) ∂μ ≤
      (22 / 5 : ℝ) * (P.card : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + 6 / 5 := by
    rw [integral_stabbedSeparators μ r T]
    have h1 := hlist_sum_le T.separators
      ((22 / 5 : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + (6 / 5 : ℝ) * η) hsep_mass
    rw [RingTree.length_separators] at h1
    have hnum_le_P : (T.numInternalNodes : ℝ) ≤ (P.card : ℝ) :=
      Nat.cast_le.2 (hnum.trans (Nat.sub_le P.card 1))
    have hP_le_max : (P.card : ℝ) ≤ (max n 2 : ℝ) := by
      have : P.card ≤ max n 2 := hPn.trans (le_max_left n 2)
      exact_mod_cast this
    have hPη : (P.card : ℝ) * η ≤ 1 := by
      dsimp only [η]
      rw [mul_one_div, div_le_one (by linarith)]
      exact hP_le_max
    have hB_nn : 0 ≤ (22 / 5 : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + (6 / 5 : ℝ) * η := by
      positivity
    calc (T.separators.map fun sep => (μ (sep.ringSet r)).toReal).sum
        ≤ (T.numInternalNodes : ℝ) *
            ((22 / 5 : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + (6 / 5 : ℝ) * η) := h1
      _ ≤ (P.card : ℝ) *
            ((22 / 5 : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + (6 / 5 : ℝ) * η) :=
          mul_le_mul_of_nonneg_right hnum_le_P hB_nn
      _ = (22 / 5 : ℝ) * (P.card : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) +
            (6 / 5 : ℝ) * ((P.card : ℝ) * η) := by ring
      _ ≤ (22 / 5 : ℝ) * (P.card : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + 6 / 5 := by linarith
  have hmono := integral_mono hint_q hint_rhs hpw
  rw [integral_mul_const, integral_add hint_stab (integrable_const 1), integral_const,
    probReal_univ, one_smul] at hmono
  calc ∫ q, (T.queryNodes r q : ℝ) ∂μ
      ≤ (∫ q, (T.stabbedSeparators r q : ℝ) ∂μ + 1) * ((T.height : ℝ) + 1) := hmono
    _ ≤ ((22 / 5 : ℝ) * (P.card : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + 11 / 5) *
          (((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) * Real.log P.card + 1) := by
        refine mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

/-- Specialization of **Theorem 4.5** (`ringTree_guarantees`) to `(α, r)`-sparse PDFs
`f : ℝ^d → ℝ≥0∞` (`main.tex:498-506`). -/
theorem ringTree_guarantees_pdf {d n m : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {α r δ : ℝ}
    (hf : IsSparsePDF f α r) (hr : 0 < r) (hα0 : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : ringSampleSize d (1 / (max n 2 : ℝ)) δ ≤ (m : ℝ)) :
    have : IsProbabilityMeasure (volume.withDensity f) :=
      (isSparseMeasure_iff.1 hf.isSparseMeasure).1
    ENNReal.ofReal (1 - δ) ≤
      Measure.pi (fun _ : Fin m => volume.withDensity f)
        {S : Fin m → EuclideanSpace ℝ (Fin d) |
          ∀ P : Finset (EuclideanSpace ℝ (Fin d)), P.card ≤ n →
            let T := buildRingTree r S P
            T.IsValid r P ∧
            (∀ q : EuclideanSpace ℝ (Fin d),
              T.query r q = by classical exact P.filter fun p => dist p q ≤ r) ∧
            (T.height : ℝ) ≤
              ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) * Real.log P.card ∧
            T.numInternalNodes ≤ P.card - 1 ∧
            T.spaceWords d ≤ (2 * d + 1) * P.card ∧
            T.totalSubsetWork (fun k => k ^ (d + 2)) r P ≤ T.height * P.card ^ (d + 2) ∧
            T.totalSubsetWork id r P ≤ T.height * P.card ∧
            ∫ q, (T.queryNodes r q : ℝ) ∂(volume.withDensity f) ≤
              ((22 / 5 : ℝ) * (P.card : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + 11 / 5) *
                (((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) * Real.log P.card + 1)} :=
  ringTree_guarantees hd hf.isSparseMeasure hr hα0 hδ0 hδ1 hm

/-- Uniform probability density function on the axis-aligned hypercube `[0, L]^d ⊂ ℝ^d`. -/
noncomputable def uniformCubePDF (d : ℕ) (L : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  Set.indicator {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) L}
    (fun _ => ENNReal.ofReal (1 / L ^ d))

/-- The uniform PDF on `[0, L]^d` (`L > 0`) is `((2 * r / L) ^ d, r)`-sparse for any `r > 0`. -/
lemma isSparsePDF_uniformCubePDF {d : ℕ} {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    IsSparsePDF (uniformCubePDF d L) ((2 * r / L) ^ d) r := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hvp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let box : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun a b => {x | ∀ i : Fin d, x i ∈ Set.Icc a b}
  have hbox_pre : ∀ (a b : ℝ), box a b = e ⁻¹' (Set.univ.pi fun _ : Fin d => Set.Icc a b) := by
    intro a b; ext x; simp [box, e, Pi.le_def, forall_and]
  have hbox_meas : ∀ (a b : ℝ), MeasurableSet (box a b) := by
    intro a b
    rw [hbox_pre]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage e.measurable
  have hbox_vol : ∀ (a b : ℝ), a ≤ b → volume (box a b) = ENNReal.ofReal ((b - a) ^ d) := by
    intro a b hab
    rw [hbox_pre,
      hvp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
      volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by linarith)]
  rw [isSparsePDF_iff]
  refine ⟨measurable_const.indicator (hbox_meas 0 L), ?_, ?_⟩
  · unfold uniformCubePDF
    change ∫⁻ x, (box 0 L).indicator (fun _ => ENNReal.ofReal (1 / L ^ d)) x ∂volume = 1
    rw [lintegral_indicator (hbox_meas 0 L), lintegral_const, Measure.restrict_apply_univ,
      hbox_vol 0 L hL.le, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    rw [one_div_mul_cancel (pow_pos hL d).ne', ENNReal.ofReal_one]
  · intro p
    let pbox : Set (EuclideanSpace ℝ (Fin d)) :=
      e ⁻¹' (Set.univ.pi fun i : Fin d => Set.Icc (p i - r) (p i + r))
    have hball_sub : closedBall p r ⊆ pbox := by
      intro x hx
      simp only [pbox, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, e,
        MeasurableEquiv.toLp_symm_apply]
      intro i
      have hi : |x i - p i| ≤ dist x p := by
        rw [dist_eq_norm, ← PiLp.sub_apply, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (x - p) i
      have hle : |x i - p i| ≤ r := hi.trans hx
      rw [abs_le] at hle
      constructor <;> linarith
    have hpbox_vol : volume pbox = ENNReal.ofReal ((2 * r) ^ d) := by
      rw [hvp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
        volume_pi_pi]
      have hterm : ∀ i : Fin d, volume (Set.Icc (p i - r) (p i + r)) = ENNReal.ofReal (2 * r) :=
        fun i => by rw [Real.volume_Icc]; congr 1; ring
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by linarith)]
    calc ∫⁻ x in closedBall p r, uniformCubePDF d L x ∂volume
        ≤ ∫⁻ _x in closedBall p r, ENNReal.ofReal (1 / L ^ d) ∂volume := by
          refine lintegral_mono fun x => ?_
          unfold uniformCubePDF
          exact Set.indicator_le_self' (fun _ _ => bot_le) x
      _ = ENNReal.ofReal (1 / L ^ d) * volume (closedBall p r) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (1 / L ^ d) * volume pbox :=
          mul_le_mul_right (measure_mono hball_sub) _
      _ = ENNReal.ofReal ((2 * r / L) ^ d) := by
          rw [hpbox_vol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [div_pow]; ring

/-- Formalization-note witness: the literal `O(n α^{O(1/d)} c log n)` query-time bound in
Theorem 4.5(1) (`\label{T424}`, `main.tex:502`) fails without an additive `Ω(1)` (or `O(c log n)`)
term as `α → 0⁺`, since every ring tree visits at least `1` node on every query (`queryNodes ≥ 1`),
whereas `C * n * α ^ (c_exp / d) * c * log n → 0` as `α → 0⁺`. -/
theorem ringTree_queryTime_literal_counterexample (C c_exp : ℝ) (hC : 0 < C) (hce : 0 < c_exp) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (r α : ℝ) (_ : 0 < r) (_ : 0 < α) (_ : α ≤ 1)
      (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (_ : IsSparsePDF f α r)
      (P : Finset (EuclideanSpace ℝ (Fin d))),
      P.card = 2 ∧
      ∀ T : RingTree (EuclideanSpace ℝ (Fin d)), T.IsValid r P →
        C * (P.card : ℝ) * α ^ (c_exp / (d : ℝ)) *
            (doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) * Real.log P.card <
          ∫ q, (T.queryNodes r q : ℝ) ∂(volume.withDensity f) := by
  classical
  let A : ℝ := C * 2 * (doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) * Real.log 2
  have hA_pos : 0 < A := by
    have hc : (1 : ℝ) ≤ (doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) := by
      exact_mod_cast euclidean_doublingConst_pos 1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let L : ℝ := max 4 (2 * (2 * A) ^ ((1 : ℝ) / c_exp))
  have hL_ge4 : 4 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hL_ge : 2 * (2 * A) ^ ((1 : ℝ) / c_exp) ≤ L := le_max_right _ _
  let α : ℝ := (2 * (1 : ℝ) / L) ^ 1
  have hα_eq : α = 2 / L := by simp [α]
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_le1 : α ≤ 1 := by rw [hα_eq, div_le_one hL_pos]; linarith
  have hf : IsSparsePDF (uniformCubePDF 1 L) α 1 := isSparsePDF_uniformCubePDF hL_pos one_pos
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have hne : x₀ ≠ x₁ := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp [x₀, x₁] at this
  refine ⟨1, le_rfl, 1, α, one_pos, hα_pos, hα_le1, uniformCubePDF 1 L, hf, {x₀, x₁},
    Finset.card_pair hne, ?_⟩
  intro T _
  have : IsProbabilityMeasure (volume.withDensity (uniformCubePDF 1 L)) :=
    (isSparseMeasure_iff.1 hf.isSparseMeasure).1
  have hint_q : Integrable (fun q => (T.queryNodes 1 q : ℝ))
      (volume.withDensity (uniformCubePDF 1 L)) := by
    refine Integrable.mono'
      (integrable_const (((T.numInternalNodes : ℝ) + 1) * ((T.height : ℝ) + 1)))
      (measurable_queryNodes 1 T).aestronglyMeasurable ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h1 := RingTree.queryNodes_le_leaves_mul_height_add_one 1 q T
    have h2 := RingTree.queryLeaves_eq_badNodes_add_one 1 q T
    have h3 := RingTree.queryBadNodes_le_stabbedSeparators 1 q T
    have h4 : T.stabbedSeparators 1 q ≤ T.numInternalNodes := by
      have hR : (T.stabbedSeparators 1 q : ℝ) ≤ (T.numInternalNodes : ℝ) := by
        rw [RingTree.stabbedSeparators_eq_sum_separators]
        have hlist : ∀ L' : List (RingSeparator (EuclideanSpace ℝ (Fin 1))),
            (L'.map fun sep => Set.indicator (sep.ringSet 1) (fun _ => (1 : ℝ)) q).sum ≤
              (L'.length : ℝ) := by
          intro L'
          induction L' with
          | nil => simp
          | cons sep rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1' : Set.indicator (sep.ringSet 1) (fun _ => (1 : ℝ)) q ≤ 1 := by
              by_cases hq : q ∈ sep.ringSet 1 <;> simp [hq]
            linarith
        have := hlist T.separators
        rwa [RingTree.length_separators] at this
      exact_mod_cast hR
    have hnat : T.queryNodes 1 q ≤ (T.numInternalNodes + 1) * (T.height + 1) :=
      h1.trans (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast hnat
  have hint_ge1 : (1 : ℝ) ≤
      ∫ q, (T.queryNodes 1 q : ℝ) ∂(volume.withDensity (uniformCubePDF 1 L)) := by
    have h := integral_mono (integrable_const (1 : ℝ)) hint_q fun q =>
      (by exact_mod_cast RingTree.one_le_queryNodes 1 q T : (1 : ℝ) ≤ (T.queryNodes 1 q : ℝ))
    rwa [integral_const, probReal_univ, one_smul] at h
  have hα_pow_le : α ^ c_exp ≤ 1 / (2 * A) := by
    have h1 : α ≤ ((2 * A) ^ ((1 : ℝ) / c_exp))⁻¹ := by
      rw [hα_eq, div_le_iff₀ hL_pos]
      have hpos : 0 < (2 * A) ^ ((1 : ℝ) / c_exp) := Real.rpow_pos_of_pos (by positivity) _
      calc (2 : ℝ) = ((2 * A) ^ ((1 : ℝ) / c_exp))⁻¹ * (2 * (2 * A) ^ ((1 : ℝ) / c_exp)) := by
            field_simp [hpos.ne']
        _ ≤ ((2 * A) ^ ((1 : ℝ) / c_exp))⁻¹ * L := mul_le_mul_of_nonneg_left hL_ge (by positivity)
    have h2 : α ^ c_exp ≤ (((2 * A) ^ ((1 : ℝ) / c_exp))⁻¹) ^ c_exp :=
      Real.rpow_le_rpow hα_pos.le h1 hce.le
    have h3 : (((2 * A) ^ ((1 : ℝ) / c_exp))⁻¹) ^ c_exp = 1 / (2 * A) := by
      rw [Real.inv_rpow (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hce.ne', Real.rpow_one, one_div]
    linarith
  have hlhs_lt : C * (({x₀, x₁} : Finset _).card : ℝ) * α ^ (c_exp / (1 : ℝ)) *
      (doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) *
      Real.log (({x₀, x₁} : Finset _).card : ℝ) < 1 := by
    rw [Finset.card_pair hne, Nat.cast_ofNat, div_one]
    have heq : C * 2 * α ^ c_exp * (doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) * Real.log 2 =
        A * α ^ c_exp := by dsimp [A]; ring
    rw [heq]
    have hprod : A * α ^ c_exp ≤ A * (1 / (2 * A)) :=
      mul_le_mul_of_nonneg_left hα_pow_le hA_pos.le
    have hhalf : A * (1 / (2 * A)) = 1 / 2 := by field_simp [hA_pos.ne']
    linarith
  linarith

end

end Papers.arxiv_2502_13653
