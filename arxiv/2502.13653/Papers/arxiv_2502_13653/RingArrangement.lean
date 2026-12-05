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
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2502_13653.Defs
public import Papers.arxiv_2502_13653.RelativeApprox
public import Papers.arxiv_2502_13653.VCDimBounds

import CslibFrontier.MachineLearning.PACLearning.DualVCDimension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Section 4 (Part 1): Algorithm 2 Correctness, Doubling Bound, Lemma 4.3, and Ring Arrangements

This module formalizes the foundational Section 4 components of *A Query-Driven Approach to
Space-Efficient Range Searching* (`arXiv:2502.13653`):

- **Algorithm 2 correctness (`RingTree.query_eq_filter`, `main.tex:357-389`)**: exactness of the
  recursive Fixed-Radius-Ball (FRB) query search on any valid ring tree in an arbitrary metric
  space.
- **Euclidean doubling constant (`euclidean_hasDoublingBound`, `euclidean_doublingConst_le`,
  `euclidean_doublingConst_pos`)**: `doublingConst (EuclideanSpace ℝ (Fin d)) ≤ 5 ^ d` via
  `TauCeti.exists_finset_isCover_of_subset_closedBall`.
- **Lemma 4.3 (`\label{lemma:ringsamplesize}`, `main.tex:447-464`)**:
  - `ringSampleSize_countable`: relative `(3/8)`-approximation over all closed Euclidean annuli on
    a countable query domain.
  - `ringSampleSize_borel`: extension to arbitrary Borel probability measures on `ℝ^d` (including
    all continuous PDFs in Theorems 4.4 and 4.5) via monotone rational-annulus approximation.
  - `ringSampleSize_literal_counterexample`: Euclidean-annulus witness showing the literal
    `log (1 / η)` threshold fails as `η → 1⁻`.
- **Affine hyperplane arrangement sign-vector bound & ring arrangement
  (`ncard_affineSignPattern_le`, `exists_ringArrangement_sampleSet`, `main.tex:466-491`)**:
  parabolic lifting of `{h_in^i, h_mid^i, h_out^i}` into `ℝ^{d + 2}` yields a finite candidate
  separator set `𝒞` with `𝒞.card ≤ (6 * |A| + 5) ^ (d + 2)` realizing every combinatorial
  partition of `A = P ∪ S_Q` among separators with nonnegative middle radius (`0 ≤ r_s + r`).

## Main results

- `Papers.arxiv_2502_13653.RingTree.query_eq_filter`
- `Papers.arxiv_2502_13653.euclidean_doublingConst_le`
- `Papers.arxiv_2502_13653.ringSampleSize_countable`
- `Papers.arxiv_2502_13653.ringSampleSize_borel`
- `Papers.arxiv_2502_13653.ringSampleSize_literal_counterexample`
- `Papers.arxiv_2502_13653.ncard_affineSignPattern_le`
- `Papers.arxiv_2502_13653.exists_ringArrangement_sampleSet`
-/

public section

open Cslib.MachineLearning.PACLearning MeasureTheory Metric Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_13653

/-! ### Section 4.1: Exactness of Algorithm 2 (`\label{qtree}`, `main.tex:357-389`) -/

/-- **Algorithm 2 correctness (`main.tex:357-389`)**: on any valid ring tree `T` for a pointset
`P` and search radius `r ≥ 0` in a metric space, `T.query r q` returns exactly
`{p ∈ P | d_M(p, q) ≤ r}` for every query `q`. -/
theorem RingTree.query_eq_filter {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {r : ℝ} (hr : 0 ≤ r) {P : Finset M} {T : RingTree M} (hT : T.IsValid r P) (q : M)
    [DecidablePred fun p : M => dist p q ≤ r] :
    T.query r q = P.filter fun p => dist p q ≤ r := by
  classical
  induction T generalizing P with
  | leaf pts =>
    have hpts : pts = P := RingTree.isValid_leaf_iff.1 hT
    subst hpts
    ext x
    rw [RingTree.mem_query_leaf, Finset.mem_filter]
  | node sep l rt ihl ihr =>
    obtain ⟨P₁, P₂, hP₁, hP₂, hl, hrt⟩ := RingTree.isValid_node_iff.1 hT
    by_cases h1 : dist q sep.center < sep.innerRadius
    · rw [RingTree.query_node_left h1, ihl hl]
      ext p
      simp only [Finset.mem_filter, hP₁, RingSeparator.mem_innerSet, RingSeparator.midRadius_eq]
      constructor
      · rintro ⟨⟨hpP, _⟩, hpq⟩
        exact ⟨hpP, hpq⟩
      · rintro ⟨hpP, hpq⟩
        refine ⟨⟨hpP, ?_⟩, hpq⟩
        have htri := dist_triangle p q sep.center
        linarith
    · by_cases h2 : sep.outerRadius r < dist q sep.center
      · rw [RingTree.query_node_right hr h2, ihr hrt]
        ext p
        simp only [Finset.mem_filter, hP₂, RingSeparator.mem_outerSet, RingSeparator.midRadius_eq]
        constructor
        · rintro ⟨⟨hpP, _⟩, hpq⟩
          exact ⟨hpP, hpq⟩
        · rintro ⟨hpP, hpq⟩
          refine ⟨⟨hpP, ?_⟩, hpq⟩
          have htri := dist_triangle q p sep.center
          rw [dist_comm q p] at htri
          rw [RingSeparator.outerRadius_eq] at h2
          linarith
      · have hring : q ∈ sep.ringSet r :=
          RingSeparator.mem_ringSet.2 ⟨not_lt.1 h1, not_lt.1 h2⟩
        rw [RingTree.query_node_both hring, ihl hl, ihr hrt]
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, hP₁, hP₂,
          RingSeparator.mem_innerSet, RingSeparator.mem_outerSet]
        constructor
        · rintro (⟨⟨hpP, _⟩, hpq⟩ | ⟨⟨hpP, _⟩, hpq⟩) <;> exact ⟨hpP, hpq⟩
        · rintro ⟨hpP, hpq⟩
          rcases lt_or_ge (dist p sep.center) (sep.midRadius r) with hlt | hge
          · exact Or.inl ⟨⟨hpP, hlt⟩, hpq⟩
          · exact Or.inr ⟨⟨hpP, hge⟩, hpq⟩

/-! ### Euclidean Doubling Constant Bound via `TauCeti` Covering Numbers -/

/-- Every closed Euclidean ball of radius `r > 0` in `ℝ^d` is covered by at most `5 ^ d` closed
balls of radius `r / 2`. -/
theorem euclidean_hasDoublingBound (d : ℕ) :
    HasDoublingBound (EuclideanSpace ℝ (Fin d)) (5 ^ d) := by
  rw [hasDoublingBound_iff]
  intro p r hr
  let ε : ℝ≥0 := ⟨r / 2, by positivity⟩
  let rNN : ℝ≥0 := ⟨r, hr.le⟩
  have hε : ε ≠ 0 := by
    intro h
    have hval : (ε : ℝ) = 0 := congrArg NNReal.toReal h
    change r / 2 = 0 at hval
    linarith
  obtain ⟨N, _, hcov, hcard⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (E := EuclideanSpace ℝ (Fin d))
      (x := p) (r := rNN) hε (Set.Subset.refl (closedBall p (rNN : ℝ)))
  refine ⟨N, ?_, ?_⟩
  · have hratio : (1 : ℝ) + 2 * (rNN : ℝ) / (ε : ℝ) = 5 := by
      change (1 : ℝ) + 2 * r / (r / 2) = 5
      field_simp [hr.ne']
      ring
    rw [hratio, finrank_euclideanSpace_fin] at hcard
    exact_mod_cast hcard
  · have hsub := Metric.isCover_iff_subset_iUnion_closedBall.1 hcov
    exact hsub

/-- The doubling constant of `ℝ^d` is at most `5 ^ d`. -/
theorem euclidean_doublingConst_le (d : ℕ) :
    doublingConst (EuclideanSpace ℝ (Fin d)) ≤ 5 ^ d :=
  doublingConst_le (euclidean_hasDoublingBound d)

/-- The doubling constant of `ℝ^d` is at least `1`. -/
theorem euclidean_doublingConst_pos (d : ℕ) :
    1 ≤ doublingConst (EuclideanSpace ℝ (Fin d)) := by
  have hb : HasDoublingBound (EuclideanSpace ℝ (Fin d))
      (doublingConst (EuclideanSpace ℝ (Fin d))) :=
    hasDoublingBound_doublingConst ⟨5 ^ d, euclidean_hasDoublingBound d⟩
  obtain ⟨centers, hcard, hcov⟩ := hasDoublingBound_iff.1 hb 0 1 one_pos
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ⋃ x ∈ centers, closedBall x (1 / 2) :=
    hcov (mem_closedBall_self zero_le_one)
  simp only [Set.mem_iUnion] at h0
  obtain ⟨x, hx, _⟩ := h0
  have hpos : 0 < centers.card := Finset.card_pos.2 ⟨x, hx⟩
  omega

/-! ### Lemma 4.3: Sample Complexity for Euclidean Annuli -/

/-- Explicit universal sample-complexity threshold for Lemma 4.3:
`relativeSampleSize (16 * (d + 2)) η δ = O((1 / η) * (d * log (2 / η) + log (2 / δ)))`. -/
noncomputable def ringSampleSize (d : ℕ) (η δ : ℝ) : ℝ :=
  relativeSampleSize (16 * (d + 2)) η δ

/-- Equation lemma for `ringSampleSize`. -/
lemma ringSampleSize_eq (d : ℕ) (η δ : ℝ) :
    ringSampleSize d η δ = relativeSampleSize (16 * (d + 2)) η δ := by
  unfold ringSampleSize; rfl

/-- **Lemma 4.3 (`\label{lemma:ringsamplesize}`, `main.tex:447-464`)** on a countable subset
`Q ⊆ ℝ^d` (mapped via `embed : Q → EuclideanSpace ℝ (Fin d)`). -/
theorem ringSampleSize_countable {d m : ℕ} {Q : Type*}
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [Countable Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] (embed : Q → EuclideanSpace ℝ (Fin d))
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : ringSampleSize d η δ ≤ m) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => μ)
      {S | ∀ (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
        |empiricalMean (fun q => closedRingInd p r₁ r₂ (embed q)) S -
            (μ {q | embed q ∈ closedRing p r₁ r₂}).toReal| ≤
          (3 / 8) * max (μ {q | embed q ∈ closedRing p r₁ r₂}).toReal η} := by
  let ℱ : ConceptClass Q Bool := (fun g => g ∘ embed) '' closedAnnulusClass d
  have hℱ_vc : ∀ W : Finset Q, SetShatters ℱ ↑W → W.card ≤ 16 * (d + 2) := fun W hW =>
    SetShatters.card_le_of_comp (fun V hV => card_le_of_setShatters_closedAnnuli d hV) hW
  have hrel := relativeApprox_functions μ hℱ_vc hη0 hη1 hδ0 hδ1
    (by rwa [ringSampleSize_eq] at hm)
  refine hrel.trans (measure_mono fun S hS p r₁ r₂ => ?_)
  have hf : (fun q => closedRingInd p r₁ r₂ (embed q)) ∈ ℱ :=
    ⟨closedRingInd p r₁ r₂, closedRingInd_mem_closedAnnulusClass p r₁ r₂, rfl⟩
  have hbound := hS _ hf
  have hset : {q : Q | closedRingInd p r₁ r₂ (embed q) = true} =
      {q : Q | embed q ∈ closedRing p r₁ r₂} := by
    ext q; exact closedRingInd_eq_true
  rwa [hset] at hbound

/-- Rational-parameterized closed Euclidean annuli in `ℝ^d`. -/
private noncomputable def ratPoint {d : ℕ} (q : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => (q i : ℝ))

private noncomputable def ratClosedAnnulusClass (d : ℕ) :
    ConceptClass (EuclideanSpace ℝ (Fin d)) Bool :=
  {f | ∃ (q : Fin d → ℚ) (a b : ℚ), f = closedRingInd (ratPoint q) (a : ℝ) (b : ℝ)}

/-- Closed Euclidean rings are Borel measurable sets. -/
lemma measurableSet_closedRing {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ) :
    MeasurableSet (closedRing p r₁ r₂) := by
  have heq : closedRing p r₁ r₂ =
      {x | r₁ ≤ dist x p} ∩ {x | dist x p ≤ r₂} := by
    ext x; simp [mem_closedRing]
  rw [heq]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => dist x p :=
    continuous_id.dist continuous_const
  exact (measurableSet_le measurable_const hcont.measurable).inter
    (measurableSet_le hcont.measurable measurable_const)

private lemma exists_ratPoint_dist_lt {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) : ∃ q : Fin d → ℚ, dist (ratPoint q) p < ε := by
  have hcoord : ∀ i : Fin d, ∃ qi : ℚ, |(qi : ℝ) - p i| < ε / ((d : ℝ) + 1) := fun i => by
    obtain ⟨qi, hlo, hhi⟩ := exists_rat_btwn
      (show p i - ε / ((d : ℝ) + 1) < p i + ε / ((d : ℝ) + 1) by
        have : 0 < ε / ((d : ℝ) + 1) := by positivity
        linarith)
    exact ⟨qi, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using hcoord
  refine ⟨q, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖ratPoint q - p‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(ratPoint q - p) i‖ ^ 2 ≤ (ε / ((d : ℝ) + 1)) ^ 2 := fun i => by
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      have hqi : (ratPoint q) i = (q i : ℝ) := rfl
      rw [hqi]
      exact sq_le_sq' (by linarith [abs_nonneg ((q i : ℝ) - p i), hq i]) (hq i).le
    calc ∑ i : Fin d, ‖(ratPoint q - p) i‖ ^ 2
        ≤ ∑ _i : Fin d, (ε / ((d : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * (ε / ((d : ℝ) + 1)) ^ 2 := by simp
      _ < ((d : ℝ) + 1) ^ 2 * (ε / ((d : ℝ) + 1)) ^ 2 := by
          have hd : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
          exact mul_lt_mul_of_pos_right hd (by positivity)
      _ = ε ^ 2 := by field_simp [show ((d : ℝ) + 1) ≠ 0 by positivity]
  nlinarith [norm_nonneg (ratPoint q - p)]

private lemma exists_antitone_ratAnnuli {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (_hr : r₁ ≤ r₂) :
    ∃ (q : ℕ → Fin d → ℚ) (a b : ℕ → ℚ),
      Antitone (fun k => closedRing (ratPoint (q k)) (a k : ℝ) (b k : ℝ)) ∧
      (⋂ k : ℕ, closedRing (ratPoint (q k)) (a k : ℝ) (b k : ℝ)) = closedRing p r₁ r₂ := by
  have hstep : ∀ k : ℕ, ∃ (qk : Fin d → ℚ) (ak bk : ℚ),
      dist (ratPoint qk) p < 1 / (16 * (4 : ℝ) ^ k) ∧
      r₁ - 1 / (2 * (4 : ℝ) ^ k) < (ak : ℝ) ∧ (ak : ℝ) < r₁ - 1 / (4 * (4 : ℝ) ^ k) ∧
      r₂ + 1 / (4 * (4 : ℝ) ^ k) < (bk : ℝ) ∧ (bk : ℝ) < r₂ + 1 / (2 * (4 : ℝ) ^ k) := by
    intro k
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    obtain ⟨qk, hqk⟩ := exists_ratPoint_dist_lt p (show 0 < 1 / (16 * (4 : ℝ) ^ k) by positivity)
    obtain ⟨ak, hak1, hak2⟩ := exists_rat_btwn
      (show r₁ - 1 / (2 * (4 : ℝ) ^ k) < r₁ - 1 / (4 * (4 : ℝ) ^ k) by
        have : 1 / (4 * (4 : ℝ) ^ k) < 1 / (2 * (4 : ℝ) ^ k) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith)
    obtain ⟨bk, hbk1, hbk2⟩ := exists_rat_btwn
      (show r₂ + 1 / (4 * (4 : ℝ) ^ k) < r₂ + 1 / (2 * (4 : ℝ) ^ k) by
        have : 1 / (4 * (4 : ℝ) ^ k) < 1 / (2 * (4 : ℝ) ^ k) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith)
    exact ⟨qk, ak, bk, hqk, hak1, hak2, hbk1, hbk2⟩
  choose q a b hq ha1 ha2 hb1 hb2 using hstep
  refine ⟨q, a, b, ?_, ?_⟩
  · refine antitone_nat_of_succ_le fun k x hx => ?_
    simp only [mem_closedRing] at hx ⊢
    have hdist_q : dist (ratPoint (q (k + 1))) (ratPoint (q k)) < 5 / (64 * (4 : ℝ) ^ k) := by
      have htri := dist_triangle (ratPoint (q (k + 1))) p (ratPoint (q k))
      rw [dist_comm p (ratPoint (q k))] at htri
      have h1 := hq (k + 1)
      have h2 := hq k
      rw [pow_succ] at h1
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have hsum : 1 / (16 * ((4 : ℝ) ^ k * 4)) + 1 / (16 * (4 : ℝ) ^ k) =
          5 / (64 * (4 : ℝ) ^ k) := by field_simp [h4pos.ne']; ring
      linarith
    have htri1 := dist_triangle x (ratPoint (q k)) (ratPoint (q (k + 1)))
    have htri2 := dist_triangle x (ratPoint (q (k + 1))) (ratPoint (q k))
    rw [dist_comm (ratPoint (q k)) (ratPoint (q (k + 1)))] at htri1
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have ha1' := ha1 (k + 1)
    have hb2' := hb2 (k + 1)
    rw [pow_succ] at ha1' hb2'
    have hgap : 1 / (2 * ((4 : ℝ) ^ k * 4)) + 5 / (64 * (4 : ℝ) ^ k) < 1 / (4 * (4 : ℝ) ^ k) := by
      have heq : 1 / (4 * (4 : ℝ) ^ k) - (1 / (2 * ((4 : ℝ) ^ k * 4)) + 5 / (64 * (4 : ℝ) ^ k)) =
          3 / (64 * (4 : ℝ) ^ k) := by field_simp [h4pos.ne']; ring
      have hpos : (0 : ℝ) < 3 / (64 * (4 : ℝ) ^ k) := by positivity
      linarith
    have := ha2 k
    have := hb1 k
    constructor <;> linarith
  · ext x
    simp only [Set.mem_iInter, mem_closedRing]
    constructor
    · intro hx
      constructor
      · by_contra hlt
        push Not at hlt
        set ε := r₁ - dist x p
        have hε : 0 < ε := by linarith
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        have h4k : (k : ℝ) ≤ (4 : ℝ) ^ k := by
          have : k ≤ 4 ^ k := (Nat.lt_two_pow_self (n := k)).le.trans
            (Nat.pow_le_pow_left (by norm_num) k)
          exact_mod_cast this
        have hinv : 1 / (4 : ℝ) ^ k < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).1 hk
          nlinarith
        have htri := dist_triangle x p (ratPoint (q k))
        rw [dist_comm p (ratPoint (q k))] at htri
        have h1 := (hx k).1
        have h2 := ha1 k
        have h3 := hq k
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have hfrac : 1 / (16 * (4 : ℝ) ^ k) + 1 / (2 * (4 : ℝ) ^ k) ≤ 1 / (4 : ℝ) ^ k := by
          have : 1 / (4 : ℝ) ^ k - (1 / (16 * (4 : ℝ) ^ k) + 1 / (2 * (4 : ℝ) ^ k)) =
              7 / (16 * (4 : ℝ) ^ k) := by field_simp [h4pos.ne']; ring
          have hpos : (0 : ℝ) < 7 / (16 * (4 : ℝ) ^ k) := by positivity
          linarith
        linarith
      · by_contra hlt
        push Not at hlt
        set ε := dist x p - r₂
        have hε : 0 < ε := by linarith
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        have h4k : (k : ℝ) ≤ (4 : ℝ) ^ k := by
          have : k ≤ 4 ^ k := (Nat.lt_two_pow_self (n := k)).le.trans
            (Nat.pow_le_pow_left (by norm_num) k)
          exact_mod_cast this
        have hinv : 1 / (4 : ℝ) ^ k < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).1 hk
          nlinarith
        have htri := dist_triangle x (ratPoint (q k)) p
        have h1 := (hx k).2
        have h2 := hb2 k
        have h3 := hq k
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have hfrac : 1 / (16 * (4 : ℝ) ^ k) + 1 / (2 * (4 : ℝ) ^ k) ≤ 1 / (4 : ℝ) ^ k := by
          have : 1 / (4 : ℝ) ^ k - (1 / (16 * (4 : ℝ) ^ k) + 1 / (2 * (4 : ℝ) ^ k)) =
              7 / (16 * (4 : ℝ) ^ k) := by field_simp [h4pos.ne']; ring
          have hpos : (0 : ℝ) < 7 / (16 * (4 : ℝ) ^ k) := by positivity
          linarith
        linarith
    · rintro ⟨h1, h2⟩ k
      have htri1 := dist_triangle x (ratPoint (q k)) p
      have htri2 := dist_triangle x p (ratPoint (q k))
      rw [dist_comm p (ratPoint (q k))] at htri2
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have hgap : 1 / (16 * (4 : ℝ) ^ k) < 1 / (4 * (4 : ℝ) ^ k) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have := hq k
      have := ha2 k
      have := hb1 k
      constructor <;> linarith

/-- **Lemma 4.3 for arbitrary Borel probability measures on
`ℝ^d`** (covering continuous PDFs in Theorems 4.4 and 4.5 via monotone rational-annulus
approximation). -/
theorem ringSampleSize_borel {d m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : ringSampleSize d η δ ≤ m) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => μ)
      {S | ∀ (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
        |empiricalMean (closedRingInd p r₁ r₂) S - (μ (closedRing p r₁ r₂)).toReal| ≤
          (3 / 8) * max (μ (closedRing p r₁ r₂)).toReal η} := by
  classical
  have hsub_vc : ratClosedAnnulusClass d ⊆ closedAnnulusClass d := by
    rintro f ⟨q, a, b, rfl⟩
    exact closedRingInd_mem_closedAnnulusClass (ratPoint q) (a : ℝ) (b : ℝ)
  have hvc : ∀ W : Finset (EuclideanSpace ℝ (Fin d)),
      SetShatters (ratClosedAnnulusClass d) ↑W → W.card ≤ 16 * (d + 2) := fun W hW =>
    card_le_of_setShatters_closedAnnuli d (hW.superset hsub_vc)
  have hmeas_rat : ∀ f ∈ ratClosedAnnulusClass d, Measurable f := by
    rintro f ⟨q, a, b, rfl⟩
    have hfun : closedRingInd (ratPoint q) (a : ℝ) (b : ℝ) =
        fun x => if x ∈ closedRing (ratPoint q) (a : ℝ) (b : ℝ) then true else false := by
      ext x
      by_cases h : x ∈ closedRing (ratPoint q) (a : ℝ) (b : ℝ)
      · simp [h, closedRingInd_eq_true.2 h]
      · have hne : closedRingInd (ratPoint q) (a : ℝ) (b : ℝ) x ≠ true :=
          fun ht => h (closedRingInd_eq_true.1 ht)
        simp [h, Bool.eq_false_iff.2 hne]
    rw [hfun]
    exact Measurable.ite (measurableSet_closedRing _ _ _) measurable_const measurable_const
  have hmeas_emp : ∀ (f : EuclideanSpace ℝ (Fin d) → Bool), Measurable f →
      Measurable fun S : Fin m → EuclideanSpace ℝ (Fin d) => empiricalMean f S := by
    intro f hf
    have hEq : (fun S : Fin m → EuclideanSpace ℝ (Fin d) => empiricalMean f S) =
        fun S => (∑ i : Fin m, if f (S i) = true then (1 : ℝ) else 0) / m := by
      ext S
      rw [empiricalMean_eq, Finset.card_filter, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hEq]
    refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
    have hcomp : Measurable fun S : Fin m → EuclideanSpace ℝ (Fin d) => f (S i) :=
      hf.comp (measurable_pi_apply i)
    exact Measurable.ite (hcomp (measurableSet_singleton true)) measurable_const measurable_const
  have hJ_meas : MeasurableSet (doubleSampleDEtaEvent (ratClosedAnnulusClass d) m η (1 / 9)) := by
    have hEq : doubleSampleDEtaEvent (ratClosedAnnulusClass d) m η (1 / 9) =
        ⋃ (p : (Fin d → ℚ) × ℚ × ℚ),
          {z : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) |
            ((1 / 9 : ℝ) / 4) * (η +
                empiricalMean (closedRingInd (ratPoint p.1) (p.2.1 : ℝ) (p.2.2 : ℝ)) z.1 +
                empiricalMean (closedRingInd (ratPoint p.1) (p.2.1 : ℝ) (p.2.2 : ℝ)) z.2) <
              |empiricalMean (closedRingInd (ratPoint p.1) (p.2.1 : ℝ) (p.2.2 : ℝ)) z.1 -
                empiricalMean (closedRingInd (ratPoint p.1) (p.2.1 : ℝ) (p.2.2 : ℝ)) z.2|} := by
      ext z
      rw [mem_doubleSampleDEtaEvent]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ratClosedAnnulusClass]
      constructor
      · rintro ⟨f, ⟨q, a, b, rfl⟩, h⟩; exact ⟨(q, a, b), h⟩
      · rintro ⟨⟨q, a, b⟩, h⟩; exact ⟨_, ⟨q, a, b, rfl⟩, h⟩
    rw [hEq]
    refine MeasurableSet.iUnion fun ⟨q, a, b⟩ => ?_
    have hf := hmeas_rat _ ⟨q, a, b, rfl⟩
    have hm1 : Measurable fun z : (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) =>
        empiricalMean (closedRingInd (ratPoint q) (a : ℝ) (b : ℝ)) z.1 :=
      (hmeas_emp _ hf).comp measurable_fst
    have hm2 : Measurable fun z : (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) =>
        empiricalMean (closedRingInd (ratPoint q) (a : ℝ) (b : ℝ)) z.2 :=
      (hmeas_emp _ hf).comp measurable_snd
    exact measurableSet_lt
      (measurable_const.mul ((measurable_const.add hm1).add hm2))
      (continuous_abs.measurable.comp (hm1.sub hm2))
  have hbad := relativeApprox_of_measurable μ hvc hmeas_rat hη0 hη1 hδ0 hδ1
    (by rwa [ringSampleSize_eq] at hm) hJ_meas
  set BadRat : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    {S | ∃ f ∈ ratClosedAnnulusClass d,
      (3 / 8) * max (μ {z | f z = true}).toReal η <
        |empiricalMean f S - (μ {z | f z = true}).toReal|}
  have hBadRat_meas : MeasurableSet BadRat := by
    have hEq : BadRat = ⋃ (p : (Fin d → ℚ) × ℚ × ℚ),
        {S : Fin m → EuclideanSpace ℝ (Fin d) |
          (3 / 8) * max (μ (closedRing (ratPoint p.1) (p.2.1 : ℝ) (p.2.2 : ℝ))).toReal η <
            |empiricalMean (closedRingInd (ratPoint p.1) (p.2.1 : ℝ) (p.2.2 : ℝ)) S -
              (μ (closedRing (ratPoint p.1) (p.2.1 : ℝ) (p.2.2 : ℝ))).toReal|} := by
      ext S
      simp only [BadRat, Set.mem_ofPred_eq, Set.mem_iUnion, ratClosedAnnulusClass]
      constructor
      · rintro ⟨f, ⟨q, a, b, rfl⟩, h⟩
        have hs : {z | closedRingInd (ratPoint q) (a : ℝ) (b : ℝ) z = true} =
            closedRing (ratPoint q) (a : ℝ) (b : ℝ) := by ext z; exact closedRingInd_eq_true
        rw [hs] at h
        exact ⟨(q, a, b), h⟩
      · rintro ⟨⟨q, a, b⟩, h⟩
        refine ⟨_, ⟨q, a, b, rfl⟩, ?_⟩
        have hs : {z | closedRingInd (ratPoint q) (a : ℝ) (b : ℝ) z = true} =
            closedRing (ratPoint q) (a : ℝ) (b : ℝ) := by ext z; exact closedRingInd_eq_true
        rwa [hs]
    rw [hEq]
    refine MeasurableSet.iUnion fun ⟨q, a, b⟩ => ?_
    have hf := hmeas_rat _ ⟨q, a, b, rfl⟩
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hmeas_emp _ hf).sub measurable_const))
  have hGoodRat_ge : ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => μ) BadRatᶜ := by
    rw [prob_compl_eq_one_sub hBadRat_meas, ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hbad 1
  refine hGoodRat_ge.trans (measure_mono fun S hS p r₁ r₂ => ?_)
  have hSrat : ∀ (q : Fin d → ℚ) (a b : ℚ),
      |empiricalMean (closedRingInd (ratPoint q) (a : ℝ) (b : ℝ)) S -
          (μ (closedRing (ratPoint q) (a : ℝ) (b : ℝ))).toReal| ≤
        (3 / 8) * max (μ (closedRing (ratPoint q) (a : ℝ) (b : ℝ))).toReal η := by
    intro q a b
    by_contra hlt
    push Not at hlt
    apply hS
    refine ⟨_, ⟨q, a, b, rfl⟩, ?_⟩
    have hs : {z | closedRingInd (ratPoint q) (a : ℝ) (b : ℝ) z = true} =
        closedRing (ratPoint q) (a : ℝ) (b : ℝ) := by ext z; exact closedRingInd_eq_true
    rwa [hs]
  by_cases hr : r₁ ≤ r₂
  · obtain ⟨q, a, b, hanti, hinter⟩ := exists_antitone_ratAnnuli p hr
    let R : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun k => closedRing (ratPoint (q k)) (a k : ℝ) (b k : ℝ)
    have htend_enn : Tendsto (fun k => μ (R k)) atTop (𝓝 (μ (closedRing p r₁ r₂))) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop
        (fun k => (measurableSet_closedRing _ _ _).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ (R 0)⟩
    have htend : Tendsto (fun k => (μ (R k)).toReal) atTop (𝓝 (μ (closedRing p r₁ r₂)).toReal) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend_enn
    have hev_i : ∀ i : Fin m, ∃ K₀ : ℕ, ∀ k ≥ K₀,
        (S i ∈ R k ↔ S i ∈ closedRing p r₁ r₂) := fun i => by
      by_cases hi : S i ∈ closedRing p r₁ r₂
      · refine ⟨0, fun k _ => ⟨fun _ => hi, fun _ => ?_⟩⟩
        rw [← hinter] at hi
        exact Set.mem_iInter.1 hi k
      · rw [← hinter, Set.mem_iInter, not_forall] at hi
        obtain ⟨K₀, hK₀⟩ := hi
        refine ⟨K₀, fun k hk => ⟨fun hmem => absurd (hanti hk hmem) hK₀, fun hmem => ?_⟩⟩
        rw [← hinter] at hmem
        exact absurd (Set.mem_iInter.1 hmem K₀) hK₀
    choose K₀ hK₀ using hev_i
    let Kmax : ℕ := Finset.univ.sup K₀
    have hev_emp : ∀ k ≥ Kmax,
        empiricalMean (closedRingInd (ratPoint (q k)) (a k : ℝ) (b k : ℝ)) S =
          empiricalMean (closedRingInd p r₁ r₂) S := by
      intro k hk
      rw [empiricalMean_eq, empiricalMean_eq]
      congr 2
      refine congrArg Finset.card ?_
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, closedRingInd_eq_true]
      exact hK₀ i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)
    set emp := empiricalMean (closedRingInd p r₁ r₂) S
    have htend_lhs : Tendsto (fun k => |emp - (μ (R k)).toReal|) atTop
        (𝓝 |emp - (μ (closedRing p r₁ r₂)).toReal|) :=
      (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp htend
    have htend_rhs : Tendsto (fun k => (3 / 8 : ℝ) * max (μ (R k)).toReal η) atTop
        (𝓝 ((3 / 8 : ℝ) * max (μ (closedRing p r₁ r₂)).toReal η)) :=
      ((continuous_const.mul (continuous_id.max continuous_const)).continuousAt.tendsto).comp htend
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (eventually_atTop.2 ⟨Kmax, fun k hk => ?_⟩)
    rw [← hev_emp k hk]
    exact hSrat (q k) (a k) (b k)
  · push Not at hr
    have hemp_set : closedRing p r₁ r₂ = ∅ := by
      ext x; simp only [mem_closedRing, Set.mem_empty_iff_false, iff_false]; intro h; linarith
    have hrat_emp : closedRing (ratPoint (fun _ : Fin d => (0 : ℚ))) ((1 : ℚ) : ℝ) ((0 : ℚ) : ℝ) =
        ∅ := by
      ext x
      simp only [mem_closedRing, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      norm_num at h1 h2
      rw [h2, dist_self] at h1
      linarith
    have h := hSrat (fun _ => 0) 1 0
    have hemp_ind : closedRingInd p r₁ r₂ =
        closedRingInd (ratPoint (fun _ : Fin d => (0 : ℚ))) ((1 : ℚ) : ℝ) ((0 : ℚ) : ℝ) := by
      funext x
      apply Bool.eq_iff_iff.2
      simp only [closedRingInd_eq_true, hemp_set, hrat_emp]
    rw [hemp_ind, hemp_set]
    rwa [hrat_emp] at h

/-- Formalization-note witness: the literal `log (1 / η)` threshold in Lemma 4.3
(`\label{lemma:ringsamplesize}`, `main.tex:449`) fails for closed Euclidean annuli as `η → 1⁻`,
proved using the standard basis `{e_0, ..., e_{d-1}} ⊂ ℝ^d` shattered by closed balls
`closedRing p 0 (Real.sqrt d)`. -/
theorem ringSampleSize_literal_counterexample (c : ℝ) :
    ∃ (d m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure μ)
      (δ η : ℝ),
      0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧
      c / η * ((d : ℝ) * Real.log (1 / η) + Real.log (1 / δ)) ≤ m ∧
      Measure.pi (fun _ : Fin m => μ)
        {S | ∀ (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
          |empiricalMean (closedRingInd p r₁ r₂) S - (μ (closedRing p r₁ r₂)).toReal| ≤
            (3 / 8) * max (μ (closedRing p r₁ r₂)).toReal η} = 0 := by
  classical
  set c' : ℝ := max c 1
  set d : ℕ := ⌈16 * c'⌉₊ + 4
  set η : ℝ := Real.exp (-(1 : ℝ) / d)
  set m : ℕ := ⌈4 * c'⌉₊
  have hc'_ge1 : 1 ≤ c' := le_max_right c 1
  have hd_pos : 0 < d := by omega
  have hd_ge4 : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt1 : η < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_div]; exact neg_lt_zero.2 (by positivity))
  have hη_ge_half : (1 : ℝ) / 2 ≤ η := by
    have h1 := Real.add_one_le_exp (-(1 : ℝ) / d)
    rw [neg_div] at h1
    have h2 : (1 : ℝ) / d ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    change (1 : ℝ) / 2 ≤ Real.exp (-(1 : ℝ) / d)
    rw [neg_div]
    linarith
  have hlog_inv : Real.log (1 / η) = 1 / d := by
    simp only [η, one_div, ← Real.exp_neg, neg_div, neg_neg, Real.log_exp]
  have hm_ge : c / η * ((d : ℝ) * Real.log (1 / η) + Real.log (1 / (1 / 2 : ℝ))) ≤ m := by
    have hdlog : (d : ℝ) * Real.log (1 / η) = 1 := by rw [hlog_inv]; field_simp
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      rw [one_div_one_div]; linarith [Real.log_two_lt_d9]
    have hfac_nn : 0 ≤ 1 + Real.log (1 / (1 / 2 : ℝ)) := by
      rw [one_div_one_div]; linarith [Real.log_two_gt_d9]
    have hdiv : c / η ≤ 2 * c' := by
      rw [div_le_iff₀ hη_pos]
      have hc_le : c ≤ c' := le_max_left c 1
      nlinarith
    have hthr : c / η * ((d : ℝ) * Real.log (1 / η) + Real.log (1 / (1 / 2 : ℝ))) ≤ 4 * c' := by
      rw [hdlog]
      calc c / η * (1 + Real.log (1 / (1 / 2 : ℝ)))
          ≤ (2 * c') * (1 + Real.log (1 / (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiv hfac_nn
        _ ≤ (2 * c') * 2 := by nlinarith
        _ = 4 * c' := by ring
    exact hthr.trans (Nat.le_ceil _)
  have h2m_lt : 2 * m < d := by
    have hceil1 : (m : ℝ) < 4 * c' + 1 := Nat.ceil_lt_add_one (by positivity)
    have hceil2 : 16 * c' ≤ (⌈16 * c'⌉₊ : ℝ) := Nat.le_ceil _
    have hR : (2 * m : ℝ) < d := by push_cast [d]; linarith
    exact_mod_cast hR
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j =>
    WithLp.toLp 2 (fun i : Fin d => if i = j then (1 : ℝ) else 0)
  have he_inj : Function.Injective e := by
    intro j₁ j₂ h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j₁) h
    simp only [e, ↓reduceIte] at this
    by_contra hne
    simp [hne] at this
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    (d : ℝ≥0∞)⁻¹ • ∑ j : Fin d, Measure.dirac (e j)
  have hμ_apply : ∀ s : Set (EuclideanSpace ℝ (Fin d)),
      μ s = (d : ℝ≥0∞)⁻¹ * ∑ j : Fin d, Measure.dirac (e j) s := fun s => by
    simp [μ]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ_apply Set.univ]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hd_pos.ne') (ENNReal.natCast_ne_top d)
  refine ⟨d, m, μ, hμ_prob, 1 / 2, η, by norm_num, by norm_num, hη_pos, hη_lt1, hm_ge, ?_⟩
  let Good : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    {S | ∀ (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
      |empiricalMean (closedRingInd p r₁ r₂) S - (μ (closedRing p r₁ r₂)).toReal| ≤
        (3 / 8) * max (μ (closedRing p r₁ r₂)).toReal η}
  let Supp : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    Set.univ.pi fun _ : Fin m => Set.range e
  have hrange_meas : MeasurableSet (Set.range e) := (Set.finite_range e).measurableSet
  have hSupp_meas : MeasurableSet Supp := MeasurableSet.univ_pi fun _ => hrange_meas
  have hμ_range : μ (Set.range e) = 1 := by
    rw [hμ_apply (Set.range e)]
    have hdirac : ∀ j : Fin d, Measure.dirac (e j) (Set.range e) = 1 := fun j => by
      rw [Measure.dirac_apply' _ hrange_meas, Set.indicator_of_mem (Set.mem_range_self j),
        Pi.one_apply]
    simp only [hdirac, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hd_pos.ne') (ENNReal.natCast_ne_top d)
  have hSupp_compl_zero : Measure.pi (fun _ : Fin m => μ) Suppᶜ = 0 := by
    rw [prob_compl_eq_one_sub hSupp_meas, Measure.pi_pi]
    simp [hμ_range]
  have hGood_sub : Good ⊆ Suppᶜ := by
    intro S hSG hSS
    let U : Finset (Fin d) := Finset.univ.filter fun j : Fin d => e j ∉ Finset.univ.image S
    have hU_card : d - m ≤ U.card := by
      have hhit : (Finset.univ.filter fun j : Fin d => e j ∈ Finset.univ.image S).card ≤ m := by
        have h1 : ((Finset.univ.filter fun j : Fin d => e j ∈ Finset.univ.image S).image e).card ≤
            (Finset.univ.image S).card := Finset.card_le_card fun x hx => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
          exact (Finset.mem_filter.1 hj).2
        rw [Finset.card_image_of_injective _ he_inj] at h1
        exact h1.trans (Finset.card_image_le.trans (by simp))
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin d))) (p := fun j => e j ∈ Finset.univ.image S)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      change d - m ≤ (Finset.univ.filter fun j : Fin d => ¬ e j ∈ Finset.univ.image S).card
      omega
    let p : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d => if i ∈ U then (1 : ℝ) else -1)
    have hdist_ej : ∀ j : Fin d, dist (e j) p ^ 2 =
        if j ∈ U then (d : ℝ) - 1 else (d : ℝ) + 3 := by
      intro j
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin d, ‖(e j - p) i‖ ^ 2 =
          1 + if i = j then (if j ∈ U then (-1 : ℝ) else 3) else 0 := fun i => by
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        change ((if i = j then (1 : ℝ) else 0) - (if i ∈ U then (1 : ℝ) else -1)) ^ 2 = _
        by_cases hij : i = j
        · subst hij
          by_cases hjU : i ∈ U
          · simp [hjU]
          · simp [hjU]; norm_num
        · by_cases hiU : i ∈ U <;> simp [hij, hiU]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
      by_cases hjU : j ∈ U
      · simp [hjU]; ring
      · simp [hjU]
    have hej_mem : ∀ j : Fin d, e j ∈ closedRing p 0 (Real.sqrt d) ↔ j ∈ U := by
      intro j
      simp only [mem_closedRing, dist_nonneg, true_and]
      have hsq_iff : dist (e j) p ≤ Real.sqrt d ↔ dist (e j) p ^ 2 ≤ (d : ℝ) := by
        constructor
        · intro h
          calc dist (e j) p ^ 2 ≤ (Real.sqrt d) ^ 2 :=
                sq_le_sq' (by linarith [dist_nonneg (x := e j) (y := p), Real.sqrt_nonneg d]) h
            _ = d := Real.sq_sqrt (Nat.cast_nonneg d)
        · intro h
          rw [← Real.sqrt_sq dist_nonneg]
          exact Real.sqrt_le_sqrt h
      rw [hsq_iff, hdist_ej j]
      by_cases hjU : j ∈ U <;> simp [hjU]
    have hemp0 : empiricalMean (closedRingInd p 0 (Real.sqrt d)) S = 0 := by
      rw [empiricalMean_eq]
      have hf0 : (Finset.univ.filter fun i : Fin m =>
          closedRingInd p 0 (Real.sqrt d) (S i) = true) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, closedRingInd_eq_true,
          Finset.notMem_empty, iff_false]
        obtain ⟨j, hj⟩ := hSS i (Set.mem_univ i)
        rw [← hj, hej_mem j]
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hj.symm⟩
      rw [hf0, Finset.card_empty, Nat.cast_zero, zero_div]
    have hμ_val : (μ (closedRing p 0 (Real.sqrt d))).toReal = (U.card : ℝ) / d := by
      have hmeasR := measurableSet_closedRing p 0 (Real.sqrt d)
      have hsum : ∑ j : Fin d, Measure.dirac (e j) (closedRing p 0 (Real.sqrt d)) =
          (U.card : ℝ≥0∞) := by
        have hterm : ∀ j : Fin d, Measure.dirac (e j) (closedRing p 0 (Real.sqrt d)) =
            if j ∈ U then (1 : ℝ≥0∞) else 0 := fun j => by
          rw [Measure.dirac_apply' _ hmeasR]
          by_cases hj : j ∈ U
          · simp [Set.indicator, (hej_mem j).2 hj, hj]
          · simp [Set.indicator, mt (hej_mem j).1 hj, hj]
        simp [hterm]
      rw [hμ_apply, hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, inv_mul_eq_div]
    have hprob_gt : (1 : ℝ) / 2 < (μ (closedRing p 0 (Real.sqrt d))).toReal := by
      rw [hμ_val, lt_div_iff₀ (Nat.cast_pos.2 hd_pos)]
      have h2U : d < 2 * U.card := by omega
      have h2UR : (d : ℝ) < 2 * (U.card : ℝ) := by exact_mod_cast h2U
      linarith
    have hprob_le1 : (μ (closedRing p 0 (Real.sqrt d))).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
    have hbound := hSG p 0 (Real.sqrt d)
    rw [hemp0, zero_sub, abs_neg, abs_of_pos (by linarith)] at hbound
    have hmax_le : max (μ (closedRing p 0 (Real.sqrt d))).toReal η ≤ 1 :=
      max_le hprob_le1 hη_lt1.le
    linarith
  exact le_antisymm ((measure_mono hGood_sub).trans hSupp_compl_zero.le) bot_le

/-! ### Affine Hyperplane Arrangement Sign-Vector Bound & Ring Arrangement (`main.tex:466-491`) -/

/-- Set of sign vectors realized by `N` affine functions `x ↦ L i x + b i` on a real vector
space `V`. -/
noncomputable def affineSignPattern {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (L : Fin N → V →ₗ[ℝ] ℝ) (b : Fin N → ℝ) : Set (Fin N → SignType) :=
  Set.range fun x : V => fun i => SignType.sign (L i x + b i)

private lemma sign_eq_iff_lt {u v : ℝ} (h : SignType.sign u = SignType.sign v) :
    u < 0 ↔ v < 0 := by
  rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h]

private lemma sign_eq_iff_gt {u v : ℝ} (h : SignType.sign u = SignType.sign v) :
    0 < u ↔ 0 < v := by
  have hpos : ∀ w : ℝ, 0 < w ↔ SignType.sign w = 1 := fun w => by
    constructor
    · exact sign_pos
    · intro hw
      rcases lt_trichotomy w 0 with h1 | rfl | h1
      · simp [sign_neg h1] at hw
      · simp at hw
      · exact h1
  rw [hpos u, hpos v, h]

private lemma sign_eq_iff_le {u v : ℝ} (h : SignType.sign u = SignType.sign v) :
    u ≤ 0 ↔ v ≤ 0 := by
  rw [← not_lt, ← not_lt, sign_eq_iff_gt h]

private lemma sign_eq_iff_ge {u v : ℝ} (h : SignType.sign u = SignType.sign v) :
    0 ≤ u ↔ 0 ≤ v := by
  rw [← not_lt, ← not_lt, sign_eq_iff_lt h]

/-- **Affine hyperplane arrangement bound**: `N` affine functions on a `k`-dimensional real vector
space realize at most `(2 * N + 1) ^ k` distinct sign vectors in `SignType^N`. -/
theorem ncard_affineSignPattern_le :
    ∀ (N : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (L : Fin N → V →ₗ[ℝ] ℝ) (b : Fin N → ℝ),
      (affineSignPattern L b).ncard ≤ (2 * N + 1) ^ Module.finrank ℝ V := by
  intro N
  induction N with
  | zero =>
    intro V _ _ _ L b
    have hle : (affineSignPattern L b).ncard ≤ (Set.univ : Set (Fin 0 → SignType)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      pow_zero] at hle
    simpa using hle
  | succ N ih =>
    intro V _ _ _ L b
    by_cases hk : Module.finrank ℝ V = 0
    · rw [hk, pow_zero]
      have hsub : Subsingleton V := Module.finrank_zero_iff.1 hk
      have hle : (affineSignPattern L b).ncard ≤
          ({fun i => SignType.sign (L i 0 + b i)} : Set _).ncard := by
        refine Set.ncard_le_ncard ?_ (Set.finite_singleton _)
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x 0]
        rfl
      simpa using hle
    · let Linit : Fin N → V →ₗ[ℝ] ℝ := fun i => L i.castSucc
      let binit : Fin N → ℝ := fun i => b i.castSucc
      let gL : V →ₗ[ℝ] ℝ := L (Fin.last N)
      let gb : ℝ := b (Fin.last N)
      let π : (Fin (N + 1) → SignType) → (Fin N → SignType) := fun s i => s i.castSucc
      let Sfull : Finset (Fin (N + 1) → SignType) := (Set.toFinite (affineSignPattern L b)).toFinset
      let Sinit : Finset (Fin N → SignType) :=
        (Set.toFinite (affineSignPattern Linit binit)).toFinset
      let Ssplit : Finset (Fin N → SignType) :=
        Sinit.filter fun t => 2 ≤ (Sfull.filter fun s => π s = t).card
      have hfiber_card : ∀ t : Fin N → SignType,
          (Sfull.filter fun s => π s = t).card ≤ 3 := by
        intro t
        have hsub : (Sfull.filter fun s => π s = t) ⊆
            (Finset.univ : Finset SignType).image (fun c => Fin.snoc t c) := by
          intro s hs
          obtain ⟨_, hπ⟩ := Finset.mem_filter.1 hs
          refine Finset.mem_image.2 ⟨s (Fin.last N), Finset.mem_univ _, ?_⟩
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp [← hπ, π]
        have h3 : (Finset.univ : Finset SignType).card = 3 := by
          rw [Finset.card_univ]
          exact (Fintype.card_congr SignType.fin3Equiv.toEquiv).trans (Fintype.card_fin 3)
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans h3.le)
      have hsum_card : Sfull.card ≤ Sinit.card + 2 * Ssplit.card := by
        have hmaps : ∀ s ∈ Sfull, π s ∈ Sinit := by
          intro s hs
          rw [Set.Finite.mem_toFinset] at hs ⊢
          obtain ⟨x, rfl⟩ := hs
          exact ⟨x, rfl⟩
        have hpart : Sfull.card = ∑ t ∈ Sinit, (Sfull.filter fun s => π s = t).card := by
          rw [Finset.card_eq_sum_card_fiberwise hmaps]
        rw [hpart]
        have hbound : ∀ t ∈ Sinit,
            (Sfull.filter fun s => π s = t).card ≤ 1 + if t ∈ Ssplit then 2 else 0 := by
          intro t ht
          by_cases h2 : 2 ≤ (Sfull.filter fun s => π s = t).card
          · have hmem : t ∈ Ssplit := Finset.mem_filter.2 ⟨ht, h2⟩
            have h3 := hfiber_card t
            simp only [hmem, ↓reduceIte]
            omega
          · have hnm : t ∉ Ssplit := fun h => h2 (Finset.mem_filter.1 h).2
            simp only [hnm, ↓reduceIte]
            omega
        calc ∑ t ∈ Sinit, (Sfull.filter fun s => π s = t).card
            ≤ ∑ t ∈ Sinit, (1 + if t ∈ Ssplit then 2 else 0) :=
              Finset.sum_le_sum hbound
          _ = Sinit.card + 2 * Ssplit.card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
                Finset.sum_const, smul_eq_mul, mul_comm]
      have hsplit_zero : ∀ t ∈ Ssplit, ∃ z : V,
          gL z + gb = 0 ∧ ∀ i : Fin N, SignType.sign (Linit i z + binit i) = t i := by
        intro t ht
        have h2 : 2 ≤ (Sfull.filter fun s => π s = t).card := (Finset.mem_filter.1 ht).2
        obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ :=
          Finset.one_lt_card.1 (show 1 < (Sfull.filter fun s => π s = t).card by omega)
        obtain ⟨hs₁f, hπ₁⟩ := Finset.mem_filter.1 hs₁
        obtain ⟨hs₂f, hπ₂⟩ := Finset.mem_filter.1 hs₂
        obtain ⟨x₁, hx₁⟩ := (Set.Finite.mem_toFinset _).1 hs₁f
        obtain ⟨x₂, hx₂⟩ := (Set.Finite.mem_toFinset _).1 hs₂f
        have hsign₁ : ∀ i : Fin N, SignType.sign (Linit i x₁ + binit i) = t i := fun i => by
          rw [← hπ₁]; exact congrFun hx₁ i.castSucc
        have hsign₂ : ∀ i : Fin N, SignType.sign (Linit i x₂ + binit i) = t i := fun i => by
          rw [← hπ₂]; exact congrFun hx₂ i.castSucc
        have hgl_ne : SignType.sign (gL x₁ + gb) ≠ SignType.sign (gL x₂ + gb) := by
          intro heq
          apply hne
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [← hx₁, ← hx₂]; exact heq
          · exact (congrFun hπ₁ j).trans (congrFun hπ₂ j).symm
        by_cases h10 : gL x₁ + gb = 0
        · exact ⟨x₁, h10, hsign₁⟩
        · by_cases h20 : gL x₂ + gb = 0
          · exact ⟨x₂, h20, hsign₂⟩
          · have hopp : (gL x₁ + gb) * (gL x₂ + gb) < 0 := by
              rcases lt_or_gt_of_ne h10 with h1n | h1p <;>
              rcases lt_or_gt_of_ne h20 with h2n | h2p
              · exact absurd ((sign_neg h1n).trans (sign_neg h2n).symm) hgl_ne
              · exact mul_neg_of_neg_of_pos h1n h2p
              · exact mul_neg_of_pos_of_neg h1p h2n
              · exact absurd ((sign_pos h1p).trans (sign_pos h2p).symm) hgl_ne
            have hdiff_ne : gL x₁ + gb - (gL x₂ + gb) ≠ 0 := by
              intro h
              have heq : gL x₁ + gb = gL x₂ + gb := sub_eq_zero.1 h
              rw [heq] at hopp
              nlinarith [sq_nonneg (gL x₂ + gb)]
            let θ : ℝ := (gL x₁ + gb) / (gL x₁ + gb - (gL x₂ + gb))
            have hθ0 : 0 < θ := by
              rcases lt_or_gt_of_ne h10 with h1n | h1p
              · have h2p : 0 < gL x₂ + gb := by nlinarith
                exact div_pos_of_neg_of_neg h1n (by linarith)
              · have h2n : gL x₂ + gb < 0 := by nlinarith
                exact div_pos h1p (by linarith)
            have hθ1 : θ < 1 := by
              rcases lt_or_gt_of_ne h10 with h1n | h1p
              · have h2p : 0 < gL x₂ + gb := by nlinarith
                rw [div_lt_one_of_neg (by linarith)]; linarith
              · have h2n : gL x₂ + gb < 0 := by nlinarith
                rw [div_lt_one (by linarith)]; linarith
            let z : V := (1 - θ) • x₁ + θ • x₂
            have hgz : gL z + gb = 0 := by
              simp only [z, map_add, map_smul, smul_eq_mul, θ]
              field_simp [hdiff_ne]
              ring
            refine ⟨z, hgz, fun i => ?_⟩
            have hval : Linit i z + binit i =
                (1 - θ) * (Linit i x₁ + binit i) + θ * (Linit i x₂ + binit i) := by
              simp only [z, map_add, map_smul, smul_eq_mul]; ring
            rw [hval]
            have hs1 := hsign₁ i
            have hs2 := hsign₂ i
            cases ht_i : t i
            · rw [ht_i] at hs1 hs2
              have hv1 : Linit i x₁ + binit i = 0 := sign_eq_zero_iff.1 hs1
              have hv2 : Linit i x₂ + binit i = 0 := sign_eq_zero_iff.1 hs2
              rw [hv1, hv2]; simp
            · rw [ht_i] at hs1 hs2
              have hv1 : Linit i x₁ + binit i < 0 := sign_eq_neg_one_iff.1 hs1
              have hv2 : Linit i x₂ + binit i < 0 := sign_eq_neg_one_iff.1 hs2
              exact sign_neg (by nlinarith)
            · rw [ht_i] at hs1 hs2
              have hv1 : 0 < Linit i x₁ + binit i := by
                rcases lt_trichotomy (Linit i x₁ + binit i) 0 with h | h | h
                · simp [sign_neg h] at hs1
                · simp [h] at hs1
                · exact h
              have hv2 : 0 < Linit i x₂ + binit i := by
                rcases lt_trichotomy (Linit i x₂ + binit i) 0 with h | h | h
                · simp [sign_neg h] at hs2
                · simp [h] at hs2
                · exact h
              exact sign_pos (by nlinarith)
      have hSinit_le : Sinit.card ≤ (2 * N + 1) ^ Module.finrank ℝ V := by
        rw [← Set.ncard_eq_toFinset_card (affineSignPattern Linit binit) (Set.toFinite _)]
        exact ih Linit binit
      have hSsplit_le : Ssplit.card ≤ (2 * N + 1) ^ (Module.finrank ℝ V - 1) := by
        by_cases hemp : Ssplit = ∅
        · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.2 hemp
          obtain ⟨z₀, hz₀, _⟩ := hsplit_zero t₀ ht₀
          have hgL_ne : gL ≠ 0 := by
            intro h0
            have h2 : 2 ≤ (Sfull.filter fun s => π s = t₀).card := (Finset.mem_filter.1 ht₀).2
            obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ :=
              Finset.one_lt_card.1 (show 1 < (Sfull.filter fun s => π s = t₀).card by omega)
            obtain ⟨hs₁f, hπ₁⟩ := Finset.mem_filter.1 hs₁
            obtain ⟨hs₂f, hπ₂⟩ := Finset.mem_filter.1 hs₂
            obtain ⟨x₁, hx₁⟩ := (Set.Finite.mem_toFinset _).1 hs₁f
            obtain ⟨x₂, hx₂⟩ := (Set.Finite.mem_toFinset _).1 hs₂f
            apply hne
            funext i
            refine Fin.lastCases ?_ (fun j => (congrFun hπ₁ j).trans (congrFun hπ₂ j).symm) i
            rw [← hx₁, ← hx₂]
            change SignType.sign (gL x₁ + gb) = SignType.sign (gL x₂ + gb)
            simp [h0]
          let K := LinearMap.ker gL
          let LK : Fin N → K →ₗ[ℝ] ℝ := fun i => (Linit i).comp K.subtype
          let bK : Fin N → ℝ := fun i => Linit i z₀ + binit i
          have hsub_K : (Ssplit : Set (Fin N → SignType)) ⊆ affineSignPattern LK bK := by
            intro t ht
            obtain ⟨z, hz, hts⟩ := hsplit_zero t ht
            have hmemK : z - z₀ ∈ K := by
              rw [LinearMap.mem_ker, map_sub]
              linarith
            refine ⟨⟨z - z₀, hmemK⟩, funext fun i => ?_⟩
            have heval : LK i ⟨z - z₀, hmemK⟩ + bK i = Linit i z + binit i := by
              simp only [LK, bK, LinearMap.comp_apply, Submodule.coe_subtype, map_sub]
              ring
            dsimp only
            rw [heval]
            exact hts i
          have hfin_K : Module.finrank ℝ K = Module.finrank ℝ V - 1 := by
            have hrn := LinearMap.finrank_range_add_finrank_ker gL
            have hrg_le : Module.finrank ℝ (LinearMap.range gL) ≤ 1 := by
              have h1 := Submodule.finrank_le (LinearMap.range gL)
              rwa [Module.finrank_self] at h1
            have hrg_pos : 0 < Module.finrank ℝ (LinearMap.range gL) := by
              refine Nat.pos_of_ne_zero fun h0 => hgL_ne ?_
              have hbot : LinearMap.range gL = ⊥ := Submodule.finrank_eq_zero.1 h0
              ext v
              have hv : gL v ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ LinearMap.mem_range_self gL v
              exact (Submodule.mem_bot ℝ).1 hv
            have hrg : Module.finrank ℝ (LinearMap.range gL) = 1 := by omega
            change Module.finrank ℝ (LinearMap.range gL) + Module.finrank ℝ K =
              Module.finrank ℝ V at hrn
            omega
          have hcard_K := ih LK bK
          rw [hfin_K] at hcard_K
          have hle := Set.ncard_le_ncard hsub_K (Set.toFinite _)
          rw [Set.ncard_coe_finset] at hle
          exact hle.trans hcard_K
      have hSfull_eq : (affineSignPattern L b).ncard = Sfull.card := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      rw [hSfull_eq]
      have hk1 : 1 ≤ Module.finrank ℝ V := Nat.pos_of_ne_zero hk
      have hpow : (2 * N + 1) ^ Module.finrank ℝ V =
          (2 * N + 1) * (2 * N + 1) ^ (Module.finrank ℝ V - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      calc Sfull.card
          ≤ Sinit.card + 2 * Ssplit.card := hsum_card
        _ ≤ (2 * N + 1) ^ Module.finrank ℝ V +
              2 * (2 * N + 1) ^ (Module.finrank ℝ V - 1) := by omega
        _ = (2 * N + 3) * (2 * N + 1) ^ (Module.finrank ℝ V - 1) := by rw [hpow]; ring
        _ ≤ (2 * N + 3) * (2 * N + 3) ^ (Module.finrank ℝ V - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (2 * (N + 1) + 1) ^ Module.finrank ℝ V := by
            rw [← pow_succ', Nat.sub_add_cancel hk1, show 2 * N + 3 = 2 * (N + 1) + 1 by omega]

/-- **Arrangement sampling for Theorem 4.4 (`main.tex:466-491`)**: for any search radius `r ≥ 0`
and finite point set `A ⊂ ℝ^d` (`A = P ∪ S_Q`), lifting `(x, r_s) ↦ (x, r_s, ‖x‖² - r_s²) ∈ ℝ^{d+2}`
linearizes all `3 |A|` polynomials `h_in^i, h_mid^i, h_out^i` (plus `r_s` and `r_s + r`), yielding
a finite candidate set `𝒞` of ring separators with `𝒞.card ≤ (6 * A.card + 5) ^ (d + 2)` that
realizes every combinatorial partition of `A` induced by any separator `ϱ` with
`0 ≤ ϱ.midRadius r`. -/
theorem exists_ringArrangement_sampleSet {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (A : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ 𝒞 : Finset (RingSeparator (EuclideanSpace ℝ (Fin d))),
      𝒞.card ≤ (6 * A.card + 5) ^ (d + 2) ∧
      (∀ ϱ ∈ 𝒞, 0 ≤ ϱ.midRadius r) ∧
      ∀ ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)), 0 ≤ ϱ.midRadius r →
        ∃ ϱ' ∈ 𝒞,
          (∀ x ∈ A, x ∈ ϱ'.innerSet r ↔ x ∈ ϱ.innerSet r) ∧
          (∀ x ∈ A, x ∈ ϱ'.outerSet r ↔ x ∈ ϱ.outerSet r) ∧
          (∀ x ∈ A, x ∈ ϱ'.ringSet r ↔ x ∈ ϱ.ringSet r) ∧
          (∀ x ∈ A, dist x ϱ'.center ≤ ϱ'.innerRadius ↔ dist x ϱ.center ≤ ϱ.innerRadius) ∧
          (∀ x ∈ A, ϱ'.outerRadius r ≤ dist x ϱ'.center ↔ ϱ.outerRadius r ≤ dist x ϱ.center) := by
  classical
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let lift : RingSeparator (EuclideanSpace ℝ (Fin d)) →
      ((EuclideanSpace ℝ (Fin d)) × ℝ) × ℝ :=
    fun ϱ => ((ϱ.center, ϱ.innerRadius), ‖ϱ.center‖ ^ 2 - ϱ.innerRadius ^ 2)
  let mkLin (p : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
      (((EuclideanSpace ℝ (Fin d)) × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v =>
        (∑ j : Fin d, (-2 * p j) * v.1.1 j) - 2 * c * v.1.2 + v.2
      map_add' := fun u v => by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun t v => by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ j : Fin d, (-2 * p j) * (t * v.1.1 j) =
            t * ∑ j : Fin d, (-2 * p j) * v.1.1 j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]; ring }
  have hmkLin_eval : ∀ (p : EuclideanSpace ℝ (Fin d)) (c : ℝ)
      (ϱ : RingSeparator (EuclideanSpace ℝ (Fin d))),
      mkLin p c (lift ϱ) + (‖p‖ ^ 2 - c ^ 2) =
        dist p ϱ.center ^ 2 - (ϱ.innerRadius + c) ^ 2 := by
    intro p c ϱ
    simp only [mkLin, lift, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : ∑ j : Fin d, 2 * p j * ϱ.center j =
        -(∑ j : Fin d, (-2 * p j) * ϱ.center j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  let N : ℕ := 3 * A.card + 2
  let projRad : (((EuclideanSpace ℝ (Fin d)) × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp (LinearMap.fst ℝ _ ℝ)
  let L : Fin N → (((EuclideanSpace ℝ (Fin d)) × ℝ) × ℝ) →ₗ[ℝ] ℝ := fun idx =>
    if h1 : idx.val < A.card then mkLin (eA ⟨idx.val, h1⟩).1 0
    else if h2 : idx.val < 2 * A.card then mkLin (eA ⟨idx.val - A.card, by omega⟩).1 r
    else if h3 : idx.val < 3 * A.card then mkLin (eA ⟨idx.val - 2 * A.card, by omega⟩).1 (2 * r)
    else projRad
  let b : Fin N → ℝ := fun idx =>
    if h1 : idx.val < A.card then ‖(eA ⟨idx.val, h1⟩).1‖ ^ 2 - 0 ^ 2
    else if h2 : idx.val < 2 * A.card then ‖(eA ⟨idx.val - A.card, by omega⟩).1‖ ^ 2 - r ^ 2
    else if h3 : idx.val < 3 * A.card then
      ‖(eA ⟨idx.val - 2 * A.card, by omega⟩).1‖ ^ 2 - (2 * r) ^ 2
    else if idx.val = 3 * A.card then 0
    else r
  let sig : RingSeparator (EuclideanSpace ℝ (Fin d)) → (Fin N → SignType) :=
    fun ϱ idx => SignType.sign (L idx (lift ϱ) + b idx)
  let Rset : Set (Fin N → SignType) := sig '' {ϱ | 0 ≤ ϱ.midRadius r}
  have hRsub : Rset ⊆ affineSignPattern L b := by
    rintro s ⟨ϱ, _, rfl⟩
    exact ⟨lift ϱ, rfl⟩
  let Rfin : Finset (Fin N → SignType) := (Set.toFinite Rset).toFinset
  have hchoose : ∀ s ∈ Rfin, ∃ ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)),
      0 ≤ ϱ.midRadius r ∧ sig ϱ = s := fun s hs => (Set.Finite.mem_toFinset _).1 hs
  let rep : (Fin N → SignType) → RingSeparator (EuclideanSpace ℝ (Fin d)) := fun s =>
    if hs : s ∈ Rfin then Classical.choose (hchoose s hs) else ⟨0, 0⟩
  let 𝒞 : Finset (RingSeparator (EuclideanSpace ℝ (Fin d))) := Rfin.image rep
  have hrank : Module.finrank ℝ (((EuclideanSpace ℝ (Fin d)) × ℝ) × ℝ) = d + 2 := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · calc 𝒞.card ≤ Rfin.card := Finset.card_image_le
      _ = Rset.ncard := by rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      _ ≤ (affineSignPattern L b).ncard := Set.ncard_le_ncard hRsub (Set.toFinite _)
      _ ≤ (2 * N + 1) ^ Module.finrank ℝ (((EuclideanSpace ℝ (Fin d)) × ℝ) × ℝ) :=
          ncard_affineSignPattern_le N L b
      _ = (6 * A.card + 5) ^ (d + 2) := by rw [hrank]; simp [N]; ring_nf
  · intro ϱ hϱ
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hϱ
    simp only [rep, hs, ↓reduceDIte]
    exact (Classical.choose_spec (hchoose s hs)).1
  · intro ϱ hϱmid
    have hs_mem : sig ϱ ∈ Rfin := (Set.Finite.mem_toFinset _).2 ⟨ϱ, hϱmid, rfl⟩
    refine ⟨rep (sig ϱ), Finset.mem_image_of_mem rep hs_mem, ?_⟩
    set ϱ' := rep (sig ϱ)
    have hϱ'mid : 0 ≤ ϱ'.midRadius r := by
      simp only [ϱ', rep, hs_mem, ↓reduceDIte]
      exact (Classical.choose_spec (hchoose (sig ϱ) hs_mem)).1
    have hsig_eq : sig ϱ' = sig ϱ := by
      simp only [ϱ', rep, hs_mem, ↓reduceDIte]
      exact (Classical.choose_spec (hchoose (sig ϱ) hs_mem)).2
    have hsq_le_iff : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a ≤ b ↔ a ^ 2 ≤ b ^ 2) := fun ha hb =>
      ⟨fun h => sq_le_sq' (by linarith) h, fun h => le_of_sq_le_sq h hb⟩
    have hsq_lt_iff : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a < b ↔ a ^ 2 < b ^ 2) := fun ha hb =>
      ⟨fun h => sq_lt_sq' (by linarith) h, fun h => by nlinarith⟩
    have hrad_sign : SignType.sign ϱ'.innerRadius = SignType.sign ϱ.innerRadius := by
      have h := congrFun hsig_eq ⟨3 * A.card, by omega⟩
      have h1 : ¬ (3 * A.card < A.card) := by omega
      have h2 : ¬ (3 * A.card < 2 * A.card) := by omega
      have h3 : ¬ (3 * A.card < 3 * A.card) := by omega
      simp only [sig, L, b, projRad, lift, h1, h2, h3, ↓reduceDIte, ↓reduceIte,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, add_zero] at h
      exact h
    have hin_eq : ∀ x ∈ A,
        SignType.sign (dist x ϱ'.center ^ 2 - ϱ'.innerRadius ^ 2) =
          SignType.sign (dist x ϱ.center ^ 2 - ϱ.innerRadius ^ 2) := by
      intro x hx
      let k : Fin A.card := eA.symm ⟨x, hx⟩
      have hk_lt : k.val < A.card := k.isLt
      have hk_eq : (eA ⟨k.val, hk_lt⟩).1 = x := by
        have : eA k = ⟨x, hx⟩ := eA.apply_symm_apply ⟨x, hx⟩
        exact congrArg Subtype.val this
      have h := congrFun hsig_eq ⟨k.val, by omega⟩
      simp only [sig, L, b, hk_lt, ↓reduceDIte, hk_eq, hmkLin_eval, add_zero] at h
      exact h
    have hmid_eq : ∀ x ∈ A,
        SignType.sign (dist x ϱ'.center ^ 2 - (ϱ'.midRadius r) ^ 2) =
          SignType.sign (dist x ϱ.center ^ 2 - (ϱ.midRadius r) ^ 2) := by
      intro x hx
      let k : Fin A.card := eA.symm ⟨x, hx⟩
      have hk1 : ¬ (A.card + k.val < A.card) := by omega
      have hk2 : A.card + k.val < 2 * A.card := by omega
      have hk_eq : (eA ⟨A.card + k.val - A.card, by omega⟩).1 = x := by
        have hfin : (⟨A.card + k.val - A.card, by omega⟩ : Fin A.card) = k :=
          Fin.ext (show A.card + k.val - A.card = k.val by omega)
        rw [hfin]
        exact congrArg Subtype.val (eA.apply_symm_apply ⟨x, hx⟩)
      have h := congrFun hsig_eq ⟨A.card + k.val, by omega⟩
      simp only [sig, L, b, hk1, hk2, ↓reduceDIte, hk_eq, hmkLin_eval,
        ← RingSeparator.midRadius_eq] at h
      exact h
    have hout_eq : ∀ x ∈ A,
        SignType.sign (dist x ϱ'.center ^ 2 - (ϱ'.outerRadius r) ^ 2) =
          SignType.sign (dist x ϱ.center ^ 2 - (ϱ.outerRadius r) ^ 2) := by
      intro x hx
      let k : Fin A.card := eA.symm ⟨x, hx⟩
      have hk1 : ¬ (2 * A.card + k.val < A.card) := by omega
      have hk2 : ¬ (2 * A.card + k.val < 2 * A.card) := by omega
      have hk3 : 2 * A.card + k.val < 3 * A.card := by omega
      have hk_eq : (eA ⟨2 * A.card + k.val - 2 * A.card, by omega⟩).1 = x := by
        have hfin : (⟨2 * A.card + k.val - 2 * A.card, by omega⟩ : Fin A.card) = k :=
          Fin.ext (show 2 * A.card + k.val - 2 * A.card = k.val by omega)
        rw [hfin]
        exact congrArg Subtype.val (eA.apply_symm_apply ⟨x, hx⟩)
      have h := congrFun hsig_eq ⟨2 * A.card + k.val, by omega⟩
      simp only [sig, L, b, hk1, hk2, hk3, ↓reduceDIte, hk_eq, hmkLin_eval,
        ← RingSeparator.outerRadius_eq] at h
      exact h
    have hout_nn : 0 ≤ ϱ.outerRadius r := by
      rw [RingSeparator.outerRadius_eq]; rw [RingSeparator.midRadius_eq] at hϱmid; linarith
    have hout'_nn : 0 ≤ ϱ'.outerRadius r := by
      rw [RingSeparator.outerRadius_eq]; rw [RingSeparator.midRadius_eq] at hϱ'mid; linarith
    have hge_in_iff : ∀ x ∈ A,
        (ϱ'.innerRadius ≤ dist x ϱ'.center ↔ ϱ.innerRadius ≤ dist x ϱ.center) := by
      intro x hx
      by_cases h0 : 0 ≤ ϱ.innerRadius
      · have h0' : 0 ≤ ϱ'.innerRadius := (sign_eq_iff_ge hrad_sign).2 h0
        rw [hsq_le_iff h0' dist_nonneg, hsq_le_iff h0 dist_nonneg]
        have h := sign_eq_iff_ge (hin_eq x hx)
        rwa [sub_nonneg, sub_nonneg] at h
      · have hlt : ϱ.innerRadius < 0 := not_le.1 h0
        have hlt' : ϱ'.innerRadius < 0 := (sign_eq_iff_lt hrad_sign).2 hlt
        exact iff_of_true (hlt'.le.trans dist_nonneg) (hlt.le.trans dist_nonneg)
    have hle_in_iff : ∀ x ∈ A,
        (dist x ϱ'.center ≤ ϱ'.innerRadius ↔ dist x ϱ.center ≤ ϱ.innerRadius) := by
      intro x hx
      by_cases h0 : 0 ≤ ϱ.innerRadius
      · have h0' : 0 ≤ ϱ'.innerRadius := (sign_eq_iff_ge hrad_sign).2 h0
        rw [hsq_le_iff dist_nonneg h0', hsq_le_iff dist_nonneg h0]
        have h := sign_eq_iff_le (hin_eq x hx)
        rwa [sub_nonpos, sub_nonpos] at h
      · have hlt : ϱ.innerRadius < 0 := not_le.1 h0
        have hlt' : ϱ'.innerRadius < 0 := (sign_eq_iff_lt hrad_sign).2 hlt
        exact iff_of_false (not_le.2 (hlt'.trans_le dist_nonneg))
          (not_le.2 (hlt.trans_le dist_nonneg))
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hle_in_iff, fun x hx => ?_⟩
    · rw [RingSeparator.mem_innerSet, RingSeparator.mem_innerSet,
        hsq_lt_iff dist_nonneg hϱ'mid, hsq_lt_iff dist_nonneg hϱmid]
      have h := sign_eq_iff_lt (hmid_eq x hx)
      rwa [sub_neg, sub_neg] at h
    · rw [RingSeparator.mem_outerSet, RingSeparator.mem_outerSet,
        hsq_le_iff hϱ'mid dist_nonneg, hsq_le_iff hϱmid dist_nonneg]
      have h := sign_eq_iff_ge (hmid_eq x hx)
      rwa [sub_nonneg, sub_nonneg] at h
    · rw [RingSeparator.mem_ringSet, RingSeparator.mem_ringSet]
      refine and_congr (hge_in_iff x hx) ?_
      rw [hsq_le_iff dist_nonneg hout'_nn, hsq_le_iff dist_nonneg hout_nn]
      have h := sign_eq_iff_le (hout_eq x hx)
      rwa [sub_nonpos, sub_nonpos] at h
    · rw [hsq_le_iff hout'_nn dist_nonneg, hsq_le_iff hout_nn dist_nonneg]
      have h := sign_eq_iff_ge (hout_eq x hx)
      rwa [sub_nonneg, sub_nonneg] at h

end Papers.arxiv_2502_13653
