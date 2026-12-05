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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Basic
public import Papers.arxiv_2502_13653.Defs
public import Papers.arxiv_2502_13653.RingArrangement

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Section 4 (Part 2): Balanced Sparse Ring Separators (Lemma 4.2 & Theorem 4.4)

This module formalizes Lemma 4.2 and Theorem 4.4 of *A Query-Driven Approach to Space-Efficient
Range Searching* (`arXiv:2502.13653`):

- **Lemma 4.2 (`\label{lemma:separatorexistence}`, `main.tex:418-438`)**:
  - `separatorExistence` & `separatorExistence_pdf`: existence of a balanced ring separator with
    `0 ≤ ϱ.midRadius r` and ring mass `≤ 2 * α ^ (1 / (8 * d))`.
  - `separatorExistence_outer_of_separated`: literal outer-ring balance under point separation.
  - `separatorExistence_literal_counterexample`: refutation of literal outer-ring balance without
    point separation when `P ⊂ B(0, r)`.
- **Theorem 4.4 (`\label{theorem:computingringseparator}`, `main.tex:475-491`)**:
  - `IsBalancedSeparator`, `findRingSeparatorFromCand`, `findRingSeparator`,
    `findRingSeparator_spec`, `computingRingSeparator`, `computingRingSeparator_pdf`.

## Main results

- `Papers.arxiv_2502_13653.separatorExistence`
- `Papers.arxiv_2502_13653.separatorExistence_pdf`
- `Papers.arxiv_2502_13653.separatorExistence_outer_of_separated`
- `Papers.arxiv_2502_13653.separatorExistence_literal_counterexample`
- `Papers.arxiv_2502_13653.computingRingSeparator`
- `Papers.arxiv_2502_13653.computingRingSeparator_pdf`
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Papers.arxiv_2502_13653

public section

/-! ### Lemma 4.2: Existence of Balanced Sparse Ring Separators (`main.tex:418-438`) -/

/-- For any finite pointset `P ⊂ ℝ^d` with `|P| ≥ 2`, there exist a center `p₀` and radius
`R₁ > 0` such that `closedBall p₀ R₁` contains at least `|P| / (c + 1)` points of `P`, while the
complement of `closedBall p₀ ((3 / 2) * R₁)` also contains at least `|P| / (c + 1)` points of `P`
(where `c = doublingConst (EuclideanSpace ℝ (Fin d))`). Moreover, if every closed ball of radius
`R₀ ≥ 0` contains strictly fewer than `|P| / (c + 1)` points, then `R₀ ≤ R₁`. -/
private lemma exists_balanced_pair {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : 2 ≤ P.card) :
    ∃ p₀ : EuclideanSpace ℝ (Fin d), ∃ R₁ : ℝ, 0 < R₁ ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        ((P.filter fun x => dist x p₀ ≤ R₁).card : ℝ) ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        ((P.filter fun x => (3 / 2 : ℝ) * R₁ < dist x p₀).card : ℝ) ∧
      (∀ R₀ : ℝ,
        (∀ p : EuclideanSpace ℝ (Fin d),
          ((P.filter fun x => dist x p ≤ R₀).card : ℝ) <
            (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1)) →
        R₀ ≤ R₁) := by
  classical
  set c : ℕ := doublingConst (EuclideanSpace ℝ (Fin d))
  have hc1 : 1 ≤ c := euclidean_doublingConst_pos d
  have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  set n : ℕ := P.card
  set thresh : ℝ := (n : ℝ) / ((c : ℝ) + 1)
  have hthresh_pos : 0 < thresh := div_pos (Nat.cast_pos.2 (by omega)) hc1_pos
  set k : ℕ := ⌈thresh⌉₊
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hthresh_pos).ne'
  have hk_ge : thresh ≤ (k : ℝ) := Nat.le_ceil thresh
  have hk_lt : (k : ℝ) < thresh + 1 := Nat.ceil_lt_add_one hthresh_pos.le
  have hk_le_n : k ≤ n := by
    have h1 : thresh ≤ (n : ℝ) / 2 := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) two_pos ?_
      have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
      linarith
    have h2 : thresh ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact Nat.ceil_le.2 h2
  have hPne : P.Nonempty := Finset.card_pos.1 (by omega)
  by_cases hk1 : k = 1
  · have hthresh_le1 : thresh ≤ 1 := by simpa [hk1] using hk_ge
    obtain ⟨p₀, hp₀⟩ := hPne
    have herase_ne : (P.erase p₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := Finset.card_erase_of_mem hp₀
      rw [hemp, Finset.card_empty] at hcard
      omega
    let dmin : ℝ := (P.erase p₀).inf' herase_ne (fun x => dist x p₀)
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      exact dist_pos.2 (Finset.ne_of_mem_erase hx)
    refine ⟨p₀, dmin / 2, by linarith, ?_, ?_, ?_⟩
    · have hmem : p₀ ∈ P.filter (fun x => dist x p₀ ≤ dmin / 2) := by
        simp only [Finset.mem_filter, hp₀, dist_self, true_and]
        linarith
      have h1 : (1 : ℝ) ≤ ((P.filter fun x => dist x p₀ ≤ dmin / 2).card : ℝ) := by
        exact_mod_cast Finset.one_le_card.2 ⟨p₀, hmem⟩
      linarith
    · have hsub : P.erase p₀ ⊆ P.filter (fun x => (3 / 2 : ℝ) * (dmin / 2) < dist x p₀) := by
        intro x hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_of_mem_erase hx, ?_⟩
        have hle : dmin ≤ dist x p₀ := Finset.inf'_le (fun y => dist y p₀) hx
        linarith
      have hcard_ge : 1 ≤ (P.filter fun x => (3 / 2 : ℝ) * (dmin / 2) < dist x p₀).card := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hp₀] at this
        omega
      have h1 : (1 : ℝ) ≤
          ((P.filter fun x => (3 / 2 : ℝ) * (dmin / 2) < dist x p₀).card : ℝ) := by
        exact_mod_cast hcard_ge
      linarith
    · intro R₀ hR₀
      by_cases h0 : 0 ≤ R₀
      · exfalso
        have hmem : p₀ ∈ P.filter (fun x => dist x p₀ ≤ R₀) := by simp [hp₀, h0]
        have h1 : (1 : ℝ) ≤ ((P.filter fun x => dist x p₀ ≤ R₀).card : ℝ) := by
          exact_mod_cast Finset.one_le_card.2 ⟨p₀, hmem⟩
        have hlt := hR₀ p₀
        linarith
      · linarith
  · have hk2 : 2 ≤ k := by omega
    let Srad : Set ℝ :=
      {R : ℝ | 0 ≤ R ∧ ∃ p : EuclideanSpace ℝ (Fin d), k ≤ (P.filter fun x => dist x p ≤ R).card}
    have hSrad_ne : Srad.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hPne
      let Rbig : ℝ := P.sup' ⟨p₀, hp₀⟩ (fun x => dist x p₀)
      have hRbig_nn : 0 ≤ Rbig := le_trans dist_nonneg (Finset.le_sup' (fun x => dist x p₀) hp₀)
      refine ⟨Rbig, hRbig_nn, p₀, ?_⟩
      have heq : P.filter (fun x => dist x p₀ ≤ Rbig) = P := by
        ext x
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hx
        exact Finset.le_sup' (fun y => dist y p₀) hx
      rw [heq]
      exact hk_le_n
    let Pairs : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      (P ×ˢ P).filter fun ab => ab.1 ≠ ab.2
    have hPairs_ne : Pairs.Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < P.card)
      exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩⟩
    let δmin : ℝ := Pairs.inf' hPairs_ne (fun ab => dist ab.1 ab.2)
    have hδmin_pos : 0 < δmin := by
      rw [Finset.lt_inf'_iff]
      intro ab hab
      exact dist_pos.2 (Finset.mem_filter.1 hab).2
    have hSrad_lb : ∀ R ∈ Srad, δmin / 2 ≤ R := by
      rintro R ⟨_, p, hp⟩
      have hgt1 : 1 < (P.filter fun x => dist x p ≤ R).card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hgt1
      obtain ⟨haP, haR⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbP, hbR⟩ := Finset.mem_filter.1 hb
      have hab_mem : (a, b) ∈ Pairs :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨haP, hbP⟩, hab⟩
      have hle : δmin ≤ dist a b := Finset.inf'_le (fun uv => dist uv.1 uv.2) hab_mem
      have htri : dist a b ≤ dist a p + dist b p := by
        simpa [dist_comm p b] using dist_triangle a p b
      linarith
    have hSrad_bdd : BddBelow Srad := ⟨δmin / 2, fun R hR => hSrad_lb R hR⟩
    let Rstar : ℝ := sInf Srad
    have hRstar_ge : δmin / 2 ≤ Rstar := le_csInf hSrad_ne fun R hR => hSrad_lb R hR
    have hRstar_pos : 0 < Rstar := by linarith
    obtain ⟨R₁, hR₁_mem, hR₁_lt⟩ := exists_lt_of_csInf_lt hSrad_ne (show Rstar < (4 / 3) * Rstar by
      linarith)
    have hR₁_ge_star : Rstar ≤ R₁ := csInf_le hSrad_bdd hR₁_mem
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hRstar_pos hR₁_ge_star
    obtain ⟨_, p₀, hp₀_card⟩ := hR₁_mem
    let ρ : ℝ := (3 / 4 : ℝ) * R₁
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt_star : ρ < Rstar := by dsimp only [ρ]; linarith
    have hball_lt_k : ∀ q : EuclideanSpace ℝ (Fin d),
        (P.filter fun x => dist x q ≤ ρ).card ≤ k - 1 := by
      intro q
      by_contra hnot
      have hge : k ≤ (P.filter fun x => dist x q ≤ ρ).card := by omega
      have hmem : ρ ∈ Srad := ⟨hρ_pos.le, q, hge⟩
      have := csInf_le hSrad_bdd hmem
      linarith
    have hb : HasDoublingBound (EuclideanSpace ℝ (Fin d)) c :=
      hasDoublingBound_doublingConst ⟨5 ^ d, euclidean_hasDoublingBound d⟩
    obtain ⟨centers, hcenters_card, hcov⟩ :=
      (hasDoublingBound_iff.1 hb) p₀ (2 * ρ) (by positivity)
    have hρ_half : (2 * ρ) / 2 = ρ := by ring
    have h2ρ_eq : 2 * ρ = (3 / 2 : ℝ) * R₁ := by dsimp only [ρ]; ring
    rw [hρ_half, h2ρ_eq] at hcov
    have hsub_union : P.filter (fun x => dist x p₀ ≤ (3 / 2 : ℝ) * R₁) ⊆
        centers.biUnion fun q => P.filter fun x => dist x q ≤ ρ := by
      intro x hx
      obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
      have hxm : x ∈ ⋃ q ∈ centers, closedBall q ρ := hcov hxd
      rw [Set.mem_iUnion₂] at hxm
      obtain ⟨q, hq, hxq⟩ := hxm
      exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨hxP, hxq⟩⟩
    have hcard_in_32 : (P.filter fun x => dist x p₀ ≤ (3 / 2 : ℝ) * R₁).card ≤ c * (k - 1) := by
      calc (P.filter fun x => dist x p₀ ≤ (3 / 2 : ℝ) * R₁).card
          ≤ (centers.biUnion fun q => P.filter fun x => dist x q ≤ ρ).card :=
            Finset.card_le_card hsub_union
        _ ≤ ∑ q ∈ centers, (P.filter fun x => dist x q ≤ ρ).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ centers, (k - 1) := Finset.sum_le_sum fun q _ => hball_lt_k q
        _ = centers.card * (k - 1) := by simp
        _ ≤ c * (k - 1) := Nat.mul_le_mul_right _ hcenters_card
    have hsum_split : (P.filter fun x => dist x p₀ ≤ (3 / 2 : ℝ) * R₁).card +
        (P.filter fun x => (3 / 2 : ℝ) * R₁ < dist x p₀).card = n := by
      have h := Finset.card_filter_add_card_filter_not
        (s := P) (p := fun x => dist x p₀ ≤ (3 / 2 : ℝ) * R₁)
      simpa only [not_le] using h
    refine ⟨p₀, R₁, hR₁_pos, ?_, ?_, ?_⟩
    · have hkR : (k : ℝ) ≤ ((P.filter fun x => dist x p₀ ≤ R₁).card : ℝ) := by
        exact_mod_cast hp₀_card
      linarith
    · have hle_real : ((P.filter fun x => dist x p₀ ≤ (3 / 2 : ℝ) * R₁).card : ℝ) ≤
          (c : ℝ) * ((k : ℝ) - 1) := by
        have h1 : ((P.filter fun x => dist x p₀ ≤ (3 / 2 : ℝ) * R₁).card : ℝ) ≤
            ((c * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hcard_in_32
        rw [Nat.cast_mul, Nat.cast_sub hk_pos, Nat.cast_one] at h1
        exact h1
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hck : (c : ℝ) * ((k : ℝ) - 1) ≤ (c : ℝ) * thresh :=
        mul_le_mul_of_nonneg_left (by linarith) hc_nn
      have hsumR : ((P.filter fun x => dist x p₀ ≤ (3 / 2 : ℝ) * R₁).card : ℝ) +
          ((P.filter fun x => (3 / 2 : ℝ) * R₁ < dist x p₀).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum_split
      have hrem : (n : ℝ) - (c : ℝ) * thresh = thresh := by
        dsimp only [thresh]
        field_simp [hc1_pos.ne']
        ring
      linarith
    · intro R₀ hR₀
      by_contra hlt
      push Not at hlt
      have hlt_ball : ((P.filter fun x => dist x p₀ ≤ R₁).card : ℝ) ≤
          ((P.filter fun x => dist x p₀ ≤ R₀).card : ℝ) := by
        exact_mod_cast Finset.card_le_card fun x hx => by
          obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxP, hxd.trans hlt.le⟩
      have hkR : (k : ℝ) ≤ ((P.filter fun x => dist x p₀ ≤ R₁).card : ℝ) := by
        exact_mod_cast hp₀_card
      have := hR₀ p₀
      linarith

/-- Covering bound for an `(α, r)`-sparse probability measure on a closed Euclidean ball of radius
`R ≥ 0`. -/
private lemma sparse_measure_closedBall_le {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {α r R : ℝ} (hμ : IsSparseMeasure μ α r) (hr : 0 < r) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (p : EuclideanSpace ℝ (Fin d)) :
    (μ (closedBall p R)).toReal ≤ (1 + 2 * R / r) ^ d * α := by
  have : IsProbabilityMeasure μ := (isSparseMeasure_iff.1 hμ).1
  let RNN : NNReal := ⟨R, hR⟩
  let rNN : NNReal := ⟨r, hr.le⟩
  have hrNN : rNN ≠ 0 := by
    intro h
    have : (rNN : ℝ) = 0 := congrArg NNReal.toReal h
    change r = 0 at this
    linarith
  obtain ⟨N, _, hcov, hcard⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (E := EuclideanSpace ℝ (Fin d))
      (x := p) (r := RNN) hrNN (Set.Subset.refl (closedBall p (RNN : ℝ)))
  rw [finrank_euclideanSpace_fin] at hcard
  have hsub : closedBall p R ⊆ ⋃ y ∈ N, closedBall y r :=
    Metric.isCover_iff_subset_iUnion_closedBall.1 hcov
  have hle_enn : μ (closedBall p R) ≤ (N.card : ℝ≥0∞) * ENNReal.ofReal α := by
    calc μ (closedBall p R)
        ≤ μ (⋃ y ∈ N, closedBall y r) := measure_mono hsub
      _ ≤ ∑ y ∈ N, μ (closedBall y r) := measure_biUnion_finset_le N _
      _ ≤ ∑ _y ∈ N, ENNReal.ofReal α := Finset.sum_le_sum fun y _ => (isSparseMeasure_iff.1 hμ).2 y
      _ = (N.card : ℝ≥0∞) * ENNReal.ofReal α := by simp
  have hle_real : (μ (closedBall p R)).toReal ≤ (N.card : ℝ) * α := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N.card) ENNReal.ofReal_ne_top) hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hα] at h1
  exact hle_real.trans (mul_le_mul_of_nonneg_right hcard hα)

/-- The ring set of a ring separator is measurable. -/
lemma RingSeparator.measurableSet_ringSet {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (ϱ : RingSeparator M) (r : ℝ) :
    MeasurableSet (ϱ.ringSet r) := by
  have heq : ϱ.ringSet r =
      (fun x : M => dist x ϱ.center) ⁻¹' Set.Icc ϱ.innerRadius (ϱ.outerRadius r) := by
    ext x
    simp [Set.mem_Icc]
  rw [heq]
  exact (continuous_id.dist continuous_const).measurable measurableSet_Icc

/-- **Lemma 4.2 (`\label{lemma:separatorexistence}`, `main.tex:418-438`)**: for any `(α, r)`-sparse
Borel probability measure `μ` on `ℝ^d` (`d ≥ 1`, `r > 0`, `0 < α ≤ 1`) and any finite pointset
`P ⊂ ℝ^d` (`|P| ≥ 2`), there exists a ring separator `ϱ` with `0 ≤ ϱ.midRadius r` such that:
1. `(P ∩ ϱ.innerSet r)` and `(P ∩ ϱ.outerSet r)` each have size at least `|P| / (c + 1)`, where
   `c = doublingConst (EuclideanSpace ℝ (Fin d))`, and
2. `(μ (ϱ.ringSet r)).toReal ≤ 2 * α ^ (1 / (8 * d))`. -/
theorem separatorExistence {d : ℕ} (hd : 1 ≤ d) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {α r : ℝ} (hμ : IsSparseMeasure μ α r) (hr : 0 < r) (hα0 : 0 < α)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : 2 ≤ P.card) :
    ∃ ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)),
      0 ≤ ϱ.midRadius r ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        ((P.filter fun x => dist x ϱ.center < ϱ.midRadius r).card : ℝ) ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        ((P.filter fun x => ϱ.midRadius r ≤ dist x ϱ.center).card : ℝ) ∧
      (μ (ϱ.ringSet r)).toReal ≤ 2 * α ^ ((1 : ℝ) / (8 * (d : ℝ))) := by
  classical
  have : IsProbabilityMeasure μ := (isSparseMeasure_iff.1 hμ).1
  obtain ⟨p₀, R₁, hR₁_pos, hin_bal, hout_bal, _⟩ := exists_balanced_pair P hP
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have h8d_pos : (0 : ℝ) < 8 * (d : ℝ) := by positivity
  set u : ℝ := α ^ ((1 : ℝ) / (8 * (d : ℝ)))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hα0 _
  have hu_pow8d : u ^ (8 * d) = α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
    have hmul : (1 : ℝ) / (8 * (d : ℝ)) * ((8 * d : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hd_pos.ne']
    rw [hmul, Real.rpow_one]
  by_cases hu_ge : (1 / 2 : ℝ) ≤ u
  · -- Case A: `u ≥ 1 / 2`, so `2 * u ≥ 1 ≥ μ(ringSet)`.
    let ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)) := ⟨p₀, (5 / 4 : ℝ) * R₁ - r⟩
    have hmid : ϱ.midRadius r = (5 / 4 : ℝ) * R₁ := by
      rw [RingSeparator.midRadius_eq]; ring
    refine ⟨ϱ, by rw [hmid]; linarith, ?_, ?_, ?_⟩
    · refine hin_bal.trans ?_
      exact_mod_cast Finset.card_le_card fun x hx => by
        obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hxP, by rw [hmid]; linarith⟩
    · refine hout_bal.trans ?_
      exact_mod_cast Finset.card_le_card fun x hx => by
        obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hxP, by rw [hmid]; linarith⟩
    · have hprob1 : (μ (ϱ.ringSet r)).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
      linarith
  · push Not at hu_ge
    have hu4_pos : 0 < u ^ 4 := by positivity
    have hu4_lt : u ^ 4 < (1 / 16 : ℝ) := by
      have : u ^ 4 < (1 / 2 : ℝ) ^ 4 := pow_lt_pow_left₀ hu_ge hu_pos.le (by norm_num)
      linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
    by_cases hR₁_le : R₁ ≤ r * (u ^ 4)⁻¹
    · -- Case B: `R₁ ≤ r * u⁻⁴`, cover `closedBall p₀ ((5 / 4) * R₁ + r)` by balls of radius `r`.
      let ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)) := ⟨p₀, (5 / 4 : ℝ) * R₁ - r⟩
      have hmid : ϱ.midRadius r = (5 / 4 : ℝ) * R₁ := by
        rw [RingSeparator.midRadius_eq]; ring
      have hout : ϱ.outerRadius r = (5 / 4 : ℝ) * R₁ + r := by
        rw [RingSeparator.outerRadius_eq]; ring
      refine ⟨ϱ, by rw [hmid]; linarith, ?_, ?_, ?_⟩
      · refine hin_bal.trans ?_
        exact_mod_cast Finset.card_le_card fun x hx => by
          obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxP, by rw [hmid]; linarith⟩
      · refine hout_bal.trans ?_
        exact_mod_cast Finset.card_le_card fun x hx => by
          obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxP, by rw [hmid]; linarith⟩
      · have hring_sub : ϱ.ringSet r ⊆ closedBall p₀ ((5 / 4 : ℝ) * R₁ + r) := by
          intro x hx
          rw [RingSeparator.mem_ringSet, hout] at hx
          exact hx.2
        have hμ_le : (μ (ϱ.ringSet r)).toReal ≤
            (μ (closedBall p₀ ((5 / 4 : ℝ) * R₁ + r))).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hring_sub)
        have hcov := sparse_measure_closedBall_le (R := (5 / 4 : ℝ) * R₁ + r)
          hμ hr hα0.le (by linarith) p₀
        have hinv_gt16 : (16 : ℝ) < (u ^ 4)⁻¹ := by
          rw [lt_inv_comm₀ (by positivity) hu4_pos]
          linarith
        have hratio_le : 1 + 2 * ((5 / 4 : ℝ) * R₁ + r) / r ≤ 3 * (u ^ 4)⁻¹ := by
          have hdiv : R₁ / r ≤ (u ^ 4)⁻¹ := (div_le_iff₀ hr).2 (by linarith)
          have hsimp : 1 + 2 * ((5 / 4 : ℝ) * R₁ + r) / r = 3 + (5 / 2 : ℝ) * (R₁ / r) := by
            field_simp [hr.ne']; ring
          rw [hsimp]
          linarith
        have hpow_le : (1 + 2 * ((5 / 4 : ℝ) * R₁ + r) / r) ^ d ≤ (3 * (u ^ 4)⁻¹) ^ d :=
          pow_le_pow_left₀ (by positivity) hratio_le d
        have hprod_eq : (3 * (u ^ 4)⁻¹) ^ d * α = 3 ^ d * u ^ (4 * d) := by
          rw [mul_pow, inv_pow, ← pow_mul, ← hu_pow8d]
          have h8 : u ^ (8 * d) = u ^ (4 * d) * u ^ (4 * d) := by
            rw [← pow_add]; congr 1; omega
          rw [h8]
          have hne : u ^ (4 * d) ≠ 0 := pow_ne_zero _ hu_pos.ne'
          field_simp [hne]
        have hu_4d : u ^ (4 * d) ≤ (1 / 8 : ℝ) ^ d * u := by
          have hsplit : u ^ (4 * d) = u ^ (4 * d - 1) * u := by
            conv_lhs => rw [show 4 * d = (4 * d - 1) + 1 by omega, pow_succ]
          rw [hsplit]
          refine mul_le_mul_of_nonneg_right ?_ hu_pos.le
          have h3d_le : 3 * d ≤ 4 * d - 1 := by omega
          calc u ^ (4 * d - 1)
              ≤ (1 / 2 : ℝ) ^ (4 * d - 1) := pow_le_pow_left₀ hu_pos.le hu_ge.le _
            _ ≤ (1 / 2 : ℝ) ^ (3 * d) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) h3d_le
            _ = (1 / 8 : ℝ) ^ d := by rw [pow_mul]; norm_num
        have h38_le : (3 / 8 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc (μ (ϱ.ringSet r)).toReal
            ≤ (1 + 2 * ((5 / 4 : ℝ) * R₁ + r) / r) ^ d * α := hμ_le.trans hcov
          _ ≤ (3 * (u ^ 4)⁻¹) ^ d * α := mul_le_mul_of_nonneg_right hpow_le hα0.le
          _ = 3 ^ d * u ^ (4 * d) := hprod_eq
          _ ≤ 3 ^ d * ((1 / 8 : ℝ) ^ d * u) := mul_le_mul_of_nonneg_left hu_4d (by positivity)
          _ = (3 / 8 : ℝ) ^ d * u := by
              rw [← mul_assoc, ← mul_pow]; norm_num
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right h38_le hu_pos.le
          _ ≤ 2 * u := by linarith
    · -- Case C: `R₁ > r * u⁻⁴ > 16 * r`, pack `M = ⌊R₁ / (8 * r)⌋₊` disjoint rings.
      push Not at hR₁_le
      have hinv_gt16 : (16 : ℝ) < (u ^ 4)⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hu4_pos]
        linarith
      have hR₁_gt16r : 16 * r < R₁ := by
        have : 16 * r < r * (u ^ 4)⁻¹ := by nlinarith
        linarith
      set M : ℕ := ⌊R₁ / (8 * r)⌋₊
      have hdiv_gt2 : (2 : ℝ) < R₁ / (8 * r) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have hM_ge2 : 2 ≤ M := Nat.le_floor hdiv_gt2.le
      have hM_pos : 0 < M := by omega
      have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
      have hM_le : (M : ℝ) ≤ R₁ / (8 * r) := Nat.floor_le (by positivity)
      have hM_gt : R₁ / (16 * r) < (M : ℝ) := by
        have hfl := Nat.lt_floor_add_one (R₁ / (8 * r))
        have h2 : R₁ / (16 * r) = (1 / 2 : ℝ) * (R₁ / (8 * r)) := by ring
        linarith
      let sep : Fin M → RingSeparator (EuclideanSpace ℝ (Fin d)) :=
        fun j => ⟨p₀, R₁ + 4 * (j.val : ℝ) * r⟩
      have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin M => (sep j).ringSet r) := by
        intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        rw [RingSeparator.mem_ringSet, RingSeparator.outerRadius_eq] at hxi hxj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
          dsimp only [sep] at hxi hxj
          nlinarith
        · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
          dsimp only [sep] at hxi hxj
          nlinarith
      have hsum_le1 : ∑ j : Fin M, (μ ((sep j).ringSet r)).toReal ≤ 1 := by
        have hunion : ∑ j : Fin M, μ ((sep j).ringSet r) ≤ 1 := by
          have heq := measure_iUnion (μ := μ) hdisj (fun j => (sep j).measurableSet_ringSet r)
          rw [tsum_fintype] at heq
          rw [← heq]
          exact prob_le_one
        have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hunion
        rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun j _ => measure_ne_top μ _)] at h1
        exact h1
      have hex_j : ∃ j : Fin M, (μ ((sep j).ringSet r)).toReal ≤ 1 / (M : ℝ) := by
        by_contra hnot
        push Not at hnot
        have hsum_gt : (1 : ℝ) < ∑ j : Fin M, (μ ((sep j).ringSet r)).toReal := by
          have h1 : ∑ _j : Fin M, (1 / (M : ℝ)) < ∑ j : Fin M, (μ ((sep j).ringSet r)).toReal :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩ fun j _ => hnot j
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div_cancel hM_real_pos.ne'] at h1
          exact h1
        linarith
      obtain ⟨j, hj⟩ := hex_j
      have hj_lt : (j.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
      have hmid_eq : (sep j).midRadius r = R₁ + (4 * (j.val : ℝ) + 1) * r := by
        rw [RingSeparator.midRadius_eq]; dsimp only [sep]; ring
      have hout_eq : (sep j).outerRadius r = R₁ + (4 * (j.val : ℝ) + 2) * r := by
        rw [RingSeparator.outerRadius_eq]; dsimp only [sep]; ring
      have hout_lt_32 : (sep j).outerRadius r < (3 / 2 : ℝ) * R₁ := by
        rw [hout_eq]
        have h4M : 4 * (M : ℝ) * r ≤ R₁ / 2 := by
          have := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ 4 * r)
          have hsimp : R₁ / (8 * r) * (4 * r) = R₁ / 2 := by field_simp [hr.ne']; ring
          linarith
        nlinarith
      refine ⟨sep j, by rw [hmid_eq]; positivity, ?_, ?_, ?_⟩
      · refine hin_bal.trans ?_
        exact_mod_cast Finset.card_le_card fun x hx => by
          obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
          refine Finset.mem_filter.2 ⟨hxP, ?_⟩
          rw [hmid_eq]
          have hpos : (0 : ℝ) < (4 * (j.val : ℝ) + 1) * r := by positivity
          linarith
      · refine hout_bal.trans ?_
        exact_mod_cast Finset.card_le_card fun x hx => by
          obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxP, by
            have : (sep j).midRadius r < (sep j).outerRadius r := by
              rw [hmid_eq, hout_eq]; linarith
            linarith⟩
      · have h1M_lt : 1 / (M : ℝ) < 16 * u ^ 4 := by
          have hM_gt' : (u ^ 4)⁻¹ / 16 < (M : ℝ) := by
            have h1 : (u ^ 4)⁻¹ / 16 < R₁ / (16 * r) := by
              rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by positivity)]
              linarith
            linarith
          rw [div_lt_iff₀ hM_real_pos]
          have : 1 = (16 * u ^ 4) * ((u ^ 4)⁻¹ / 16) := by
            field_simp [hu4_pos.ne']
          have h2 : (16 * u ^ 4) * ((u ^ 4)⁻¹ / 16) < (16 * u ^ 4) * (M : ℝ) :=
            mul_lt_mul_of_pos_left hM_gt' (by positivity)
          linarith
        have h16u4 : 16 * u ^ 4 ≤ 2 * u := by
          have hu3 : u ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le hu_ge.le 3
          have : u ^ 4 = u ^ 3 * u := by ring
          nlinarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
        linarith

/-- Specialization of **Lemma 4.2** (`separatorExistence`) to `(α, r)`-sparse probability density
functions `f : ℝ^d → ℝ≥0∞` (`main.tex:418-425`). -/
theorem separatorExistence_pdf {d : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {α r : ℝ} (hf : IsSparsePDF f α r) (hr : 0 < r) (hα0 : 0 < α)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : 2 ≤ P.card) :
    ∃ ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)),
      0 ≤ ϱ.midRadius r ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        ((P.filter fun x => dist x ϱ.center < ϱ.midRadius r).card : ℝ) ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        ((P.filter fun x => ϱ.midRadius r ≤ dist x ϱ.center).card : ℝ) ∧
      ((volume.withDensity f) (ϱ.ringSet r)).toReal ≤ 2 * α ^ ((1 : ℝ) / (8 * (d : ℝ))) :=
  separatorExistence hd hf.isSparseMeasure hr hα0 P hP

/-- Sharpness addendum to **Lemma 4.2**: when no closed ball of radius `4 * r` contains at least
`|P| / (c + 1)` points of `P` (a sufficient separation condition ruling out degenerate clustered
pointsets), there exists a ring separator satisfying the literal outer-ring balance condition
`|{x ∈ P | d(x, p) ≤ r_s}| ≥ n / (c + 1)` and `|{x ∈ P | d(x, p) ≥ r_s + 2r}| ≥ n / (c + 1)`
from `main.tex:422` alongside the sparsity bound `2 * α ^ (1 / (8 * d))`. -/
theorem separatorExistence_outer_of_separated {d : ℕ} (hd : 1 ≤ d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {α r : ℝ} (hμ : IsSparseMeasure μ α r)
    (hr : 0 < r) (hα0 : 0 < α) (P : Finset (EuclideanSpace ℝ (Fin d))) (hPne : P.Nonempty)
    (hsep : ∀ p : EuclideanSpace ℝ (Fin d),
      ((P.filter fun x => dist x p ≤ 4 * r).card : ℝ) <
        (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1)) :
    ∃ ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)),
      0 ≤ ϱ.innerRadius ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        ((P.filter fun x => dist x ϱ.center ≤ ϱ.innerRadius).card : ℝ) ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        ((P.filter fun x => ϱ.outerRadius r ≤ dist x ϱ.center).card : ℝ) ∧
      (μ (ϱ.ringSet r)).toReal ≤ 2 * α ^ ((1 : ℝ) / (8 * (d : ℝ))) := by
  classical
  have : IsProbabilityMeasure μ := (isSparseMeasure_iff.1 hμ).1
  have hP2 : 2 ≤ P.card := by
    obtain ⟨p, hp⟩ := hPne
    have hmem : p ∈ P.filter fun x => dist x p ≤ 4 * r := by
      simp [hp, hr.le]
    have h1 : (1 : ℝ) ≤ ((P.filter fun x => dist x p ≤ 4 * r).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.2 ⟨p, hmem⟩
    have hlt := hsep p
    have hc1 : (2 : ℝ) ≤ (doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) := by
        exact_mod_cast euclidean_doublingConst_pos d
      linarith
    have hgt : (2 : ℝ) < (P.card : ℝ) := by
      rw [lt_div_iff₀ (by linarith)] at hlt
      nlinarith
    have : 2 < P.card := by exact_mod_cast hgt
    omega
  obtain ⟨p₀, R₁, hR₁_pos, hin_bal, hout_bal, hR₁_lb⟩ := exists_balanced_pair P hP2
  have h4r_le : 4 * r ≤ R₁ := hR₁_lb (4 * r) hsep
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  set u : ℝ := α ^ ((1 : ℝ) / (8 * (d : ℝ)))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hα0 _
  have hu_pow8d : u ^ (8 * d) = α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
    have hmul : (1 : ℝ) / (8 * (d : ℝ)) * ((8 * d : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hd_pos.ne']
    rw [hmul, Real.rpow_one]
  by_cases hu_ge : (1 / 2 : ℝ) ≤ u
  · let ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)) := ⟨p₀, R₁⟩
    refine ⟨ϱ, hR₁_pos.le, hin_bal, ?_, ?_⟩
    · refine hout_bal.trans ?_
      exact_mod_cast Finset.card_le_card fun x hx => by
        obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hxP, by rw [RingSeparator.outerRadius_eq]; dsimp [ϱ]; linarith⟩
    · have hprob1 : (μ (ϱ.ringSet r)).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
      linarith
  · push Not at hu_ge
    have hu4_pos : 0 < u ^ 4 := by positivity
    have hu4_lt : u ^ 4 < (1 / 16 : ℝ) := by
      have : u ^ 4 < (1 / 2 : ℝ) ^ 4 := pow_lt_pow_left₀ hu_ge hu_pos.le (by norm_num)
      linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
    by_cases hR₁_le : R₁ ≤ r * (u ^ 4)⁻¹
    · let ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)) := ⟨p₀, R₁⟩
      refine ⟨ϱ, hR₁_pos.le, hin_bal, ?_, ?_⟩
      · refine hout_bal.trans ?_
        exact_mod_cast Finset.card_le_card fun x hx => by
          obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxP, by rw [RingSeparator.outerRadius_eq]; dsimp [ϱ]; linarith⟩
      · have hring_sub : ϱ.ringSet r ⊆ closedBall p₀ ((3 / 2 : ℝ) * R₁) := by
          intro x hx
          rw [RingSeparator.mem_ringSet, RingSeparator.outerRadius_eq] at hx
          exact le_trans hx.2 (by dsimp [ϱ]; linarith)
        have hμ_le : (μ (ϱ.ringSet r)).toReal ≤ (μ (closedBall p₀ ((3 / 2 : ℝ) * R₁))).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hring_sub)
        have hcov := sparse_measure_closedBall_le (R := (3 / 2 : ℝ) * R₁)
          hμ hr hα0.le (by linarith) p₀
        have hinv_gt16 : (16 : ℝ) < (u ^ 4)⁻¹ := by
          rw [lt_inv_comm₀ (by positivity) hu4_pos]; linarith
        have hratio_le : 1 + 2 * ((3 / 2 : ℝ) * R₁) / r ≤ 4 * (u ^ 4)⁻¹ := by
          have hdiv : R₁ / r ≤ (u ^ 4)⁻¹ := (div_le_iff₀ hr).2 (by linarith)
          have hsimp : 1 + 2 * ((3 / 2 : ℝ) * R₁) / r = 1 + 3 * (R₁ / r) := by
            field_simp [hr.ne']
          rw [hsimp]
          linarith
        have hpow_le : (1 + 2 * ((3 / 2 : ℝ) * R₁) / r) ^ d ≤ (4 * (u ^ 4)⁻¹) ^ d :=
          pow_le_pow_left₀ (by positivity) hratio_le d
        have hprod_eq : (4 * (u ^ 4)⁻¹) ^ d * α = 4 ^ d * u ^ (4 * d) := by
          rw [mul_pow, inv_pow, ← pow_mul, ← hu_pow8d]
          have h8 : u ^ (8 * d) = u ^ (4 * d) * u ^ (4 * d) := by
            rw [← pow_add]; congr 1; omega
          rw [h8]
          have hne : u ^ (4 * d) ≠ 0 := pow_ne_zero _ hu_pos.ne'
          field_simp [hne]
        have hu_4d : u ^ (4 * d) ≤ (1 / 8 : ℝ) ^ d * u := by
          have hsplit : u ^ (4 * d) = u ^ (4 * d - 1) * u := by
            conv_lhs => rw [show 4 * d = (4 * d - 1) + 1 by omega, pow_succ]
          rw [hsplit]
          refine mul_le_mul_of_nonneg_right ?_ hu_pos.le
          have h3d_le : 3 * d ≤ 4 * d - 1 := by omega
          calc u ^ (4 * d - 1)
              ≤ (1 / 2 : ℝ) ^ (4 * d - 1) := pow_le_pow_left₀ hu_pos.le hu_ge.le _
            _ ≤ (1 / 2 : ℝ) ^ (3 * d) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) h3d_le
            _ = (1 / 8 : ℝ) ^ d := by rw [pow_mul]; norm_num
        have h48_le : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc (μ (ϱ.ringSet r)).toReal
            ≤ (1 + 2 * ((3 / 2 : ℝ) * R₁) / r) ^ d * α := hμ_le.trans hcov
          _ ≤ (4 * (u ^ 4)⁻¹) ^ d * α := mul_le_mul_of_nonneg_right hpow_le hα0.le
          _ = 4 ^ d * u ^ (4 * d) := hprod_eq
          _ ≤ 4 ^ d * ((1 / 8 : ℝ) ^ d * u) := mul_le_mul_of_nonneg_left hu_4d (by positivity)
          _ = (1 / 2 : ℝ) ^ d * u := by rw [← mul_assoc, ← mul_pow]; norm_num
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right h48_le hu_pos.le
          _ ≤ 2 * u := by linarith
    · push Not at hR₁_le
      have hinv_gt16 : (16 : ℝ) < (u ^ 4)⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hu4_pos]; linarith
      have hR₁_gt16r : 16 * r < R₁ := by
        have : 16 * r < r * (u ^ 4)⁻¹ := by nlinarith
        linarith
      set M : ℕ := ⌊R₁ / (8 * r)⌋₊
      have hdiv_gt2 : (2 : ℝ) < R₁ / (8 * r) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have hM_ge2 : 2 ≤ M := Nat.le_floor hdiv_gt2.le
      have hM_pos : 0 < M := by omega
      have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
      have hM_le : (M : ℝ) ≤ R₁ / (8 * r) := Nat.floor_le (by positivity)
      have hM_gt : R₁ / (16 * r) < (M : ℝ) := by
        have hfl := Nat.lt_floor_add_one (R₁ / (8 * r))
        have h2 : R₁ / (16 * r) = (1 / 2 : ℝ) * (R₁ / (8 * r)) := by ring
        linarith
      let sep : Fin M → RingSeparator (EuclideanSpace ℝ (Fin d)) :=
        fun j => ⟨p₀, R₁ + 4 * (j.val : ℝ) * r⟩
      have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin M => (sep j).ringSet r) := by
        intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        rw [RingSeparator.mem_ringSet, RingSeparator.outerRadius_eq] at hxi hxj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
          dsimp only [sep] at hxi hxj; nlinarith
        · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
          dsimp only [sep] at hxi hxj; nlinarith
      have hsum_le1 : ∑ j : Fin M, (μ ((sep j).ringSet r)).toReal ≤ 1 := by
        have hunion : ∑ j : Fin M, μ ((sep j).ringSet r) ≤ 1 := by
          have heq := measure_iUnion (μ := μ) hdisj (fun j => (sep j).measurableSet_ringSet r)
          rw [tsum_fintype] at heq
          rw [← heq]
          exact prob_le_one
        have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hunion
        rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun j _ => measure_ne_top μ _)] at h1
        exact h1
      have hex_j : ∃ j : Fin M, (μ ((sep j).ringSet r)).toReal ≤ 1 / (M : ℝ) := by
        by_contra hnot
        push Not at hnot
        have hsum_gt : (1 : ℝ) < ∑ j : Fin M, (μ ((sep j).ringSet r)).toReal := by
          have h1 : ∑ _j : Fin M, (1 / (M : ℝ)) < ∑ j : Fin M, (μ ((sep j).ringSet r)).toReal :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩ fun j _ => hnot j
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div_cancel hM_real_pos.ne'] at h1
          exact h1
        linarith
      obtain ⟨j, hj⟩ := hex_j
      have hj_lt : (j.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
      have hout_eq : (sep j).outerRadius r = R₁ + (4 * (j.val : ℝ) + 2) * r := by
        rw [RingSeparator.outerRadius_eq]; dsimp only [sep]; ring
      have hout_lt_32 : (sep j).outerRadius r < (3 / 2 : ℝ) * R₁ := by
        rw [hout_eq]
        have h4M : 4 * (M : ℝ) * r ≤ R₁ / 2 := by
          have := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ 4 * r)
          have hsimp : R₁ / (8 * r) * (4 * r) = R₁ / 2 := by field_simp [hr.ne']; ring
          linarith
        nlinarith
      refine ⟨sep j, by dsimp [sep]; positivity, ?_, ?_, ?_⟩
      · refine hin_bal.trans ?_
        exact_mod_cast Finset.card_le_card fun x hx => by
          obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxP, by
            dsimp [sep]
            have : (0 : ℝ) ≤ 4 * (j.val : ℝ) * r := by positivity
            linarith⟩
      · refine hout_bal.trans ?_
        exact_mod_cast Finset.card_le_card fun x hx => by
          obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxP, by linarith⟩
      · have h1M_lt : 1 / (M : ℝ) < 16 * u ^ 4 := by
          have hM_gt' : (u ^ 4)⁻¹ / 16 < (M : ℝ) := by
            have h1 : (u ^ 4)⁻¹ / 16 < R₁ / (16 * r) := by
              rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by positivity)]; linarith
            linarith
          rw [div_lt_iff₀ hM_real_pos]
          have : 1 = (16 * u ^ 4) * ((u ^ 4)⁻¹ / 16) := by field_simp [hu4_pos.ne']
          have h2 : (16 * u ^ 4) * ((u ^ 4)⁻¹ / 16) < (16 * u ^ 4) * (M : ℝ) :=
            mul_lt_mul_of_pos_left hM_gt' (by positivity)
          linarith
        have h16u4 : 16 * u ^ 4 ≤ 2 * u := by
          have hu3 : u ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le hu_ge.le 3
          have : u ^ 4 = u ^ 3 * u := by ring
          nlinarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
        linarith

/-- Formalization-note witness: condition (1) of Lemma 4.2 (`\label{lemma:separatorexistence}`,
`main.tex:422`) fails literally for pointsets of diameter `< 2 * r`: if `P = {0, (r/2) e₀} ⊂ ℝ^d`,
then no ring separator `(p, r_s)` can place one point at distance `≤ r_s` and another at distance
`≥ r_s + 2 * r`, by the triangle inequality. -/
theorem separatorExistence_literal_counterexample {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = 2 ∧
      ∀ (p : EuclideanSpace ℝ (Fin d)) (r_s : ℝ),
        ¬ ((P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
            ((P.filter fun x => dist x p ≤ r_s).card : ℝ) ∧
          (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
            ((P.filter fun x => r_s + 2 * r ≤ dist x p).card : ℝ)) := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  let x₀ : EuclideanSpace ℝ (Fin d) := 0
  let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d => if i = i0 then r / 2 else 0)
  have hne : x₀ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i0) h
    simp only [x₀, x₁, PiLp.zero_apply, ↓reduceIte] at h0
    linarith
  have hdist : dist x₀ x₁ = r / 2 := by
    rw [dist_eq_norm, zero_sub, norm_neg, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖x₁ i‖ ^ 2 = (r / 2) ^ 2 := by
      rw [Finset.sum_eq_single i0]
      · simp [x₁, Real.norm_eq_abs, abs_of_pos hr]
      · intro i _ hi; simp [x₁, hi]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum, Real.sqrt_sq (by linarith)]
  refine ⟨{x₀, x₁}, Finset.card_pair hne, ?_⟩
  rintro p r_s ⟨hin, hout⟩
  have hpos : (0 : ℝ) < (({x₀, x₁} : Finset _).card : ℝ) /
      ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) := by
    rw [Finset.card_pair hne]
    positivity
  have hin_ne : (({x₀, x₁} : Finset _).filter fun x => dist x p ≤ r_s).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (0 : ℝ) < ((({x₀, x₁} : Finset _).filter fun x => dist x p ≤ r_s).card : ℝ) :=
      lt_of_lt_of_le hpos hin
    exact_mod_cast h1
  have hout_ne : (({x₀, x₁} : Finset _).filter fun x => r_s + 2 * r ≤ dist x p).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (0 : ℝ) <
        ((({x₀, x₁} : Finset _).filter fun x => r_s + 2 * r ≤ dist x p).card : ℝ) :=
      lt_of_lt_of_le hpos hout
    exact_mod_cast h1
  obtain ⟨a, ha⟩ := hin_ne
  obtain ⟨b, hb⟩ := hout_ne
  obtain ⟨haP, had⟩ := Finset.mem_filter.1 ha
  obtain ⟨hbP, hbd⟩ := Finset.mem_filter.1 hb
  have hab_le : dist b a ≤ r / 2 := by
    rcases Finset.mem_insert.1 haP with rfl | ha1 <;>
    rcases Finset.mem_insert.1 hbP with rfl | hb1
    · rw [dist_self]; linarith
    · rw [Finset.mem_singleton.1 hb1, dist_comm, hdist]
    · rw [Finset.mem_singleton.1 ha1, hdist]
    · rw [Finset.mem_singleton.1 ha1, Finset.mem_singleton.1 hb1, dist_self]; linarith
  have htri : dist b p ≤ dist b a + dist a p := dist_triangle b a p
  linarith

/-! ### Theorem 4.4: Computing a Ring Separator in `ℓ₂` (`main.tex:475-491`) -/

/-- A ring separator `ϱ` is `P`-balanced (with respect to the Algorithm 1–2 partition) if both
`P ∩ ϱ.innerSet r` and `P ∩ ϱ.outerSet r` have size at least `|P| / (c + 1)`. -/
def IsBalancedSeparator {d : ℕ} (r : ℝ) (P : Finset (EuclideanSpace ℝ (Fin d)))
    (ϱ : RingSeparator (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 ≤ ϱ.midRadius r ∧
  (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
    (((P : Set (EuclideanSpace ℝ (Fin d))) ∩ ϱ.innerSet r).ncard : ℝ) ∧
  (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
    (((P : Set (EuclideanSpace ℝ (Fin d))) ∩ ϱ.outerSet r).ncard : ℝ)

/-- Characterization of `IsBalancedSeparator`. -/
lemma isBalancedSeparator_iff {d : ℕ} {r : ℝ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    {ϱ : RingSeparator (EuclideanSpace ℝ (Fin d))} :
    IsBalancedSeparator r P ϱ ↔
      0 ≤ ϱ.midRadius r ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        (((P : Set (EuclideanSpace ℝ (Fin d))) ∩ ϱ.innerSet r).ncard : ℝ) ∧
      (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) ≤
        (((P : Set (EuclideanSpace ℝ (Fin d))) ∩ ϱ.outerSet r).ncard : ℝ) := by
  unfold IsBalancedSeparator
  rfl

/-- Bridge between `Set.ncard` of a finset intersection and `Finset.card` of `Finset.filter`. -/
lemma ncard_coe_inter_eq_card_filter {α : Type*} (P : Finset α) (s : Set α)
    [DecidablePred (· ∈ s)] :
    ((P : Set α) ∩ s).ncard = (P.filter fun x => x ∈ s).card := by
  have heq : ((P.filter fun x => x ∈ s : Finset α) : Set α) = (P : Set α) ∩ s := by
    ext x; simp
  rw [← heq, Set.ncard_coe_finset]

/-- Given a finite arrangement candidate set `𝒞`, pointset `P`, and query sample `S`, select a
`P`-balanced separator in `𝒞` minimizing the empirical ring mass on `S` (`main.tex:488-490`). -/
noncomputable def findRingSeparatorFromCand {d m : ℕ} (r : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (S : Fin m → EuclideanSpace ℝ (Fin d))
    (𝒞 : Finset (RingSeparator (EuclideanSpace ℝ (Fin d)))) :
    RingSeparator (EuclideanSpace ℝ (Fin d)) := by
  classical
  let 𝒞bal := 𝒞.filter fun ϱ => IsBalancedSeparator r P ϱ
  exact if hne : 𝒞bal.Nonempty then
    Classical.choose (Finset.exists_min_image 𝒞bal
      (fun ϱ => empiricalMean (closedRingInd ϱ.center ϱ.innerRadius (ϱ.outerRadius r)) S) hne)
  else
    ⟨0, 0⟩

/-- Specification of `findRingSeparatorFromCand` when `𝒞` contains at least one `P`-balanced
separator. -/
private lemma findRingSeparatorFromCand_spec {d m : ℕ} (r : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (S : Fin m → EuclideanSpace ℝ (Fin d))
    (𝒞 : Finset (RingSeparator (EuclideanSpace ℝ (Fin d))))
    (hex : ∃ ϱ ∈ 𝒞, IsBalancedSeparator r P ϱ) :
    let ϱ := findRingSeparatorFromCand r P S 𝒞
    ϱ ∈ 𝒞 ∧ IsBalancedSeparator r P ϱ ∧
    ∀ ϱ' ∈ 𝒞, IsBalancedSeparator r P ϱ' →
      empiricalMean (closedRingInd ϱ.center ϱ.innerRadius (ϱ.outerRadius r)) S ≤
        empiricalMean (closedRingInd ϱ'.center ϱ'.innerRadius (ϱ'.outerRadius r)) S := by
  classical
  unfold findRingSeparatorFromCand
  dsimp only
  split_ifs with hne
  · have hmin := Classical.choose_spec (Finset.exists_min_image _
      (fun ϱ => empiricalMean (closedRingInd ϱ.center ϱ.innerRadius (ϱ.outerRadius r)) S) hne)
    exact ⟨(Finset.mem_filter.1 hmin.1).1, (Finset.mem_filter.1 hmin.1).2,
      fun ϱ' hϱ'𝒞 hϱ'bal => hmin.2 ϱ' (Finset.mem_filter.2 ⟨hϱ'𝒞, hϱ'bal⟩)⟩
  · exfalso
    obtain ⟨ϱ₀, hϱ₀𝒞, hϱ₀bal⟩ := hex
    exact hne ⟨ϱ₀, Finset.mem_filter.2 ⟨hϱ₀𝒞, hϱ₀bal⟩⟩

/-- Finite arrangement candidate set `𝒞` of ring separators on `A = P ∪ S_Q`
(`main.tex:486-488`). -/
noncomputable def ringArrangementCand {d m : ℕ} (r : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (S : Fin m → EuclideanSpace ℝ (Fin d)) :
    Finset (RingSeparator (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if hr : 0 ≤ r then
    Classical.choose (exists_ringArrangement_sampleSet hr (P ∪ Finset.univ.image S))
  else
    ∅

/-- Arrangement-based separator selection subroutine `findSeparator_{ℓ₂}(P, S_Q)` (Section 4.3,
Theorem 4.4, `main.tex:466-491`): depends only on `(r, P, S)` (not on `μ`, `α`, or `η`). -/
noncomputable def findRingSeparator {d m : ℕ} (r : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (S : Fin m → EuclideanSpace ℝ (Fin d)) :
    RingSeparator (EuclideanSpace ℝ (Fin d)) :=
  findRingSeparatorFromCand r P S (ringArrangementCand r P S)

/-- Helper: for any `|P| ≥ 2`, there always exists a `P`-balanced separator (even without any
sparsity assumption on a query measure). -/
private lemma exists_balancedSeparator {d : ℕ} (r : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : 2 ≤ P.card) :
    ∃ ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)), IsBalancedSeparator r P ϱ := by
  classical
  obtain ⟨p₀, R₁, hR₁_pos, hin_bal, hout_bal, _⟩ := exists_balanced_pair P hP
  let ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)) := ⟨p₀, (5 / 4 : ℝ) * R₁ - r⟩
  have hmid : ϱ.midRadius r = (5 / 4 : ℝ) * R₁ := by
    rw [RingSeparator.midRadius_eq]; ring
  refine ⟨ϱ, ?_⟩
  rw [isBalancedSeparator_iff, ncard_coe_inter_eq_card_filter, ncard_coe_inter_eq_card_filter]
  refine ⟨by rw [hmid]; linarith, ?_, ?_⟩
  · refine hin_bal.trans ?_
    exact_mod_cast Finset.card_le_card fun x hx => by
      obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hxP, by rw [RingSeparator.mem_innerSet, hmid]; linarith⟩
  · refine hout_bal.trans ?_
    exact_mod_cast Finset.card_le_card fun x hx => by
      obtain ⟨hxP, hxd⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hxP, by rw [RingSeparator.mem_outerSet, hmid]; linarith⟩

/-- `findRingSeparator r P S` always returns a `P`-balanced separator from a candidate set of size
at most `(6 * (P.card + m) + 5) ^ (d + 2)`, and achieves empirical ring mass no larger than any
other `P`-balanced separator. -/
lemma findRingSeparator_spec {d m : ℕ} {r : ℝ} (hr : 0 < r)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : 2 ≤ P.card)
    (S : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsBalancedSeparator r P (findRingSeparator r P S) ∧
    (∃ 𝒞 : Finset (RingSeparator (EuclideanSpace ℝ (Fin d))),
      𝒞.card ≤ (6 * (P.card + m) + 5) ^ (d + 2) ∧
      findRingSeparator r P S ∈ 𝒞) ∧
    ∀ ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)), IsBalancedSeparator r P ϱ →
      empiricalMean (closedRingInd (findRingSeparator r P S).center
        (findRingSeparator r P S).innerRadius ((findRingSeparator r P S).outerRadius r)) S ≤
        empiricalMean (closedRingInd ϱ.center ϱ.innerRadius (ϱ.outerRadius r)) S := by
  have hcand : ∃ A : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ x ∈ P, x ∈ A) ∧ (∀ i : Fin m, S i ∈ A) ∧ A.card ≤ P.card + m ∧
      (ringArrangementCand r P S).card ≤ (6 * A.card + 5) ^ (d + 2) ∧
      (∀ ϱ ∈ ringArrangementCand r P S, 0 ≤ ϱ.midRadius r) ∧
      (∀ ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)), 0 ≤ ϱ.midRadius r →
        ∃ ϱ' ∈ ringArrangementCand r P S,
          (∀ x ∈ A, x ∈ ϱ'.innerSet r ↔ x ∈ ϱ.innerSet r) ∧
          (∀ x ∈ A, x ∈ ϱ'.outerSet r ↔ x ∈ ϱ.outerSet r) ∧
          (∀ x ∈ A, x ∈ ϱ'.ringSet r ↔ x ∈ ϱ.ringSet r)) := by
    unfold ringArrangementCand
    simp only [hr.le, ↓reduceDIte]
    let A := by classical exact P ∪ Finset.univ.image S
    have hspec := Classical.choose_spec (exists_ringArrangement_sampleSet hr.le A)
    have hA_le : A.card ≤ P.card + m := by
      calc A.card ≤ P.card + (Finset.univ.image S).card := Finset.card_union_le _ _
        _ ≤ P.card + (Finset.univ : Finset (Fin m)).card :=
            Nat.add_le_add_left Finset.card_image_le _
        _ = P.card + m := by simp
    refine ⟨A, fun x hx => Finset.mem_union_left _ hx,
      fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem S (Finset.mem_univ i)),
      hA_le, hspec.1, hspec.2.1, fun ϱ hϱ => ?_⟩
    obtain ⟨ϱ', h1, h2, h3, h4, _, _⟩ := hspec.2.2 ϱ hϱ
    exact ⟨ϱ', h1, h2, h3, h4⟩
  obtain ⟨A, hPsub, hSsub, hA_le, h𝒞_card, h𝒞_mid, h𝒞_cov⟩ := hcand
  set 𝒞 := ringArrangementCand r P S
  have h𝒞_card' : 𝒞.card ≤ (6 * (P.card + m) + 5) ^ (d + 2) :=
    h𝒞_card.trans (Nat.pow_le_pow_left (by omega) _)
  have hrep : ∀ ϱ : RingSeparator (EuclideanSpace ℝ (Fin d)), IsBalancedSeparator r P ϱ →
      ∃ ϱ' ∈ 𝒞, IsBalancedSeparator r P ϱ' ∧
        empiricalMean (closedRingInd ϱ'.center ϱ'.innerRadius (ϱ'.outerRadius r)) S =
          empiricalMean (closedRingInd ϱ.center ϱ.innerRadius (ϱ.outerRadius r)) S := by
    intro ϱ hϱ
    rw [isBalancedSeparator_iff] at hϱ
    obtain ⟨ϱ', hϱ'𝒞, hin_eq, hout_eq, hring_eq⟩ := h𝒞_cov ϱ hϱ.1
    have hϱ'mid : 0 ≤ ϱ'.midRadius r := h𝒞_mid ϱ' hϱ'𝒞
    have hbal' : IsBalancedSeparator r P ϱ' := by
      rw [isBalancedSeparator_iff]
      have hin_set : ((P : Set (EuclideanSpace ℝ (Fin d))) ∩ ϱ'.innerSet r) =
          (P : Set (EuclideanSpace ℝ (Fin d))) ∩ ϱ.innerSet r := by
        ext x; simp only [Set.mem_inter_iff, Finset.mem_coe]
        exact and_congr_right fun hx => hin_eq x (hPsub x hx)
      have hout_set : ((P : Set (EuclideanSpace ℝ (Fin d))) ∩ ϱ'.outerSet r) =
          (P : Set (EuclideanSpace ℝ (Fin d))) ∩ ϱ.outerSet r := by
        ext x; simp only [Set.mem_inter_iff, Finset.mem_coe]
        exact and_congr_right fun hx => hout_eq x (hPsub x hx)
      rw [hin_set, hout_set]
      exact ⟨hϱ'mid, hϱ.2.1, hϱ.2.2⟩
    refine ⟨ϱ', hϱ'𝒞, hbal', ?_⟩
    rw [empiricalMean_eq, empiricalMean_eq]
    have hfilt : (Finset.univ.filter fun i : Fin m =>
          closedRingInd ϱ'.center ϱ'.innerRadius (ϱ'.outerRadius r) (S i) = true) =
        Finset.univ.filter fun i : Fin m =>
          closedRingInd ϱ.center ϱ.innerRadius (ϱ.outerRadius r) (S i) = true := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, closedRingInd_eq_true,
        mem_closedRing]
      simpa only [RingSeparator.mem_ringSet] using hring_eq (S i) (hSsub i)
    rw [hfilt]
  obtain ⟨ϱ₀, hϱ₀⟩ := exists_balancedSeparator r P hP
  obtain ⟨ϱ₀', hϱ₀'𝒞, hϱ₀'bal, _⟩ := hrep ϱ₀ hϱ₀
  obtain ⟨hmem𝒞, hbal, hmin⟩ :=
    findRingSeparatorFromCand_spec r P S 𝒞 ⟨ϱ₀', hϱ₀'𝒞, hϱ₀'bal⟩
  refine ⟨hbal, ⟨𝒞, h𝒞_card', hmem𝒞⟩, fun ϱ hϱ => ?_⟩
  obtain ⟨ϱ', hϱ'𝒞, hϱ'bal, hemp_eq⟩ := hrep ϱ hϱ
  rw [← hemp_eq]
  exact hmin ϱ' hϱ'𝒞 hϱ'bal

/-- **Theorem 4.4 (`\label{theorem:computingringseparator}`, `main.tex:475-491`)**: given a pointset
`P ⊂ ℝ^d` (`d ≥ 1`, `|P| ≥ 2`) and a query sample `S : Fin m → ℝ^d` satisfying the Lemma 4.3
relative approximation guarantee for an `(α, r)`-sparse Borel probability measure `μ`,
`findRingSeparator r P S` selects a separator from an arrangement candidate set `𝒞` of size at
most `(6 * (|P| + m) + 5) ^ (d + 2)` that is `P`-balanced and satisfies
`(μ (ϱ.ringSet r)).toReal ≤ (22 / 5) * α ^ (1 / (8 * d)) + (6 / 5) * η`. -/
theorem computingRingSeparator {d m : ℕ} (hd : 1 ≤ d) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {α r η : ℝ} (hμ : IsSparseMeasure μ α r) (hr : 0 < r) (hα0 : 0 < α) (hη0 : 0 < η)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : 2 ≤ P.card)
    (S : Fin m → EuclideanSpace ℝ (Fin d))
    (hS : ∀ (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
      |empiricalMean (closedRingInd p r₁ r₂) S - (μ (closedRing p r₁ r₂)).toReal| ≤
        (3 / 8 : ℝ) * max (μ (closedRing p r₁ r₂)).toReal η) :
    let ϱ := findRingSeparator r P S
    IsBalancedSeparator r P ϱ ∧
    (∃ 𝒞 : Finset (RingSeparator (EuclideanSpace ℝ (Fin d))),
      𝒞.card ≤ (6 * (P.card + m) + 5) ^ (d + 2) ∧ ϱ ∈ 𝒞) ∧
    (μ (ϱ.ringSet r)).toReal ≤ (22 / 5 : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + (6 / 5 : ℝ) * η := by
  classical
  dsimp only
  set ϱ := findRingSeparator r P S
  obtain ⟨hbal, h𝒞, hmin⟩ := findRingSeparator_spec hr P hP S
  refine ⟨hbal, h𝒞, ?_⟩
  obtain ⟨ϱstar, hstar_mid, hstar_in, hstar_out, hstar_mass⟩ :=
    separatorExistence hd hμ hr hα0 P hP
  have hstar_bal : IsBalancedSeparator r P ϱstar := by
    rw [isBalancedSeparator_iff, ncard_coe_inter_eq_card_filter, ncard_coe_inter_eq_card_filter]
    simp only [RingSeparator.mem_innerSet, RingSeparator.mem_outerSet]
    exact ⟨hstar_mid, hstar_in, hstar_out⟩
  have hemp_le := hmin ϱstar hstar_bal
  have hring_eq : ∀ s : RingSeparator (EuclideanSpace ℝ (Fin d)),
      closedRing s.center s.innerRadius (s.outerRadius r) = s.ringSet r := fun s => by
    ext x; simp
  have hS_hat := hS ϱ.center ϱ.innerRadius (ϱ.outerRadius r)
  rw [hring_eq ϱ] at hS_hat
  have hS_star := hS ϱstar.center ϱstar.innerRadius (ϱstar.outerRadius r)
  rw [hring_eq ϱstar] at hS_star
  have hlow : (5 / 8 : ℝ) * (μ (ϱ.ringSet r)).toReal - (3 / 8 : ℝ) * η ≤
      empiricalMean (closedRingInd ϱ.center ϱ.innerRadius (ϱ.outerRadius r)) S := by
    have h1 := (abs_sub_le_iff.1 hS_hat).2
    have hnn : 0 ≤ (μ (ϱ.ringSet r)).toReal := ENNReal.toReal_nonneg
    have hmax : max (μ (ϱ.ringSet r)).toReal η ≤ (μ (ϱ.ringSet r)).toReal + η :=
      max_le (by linarith) (by linarith)
    linarith
  have hhigh :
      empiricalMean (closedRingInd ϱstar.center ϱstar.innerRadius (ϱstar.outerRadius r)) S ≤
        (11 / 8 : ℝ) * (μ (ϱstar.ringSet r)).toReal + (3 / 8 : ℝ) * η := by
    have h1 := (abs_sub_le_iff.1 hS_star).1
    have hnn : 0 ≤ (μ (ϱstar.ringSet r)).toReal := ENNReal.toReal_nonneg
    have hmax : max (μ (ϱstar.ringSet r)).toReal η ≤ (μ (ϱstar.ringSet r)).toReal + η :=
      max_le (by linarith) (by linarith)
    linarith
  linarith

/-- Specialization of **Theorem 4.4** (`computingRingSeparator`) to `(α, r)`-sparse PDFs
`f : ℝ^d → ℝ≥0∞` (`main.tex:475-483`). -/
theorem computingRingSeparator_pdf {d m : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {α r η : ℝ} (hf : IsSparsePDF f α r) (hr : 0 < r)
    (hα0 : 0 < α) (hη0 : 0 < η) (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : 2 ≤ P.card)
    (S : Fin m → EuclideanSpace ℝ (Fin d))
    (hS : ∀ (p : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
      |empiricalMean (closedRingInd p r₁ r₂) S -
          ((volume.withDensity f) (closedRing p r₁ r₂)).toReal| ≤
        (3 / 8 : ℝ) * max ((volume.withDensity f) (closedRing p r₁ r₂)).toReal η) :
    let ϱ := findRingSeparator r P S
    IsBalancedSeparator r P ϱ ∧
    (∃ 𝒞 : Finset (RingSeparator (EuclideanSpace ℝ (Fin d))),
      𝒞.card ≤ (6 * (P.card + m) + 5) ^ (d + 2) ∧ ϱ ∈ 𝒞) ∧
    ((volume.withDensity f) (ϱ.ringSet r)).toReal ≤
      (22 / 5 : ℝ) * α ^ ((1 : ℝ) / (8 * (d : ℝ))) + (6 / 5 : ℝ) * η :=
  computingRingSeparator hd hf.isSparseMeasure hr hα0 hη0 P hP S hS

end

end Papers.arxiv_2502_13653
