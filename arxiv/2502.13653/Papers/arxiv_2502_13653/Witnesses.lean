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

public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Basic
public import Papers.arxiv_2502_13653.Defs
public import Papers.arxiv_2502_13653.PartitionTree
public import Papers.arxiv_2502_13653.PartitionTreeLearning
public import Papers.arxiv_2502_13653.RingArrangement
public import Papers.arxiv_2502_13653.RingSeparator
public import Papers.arxiv_2502_13653.SeparatorTree

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate intended-domain witnesses jointly satisfying all
hypotheses of the headline theorems in `Papers.arxiv_2502_13653`, confirming non-vacuity and
grounding the custom structures (`PartitionTree`, `RingTree`, `IsSparsePDF`, `IsSparseMeasure`):

- `witness_partitionTree_theorem35`: `4`-point range space on `Fin 4` with prefix ranges over `ℕ`,
  exact dual VC dimension bound `D = 1`, uniform probability measure on `{0, 1, 2, 3}`, and a
  concrete valid binary partition tree instantiating `samplingComplexity_partitionTree_log`
  (Theorem 3.5).
- `witness_ringTree_theorem45`: `4`-point non-collinear configuration `{(0, 0), (10, 0), (0, 10),
  (10, 10)} ⊂ ℝ^2` with `r = 1` and the `(1/25, 1)`-sparse uniform PDF on `[0, 10]^2`,
  instantiating `separatorExistence_pdf` (Lemma 4.2) and `ringTree_guarantees_pdf` (Theorem 4.5).
- `witness_separatorExistence_outer`: `8`-point `10`-separated configuration in `ℝ^1` jointly
  satisfying the separation hypothesis of `separatorExistence_outer_of_separated`.
- `witness_ringTree_query_exact`: explicit two-level `RingTree` on `ℝ^2` proved valid via
  `RingTree.IsValid` and verified against `RingTree.query_eq_filter`.
-/

open Cslib.MachineLearning.PACLearning MeasureTheory Metric Set
open scoped ENNReal

namespace Papers.arxiv_2502_13653

public section

/-- Concrete non-degenerate joint-hypothesis witness for **Theorem 3.5**
(`samplingComplexity_partitionTree_log`): `4` points (`Fin 4`), prefix ranges `q ↦ {p | p.val ≤ q}`
over `ℕ`, dual VC dimension bound `D = 1`, uniform probability measure on `{0, 1, 2, 3}`, and a
concrete valid binary partition tree `T₀` on `Fin 4` with `1 < E[ζ(T₀)]`. -/
theorem witness_partitionTree_theorem35 :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (rangeSet : ℕ → Set (Fin 4))
      (m : ℕ) (T₀ : PartitionTree (Fin 4)),
      (∀ W : Finset ℕ, SetShatters (dualMembershipClass rangeSet) ↑W → W.card ≤ 1) ∧
      spanningTreeSampleSize 4 1 (1 / 2) ≤ (m : ℝ) ∧
      T₀.IsValidOn ∧ T₀.IsBinary ∧
      1 < expectedVisiting μ rangeSet T₀ ∧
      ENNReal.ofReal (1 - 1 / 2) ≤ Measure.pi (fun _ : Fin m => μ)
        {S | ∀ T : PartitionTree (Fin 4), T.IsValidOn →
          expectedVisiting μ rangeSet (@empiricalPartitionTree 4 m ⟨by omega⟩ ℕ rangeSet S) ≤
            28 * Real.log 4 * expectedVisiting μ rangeSet T} := by
  classical
  let rangeSet : ℕ → Set (Fin 4) := fun q => {p : Fin 4 | p.val ≤ q}
  let μ : Measure ℕ :=
    (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
  have hμ_apply : ∀ s : Set ℕ, μ s =
      (1 / 4 : ℝ≥0∞) * (Measure.dirac 0 s + Measure.dirac 1 s +
        Measure.dirac 2 s + Measure.dirac 3 s) := fun s => by
    simp only [μ, smul_apply, smul_eq_mul, add_apply]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ_apply Set.univ]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
    have h4 : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
    rw [h4, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hD : ∀ W : Finset ℕ, SetShatters (dualMembershipClass rangeSet) ↑W → W.card ≤ 1 := by
    intro W hsh
    by_contra hgt
    have h1lt : 1 < W.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1lt
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (by omega)
    obtain ⟨f, hf, hfb⟩ := hsh {a} (Set.singleton_subset_iff.2 (Finset.mem_coe.2 ha))
    obtain ⟨p, hp⟩ := mem_dualMembershipClass.1 hf
    have ha_in : a ∈ f ⁻¹' {true} ∩ (W : Set ℕ) := by rw [hfb]; exact Set.mem_singleton a
    have ha_true : p ∈ rangeSet a := (hp a).1 ha_in.1
    have hb_false : p ∉ rangeSet b := fun h => by
      have hb_in : b ∈ f ⁻¹' {true} ∩ (W : Set ℕ) := ⟨(hp b).2 h, Finset.mem_coe.2 hb⟩
      rw [hfb] at hb_in
      have : b = a := Set.mem_singleton_iff.1 hb_in
      omega
    have hp_le : p.val ≤ a := ha_true
    have hp_gt : ¬ p.val ≤ b := hb_false
    omega
  let T₀ : PartitionTree (Fin 4) :=
    PartitionTree.node
      [PartitionTree.node [PartitionTree.leaf 0, PartitionTree.leaf 1],
       PartitionTree.node [PartitionTree.leaf 2, PartitionTree.leaf 3]]
  have hT₀_leaves : T₀.leaves = [0, 1, 2, 3] := by
    simp [T₀]
  have hT₀_valid : T₀.IsValidOn := by
    rw [PartitionTree.isValidOn_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [PartitionTree.hasNonemptyNodes_node_iff]
      refine ⟨by simp, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
      · rw [PartitionTree.hasNonemptyNodes_node_iff]
        refine ⟨by simp, fun d hd => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> exact PartitionTree.hasNonemptyNodes_leaf _
    · rw [hT₀_leaves]; decide
    · intro p
      rw [hT₀_leaves]
      fin_cases p <;> simp
  have hT₀_bin : T₀.IsBinary := by
    rw [PartitionTree.isBinary_node_iff]
    refine ⟨rfl, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
    · rw [PartitionTree.isBinary_node_iff]
      refine ⟨rfl, fun d hd => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact PartitionTree.isBinary_leaf _
  have hvis_q1 : 2 ≤ T₀.visitingNumber (rangeSet 1) := by
    have hstab : stabs T₀.pointSet (rangeSet 1) := by
      rw [stabs_iff]
      refine ⟨⟨0, ?_, ?_⟩, ⟨3, ?_, ?_⟩⟩
      · simp [PartitionTree.mem_pointSet, hT₀_leaves]
      · simp [rangeSet]
      · simp [PartitionTree.mem_pointSet, hT₀_leaves]
      · simp [rangeSet]
    rw [show T₀.visitingNumber (rangeSet 1) =
        1 + (([PartitionTree.node [PartitionTree.leaf (0 : Fin 4), PartitionTree.leaf 1],
              PartitionTree.node [PartitionTree.leaf 2, PartitionTree.leaf 3]] :
              List (PartitionTree (Fin 4))).map fun c => c.visitingNumber (rangeSet 1)).sum from
      PartitionTree.visitingNumber_node_of_stabs hstab]
    have h1 := PartitionTree.one_le_visitingNumber
      (PartitionTree.node [PartitionTree.leaf (0 : Fin 4), PartitionTree.leaf 1]) (rangeSet 1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hmeas : ∀ x : Fin 4, MeasurableSet {q : ℕ | x ∈ rangeSet q} := fun _ => .of_discrete
  have hvis_gt1 : 1 < expectedVisiting μ rangeSet T₀ := by
    rw [expectedVisiting_eq]
    have hlow : ∀ q : ℕ, (1 : ℝ) + Set.indicator {1} (fun _ => (1 : ℝ)) q ≤
        (T₀.visitingNumber (rangeSet q) : ℝ) := by
      intro q
      by_cases hq : q = 1
      · subst hq
        simp only [Set.indicator_of_mem (Set.mem_singleton 1)]
        have : (2 : ℝ) ≤ (T₀.visitingNumber (rangeSet 1) : ℝ) := by exact_mod_cast hvis_q1
        linarith
      · simp only [Set.indicator_of_notMem (Set.notMem_singleton_iff.2 hq), add_zero]
        exact_mod_cast T₀.one_le_visitingNumber (rangeSet q)
    have hint_l : Integrable (fun q : ℕ => (1 : ℝ) + Set.indicator {1} (fun _ => (1 : ℝ)) q) μ :=
      (integrable_const (1 : ℝ)).add ((integrable_const (1 : ℝ)).indicator .of_discrete)
    have hmono := integral_mono hint_l (integrable_visitingNumber μ hmeas T₀) hlow
    rw [integral_add (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator .of_discrete),
      integral_const, probReal_univ, one_smul] at hmono
    have hind1 : ∫ q : ℕ, Set.indicator ({1} : Set ℕ) (fun _ => (1 : ℝ)) q ∂μ = (μ {1}).toReal := by
      change ∫ q : ℕ, Set.indicator ({1} : Set ℕ) (1 : ℕ → ℝ) q ∂μ = _
      rw [integral_indicator_one .of_discrete]; rfl
    rw [hind1] at hmono
    have hμ1 : (μ {1}).toReal = 1 / 4 := by
      rw [hμ_apply {1}]
      simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator,
        Set.mem_singleton_iff, Pi.one_apply]
      norm_num
    linarith
  let m : ℕ := ⌈spanningTreeSampleSize 4 1 (1 / 2)⌉₊
  have hm : spanningTreeSampleSize 4 1 (1 / 2) ≤ (m : ℝ) := Nat.le_ceil _
  exact ⟨μ, hμ_prob, rangeSet, m, T₀, hD, hm, hT₀_valid, hT₀_bin, hvis_gt1,
    samplingComplexity_partitionTree_log (by omega : 2 ≤ 4) μ rangeSet hD
      (by norm_num) (by norm_num) hm⟩

/-- Concrete non-degenerate joint-hypothesis witness in `ℝ^2` for **Lemma 4.2**
(`separatorExistence_pdf`) and **Theorem 4.5** (`ringTree_guarantees_pdf`): `4` non-collinear
corners `{(0, 0), (10, 0), (0, 10), (10, 10)}` with `r = 1`, `α = 1 / 25`, and the uniform PDF
`uniformCubePDF 2 10` on `[0, 10]^2`. -/
theorem witness_ringTree_theorem45 :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ),
      P.card = 4 ∧
      IsSparsePDF (uniformCubePDF 2 10) (1 / 25) 1 ∧
      ringSampleSize 2 (1 / (max 4 2 : ℝ)) (1 / 2) ≤ (m : ℝ) ∧
      (∃ ϱ : RingSeparator (EuclideanSpace ℝ (Fin 2)),
        0 ≤ ϱ.midRadius 1 ∧
        (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin 2)) : ℝ) + 1) ≤
          (((P : Set (EuclideanSpace ℝ (Fin 2))) ∩ ϱ.innerSet 1).ncard : ℝ) ∧
        (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin 2)) : ℝ) + 1) ≤
          (((P : Set (EuclideanSpace ℝ (Fin 2))) ∩ ϱ.outerSet 1).ncard : ℝ) ∧
        ((volume.withDensity (uniformCubePDF 2 10)) (ϱ.ringSet 1)).toReal ≤
          2 * ((1 / 25 : ℝ)) ^ ((1 : ℝ) / (8 * (2 : ℝ)))) := by
  classical
  let p00 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p10 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let p01 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 10]
  let p11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 10]
  have hne01 : p00 ≠ p10 := fun h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; norm_num [p00, p10] at this
  have hne02 : p00 ≠ p01 := fun h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h; norm_num [p00, p01] at this
  have hne03 : p00 ≠ p11 := fun h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; norm_num [p00, p11] at this
  have hne12 : p10 ≠ p01 := fun h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; norm_num [p10, p01] at this
  have hne13 : p10 ≠ p11 := fun h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h; norm_num [p10, p11] at this
  have hne23 : p01 ≠ p11 := fun h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; norm_num [p01, p11] at this
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p00, p10, p01, p11}
  have hPcard : P.card = 4 := by
    simp [P, hne01, hne02, hne03, hne12, hne13, hne23]
  have hsp_raw := isSparsePDF_uniformCubePDF (d := 2) (L := 10) (r := 1) (by norm_num) one_pos
  have hsp : IsSparsePDF (uniformCubePDF 2 10) (1 / 25) 1 := by
    convert hsp_raw using 1; norm_num
  let m : ℕ := ⌈ringSampleSize 2 (1 / (max 4 2 : ℝ)) (1 / 2)⌉₊
  have hm : ringSampleSize 2 (1 / (max 4 2 : ℝ)) (1 / 2) ≤ (m : ℝ) := Nat.le_ceil _
  obtain ⟨ϱ, hmid, hin, hout, hmass⟩ :=
    separatorExistence_pdf (d := 2) (by omega) hsp one_pos (by norm_num) P (by omega)
  refine ⟨P, m, hPcard, hsp, hm, ϱ, hmid, ?_, ?_, hmass⟩
  · rw [ncard_coe_inter_eq_card_filter]; simpa only [RingSeparator.mem_innerSet] using hin
  · rw [ncard_coe_inter_eq_card_filter]; simpa only [RingSeparator.mem_outerSet] using hout

/-- Concrete non-degenerate witness for `separatorExistence_outer_of_separated` (the literal
outer-ring balance condition of Lemma 4.2 under point separation): `8` points spaced by `10` on
`ℝ^1` (`c ≤ 5`, so `8 / (c + 1) ≥ 4 / 3 > 1` while every closed ball of radius `4` contains at most
`1` point). -/
theorem witness_separatorExistence_outer :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 1))),
      P.card = 8 ∧
      (∀ p : EuclideanSpace ℝ (Fin 1),
        ((P.filter fun x => dist x p ≤ 4 * (1 : ℝ)).card : ℝ) <
          (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) + 1)) ∧
      ∃ ϱ : RingSeparator (EuclideanSpace ℝ (Fin 1)),
        0 ≤ ϱ.innerRadius ∧
        (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) + 1) ≤
          ((P.filter fun x => dist x ϱ.center ≤ ϱ.innerRadius).card : ℝ) ∧
        (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) + 1) ≤
          ((P.filter fun x => ϱ.outerRadius 1 ≤ dist x ϱ.center).card : ℝ) ∧
        ((volume.withDensity (uniformCubePDF 1 100)) (ϱ.ringSet 1)).toReal ≤
          2 * ((2 * (1 : ℝ) / 100) ^ 1) ^ ((1 : ℝ) / (8 * (1 : ℝ))) := by
  classical
  let pt : Fin 8 → EuclideanSpace ℝ (Fin 1) :=
    fun k => WithLp.toLp 2 (fun _ : Fin 1 => 10 * (k.val : ℝ))
  have hpt_inj : Function.Injective pt := by
    intro a b h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp only [pt] at h0
    have hval : (a.val : ℝ) = (b.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hval)
  let P : Finset (EuclideanSpace ℝ (Fin 1)) := Finset.univ.image pt
  have hPcard : P.card = 8 := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
  have hdist_ge10 : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 10 ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hy
    have hab : a.val ≠ b.val := fun h => hxy (congrArg pt (Fin.ext h))
    have hcoord : |pt a 0 - pt b 0| ≤ dist (pt a) (pt b) := by
      rw [dist_eq_norm, ← PiLp.sub_apply, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (pt a - pt b) 0
    have hdiff : 10 ≤ |pt a 0 - pt b 0| := by
      simp only [pt]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have h1 : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    linarith
  have hsep : ∀ p : EuclideanSpace ℝ (Fin 1),
      ((P.filter fun x => dist x p ≤ 4 * (1 : ℝ)).card : ℝ) <
        (P.card : ℝ) / ((doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) + 1) := by
    intro p
    have hle1 : (P.filter fun x => dist x p ≤ 4 * (1 : ℝ)).card ≤ 1 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.1 (by omega : 1 < (P.filter fun x => dist x p ≤ 4 * (1 : ℝ)).card)
      obtain ⟨haP, had⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbP, hbd⟩ := Finset.mem_filter.1 hb
      have h10 := hdist_ge10 a haP b hbP hab
      have htri : dist a b ≤ dist a p + dist b p := by
        simpa [dist_comm p b] using dist_triangle a p b
      linarith
    have hc_le : (doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) ≤ 5 := by
      exact_mod_cast (show doublingConst (EuclideanSpace ℝ (Fin 1)) ≤ 5 ^ 1 from
        euclidean_doublingConst_le 1)
    have h1R : ((P.filter fun x => dist x p ≤ 4 * (1 : ℝ)).card : ℝ) ≤ 1 := by exact_mod_cast hle1
    rw [hPcard, Nat.cast_ofNat]
    have hc1_pos : (0 : ℝ) < (doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ hc1_pos]
    have hprod : ((P.filter fun x => dist x p ≤ 4 * (1 : ℝ)).card : ℝ) *
        ((doublingConst (EuclideanSpace ℝ (Fin 1)) : ℝ) + 1) ≤ 1 * 6 :=
      mul_le_mul h1R (by linarith) hc1_pos.le zero_le_one
    linarith
  have hsp := isSparsePDF_uniformCubePDF (d := 1) (L := 100) (r := 1) (by norm_num) one_pos
  have hPne : P.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨ϱ, h1, h2, h3, h4⟩ := separatorExistence_outer_of_separated (d := 1) le_rfl
    hsp.isSparseMeasure one_pos (by norm_num) P hPne hsep
  rw [Nat.cast_one] at h4
  exact ⟨P, hPcard, hsep, ϱ, h1, h2, h3, h4⟩

/-- Concrete non-degenerate witness for Algorithm 2 (`RingTree.query_eq_filter`): a two-level
ring tree on `3` non-collinear points `{(0, 0), (10, 0), (0, 10)} ⊂ ℝ^2` with search radius `1`,
verified valid and returning the exact FRB answer on every query. -/
theorem witness_ringTree_query_exact :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : RingTree (EuclideanSpace ℝ (Fin 2))),
      P.card = 3 ∧ T.height = 2 ∧ T.IsValid 1 P ∧
      ∀ q : EuclideanSpace ℝ (Fin 2),
        T.query 1 q = by classical exact P.filter fun p => dist p q ≤ 1 := by
  classical
  let p00 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p10 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let p01 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 10]
  have hne01 : p00 ≠ p10 := fun h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; norm_num [p00, p10] at this
  have hne02 : p00 ≠ p01 := fun h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h; norm_num [p00, p01] at this
  have hne12 : p10 ≠ p01 := fun h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; norm_num [p10, p01] at this
  have hd_00_10 : dist p10 p00 = 10 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [p10, p00]
  have hd_00_01 : dist p01 p00 = 10 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [p01, p00]
  have hd_01_10 : dist p01 p10 = Real.sqrt 200 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [p01, p10, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    congr 1; norm_num
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p00, p10, p01}
  let sep1 : RingSeparator (EuclideanSpace ℝ (Fin 2)) := ⟨p00, 4⟩
  let sep2 : RingSeparator (EuclideanSpace ℝ (Fin 2)) := ⟨p10, 4⟩
  let T : RingTree (EuclideanSpace ℝ (Fin 2)) :=
    RingTree.node sep1 (RingTree.leaf {p00})
      (RingTree.node sep2 (RingTree.leaf {p10}) (RingTree.leaf {p01}))
  have hmid1 : sep1.midRadius 1 = 5 := by rw [RingSeparator.midRadius_eq]; norm_num [sep1]
  have hmid2 : sep2.midRadius 1 = 5 := by rw [RingSeparator.midRadius_eq]; norm_num [sep2]
  have hsqrt200 : (5 : ℝ) ≤ Real.sqrt 200 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hval : T.IsValid 1 P := by
    rw [RingTree.isValid_node_iff]
    refine ⟨{p00}, {p10, p01}, ?_, ?_, RingTree.isValid_leaf_iff.2 rfl, ?_⟩
    · intro x
      simp only [P, Finset.mem_insert, Finset.mem_singleton, RingSeparator.mem_innerSet, hmid1]
      constructor
      · rintro rfl; exact ⟨Or.inl rfl, by simp [sep1]⟩
      · rintro ⟨rfl | rfl | rfl, hd⟩
        · rfl
        · exfalso; rw [show sep1.center = p00 from rfl, hd_00_10] at hd; linarith
        · exfalso; rw [show sep1.center = p00 from rfl, hd_00_01] at hd; linarith
    · intro x
      simp only [P, Finset.mem_insert, Finset.mem_singleton, RingSeparator.mem_outerSet, hmid1]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by rw [show sep1.center = p00 from rfl, hd_00_10]; norm_num⟩
        · exact ⟨Or.inr (Or.inr rfl), by rw [show sep1.center = p00 from rfl, hd_00_01]; norm_num⟩
      · rintro ⟨rfl | rfl | rfl, hd⟩
        · exfalso; simp [sep1] at hd; linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rw [RingTree.isValid_node_iff]
      refine ⟨{p10}, {p01}, ?_, ?_, RingTree.isValid_leaf_iff.2 rfl,
        RingTree.isValid_leaf_iff.2 rfl⟩
      · intro x
        simp only [Finset.mem_insert, Finset.mem_singleton, RingSeparator.mem_innerSet, hmid2]
        constructor
        · rintro rfl; exact ⟨Or.inl rfl, by simp [sep2]⟩
        · rintro ⟨rfl | rfl, hd⟩
          · rfl
          · exfalso; rw [show sep2.center = p10 from rfl, hd_01_10] at hd; linarith
      · intro x
        simp only [Finset.mem_insert, Finset.mem_singleton, RingSeparator.mem_outerSet, hmid2]
        constructor
        · rintro rfl
          exact ⟨Or.inr rfl, by rw [show sep2.center = p10 from rfl, hd_01_10]; exact hsqrt200⟩
        · rintro ⟨rfl | rfl, hd⟩
          · exfalso; simp [sep2] at hd; linarith
          · rfl
  refine ⟨P, T, by simp [P, hne01, hne02, hne12], by simp [T], hval,
    fun q => RingTree.query_eq_filter (by norm_num) hval q⟩

end

end Papers.arxiv_2502_13653
