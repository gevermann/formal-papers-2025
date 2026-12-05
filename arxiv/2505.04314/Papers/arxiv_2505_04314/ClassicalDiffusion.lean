module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiping Liu, Heng Zhang, "Monotonic
   normalized heat diffusion for distance-regular graphs with classical parameters of diameter
   $3$", arXiv:2505.04314, https://arxiv.org/abs/2505.04314, DOI:
   https://doi.org/10.1007/s00373-025-02969-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import Papers.arxiv_2505_04314.Antipodal
public import Papers.arxiv_2505_04314.NegativeBase
public import Papers.arxiv_2505_04314.PositiveBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classical Diameter-Three Monotonic Normalized Heat Diffusion and Concrete Witnesses

This module synthesizes the main theorem of Liu and Zhang (`arXiv:2505.04314`) and establishes
concrete finite non-vacuity and sharpness witnesses on canonical `PaperLib` and `Mathlib` graph
families, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_04314.hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three`:
  every distance-regular graph with classical parameters of diameter `3` has the monotonic
  normalized heat diffusion property.
- `Papers.arxiv_2505_04314.hammingThreeThreeArray`,
  `Papers.arxiv_2505_04314.isDistanceRegular_uniformHammingGraph_three_three`,
  `Papers.arxiv_2505_04314.hasClassicalParameters_uniformHammingGraph_three_three`,
  `Papers.arxiv_2505_04314.not_isBipartite_uniformHammingGraph_three_three`,
  `Papers.arxiv_2505_04314.hasMonotonicNormalizedHeatDiffusion_uniformHammingGraph_three_three`:
  non-bipartite Hamming graph $H(3, 3)$ witness with classical parameters $(3, 1, 0, 2)$.
- `Papers.arxiv_2505_04314.johnsonSixThreeArray`,
  `Papers.arxiv_2505_04314.isDistanceRegular_johnsonGraph_fin_six_three`,
  `Papers.arxiv_2505_04314.hasClassicalParameters_johnsonGraph_fin_six_three`,
  `Papers.arxiv_2505_04314.not_isBipartite_johnsonGraph_fin_six_three`,
  `Papers.arxiv_2505_04314.hasMonotonicNormalizedHeatDiffusion_johnsonGraph_fin_six_three`:
  non-bipartite Johnson graph $J(6, 3)$ witness with classical parameters $(3, 1, 1, 3)$,
  exercising the $\beta < 1 + (2 + b)\alpha$ branch.
- `Papers.arxiv_2505_04314.cubeThree_hasClassicalParameters_and_MNHD`,
  `Papers.arxiv_2505_04314.cycleSixArray`,
  `Papers.arxiv_2505_04314.isDistanceRegular_cycleGraph_six`,
  `Papers.arxiv_2505_04314.isAntipodal_cycleGraph_six`,
  `Papers.arxiv_2505_04314.hasMonotonicNormalizedHeatDiffusion_cycleGraph_six`:
  bipartite/antipodal classical witness $Q_3$ (`(3, 1, 0, 1)`) and antipodal non-classical
  diameter-$3$ witness $C_6$.

## Source correspondence (`main.tex`)

- `\label{thm1}` (`L86-88`, `L1207-1209`, `L1471-1473`):
  `hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three`.
- Remark (`L1475-1487`, Tables 6.1–6.2 of Brouwer–Cohen–Neumaier): concrete diameter-$3$
  classical parameter witnesses $H(3, 3)$, $J(6, 3)$, and $Q_3$.
- Section `\label{sec7}` (`L1492-1595`): $C_6$ as a concrete antipodal diameter-$3$ graph lacking
  classical parameters yet satisfying monotonic normalized heat diffusion.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2505_04314

/-! ### 1. Main Theorem: Classical Diameter-3 Graphs Have MNHD -/

/-- **Monotonic normalized heat diffusion for classical diameter-`3` distance-regular graphs**:
every finite simple distance-regular graph with classical parameters `(3, b, α, β)` satisfies the
monotonic normalized heat diffusion property. -/
theorem hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b α β : ℝ} (hG : G.HasClassicalParameters 3 b α β) :
    G.HasMonotonicNormalizedHeatDiffusion := by
  rcases hG.one_le_or_le_neg_two_of_three_le le_rfl with hb | hb
  · exact hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_one_le hG hb
  · exact hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_le_neg_two hG hb

/-! ### 2. Concrete Non-Bipartite Classical Witnesses: $H(3, 3)$ and $J(6, 3)$ -/

/-- Intersection array `(6, 4, 2; 1, 2, 3)` of the Hamming graph $H(3, 3)$. -/
def hammingThreeThreeArray : IntersectionArray 3 where
  b := ![6, 4, 2]
  c := ![1, 2, 3]

private lemma card_neighborSet_uniformHamming_three_three (x : Fin 3 → Fin 3) :
    ((uniformHammingGraph 3 3).neighborSet x).ncard = 6 := by
  rw [ncard_neighborSet]
  exact degree_uniformHammingGraph x

private lemma diam_uniformHamming_three_three :
    (uniformHammingGraph 3 3).diam = 3 := by
  have hle : (uniformHammingGraph 3 3).ediam ≤ 3 := by
    rw [ediam_le_iff]
    intro x y
    rw [edist_uniformHammingGraph]
    exact_mod_cast (hammingDist_le_card_fintype : hammingDist x y ≤ Fintype.card (Fin 3))
  have h01 : (uniformHammingGraph 3 3).edist (fun _ ↦ 0) (fun _ ↦ 1) = 3 := by
    rw [edist_uniformHammingGraph]
    decide
  have hediam : (uniformHammingGraph 3 3).ediam = 3 :=
    le_antisymm hle (h01 ▸ edist_le_ediam)
  rw [diam, hediam, ENat.toNat_ofNat]

private lemma hammingThreeThree_shift_zero (u v : Fin 3 → Fin 3) (j : ℕ) :
    (uniformHammingGraph 3 3).neighborSphereCount u v j =
      (uniformHammingGraph 3 3).neighborSphereCount 0 (fun i ↦ v i - u i) j := by
  let φ : uniformHammingGraph 3 3 ≃g uniformHammingGraph 3 3 :=
    { toFun := fun x i ↦ x i - u i
      invFun := fun y i ↦ y i + u i
      left_inv := fun x ↦ funext fun i ↦ sub_add_cancel (x i) (u i)
      right_inv := fun y ↦ funext fun i ↦ add_sub_cancel_right (y i) (u i)
      map_rel_iff' := fun {x y} ↦ by simp [uniformHammingGraph_adj] }
  have hcnt := φ.neighborSphereCount_eq u v j
  have h0 : φ u = 0 := funext fun i ↦ sub_self (u i)
  have hv : φ v = fun i ↦ v i - u i := rfl
  rw [h0, hv] at hcnt
  exact hcnt.symm

private lemma hammingThreeThree_dist_shift (u v : Fin 3 → Fin 3) :
    (uniformHammingGraph 3 3).dist u v =
      (uniformHammingGraph 3 3).dist 0 (fun i ↦ v i - u i) := by
  rw [dist_uniformHammingGraph, dist_uniformHammingGraph]
  change (Finset.univ.filter fun i : Fin 3 ↦ u i ≠ v i).card =
    (Finset.univ.filter fun i : Fin 3 ↦ (0 : Fin 3) ≠ v i - u i).card
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr ⟨fun h ↦ (sub_eq_zero.mpr h.symm).symm,
    fun h ↦ (sub_eq_zero.mp h.symm).symm⟩

private lemma hammingThreeThree_dist_zero_eq_hammingDist (w : Fin 3 → Fin 3) :
    (uniformHammingGraph 3 3).dist 0 w = hammingDist (0 : Fin 3 → Fin 3) w :=
  dist_uniformHammingGraph 0 w

private lemma hammingThreeThree_neighborSphereCount_zero (w : Fin 3 → Fin 3) (j : ℕ) :
    (uniformHammingGraph 3 3).neighborSphereCount 0 w j =
      (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦
        (uniformHammingGraph 3 3).Adj w x ∧ hammingDist (0 : Fin 3 → Fin 3) x = j).card := by
  have hconn := connected_uniformHammingGraph 3 (q := 3) (by decide)
  rw [neighborSphereCount_eq_card_neighborSphereFinset]
  have hset : (uniformHammingGraph 3 3).neighborSphereFinset 0 w j =
      Finset.univ.filter fun x : Fin 3 → Fin 3 ↦
        (uniformHammingGraph 3 3).Adj w x ∧ hammingDist (0 : Fin 3 → Fin 3) x = j := by
    ext x
    rw [hconn.mem_neighborSphereFinset_iff, Finset.mem_filter,
      eq_true (Finset.mem_univ x), true_and, hammingThreeThree_dist_zero_eq_hammingDist]
  rw [hset]

private lemma hammingThreeThree_c_b_check :
    ∀ w : Fin 3 → Fin 3,
      (hammingDist (0 : Fin 3 → Fin 3) w = 1 →
        (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦
          (uniformHammingGraph 3 3).Adj w x ∧ hammingDist (0 : Fin 3 → Fin 3) x = 0).card = 1 ∧
        (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦
          (uniformHammingGraph 3 3).Adj w x ∧ hammingDist (0 : Fin 3 → Fin 3) x = 2).card = 4) ∧
      (hammingDist (0 : Fin 3 → Fin 3) w = 2 →
        (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦
          (uniformHammingGraph 3 3).Adj w x ∧ hammingDist (0 : Fin 3 → Fin 3) x = 1).card = 2 ∧
        (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦
          (uniformHammingGraph 3 3).Adj w x ∧ hammingDist (0 : Fin 3 → Fin 3) x = 3).card = 2) ∧
      (hammingDist (0 : Fin 3 → Fin 3) w = 3 →
        (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦
          (uniformHammingGraph 3 3).Adj w x ∧ hammingDist (0 : Fin 3 → Fin 3) x = 2).card = 3) ∧
      (hammingDist (0 : Fin 3 → Fin 3) w = 0 →
        (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦
          (uniformHammingGraph 3 3).Adj w x ∧ hammingDist (0 : Fin 3 → Fin 3) x = 1).card = 6) := by
  decide

/-- Positive non-bipartite witness: the Hamming graph $H(3, 3)$ (`uniformHammingGraph 3 3`) is
distance-regular of valency `6`, diameter `3`, and intersection array `(6, 4, 2; 1, 2, 3)`. -/
theorem isDistanceRegular_uniformHammingGraph_three_three :
    (uniformHammingGraph 3 3).IsDistanceRegular 6 3 hammingThreeThreeArray := by
  refine ⟨connected_uniformHammingGraph 3 (q := 3) (by decide),
    card_neighborSet_uniformHamming_three_three, diam_uniformHamming_three_three, ?_, ?_⟩
  · intro u v i huv
    rw [hammingThreeThree_shift_zero, hammingThreeThree_neighborSphereCount_zero]
    rw [hammingThreeThree_dist_shift, hammingThreeThree_dist_zero_eq_hammingDist] at huv
    set w : Fin 3 → Fin 3 := fun j ↦ v j - u j
    have hc := hammingThreeThree_c_b_check w
    fin_cases i
    · exact (hc.1 huv).1
    · exact (hc.2.1 huv).1
    · exact hc.2.2.1 huv
  · intro u v i huv
    rw [hammingThreeThree_shift_zero, hammingThreeThree_neighborSphereCount_zero]
    rw [hammingThreeThree_dist_shift, hammingThreeThree_dist_zero_eq_hammingDist] at huv
    set w : Fin 3 → Fin 3 := fun j ↦ v j - u j
    have hc := hammingThreeThree_c_b_check w
    fin_cases i
    · exact hc.2.2.2 huv
    · exact (hc.1 huv).2
    · exact (hc.2.1 huv).2

/-- Positive non-bipartite witness: $H(3, 3)$ has classical parameters `(3, 1, 0, 2)`. -/
theorem hasClassicalParameters_uniformHammingGraph_three_three :
    (uniformHammingGraph 3 3).HasClassicalParameters 3 1 0 2 := by
  have hb0 : hammingThreeThreeArray.b 0 = 6 := rfl
  have hb1 : hammingThreeThreeArray.b 1 = 4 := rfl
  have hb2 : hammingThreeThreeArray.b 2 = 2 := rfl
  have hc0 : hammingThreeThreeArray.c 0 = 1 := rfl
  have hc1 : hammingThreeThreeArray.c 1 = 2 := rfl
  have hc2 : hammingThreeThreeArray.c 2 = 3 := rfl
  rw [hasClassicalParameters_iff]
  refine ⟨6, hammingThreeThreeArray, isDistanceRegular_uniformHammingGraph_three_three, ?_⟩
  rw [isClassicalParameterArray_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;>
      norm_num [hb0, hb1, hb2, classicalIntersectionB_def, gaussianBinomOne_two,
        gaussianBinomOne_three]
  · fin_cases i <;>
      norm_num [hc0, hc1, hc2, classicalIntersectionC_def, gaussianBinomOne_two,
        gaussianBinomOne_three]

/-- The Hamming graph $H(3, 3)$ is not bipartite (containing a triangle on vertices differing only
in coordinate `0`). -/
theorem not_isBipartite_uniformHammingGraph_three_three :
    ¬ (uniformHammingGraph 3 3).IsBipartite := by
  rintro ⟨c⟩
  let v0 : Fin 3 → Fin 3 := ![0, 0, 0]
  let v1 : Fin 3 → Fin 3 := ![1, 0, 0]
  let v2 : Fin 3 → Fin 3 := ![2, 0, 0]
  have h01 : (uniformHammingGraph 3 3).Adj v0 v1 := by decide
  have h02 : (uniformHammingGraph 3 3).Adj v0 v2 := by decide
  have h12 : (uniformHammingGraph 3 3).Adj v1 v2 := by decide
  have hc01 := c.valid h01
  have hc02 := c.valid h02
  have hc12 := c.valid h12
  have h0 := Fin.isLt (c v0)
  have h1 := Fin.isLt (c v1)
  have h2 := Fin.isLt (c v2)
  omega

/-- Non-bipartite classical witness: $H(3, 3)$ has monotonic normalized heat diffusion. -/
theorem hasMonotonicNormalizedHeatDiffusion_uniformHammingGraph_three_three :
    (uniformHammingGraph 3 3).HasMonotonicNormalizedHeatDiffusion :=
  hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three
    hasClassicalParameters_uniformHammingGraph_three_three

/-- Intersection array `(9, 4, 1; 1, 4, 9)` of the Johnson graph $J(6, 3)$. -/
def johnsonSixThreeArray : IntersectionArray 3 where
  b := ![9, 4, 1]
  c := ![1, 4, 9]

private def j0 : {s : Finset (Fin 6) // s.card = 3} := ⟨{0, 1, 2}, by decide⟩
private def j1 : {s : Finset (Fin 6) // s.card = 3} := ⟨{0, 1, 3}, by decide⟩
private def j2 : {s : Finset (Fin 6) // s.card = 3} := ⟨{0, 3, 4}, by decide⟩
private def j3 : {s : Finset (Fin 6) // s.card = 3} := ⟨{3, 4, 5}, by decide⟩

private lemma johnson_six_three_deg (s : {s : Finset (Fin 6) // s.card = 3}) :
    ((johnsonGraph (Fin 6) 3).neighborSet s).ncard = 9 := by
  have hdt := isDistanceTransitive_johnsonGraph (V := Fin 6) (r := 3) (by decide)
  obtain ⟨φ, hφ⟩ := hdt.exists_iso_apply_eq j0 s
  have himg : (johnsonGraph (Fin 6) 3).neighborSet s =
      φ '' (johnsonGraph (Fin 6) 3).neighborSet j0 := by
    rw [φ.image_neighborSet, hφ]
  rw [himg, Set.ncard_image_of_injective _ φ.injective]
  have hset : (johnsonGraph (Fin 6) 3).neighborSet j0 =
      ((Finset.univ.filter fun t : {s : Finset (Fin 6) // s.card = 3} ↦
        (johnsonGraph (Fin 6) 3).Adj j0 t) : Finset _) := by
    ext t; simp
  have hcard : (Finset.univ.filter fun t : {s : Finset (Fin 6) // s.card = 3} ↦
      (johnsonGraph (Fin 6) 3).Adj j0 t).card = 9 := by decide
  rw [hset, Set.ncard_coe_finset, hcard]

private lemma johnson_six_three_dist_val :
    (johnsonGraph (Fin 6) 3).dist j0 j0 = 0 ∧
      (johnsonGraph (Fin 6) 3).dist j0 j1 = 1 ∧
      (johnsonGraph (Fin 6) 3).dist j0 j2 = 2 ∧
      (johnsonGraph (Fin 6) 3).dist j0 j3 = 3 := by
  refine ⟨SimpleGraph.dist_self, ?_, ?_, ?_⟩
  · rw [dist_johnsonGraph]; decide
  · rw [dist_johnsonGraph]; decide
  · rw [dist_johnsonGraph]; decide

private lemma johnson_six_three_sphere_eq_of_dist (k : ℕ) {u v : {s : Finset (Fin 6) // s.card = 3}}
    {j' : {s : Finset (Fin 6) // s.card = 3}}
    (huv : (johnsonGraph (Fin 6) 3).dist u v = k)
    (hj' : (johnsonGraph (Fin 6) 3).dist j0 j' = k) (m : ℕ) :
    (johnsonGraph (Fin 6) 3).neighborSphereCount u v m =
      (johnsonGraph (Fin 6) 3).neighborSphereCount j0 j' m := by
  have hdt := isDistanceTransitive_johnsonGraph (V := Fin 6) (r := 3) (by decide)
  have hedist : (johnsonGraph (Fin 6) 3).edist u v = (johnsonGraph (Fin 6) 3).edist j0 j' := by
    rw [← (hdt.connected u v).coe_dist_eq_edist, ← (hdt.connected j0 j').coe_dist_eq_edist,
      huv, hj']
  obtain ⟨φ, hφu, hφv⟩ := hdt.2 hedist
  have hcnt := φ.neighborSphereCount_eq u v m
  rw [hφu, hφv] at hcnt
  exact hcnt.symm

private lemma johnson_six_three_neighborSphereCount_j0 (t : {s : Finset (Fin 6) // s.card = 3})
    (m : ℕ) :
    (johnsonGraph (Fin 6) 3).neighborSphereCount j0 t m =
      (Finset.univ.filter fun w : {s : Finset (Fin 6) // s.card = 3} ↦
        (johnsonGraph (Fin 6) 3).Adj t w ∧ 3 - (j0.1 ∩ w.1).card = m).card := by
  have hconn := connected_johnsonGraph (V := Fin 6) (r := 3) (by decide)
  rw [neighborSphereCount_eq_card_neighborSphereFinset]
  congr 1
  ext w
  rw [hconn.mem_neighborSphereFinset_iff, Finset.mem_filter, eq_true (Finset.mem_univ w),
    true_and, dist_johnsonGraph]

/-- Positive non-bipartite witness: the Johnson graph $J(6, 3)$ is distance-regular of valency
`9`, diameter `3`, and intersection array `(9, 4, 1; 1, 4, 9)`. -/
theorem isDistanceRegular_johnsonGraph_fin_six_three :
    (johnsonGraph (Fin 6) 3).IsDistanceRegular 9 3 johnsonSixThreeArray := by
  have hconn := connected_johnsonGraph (V := Fin 6) (r := 3) (by decide)
  refine ⟨hconn, johnson_six_three_deg, diam_johnsonGraph_fin_six_three, ?_, ?_⟩
  · intro u v i huv
    fin_cases i
    · rw [johnson_six_three_sphere_eq_of_dist 1 huv johnson_six_three_dist_val.2.1 0,
        johnson_six_three_neighborSphereCount_j0]
      decide
    · rw [johnson_six_three_sphere_eq_of_dist 2 huv johnson_six_three_dist_val.2.2.1 1,
        johnson_six_three_neighborSphereCount_j0]
      decide
    · rw [johnson_six_three_sphere_eq_of_dist 3 huv johnson_six_three_dist_val.2.2.2 2,
        johnson_six_three_neighborSphereCount_j0]
      decide
  · intro u v i huv
    fin_cases i
    · rw [johnson_six_three_sphere_eq_of_dist 0 huv johnson_six_three_dist_val.1 1,
        johnson_six_three_neighborSphereCount_j0]
      decide
    · rw [johnson_six_three_sphere_eq_of_dist 1 huv johnson_six_three_dist_val.2.1 2,
        johnson_six_three_neighborSphereCount_j0]
      decide
    · rw [johnson_six_three_sphere_eq_of_dist 2 huv johnson_six_three_dist_val.2.2.1 3,
        johnson_six_three_neighborSphereCount_j0]
      decide

/-- Positive non-bipartite witness: $J(6, 3)$ has classical parameters `(3, 1, 1, 3)`
(exercising the $\beta < 1 + (2 + b)\alpha$ regime since $3 < 1 + 3 \cdot 1 = 4$). -/
theorem hasClassicalParameters_johnsonGraph_fin_six_three :
    (johnsonGraph (Fin 6) 3).HasClassicalParameters 3 1 1 3 := by
  have hb0 : johnsonSixThreeArray.b 0 = 9 := rfl
  have hb1 : johnsonSixThreeArray.b 1 = 4 := rfl
  have hb2 : johnsonSixThreeArray.b 2 = 1 := rfl
  have hc0 : johnsonSixThreeArray.c 0 = 1 := rfl
  have hc1 : johnsonSixThreeArray.c 1 = 4 := rfl
  have hc2 : johnsonSixThreeArray.c 2 = 9 := rfl
  rw [hasClassicalParameters_iff]
  refine ⟨9, johnsonSixThreeArray, isDistanceRegular_johnsonGraph_fin_six_three, ?_⟩
  rw [isClassicalParameterArray_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;>
      norm_num [hb0, hb1, hb2, classicalIntersectionB_def, gaussianBinomOne_two,
        gaussianBinomOne_three]
  · fin_cases i <;>
      norm_num [hc0, hc1, hc2, classicalIntersectionC_def, gaussianBinomOne_two,
        gaussianBinomOne_three]

/-- The Johnson graph $J(6, 3)$ is not bipartite (containing a triangle on `{0, 1, 2}`,
`{0, 1, 3}`, `{0, 1, 4}`). -/
theorem not_isBipartite_johnsonGraph_fin_six_three :
    ¬ (johnsonGraph (Fin 6) 3).IsBipartite := by
  rintro ⟨c⟩
  let a1 : {s : Finset (Fin 6) // s.card = 3} := ⟨{0, 1, 2}, by decide⟩
  let a2 : {s : Finset (Fin 6) // s.card = 3} := ⟨{0, 1, 3}, by decide⟩
  let a3 : {s : Finset (Fin 6) // s.card = 3} := ⟨{0, 1, 4}, by decide⟩
  have h12 : (johnsonGraph (Fin 6) 3).Adj a1 a2 := by decide
  have h13 : (johnsonGraph (Fin 6) 3).Adj a1 a3 := by decide
  have h23 : (johnsonGraph (Fin 6) 3).Adj a2 a3 := by decide
  have hc12 := c.valid h12
  have hc13 := c.valid h13
  have hc23 := c.valid h23
  have h1 := Fin.isLt (c a1)
  have h2 := Fin.isLt (c a2)
  have h3 := Fin.isLt (c a3)
  omega

/-- Non-bipartite classical witness in the $\beta < 1 + (2 + b)\alpha$ regime: $J(6, 3)$ has
monotonic normalized heat diffusion. -/
theorem hasMonotonicNormalizedHeatDiffusion_johnsonGraph_fin_six_three :
    (johnsonGraph (Fin 6) 3).HasMonotonicNormalizedHeatDiffusion :=
  hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three
    hasClassicalParameters_johnsonGraph_fin_six_three

/-! ### 3. Cube Graph $Q_3$ and Antipodal Non-Classical Witness $C_6$ -/

/-- Bipartite and antipodal classical diameter-`3` witness: `cubeThreeGraph` has classical
parameters `(3, 1, 0, 1)` and monotonic normalized heat diffusion. -/
theorem cubeThree_hasClassicalParameters_and_MNHD :
    cubeThreeGraph.HasClassicalParameters 3 1 0 1 ∧
      cubeThreeGraph.HasMonotonicNormalizedHeatDiffusion :=
  ⟨hasClassicalParameters_cubeThreeGraph,
    hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three
      hasClassicalParameters_cubeThreeGraph⟩

/-- Intersection array `(2, 1, 1; 1, 1, 2)` of the $6$-cycle `cycleGraph 6`. -/
def cycleSixArray : IntersectionArray 3 where
  b := ![2, 1, 1]
  c := ![1, 1, 2]

private lemma edist_cycleGraph_six (u v : Fin 6) :
    (cycleGraph 6).edist u v =
      if u = v then 0 else if (cycleGraph 6).Adj u v then 1 else
      if (cycleGraph 6).Adj u (v + 1) ∨ (cycleGraph 6).Adj u (v - 1) then 2 else 3 := by
  have hstep : ∀ x y : Fin 6,
      (cycleGraph 6).edist x y ≤
        if x = y then 0 else if (cycleGraph 6).Adj x y then 1 else
        if (cycleGraph 6).Adj x (y + 1) ∨ (cycleGraph 6).Adj x (y - 1) then 2 else 3 := by
    intro x y
    by_cases h0 : x = y
    · subst h0; simp
    · by_cases h1 : (cycleGraph 6).Adj x y
      · simp only [h0, ↓reduceIte, h1]
        exact_mod_cast (Walk.cons h1 Walk.nil).edist_le
      · by_cases h2 : (cycleGraph 6).Adj x (y + 1) ∨ (cycleGraph 6).Adj x (y - 1)
        · simp only [h0, ↓reduceIte, h1, h2]
          rcases h2 with ha | ha
          · have hb : (cycleGraph 6).Adj (y + 1) y := by
              fin_cases y <;> decide
            exact_mod_cast (Walk.cons ha (Walk.cons hb Walk.nil)).edist_le
          · have hb : (cycleGraph 6).Adj (y - 1) y := by
              fin_cases y <;> decide
            exact_mod_cast (Walk.cons ha (Walk.cons hb Walk.nil)).edist_le
        · simp only [h0, ↓reduceIte, h1, h2]
          have h3 : y = x + 3 := by
            fin_cases x <;> fin_cases y <;> revert h0 h1 h2 <;> decide
          have ha : (cycleGraph 6).Adj x (x + 1) := by fin_cases x <;> decide
          have hb : (cycleGraph 6).Adj (x + 1) (x + 2) := by fin_cases x <;> decide
          have hc : (cycleGraph 6).Adj (x + 2) (x + 3) := by fin_cases x <;> decide
          rw [h3]
          exact_mod_cast (Walk.cons ha (Walk.cons hb (Walk.cons hc Walk.nil))).edist_le
  have hconn : (cycleGraph 6).Connected := connected_cycleGraph_add_one (n := 5)
  refine le_antisymm (hstep u v) ?_
  by_contra! hlt
  rcases (hconn u v).exists_walk_length_eq_dist with ⟨p, hp⟩
  have hcoe := (hconn u v).coe_dist_eq_edist
  rw [← hp] at hcoe
  by_cases h0 : u = v
  · subst h0; simp at hlt
  · by_cases h1 : (cycleGraph 6).Adj u v
    · simp only [h0, ↓reduceIte, h1] at hlt
      have hlen0 : p.length = 0 := by
        rw [← hcoe] at hlt; exact_mod_cast (Nat.lt_one_iff.mp (Nat.cast_lt.mp hlt))
      exact h0 (Walk.eq_of_length_eq_zero hlen0)
    · by_cases h2 : (cycleGraph 6).Adj u (v + 1) ∨ (cycleGraph 6).Adj u (v - 1)
      · simp only [h0, ↓reduceIte, h1, h2] at hlt
        have hlen : p.length < 2 := by rw [← hcoe] at hlt; exact_mod_cast hlt
        cases p with
        | nil => exact h0 rfl
        | cons has q =>
          cases q with
          | nil => exact h1 has
          | cons _ _ => simp at hlen
      · simp only [h0, ↓reduceIte, h1, h2] at hlt
        have hlen : p.length < 3 := by rw [← hcoe] at hlt; exact_mod_cast hlt
        cases p with
        | nil => exact h0 rfl
        | @cons _ w _ haw q =>
          cases q with
          | nil => exact h1 haw
          | @cons _ w' _ hww' r =>
            cases r with
            | nil =>
              clear hp hcoe hlen hlt hstep
              have hbad : (cycleGraph 6).Adj u (v + 1) ∨ (cycleGraph 6).Adj u (v - 1) := by
                fin_cases u <;> fin_cases v <;> fin_cases w <;> revert haw hww' <;> decide
              exact h2 hbad
            | cons h' r' =>
              have hlen' : (Walk.cons haw (Walk.cons hww' (Walk.cons h' r'))).length =
                  r'.length + 3 := by simp [Walk.length_cons, Nat.add_assoc]
              omega

private lemma dist_cycleGraph_six (u v : Fin 6) :
    (cycleGraph 6).dist u v =
      if u = v then 0 else if (cycleGraph 6).Adj u v then 1 else
      if (cycleGraph 6).Adj u (v + 1) ∨ (cycleGraph 6).Adj u (v - 1) then 2 else 3 := by
  have hcoe := (connected_cycleGraph_add_one (n := 5) u v).coe_dist_eq_edist
  rw [edist_cycleGraph_six] at hcoe
  split_ifs <;> simp_all only [↓reduceIte, Nat.cast_eq_zero] <;>
    exact_mod_cast hcoe

/-- Positive witness: `cycleGraph 6` is distance-regular of valency `2`, diameter `3`, and
intersection array `(2, 1, 1; 1, 1, 2)`. -/
theorem isDistanceRegular_cycleGraph_six :
    (cycleGraph 6).IsDistanceRegular 2 3 cycleSixArray := by
  have hconn : (cycleGraph 6).Connected := connected_cycleGraph_add_one (n := 5)
  have hdiam : (cycleGraph 6).diam = 3 := by
    have hed : ∀ u v : Fin 6, (cycleGraph 6).edist u v ≤ 3 := fun u v ↦ by
      rw [edist_cycleGraph_six]; split_ifs <;> decide
    have he3 : (cycleGraph 6).edist (0 : Fin 6) 3 = 3 := by
      rw [edist_cycleGraph_six]; decide
    have hediam : (cycleGraph 6).ediam = 3 := le_antisymm (ediam_le_of_edist_le hed)
      (he3 ▸ edist_le_ediam)
    rw [diam, hediam, ENat.toNat_ofNat]
  refine ⟨hconn, fun v ↦ ?_, hdiam, ?_, ?_⟩
  · rw [ncard_neighborSet]
    exact cycleGraph_degree_three_le (n := 3)
  · intro u v i huv
    rw [neighborSphereCount_eq_card_neighborSphereFinset]
    have hsp : (cycleGraph 6).neighborSphereFinset u v i.val =
        Finset.univ.filter fun w : Fin 6 ↦
          (cycleGraph 6).Adj v w ∧ (cycleGraph 6).dist u w = i.val := by
      ext w
      rw [hconn.mem_neighborSphereFinset_iff, Finset.mem_filter,
        eq_true (Finset.mem_univ w), true_and]
    rw [hsp]
    simp_rw [dist_cycleGraph_six] at huv ⊢
    fin_cases i <;> fin_cases u <;> fin_cases v <;> revert huv <;> decide
  · intro u v i huv
    rw [neighborSphereCount_eq_card_neighborSphereFinset]
    have hsp : (cycleGraph 6).neighborSphereFinset u v (i.val + 1) =
        Finset.univ.filter fun w : Fin 6 ↦
          (cycleGraph 6).Adj v w ∧ (cycleGraph 6).dist u w = i.val + 1 := by
      ext w
      rw [hconn.mem_neighborSphereFinset_iff, Finset.mem_filter,
        eq_true (Finset.mem_univ w), true_and]
    rw [hsp]
    simp_rw [dist_cycleGraph_six] at huv ⊢
    fin_cases i <;> fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- `cycleGraph 6` is antipodal of diameter `3` (without classical parameters). -/
theorem isAntipodal_cycleGraph_six : (cycleGraph 6).IsAntipodal :=
  (isAntipodal_iff_bVal_two_eq_one_and_cVal_three_eq isDistanceRegular_cycleGraph_six).mpr
    ⟨by decide, by decide⟩

/-- Non-classical antipodal diameter-`3` witness: `cycleGraph 6` has no classical parameters for
any `(b, α, β)`, yet satisfies monotonic normalized heat diffusion. -/
theorem hasMonotonicNormalizedHeatDiffusion_cycleGraph_six :
    (∀ b α β : ℝ, ¬ (cycleGraph 6).HasClassicalParameters 3 b α β) ∧
      (cycleGraph 6).HasMonotonicNormalizedHeatDiffusion :=
  ⟨not_hasClassicalParameters_cycleGraph_six,
    hasMonotonicNormalizedHeatDiffusion_of_isAntipodal_diam_three
      isDistanceRegular_cycleGraph_six isAntipodal_cycleGraph_six⟩

end Papers.arxiv_2505_04314
