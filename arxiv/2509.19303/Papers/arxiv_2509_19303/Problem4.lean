module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Bajnok, "Report on the 63rd Annual
   International Mathematical Olympiad", arXiv:2509.19303 (v1),
   https://arxiv.org/abs/2509.19303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Basic

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
import Mathlib.Geometry.Euclidean.Congruence
import Mathlib.Geometry.Euclidean.Similarity
import Mathlib.Geometry.Euclidean.Sphere.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IMO 2022 Problem 4

Formalization under standard Lean axioms of Problem 4 from Béla Bajnok, *Report on the 63rd
Annual International Mathematical Olympiad* (`arXiv:2509.19303v1`, `IMO2022toMathMag.tex`,
lines 141–156, and `Pentagon.pdf`).

## Problem Statement

Let `ABCDE` be a convex pentagon in a 2D Euclidean space such that `dist B C = dist D E`. Assume
that there is a point `T` inside `ABCDE` (`T ∈ interior (convexHull ℝ {A, B, C, D, E})`) with
`dist T B = dist T D`, `dist T C = dist T E`, and `∠ A B T = ∠ T E A`. Let line `AB` intersect
lines `CD` and `CT` at points `P` and `Q`, respectively, with `P, B, A, Q` occurring on their
line in that order. Let line `AE` intersect lines `CD` and `DT` at points `R` and `S`,
respectively, with `R, E, A, S` occurring on their line in that order. Then `P, S, Q, R` are
cospherical.

## Main Declarations

- `Papers.arxiv_2509_19303.IsConvexPentagon`: Convexity predicate for pentagon `ABCDE` via
  strict same-side conditions along all five cyclic edges.
- `Papers.arxiv_2509_19303.affineConvexHull`: Basepoint-free convex hull in a real affine
  space, coinciding with `convexHull ℝ` (`affineConvexHull_eq_convexHull`) on vector spaces.
- `Papers.arxiv_2509_19303.sSameSide_of_mem_interior_convexHull`: Any point `T` in the interior
  of `convexHull ℝ {A, B, C, D, E}` lies strictly on the same side of each edge line as the
  remaining vertices.
- `Papers.arxiv_2509_19303.imo2022_p4_affine`: General Euclidean affine space formulation.
- `Papers.arxiv_2509_19303.imo2022_p4`: Main theorem proving
  `EuclideanGeometry.Cospherical ({P, S, Q, R} : Set Pt)`.
- `Papers.arxiv_2509_19303.imo2022_p4_witness`: Concrete witness in `EuclideanSpace ℝ (Fin 2)`
  simultaneously instantiating all hypotheses and the conclusion of `imo2022_p4`.

## Source Correspondence

- `IMO2022toMathMag.tex` (lines 141–144): Problem 4 statement (`IsConvexPentagon`, `imo2022_p4`).
- `IMO2022toMathMag.tex` (lines 145–146): Triangle congruence `![B, C, T] ≅ ![D, E, T]` and
  equality `∠ C T B = ∠ E T D`.
- `IMO2022toMathMag.tex` (lines 153–154): Supplementary angles `∠ B T Q = ∠ S T E`, similarity
  `![Q, B, T] ∼ ![S, E, T]`, and power-of-a-point cosphericality `Cospherical ({C, Q, D, S})`.
- `IMO2022toMathMag.tex` (lines 154–156) & `Pentagon.pdf`: Oriented angle chase showing opposite
  orientations of `![Q, B, T]` and `![S, E, T]` (`∡ B Q T = - ∡ E S T`) and concluding
  `Cospherical ({P, S, Q, R})`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19303

open scoped Affine EuclideanGeometry Real

/-- A pentagon `ABCDE` in a real affine space is convex if for each cyclic shift
`(X₀, X₁, X₂, X₃, X₄)` of `![A, B, C, D, E]`, the edge endpoints `X₀` and `X₁` are distinct and
the remaining three vertices `X₂, X₃, X₄` lie strictly on the same side of `line[ℝ, X₀, X₁]`. -/
@[expose]
def IsConvexPentagon {V Pt : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    (A B C D E : Pt) : Prop :=
  let v : Fin 5 → Pt := ![A, B, C, D, E]
  ∀ i : Fin 5,
    v i ≠ v (i + 1) ∧
      line[ℝ, v i, v (i + 1)].SSameSide (v (i + 2)) (v (i + 3)) ∧
      line[ℝ, v i, v (i + 1)].SSameSide (v (i + 2)) (v (i + 4))

/-- Definitional unfolding of `IsConvexPentagon`. -/
theorem isConvexPentagon_def {V Pt : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    (A B C D E : Pt) :
    IsConvexPentagon A B C D E ↔
      ∀ i : Fin 5,
        ![A, B, C, D, E] i ≠ ![A, B, C, D, E] (i + 1) ∧
          line[ℝ, ![A, B, C, D, E] i, ![A, B, C, D, E] (i + 1)].SSameSide
            (![A, B, C, D, E] (i + 2)) (![A, B, C, D, E] (i + 3)) ∧
          line[ℝ, ![A, B, C, D, E] i, ![A, B, C, D, E] (i + 1)].SSameSide
            (![A, B, C, D, E] (i + 2)) (![A, B, C, D, E] (i + 4)) := by
  rfl

/-- Reversing the cyclic order of vertices of a convex pentagon preserves convexity. -/
theorem IsConvexPentagon.symm_rev {V Pt : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {A B C D E : Pt} (hconv : IsConvexPentagon A B C D E) :
    IsConvexPentagon A E D C B := by
  rw [isConvexPentagon_def] at hconv ⊢
  intro i
  fin_cases i
  · obtain ⟨hne, h1, h2⟩ := hconv 4
    refine ⟨hne.symm, ?_, ?_⟩
    · rw [Set.pair_comm]
      exact h2.symm.trans h1
    · rw [Set.pair_comm]
      exact h2.symm
  · obtain ⟨hne, h1, h2⟩ := hconv 3
    refine ⟨hne.symm, ?_, ?_⟩
    · rw [Set.pair_comm]
      exact h2.symm.trans h1
    · rw [Set.pair_comm]
      exact h2.symm
  · obtain ⟨hne, h1, h2⟩ := hconv 2
    refine ⟨hne.symm, ?_, ?_⟩
    · rw [Set.pair_comm]
      exact h2.symm.trans h1
    · rw [Set.pair_comm]
      exact h2.symm
  · obtain ⟨hne, h1, h2⟩ := hconv 1
    refine ⟨hne.symm, ?_, ?_⟩
    · rw [Set.pair_comm]
      exact h2.symm.trans h1
    · rw [Set.pair_comm]
      exact h2.symm
  · obtain ⟨hne, h1, h2⟩ := hconv 0
    refine ⟨hne.symm, ?_, ?_⟩
    · rw [Set.pair_comm]
      exact h2.symm.trans h1
    · rw [Set.pair_comm]
      exact h2.symm

private lemma IsConvexPentagon.sSameSide_any {V Pt : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {A B C D E : Pt} (hconv : IsConvexPentagon A B C D E) (i : Fin 5)
    {j k : Fin 5} (hj0 : j ≠ i) (hj1 : j ≠ i + 1) (hk0 : k ≠ i) (hk1 : k ≠ i + 1) :
    line[ℝ, ![A, B, C, D, E] i, ![A, B, C, D, E] (i + 1)].SSameSide
      (![A, B, C, D, E] j) (![A, B, C, D, E] k) := by
  let v : Fin 5 → Pt := ![A, B, C, D, E]
  obtain ⟨_, h1, h2⟩ := (isConvexPentagon_def A B C D E).mp hconv i
  have h23 : line[ℝ, v i, v (i + 1)].SSameSide (v (i + 2)) (v (i + 3)) := h1
  have h24 : line[ℝ, v i, v (i + 1)].SSameSide (v (i + 2)) (v (i + 4)) := h2
  have hmem : ∀ m : Fin 5, m ≠ i → m ≠ i + 1 →
      line[ℝ, v i, v (i + 1)].SSameSide (v (i + 2)) (v m) := by
    intro m hm0 hm1
    have hcases : m = i + 2 ∨ m = i + 3 ∨ m = i + 4 := by
      fin_cases i <;> fin_cases m <;> simp_all
    rcases hcases with rfl | rfl | rfl
    · exact h23.trans h23.symm
    · exact h23
    · exact h24
  exact (hmem j hj0 hj1).symm.trans (hmem k hk0 hk1)

private lemma IsConvexPentagon.notMem_edge {V Pt : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {A B C D E : Pt} (hconv : IsConvexPentagon A B C D E) (i j : Fin 5)
    (hj0 : j ≠ i) (hj1 : j ≠ i + 1) :
    ![A, B, C, D, E] j ∉ line[ℝ, ![A, B, C, D, E] i, ![A, B, C, D, E] (i + 1)] :=
  (hconv.sSameSide_any i hj0 hj1 hj0 hj1).left_notMem

private lemma IsConvexPentagon.pairwise_ne {V Pt : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {A B C D E : Pt} (hconv : IsConvexPentagon A B C D E) {i j : Fin 5} (hij : i ≠ j) :
    ![A, B, C, D, E] i ≠ ![A, B, C, D, E] j := by
  intro heq
  have hnot := hconv.notMem_edge i j hij.symm (by
    intro h
    rw [h] at heq
    exact ((isConvexPentagon_def A B C D E).mp hconv i).1 heq)
  exact hnot (heq ▸ left_mem_affineSpan_pair ℝ _ _)

/-- The affine convex hull of a set `s` in a real affine space `Pt` consists of all finite
affine combinations of points of `s` with nonnegative weights summing to `1`. -/
@[expose]
def affineConvexHull {V Pt : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    (s : Set Pt) : Set Pt :=
  { p | ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → Pt),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ s) ∧ p = Finset.univ.affineCombination ℝ z w }

/-- On a real vector space, `affineConvexHull` coincides with Mathlib's `convexHull ℝ`. -/
theorem affineConvexHull_eq_convexHull {Pt : Type*} [AddCommGroup Pt] [Module ℝ Pt]
    (s : Set Pt) : affineConvexHull s = convexHull ℝ s := by
  ext p
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
    refine ⟨ι, inferInstance, w, z, hw0, hw1, hz, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination z w hw1]
  · rintro ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
    refine ⟨ι, inferInstance, w, z, hw0, hw1, hz, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination z w hw1]

private lemma wSameSide_affineConvexHull {V Pt : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {s : AffineSubspace ℝ Pt} {x q : Pt} (hx : x ∉ s) (hq : q ∈ s)
    {Aset : Set Pt} (hA : ∀ y ∈ Aset, s.WSameSide x y)
    {p : Pt} (hp : p ∈ affineConvexHull Aset) :
    s.WSameSide x p := by
  classical
  rcases hp with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
  have hxp : x -ᵥ q ≠ 0 := vsub_ne_zero.2 (ne_of_mem_of_not_mem hq hx).symm
  have hex : ∀ j : ι, ∃ p' ∈ s, ∃ c : ℝ, 0 ≤ c ∧ z j -ᵥ p' = c • (x -ᵥ q) := by
    intro j
    have hj := hA (z j) (hz j)
    rw [AffineSubspace.wSameSide_iff_exists_left hq, or_iff_right hx] at hj
    obtain ⟨p', hp', hr⟩ := hj
    obtain ⟨c, hc, hvec⟩ := hr.exists_nonneg_left hxp
    exact ⟨p', hp', c, hc, hvec.symm⟩
  choose pf hpf cf hcf hvec using hex
  have hpf_mem : Finset.univ.affineCombination ℝ pf w ∈ s := by
    have hmem : Finset.univ.affineCombination ℝ pf w ∈ affineSpan ℝ (Set.range pf) :=
      affineCombination_mem_affineSpan hw1 pf
    exact (affineSpan_le.2 (Set.range_subset_iff.2 hpf)) hmem
  refine ⟨q, hq, Finset.univ.affineCombination ℝ pf w, hpf_mem, ?_⟩
  rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one w z hw1 q,
    Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one w pf hw1 q,
    vadd_vsub_vadd_cancel_right]
  simp only [Finset.weightedVSubOfPoint_apply, ← Finset.sum_sub_distrib, ← smul_sub,
    vsub_sub_vsub_cancel_right, hvec, smul_smul, ← Finset.sum_smul]
  exact SameRay.sameRay_nonneg_smul_right _
    (Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (hcf j))

/-- If `T` lies in the interior of the affine convex hull of a convex pentagon `ABCDE`, then for
each cyclic edge `(v i, v (i + 1))`, `T` lies strictly on the same side of `line[ℝ, v i, v (i + 1)]`
as `v (i + 2)`. -/
theorem sSameSide_of_mem_interior_affineConvexHull {V Pt : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt]
    {A B C D E T : Pt} (hconv : IsConvexPentagon A B C D E)
    (hT : T ∈ interior (affineConvexHull ({A, B, C, D, E} : Set Pt))) (i : Fin 5) :
    line[ℝ, ![A, B, C, D, E] i, ![A, B, C, D, E] (i + 1)].SSameSide
      (![A, B, C, D, E] (i + 2)) T := by
  let v : Fin 5 → Pt := ![A, B, C, D, E]
  let s : AffineSubspace ℝ Pt := line[ℝ, v i, v (i + 1)]
  let x : Pt := v (i + 2)
  have hi20 : i + 2 ≠ i := by fin_cases i <;> decide
  have hi21 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  have hx : x ∉ s := hconv.notMem_edge i (i + 2) hi20 hi21
  have hq : v i ∈ s := left_mem_affineSpan_pair ℝ _ _
  have hA : ∀ y ∈ ({A, B, C, D, E} : Set Pt), s.WSameSide x y := by
    intro y hy
    have hy' : ∃ m : Fin 5, y = v m := by
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    obtain ⟨m, rfl⟩ := hy'
    by_cases hm0 : m = i
    · rw [hm0]
      exact AffineSubspace.wSameSide_of_right_mem x hq
    · by_cases hm1 : m = i + 1
      · rw [hm1]
        exact AffineSubspace.wSameSide_of_right_mem x (right_mem_affineSpan_pair ℝ _ _)
      · exact (hconv.sSameSide_any i hi20 hi21 hm0 hm1).wSameSide
  have hWT : s.WSameSide x T := wSameSide_affineConvexHull hx hq hA (interior_subset hT)
  refine ⟨hWT, hx, ?_⟩
  intro hTs
  have hnhds : affineConvexHull ({A, B, C, D, E} : Set Pt) ∈ nhds T :=
    mem_interior_iff_mem_nhds.mp hT
  let f : ℝ → Pt := fun t => AffineMap.lineMap x T t
  have hf_cont : Continuous f := by fun_prop
  have hf1 : f 1 = T := AffineMap.lineMap_apply_one x T
  have hf_nhds : f ⁻¹' affineConvexHull ({A, B, C, D, E} : Set Pt) ∈ nhds (1 : ℝ) :=
    hf_cont.continuousAt.preimage_mem_nhds (by simpa [hf1] using hnhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hf_nhds
  set t : ℝ := 1 + ε / 2 with ht_def
  have ht1 : 1 < t := by linarith
  have ht_mem : f t ∈ affineConvexHull ({A, B, C, D, E} : Set Pt) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, show t - 1 = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hxft : x ≠ f t := by
    intro heq
    have h0 : t • (T -ᵥ x) = 0 := by
      have h1 : f t -ᵥ x = t • (T -ᵥ x) := by
        simp [f, AffineMap.lineMap_apply]
      rw [← heq, vsub_self] at h1
      exact h1.symm
    rcases smul_eq_zero.mp h0 with ht0 | hTx
    · linarith
    · exact hx (vsub_eq_zero_iff_eq.mp hTx ▸ hTs)
  have hT_eq : AffineMap.lineMap x (f t) t⁻¹ = T := by
    simp only [f, AffineMap.lineMap_apply, vadd_vsub, smul_smul]
    rw [inv_mul_cancel₀ (by linarith), one_smul]
    exact vsub_vadd T x
  have hsbtw : Sbtw ℝ x T (f t) := by
    rw [← hT_eq]
    exact sbtw_lineMap_iff.2 ⟨hxft, inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ ht1⟩
  have hopp : s.SOppSide x (f t) := hsbtw.sOppSide_of_notMem_of_mem hx hTs
  exact hopp.not_wSameSide (wSameSide_affineConvexHull hx hq hA ht_mem)

/-- If `T` lies in the interior of `convexHull ℝ {A, B, C, D, E}` for a convex pentagon
`ABCDE` in a normed real space, then `T` lies strictly on the same side of each edge line as
`v (i + 2)`. -/
theorem sSameSide_of_mem_interior_convexHull {Pt : Type*}
    [NormedAddCommGroup Pt] [NormedSpace ℝ Pt]
    {A B C D E T : Pt} (hconv : IsConvexPentagon A B C D E)
    (hT : T ∈ interior (convexHull ℝ ({A, B, C, D, E} : Set Pt))) (i : Fin 5) :
    line[ℝ, ![A, B, C, D, E] i, ![A, B, C, D, E] (i + 1)].SSameSide
      (![A, B, C, D, E] (i + 2)) T :=
  sSameSide_of_mem_interior_affineConvexHull hconv
    (by rwa [affineConvexHull_eq_convexHull]) i

private lemma notMem_line_of_inter_ne {V Pt : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {A B E X : Pt} (hE : E ∉ line[ℝ, A, B])
    (hX_AB : X ∈ line[ℝ, A, B]) (hX_AE : X ∈ line[ℝ, A, E]) :
    X = A := by
  by_contra hXA
  have hle : line[ℝ, A, X] ≤ line[ℝ, A, B] :=
    affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A B) hX_AB
  have hAE_le : line[ℝ, A, E] ≤ line[ℝ, A, X] := by
    refine affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A X) ?_
    have hcol : Collinear ℝ ({A, X, E} : Set Pt) :=
      collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ A E)
        hX_AE (right_mem_affineSpan_pair ℝ A E)
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm hXA)
  exact hE (hle (hAE_le (right_mem_affineSpan_pair ℝ A E)))

private lemma sbtw_CTQ_of_pentagon {V Pt : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt]
    {A B C D E T P Q : Pt}
    (hconv : IsConvexPentagon A B C D E)
    (hT : T ∈ interior (affineConvexHull ({A, B, C, D, E} : Set Pt)))
    (hP_CD : P ∈ line[ℝ, C, D])
    (hQ_AB : Q ∈ line[ℝ, A, B]) (hQ_CT : Q ∈ line[ℝ, C, T])
    (hPBA : Sbtw ℝ P B A) (hBAQ : Sbtw ℝ B A Q) :
    Sbtw ℝ C T Q := by
  have hPBQ : Sbtw ℝ P B Q := hPBA.trans_expand_left hBAQ
  have hAB_CT : line[ℝ, A, B].SSameSide C T := sSameSide_of_mem_interior_affineConvexHull hconv hT 0
  have hCD_ET : line[ℝ, C, D].SSameSide E T := sSameSide_of_mem_interior_affineConvexHull hconv hT 2
  have hCD_EB : line[ℝ, C, D].SSameSide E B :=
    hconv.sSameSide_any 2 (by decide : (4 : Fin 5) ≠ 2) (by decide : (4 : Fin 5) ≠ 2 + 1)
      (by decide : (1 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 2 + 1)
  have hCD_TB : line[ℝ, C, D].SSameSide T B := hCD_ET.symm.trans hCD_EB
  have hB_not_CD : B ∉ line[ℝ, C, D] := hCD_EB.right_notMem
  have hQ_not_CD : Q ∉ line[ℝ, C, D] := by
    intro hQ_CD
    have hle : line[ℝ, P, Q] ≤ line[ℝ, C, D] := affineSpan_pair_le_of_mem_of_mem hP_CD hQ_CD
    exact hB_not_CD (hle hPBQ.wbtw.mem_affineSpan)
  have hCD_BQ : line[ℝ, C, D].SSameSide B Q :=
    ⟨hPBQ.wbtw.wSameSide₂₃ hP_CD, hB_not_CD, hQ_not_CD⟩
  have hCD_TQ : line[ℝ, C, D].SSameSide T Q := hCD_TB.trans hCD_BQ
  have hCT : C ≠ T := ne_of_mem_of_not_mem (left_mem_affineSpan_pair ℝ C D) hCD_ET.right_notMem
  have hTQ : T ≠ Q := (ne_of_mem_of_not_mem hQ_AB hAB_CT.right_notMem).symm
  have hcol : Collinear ℝ ({C, T, Q} : Set Pt) :=
    collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ C T)
      (right_mem_affineSpan_pair ℝ C T) hQ_CT
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact ⟨h, hCT.symm, hTQ⟩
  · exfalso
    exact hAB_CT.not_wOppSide (h.symm.wOppSide₁₃ hQ_AB)
  · exfalso
    exact hCD_TQ.not_wOppSide (h.symm.wOppSide₁₃ (left_mem_affineSpan_pair ℝ C D))

private lemma sbtw_PCD_of_pentagon {V Pt : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt]
    {A B C D E P : Pt}
    (hconv : IsConvexPentagon A B C D E)
    (hP_CD : P ∈ line[ℝ, C, D])
    (hPBA : Sbtw ℝ P B A) :
    Sbtw ℝ P C D := by
  have hBC_DA : line[ℝ, B, C].SSameSide D A :=
    hconv.sSameSide_any 1 (by decide : (3 : Fin 5) ≠ 1) (by decide : (3 : Fin 5) ≠ 1 + 1)
      (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 1 + 1)
  have hA_not_BC : A ∉ line[ℝ, B, C] := hBC_DA.right_notMem
  have hP_not_BC : P ∉ line[ℝ, B, C] := by
    intro hP_BC
    have hPB : P ≠ B := hPBA.left_ne
    have hle : line[ℝ, P, B] ≤ line[ℝ, B, C] :=
      affineSpan_pair_le_of_mem_of_mem hP_BC (left_mem_affineSpan_pair ℝ B C)
    have hA_PB : A ∈ line[ℝ, P, B] :=
      hPBA.wbtw.collinear.mem_affineSpan_of_mem_of_ne
        (by simp) (by simp) (by simp) hPB
    exact hA_not_BC (hle hA_PB)
  have hBC_PA : line[ℝ, B, C].SOppSide P A :=
    hPBA.sOppSide_of_notMem_of_mem hP_not_BC (left_mem_affineSpan_pair ℝ B C)
  have hBC_PD : line[ℝ, B, C].SOppSide P D := hBC_PA.trans_sSameSide hBC_DA.symm
  obtain ⟨X, hX_BC, hPXD⟩ := hBC_PD.exists_sbtw
  have hX_CD : X ∈ line[ℝ, C, D] := by
    have hle : line[ℝ, P, D] ≤ line[ℝ, C, D] :=
      affineSpan_pair_le_of_mem_of_mem hP_CD (right_mem_affineSpan_pair ℝ C D)
    exact hle hPXD.wbtw.mem_affineSpan
  have hD_not_BC : D ∉ line[ℝ, B, C] := hBC_DA.left_notMem
  have hXC : X = C := by
    rw [Set.pair_comm B C] at hX_BC hD_not_BC
    exact notMem_line_of_inter_ne hD_not_BC hX_BC (Set.pair_comm C D ▸ hX_CD)
  rwa [← hXC]

private lemma not_collinear_of_mem_line_of_notMem {V Pt : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {A B X Y Z : Pt} (hX : X ∈ line[ℝ, A, B]) (hY : Y ∈ line[ℝ, A, B])
    (hXY : X ≠ Y) (hZ : Z ∉ line[ℝ, A, B]) :
    ¬ Collinear ℝ ({X, Y, Z} : Set Pt) := by
  intro hcol
  have hline : line[ℝ, X, Y] = line[ℝ, A, B] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hX hY hXY
  exact hZ (hline ▸ hcol.mem_affineSpan_of_mem_of_ne
    (p₁ := X) (p₂ := Y) (p₃ := Z) (by simp) (by simp) (by simp) hXY)

private lemma collinear_perm₁₃₂ {V Pt : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {a b c : Pt} (h : Collinear ℝ ({a, b, c} : Set Pt)) : Collinear ℝ ({a, c, b} : Set Pt) :=
  h.subset (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)

private lemma collinear_perm₂₁₃ {V Pt : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {a b c : Pt} (h : Collinear ℝ ({a, b, c} : Set Pt)) : Collinear ℝ ({b, a, c} : Set Pt) :=
  h.subset (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)

private lemma collinear_perm₂₃₁ {V Pt : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {a b c : Pt} (h : Collinear ℝ ({a, b, c} : Set Pt)) : Collinear ℝ ({b, c, a} : Set Pt) :=
  collinear_perm₁₃₂ (collinear_perm₂₁₃ h)

private lemma collinear_perm₃₂₁ {V Pt : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {a b c : Pt} (h : Collinear ℝ ({a, b, c} : Set Pt)) : Collinear ℝ ({c, b, a} : Set Pt) :=
  collinear_perm₂₁₃ (collinear_perm₂₃₁ h)

open scoped Module.Oriented.Arbitrary in
private lemma oangle_ABT_sign_eq_neg_oangle_AET_sign {V Pt : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt]
    [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = 2)]
    {A B C D E T : Pt}
    (hconv : IsConvexPentagon A B C D E)
    (hT : T ∈ interior (affineConvexHull ({A, B, C, D, E} : Set Pt))) :
    (∡ A B T).sign = -(∡ A E T).sign := by
  have hE_not_AB : E ∉ line[ℝ, A, B] :=
    hconv.notMem_edge 0 4 (by decide) (by decide)
  have hncol_ABE : ¬ Collinear ℝ ({A, B, E} : Set Pt) :=
    not_collinear_of_mem_line_of_notMem (left_mem_affineSpan_pair ℝ A B)
      (right_mem_affineSpan_pair ℝ A B) (hconv.pairwise_ne (by decide : (0 : Fin 5) ≠ 1)) hE_not_AB
  have hindep : AffineIndependent ℝ ![A, B, E] :=
    affineIndependent_iff_not_collinear_set.mpr hncol_ABE
  have hli : LinearIndependent ℝ ![B -ᵥ A, E -ᵥ A] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, E] 0).mp hindep
    rw [Fintype.linearIndependent_iff] at h0
    let g' : { x : Fin 3 // x ≠ 0 } → ℝ := fun x => if x.1 = 1 then g 0 else g 1
    have hg' : ∑ x : { x : Fin 3 // x ≠ 0 }, g' x • (![A, B, E] x -ᵥ ![A, B, E] 0) = 0 := by
      let i₁ : { x : Fin 3 // x ≠ 0 } := ⟨1, by decide⟩
      let i₂ : { x : Fin 3 // x ≠ 0 } := ⟨2, by decide⟩
      have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) = {i₁, i₂} := by decide
      rw [huniv, Finset.sum_insert (by decide : i₁ ∉ ({i₂} : Finset _)), Finset.sum_singleton]
      simpa [g', i₁, i₂, Fin.sum_univ_two] using hg
    have hres := h0 g' hg'
    fin_cases i
    · simpa [g'] using hres ⟨1, by decide⟩
    · simpa [g'] using hres ⟨2, by decide⟩
  let b : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (Fact.out : Module.finrank ℝ V = 2).symm
  have hb0 : b 0 = B -ᵥ A :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0
  have hb1 : b 1 = E -ᵥ A :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1
  let α : ℝ := b.repr (T -ᵥ A) 0
  let β : ℝ := b.repr (T -ᵥ A) 1
  have hTA : T -ᵥ A = α • (B -ᵥ A) + β • (E -ᵥ A) := by
    have hsum := b.sum_repr (T -ᵥ A)
    rw [Fin.sum_univ_two, hb0, hb1] at hsum
    exact hsum.symm
  have hAB_CT : line[ℝ, A, B].SSameSide C T := sSameSide_of_mem_interior_affineConvexHull hconv hT 0
  have hAB_CE : line[ℝ, A, B].SSameSide C E :=
    hconv.sSameSide_any 0 (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) ≠ 0 + 1)
      (by decide : (4 : Fin 5) ≠ 0) (by decide : (4 : Fin 5) ≠ 0 + 1)
  have hAB_ET : line[ℝ, A, B].SSameSide E T := hAB_CE.symm.trans hAB_CT
  have hEA_BT : line[ℝ, E, A].SSameSide B T := sSameSide_of_mem_interior_affineConvexHull hconv hT 4
  have hβ : 0 < β := by
    by_contra hle
    push Not at hle
    let p₂ : Pt := α • (B -ᵥ A) +ᵥ A
    have hp₂ : p₂ ∈ line[ℝ, A, B] := by
      refine AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ α ?_)
        (left_mem_affineSpan_pair ℝ A B)
      exact AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ A B)
        (left_mem_affineSpan_pair ℝ A B)
    have hTp₂ : T -ᵥ p₂ = β • (E -ᵥ A) := by
      rw [vsub_vadd_eq_vsub_sub, hTA, add_sub_cancel_left]
    have hopp : line[ℝ, A, B].WOppSide E T :=
      AffineSubspace.wOppSide_of_vsub_eq_smul (left_mem_affineSpan_pair ℝ A B) hp₂
        (one_smul ℝ (E -ᵥ A)).symm hTp₂ (by linarith)
    exact hAB_ET.not_wOppSide hopp
  have hα : 0 < α := by
    by_contra hle
    push Not at hle
    let q₂ : Pt := β • (E -ᵥ A) +ᵥ A
    have hq₂ : q₂ ∈ line[ℝ, E, A] := by
      refine AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ β ?_)
        (right_mem_affineSpan_pair ℝ E A)
      exact AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ E A)
        (right_mem_affineSpan_pair ℝ E A)
    have hTq₂ : T -ᵥ q₂ = α • (B -ᵥ A) := by
      rw [vsub_vadd_eq_vsub_sub, hTA, add_sub_cancel_right]
    have hopp : line[ℝ, E, A].WOppSide B T :=
      AffineSubspace.wOppSide_of_vsub_eq_smul (right_mem_affineSpan_pair ℝ E A) hq₂
        (one_smul ℝ (B -ᵥ A)).symm hTq₂ (by linarith)
    exact hEA_BT.not_wOppSide hopp
  let x : V := B -ᵥ A
  let y : V := E -ᵥ A
  have hAB : A -ᵥ B = (-1 : ℝ) • x + (0 : ℝ) • y := by
    simp [x]
  have hTB : T -ᵥ B = (α - 1) • x + β • y := by
    rw [← vsub_sub_vsub_cancel_right T B A, hTA]
    change α • x + β • y - x = (α - 1) • x + β • y
    module
  have hAE : A -ᵥ E = (0 : ℝ) • x + (-1 : ℝ) • y := by
    simp [y]
  have hTE : T -ᵥ E = α • x + (β - 1) • y := by
    rw [← vsub_sub_vsub_cancel_right T E A, hTA]
    change α • x + β • y - y = α • x + (β - 1) • y
    module
  have hs1 : (∡ A B T).sign = -(EuclideanGeometry.o.oangle x y).sign := by
    change (EuclideanGeometry.o.oangle (A -ᵥ B) (T -ᵥ B)).sign =
      -(EuclideanGeometry.o.oangle x y).sign
    rw [hAB, hTB, EuclideanGeometry.o.oangle_sign_smul_add_smul_smul_add_smul]
    have hdet : (-1 : ℝ) * β - 0 * (α - 1) = -β := by ring
    rw [hdet, sign_neg (neg_lt_zero.2 hβ)]
    simp
  have hs2 : (∡ A E T).sign = (EuclideanGeometry.o.oangle x y).sign := by
    change (EuclideanGeometry.o.oangle (A -ᵥ E) (T -ᵥ E)).sign =
      (EuclideanGeometry.o.oangle x y).sign
    rw [hAE, hTE, EuclideanGeometry.o.oangle_sign_smul_add_smul_smul_add_smul]
    have hdet : (0 : ℝ) * (β - 1) - (-1 : ℝ) * α = α := by ring
    rw [hdet, sign_pos hα]
    simp
  rw [hs1, hs2]

open scoped Congruent Similar Module.Oriented.Arbitrary in
/-- General Euclidean affine space formulation of IMO 2022 Problem 4: for a convex pentagon
`ABCDE` in a 2D Euclidean affine space `Pt` with `dist B C = dist D E` and an interior point `T`
satisfying `dist T B = dist T D`, `dist T C = dist T E`, and `∠ A B T = ∠ T E A`, the line
intersections `P, S, Q, R` are cospherical. -/
theorem imo2022_p4_affine {V Pt : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt]
    [Fact (Module.finrank ℝ V = 2)]
    {A B C D E T P Q R S : Pt}
    (hconv : IsConvexPentagon A B C D E)
    (hBC : dist B C = dist D E)
    (hT : T ∈ interior (affineConvexHull ({A, B, C, D, E} : Set Pt)))
    (hTB : dist T B = dist T D)
    (hTC : dist T C = dist T E)
    (hABT : ∠ A B T = ∠ T E A)
    (hP_AB : P ∈ line[ℝ, A, B]) (hP_CD : P ∈ line[ℝ, C, D])
    (hQ_AB : Q ∈ line[ℝ, A, B]) (hQ_CT : Q ∈ line[ℝ, C, T])
    (hPBA : Sbtw ℝ P B A) (hBAQ : Sbtw ℝ B A Q)
    (hR_AE : R ∈ line[ℝ, A, E]) (hR_CD : R ∈ line[ℝ, C, D])
    (hS_AE : S ∈ line[ℝ, A, E]) (hS_DT : S ∈ line[ℝ, D, T])
    (hREA : Sbtw ℝ R E A) (hEAS : Sbtw ℝ E A S) :
    EuclideanGeometry.Cospherical ({P, S, Q, R} : Set Pt) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  have hconv_rev : IsConvexPentagon A E D C B := hconv.symm_rev
  have hT_rev : T ∈ interior (affineConvexHull ({A, E, D, C, B} : Set Pt)) := by
    have hset : ({A, E, D, C, B} : Set Pt) = {A, B, C, D, E} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [hset]
  have hcong : ![B, C, T] ≅ ![D, E, T] :=
    EuclideanGeometry.side_side_side hBC (by rw [dist_comm C T, dist_comm E T, hTC]) hTB
  have hCTB : ∠ C T B = ∠ E T D := EuclideanGeometry.angle_eq_of_congruent hcong 1 2 0
  have hCTQ : Sbtw ℝ C T Q :=
    sbtw_CTQ_of_pentagon hconv hT hP_CD hQ_AB hQ_CT hPBA hBAQ
  have hDTS : Sbtw ℝ D T S := by
    rw [Set.pair_comm C D] at hR_CD
    exact sbtw_CTQ_of_pentagon hconv_rev hT_rev hR_CD hS_AE hS_DT hREA hEAS
  have hPCD : Sbtw ℝ P C D := sbtw_PCD_of_pentagon hconv hP_CD hPBA
  have hRDC : Sbtw ℝ R D C := by
    rw [Set.pair_comm C D] at hR_CD
    exact sbtw_PCD_of_pentagon hconv_rev hR_CD hREA
  have hBTQ_eq_STE : ∠ B T Q = ∠ S T E := by
    have h1 := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi B hCTQ.angle₁₂₃_eq_pi
    have h2 := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi E hDTS.angle₁₂₃_eq_pi
    rw [EuclideanGeometry.angle_comm C T B] at hCTB
    rw [EuclideanGeometry.angle_comm S T E]
    linarith
  have hQBT_eq_SET : ∠ Q B T = ∠ S E T := by
    rw [← hBAQ.angle_eq_left T, ← hEAS.angle_eq_left T]
    rwa [EuclideanGeometry.angle_comm A E T]
  have hAB_CT : line[ℝ, A, B].SSameSide C T := sSameSide_of_mem_interior_affineConvexHull hconv hT 0
  have hQB : Q ≠ B := hBAQ.left_ne_right.symm
  have hncol_QBT : ¬ Collinear ℝ ({Q, B, T} : Set Pt) :=
    not_collinear_of_mem_line_of_notMem hQ_AB (right_mem_affineSpan_pair ℝ A B)
      hQB hAB_CT.right_notMem
  have hsim : ![Q, B, T] ∼ ![S, E, T] :=
    EuclideanGeometry.similar_of_angle_angle hncol_QBT hQBT_eq_SET
      (by rw [hBTQ_eq_STE, EuclideanGeometry.angle_comm S T E])
  have hmul_dist : dist C T * dist Q T = dist D T * dist S T := by
    obtain ⟨r, _, hdist⟩ := similar_iff_exists_pos_dist_eq.1 hsim
    have hQT : dist Q T = r * dist S T := hdist 0 2
    have hBT : dist B T = r * dist E T := hdist 1 2
    rw [dist_comm C T, hTC, dist_comm D T, ← hTB, dist_comm T B, dist_comm T E, hQT, hBT]
    ring
  have hCD_ET : line[ℝ, C, D].SSameSide E T := sSameSide_of_mem_interior_affineConvexHull hconv hT 2
  have hCD_ne : C ≠ D := hconv.pairwise_ne (by decide : (2 : Fin 5) ≠ 3)
  have hncol_CTD : ¬ Collinear ℝ ({C, T, D} : Set Pt) := by
    intro hcol
    exact hCD_ET.right_notMem
      (hcol.mem_affineSpan_of_mem_of_ne (p₁ := C) (p₂ := D) (p₃ := T)
        (by simp) (by simp) (by simp) hCD_ne)
  have hcosph_CQDS : EuclideanGeometry.Cospherical ({C, Q, D, S} : Set Pt) :=
    EuclideanGeometry.cospherical_of_mul_dist_eq_mul_dist_of_angle_eq_pi
      hmul_dist hCTQ.angle₁₂₃_eq_pi hDTS.angle₁₂₃_eq_pi hncol_CTD
  have hoangle_BQT : ∡ B Q T = -∡ E S T := by
    have hsign_ABT := oangle_ABT_sign_eq_neg_oangle_AET_sign hconv hT
    have hsign : (∡ B Q T).sign = -(∡ E S T).sign := by
      rw [← EuclideanGeometry.oangle_swap₁₂_sign Q B T,
        ← EuclideanGeometry.oangle_swap₁₂_sign S E T,
        ← hBAQ.oangle_eq_left (p₃ := T), ← hEAS.oangle_eq_left (p₃ := T), hsign_ABT, neg_neg]
    have hang : ∠ B Q T = ∠ E S T := by
      rw [EuclideanGeometry.angle_comm B Q T, EuclideanGeometry.angle_comm E S T]
      exact hsim.angle_eq_all.2.2
    exact EuclideanGeometry.oangle_eq_neg_of_angle_eq_of_sign_eq_neg hang hsign
  have hPBQ : Sbtw ℝ P B Q := hPBA.trans_expand_left hBAQ
  have hRES : Sbtw ℝ R E S := hREA.trans_expand_left hEAS
  have hPDR : Sbtw ℝ P D R := hPCD.trans_expand_right hRDC.symm
  have hE_not_AB : E ∉ line[ℝ, A, B] :=
    hconv.notMem_edge 0 4 (by decide) (by decide)
  have hQS : Q ≠ S := by
    intro hqs
    have hSA : S = A := notMem_line_of_inter_ne hE_not_AB (hqs ▸ hQ_AB) hS_AE
    exact hEAS.ne_right hSA.symm
  have hRD : R ≠ D := hRDC.left_ne
  have hDS : D ≠ S := hDTS.left_ne_right
  have hRS : R ≠ S := hRES.left_ne_right
  have htwo_oangle : (2 : ℤ) • ∡ P Q S = (2 : ℤ) • ∡ P R S := by
    have h1 : (2 : ℤ) • ∡ P Q S = (2 : ℤ) • ∡ B Q S :=
      (collinear_perm₁₃₂ hPBQ.wbtw.collinear).two_zsmul_oangle_eq_left
        hPBQ.left_ne_right hQB.symm
    have h2 : ∡ B Q S = ∡ B Q T + ∡ T Q S :=
      (EuclideanGeometry.oangle_add hQB.symm hCTQ.ne_right hQS.symm).symm
    have h3 : (2 : ℤ) • ∡ T Q S = (2 : ℤ) • ∡ C Q S :=
      (collinear_perm₂₃₁ hCTQ.wbtw.collinear).two_zsmul_oangle_eq_left
        hCTQ.ne_right hCTQ.left_ne_right
    have h4 : (2 : ℤ) • ∡ C Q S = (2 : ℤ) • ∡ C D S :=
      hcosph_CQDS.two_zsmul_oangle_eq hCTQ.left_ne_right.symm hQS hCD_ne.symm hDS
    have h5 : (2 : ℤ) • ∡ E S T = (2 : ℤ) • ∡ R S D := by
      have h5a : (2 : ℤ) • ∡ E S T = (2 : ℤ) • ∡ R S T :=
        (collinear_perm₂₃₁ hRES.wbtw.collinear).two_zsmul_oangle_eq_left
          hEAS.left_ne_right hRS
      have h5b : (2 : ℤ) • ∡ R S T = (2 : ℤ) • ∡ R S D :=
        (collinear_perm₂₃₁ hDTS.wbtw.collinear).two_zsmul_oangle_eq_right
          hDTS.ne_right hDS
      exact h5a.trans h5b
    have h6 : (2 : ℤ) • ∡ C D S = (2 : ℤ) • ∡ R D S :=
      (collinear_perm₃₂₁ hRDC.wbtw.collinear).two_zsmul_oangle_eq_left hCD_ne hRD
    have h7 : -(2 : ℤ) • ∡ R S D + (2 : ℤ) • ∡ R D S = (2 : ℤ) • ∡ D R S := by
      have ha : D -ᵥ R ≠ (0 : V) := vsub_ne_zero.2 hRD.symm
      have hb : S -ᵥ R ≠ (0 : V) := vsub_ne_zero.2 hRS.symm
      have hc : D -ᵥ S ≠ (0 : V) := vsub_ne_zero.2 hDS
      have hadd := EuclideanGeometry.o.oangle_add ha hb hc
      have h2_sum := congrArg ((2 : ℤ) • ·) hadd
      rw [smul_add] at h2_sum
      have hDRS : EuclideanGeometry.o.oangle (D -ᵥ R) (S -ᵥ R) = ∡ D R S := rfl
      have hRSD :
          (2 : ℤ) • EuclideanGeometry.o.oangle (S -ᵥ R) (D -ᵥ S) = (2 : ℤ) • ∡ R S D := by
        rw [← neg_vsub_eq_vsub_rev R S, EuclideanGeometry.o.two_zsmul_oangle_neg_left]
        rfl
      have hRDS : EuclideanGeometry.o.oangle (D -ᵥ R) (D -ᵥ S) = ∡ R D S := by
        rw [← neg_vsub_eq_vsub_rev R D, ← neg_vsub_eq_vsub_rev S D,
          EuclideanGeometry.o.oangle_neg_neg]
        rfl
      rw [hDRS, hRSD, hRDS] at h2_sum
      rw [← h2_sum]
      abel
    have h8 : (2 : ℤ) • ∡ D R S = (2 : ℤ) • ∡ P R S :=
      (collinear_perm₂₃₁ hPDR.wbtw.collinear).two_zsmul_oangle_eq_left hRD.symm hPDR.left_ne_right
    calc
      (2 : ℤ) • ∡ P Q S
        = (2 : ℤ) • ∡ B Q S := h1
      _ = (2 : ℤ) • (∡ B Q T + ∡ T Q S) := by rw [h2]
      _ = (2 : ℤ) • ∡ B Q T + (2 : ℤ) • ∡ T Q S := smul_add 2 _ _
      _ = -((2 : ℤ) • ∡ E S T) + (2 : ℤ) • ∡ C Q S := by rw [hoangle_BQT, smul_neg, h3]
      _ = -((2 : ℤ) • ∡ R S D) + (2 : ℤ) • ∡ C D S := by rw [h5, h4]
      _ = -((2 : ℤ) • ∡ R S D) + (2 : ℤ) • ∡ R D S := by rw [h6]
      _ = (2 : ℤ) • ∡ D R S := by rw [← h7]; abel
      _ = (2 : ℤ) • ∡ P R S := h8
  have hP_not_AE : P ∉ line[ℝ, A, E] := by
    intro hP_AE
    exact hPBA.left_ne_right (notMem_line_of_inter_ne hE_not_AB hP_AB hP_AE)
  have hncol_PRS : ¬ Collinear ℝ ({P, R, S} : Set Pt) := by
    intro hcol
    exact not_collinear_of_mem_line_of_notMem hR_AE hS_AE hRS hP_not_AE
      (collinear_perm₂₃₁ hcol)
  have hcosph_PRQS : EuclideanGeometry.Cospherical ({P, R, Q, S} : Set Pt) :=
    EuclideanGeometry.cospherical_of_two_zsmul_oangle_eq_of_not_collinear
      htwo_oangle.symm hncol_PRS
  have hset : ({P, S, Q, R} : Set Pt) = {P, R, Q, S} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hset]

/-- IMO 2022 Problem 4: Let `ABCDE` be a convex pentagon in a 2D Euclidean space with
`dist B C = dist D E`, and let `T ∈ interior (convexHull ℝ {A, B, C, D, E})` satisfy
`dist T B = dist T D`, `dist T C = dist T E`, and `∠ A B T = ∠ T E A`. If line `AB` meets lines
`CD` and `CT` at `P` and `Q` with `P, B, A, Q` in order, and line `AE` meets lines `CD` and `DT`
at `R` and `S` with `R, E, A, S` in order, then `P, S, Q, R` are cospherical. -/
theorem imo2022_p4 {Pt : Type*}
    [NormedAddCommGroup Pt] [InnerProductSpace ℝ Pt] [Fact (Module.finrank ℝ Pt = 2)]
    {A B C D E T P Q R S : Pt}
    (hconv : IsConvexPentagon A B C D E)
    (hBC : dist B C = dist D E)
    (hT : T ∈ interior (convexHull ℝ ({A, B, C, D, E} : Set Pt)))
    (hTB : dist T B = dist T D)
    (hTC : dist T C = dist T E)
    (hABT : ∠ A B T = ∠ T E A)
    (hP_AB : P ∈ line[ℝ, A, B]) (hP_CD : P ∈ line[ℝ, C, D])
    (hQ_AB : Q ∈ line[ℝ, A, B]) (hQ_CT : Q ∈ line[ℝ, C, T])
    (hPBA : Sbtw ℝ P B A) (hBAQ : Sbtw ℝ B A Q)
    (hR_AE : R ∈ line[ℝ, A, E]) (hR_CD : R ∈ line[ℝ, C, D])
    (hS_AE : S ∈ line[ℝ, A, E]) (hS_DT : S ∈ line[ℝ, D, T])
    (hREA : Sbtw ℝ R E A) (hEAS : Sbtw ℝ E A S) :
    EuclideanGeometry.Cospherical ({P, S, Q, R} : Set Pt) :=
  imo2022_p4_affine hconv hBC (by rwa [affineConvexHull_eq_convexHull]) hTB hTC hABT
    hP_AB hP_CD hQ_AB hQ_CT hPBA hBAQ hR_AE hR_CD hS_AE hS_DT hREA hEAS

private lemma sSameSide_line_of_det_mul_pos
    {p₀ p₁ x y : EuclideanSpace ℝ (Fin 2)}
    (hdet : 0 < ((p₁ 0 - p₀ 0) * (x 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (x 0 - p₀ 0)) *
      ((p₁ 0 - p₀ 0) * (y 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (y 0 - p₀ 0))) :
    line[ℝ, p₀, p₁].SSameSide x y := by
  set dx : ℝ := p₁ 0 - p₀ 0
  set dy : ℝ := p₁ 1 - p₀ 1
  set Dx : ℝ := dx * (x 1 - p₀ 1) - dy * (x 0 - p₀ 0)
  set Dy : ℝ := dx * (y 1 - p₀ 1) - dy * (y 0 - p₀ 0)
  have hDx : Dx ≠ 0 := left_ne_zero_of_mul hdet.ne'
  have hDy : Dy ≠ 0 := right_ne_zero_of_mul hdet.ne'
  have hx_not : x ∉ line[ℝ, p₀, p₁] := by
    intro hx
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    have h0 : x 0 - p₀ 0 = t * dx := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) ht
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at this
      linarith
    have h1 : x 1 - p₀ 1 = t * dy := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) ht
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at this
      linarith
    have hDx0 : Dx = 0 := by
      dsimp [Dx]
      rw [h0, h1]
      ring
    exact hDx hDx0
  have hy_not : y ∉ line[ℝ, p₀, p₁] := by
    intro hy
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    have h0 : y 0 - p₀ 0 = t * dx := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) ht
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at this
      linarith
    have h1 : y 1 - p₀ 1 = t * dy := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) ht
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at this
      linarith
    have hDy0 : Dy = 0 := by
      dsimp [Dy]
      rw [h0, h1]
      ring
    exact hDy hDy0
  let c : ℝ := Dy / Dx
  have hc : 0 < c := by
    have h : Dy / Dx = (Dx * Dy) / (Dx ^ 2) := by
      field_simp
    dsimp [c]
    rw [h]
    exact div_pos hdet (sq_pos_of_ne_zero hDx)
  let t : ℝ := ((y 0 - p₀ 0) * (x 1 - p₀ 1) - (y 1 - p₀ 1) * (x 0 - p₀ 0)) / Dx
  have hvec : y -ᵥ AffineMap.lineMap p₀ p₁ t = c • (x -ᵥ p₀) := by
    ext j
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl <;>
    · simp only [vsub_eq_sub, AffineMap.lineMap_apply_module, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, c, t]
      field_simp
      dsimp only [Dx, Dy, dx, dy]
      ring
  refine ⟨⟨p₀, left_mem_affineSpan_pair ℝ p₀ p₁, AffineMap.lineMap p₀ p₁ t,
    AffineMap.lineMap_mem_affineSpan_pair t p₀ p₁, ?_⟩, hx_not, hy_not⟩
  rw [hvec]
  exact SameRay.sameRay_nonneg_smul_right _ hc.le

private lemma dist_sq_euclid2 (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma norm_sq_euclid2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  simpa using dist_sq_euclid2 u 0

private lemma inner_euclid2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma mem_line_of_lineMap {p₀ p₁ q : EuclideanSpace ℝ (Fin 2)} (r : ℝ)
    (h0 : q 0 = (1 - r) * p₀ 0 + r * p₁ 0) (h1 : q 1 = (1 - r) * p₀ 1 + r * p₁ 1) :
    q ∈ line[ℝ, p₀, p₁] := by
  have hq : q = AffineMap.lineMap p₀ p₁ r := by
    ext j
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  exact hq ▸ AffineMap.lineMap_mem_affineSpan_pair r p₀ p₁

private lemma sbtw_of_lineMap {a b c : EuclideanSpace ℝ (Fin 2)} (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hac : a 0 ≠ c 0)
    (h0 : b 0 = (1 - r) * a 0 + r * c 0) (h1 : b 1 = (1 - r) * a 1 + r * c 1) :
    Sbtw ℝ a b c := by
  have hb : b = AffineMap.lineMap a c r := by
    ext j
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  have hne : a ≠ c := fun h => hac (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h)
  rw [hb]
  exact sbtw_lineMap_iff.2 ⟨hne, hr0, hr1⟩

/-- Concrete witness in `EuclideanSpace ℝ (Fin 2)` simultaneously instantiating all hypotheses and
the conclusion of IMO 2022 Problem 4 (`imo2022_p4`). -/
theorem imo2022_p4_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[-4, -3]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[-3, -4]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[3, -4]
    let E : EuclideanSpace ℝ (Fin 2) := !₂[4, -3]
    let T : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let P : EuclideanSpace ℝ (Fin 2) := !₂[-24 / 5, -4]
    let Q : EuclideanSpace ℝ (Fin 2) := !₂[24, 32]
    let R : EuclideanSpace ℝ (Fin 2) := !₂[24 / 5, -4]
    let S : EuclideanSpace ℝ (Fin 2) := !₂[-24, 32]
    IsConvexPentagon A B C D E ∧
      dist B C = dist D E ∧
      T ∈ interior (convexHull ℝ ({A, B, C, D, E} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      dist T B = dist T D ∧
      dist T C = dist T E ∧
      ∠ A B T = ∠ T E A ∧
      P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D] ∧
      Q ∈ line[ℝ, A, B] ∧ Q ∈ line[ℝ, C, T] ∧
      Sbtw ℝ P B A ∧ Sbtw ℝ B A Q ∧
      R ∈ line[ℝ, A, E] ∧ R ∈ line[ℝ, C, D] ∧
      S ∈ line[ℝ, A, E] ∧ S ∈ line[ℝ, D, T] ∧
      Sbtw ℝ R E A ∧ Sbtw ℝ E A S ∧
      EuclideanGeometry.Cospherical ({P, S, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro A B C D E T P Q R S
  have hconv : IsConvexPentagon A B C D E := by
    rw [isConvexPentagon_def]
    dsimp only [A, B, C, D, E]
    intro i
    fin_cases i <;>
    · refine ⟨?_, sSameSide_line_of_det_mul_pos (by norm_num),
        sSameSide_line_of_det_mul_pos (by norm_num)⟩
      intro h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
      norm_num at h0
  have hBC : dist B C = dist D E := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_euclid2, dist_sq_euclid2]
    norm_num [B, C, D, E]
  have hT : T ∈ interior (convexHull ℝ ({A, B, C, D, E} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![A, C, D]
    have hindep : AffineIndependent ℝ pts := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0, Fintype.linearIndependent_iff]
      intro g hg i
      let i₁ : { x : Fin 3 // x ≠ 0 } := ⟨1, by decide⟩
      let i₂ : { x : Fin 3 // x ≠ 0 } := ⟨2, by decide⟩
      have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) = {i₁, i₂} := by decide
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hg
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hg
      simp only [huniv, Finset.sum_insert (by decide : i₁ ∉ ({i₂} : Finset _)),
        Finset.sum_singleton, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vsub_eq_sub, PiLp.sub_apply, PiLp.zero_apply] at h0 h1
      have h0' : -3 * g i₁ + 3 * g i₂ = 0 := by
        have hp1 : (pts i₁) 0 - (pts 0) 0 = -3 := by norm_num [pts, i₁, A, C]
        have hp2 : (pts i₂) 0 - (pts 0) 0 = 3 := by norm_num [pts, i₂, A, D]
        rw [hp1, hp2] at h0
        linarith
      have h1' : -6 * g i₁ - 6 * g i₂ = 0 := by
        have hp1 : (pts i₁) 1 - (pts 0) 1 = -6 := by norm_num [pts, i₁, A, C]
        have hp2 : (pts i₂) 1 - (pts 0) 1 = -6 := by norm_num [pts, i₂, A, D]
        rw [hp1, hp2] at h1
        linarith
      have hi1 : g i₁ = 0 := by linarith
      have hi2 : g i₂ = 0 := by linarith
      have hi : i = i₁ ∨ i = i₂ := by
        rcases i with ⟨k, hk⟩
        fin_cases k
        · exact absurd rfl hk
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi with rfl | rfl <;> assumption
    have hspan : affineSpan ℝ (Set.range pts) = ⊤ :=
      (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hindep).2 (by simp)
    let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hindep, hspan⟩
    have hb_coe : ∀ i : Fin 3, b i = pts i := fun _ => rfl
    have hsub : convexHull ℝ (Set.range b) ⊆
        convexHull ℝ ({A, B, C, D, E} : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine convexHull_mono ?_
      rintro x ⟨i, rfl⟩
      rw [hb_coe]
      fin_cases i <;> simp [pts]
    refine interior_mono hsub ?_
    rw [b.interior_convexHull, Set.mem_ofPred_eq]
    let w : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      norm_num [w, Fin.sum_univ_three]
    have hcomb : Finset.univ.affineCombination ℝ b w = T := by
      ext j
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj with rfl | rfl <;>
      · simp only [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
          Fin.sum_univ_three, hb_coe]
        norm_num [pts, w, A, C, D, T]
    have hcoord : ∀ i : Fin 3, b.coord i T = w i := by
      rw [← hcomb]
      intro i
      exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hw_sum
    intro i
    rw [hcoord i]
    fin_cases i <;> norm_num [w]
  have hTB : dist T B = dist T D := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_euclid2, dist_sq_euclid2]
    norm_num [T, B, D]
  have hTC : dist T C = dist T E := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_euclid2, dist_sq_euclid2]
    norm_num [T, C, E]
  have hABT : ∠ A B T = ∠ T E A := by
    simp only [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub]
    have hinner : inner ℝ (A - B) (T - B) = inner ℝ (T - E) (A - E) := by
      rw [inner_euclid2, inner_euclid2]
      norm_num [A, B, E, T]
    have hn1 : ‖A - B‖ = ‖A - E‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclid2, norm_sq_euclid2]
      norm_num [A, B, E]
    have hn2 : ‖T - B‖ = ‖T - E‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclid2, norm_sq_euclid2]
      norm_num [T, B, E]
    rw [hinner, hn1, hn2, mul_comm ‖A - E‖ ‖T - E‖]
  have hP_AB : P ∈ line[ℝ, A, B] :=
    mem_line_of_lineMap (6 / 5) (by norm_num [P, A, B]) (by norm_num [P, A, B])
  have hP_CD : P ∈ line[ℝ, C, D] :=
    mem_line_of_lineMap (-3 / 10) (by norm_num [P, C, D]) (by norm_num [P, C, D])
  have hQ_AB : Q ∈ line[ℝ, A, B] :=
    mem_line_of_lineMap (-6) (by norm_num [Q, A, B]) (by norm_num [Q, A, B])
  have hQ_CT : Q ∈ line[ℝ, C, T] :=
    mem_line_of_lineMap 9 (by norm_num [Q, C, T]) (by norm_num [Q, C, T])
  have hPBA : Sbtw ℝ P B A :=
    sbtw_of_lineMap (1 / 6) (by norm_num) (by norm_num) (by norm_num [P, A])
      (by norm_num [P, B, A]) (by norm_num [P, B, A])
  have hBAQ : Sbtw ℝ B A Q :=
    sbtw_of_lineMap (1 / 7) (by norm_num) (by norm_num) (by norm_num [B, Q])
      (by norm_num [B, A, Q]) (by norm_num [B, A, Q])
  have hR_AE : R ∈ line[ℝ, A, E] :=
    mem_line_of_lineMap (6 / 5) (by norm_num [R, A, E]) (by norm_num [R, A, E])
  have hR_CD : R ∈ line[ℝ, C, D] :=
    mem_line_of_lineMap (13 / 10) (by norm_num [R, C, D]) (by norm_num [R, C, D])
  have hS_AE : S ∈ line[ℝ, A, E] :=
    mem_line_of_lineMap (-6) (by norm_num [S, A, E]) (by norm_num [S, A, E])
  have hS_DT : S ∈ line[ℝ, D, T] :=
    mem_line_of_lineMap 9 (by norm_num [S, D, T]) (by norm_num [S, D, T])
  have hREA : Sbtw ℝ R E A :=
    sbtw_of_lineMap (1 / 6) (by norm_num) (by norm_num) (by norm_num [R, A])
      (by norm_num [R, E, A]) (by norm_num [R, E, A])
  have hEAS : Sbtw ℝ E A S :=
    sbtw_of_lineMap (1 / 7) (by norm_num) (by norm_num) (by norm_num [E, S])
      (by norm_num [E, A, S]) (by norm_num [E, A, S])
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  exact ⟨hconv, hBC, hT, hTB, hTC, hABT, hP_AB, hP_CD, hQ_AB, hQ_CT, hPBA, hBAQ,
    hR_AE, hR_CD, hS_AE, hS_DT, hREA, hEAS,
    imo2022_p4 hconv hBC hT hTB hTC hABT hP_AB hP_CD hQ_AB hQ_CT hPBA hBAQ
      hR_AE hR_CD hS_AE hS_DT hREA hEAS⟩

end Papers.arxiv_2509_19303
