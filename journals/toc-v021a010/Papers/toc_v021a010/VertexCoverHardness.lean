module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.TwoToTwoToIS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex Cover Inapproximability Corollaries of Theorem 1.7

This module derives NP-hardness of `GapVertexCoverFraction (1 / √2 + ε) (1 - 2 * ε)` and
`GapVertexCover (√2 - ε)` from Theorem 1.7 (`transitiveTwoToTwoConjecture_implies_gapIS_npHard`),
matching Corollary 1.9 and Remark 1.10 of Khot–Minzer–Safra (Theory of Computing 2025,
`toc-v021a010`).

## Main definitions

* `Papers.«toc-v021a010».disjointGraphCopies`: `d` disjoint isomorphic copies of a graph.

## Main results

* `Papers.«toc-v021a010».polyTimeReducible_gapIS_gapVertexCoverFraction`.
* `Papers.«toc-v021a010».transitiveTwoToTwoConjecture_implies_gapVertexCover_npHard`.
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Vertex Cover Corollaries (`GapVertexCoverFraction` and `GapVertexCover`) -/

/-- Disjoint union of `d` isomorphic copies of a `Cslib.Complexity.Graph` (with vertex IDs
`Nat.pair r v` for `r < d` and `v ∈ G.vertices`). -/
def disjointGraphCopies (d : ℕ) (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  ⟨(List.range d).flatMap fun r => G.vertices.map fun v => Nat.pair r v,
   (List.range d).flatMap fun r => G.edges.map fun e => (Nat.pair r e.1, Nat.pair r e.2)⟩

private theorem computableInPolyTime_disjointGraphCopies (d : ℕ) :
    ComputableInPolyTime (disjointGraphCopies d) encGraph encGraph := by
  -- Since `d` is a fixed constant, `disjointGraphCopies d` is a fixed `d`-fold concatenation!
  have hpair (r : ℕ) : ComputableInPolyTime (fun v : ℕ => Nat.pair r v) encNat encNat := by
    have hp := ComputableInPolyTime.binary_pair.comp
      ((ComputableInPolyTime.const r).prod ComputableInPolyTime.id')
    exact hp
  have hv_r (r : ℕ)
    : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices.map (Nat.pair r))
      encGraph (encList encNat) :=
    (ComputableInPolyTime.map (hpair r)).comp (by fun_prop)
  have he_r (r : ℕ) : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.edges.map fun e => (Nat.pair r e.1, Nat.pair r e.2))
      encGraph (encList (encPair encNat encNat)) := by
    have hep : ComputableInPolyTime (fun e : ℕ × ℕ => (Nat.pair r e.1, Nat.pair r e.2))
        (encPair encNat encNat) (encPair encNat encNat) :=
      ((hpair r).comp (ComputableInPolyTime.fst _ _)).prod
        ((hpair r).comp (ComputableInPolyTime.snd _ _))
    exact (ComputableInPolyTime.map hep).comp (by fun_prop)
  -- Induction on `d` for `flatMap` over `List.range d`!
  have hverts : ∀ m : ℕ, ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range m).flatMap fun r => G.vertices.map (Nat.pair r))
      encGraph (encList encNat) := by
    intro m
    induction m with
    | zero => simpa using ComputableInPolyTime.const ([] : List ℕ)
    | succ k ih =>
      have heq : (fun G : Cslib.Complexity.Graph =>
          (List.range (k + 1)).flatMap fun r => G.vertices.map (Nat.pair r)) =
          fun G =>
            ((List.range k).flatMap fun r => G.vertices.map (Nat.pair r)) ++
              G.vertices.map (Nat.pair k) := by
        funext G; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [heq]
      exact (ComputableInPolyTime.listAppend encNat).comp (ih.prod (hv_r k))
  have hedges : ∀ m : ℕ, ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range m).flatMap fun r => G.edges.map fun e => (Nat.pair r e.1, Nat.pair r e.2))
      encGraph (encList (encPair encNat encNat)) := by
    intro m
    induction m with
    | zero => simpa using ComputableInPolyTime.const ([] : List (ℕ × ℕ))
    | succ k ih =>
      have heq : (fun G : Cslib.Complexity.Graph =>
          (List.range (k +
            1)).flatMap fun r => G.edges.map fun e => (Nat.pair r e.1, Nat.pair r e.2)) =
          fun G => ((List.range k).flatMap fun r => G.edges.map fun e => (Nat.pair r e.1,
            Nat.pair r e.2)) ++
            G.edges.map fun e => (Nat.pair k e.1, Nat.pair k e.2) := by
        funext G; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [heq]
      exact (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (ih.prod (he_r k))
  exact ((hverts d).prod (hedges d)).of_enc_eq fun _ => rfl

private theorem vertexCoverNum_disjointGraphCopies (d : ℕ) (G : Cslib.Complexity.Graph) :
    (disjointGraphCopies d G).vertexCoverNum = d * G.vertexCoverNum := by
  classical
  have hmem_v (x : ℕ) : x ∈ (disjointGraphCopies d G).vertices ↔
      ∃ r < d, ∃ v ∈ G.vertices, x = Nat.pair r v := by
    simp [disjointGraphCopies, eq_comm]
  have hadj_c (r₁ r₂ u v : ℕ) :
      (disjointGraphCopies d G).toSimpleGraph.Adj (Nat.pair r₁ u) (Nat.pair r₂ v) ↔
        r₁ < d ∧ r₁ = r₂ ∧ G.toSimpleGraph.Adj u v := by
    simp only [Graph.toSimpleGraph_adj, disjointGraphCopies, List.mem_flatMap, List.mem_range,
      List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, ⟨r, hr, e, he, h1, h2⟩ | ⟨r, hr, e, he, h1, h2⟩⟩
      · obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h1.symm
        obtain ⟨hr2, rfl⟩ := Nat.pair_eq_pair.1 h2.symm
        exact ⟨hr, hr2.symm, ⟨fun h => hne (by rw [h, hr2]), Or.inl he⟩⟩
      · obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h2.symm
        obtain ⟨hr2, rfl⟩ := Nat.pair_eq_pair.1 h1.symm
        exact ⟨hr, hr2.symm, ⟨fun h => hne (by rw [h, hr2]), Or.inr he⟩⟩
    · rintro ⟨hr, rfl, hne, he | he⟩
      · exact ⟨fun h => hne (Nat.pair_eq_pair.1 h).2, Or.inl ⟨r₁, hr, (u, v), he, rfl, rfl⟩⟩
      · exact ⟨fun h => hne (Nat.pair_eq_pair.1 h).2, Or.inr ⟨r₁, hr, (v, u), he, rfl, rfl⟩⟩
  apply le_antisymm
  · -- Upper bound: take `d` disjoint copies of an optimal vertex cover `S` of `G`!
    obtain ⟨S, hSV, hScov, hScard⟩ :=
      mem_VertexCover_iff_mk.1 (Graph.vertexCoverNum_mem_VertexCover G)
    let T : Finset ℕ := ((Finset.range d) ×ˢ S).image fun p => Nat.pair p.1 p.2
    have hT_mem : (⟨disjointGraphCopies d G,
      d * G.vertexCoverNum⟩ : VertexCoverInstance) ∈ VertexCover := by
      rw [mem_VertexCover_iff_mk]
      refine ⟨T, fun x hx => ?_, fun x hx y hy hadj => ?_, ?_⟩
      · obtain ⟨⟨r, v⟩, hrv, rfl⟩ := Finset.mem_image.1 hx
        rw [hmem_v]
        exact ⟨r, Finset.mem_range.1 (Finset.mem_product.1 hrv).1, v,
          hSV v (Finset.mem_product.1 hrv).2, rfl⟩
      · obtain ⟨r₁, hr₁, u, hu, rfl⟩ := (hmem_v x).1 hx
        obtain ⟨r₂, hr₂, v, hv, rfl⟩ := (hmem_v y).1 hy
        obtain ⟨_, rfl, hadjG⟩ := (hadj_c r₁ r₂ u v).1 hadj
        rcases hScov u hu v hv hadjG with huS | hvS
        · left; exact Finset.mem_image.2 ⟨(r₁, u), Finset.mem_product.2 ⟨Finset.mem_range.2 hr₁,
          huS⟩, rfl⟩
        · right; exact Finset.mem_image.2 ⟨(r₁, v), Finset.mem_product.2 ⟨Finset.mem_range.2 hr₁,
          hvS⟩, rfl⟩
      · rw [Finset.card_image_of_injective _
          (fun p q h => Prod.ext (Nat.pair_eq_pair.1 h).1 (Nat.pair_eq_pair.1 h).2),
          Finset.card_product, Finset.card_range, hScard]
    exact Graph.vertexCoverNum_le_of_mem_VertexCover hT_mem
  · -- Lower bound: a vertex cover `T` of `disjointGraphCopies d G` restricts to each copy `r < d`.
    obtain ⟨T, hTV, hTcov, hTcard⟩ := mem_VertexCover_iff_mk.1
      (Graph.vertexCoverNum_mem_VertexCover (disjointGraphCopies d G))
    let slice (r : ℕ) : Finset ℕ := (G.vertices.toFinset).filter fun v => Nat.pair r v ∈ T
    have hslice_ge (r : ℕ) (hr : r < d) : G.vertexCoverNum ≤ (slice r).card := by
      refine Graph.vertexCoverNum_le_of_mem_VertexCover (mem_VertexCover_iff_mk.2
        ⟨slice r, fun v hv => List.mem_toFinset.1 (Finset.mem_filter.1 hv).1,
          fun u hu v hv hadj => ?_, rfl⟩)
      have hadj' := (hadj_c r r u v).2 ⟨hr, rfl, hadj⟩
      rcases hTcov _ ((hmem_v _).2 ⟨r, hr, u, hu, rfl⟩) _ ((hmem_v _).2 ⟨r, hr, v, hv,
        rfl⟩) hadj' with h1 | h2
      · left; exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hu, h1⟩
      · right; exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hv, h2⟩
    have hdisj : ((Finset.range d) : Set ℕ).PairwiseDisjoint (fun r => (slice r).image (Nat.pair r))
      := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.1 hx₂
      exact hne (Nat.pair_eq_pair.1 h2).1.symm
    have hsub : (Finset.range d).biUnion (fun r => (slice r).image (Nat.pair r)) ⊆ T := by
      intro x hx
      obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hxr
      exact (Finset.mem_filter.1 hv).2
    calc d * G.vertexCoverNum = ∑ _r ∈ Finset.range d, G.vertexCoverNum := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range d, (slice r).card :=
            Finset.sum_le_sum fun r hr => hslice_ge r (Finset.mem_range.1 hr)
      _ = ∑ r ∈ Finset.range d, ((slice r).image (Nat.pair r)).card :=
            Finset.sum_congr rfl fun r _ =>
              (Finset.card_image_of_injective _ (fun _ _ h => (Nat.pair_eq_pair.1 h).2)).symm
      _ = ((Finset.range d).biUnion (fun r => (slice r).image (Nat.pair r))).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = (disjointGraphCopies d G).vertexCoverNum := hTcard

/-- **Corollary of Theorem 1.7 (fractional Vertex Cover)**: `GapIS (1 - 1 / √2 - ε) ε` reduces
directly (via the identity map) to `GapVertexCoverFraction (1 / √2 + ε) (1 - 2 * ε)`. -/
theorem polyTimeReducible_gapIS_gapVertexCoverFraction {ε : ℝ} (hε : 0 < ε)
    (hgap : 1 / Real.sqrt 2 + ε ≤ 1 - 2 * ε) :
    PromiseProblem.PolyTimeReducible encGraph encGraph
      (GapIS (1 - 1 / Real.sqrt 2 - ε) ε) (GapVertexCoverFraction (1 / Real.sqrt 2 +
        ε) (1 - 2 * ε)) := by
  refine ⟨id, ComputableInPolyTime.id', fun G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hpos, hind⟩ := hG
    change (G.vertexCoverNum : ℝ) ≤ (1 / Real.sqrt 2 + ε) * (G.vertices.toFinset.card : ℝ)
    have hvc := Graph.vertexCoverNum_eq_card_sub_indepNum G
    have hle := Graph.indepNum_le_card G
    rw [hvc, Nat.cast_sub hle]
    linarith
  · obtain ⟨_, hpos, hind⟩ := hG
    refine ⟨hgap, ?_⟩
    change (1 - 2 * ε) * (G.vertices.toFinset.card : ℝ) < (G.vertexCoverNum : ℝ)
    have hvc := Graph.vertexCoverNum_eq_card_sub_indepNum G
    have hle := Graph.indepNum_le_card G
    have hpos' : (0 : ℝ) < G.vertices.toFinset.card := by exact_mod_cast hpos
    rw [hvc, Nat.cast_sub hle]
    nlinarith

/-- **Corollary of Theorem 1.7 (ratio-`(√2 - ε)` Vertex Cover)**: `GapIS` implies NP-hardness of
`GapVertexCover (√2 - ε)` for every `ε > 0`. -/
theorem transitiveTwoToTwoConjecture_implies_gapVertexCover_npHard
    (hConj : TransitiveTwoToTwoConjecture) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < Real.sqrt 2 - 1) :
    PromiseProblem.NPHard encVertexCoverInstance (GapVertexCover (Real.sqrt 2 - ε)) := by
  -- Pick `ε₁ > 0` small enough that `(√2 - ε) * (1/√2 + 2ε₁) < 1 - ε₁` and `ε₁ < 1 - 1/√2 - ε₁`,
  -- then pick rational `num / den ∈ (1/√2 + ε₁, 1/√2 + 2ε₁)` and reduce via `disjointGraphCopies
  -- den`!
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set ε₁ : ℝ := min (ε / (10 * Real.sqrt 2)) (1 / 100)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_1 : ε₁ ≤ ε / (10 * Real.sqrt 2) := min_le_left _ _
  have hε₁_2 : ε₁ ≤ 1 / 100 := min_le_right _ _
  have hgap : ε₁ < 1 - 1 / Real.sqrt 2 - ε₁ := by
    have h1 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : 1 / Real.sqrt 2 < 5 / 7 := by rw [div_lt_div_iff₀ hsqrt2_pos (by norm_num)]; linarith
    linarith
  have hratio_lt : (Real.sqrt 2 - ε) * (1 / Real.sqrt 2 + 2 * ε₁) < 1 - ε₁ := by
    have h1 : (Real.sqrt 2 - ε) * (1 / Real.sqrt 2) = 1 - ε / Real.sqrt 2 := by
      field_simp [hsqrt2_pos.ne']
    have h2 : ε₁ * (2 * Real.sqrt 2 + 1) < ε / Real.sqrt 2 := by
      have h3 : 2 * Real.sqrt 2 + 1 < 5 := by linarith
      have h4 : ε₁ * 5 ≤ ε / (2 * Real.sqrt 2) := by
        have := mul_le_mul_of_nonneg_right hε₁_1 (by norm_num : (0 : ℝ) ≤ 5)
        linarith [show ε / (10 * Real.sqrt 2) * 5 = ε / (2 * Real.sqrt 2) by ring]
      have h5 : ε / (2 * Real.sqrt 2) < ε / Real.sqrt 2 := by
        rw [div_lt_div_iff₀ (by positivity) hsqrt2_pos]; nlinarith
      nlinarith
    nlinarith
  obtain ⟨q, hq_lo, hq_hi⟩ :=
    exists_rat_btwn (show 1 / Real.sqrt 2 + ε₁ < 1 / Real.sqrt 2 + 2 * ε₁ by linarith)
  set num : ℕ := q.num.toNat
  set den : ℕ := q.den
  have hden_pos : 0 < den := q.den_pos
  have hnum_eq : (num : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 (by
    have : (0 : ℝ) < (q : ℝ) := by linarith [show 0 < 1 / Real.sqrt 2 by positivity]
    exact_mod_cast this.le))
  have hq_eq : (q : ℝ) = (num : ℝ) / (den : ℝ) := by rw [Rat.cast_def, ← hnum_eq, Int.cast_natCast]
  have hnum_pos : 0 < num := by
    have : (0 : ℝ) < (num : ℝ) / (den : ℝ) :=
      hq_eq ▸ (by linarith [show 0 < 1 / Real.sqrt 2 by positivity])
    have : (0 : ℝ) < (num : ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast hden_pos)).1 this
    exact_mod_cast this
  let red : Cslib.Complexity.Graph → VertexCoverInstance := fun G =>
    ⟨disjointGraphCopies den G, num * G.vertices.toFinset.card⟩
  have hred_poly : ComputableInPolyTime red encGraph encVertexCoverInstance := by
    have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices.toFinset.card)
        encGraph encNat := by
      simp_rw [← Graph.length_distinctVertices]
      exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact encVertexCoverInstance_mk_polyTime (computableInPolyTime_disjointGraphCopies den)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const num) hn)
  refine (transitiveTwoToTwoConjecture_implies_gapIS_npHard hConj hε₁_pos hgap).trans
    ⟨red, hred_poly, fun G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨_, hind⟩ := hG
    change ((disjointGraphCopies den G).vertexCoverNum : ℝ) ≤
      ((num * G.vertices.toFinset.card : ℕ) : ℝ)
    rw [vertexCoverNum_disjointGraphCopies, Nat.cast_mul, Nat.cast_mul,
      Graph.vertexCoverNum_eq_card_sub_indepNum, Nat.cast_sub (Graph.indepNum_le_card G)]
    have hq_mul : (1 / Real.sqrt 2 + ε₁) * (den : ℝ) ≤ (num : ℝ) := by
      have := (le_div_iff₀ (by exact_mod_cast hden_pos : (0 : ℝ) < den)).1 (hq_eq ▸ hq_lo.le)
      exact this
    nlinarith [show (0 : ℝ) ≤ G.vertices.toFinset.card from Nat.cast_nonneg _]
  · obtain ⟨_, hpos, hind⟩ := hG
    have hpos_r : (0 : ℝ) < G.vertices.toFinset.card := by exact_mod_cast hpos
    have hden_r : (0 : ℝ) < den := by exact_mod_cast hden_pos
    have hnum_r : (0 : ℝ) < num := by exact_mod_cast hnum_pos
    have hgt : (Real.sqrt 2 - ε) * ((num * G.vertices.toFinset.card : ℕ) : ℝ) ≤
        ((disjointGraphCopies den G).vertexCoverNum : ℝ) := by
      rw [vertexCoverNum_disjointGraphCopies, Nat.cast_mul, Nat.cast_mul,
        Graph.vertexCoverNum_eq_card_sub_indepNum, Nat.cast_sub (Graph.indepNum_le_card G)]
      have hq_upper : (num : ℝ) < (1 / Real.sqrt 2 + 2 * ε₁) * (den : ℝ) := by
        exact (div_lt_iff₀ hden_r).1 (hq_eq ▸ hq_hi)
      by_cases hr0 : 0 ≤ Real.sqrt 2 - ε
      · have h1 : (Real.sqrt 2 - ε) * (num : ℝ) ≤
        (Real.sqrt 2 - ε) * ((1 / Real.sqrt 2 + 2 * ε₁) * (den : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_upper.le hr0
        have h2 : (Real.sqrt 2 - ε) * (1 / Real.sqrt 2 + 2 * ε₁) * (den : ℝ) ≤
          (1 - ε₁) * (den : ℝ) :=
          mul_le_mul_of_nonneg_right hratio_lt.le hden_r.le
        nlinarith
      · push Not at hr0
        have h1 : (Real.sqrt 2 - ε) * ((num : ℝ) * (G.vertices.toFinset.card : ℝ)) < 0 :=
          mul_neg_of_neg_of_pos hr0 (mul_pos hnum_r hpos_r)
        have h2 : 0 ≤ (den : ℝ) * ((G.vertices.toFinset.card : ℝ) - (G.indepNum : ℝ)) := by
          have hind_le : (G.indepNum : ℝ) ≤ G.vertices.toFinset.card := by
            exact_mod_cast Graph.indepNum_le_card G
          exact mul_nonneg hden_r.le (by linarith)
        linarith
    rw [GapVertexCover, PromiseProblem.mem_no_gapMin]
    refine ⟨hgt, ?_⟩
    dsimp only [red]
    push_cast
    simpa [one_mul] using
      mul_lt_mul_of_pos_right (show (1 : ℝ) < Real.sqrt 2 - ε by linarith) (mul_pos hnum_r hpos_r)

end Papers.toc_v021a010
