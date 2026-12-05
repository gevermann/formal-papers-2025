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

public import Papers.toc_v021a010.KneserJunta
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 2a): Unweighted Kneser Blow-Up Graph Construction and Weight Identities

This module defines the unweighted Kneser blow-up reduction `twoToTwoToISGraph L a b` from
`GapTransitiveTwoToTwo` to `GapIS` (Appendix A.2 of Khot–Minzer–Safra, Theory of Computing 2025,
`toc-v021a010`), proves its polynomial-time computability
(`computableInPolyTime_twoToTwoToISGraph`), and establishes the rational-weight cloud identities
(`cloudSize_eq`, `subsetWeight_eq_bernoulliWeight`) used in the completeness and soundness analysis.

## Main definitions

* `Papers.«toc-v021a010».subsetWeight`, `Papers.«toc-v021a010».cloudElements`,
  `Papers.«toc-v021a010».cloudSize`, `Papers.«toc-v021a010».intraCloudPairs`,
  `Papers.«toc-v021a010».crossCloudPairs`: weighted Kneser cloud combinatorics.
* `Papers.«toc-v021a010».twoToTwoToISGraph`: polynomial-time unweighted Kneser blow-up reduction.

## Main results

* `Papers.«toc-v021a010».computableInPolyTime_twoToTwoToISGraph`.
* `Papers.«toc-v021a010».cloudSize_eq`.
* `Papers.«toc-v021a010».subsetWeight_eq_bernoulliWeight`.
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.BitString Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-! ### Unweighted Kneser blow-up reduction -/

/-- Number of copies assigned to subset `A : Fin L → Bool` under rational bias `a / b`:
`0` if `A = ∅`, else `a ^ |A| * (b - a) ^ (L - |A|)`. -/
@[expose] def subsetWeight (L a b : ℕ) (A : Fin L → Bool) : ℕ :=
  if A = fun _ => false then 0
  else a ^ (Finset.univ.filter fun σ : Fin L => A σ = true).card *
    (b - a) ^ (Finset.univ.filter fun σ : Fin L => A σ = false).card

/-- Formula for `subsetWeight`. -/
theorem subsetWeight_eq (L a b : ℕ) (A : Fin L → Bool) :
    subsetWeight L a b A =
      if A = fun _ => false then 0
      else a ^ (Finset.univ.filter fun σ : Fin L => A σ = true).card *
        (b - a) ^ (Finset.univ.filter fun σ : Fin L => A σ = false).card :=
  rfl

/-- Enumeration of nonempty weighted cloud elements `(A, t)` inside one cloud (`Fin L → Bool` with
`t < subsetWeight L a b A`). -/
@[expose] noncomputable def cloudElements (L a b : ℕ) : List ((Fin L → Bool) × ℕ) :=
  (Finset.univ.val.toList).flatMap fun A : Fin L → Bool =>
    (List.range (subsetWeight L a b A)).map fun t => (A, t)

/-- Formula for `cloudElements`. -/
theorem cloudElements_eq (L a b : ℕ) :
    cloudElements L a b =
      (Finset.univ.val.toList).flatMap fun A : Fin L → Bool =>
        (List.range (subsetWeight L a b A)).map fun t => (A, t) :=
  rfl

/-- Total unweighted size of one cloud `|cloudElements L a b|`. -/
@[expose] noncomputable def cloudSize (L a b : ℕ) : ℕ :=
  (cloudElements L a b).length

/-- Fixed finite list of intra-cloud Kneser conflict pairs `(idx₁, idx₂)` inside one cloud. -/
@[expose] noncomputable def intraCloudPairs (L a b : ℕ) : List (ℕ × ℕ) :=
  let elems := (cloudElements L a b).zipIdx
  elems.flatMap fun p₁ =>
    (elems.filter fun p₂ =>
      decide (∀ σ : Fin L, !(p₁.1.1 σ && p₂.1.1 σ))).map fun p₂ => (p₁.2, p₂.2)

/-- Formula for `intraCloudPairs`. -/
theorem intraCloudPairs_eq (L a b : ℕ) :
    intraCloudPairs L a b =
      ((cloudElements L a b).zipIdx).flatMap fun p₁ =>
        (((cloudElements L a b).zipIdx).filter fun p₂ =>
          decide (∀ σ : Fin L, !(p₁.1.1 σ && p₂.1.1 σ))).map fun p₂ => (p₁.2, p₂.2) :=
  rfl

/-- Cross-cloud conflict pairs `(idx₁, idx₂)` for a binary constraint `Φ : Fin L → Fin L → Bool`. -/
@[expose] noncomputable def crossCloudPairs (L a b : ℕ) (Φ : Fin L → Fin L → Bool) :
    List (ℕ × ℕ) :=
  let elems := (cloudElements L a b).zipIdx
  elems.flatMap fun p₁ =>
    (elems.filter fun p₂ =>
      decide (∀ σ₁ σ₂ : Fin L, p₁.1.1 σ₁ = true → p₂.1.1 σ₂ = true → Φ σ₁ σ₂ = false)).map
      fun p₂ => (p₁.2, p₂.2)

/-- Formula for `crossCloudPairs`. -/
theorem crossCloudPairs_eq (L a b : ℕ) (Φ : Fin L → Fin L → Bool) :
    crossCloudPairs L a b Φ =
      ((cloudElements L a b).zipIdx).flatMap fun p₁ =>
        (((cloudElements L a b).zipIdx).filter fun p₂ =>
          decide (∀ σ₁ σ₂ : Fin L, p₁.1.1 σ₁ = true → p₂.1.1 σ₂ = true → Φ σ₁ σ₂ = false)).map
          fun p₂ => (p₁.2, p₂.2) :=
  rfl

/-- The unweighted Kneser blow-up reduction `twoToTwoToISGraph L a b` mapping a Transitive 2-to-2
Game `g` to a `Cslib.Complexity.Graph`. -/
@[expose] noncomputable def twoToTwoToISGraph (L a b : ℕ)
    (g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool)) :
    Cslib.Complexity.Graph :=
  let M := cloudSize L a b
  let verts := List.range (g.vertices * M)
  let intra := (List.range g.vertices).flatMap fun x =>
    (intraCloudPairs L a b).map fun p => (x * M + p.1, x * M + p.2)
  let cross := g.edges.flatMap fun e =>
    (crossCloudPairs L a b e.constraint).map fun p => (e.src * M + p.1, e.dst * M + p.2)
  ⟨verts, intra ++ cross⟩

/-- Edge list of `twoToTwoToISGraph L a b g`. -/
theorem twoToTwoToISGraph_edges (L a b : ℕ)
    (g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool)) :
    (twoToTwoToISGraph L a b g).edges =
      ((List.range g.vertices).flatMap fun x =>
        (intraCloudPairs L a b).map fun p => (x * cloudSize L a b + p.1, x * cloudSize L a b + p.2))
        ++
      (g.edges.flatMap fun e =>
        (crossCloudPairs L a b e.constraint).map fun p =>
          (e.src * cloudSize L a b + p.1, e.dst * cloudSize L a b + p.2)) :=
  rfl

/-- `twoToTwoToISGraph L a b` is computable in polynomial time for any fixed constants
`L, a, b`. -/
theorem computableInPolyTime_twoToTwoToISGraph (L a b : ℕ) :
    ComputableInPolyTime (twoToTwoToISGraph L a b)
      (Cslib.PCP.Encoded.Graph.encoding (encConstraintTable (α := Fin L))) encGraph := by
  let M := cloudSize L a b
  have hV :
      ComputableInPolyTime (fun g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) => g.vertices)
        (Cslib.PCP.Encoded.Graph.encoding (encConstraintTable (α := Fin L))) encUnary :=
    Cslib.PCP.Encoded.Graph.isPolyTime_vertices ComputableInPolyTime.id'
  have hE :
      ComputableInPolyTime (fun g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) => g.edges)
        (Cslib.PCP.Encoded.Graph.encoding (encConstraintTable (α := Fin L)))
        (encList (Cslib.PCP.Encoded.Edge.encoding (encConstraintTable (α := Fin L)))) :=
    Cslib.PCP.Encoded.Graph.isPolyTime_edges ComputableInPolyTime.id'
  have hverts : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) => List.range (g.vertices * M))
      (Cslib.PCP.Encoded.Graph.encoding (encConstraintTable (α := Fin L))) (encList encNat) := by
    have hmul : ComputableInPolyTime
        (fun g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) => g.vertices * M)
        (Cslib.PCP.Encoded.Graph.encoding (encConstraintTable (α := Fin L))) encUnary :=
      ComputableInPolyTime.unary_mul.comp (hV.prod (ComputableInPolyTime.const M))
    exact ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hmul)).of_enc_eq fun g => by simp
  have hintra : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) =>
        (List.range g.vertices).flatMap fun x =>
          (intraCloudPairs L a b).map fun p => (x * M + p.1, x * M + p.2))
      (Cslib.PCP.Encoded.Graph.encoding (encConstraintTable (α := Fin L)))
      (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hV) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat))
        (intraCloudPairs L a b)) ?_
    let encG := Cslib.PCP.Encoded.Graph.encoding (encConstraintTable (α := Fin L))
    let encQ := encPair (encPair encG encUnary) (encPair encNat encNat)
    have hx : ComputableInPolyTime
        (fun q : (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) × ℕ) × (ℕ × ℕ) => q.1.2 * M)
        encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul.comp
          (((ComputableInPolyTime.snd encG encUnary).comp
            (ComputableInPolyTime.fst (encPair encG encUnary) (encPair encNat encNat))).prod
            (ComputableInPolyTime.const M)))
    have hp1 : ComputableInPolyTime
        (fun q : (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) × ℕ) × (ℕ × ℕ) => q.2.1)
        encQ encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encG encUnary) (encPair encNat encNat))
    have hp2 : ComputableInPolyTime
        (fun q : (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) × ℕ) × (ℕ × ℕ) => q.2.2)
        encQ encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encG encUnary) (encPair encNat encNat))
    exact (ComputableInPolyTime.binary_add' hx hp1).prod
      (ComputableInPolyTime.binary_add' hx hp2)
  have hcross : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) =>
        g.edges.flatMap fun e =>
          (crossCloudPairs L a b e.constraint).map fun p => (e.src * M + p.1, e.dst * M + p.2))
      (Cslib.PCP.Encoded.Graph.encoding (encConstraintTable (α := Fin L)))
      (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hE ?_
    let encG := Cslib.PCP.Encoded.Graph.encoding (encConstraintTable (α := Fin L))
    let encEdge := Cslib.PCP.Encoded.Edge.encoding (encConstraintTable (α := Fin L))
    let encGE := encPair encG encEdge
    let encQ := encPair encGE (encPair encNat encNat)
    have htable : ComputableInPolyTime (crossCloudPairs L a b)
        (encConstraintTable (α := Fin L)) (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.of_finite _
    have hlist : ComputableInPolyTime
        (fun q : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) ×
            Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool) =>
          crossCloudPairs L a b q.2.constraint)
        encGE (encList (encPair encNat encNat)) :=
      htable.comp (Cslib.PCP.Encoded.Edge.isPolyTime_constraint
        (ComputableInPolyTime.snd encG encEdge))
    refine ComputableInPolyTime.mapWithInput hlist ?_
    have hedge : ComputableInPolyTime
        (fun q : (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) ×
            Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool)) × (ℕ × ℕ) => q.1.2)
        encQ encEdge :=
      (ComputableInPolyTime.snd encG encEdge).comp
        (ComputableInPolyTime.fst encGE (encPair encNat encNat))
    have hsrc : ComputableInPolyTime
        (fun q : (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) ×
            Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool)) × (ℕ × ℕ) => q.1.2.src * M)
        encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul.comp
          ((Cslib.PCP.Encoded.Edge.isPolyTime_src hedge).prod (ComputableInPolyTime.const M)))
    have hdst : ComputableInPolyTime
        (fun q : (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) ×
            Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool)) × (ℕ × ℕ) => q.1.2.dst * M)
        encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul.comp
          ((Cslib.PCP.Encoded.Edge.isPolyTime_dst hedge).prod (ComputableInPolyTime.const M)))
    have hp1 : ComputableInPolyTime
        (fun q : (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) ×
            Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool)) × (ℕ × ℕ) => q.2.1)
        encQ encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd encGE (encPair encNat encNat))
    have hp2 : ComputableInPolyTime
        (fun q : (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool) ×
            Cslib.PCP.Encoded.Edge (Fin L → Fin L → Bool)) × (ℕ × ℕ) => q.2.2)
        encQ encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd encGE (encPair encNat encNat))
    exact (ComputableInPolyTime.binary_add' hsrc hp1).prod
      (ComputableInPolyTime.binary_add' hdst hp2)
  have hedges := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hintra.prod hcross)
  exact (hverts.prod hedges).of_enc_eq fun _ => rfl

/-- Sum of `subsetWeight L a b A` over all `A` equals `b ^ L - (b - a) ^ L`. -/
theorem cloudSize_eq {L a b : ℕ} (hab : a ≤ b) :
    cloudSize L a b = b ^ L - (b - a) ^ L := by
  have hsum_all : ∑ A : Fin L → Bool,
      (a ^ (Finset.univ.filter fun σ : Fin L => A σ = true).card *
        (b - a) ^ (Finset.univ.filter fun σ : Fin L => A σ = false).card) = b ^ L := by
    have hpt (A : Fin L → Bool) :
        a ^ (Finset.univ.filter fun σ : Fin L => A σ = true).card *
          (b - a) ^ (Finset.univ.filter fun σ : Fin L => A σ = false).card =
        ∏ σ : Fin L, if A σ = true then a else b - a := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ : Fin L => A σ = true)]
      congr 1
      · calc a ^ _ = ∏ _σ ∈ Finset.univ.filter (fun σ => A σ = true), a :=
              (Finset.prod_const _).symm
          _ = _ := Finset.prod_congr rfl fun σ hσ => by simp [(Finset.mem_filter.1 hσ).2]
      · have hfilt : (Finset.univ.filter fun σ : Fin L => ¬A σ = true) =
            Finset.univ.filter fun σ : Fin L => A σ = false := by ext σ; cases A σ <;> simp
        rw [hfilt]
        calc (b - a) ^ _ = ∏ _σ ∈ Finset.univ.filter (fun σ => A σ = false), (b - a) :=
              (Finset.prod_const _).symm
          _ = _ := Finset.prod_congr rfl fun σ hσ => by simp [(Finset.mem_filter.1 hσ).2]
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (_ : Fin L) (t : Bool) => if t = true then a else b - a)]
    have hfac : ∑ t : Bool, (if t = true then a else b - a) = b := by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]; omega
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlen : cloudSize L a b = ∑ A : Fin L → Bool, subsetWeight L a b A := by
    unfold cloudSize cloudElements
    rw [List.length_flatMap]
    have hmap : ((Finset.univ : Finset (Fin L → Bool)).val.toList.map fun A =>
        ((List.range (subsetWeight L a b A)).map fun t => (A, t)).length) =
        (Finset.univ : Finset (Fin L → Bool)).val.toList.map (subsetWeight L a b) := by
      refine List.map_congr_left fun A _ => by rw [List.length_map, List.length_range]
    rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rfl
  rw [hlen]
  have hzero : (fun _ : Fin L => false) ∈ (Finset.univ : Finset (Fin L → Bool)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hzero] at hsum_all ⊢
  have hsub_eq : ∑ A ∈ Finset.univ.erase (fun _ : Fin L => false), subsetWeight L a b A =
      ∑ A ∈ Finset.univ.erase (fun _ : Fin L => false),
        a ^ (Finset.univ.filter fun σ : Fin L => A σ = true).card *
          (b - a) ^ (Finset.univ.filter fun σ : Fin L => A σ = false).card :=
    Finset.sum_congr rfl fun A hA => by simp [subsetWeight, (Finset.mem_erase.1 hA).1]
  have h0_term : subsetWeight L a b (fun _ => false) = 0 := by simp [subsetWeight]
  have h0_all :
      a ^ (Finset.univ.filter fun σ : Fin L => (fun _ : Fin L => false) σ = true).card *
        (b - a) ^ (Finset.univ.filter fun σ : Fin L => (fun _ : Fin L => false) σ = false).card =
      (b - a) ^ L := by simp
  rw [h0_term, zero_add, hsub_eq]
  rw [h0_all] at hsum_all
  omega

/-- Exact rational-weight relation between `subsetWeight L a b A` and `bernoulliWeight (a / b) A`:
for `A ≠ ∅` and `0 < b`, `a ≤ b`,
`(subsetWeight L a b A : ℝ) = b ^ L * bernoulliWeight (a / b) A`. -/
theorem subsetWeight_eq_bernoulliWeight {L a b : ℕ} (hab : a ≤ b) (hb : 0 < b)
    {A : Fin L → Bool} (hA : A ≠ fun _ => false) :
    (subsetWeight L a b A : ℝ) = ((b : ℝ) ^ L) * bernoulliWeight ((a : ℝ) / (b : ℝ)) A := by
  simp only [subsetWeight, ite_eq_right hA, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hab]
  unfold bernoulliWeight
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hfac (σ : Fin L) :
      (if A σ = true then (a : ℝ) / (b : ℝ) else 1 - (a : ℝ) / (b : ℝ)) =
        (if A σ = true then (a : ℝ) else (b : ℝ) - (a : ℝ)) / (b : ℝ) := by
    cases A σ
    · simp; field_simp [hb_ne]
    · simp
  simp_rw [hfac, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_div_cancel₀ _ (pow_ne_zero L hb_ne)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ : Fin L => A σ = true)]
  congr 1
  · calc (a : ℝ) ^ _ = ∏ _σ ∈ Finset.univ.filter (fun σ => A σ = true), (a : ℝ) :=
          (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun σ hσ => by simp [(Finset.mem_filter.1 hσ).2]
  · have hfilt : (Finset.univ.filter fun σ : Fin L => ¬A σ = true) =
        Finset.univ.filter fun σ : Fin L => A σ = false := by ext σ; cases A σ <;> simp
    rw [hfilt]
    calc ((b : ℝ) - (a : ℝ)) ^ _ =
          ∏ _σ ∈ Finset.univ.filter (fun σ => A σ = false), ((b : ℝ) - (a : ℝ)) :=
          (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun σ hσ => by simp [(Finset.mem_filter.1 hσ).2]

end Papers.toc_v021a010
