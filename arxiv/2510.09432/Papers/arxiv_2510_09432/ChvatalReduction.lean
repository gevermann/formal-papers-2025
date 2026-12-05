module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Vroon, Hans L. Bodlaender, "On Stable
   Cutsets in General and Minimum Degree Constrained Graphs", arXiv:2510.09432v1,
   https://arxiv.org/abs/2510.09432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import Papers.arxiv_2510_09432.Defs

import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chvátal Reduction: `PositiveOneInExactThreeSAT ≤_p MatchingCut`

This module formalizes Chvátal's polynomial-time many-one reduction from
`PositiveOneInExactThreeSAT` to `MatchingCut` on multi-tape Turing machines
(`chvatalCore`, `chvatalToMatchingCut`, `polyTimeReducible_PositiveOneInExactThreeSAT_MatchingCut`),
which underpins the `NP`-completeness of `StableCutset` and **Theorem 24** of Vroon and Bodlaender
(`arXiv:2510.09432`, `scsminimumdegreec.tex:6-20`).
-/

public section

namespace Papers.arxiv_2510_09432

open PaperLib
open Cslib.Logic.PL Turing.MultiTapeTM

/-! ## Canonical Duplicate-Free Edge Enumeration -/

theorem computableInPolyTime_natRangeList {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ List.range (n x)) enc (encList encNat) := by
  have h := ComputableInPolyTime.mapWithInput (f := fun _ i ↦ i)
    (ComputableInPolyTime.range.comp hn)
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  simpa using h

private theorem computableInPolyTime_unary_add_comp {γ : Type} {enc : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ f x + g x) enc encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod hg)

private theorem computableInPolyTime_unary_mul_comp {γ : Type} {enc : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ f x * g x) enc encUnary :=
  ComputableInPolyTime.unary_mul.comp (hf.prod hg)

attribute [local fun_prop] computableInPolyTime_unary_add_comp computableInPolyTime_unary_mul_comp

/-- Canonical duplicate-free undirected edge list `(i, j)` (`0 ≤ i < j < n`) of `G` indexed over
positions in `G.distinctVertices`. -/
def canonIndexEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i ↦
    (List.range n).flatMap fun j ↦
      if decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0) then [(i, j)] else []

theorem computableInPolyTime_canonIndexEdges :
    ComputableInPolyTime canonIndexEdges Cslib.Complexity.encGraph
      (encList (encPair encUnary encUnary)) := by
  have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      Cslib.Complexity.encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hr : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ List.range G.distinctVertices.length)
      Cslib.Complexity.encGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  let enc2 := encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary
  have hG2 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.1) enc2 Cslib.Complexity.encGraph := by
    dsimp only [enc2]; fun_prop
  have hi2 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.2) enc2 encUnary := by
    dsimp only [enc2]; fun_prop
  have hj2 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.2) enc2 encUnary := by
    dsimp only [enc2]; fun_prop
  have hvi : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.1.distinctVertices.getD p.1.2 0)
      enc2 encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      ((hV.comp hG2).prod hi2)
  have hvj : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.1.distinctVertices.getD p.2 0)
      enc2 encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      ((hV.comp hG2).prod hj2)
  have hbody : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
        if decide (p.1.2 < p.2) &&
            p.1.1.adjBool (p.1.1.distinctVertices.getD p.1.2 0)
              (p.1.1.distinctVertices.getD p.2 0) then
          [(p.1.2, p.2)]
        else ([] : List (ℕ × ℕ)))
      enc2 (encList (encPair encUnary encUnary)) := by
    have hcond : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ decide (p.1.2 < p.2) &&
          p.1.1.adjBool (p.1.1.distinctVertices.getD p.1.2 0)
            (p.1.1.distinctVertices.getD p.2 0)) enc2 encBool := by
      dsimp only [enc2]; fun_prop
    exact hcond.ite (by dsimp only [enc2]; fun_prop) (.const [])
  have hinner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        (List.range p.1.distinctVertices.length).flatMap fun j ↦
          if decide (p.2 < j) &&
              p.1.adjBool (p.1.distinctVertices.getD p.2 0)
                (p.1.distinctVertices.getD j 0) then
            [(p.2, j)]
          else [])
      (encPair Cslib.Complexity.encGraph encUnary) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.flatMapWithInput (hr.comp (ComputableInPolyTime.fst _ _)) hbody
  unfold canonIndexEdges
  exact ComputableInPolyTime.flatMapWithInput hr hinner

theorem mem_canonIndexEdges_iff (G : Cslib.Complexity.Graph) (p : ℕ × ℕ) :
    p ∈ canonIndexEdges G ↔
      p.1 < p.2 ∧ p.2 < G.distinctVertices.length ∧
        G.adjBool (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) = true := by
  rcases p with ⟨i, j⟩
  simp only [canonIndexEdges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i', hi', j', hj', hm⟩
    split_ifs at hm with hc
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1, hj', hc.2⟩
    · simp at hm
  · rintro ⟨hij, hj, hadj⟩
    refine ⟨i, by omega, j, hj, ?_⟩
    simp only [hij, hadj, decide_true, Bool.true_and, ↓reduceIte, List.mem_singleton]

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem computableInPolyTime_edgeCons {γ : Type} {enc : γ ↪ List Bool}
    {a b : γ → ℕ} {rest : γ → List (ℕ × ℕ)}
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hr : ComputableInPolyTime rest enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x ↦ (a x, b x) :: rest x) enc (encList (encPair encNat encNat)) := by
  fun_prop

theorem nodup_canonIndexEdges (G : Cslib.Complexity.Graph) :
    (canonIndexEdges G).Nodup := by
  unfold canonIndexEdges
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ List.nodup_flatMap.mpr
    ⟨fun j _ ↦ by split_ifs <;> simp,
      List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne ↦
        List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩,
    List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦
      List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  · dsimp only at hx₁ hx₂
    split_ifs at hx₁ hx₂
    all_goals simp only [List.mem_singleton, List.not_mem_nil] at hx₁ hx₂
    subst hx₁; exact hne (Prod.mk.inj hx₂).2
  · dsimp only at hx₁ hx₂
    rw [List.mem_flatMap] at hx₁ hx₂
    obtain ⟨j₁, _, hm₁⟩ := hx₁
    obtain ⟨j₂, _, hm₂⟩ := hx₂
    split_ifs at hm₁ hm₂
    all_goals simp only [List.mem_singleton, List.not_mem_nil] at hm₁ hm₂
    subst hm₁; exact hne (Prod.mk.inj hm₂).1

/-! ## `MatchingCut` and Chvátal's 3-Vertex-per-Clause Gadget -/

/-- The **Matching Cut** decision problem on binary-encoded graphs `Cslib.Complexity.Graph`. -/
def MatchingCut : Set Cslib.Complexity.Graph :=
  {H | PaperLib.SimpleGraph.HasMatchingCut H.induced}

@[simp]
theorem mem_MatchingCut_iff (H : Cslib.Complexity.Graph) :
    H ∈ MatchingCut ↔ PaperLib.SimpleGraph.HasMatchingCut H.induced := Iff.rfl

/-- Chvátal's 3-vertex-per-clause `PositiveOneInExactThreeSAT` → `MatchingCut` gadget `H_φ`. -/
def chvatalCore (φ : CNF ℕ) : Cslib.Complexity.Graph :=
  let dvs := φ.distinctVars
  let r := dvs.length
  let m := φ.length
  let sHub := r + 2 * m + 3
  let sVar := 2 * m + 3
  let N := 2 * sHub + r * sVar + 3 * m
  let tVert (k : ℕ) : ℕ := k
  let fVert (k : ℕ) : ℕ := sHub + k
  let vVert (i k : ℕ) : ℕ := 2 * sHub + i * sVar + k
  let pVert (j : ℕ) : ℕ := 2 * sHub + r * sVar + 3 * j
  let q1Vert (j : ℕ) : ℕ := 2 * sHub + r * sVar + 3 * j + 1
  let q2Vert (j : ℕ) : ℕ := 2 * sHub + r * sVar + 3 * j + 2
  { vertices := List.range N
    edges :=
      ((List.range sHub).flatMap fun a ↦
        (List.range sHub).flatMap fun b ↦ if a < b then [(tVert a, tVert b)] else []) ++
      ((List.range sHub).flatMap fun a ↦
        (List.range sHub).flatMap fun b ↦ if a < b then [(fVert a, fVert b)] else []) ++
      ((List.range r).flatMap fun i ↦
        (List.range sVar).flatMap fun a ↦
          (List.range sVar).flatMap fun b ↦ if a < b then [(vVert i a, vVert i b)] else []) ++
      ((List.range r).flatMap fun i ↦
        [(vVert i 0, tVert i), (vVert i 0, fVert i)]) ++
      (φ.zipIdx.flatMap fun ⟨c, j⟩ ↦
        let vars_c := c.map Prod.fst
        let ix := dvs.idxOf (vars_c.getD 0 0)
        let iy := dvs.idxOf (vars_c.getD 1 0)
        let iz := dvs.idxOf (vars_c.getD 2 0)
        [(pVert j, vVert ix (2 * j + 1)), (pVert j, vVert iy (2 * j + 1)),
         (pVert j, vVert iz (2 * j + 1)), (pVert j, fVert (r + 2 * j)),
         (pVert j, fVert (r + 2 * j + 1)), (q1Vert j, vVert ix (2 * j + 2)),
         (q1Vert j, vVert iy (2 * j + 2)), (q1Vert j, q2Vert j),
         (q2Vert j, vVert iz (2 * j + 2)), (q2Vert j, tVert (r + 2 * j)),
         (q2Vert j, tVert (r + 2 * j + 1))]) }

theorem computableInPolyTime_chvatalCore :
    ComputableInPolyTime chvatalCore Cslib.Complexity.encCNF Cslib.Complexity.encGraph := by
  have hdvs := Cslib.Complexity.SAT.computableInPolyTime_distinctVars
  have hr : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length)
      Cslib.Complexity.encCNF encUnary := (ComputableInPolyTime.length_list encNat).comp hdvs
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length)
      Cslib.Complexity.encCNF encUnary :=
    ComputableInPolyTime.length_list (encList (encPair encNat encBool))
  have hsHub : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.length + 2 * φ.length + 3)
      Cslib.Complexity.encCNF encUnary := by fun_prop
  have hsVar : ComputableInPolyTime (fun φ : CNF ℕ ↦ 2 * φ.length + 3)
      Cslib.Complexity.encCNF encUnary := by fun_prop
  have hN : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 2 * (φ.distinctVars.length + 2 * φ.length + 3) +
        φ.distinctVars.length * (2 * φ.length + 3) + 3 * φ.length)
      Cslib.Complexity.encCNF encUnary := by fun_prop
  have hverts := computableInPolyTime_natRangeList hN
  have hltEdge : ∀ {γ : Type} {enc : γ ↪ List Bool} {i j fa fb : γ → ℕ},
      ComputableInPolyTime (fun p ↦ decide (i p < j p)) enc encBool →
      ComputableInPolyTime fa enc encNat → ComputableInPolyTime fb enc encNat →
      ComputableInPolyTime (fun p ↦ if i p < j p then [(fa p, fb p)] else [])
        enc (encList (encPair encNat encNat)) := fun {γ enc i j fa fb} hcond ha hb ↦ by
    have : (fun p ↦ if i p < j p then [(fa p, fb p)] else ([] : List (ℕ × ℕ))) =
        fun p ↦ if decide (i p < j p) then [(fa p, fb p)] else [] := funext fun _ ↦ by simp
    rw [this]; exact hcond.ite (computableInPolyTime_edgeCons ha hb (.const [])) (.const [])
  have hT : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let sHub := φ.distinctVars.length + 2 * φ.length + 3
        (List.range sHub).flatMap fun a ↦
          (List.range sHub).flatMap fun b ↦ if a < b then [(a, b)] else [])
      Cslib.Complexity.encCNF (encList (encPair encNat encNat)) := by
    have hrHub := ComputableInPolyTime.range.comp hsHub
    have hcond : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦ decide (p.1.2 < p.2))
        (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encBool := by fun_prop
    have ha_b : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hb_b : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦ p.2)
        (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact ComputableInPolyTime.flatMapWithInput hrHub
      (ComputableInPolyTime.flatMapWithInput (hrHub.comp (ComputableInPolyTime.fst _ _))
        (hltEdge hcond ha_b hb_b))
  have hF : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let sHub := φ.distinctVars.length + 2 * φ.length + 3
        (List.range sHub).flatMap fun a ↦
          (List.range sHub).flatMap fun b ↦ if a < b then [(sHub + a, sHub + b)] else [])
      Cslib.Complexity.encCNF (encList (encPair encNat encNat)) := by
    have hrHub := ComputableInPolyTime.range.comp hsHub
    have hcond : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦ decide (p.1.2 < p.2))
        (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encBool := by fun_prop
    have hsH2 : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ ↦ p.1.1.distinctVars.length + 2 * p.1.1.length + 3)
        (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encUnary :=
      hsHub.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have ha_b : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ ↦ (p.1.1.distinctVars.length + 2 * p.1.1.length + 3) + p.1.2)
        (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hb_b : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ ↦ (p.1.1.distinctVars.length + 2 * p.1.1.length + 3) + p.2)
        (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact ComputableInPolyTime.flatMapWithInput hrHub
      (ComputableInPolyTime.flatMapWithInput (hrHub.comp (ComputableInPolyTime.fst _ _))
        (hltEdge hcond ha_b hb_b))
  have hVclq : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let r := φ.distinctVars.length
        let sHub := r + 2 * φ.length + 3
        let sVar := 2 * φ.length + 3
        (List.range r).flatMap fun i ↦
          (List.range sVar).flatMap fun a ↦
            (List.range sVar).flatMap fun b ↦
              if a < b then [(2 * sHub + i * sVar + a, 2 * sHub + i * sVar + b)] else [])
      Cslib.Complexity.encCNF (encList (encPair encNat encNat)) := by
    have hrr := ComputableInPolyTime.range.comp hr
    have hrV := ComputableInPolyTime.range.comp hsVar
    have hφ3 : ComputableInPolyTime (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1)
        (encPair (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encUnary)
        Cslib.Complexity.encCNF := by fun_prop
    have hsH3 := hsHub.comp hφ3
    have hsV3 := hsVar.comp hφ3
    have hcond : ComputableInPolyTime (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ ↦ decide (p.1.2 < p.2))
        (encPair (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encUnary)
        encBool := by fun_prop
    have hva : ComputableInPolyTime
        (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ ↦
          2 * (p.1.1.1.distinctVars.length + 2 * p.1.1.1.length + 3) +
            p.1.1.2 * (2 * p.1.1.1.length + 3) + p.1.2)
        (encPair (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encUnary)
        encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hvb : ComputableInPolyTime
        (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ ↦
          2 * (p.1.1.1.distinctVars.length + 2 * p.1.1.1.length + 3) +
            p.1.1.2 * (2 * p.1.1.1.length + 3) + p.2)
        (encPair (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary) encUnary)
        encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hφ2 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair Cslib.Complexity.encCNF encUnary) encUnary)
        Cslib.Complexity.encCNF := by fun_prop
    exact ComputableInPolyTime.flatMapWithInput hrr
      (ComputableInPolyTime.flatMapWithInput
        (hrV.comp (ComputableInPolyTime.fst Cslib.Complexity.encCNF encUnary))
        (ComputableInPolyTime.flatMapWithInput (hrV.comp hφ2) (hltEdge hcond hva hvb)))
  have hBridge : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let r := φ.distinctVars.length
        let sHub := r + 2 * φ.length + 3
        let sVar := 2 * φ.length + 3
        (List.range r).flatMap fun i ↦
          [(2 * sHub + i * sVar + 0, i), (2 * sHub + i * sVar + 0, sHub + i)])
      Cslib.Complexity.encCNF (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hr) ?_
    have hφ1 := ComputableInPolyTime.fst Cslib.Complexity.encCNF encUnary
    have hsH1 := hsHub.comp hφ1
    have hsV1 := hsVar.comp hφ1
    have hi1 := ComputableInPolyTime.snd Cslib.Complexity.encCNF encUnary
    have hv0 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ 2 * (p.1.distinctVars.length + 2 * p.1.length + 3) +
          p.2 * (2 * p.1.length + 3) + 0)
        (encPair Cslib.Complexity.encCNF encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have ht0 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.2)
        (encPair Cslib.Complexity.encCNF encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hi1
    have hf0 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ (p.1.distinctVars.length + 2 * p.1.length + 3) + p.2)
        (encPair Cslib.Complexity.encCNF encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact computableInPolyTime_edgeCons hv0 ht0
      (computableInPolyTime_edgeCons hv0 hf0 (.const []))
  have hClauses : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let dvs := φ.distinctVars
        let r := dvs.length
        let m := φ.length
        let sHub := r + 2 * m + 3
        let sVar := 2 * m + 3
        φ.zipIdx.flatMap fun ⟨c, j⟩ ↦
          let vars_c := c.map Prod.fst
          let ix := dvs.idxOf (vars_c.getD 0 0)
          let iy := dvs.idxOf (vars_c.getD 1 0)
          let iz := dvs.idxOf (vars_c.getD 2 0)
          [(2 * sHub + r * sVar + 3 * j, 2 * sHub + ix * sVar + (2 * j + 1)),
           (2 * sHub + r * sVar + 3 * j, 2 * sHub + iy * sVar + (2 * j + 1)),
           (2 * sHub + r * sVar + 3 * j, 2 * sHub + iz * sVar + (2 * j + 1)),
           (2 * sHub + r * sVar + 3 * j, sHub + (r + 2 * j)),
           (2 * sHub + r * sVar + 3 * j, sHub + (r + 2 * j + 1)),
           (2 * sHub + r * sVar + 3 * j + 1, 2 * sHub + ix * sVar + (2 * j + 2)),
           (2 * sHub + r * sVar + 3 * j + 1, 2 * sHub + iy * sVar + (2 * j + 2)),
           (2 * sHub + r * sVar + 3 * j + 1, 2 * sHub + r * sVar + 3 * j + 2),
           (2 * sHub + r * sVar + 3 * j + 2, 2 * sHub + iz * sVar + (2 * j + 2)),
           (2 * sHub + r * sVar + 3 * j + 2, r + 2 * j),
           (2 * sHub + r * sVar + 3 * j + 2, r + 2 * j + 1)])
      Cslib.Complexity.encCNF (encList (encPair encNat encNat)) := by
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.zipIdx) Cslib.Complexity.encCNF
        (encList (encPair (encList (encPair encNat encBool)) encUnary)) := by
      unfold Cslib.Complexity.encCNF; fun_prop
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    have hφC : ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ p.1)
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        Cslib.Complexity.encCNF :=
      ComputableInPolyTime.fst _ _
    have hrC := hr.comp hφC
    have hmC := hm.comp hφC
    have hsHC := hsHub.comp hφC
    have hsVC := hsVar.comp hφC
    have hjC : ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ p.2.2)
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encUnary := by fun_prop
    have hvars_c : ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ p.2.1.map Prod.fst)
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encList encNat) := by
      have hcC : ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ p.2.1)
          (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encList (encPair encNat encBool)) := by fun_prop
      have hmap : ComputableInPolyTime (List.map (Prod.fst (α := ℕ) (β := Bool)))
          (encList (encPair encNat encBool)) (encList encNat) := by fun_prop
      exact hmap.comp hcC
    have hidx_k : ∀ k : ℕ, ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ p.1.distinctVars.idxOf ((p.2.1.map Prod.fst).getD k 0))
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encUnary := by
      intro k
      have hget : ComputableInPolyTime
          (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ (p.2.1.map Prod.fst).getD k 0)
          (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          encNat :=
        (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
          (hvars_c.prod (.const k))
      exact ComputableInPolyTime.idxOfWithInput (hdvs.comp hφC) hget
    have hix := hidx_k 0; have hiy := hidx_k 1; have hiz := hidx_k 2
    have hp_b : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ 2 * (p.1.distinctVars.length + 2 * p.1.length + 3) +
          p.1.distinctVars.length * (2 * p.1.length + 3) + 3 * p.2.2)
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hq1_b : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ 2 * (p.1.distinctVars.length + 2 * p.1.length + 3) +
          p.1.distinctVars.length * (2 * p.1.length + 3) + 3 * p.2.2 + 1)
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hq2_b : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ 2 * (p.1.distinctVars.length + 2 * p.1.length + 3) +
          p.1.distinctVars.length * (2 * p.1.length + 3) + 3 * p.2.2 + 2)
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hv1_k : ∀ k : ℕ, ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ 2 * (p.1.distinctVars.length + 2 * p.1.length + 3) +
          p.1.distinctVars.idxOf ((p.2.1.map Prod.fst).getD k 0) * (2 * p.1.length + 3) +
            (2 * p.2.2 + 1))
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encNat := fun k ↦ by
      have := hidx_k k
      exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hv2_k : ∀ k : ℕ, ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ 2 * (p.1.distinctVars.length + 2 * p.1.length + 3) +
          p.1.distinctVars.idxOf ((p.2.1.map Prod.fst).getD k 0) * (2 * p.1.length + 3) +
            (2 * p.2.2 + 2))
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encNat := fun k ↦ by
      have := hidx_k k
      exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hf1_b : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ (p.1.distinctVars.length + 2 * p.1.length + 3) +
          (p.1.distinctVars.length + 2 * p.2.2))
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encNat := ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hf2_b : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ (p.1.distinctVars.length + 2 * p.1.length + 3) +
          (p.1.distinctVars.length + 2 * p.2.2 + 1))
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encNat := ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have ht1_b : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ p.1.distinctVars.length + 2 * p.2.2)
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encNat := ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have ht2_b : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ p.1.distinctVars.length + 2 * p.2.2 + 1)
        (encPair Cslib.Complexity.encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        encNat := ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact computableInPolyTime_edgeCons hp_b (hv1_k 0) (computableInPolyTime_edgeCons hp_b (hv1_k 1)
      (computableInPolyTime_edgeCons hp_b (hv1_k 2) (computableInPolyTime_edgeCons hp_b hf1_b
        (computableInPolyTime_edgeCons hp_b hf2_b (computableInPolyTime_edgeCons hq1_b (hv2_k 0)
          (computableInPolyTime_edgeCons hq1_b (hv2_k 1) (computableInPolyTime_edgeCons hq1_b hq2_b
            (computableInPolyTime_edgeCons hq2_b (hv2_k 2)
              (computableInPolyTime_edgeCons hq2_b ht1_b
              (computableInPolyTime_edgeCons hq2_b ht2_b (.const [])))))))))))
  have hedges : ComputableInPolyTime (fun φ : CNF ℕ ↦ (chvatalCore φ).edges)
      Cslib.Complexity.encCNF (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hT hF) hVclq) hBridge) hClauses
  have : chvatalCore = fun φ ↦ Cslib.Complexity.Graph.mk
      (List.range (2 * (φ.distinctVars.length + 2 * φ.length + 3) +
        φ.distinctVars.length * (2 * φ.length + 3) + 3 * φ.length))
      (chvatalCore φ).edges := funext fun _ ↦ rfl
  rw [this]; fun_prop

private abbrev ChvatalEdgeSpec (dvs : List ℕ) (r sHub sVar : ℕ) (φ : CNF ℕ) (a b : ℕ) : Prop :=
  (a < b ∧ b < sHub) ∨
  (∃ x y, x < y ∧ y < sHub ∧ a = sHub + x ∧ b = sHub + y) ∨
  (∃ i < r, ∃ x y, x < y ∧ y < sVar ∧ a = 2 * sHub + i * sVar + x ∧
    b = 2 * sHub + i * sVar + y) ∨
  (∃ i < r, a = 2 * sHub + i * sVar ∧ (b = i ∨ b = sHub + i)) ∨
  (∃ (j : ℕ) (hj : j < φ.length),
    let ix := dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)
    let iy := dvs.idxOf ((φ[j].map Prod.fst).getD 1 0)
    let iz := dvs.idxOf ((φ[j].map Prod.fst).getD 2 0)
    (a = 2 * sHub + r * sVar + 3 * j ∧
      (b = 2 * sHub + ix * sVar + (2 * j + 1) ∨ b = 2 * sHub + iy * sVar + (2 * j + 1) ∨
       b = 2 * sHub + iz * sVar + (2 * j + 1) ∨ b = sHub + (r + 2 * j) ∨
       b = sHub + (r + 2 * j + 1))) ∨
    (a = 2 * sHub + r * sVar + 3 * j + 1 ∧
      (b = 2 * sHub + ix * sVar + (2 * j + 2) ∨ b = 2 * sHub + iy * sVar + (2 * j + 2) ∨
       b = 2 * sHub + r * sVar + 3 * j + 2)) ∨
    (a = 2 * sHub + r * sVar + 3 * j + 2 ∧
      (b = 2 * sHub + iz * sVar + (2 * j + 2) ∨ b = r + 2 * j ∨ b = r + 2 * j + 1)))

private theorem mem_chvatalCore_edges_iff (φ : CNF ℕ) (a b : ℕ) :
    (a, b) ∈ (chvatalCore φ).edges ↔
      ChvatalEdgeSpec φ.distinctVars φ.distinctVars.length
        (φ.distinctVars.length + 2 * φ.length + 3) (2 * φ.length + 3) φ a b := by
  dsimp only [chvatalCore, ChvatalEdgeSpec]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ((((⟨x, hx, y, hy, hm⟩ | ⟨x, hx, y, hy, hm⟩) | ⟨i, hi, x, hx, y, hy, hm⟩) |
      ⟨i, hi, hm⟩) | ⟨⟨c, j⟩, hcj, hm⟩)
    · split_ifs at hm with hxy
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact Or.inl ⟨hm.1 ▸ hm.2 ▸ hxy, hm.2 ▸ hy⟩
      · simp at hm
    · split_ifs at hm with hxy
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact Or.inr (Or.inl ⟨x, y, hxy, hy, hm.1, hm.2⟩)
      · simp at hm
    · split_ifs at hm with hxy
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact Or.inr (Or.inr (Or.inl ⟨i, hi, x, y, hxy, hy, hm.1, hm.2⟩))
      · simp at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, add_zero] at hm
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, ha, Or.inl hb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, ha, Or.inr hb⟩)))
    · dsimp only at hcj hm
      have hcj' : φ[j]? = some c := List.mem_zipIdx_iff_getElem?.mp hcj
      obtain ⟨hj, hc_eq⟩ := List.getElem?_eq_some_iff.mp hcj'
      subst hc_eq
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, ?_⟩)))
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨hab, hb⟩ | ⟨x, y, hxy, hy, rfl, rfl⟩ | ⟨i, hi, x, y, hxy, hy, rfl, rfl⟩ |
      ⟨i, hi, rfl, hb⟩ | ⟨j, hj, hcl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a, hab.trans hb, b, hb, by simp [hab]⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hxy.trans hy, y, hy, by simp [hxy]⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, x, hxy.trans hy, y, hy, by simp [hxy]⟩))
    · rcases hb with hbi | hbi <;> exact Or.inl (Or.inr ⟨i, hi, by simp [hbi]⟩)
    · refine Or.inr ⟨(φ[j], j), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), ?_⟩
      dsimp only
      rcases hcl with ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ |
        ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> simp

private theorem two_le_minDegree_chvatalCore {φ : CNF ℕ}
    (hsyn : Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck φ = true)
    (hm_pos : 1 ≤ φ.length) :
    2 ≤ (chvatalCore φ).induced.minDegree := by
  classical
  have hexact := ((Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hsyn).1
  let dvs := φ.distinctVars; let r := dvs.length; let m := φ.length
  let sHub := r + 2 * m + 3; let sVar := 2 * m + 3
  let N := 2 * sHub + r * sVar + 3 * m; let H := chvatalCore φ
  have hm_eq : m = φ.length := rfl; have hr_eq : r = dvs.length := rfl
  have hsV_eq : sVar = 2 * m + 3 := rfl; have hsH_eq : sHub = r + 2 * m + 3 := rfl
  have hN_eq : N = 2 * sHub + r * sVar + 3 * m := rfl
  let mkV (u : ℕ) (hu : u < N) : {w // w ∈ H.vertices} := ⟨u, List.mem_range.mpr hu⟩
  have hmem_H_edges : ∀ a b : ℕ, (a, b) ∈ H.edges ↔
      ChvatalEdgeSpec dvs r sHub sVar φ a b := mem_chvatalCore_edges_iff φ
  have hi_mul_le : ∀ {idx : ℕ}, idx < r → idx * sVar + sVar ≤ r * sVar := fun {idx} hi ↦ by
    have : (idx + 1) ≤ r := hi
    calc idx * sVar + sVar = (idx + 1) * sVar := by ring
      _ ≤ r * sVar := Nat.mul_le_mul_right sVar this
  have _ : Nonempty {w // w ∈ H.vertices} := ⟨mkV 0 (by omega)⟩
  obtain ⟨u_min, hu_min⟩ := H.induced.exists_minimal_degree_vertex
  rw [hu_min, ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  have huN : u_min.1 < N := List.mem_range.mp u_min.2
  have hclq_two : ∀ {base s x : ℕ}, 3 ≤ s → base + s ≤ N → x < s →
      (∀ {a b : ℕ}, a < b → b < s → H.toSimpleGraph.Adj (base + a) (base + b)) →
      ∃ w₁ < N, ∃ w₂ < N, w₁ ≠ w₂ ∧
        H.toSimpleGraph.Adj (base + x) w₁ ∧ H.toSimpleGraph.Adj (base + x) w₂ := by
    intro base s x hs hbN hxs hadj
    by_cases hx0 : x = 0
    · exact ⟨base + 1, by omega, base + 2, by omega, by omega,
        by rw [hx0]; exact hadj (a := 0) (b := 1) (by decide) (by omega),
        by rw [hx0]; exact hadj (a := 0) (b := 2) (by decide) hs⟩
    · by_cases hx1 : x = 1
      · exact ⟨base + 0, by omega, base + 2, by omega, by omega,
          by rw [hx1]; exact (hadj (a := 0) (b := 1) (by decide) (by omega)).symm,
          by rw [hx1]; exact hadj (a := 1) (b := 2) (by decide) hs⟩
      · exact ⟨base + 0, by omega, base + 1, by omega, by omega,
          (hadj (a := 0) (b := x) (by omega) hxs).symm,
          (hadj (a := 1) (b := x) (by omega) hxs).symm⟩
  have hex_nb : ∃ w₁ < N, ∃ w₂ < N, w₁ ≠ w₂ ∧
      H.toSimpleGraph.Adj u_min.1 w₁ ∧ H.toSimpleGraph.Adj u_min.1 w₂ := by
    by_cases h1 : u_min.1 < sHub
    · simpa using hclq_two (base := 0) (s := sHub) (x := u_min.1) (by omega) (by omega) h1
        fun hab hb ↦ by
          simpa using Cslib.Complexity.Graph.toSimpleGraph_adj.mpr
            ⟨by omega, Or.inl ((hmem_H_edges _ _).mpr (Or.inl ⟨hab, hb⟩))⟩
    · by_cases h2 : u_min.1 < 2 * sHub
      · rw [show u_min.1 = sHub + (u_min.1 - sHub) by omega]
        exact hclq_two (base := sHub) (s := sHub) (x := u_min.1 - sHub)
          (by omega) (by omega) (by omega)
          fun hxy hy ↦ Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by omega,
            Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inl ⟨_, _, hxy, hy, rfl, rfl⟩)))⟩
      · by_cases h3 : u_min.1 < 2 * sHub + r * sVar
        · let i := (u_min.1 - 2 * sHub) / sVar
          let k := (u_min.1 - 2 * sHub) % sVar
          have hi : i < r := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          have hk : k < sVar := Nat.mod_lt _ (by omega)
          have hu_eq : u_min.1 = 2 * sHub + i * sVar + k := by
            have hdm := Nat.div_add_mod (u_min.1 - 2 * sHub) sVar
            rw [Nat.mul_comm] at hdm; dsimp only [i, k]; omega
          have hbound := hi_mul_le hi
          rw [hu_eq]
          exact hclq_two (base := 2 * sHub + i * sVar) (s := sVar) (x := k)
            (by omega) (by omega) hk
            fun hxy hy ↦ Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by omega,
              Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inl
                ⟨i, hi, _, _, hxy, hy, rfl, rfl⟩))))⟩
        · let j := (u_min.1 - (2 * sHub + r * sVar)) / 3
          let rem := (u_min.1 - (2 * sHub + r * sVar)) % 3
          have hj : j < m := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
          have hu_eq : u_min.1 = 2 * sHub + r * sVar + 3 * j + rem := by
            have := Nat.div_add_mod (u_min.1 - (2 * sHub + r * sVar)) 3
            dsimp only [j, rem]; omega
          rcases (by dsimp [rem]; omega : rem = 0 ∨ rem = 1 ∨ rem = 2) with hrem | hrem | hrem
          · exact ⟨sHub + (r + 2 * j), by omega, sHub + (r + 2 * j + 1), by omega, by omega,
              Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by omega,
                Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨j, hj, Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩)))))⟩,
              Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by omega,
                Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨j, hj, Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩⟩)))))⟩⟩
          · let ix := dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)
            have hc_mem : φ[j] ∈ φ := List.getElem_mem hj
            have hlen3 := (hexact φ[j] hc_mem).1
            have hix : ix < r := by
              rcases hcl : φ[j] with _ | ⟨l0, ls⟩
              · simp [hcl] at hlen3
              · refine List.idxOf_lt_length_iff.mpr ?_
                rw [hcl]; exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
                  ⟨l0 :: ls, hcl ▸ hc_mem, l0.2, List.mem_cons_self⟩)
            have hb_ix := hi_mul_le hix
            exact ⟨2 * sHub + r * sVar + 3 * j + 2, by omega,
              2 * sHub + ix * sVar + (2 * j + 2), by omega, by omega,
              Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by omega,
                Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨j, hj, Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr rfl)⟩)⟩)))))⟩,
              Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by omega,
                Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨j, hj, Or.inr (Or.inl ⟨by omega, Or.inl rfl⟩)⟩)))))⟩⟩
          · exact ⟨r + 2 * j, by omega, r + 2 * j + 1, by omega, by omega,
              Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by omega,
                Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨j, hj, Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl rfl)⟩)⟩)))))⟩,
              Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by omega,
                Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨j, hj, Or.inr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩)⟩)))))⟩⟩
  obtain ⟨w₁, hw₁N, w₂, hw₂N, hw12, hadj1, hadj2⟩ := hex_nb
  have hne_mkV : mkV w₁ hw₁N ≠ mkV w₂ hw₂N := fun h ↦ hw12 (congrArg Subtype.val h)
  calc 2 = ({mkV w₁ hw₁N, mkV w₂ hw₂N} : Finset _).card := (Finset.card_pair hne_mkV).symm
    _ ≤ (H.induced.neighborFinset u_min).card := Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact (H.induced.mem_neighborFinset _ _).mpr hadj1
      · rw [Finset.mem_singleton.mp hx2]; exact (H.induced.mem_neighborFinset _ _).mpr hadj2

theorem chvatalCore_spec {φ : CNF ℕ}
    (hsyn : Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck φ = true)
    (hm_pos : 1 ≤ φ.length) :
    2 ≤ (chvatalCore φ).induced.minDegree ∧
      (chvatalCore φ ∈ MatchingCut ↔ φ.OneSatisfiable) := by
  refine ⟨two_le_minDegree_chvatalCore hsyn hm_pos, ?_⟩
  classical
  obtain ⟨hexact, hpos_chk⟩ :=
    (Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hsyn
  have hpos := (Cslib.Complexity.OneSAT.positiveCheck_iff φ).mp hpos_chk
  let dvs := φ.distinctVars; let r := dvs.length; let m := φ.length
  let sHub := r + 2 * m + 3; let sVar := 2 * m + 3
  let N := 2 * sHub + r * sVar + 3 * m; let H := chvatalCore φ
  have hm_eq : m = φ.length := rfl; have hsV_eq : sVar = 2 * m + 3 := rfl
  have hsH_eq : sHub = r + 2 * m + 3 := rfl; have hN_eq : N = 2 * sHub + r * sVar + 3 * m := rfl
  have hclause_vars : ∀ j : ℕ, (hj : j < m) →
      let c := φ[j]
      c.length = 3 ∧ (c.map Prod.fst).getD 0 0 ∈ dvs ∧
      (c.map Prod.fst).getD 1 0 ∈ dvs ∧ (c.map Prod.fst).getD 2 0 ∈ dvs ∧
      dvs.idxOf ((c.map Prod.fst).getD 0 0) < r ∧ dvs.idxOf ((c.map Prod.fst).getD 1 0) < r ∧
      dvs.idxOf ((c.map Prod.fst).getD 2 0) < r ∧
      dvs.idxOf ((c.map Prod.fst).getD 0 0) ≠ dvs.idxOf ((c.map Prod.fst).getD 1 0) ∧
      dvs.idxOf ((c.map Prod.fst).getD 0 0) ≠ dvs.idxOf ((c.map Prod.fst).getD 2 0) ∧
      dvs.idxOf ((c.map Prod.fst).getD 1 0) ≠ dvs.idxOf ((c.map Prod.fst).getD 2 0) := by
    intro j hj
    have hc_mem : φ[j] ∈ φ := List.getElem_mem hj
    obtain ⟨hlen3, hnodup_c⟩ := hexact φ[j] hc_mem
    rcases hcl_eq : φ[j] with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
    all_goals simp only [hcl_eq, List.length_cons, List.length_nil] at hlen3
    all_goals try omega
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    simp only [hcl_eq, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hnodup_c
    have hm0 : l0.1 ∈ dvs := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[j], hc_mem, l0.2,
      by simp [hcl_eq]⟩)
    have hm1 : l1.1 ∈ dvs := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[j], hc_mem, l1.2,
      by simp [hcl_eq]⟩)
    have hm2 : l2.1 ∈ dvs := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[j], hc_mem, l2.2,
      by simp [hcl_eq]⟩)
    have hi0 : dvs.idxOf l0.1 < r := List.idxOf_lt_length_iff.mpr hm0
    have hi1 : dvs.idxOf l1.1 < r := List.idxOf_lt_length_iff.mpr hm1
    have hi2 : dvs.idxOf l2.1 < r := List.idxOf_lt_length_iff.mpr hm2
    exact ⟨rfl, hm0, hm1, hm2, hi0, hi1, hi2,
      fun h ↦ hnodup_c.1.1 (by rw [← List.getElem_idxOf hi0, ← List.getElem_idxOf hi1]; simp [h]),
      fun h ↦ hnodup_c.1.2 (by rw [← List.getElem_idxOf hi0, ← List.getElem_idxOf hi2]; simp [h]),
      fun h ↦ hnodup_c.2.1 (by rw [← List.getElem_idxOf hi1, ← List.getElem_idxOf hi2]; simp [h])⟩
  let mkV (u : ℕ) (hu : u < N) : {w // w ∈ H.vertices} := ⟨u, List.mem_range.mpr hu⟩
  have hmem_H_edges : ∀ a b : ℕ, (a, b) ∈ H.edges ↔
      ChvatalEdgeSpec dvs r sHub sVar φ a b := mem_chvatalCore_edges_iff φ
  have hi_mul_le : ∀ {idx : ℕ}, idx < r → idx * sVar + sVar ≤ r * sVar := fun {idx} hi ↦ by
    have : (idx + 1) ≤ r := hi
    calc idx * sVar + sVar = (idx + 1) * sVar := by ring
      _ ≤ r * sVar := Nat.mul_le_mul_right sVar this
  rw [mem_MatchingCut_iff]
  constructor
  · rintro ⟨U, B, ⟨u_in_U, hu_in_U⟩, ⟨u_out_U, hu_out_B⟩, hdisj_UB, hunion_UB,
      hmatch_UB, hmatch_BU⟩
    have hcompl_eq : Uᶜ = B := by
      ext w
      have hw : w ∈ U ∪ B := hunion_UB ▸ Set.mem_univ w
      exact ⟨fun hwU ↦ hw.resolve_left hwU,
        fun hwB hwU ↦ Set.disjoint_left.mp hdisj_UB hwU hwB⟩
    have hu_out_U : u_out_U ∉ U := fun h ↦ Set.disjoint_left.mp hdisj_UB h hu_out_B
    have hcross_U : ∀ u ∈ U, ∀ {w₁ w₂}, (w₁ ∈ Uᶜ ∧ H.induced.Adj u w₁) →
        (w₂ ∈ Uᶜ ∧ H.induced.Adj u w₂) → w₁ = w₂ := by
      intro u hu w₁ w₂ ⟨h1, a1⟩ ⟨h2, a2⟩
      exact hmatch_UB u hu w₁ (hcompl_eq ▸ h1) w₂ (hcompl_eq ▸ h2) a1 a2
    have hcross_compl : ∀ u ∈ Uᶜ, ∀ {w₁ w₂}, (w₁ ∈ U ∧ H.induced.Adj u w₁) →
        (w₂ ∈ U ∧ H.induced.Adj u w₂) → w₁ = w₂ := by
      intro u hu w₁ w₂ ⟨h1, a1⟩ ⟨h2, a2⟩
      exact hmatch_BU u (hcompl_eq ▸ hu) w₁ h1 w₂ h2 a1 a2
    let side (u : ℕ) : Bool :=
      if hu : u < N then decide (mkV u hu ∈ U) else false
    have hside_iff : ∀ (u : ℕ) (hu : u < N), side u = true ↔ mkV u hu ∈ U := by
      intro u hu; dsimp only [side]; rw [dite_eq_left hu, decide_eq_true_eq]
    have hno_two_opp : ∀ {u w₁ w₂ : ℕ} (hu : u < N) (hw₁ : w₁ < N) (hw₂ : w₂ < N),
        w₁ ≠ w₂ → H.toSimpleGraph.Adj u w₁ → H.toSimpleGraph.Adj u w₂ →
        side w₁ ≠ side u → side w₂ ≠ side u → False := by
      intro u w₁ w₂ hu hw₁ hw₂ hw12 hadj1 hadj2 ho1 ho2
      by_cases hsu : side u = true
      · have huU : mkV u hu ∈ U := (hside_iff u hu).mp hsu
        have hw1C : mkV w₁ hw₁ ∈ Uᶜ := fun h ↦ ho1 ((hside_iff w₁ hw₁).mpr h |>.trans hsu.symm)
        have hw2C : mkV w₂ hw₂ ∈ Uᶜ := fun h ↦ ho2 ((hside_iff w₂ hw₂).mpr h |>.trans hsu.symm)
        have h12' : mkV w₁ hw₁ ≠ mkV w₂ hw₂ := fun h ↦ hw12 (congrArg Subtype.val h)
        exact h12' (hcross_U (mkV u hu) huU ⟨hw1C, hadj1⟩ ⟨hw2C, hadj2⟩)
      · have hsF : side u = false := Bool.eq_false_iff.mpr hsu
        have huC : mkV u hu ∈ Uᶜ := fun h ↦ hsu ((hside_iff u hu).mpr h)
        have hw1U : mkV w₁ hw₁ ∈ U := (hside_iff w₁ hw₁).mp
          (Bool.eq_true_of_not_eq_false (hsF ▸ ho1))
        have hw2U : mkV w₂ hw₂ ∈ U := (hside_iff w₂ hw₂).mp
          (Bool.eq_true_of_not_eq_false (hsF ▸ ho2))
        have h12' : mkV w₁ hw₁ ≠ mkV w₂ hw₂ := fun h ↦ hw12 (congrArg Subtype.val h)
        exact h12' (hcross_compl (mkV u hu) huC ⟨hw1U, hadj1⟩ ⟨hw2U, hadj2⟩)
    have htri_mono : ∀ {a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N),
        H.toSimpleGraph.Adj a b → H.toSimpleGraph.Adj a c → H.toSimpleGraph.Adj b c →
        side a = side b := by
      intro a b c ha hb hc hab hac hbc
      by_contra hne
      have hca : c ≠ a := (H.toSimpleGraph.ne_of_adj hac).symm
      have hcb : c ≠ b := (H.toSimpleGraph.ne_of_adj hbc).symm
      by_cases hsc : side c = side a
      · exact hno_two_opp hb ha hc hca.symm hab.symm hbc hne (fun h ↦ hne (hsc.symm.trans h))
      · exact hno_two_opp ha hb hc hcb.symm hab hac (Ne.symm hne) hsc
    let bT := side 0
    let bF := side sHub
    let bV (i : ℕ) : Bool := side (2 * sHub + i * sVar)
    have hadj_T : ∀ {x y : ℕ}, x < y → y < sHub → H.toSimpleGraph.Adj x y := fun {x y} hxy hy ↦
      (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr
        ⟨by omega, Or.inl ((hmem_H_edges x y).mpr (Or.inl ⟨hxy, hy⟩))⟩
    have hadj_F : ∀ {x y : ℕ}, x < y → y < sHub →
        H.toSimpleGraph.Adj (sHub + x) (sHub + y) := fun {x y} hxy hy ↦
      (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr
        ⟨by omega, Or.inl ((hmem_H_edges _ _).mpr
          (Or.inr (Or.inl ⟨x, y, hxy, hy, rfl, rfl⟩)))⟩
    have hadj_V : ∀ {i x y : ℕ}, i < r → x < y → y < sVar →
        H.toSimpleGraph.Adj (2 * sHub + i * sVar + x) (2 * sHub + i * sVar + y) :=
      fun {i x y} hi hxy hy ↦ (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr
        ⟨by omega, Or.inl ((hmem_H_edges _ _).mpr
          (Or.inr (Or.inr (Or.inl ⟨i, hi, x, y, hxy, hy, rfl, rfl⟩))))⟩
    have hT_const : ∀ k < sHub, side k = bT := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · by_cases hk1 : k = 1
        · subst hk1
          exact (htri_mono (c := 2) (by dsimp [N, sHub]; omega) (by dsimp [N, sHub]; omega)
            (by dsimp [N, sHub]; omega) (hadj_T (by decide) (by dsimp [sHub]; omega))
            (hadj_T (by decide) (by dsimp [sHub]; omega))
            (hadj_T (by decide) (by dsimp [sHub]; omega))).symm
        · exact (htri_mono (c := 1) (by dsimp [N, sHub]; omega) (by dsimp [N]; omega)
            (by dsimp [N, sHub]; omega) (hadj_T (by omega) hk)
            (hadj_T (by decide) (by dsimp [sHub]; omega))
            (hadj_T (by omega) hk).symm).symm
    have hF_const : ∀ k < sHub, side (sHub + k) = bF := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [bF]
      · by_cases hk1 : k = 1
        · subst hk1
          simpa [bF] using (htri_mono (a := sHub + 0) (b := sHub + 1) (c := sHub + 2)
            (by dsimp [N, sHub]; omega) (by dsimp [N, sHub]; omega) (by dsimp [N, sHub]; omega)
            (hadj_F (by decide) (by dsimp [sHub]; omega))
            (hadj_F (by decide) (by dsimp [sHub]; omega))
            (hadj_F (by decide) (by dsimp [sHub]; omega))).symm
        · simpa [bF] using (htri_mono (a := sHub + 0) (b := sHub + k) (c := sHub + 1)
            (by dsimp [N, sHub]; omega) (by dsimp [N]; omega) (by dsimp [N, sHub]; omega)
            (hadj_F (by omega) hk) (hadj_F (by decide) (by dsimp [sHub]; omega))
            (hadj_F (by omega) hk).symm).symm
    have hV_const : ∀ i < r, ∀ k < sVar, side (2 * sHub + i * sVar + k) = bV i := by
      intro i hi k hk
      have hb := hi_mul_le hi
      by_cases hk0 : k = 0
      · subst hk0; simp [bV]
      · by_cases hk1 : k = 1
        · subst hk1
          simpa [bV] using (htri_mono (a := 2 * sHub + i * sVar + 0)
            (b := 2 * sHub + i * sVar + 1) (c := 2 * sHub + i * sVar + 2)
            (by dsimp [N]; omega) (by dsimp [N, sVar] at *; omega) (by dsimp [N, sVar] at *; omega)
            (hadj_V hi (by decide) (by dsimp [sVar]; omega))
            (hadj_V hi (by decide) (by dsimp [sVar]; omega))
            (hadj_V hi (by decide) (by dsimp [sVar]; omega))).symm
        · simpa [bV] using (htri_mono (a := 2 * sHub + i * sVar + 0)
            (b := 2 * sHub + i * sVar + k) (c := 2 * sHub + i * sVar + 1)
            (by dsimp [N]; omega) (by dsimp [N] at *; omega) (by dsimp [N, sVar] at *; omega)
            (hadj_V hi (by omega) hk) (hadj_V hi (by decide) (by dsimp [sVar]; omega))
            (hadj_V hi (by omega) hk).symm).symm
    have hp_side : ∀ j < m, side (2 * sHub + r * sVar + 3 * j) = bF := by
      intro j hj
      by_contra hne
      have hf1_adj : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j) (sHub + (r + 2 * j)) :=
        (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by dsimp [sHub]; omega,
          Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨j, hj, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩)))))⟩
      have hf2_adj : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j) (sHub + (r + 2 * j + 1)) :=
        (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by dsimp [sHub]; omega,
          Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨j, hj, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩⟩)))))⟩
      exact hno_two_opp (by dsimp [N]; omega) (by dsimp [N, sHub]; omega)
        (by dsimp [N, sHub]; omega) (by omega) hf1_adj hf2_adj
        (by rw [hF_const _ (by dsimp [sHub]; omega)]; exact Ne.symm hne)
        (by rw [hF_const _ (by dsimp [sHub]; omega)]; exact Ne.symm hne)
    have hq2_side : ∀ j < m, side (2 * sHub + r * sVar + 3 * j + 2) = bT := by
      intro j hj
      by_contra hne
      have ht1_adj : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j + 2) (r + 2 * j) :=
        (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by dsimp [sHub]; omega,
          Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨j, hj, Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)⟩)))))⟩
      have ht2_adj : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j + 2) (r + 2 * j + 1) :=
        (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by dsimp [sHub]; omega,
          Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨j, hj, Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)⟩)))))⟩
      exact hno_two_opp (by dsimp [N]; omega) (by dsimp [N, sHub]; omega)
        (by dsimp [N, sHub]; omega) (by omega) ht1_adj ht2_adj
        (by rw [hT_const _ (by dsimp [sHub]; omega)]; exact Ne.symm hne)
        (by rw [hT_const _ (by dsimp [sHub]; omega)]; exact Ne.symm hne)
    have hbTF_ne : bT ≠ bF := by
      intro heq_TF
      have hbV_eq : ∀ i < r, bV i = bT := by
        intro i hi
        by_contra hne_i
        have hb := hi_mul_le hi
        have ht_adj : H.toSimpleGraph.Adj (2 * sHub + i * sVar) i :=
          (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by dsimp [sHub]; omega,
            Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨i, hi, rfl, Or.inl rfl⟩)))))⟩
        have hf_adj : H.toSimpleGraph.Adj (2 * sHub + i * sVar) (sHub + i) :=
          (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by dsimp [sHub]; omega,
            Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨i, hi, rfl, Or.inr rfl⟩)))))⟩
        exact hno_two_opp (by dsimp [N]; omega) (by dsimp [N, sHub]; omega)
          (by dsimp [N, sHub]; omega) (by dsimp [sHub]; omega) ht_adj hf_adj
          (by rw [hT_const i (by dsimp [sHub]; omega)]; exact Ne.symm hne_i)
          (by rw [hF_const i (by dsimp [sHub]; omega), ← heq_TF]; exact Ne.symm hne_i)
      have hq1_eq : ∀ j < m, side (2 * sHub + r * sVar + 3 * j + 1) = bT := by
        intro j hj
        by_contra hne_q1
        obtain ⟨_, _, _, _, hix, _, _, _, _, _⟩ := hclause_vars j hj
        let ix := dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)
        have hbx : ix * sVar + sVar ≤ r * sVar := hi_mul_le hix
        have hadj_x : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j + 1)
            (2 * sHub + ix * sVar + (2 * j + 2)) :=
          (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by omega,
            Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨j, hj, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩)))))⟩
        have hadj_q2 : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j + 1)
            (2 * sHub + r * sVar + 3 * j + 2) :=
          (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by omega,
            Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨j, hj, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)⟩)))))⟩
        exact hno_two_opp (by dsimp [N]; omega) (by dsimp [N, sVar] at *; omega)
          (by dsimp [N]; omega) (by omega) hadj_x hadj_q2
          (by rw [hV_const ix hix _ (by dsimp [sVar]; omega), hbV_eq ix hix]
              exact Ne.symm hne_q1)
          (by rw [hq2_side j hj]; exact Ne.symm hne_q1)
      have hall_bT : ∀ u < N, side u = bT := by
        intro u hu
        by_cases h1 : u < sHub
        · exact hT_const u h1
        · by_cases h2 : u < 2 * sHub
          · rw [show u = sHub + (u - sHub) by omega, hF_const _ (by omega), ← heq_TF]
          · by_cases h3 : u < 2 * sHub + r * sVar
            · let i := (u - 2 * sHub) / sVar
              let k := (u - 2 * sHub) % sVar
              have hi : i < r := (Nat.div_lt_iff_lt_mul (by dsimp [sVar]; omega)).mpr (by omega)
              have hk : k < sVar := Nat.mod_lt _ (by dsimp [sVar]; omega)
              have hueq : u = 2 * sHub + i * sVar + k := by
                have hdm := Nat.div_add_mod (u - 2 * sHub) sVar
                rw [Nat.mul_comm] at hdm; dsimp only [i, k]; omega
              rw [hueq, hV_const i hi k hk, hbV_eq i hi]
            · let j := (u - (2 * sHub + r * sVar)) / 3
              let rem := (u - (2 * sHub + r * sVar)) % 3
              have hj : j < m := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by dsimp [N] at hu; omega)
              have hueq : u = 2 * sHub + r * sVar + 3 * j + rem := by
                have := Nat.div_add_mod (u - (2 * sHub + r * sVar)) 3; dsimp [j, rem]; omega
              rcases (by dsimp [rem]; omega : rem = 0 ∨ rem = 1 ∨ rem = 2) with hr0 | hr1 | hr2
              · rw [hueq, hr0, add_zero, hp_side j hj, ← heq_TF]
              · rw [hueq, hr1, hq1_eq j hj]
              · rw [hueq, hr2, hq2_side j hj]
      cases hbT_val : bT
      · have huN : u_in_U.1 < N := List.mem_range.mp u_in_U.2
        have h1 := hall_bT u_in_U.1 huN
        rw [hbT_val] at h1
        exact Bool.false_ne_true (h1.symm.trans ((hside_iff u_in_U.1 huN).mpr hu_in_U))
      · have huN : u_out_U.1 < N := List.mem_range.mp u_out_U.2
        have h1 := hall_bT u_out_U.1 huN
        rw [hbT_val] at h1
        exact hu_out_U ((hside_iff u_out_U.1 huN).mp h1)
    let σ (v : ℕ) : Bool := decide (bV (dvs.idxOf v) = bT)
    refine ⟨σ, (CNF.evalOne_eq_true_iff σ φ).mpr fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨hlen3, hm0, hm1, hm2, hix, hiy, hiz, hne01, hne02, hne12⟩ := hclause_vars j hj
    let ix := dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)
    let iy := dvs.idxOf ((φ[j].map Prod.fst).getD 1 0)
    let iz := dvs.idxOf ((φ[j].map Prod.fst).getD 2 0)
    have hne_xy : ix ≠ iy := hne01
    have hne_xz : ix ≠ iz := hne02
    have hne_yz : iy ≠ iz := hne12
    have hbx : ix * sVar + sVar ≤ r * sVar := hi_mul_le hix
    have hby : iy * sVar + sVar ≤ r * sVar := hi_mul_le hiy
    have hbz : iz * sVar + sVar ≤ r * sVar := hi_mul_le hiz
    have hp_x : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j)
        (2 * sHub + ix * sVar + (2 * j + 1)) :=
      (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by omega,
        Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨j, hj, Or.inl ⟨rfl, Or.inl rfl⟩⟩)))))⟩
    have hp_y : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j)
        (2 * sHub + iy * sVar + (2 * j + 1)) :=
      (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by omega,
        Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨j, hj, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩)))))⟩
    have hp_z : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j)
        (2 * sHub + iz * sVar + (2 * j + 1)) :=
      (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by omega,
        Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨j, hj, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩⟩)))))⟩
    have hnot_xy : ¬ (bV ix = bT ∧ bV iy = bT) := fun ⟨hxT, hyT⟩ ↦
      hno_two_opp (by omega) (by omega) (by omega)
        (fun h ↦ hne_xy (Nat.mul_right_cancel (by omega : 0 < sVar) (by omega))) hp_x hp_y
        (by rw [hV_const ix hix _ (by omega), hxT, hp_side j hj]; exact hbTF_ne)
        (by rw [hV_const iy hiy _ (by omega), hyT, hp_side j hj]; exact hbTF_ne)
    have hnot_xz : ¬ (bV ix = bT ∧ bV iz = bT) := fun ⟨hxT, hzT⟩ ↦
      hno_two_opp (by omega) (by omega) (by omega)
        (fun h ↦ hne_xz (Nat.mul_right_cancel (by omega : 0 < sVar) (by omega))) hp_x hp_z
        (by rw [hV_const ix hix _ (by omega), hxT, hp_side j hj]; exact hbTF_ne)
        (by rw [hV_const iz hiz _ (by omega), hzT, hp_side j hj]; exact hbTF_ne)
    have hnot_yz : ¬ (bV iy = bT ∧ bV iz = bT) := fun ⟨hyT, hzT⟩ ↦
      hno_two_opp (by omega) (by omega) (by omega)
        (fun h ↦ hne_yz (Nat.mul_right_cancel (by omega : 0 < sVar) (by omega))) hp_y hp_z
        (by rw [hV_const iy hiy _ (by omega), hyT, hp_side j hj]; exact hbTF_ne)
        (by rw [hV_const iz hiz _ (by omega), hzT, hp_side j hj]; exact hbTF_ne)
    have hat_least_one : bV ix = bT ∨ bV iy = bT ∨ bV iz = bT := by
      by_contra hnone; push Not at hnone
      obtain ⟨hxF, hyF, hzF⟩ := hnone
      have hq2_z : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j + 2)
          (2 * sHub + iz * sVar + (2 * j + 2)) :=
        (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by omega,
          Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨j, hj, Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩)))))⟩
      have hq1_q2 : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j + 1)
          (2 * sHub + r * sVar + 3 * j + 2) :=
        (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by omega,
          Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨j, hj, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)⟩)))))⟩
      have hq1_bT : side (2 * sHub + r * sVar + 3 * j + 1) = bT := by
        by_contra hq1_ne
        exact hno_two_opp (by omega) (by omega) (by omega) (by omega) hq2_z hq1_q2.symm
          (by rw [hV_const iz hiz _ (by omega), hq2_side j hj]; exact hzF)
          (by rwa [hq2_side j hj])
      have hq1_x : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j + 1)
          (2 * sHub + ix * sVar + (2 * j + 2)) :=
        (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by omega,
          Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨j, hj, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩)))))⟩
      have hq1_y : H.toSimpleGraph.Adj (2 * sHub + r * sVar + 3 * j + 1)
          (2 * sHub + iy * sVar + (2 * j + 2)) :=
        (Cslib.Complexity.Graph.toSimpleGraph_adj).mpr ⟨by omega,
          Or.inl ((hmem_H_edges _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨j, hj, Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)⟩)))))⟩
      exact hno_two_opp (by omega) (by omega) (by omega)
        (fun h ↦ hne_xy (Nat.mul_right_cancel (by omega : 0 < sVar) (by omega))) hq1_x hq1_y
        (by rw [hV_const ix hix _ (by omega), hq1_bT]; exact hxF)
        (by rw [hV_const iy hiy _ (by omega), hq1_bT]; exact hyF)
    have hc_mem_j : φ[j] ∈ φ := List.getElem_mem hj
    obtain ⟨l0, l1, l2, hcl_eq⟩ : ∃ l0 l1 l2, φ[j] = [l0, l1, l2] := by
      rcases h : φ[j] with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
      all_goals simp only [h, List.length_cons, List.length_nil] at hlen3
      all_goals try omega
      exact ⟨l0, l1, l2, rfl⟩
    have hl0 := hpos φ[j] hc_mem_j l0 (by simp [hcl_eq])
    have hl1 := hpos φ[j] hc_mem_j l1 (by simp [hcl_eq])
    have hl2 := hpos φ[j] hc_mem_j l2 (by simp [hcl_eq])
    have hix_eq : ix = dvs.idxOf l0.1 := by simp [ix, hcl_eq]
    have hiy_eq : iy = dvs.idxOf l1.1 := by simp [iy, hcl_eq]
    have hiz_eq : iz = dvs.idxOf l2.1 := by simp [iz, hcl_eq]
    rw [hcl_eq, Clause.evalOne_eq_true_iff]
    simp only [List.countP_cons, List.countP_nil, Literal.eval, hl0, hl1, hl2, beq_true, σ,
      ← hix_eq, ← hiy_eq, ← hiz_eq]
    rcases hat_least_one with h1 | h2 | h3
    · have n2 : bV iy ≠ bT := fun h ↦ hnot_xy ⟨h1, h⟩
      have n3 : bV iz ≠ bT := fun h ↦ hnot_xz ⟨h1, h⟩
      simp [h1, n2, n3]
    · have n1 : bV ix ≠ bT := fun h ↦ hnot_xy ⟨h, h2⟩
      have n3 : bV iz ≠ bT := fun h ↦ hnot_yz ⟨h2, h⟩
      simp [n1, h2, n3]
    · have n1 : bV ix ≠ bT := fun h ↦ hnot_xz ⟨h, h3⟩
      have n2 : bV iy ≠ bT := fun h ↦ hnot_yz ⟨h, h3⟩
      simp [n1, n2, h3]
  · rintro ⟨σ, hσ⟩
    have hev := (CNF.evalOne_eq_true_iff σ φ).mp hσ
    let inU (u : ℕ) : Bool :=
      if u < sHub then true
      else if u < 2 * sHub then false
      else if u < 2 * sHub + r * sVar then
        σ (dvs.getD ((u - 2 * sHub) / sVar) 0)
      else
        let off := u - (2 * sHub + r * sVar)
        let j := off / 3
        let rem := off % 3
        if rem = 0 then false
        else if rem = 2 then true
        else !(σ (((φ.getD j []).map Prod.fst).getD 2 0))
    let U : Set {w // w ∈ H.vertices} := {w | inU w.1 = true}
    have h0_in : mkV 0 (by dsimp [N, sHub]; omega) ∈ U := by
      change inU 0 = true; dsimp only [inU]; rw [ite_eq_left (by dsimp [sHub]; omega)]
    have hsHub_out : mkV sHub (by dsimp [N, sHub]; omega) ∈ Uᶜ := by
      change ¬ (inU sHub = true); dsimp only [inU]
      rw [ite_eq_right (by omega), ite_eq_left (by dsimp [sHub]; omega)]; decide
    have hinU_T : ∀ k < sHub, inU k = true := fun k hk ↦ by
      dsimp only [inU]; exact ite_eq_left hk
    have hinU_F : ∀ k < sHub, inU (sHub + k) = false := fun k hk ↦ by
      dsimp only [inU]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hinU_V : ∀ i < r, ∀ k < sVar, inU (2 * sHub + i * sVar + k) = σ (dvs.getD i 0) := by
      intro i hi k hk
      have hb := hi_mul_le hi
      dsimp only [inU]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have hdiv : (2 * sHub + i * sVar + k - 2 * sHub) / sVar = i := by
        rw [show 2 * sHub + i * sVar + k - 2 * sHub = k + i * sVar by omega,
          Nat.add_mul_div_right _ _ (by dsimp [sVar]; omega),
          Nat.div_eq_zero_iff.mpr (Or.inr hk), zero_add]
      rw [hdiv]
    have hinU_p : ∀ j < m, inU (2 * sHub + r * sVar + 3 * j) = false := by
      intro j hj; dsimp only [inU]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hrem : (2 * sHub + r * sVar + 3 * j - (2 * sHub + r * sVar)) % 3 = 0 := by omega
      exact ite_eq_left hrem
    have hinU_q2 : ∀ j < m, inU (2 * sHub + r * sVar + 3 * j + 2) = true := by
      intro j hj; dsimp only [inU]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hrem1 : (2 * sHub + r * sVar + 3 * j + 2 - (2 * sHub + r * sVar)) % 3 ≠ 0 := by omega
      have hrem2 : (2 * sHub + r * sVar + 3 * j + 2 - (2 * sHub + r * sVar)) % 3 = 2 := by omega
      rw [ite_eq_right hrem1, ite_eq_left hrem2]
    have hinU_q1 : ∀ (j : ℕ) (hj : j < φ.length), inU (2 * sHub + r * sVar + 3 * j + 1) =
        !(σ ((φ[j].map Prod.fst).getD 2 0)) := by
      intro j hj; dsimp only [inU]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hrem1 : (2 * sHub + r * sVar + 3 * j + 1 - (2 * sHub + r * sVar)) % 3 ≠ 0 := by omega
      have hrem2 : (2 * sHub + r * sVar + 3 * j + 1 - (2 * sHub + r * sVar)) % 3 ≠ 2 := by omega
      have hdiv : (2 * sHub + r * sVar + 3 * j + 1 - (2 * sHub + r * sVar)) / 3 = j := by omega
      rw [ite_eq_right hrem1, ite_eq_right hrem2, hdiv, list_getD_eq_getElem φ [] hj]
    have hunique_cross : ∀ (u w₁ w₂ : ℕ), u < N → w₁ < N → w₂ < N →
        H.toSimpleGraph.Adj u w₁ → H.toSimpleGraph.Adj u w₂ →
        inU w₁ ≠ inU u → inU w₂ ≠ inU u → w₁ = w₂ := by
      have hcross_oriented : ∀ (a b : ℕ), (a, b) ∈ H.edges → inU a ≠ inU b →
          (∃ i < r, a = 2 * sHub + i * sVar ∧
            ((b = i ∧ σ (dvs.getD i 0) = false) ∨
             (b = sHub + i ∧ σ (dvs.getD i 0) = true))) ∨
          (∃ (j : ℕ) (hj : j < m),
            let ix := dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)
            let iy := dvs.idxOf ((φ[j].map Prod.fst).getD 1 0)
            let iz := dvs.idxOf ((φ[j].map Prod.fst).getD 2 0)
            (a = 2 * sHub + r * sVar + 3 * j ∧
              ((b = 2 * sHub + ix * sVar + (2 * j + 1) ∧ σ (dvs.getD ix 0) = true) ∨
               (b = 2 * sHub + iy * sVar + (2 * j + 1) ∧ σ (dvs.getD iy 0) = true) ∨
               (b = 2 * sHub + iz * sVar + (2 * j + 1) ∧ σ (dvs.getD iz 0) = true))) ∨
            (a = 2 * sHub + r * sVar + 3 * j + 1 ∧
              ((b = 2 * sHub + ix * sVar + (2 * j + 2) ∧
                 σ (dvs.getD ix 0) ≠ !(σ ((φ[j].map Prod.fst).getD 2 0))) ∨
               (b = 2 * sHub + iy * sVar + (2 * j + 2) ∧
                 σ (dvs.getD iy 0) ≠ !(σ ((φ[j].map Prod.fst).getD 2 0))) ∨
               (b = 2 * sHub + r * sVar + 3 * j + 2 ∧
                 σ ((φ[j].map Prod.fst).getD 2 0) = true))) ∨
            (a = 2 * sHub + r * sVar + 3 * j + 2 ∧
              b = 2 * sHub + iz * sVar + (2 * j + 2) ∧
              σ (dvs.getD iz 0) = false)) := by
        intro a b hmem hne_ab
        rcases (hmem_H_edges a b).mp hmem with
          ⟨hab, hb⟩ | ⟨x, y, hxy, hy, rfl, rfl⟩ | ⟨i, hi, x, y, hxy, hy, rfl, rfl⟩ |
          ⟨i, hi, rfl, hbi | hbi⟩ | ⟨j, hj, hcl⟩
        · exfalso; exact hne_ab ((hinU_T a (hab.trans hb)).trans (hinU_T b hb).symm)
        · exfalso; exact hne_ab ((hinU_F x (hxy.trans hy)).trans (hinU_F y hy).symm)
        · exfalso; exact hne_ab ((hinU_V i hi x (hxy.trans hy)).trans (hinU_V i hi y hy).symm)
        · rw [hbi, show 2 * sHub + i * sVar = 2 * sHub + i * sVar + 0 by omega,
            hinU_V i hi 0 (by dsimp [sVar]; omega), hinU_T i (by dsimp [sHub]; omega)] at hne_ab
          exact Or.inl ⟨i, hi, rfl, Or.inl ⟨hbi, Bool.eq_false_iff.mpr hne_ab⟩⟩
        · rw [hbi, show 2 * sHub + i * sVar = 2 * sHub + i * sVar + 0 by omega,
            hinU_V i hi 0 (by dsimp [sVar]; omega), hinU_F i (by dsimp [sHub]; omega)] at hne_ab
          exact Or.inl ⟨i, hi, rfl, Or.inr ⟨hbi, Bool.eq_true_of_not_eq_false hne_ab⟩⟩
        · obtain ⟨_, _, _, _, hix, hiy, hiz, _, _, _⟩ := hclause_vars j hj
          refine Or.inr ⟨j, hj, ?_⟩
          rcases hcl with ⟨rfl, hb_or⟩ | ⟨rfl, hb_or⟩ | ⟨rfl, hb_or⟩
          · rw [hinU_p j hj] at hne_ab
            rcases hb_or with rfl | rfl | rfl | rfl | rfl
            · rw [hinU_V _ hix _ (by dsimp [sVar]; omega)] at hne_ab
              exact Or.inl ⟨rfl, Or.inl ⟨rfl, Bool.eq_true_of_not_eq_false hne_ab.symm⟩⟩
            · rw [hinU_V _ hiy _ (by dsimp [sVar]; omega)] at hne_ab
              exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Bool.eq_true_of_not_eq_false hne_ab.symm⟩)⟩
            · rw [hinU_V _ hiz _ (by dsimp [sVar]; omega)] at hne_ab
              exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, Bool.eq_true_of_not_eq_false hne_ab.symm⟩)⟩
            · rw [hinU_F _ (by dsimp [sHub]; omega)] at hne_ab; exact (hne_ab rfl).elim
            · rw [hinU_F _ (by dsimp [sHub]; omega)] at hne_ab; exact (hne_ab rfl).elim
          · rw [hinU_q1 j hj] at hne_ab
            rcases hb_or with rfl | rfl | rfl
            · rw [hinU_V _ hix _ (by dsimp [sVar]; omega)] at hne_ab
              exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, hne_ab.symm⟩⟩)
            · rw [hinU_V _ hiy _ (by dsimp [sVar]; omega)] at hne_ab
              exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, hne_ab.symm⟩)⟩)
            · rw [hinU_q2 j hj] at hne_ab
              refine Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩)
              cases h : σ ((φ[j].map Prod.fst).getD 2 0)
              · rw [h] at hne_ab; exact (hne_ab rfl).elim
              · rfl
          · rw [hinU_q2 j hj] at hne_ab
            rcases hb_or with rfl | rfl | rfl
            · rw [hinU_V _ hiz _ (by dsimp [sVar]; omega)] at hne_ab
              exact Or.inr (Or.inr ⟨rfl, rfl, Bool.eq_false_iff.mpr hne_ab.symm⟩)
            · rw [hinU_T _ (by dsimp [sHub]; omega)] at hne_ab; exact (hne_ab rfl).elim
            · rw [hinU_T _ (by dsimp [sHub]; omega)] at hne_ab; exact (hne_ab rfl).elim
      have hclause_exact1 : ∀ (j : ℕ) (hj : j < m),
          let ix := dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)
          let iy := dvs.idxOf ((φ[j].map Prod.fst).getD 1 0)
          let iz := dvs.idxOf ((φ[j].map Prod.fst).getD 2 0)
          dvs.getD iz 0 = ((φ[j].map Prod.fst).getD 2 0) ∧
          ((σ (dvs.getD ix 0) = true ∧ σ (dvs.getD iy 0) = false ∧ σ (dvs.getD iz 0) = false) ∨
           (σ (dvs.getD ix 0) = false ∧ σ (dvs.getD iy 0) = true ∧ σ (dvs.getD iz 0) = false) ∨
           (σ (dvs.getD ix 0) = false ∧ σ (dvs.getD iy 0) = false ∧ σ (dvs.getD iz 0) = true)) := by
        intro j hj
        obtain ⟨hlen3, _, _, _, hix, hiy, hiz, _, _, _⟩ := hclause_vars j hj
        have gx : dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)) 0 =
            (φ[j].map Prod.fst).getD 0 0 := by
          rw [list_getD_eq_getElem _ _ hix, List.getElem_idxOf hix]
        have gy : dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 1 0)) 0 =
            (φ[j].map Prod.fst).getD 1 0 := by
          rw [list_getD_eq_getElem _ _ hiy, List.getElem_idxOf hiy]
        have gz : dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 2 0)) 0 =
            (φ[j].map Prod.fst).getD 2 0 := by
          rw [list_getD_eq_getElem _ _ hiz, List.getElem_idxOf hiz]
        dsimp only
        refine ⟨gz, ?_⟩
        rw [gx, gy, gz]
        have hc_ev := (Clause.evalOne_eq_true_iff σ φ[j]).mp (hev φ[j] (List.getElem_mem hj))
        obtain ⟨l0, l1, l2, hcl_eq⟩ : ∃ l0 l1 l2, φ[j] = [l0, l1, l2] := by
          rcases h : φ[j] with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
          all_goals simp only [h, List.length_cons, List.length_nil] at hlen3
          all_goals try omega
          exact ⟨l0, l1, l2, rfl⟩
        have hl0 := hpos φ[j] (List.getElem_mem hj) l0 (by simp [hcl_eq])
        have hl1 := hpos φ[j] (List.getElem_mem hj) l1 (by simp [hcl_eq])
        have hl2 := hpos φ[j] (List.getElem_mem hj) l2 (by simp [hcl_eq])
        rw [hcl_eq] at hc_ev ⊢
        change (([l0, l1, l2] : Clause ℕ).countP fun l ↦ Literal.eval σ l) = 1 at hc_ev
        change (σ l0.1 = true ∧ σ l1.1 = false ∧ σ l2.1 = false) ∨
          (σ l0.1 = false ∧ σ l1.1 = true ∧ σ l2.1 = false) ∨
          (σ l0.1 = false ∧ σ l1.1 = false ∧ σ l2.1 = true)
        simp only [List.countP_cons, List.countP_nil, Literal.eval, hl0, hl1, hl2,
          beq_true] at hc_ev
        cases s0 : σ l0.1 <;> cases s1 : σ l1.1 <;> cases s2 : σ l2.1 <;>
          simp [s0, s1, s2] at hc_ev ⊢
      let partner (u : ℕ) : ℕ :=
        if u < sHub then 2 * sHub + u * sVar
        else if u < 2 * sHub then 2 * sHub + (u - sHub) * sVar
        else if u < 2 * sHub + r * sVar then
          let i := (u - 2 * sHub) / sVar
          let k := (u - 2 * sHub) % sVar
          if k = 0 then
            if σ (dvs.getD i 0) then sHub + i else i
          else if k % 2 = 1 then
            2 * sHub + r * sVar + 3 * ((k - 1) / 2)
          else
            let j := (k - 2) / 2
            if i = dvs.idxOf (((φ.getD j []).map Prod.fst).getD 2 0) then
              2 * sHub + r * sVar + 3 * j + 2
            else
              2 * sHub + r * sVar + 3 * j + 1
        else
          let off := u - (2 * sHub + r * sVar)
          let j := off / 3
          let rem := off % 3
          let ix := dvs.idxOf (((φ.getD j []).map Prod.fst).getD 0 0)
          let iy := dvs.idxOf (((φ.getD j []).map Prod.fst).getD 1 0)
          let iz := dvs.idxOf (((φ.getD j []).map Prod.fst).getD 2 0)
          if rem = 0 then
            if σ (dvs.getD ix 0) then 2 * sHub + ix * sVar + (2 * j + 1)
            else if σ (dvs.getD iy 0) then 2 * sHub + iy * sVar + (2 * j + 1)
            else 2 * sHub + iz * sVar + (2 * j + 1)
          else if rem = 2 then
            if σ (dvs.getD iz 0) then 2 * sHub + r * sVar + 3 * j + 1
            else 2 * sHub + iz * sVar + (2 * j + 2)
          else
            if σ (dvs.getD iz 0) then 2 * sHub + r * sVar + 3 * j + 2
            else if !(σ (dvs.getD ix 0)) then 2 * sHub + ix * sVar + (2 * j + 2)
            else 2 * sHub + iy * sVar + (2 * j + 2)
      have hpartner_oriented : ∀ (a b : ℕ), (a, b) ∈ H.edges → inU a ≠ inU b →
          b = partner a ∧ a = partner b := by
        intro a b hmem hne_ab
        rcases hcross_oriented a b hmem hne_ab with
          ⟨i, hi, rfl, ⟨hbi, hF⟩ | ⟨hbi, hT⟩⟩ | ⟨j, hj, hcl⟩
        · have hb := hi_mul_le hi
          refine ⟨?_, ?_⟩
          · rw [hbi]; dsimp only [partner]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            have hm0 : (2 * sHub + i * sVar - 2 * sHub) % sVar = 0 := by
              rw [show 2 * sHub + i * sVar - 2 * sHub = i * sVar by omega, Nat.mul_mod_left]
            have hd0 : (2 * sHub + i * sVar - 2 * sHub) / sVar = i := by
              rw [show 2 * sHub + i * sVar - 2 * sHub = i * sVar by omega,
                Nat.mul_div_cancel _ (by dsimp [sVar]; omega)]
            rw [hm0, hd0, ite_eq_left rfl, ite_eq_right (by rw [hF]; decide)]
          · rw [hbi]; dsimp only [partner]; rw [ite_eq_left (by dsimp [sHub]; omega)]
        · subst hbi; have hb := hi_mul_le hi
          refine ⟨?_, ?_⟩
          · dsimp only [partner]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            have hm0 : (2 * sHub + i * sVar - 2 * sHub) % sVar = 0 := by
              rw [show 2 * sHub + i * sVar - 2 * sHub = i * sVar by omega, Nat.mul_mod_left]
            have hd0 : (2 * sHub + i * sVar - 2 * sHub) / sVar = i := by
              rw [show 2 * sHub + i * sVar - 2 * sHub = i * sVar by omega,
                Nat.mul_div_cancel _ (by dsimp [sVar]; omega)]
            simp only [hm0, hd0, ↓reduceIte, hT]
          · dsimp only [partner]
            rw [ite_eq_right (by omega), ite_eq_left (by dsimp [sHub]; omega),
              Nat.add_sub_cancel_left]
        · obtain ⟨_, _, _, _, hix, hiy, hiz, hne01, hne02, hne12⟩ := hclause_vars j hj
          obtain ⟨hgz, hex1⟩ := hclause_exact1 j hj
          have hbx := hi_mul_le hix; have hby := hi_mul_le hiy; have hbz := hi_mul_le hiz
          have hv_partner_odd : ∀ (idx : ℕ), idx < r →
              partner (2 * sHub + idx * sVar + (2 * j + 1)) = 2 * sHub + r * sVar + 3 * j := by
            intro idx hidx
            have hb_idx := hi_mul_le hidx
            dsimp only [partner]
            rw [ite_eq_right (by dsimp [sVar] at *; omega),
              ite_eq_right (by dsimp [sVar] at *; omega),
              ite_eq_left (by dsimp [sVar] at *; omega)]
            have hmod : (2 * sHub + idx * sVar + (2 * j + 1) - 2 * sHub) % sVar = 2 * j + 1 := by
              rw [show 2 * sHub + idx * sVar + (2 * j + 1) - 2 * sHub =
                (2 * j + 1) + idx * sVar by omega, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by dsimp [sVar]; omega)]
            have hne0 : 2 * j + 1 ≠ 0 := by omega
            have hodd : (2 * j + 1) % 2 = 1 := by omega
            rw [hmod, ite_eq_right hne0, ite_eq_left hodd]; omega
          have hv_partner_even : ∀ (idx : ℕ), idx < r →
              partner (2 * sHub + idx * sVar + (2 * j + 2)) =
                if idx = dvs.idxOf ((φ[j].map Prod.fst).getD 2 0) then
                  2 * sHub + r * sVar + 3 * j + 2
                else 2 * sHub + r * sVar + 3 * j + 1 := by
            intro idx hidx
            have hb_idx := hi_mul_le hidx
            dsimp only [partner]
            rw [ite_eq_right (by dsimp [sVar] at *; omega),
              ite_eq_right (by dsimp [sVar] at *; omega),
              ite_eq_left (by dsimp [sVar] at *; omega)]
            have hmod : (2 * sHub + idx * sVar + (2 * j + 2) - 2 * sHub) % sVar = 2 * j + 2 := by
              rw [show 2 * sHub + idx * sVar + (2 * j + 2) - 2 * sHub =
                (2 * j + 2) + idx * sVar by omega, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by dsimp [sVar]; omega)]
            have hdiv : (2 * sHub + idx * sVar + (2 * j + 2) - 2 * sHub) / sVar = idx := by
              rw [show 2 * sHub + idx * sVar + (2 * j + 2) - 2 * sHub =
                (2 * j + 2) + idx * sVar by omega,
                Nat.add_mul_div_right _ _ (by dsimp [sVar]; omega),
                Nat.div_eq_zero_iff.mpr (Or.inr (by dsimp [sVar]; omega)), zero_add]
            have hne0 : 2 * j + 2 ≠ 0 := by omega
            have hnodd : (2 * j + 2) % 2 ≠ 1 := by omega
            have hj2 : (2 * j + 2 - 2) / 2 = j := by omega
            rw [hmod, hdiv, ite_eq_right hne0, ite_eq_right hnodd, hj2,
              list_getD_eq_getElem φ [] hj]
          have hrem0 : (2 * sHub + r * sVar + 3 * j - (2 * sHub + r * sVar)) % 3 = 0 := by omega
          have hdiv0 : (2 * sHub + r * sVar + 3 * j - (2 * sHub + r * sVar)) / 3 = j := by omega
          have hrem1_ne0 :
              (2 * sHub + r * sVar + 3 * j + 1 - (2 * sHub + r * sVar)) % 3 ≠ 0 := by omega
          have hrem1_ne2 :
              (2 * sHub + r * sVar + 3 * j + 1 - (2 * sHub + r * sVar)) % 3 ≠ 2 := by omega
          have hdiv1 :
              (2 * sHub + r * sVar + 3 * j + 1 - (2 * sHub + r * sVar)) / 3 = j := by omega
          have hrem2_ne0 :
              (2 * sHub + r * sVar + 3 * j + 2 - (2 * sHub + r * sVar)) % 3 ≠ 0 := by omega
          have hrem2_eq2 :
              (2 * sHub + r * sVar + 3 * j + 2 - (2 * sHub + r * sVar)) % 3 = 2 := by omega
          have hdiv2 :
              (2 * sHub + r * sVar + 3 * j + 2 - (2 * sHub + r * sVar)) / 3 = j := by omega
          rcases hcl with ⟨rfl, ⟨rfl, hxT⟩ | ⟨rfl, hyT⟩ | ⟨rfl, hzT⟩⟩ |
              ⟨rfl, ⟨rfl, hx_ne⟩ | ⟨rfl, hy_ne⟩ | ⟨rfl, hzT⟩⟩ | ⟨rfl, rfl, hzF⟩
          · refine ⟨?_, (hv_partner_odd _ hix).symm⟩
            dsimp only [partner]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left hrem0, hdiv0, list_getD_eq_getElem φ [] hj,
              ite_eq_left hxT]
          · have hxF : σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)) 0) = false := by
              rcases hex1 with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
              · exact (Bool.false_ne_true (h2.symm.trans hyT)).elim
              · exact h1
              · exact h1
            have hx_neT : ¬ (σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)) 0) = true) :=
              by rw [hxF]; decide
            refine ⟨?_, (hv_partner_odd _ hiy).symm⟩
            dsimp only [partner]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left hrem0, hdiv0, list_getD_eq_getElem φ [] hj,
              ite_eq_right hx_neT, ite_eq_left hyT]
          · have hxyF : σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)) 0) = false ∧
                σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 1 0)) 0) = false := by
              rcases hex1 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, h2, _⟩
              · exact (Bool.false_ne_true (h3.symm.trans hzT)).elim
              · exact (Bool.false_ne_true (h3.symm.trans hzT)).elim
              · exact ⟨h1, h2⟩
            have hx_neT : ¬ (σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)) 0) = true) :=
              by rw [hxyF.1]; decide
            have hy_neT : ¬ (σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 1 0)) 0) = true) :=
              by rw [hxyF.2]; decide
            refine ⟨?_, (hv_partner_odd _ hiz).symm⟩
            dsimp only [partner]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left hrem0, hdiv0, list_getD_eq_getElem φ [] hj,
              ite_eq_right hx_neT, ite_eq_right hy_neT]
          · rw [← hgz] at hx_ne
            have hzF_hxF : σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 2 0)) 0) = false ∧
                σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)) 0) = false := by
              rcases hex1 with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
              · rw [h1, h3] at hx_ne; exact (hx_ne rfl).elim
              · exact ⟨h3, h1⟩
              · rw [h1, h3] at hx_ne; exact (hx_ne rfl).elim
            refine ⟨?_, by rw [hv_partner_even _ hix, ite_eq_right hne02]⟩
            dsimp only [partner]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right hrem1_ne0, ite_eq_right hrem1_ne2, hdiv1,
              list_getD_eq_getElem φ [] hj, hzF_hxF.1, hzF_hxF.2]; simp
          · rw [← hgz] at hy_ne
            have hzF_hxT : σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 2 0)) 0) = false ∧
                σ (dvs.getD (dvs.idxOf ((φ[j].map Prod.fst).getD 0 0)) 0) = true := by
              rcases hex1 with ⟨h1, _, h3⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
              · exact ⟨h3, h1⟩
              · rw [h2, h3] at hy_ne; exact (hy_ne rfl).elim
              · rw [h2, h3] at hy_ne; exact (hy_ne rfl).elim
            refine ⟨?_, by rw [hv_partner_even _ hiy, ite_eq_right hne12]⟩
            dsimp only [partner]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right hrem1_ne0, ite_eq_right hrem1_ne2, hdiv1,
              list_getD_eq_getElem φ [] hj, hzF_hxT.1, hzF_hxT.2]; simp
          · rw [← hgz] at hzT
            refine ⟨?_, ?_⟩
            · dsimp only [partner]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right hrem1_ne0, ite_eq_right hrem1_ne2, hdiv1,
                list_getD_eq_getElem φ [] hj, ite_eq_left hzT]
            · dsimp only [partner]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right hrem2_ne0, ite_eq_left hrem2_eq2, hdiv2,
                list_getD_eq_getElem φ [] hj, ite_eq_left hzT]
          · refine ⟨?_, by rw [hv_partner_even _ hiz, ite_eq_left rfl]⟩
            dsimp only [partner]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right hrem2_ne0, ite_eq_left hrem2_eq2, hdiv2,
              list_getD_eq_getElem φ [] hj, hzF]; simp
      have hpartner_adj : ∀ {a b : ℕ}, H.toSimpleGraph.Adj a b → inU b ≠ inU a →
          b = partner a := by
        intro a b hadj hne_ba
        rcases (Cslib.Complexity.Graph.toSimpleGraph_adj.mp hadj).2 with hfwd | hbwd
        · exact (hpartner_oriented a b hfwd hne_ba.symm).1
        · exact (hpartner_oriented b a hbwd hne_ba).2
      intro u w₁ w₂ _ _ _ hadj1 hadj2 ho1 ho2
      exact (hpartner_adj hadj1 ho1).trans (hpartner_adj hadj2 ho2).symm
    refine ⟨U, Uᶜ, ⟨_, h0_in⟩, ⟨_, hsHub_out⟩, disjoint_compl_right,
      Set.union_compl_self U, ?_, ?_⟩
    · intro u huU w₁ hw₁C w₂ hw₂C hadj1 hadj2
      apply Subtype.ext
      exact hunique_cross u.1 w₁.1 w₂.1
        (List.mem_range.mp u.2) (List.mem_range.mp w₁.2) (List.mem_range.mp w₂.2)
        hadj1 hadj2
        (fun h ↦ hw₁C (h.trans huU)) (fun h ↦ hw₂C (h.trans huU))
    · intro u huC w₁ hw₁U w₂ hw₂U hadj1 hadj2
      apply Subtype.ext
      have huF : inU u.1 = false := Bool.eq_false_iff.mpr huC
      exact hunique_cross u.1 w₁.1 w₂.1
        (List.mem_range.mp u.2) (List.mem_range.mp w₁.2) (List.mem_range.mp w₂.2)
        hadj1 hadj2
        (by rw [hw₁U, huF]; decide) (by rw [hw₂U, huF]; decide)

/-- Total polynomial-time Chvátal reduction from `PositiveOneInExactThreeSAT` to `MatchingCut`. -/
def chvatalToMatchingCut (φ : CNF ℕ) : Cslib.Complexity.Graph :=
  if Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck φ then
    if φ.isEmpty then
      { vertices := [0, 1], edges := [(0, 1)] }
    else
      chvatalCore φ
  else
    { vertices := [], edges := [] }

theorem polyTimeReducible_PositiveOneInExactThreeSAT_MatchingCut :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encCNF Cslib.Complexity.encGraph
      Cslib.Complexity.PositiveOneInExactThreeSAT MatchingCut := by
  have hsyn_poly : ComputableInPolyTime Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck
      Cslib.Complexity.encCNF encBool := by
    unfold Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck
    refine ComputableInPolyTime.bool_and' ?_
      Cslib.Complexity.OneSAT.computableInPolyTime_positiveCheck
    unfold Cslib.Complexity.encCNF
    exact ComputableInPolyTime.allWithInput .id'
      (Cslib.Complexity.OneSAT.computableInPolyTime_exactClauseCheck.comp
        (ComputableInPolyTime.snd _ _))
  have hemp_poly : ComputableInPolyTime (List.isEmpty (α := Clause ℕ))
      Cslib.Complexity.encCNF encBool := by
    unfold Cslib.Complexity.encCNF; fun_prop
  have hpoly : ComputableInPolyTime chvatalToMatchingCut
      Cslib.Complexity.encCNF Cslib.Complexity.encGraph := by
    unfold chvatalToMatchingCut
    exact hsyn_poly.ite
      (hemp_poly.ite (.const ({ vertices := [0, 1], edges := [(0, 1)] } : Cslib.Complexity.Graph))
        computableInPolyTime_chvatalCore)
      (.const ({ vertices := [], edges := [] } : Cslib.Complexity.Graph))
  refine ⟨chvatalToMatchingCut, hpoly, fun φ ↦ ?_⟩
  have hmem_iff : φ ∈ Cslib.Complexity.PositiveOneInExactThreeSAT ↔
      Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck φ = true ∧ φ.OneSatisfiable := by
    simp [Cslib.Complexity.PositiveOneInExactThreeSAT,
      Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck_iff, and_assoc]
  rw [hmem_iff]
  dsimp only [chvatalToMatchingCut]
  by_cases hsyn : Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck φ = true
  · simp only [hsyn, ↓reduceIte, true_and]
    by_cases hemp : φ.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hφ_nil : φ = [] := List.isEmpty_iff.mp hemp
      subst hφ_nil
      have hone : CNF.OneSatisfiable ([] : CNF ℕ) := ⟨fun _ ↦ false, rfl⟩
      have hmc : ({ vertices := [0, 1], edges := [(0, 1)] } : Cslib.Complexity.Graph) ∈
          MatchingCut := by
        rw [mem_MatchingCut_iff]
        refine ⟨{⟨0, by decide⟩}, {⟨1, by decide⟩}, ⟨⟨0, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, rfl⟩,
          Set.disjoint_left.mpr fun u h0 h1 ↦ by
            have := congrArg Subtype.val
              ((Set.mem_singleton_iff.mp h0).symm.trans (Set.mem_singleton_iff.mp h1))
            dsimp at this; omega, ?_,
          fun u _ w₁ hw₁ w₂ hw₂ _ _ ↦
            (Set.mem_singleton_iff.mp hw₁).trans (Set.mem_singleton_iff.mp hw₂).symm,
          fun v _ u₁ hu₁ u₂ hu₂ _ _ ↦
            (Set.mem_singleton_iff.mp hu₁).trans (Set.mem_singleton_iff.mp hu₂).symm⟩
        ext ⟨x, hx⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp
      exact iff_of_true hone hmc
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hm_pos : 1 ≤ φ.length := by
        rcases φ with _ | ⟨c, cs⟩
        · simp at hemp
        · simp
      exact (chvatalCore_spec hsyn hm_pos).2.symm
  · rw [ite_eq_right hsyn]
    have hnot_mc : ({ vertices := [], edges := [] } : Cslib.Complexity.Graph) ∉ MatchingCut := by
      rintro ⟨U, _, ⟨u, _⟩, _, _, _, _, _⟩; exact List.not_mem_nil u.2
    exact iff_of_false (fun h ↦ hsyn h.1) hnot_mc

end Papers.arxiv_2510_09432
