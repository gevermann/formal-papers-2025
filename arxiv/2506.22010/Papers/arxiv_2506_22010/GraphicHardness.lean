module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22010.GraphicGadget
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Fault-Tolerant Matroid Basis for Graphic Matroids (All `k ≥ 1`)

This module proves Observation 1 (`obs:hard-k`) of Matthias Bentert, Fedor V. Fomin,
Petr A. Golovach, and Laure Morelle, *Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`):
for every fixed integer `k ≥ 1`, deciding whether a graphic matroid has a `k`-fault-tolerant basis
of size at most `b` is `NP`-hard.

## Main results

- `satToGraphicFTB_mem_iff`: soundness and completeness of the height-2 tree + `Force_{k+1}`
  reduction `satToGraphicFTB k` from `SAT` to `GraphicFTB k` for every `k ≥ 1`.
- `graphicFTB_npHard` (`obs:hard-k`): `∀ k ≥ 1, NPHard encGraphicFTBInstance (GraphicFTB k)`.
-/

public section

open Set Function SimpleGraph Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped Matroid

namespace Papers.arxiv_2506_22010

section GraphicHardnessAllK

/-- Helper: two distinct members determine an unordered pair in `Sym2`. -/
private theorem sym2_eq_of_mem_of_mem {α : Type*} {e : Sym2 α} {a b : α}
    (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

/-- Helper: non-gadget edges of `satSimpleGraph k φ` connect two leaves of the same variable. -/
private theorem satSimpleGraph_link_endpoints (k : ℕ) (φ : CNF ℕ) :
    let G := satSimpleGraph k φ
    let Z : Finset {v : SatVert // v ∈ satVerts k φ} :=
      Finset.univ.filter fun v ↦ v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4
    let Leaves : Finset {v : SatVert // v ∈ satVerts k φ} :=
      Finset.univ.filter fun v ↦ v.1.1.1.1 = 2
    let E_gad : Finset (Sym2 {v : SatVert // v ∈ satVerts k φ}) :=
      G.edgeFinset.filter fun e ↦ ∃ z ∈ Z, z ∈ e
    ∀ u v : {v : SatVert // v ∈ satVerts k φ},
      G.Adj u v → s(u, v) ∉ E_gad →
      u ∈ Leaves ∧ v ∈ Leaves ∧ u.1.1.1.2 = v.1.1.1.2 := by
  intro G Z Leaves E_gad ⟨u, hu⟩ ⟨v, hv⟩ huv hng
  have huZ : ⟨u, hu⟩ ∉ Z := fun h ↦ hng (Finset.mem_filter.mpr
    ⟨SimpleGraph.mem_edgeFinset.mpr huv, ⟨u, hu⟩, h, Sym2.mem_mk_left _ _⟩)
  have hvZ : ⟨v, hv⟩ ∉ Z := fun h ↦ hng (Finset.mem_filter.mpr
    ⟨SimpleGraph.mem_edgeFinset.mpr huv, ⟨v, hv⟩, h, Sym2.mem_mk_right _ _⟩)
  simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at huZ hvZ
  simp only [Leaves, Finset.mem_filter, Finset.mem_univ, true_and]
  change satAdj φ u v = true at huv
  simp only [satAdj_eq, satAdjDir_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv
  rcases (mem_satVerts_iff k φ u).mp hu with
    rfl | ⟨_, _, rfl⟩ | ⟨i₁, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩ <;>
  rcases (mem_satVerts_iff k φ v).mp hv with
    rfl | ⟨_, _, rfl⟩ | ⟨i₂, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩
  all_goals
    first
    | (simp_all; done)
    | (refine ⟨rfl, rfl, ?_⟩
       simp only [Nat.reduceEqDiff, false_and, and_false, or_false, false_or, true_and] at huv
       rcases huv with (⟨⟨h, _⟩, _⟩ | ⟨h, _⟩) | (⟨⟨h, _⟩, _⟩ | ⟨h, _⟩)
       · exact h
       · exact h
       · exact h.symm
       · exact h.symm)

/-- Helper: exact count of leaf vertices (`tag = 2`) in `satSimpleGraph k φ`. -/
private theorem satSimpleGraph_leaves_card (k : ℕ) (φ : CNF ℕ) :
    (Finset.univ.filter fun v : {v : SatVert // v ∈ satVerts k φ} ↦ v.1.1.1.1 = 2).card =
      6 * φ.distinctVars.length * φ.length := by
  let p := φ.length
  let n := φ.distinctVars.length
  let Leaves : Finset {v : SatVert // v ∈ satVerts k φ} :=
    Finset.univ.filter fun v ↦ v.1.1.1.1 = 2
  let f : Fin n × Fin p × Fin 6 → {v : SatVert // v ∈ satVerts k φ} :=
    fun ⟨i, j, pos⟩ ↦ ⟨(((2, i.1), (j.1, pos.1)), 0), (mem_satVerts_iff k φ _).mpr
      (Or.inr (Or.inr (Or.inl ⟨i.1, i.2, j.1, j.2, pos.1, pos.2, rfl⟩)))⟩
  have hinj : Function.Injective f := by
    intro ⟨i₁, j₁, p₁⟩ ⟨i₂, j₂, p₂⟩ h
    have h' := congrArg Subtype.val h
    simp only [f, Prod.mk.injEq] at h'
    exact Prod.ext (Fin.ext h'.1.1.2) (Prod.ext (Fin.ext h'.1.2.1) (Fin.ext h'.1.2.2))
  have himg : Finset.univ.image f = Leaves := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Leaves, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, j, pos⟩, h⟩
      have h' := congrArg Subtype.val h
      dsimp only [f] at h'
      rw [← h']
    · intro ht
      rcases (mem_satVerts_iff k φ v).mp hv with
        rfl | ⟨_, _, rfl⟩ | ⟨i, hi, j, hj, pos, hpos, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, _, _, rfl⟩
      · simp at ht
      · simp at ht
      · exact ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨pos, hpos⟩), rfl⟩
      · simp at ht
      · simp at ht
  change Leaves.card = 6 * n * p
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Helper: every leaf vertex has exactly `k` neighbors in `Z`. -/
private theorem satSimpleGraph_leaf_gad_deg (k : ℕ) (φ : CNF ℕ) :
    let G := satSimpleGraph k φ
    let Z : Finset {v : SatVert // v ∈ satVerts k φ} :=
      Finset.univ.filter fun v ↦ v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4
    let Leaves : Finset {v : SatVert // v ∈ satVerts k φ} :=
      Finset.univ.filter fun v ↦ v.1.1.1.1 = 2
    ∀ w ∈ Leaves, ((G.neighborFinset w).filter (· ∈ Z)).card = k := by
  intro G Z Leaves ⟨w, hw⟩ hwL
  simp only [Leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hwL
  rcases (mem_satVerts_iff k φ w).mp hw with
    rfl | ⟨_, _, rfl⟩ | ⟨i, hi, j, hj, pos, hpos, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩
  · simp at hwL
  · simp at hwL
  · have heq : (G.neighborFinset ⟨(((2, i), (j, pos)), 0), hw⟩).filter (· ∈ Z) =
        (Finset.univ : Finset (Fin k)).image fun q ↦
          ⟨(((4, i), (j, pos)), q.1), (mem_satVerts_iff k φ _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨i, hi, j, hj, pos, hpos, q.1, q.2, rfl⟩))))⟩ := by
      ext ⟨u, hu⟩
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Z, Finset.mem_univ,
        true_and, Finset.mem_image, Subtype.mk.injEq]
      rcases (mem_satVerts_iff k φ u).mp hu with
        rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨i', hi', j', hj', pos', hpos', q', hq', rfl⟩
      · simp
      · simp
      · simp
      · simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq]
      · simp only [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, Prod.mk.injEq]
        constructor
        · intro h
          have h1 : (i = i' ∧ j = j') ∧ pos = pos' := by simpa using h.1
          exact ⟨⟨q', hq'⟩, by simp [h1.1.1, h1.1.2, h1.2]⟩
        · rintro ⟨⟨q'', _⟩, h⟩
          have hi' : i = i' := by simpa using h.1.1.2
          have hj' : j = j' := by simpa using h.1.2.1
          have hp' : pos = pos' := by simpa using h.1.2.2
          subst hi'; subst hj'; subst hp'
          exact ⟨by simp, Or.inr trivial⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Fin.ext (by simpa using congrArg Subtype.val h)
  · simp at hwL
  · simp at hwL

/-- Previous clause index modulo `p`. -/
private def prevClause (p j : ℕ) : ℕ :=
  if j = 0 then p - 1 else j - 1

private theorem nextClause_lt {p j : ℕ} (hj : j < p) : nextClause p j < p := by
  rw [nextClause_eq]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega

private theorem prevClause_lt {p j : ℕ} (hj : j < p) : prevClause p j < p := by
  unfold prevClause; split_ifs <;> omega

private theorem nextClause_prevClause {p j : ℕ} (hj : j < p) :
    nextClause p (prevClause p j) = j := by
  rw [nextClause_eq]; unfold prevClause; split_ifs <;> simp_all <;> omega

private theorem prevClause_nextClause (p j : ℕ) :
    prevClause p (nextClause p j) = j := by
  rw [nextClause_eq]; unfold prevClause; split_ifs with h1 h2 <;> simp_all
  omega

/-- Leaf vertex helper for the `SAT → GraphicFTB k` reduction. -/
private def satLeafV (k : ℕ) (φ : CNF ℕ) (i : ℕ) (hi : i < φ.distinctVars.length)
    (j : ℕ) (hj : j < φ.length) (pos : ℕ) (hpos : pos < 6) :
    {v : SatVert // v ∈ satVerts k φ} :=
  ⟨(((2, i), (j, pos)), 0), (mem_satVerts_iff k φ _).mpr
    (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, pos, hpos, rfl⟩)))⟩

/-- Partner of leaf `(i, j, pos)` along the true matching edge (`0-1`, `2-3`, `4-5`). -/
private def truePartner (k : ℕ) (φ : CNF ℕ) (i : ℕ) (hi : i < φ.distinctVars.length)
    (j : ℕ) (hj : j < φ.length) (pos : ℕ) (hpos : pos < 6) :
    {v : SatVert // v ∈ satVerts k φ} :=
  match pos with
  | 0 => satLeafV k φ i hi j hj 1 (by omega)
  | 1 => satLeafV k φ i hi j hj 0 (by omega)
  | 2 => satLeafV k φ i hi j hj 3 (by omega)
  | 3 => satLeafV k φ i hi j hj 2 (by omega)
  | 4 => satLeafV k φ i hi j hj 5 (by omega)
  | _ => satLeafV k φ i hi j hj 4 (by omega)

/-- Partner of leaf `(i, j, pos)` along the false matching edge (`1-2`, `3-4`, `5-0`). -/
private def falsePartner (k : ℕ) (φ : CNF ℕ) (i : ℕ) (hi : i < φ.distinctVars.length)
    (j : ℕ) (hj : j < φ.length) (pos : ℕ) (hpos : pos < 6) :
    {v : SatVert // v ∈ satVerts k φ} :=
  match pos with
  | 0 => satLeafV k φ i hi (prevClause φ.length j) (prevClause_lt hj) 5 (by omega)
  | 1 => satLeafV k φ i hi j hj 2 (by omega)
  | 2 => satLeafV k φ i hi j hj 1 (by omega)
  | 3 => satLeafV k φ i hi j hj 4 (by omega)
  | 4 => satLeafV k φ i hi j hj 3 (by omega)
  | _ => satLeafV k φ i hi (nextClause φ.length j) (nextClause_lt hj) 0 (by omega)

/-- Helper: every leaf is adjacent to its `truePartner` in `satSimpleGraph k φ`. -/
private theorem satSimpleGraph_truePartner_adj (k : ℕ) (φ : CNF ℕ)
    (i : ℕ) (hi : i < φ.distinctVars.length) (j : ℕ) (hj : j < φ.length)
    (pos : ℕ) (hpos : pos < 6) :
    (satSimpleGraph k φ).Adj (satLeafV k φ i hi j hj pos hpos)
      (truePartner k φ i hi j hj pos hpos) := by
  interval_cases pos <;>
    simp [satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, truePartner, satLeafV]

/-- Helper: every leaf is adjacent to its `falsePartner` in `satSimpleGraph k φ`. -/
private theorem satSimpleGraph_falsePartner_adj (k : ℕ) (φ : CNF ℕ)
    (i : ℕ) (hi : i < φ.distinctVars.length) (j : ℕ) (hj : j < φ.length)
    (pos : ℕ) (hpos : pos < 6) :
    (satSimpleGraph k φ).Adj (satLeafV k φ i hi j hj pos hpos)
      (falsePartner k φ i hi j hj pos hpos) := by
  interval_cases pos <;>
    simp [satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, falsePartner, satLeafV,
      nextClause_prevClause hj]

/-- Helper: the non-`Z` neighbors of a leaf are precisely `{truePartner, falsePartner}`. -/
private theorem satSimpleGraph_leaf_link_nbhd (k : ℕ) (φ : CNF ℕ)
    (i : ℕ) (hi : i < φ.distinctVars.length) (j : ℕ) (hj : j < φ.length)
    (pos : ℕ) (hpos : pos < 6) :
    let G := satSimpleGraph k φ
    let Z : Finset {v : SatVert // v ∈ satVerts k φ} :=
      Finset.univ.filter fun v ↦ v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4
    let lf : {v : SatVert // v ∈ satVerts k φ} :=
      ⟨(((2, i), (j, pos)), 0), (mem_satVerts_iff k φ _).mpr
        (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, pos, hpos, rfl⟩)))⟩
    (G.neighborFinset lf).filter (· ∉ Z) =
      {truePartner k φ i hi j hj pos hpos, falsePartner k φ i hi j hj pos hpos} := by
  intro G Z lf
  ext ⟨u, hu⟩
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Z, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rcases (mem_satVerts_iff k φ u).mp hu with
    rfl | ⟨_, _, rfl⟩ | ⟨i', hi', j', hj', pos', hpos', rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩
  · interval_cases pos <;>
      simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, lf, truePartner, falsePartner,
        satLeafV]
  · interval_cases pos <;>
      simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, lf, truePartner, falsePartner,
        satLeafV]
  · constructor
    · intro h
      have hadj : satAdj φ (((2, i), (j, pos)), 0) (((2, i'), (j', pos')), 0) = true := h.1
      interval_cases pos <;> interval_cases pos' <;>
        simp only [satAdj_eq, satAdjDir_eq, truePartner, falsePartner, satLeafV, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, and_true, true_and, false_and, and_false, or_false,
          false_or, Nat.reduceEqDiff, and_self] at hadj ⊢
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inl rfl
      · obtain ⟨rfl, hnxt⟩ := hadj
        have hj'eq : j' = prevClause φ.length j := by
          rw [← prevClause_nextClause φ.length j', hnxt]
        exact Or.inr (Subtype.ext (by simp [hj'eq]))
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inl rfl
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inr rfl
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inr rfl
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inl rfl
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inl rfl
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inr rfl
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inr rfl
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inl rfl
      · obtain ⟨rfl, hnxt⟩ := hadj
        exact Or.inr (Subtype.ext (by simp [hnxt]))
      · obtain ⟨rfl, rfl⟩ := hadj; exact Or.inl rfl
    · rintro (h | h)
      · rw [h]
        refine ⟨satSimpleGraph_truePartner_adj k φ i hi j hj pos hpos, ?_⟩
        interval_cases pos <;> simp
      · rw [h]
        refine ⟨satSimpleGraph_falsePartner_adj k φ i hi j hj pos hpos, ?_⟩
        interval_cases pos <;> simp
  · interval_cases pos <;> simp [truePartner, falsePartner, satLeafV]
  · interval_cases pos <;> simp [truePartner, falsePartner, satLeafV]

/-- Non-gadget neighbor of a leaf in `satSimpleGraph k φ` is its true or false partner. -/
private theorem mem_true_or_false_partner_of_adj (k : ℕ) (φ : CNF ℕ)
    (i : ℕ) (hi : i < φ.distinctVars.length) (j : ℕ) (hj : j < φ.length)
    (pos : ℕ) (hpos : pos < 6) (u : {v : SatVert // v ∈ satVerts k φ})
    (hadj : (satSimpleGraph k φ).Adj (satLeafV k φ i hi j hj pos hpos) u)
    (huZ : ¬ (u.1.1.1.1 = 3 ∨ u.1.1.1.1 = 4)) :
    u = truePartner k φ i hi j hj pos hpos ∨ u = falsePartner k φ i hi j hj pos hpos := by
  have hnb := satSimpleGraph_leaf_link_nbhd k φ i hi j hj pos hpos
  dsimp only at hnb
  have huG : u ∈ ((satSimpleGraph k φ).neighborFinset (satLeafV k φ i hi j hj pos hpos)).filter
      (· ∉ (Finset.univ.filter fun v : {v : SatVert // v ∈ satVerts k φ} ↦
        v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4)) := by
    refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, ?_⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using huZ
  unfold satLeafV at huG
  rw [hnb] at huG
  simpa only [Finset.mem_insert, Finset.mem_singleton] using huG

/-- Gadget-vertex set (`tag ∈ {3, 4}`) of `satSimpleGraph k φ`. -/
private abbrev satGadVerts (k : ℕ) (φ : CNF ℕ) : Finset {v : SatVert // v ∈ satVerts k φ} :=
  Finset.univ.filter fun v ↦ v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4

/-- Gadget-edge set (edges incident to `satGadVerts k φ`) of `satSimpleGraph k φ`. -/
private abbrev satGadEdges (k : ℕ) (φ : CNF ℕ) :
    Finset (Sym2 {v : SatVert // v ∈ satVerts k φ}) :=
  (satSimpleGraph k φ).edgeFinset.filter fun e ↦ ∃ z ∈ satGadVerts k φ, z ∈ e

/-- Core soundness helper on an opaque subgraph `H ≤ satSimpleGraph k φ` (avoids unfolding
`deleteEdges` during `Decidable`/`Fintype` kernel checks). -/
private theorem satSimpleGraph_to_sat_aux (k : ℕ) (hk : 1 ≤ k) (φ : CNF ℕ) (hp : 1 ≤ φ.length)
    (H : SimpleGraph {v : SatVert // v ∈ satVerts k φ})
    (hHsub : ∀ u v, H.Adj u v → (satSimpleGraph k φ).Adj u v)
    (hconn : H.IsEdgeConnected (k + 1 : ℕ))
    (hHcard : H.edgeSet.encard ≤ satBudget k φ) : φ.Satisfiable := by
  have : DecidableRel H.Adj := Classical.decRel H.Adj
  let : DecidableEq {v : SatVert // v ∈ satVerts k φ} := inferInstance
  have hHfin_le : H.edgeFinset.card ≤ satBudget k φ := by
    rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, SimpleGraph.coe_edgeFinset]
    exact hHcard
  let G := satSimpleGraph k φ
  let p := φ.length
  let vars := φ.distinctVars
  let n := vars.length
  let Z := satGadVerts k φ
  let Leaves : Finset {v : SatVert // v ∈ satVerts k φ} :=
    Finset.univ.filter fun v ↦ v.1.1.1.1 = 2
  let E_gad := satGadEdges k φ
  have hE_gad_card : E_gad.card = (p + 6 * n * p) * (k * (k + 3) / 2) := by
    convert satSimpleGraph_gadgetEdges_card k hk φ
  obtain ⟨_, hZdeg, _, _⟩ := satSimpleGraph_gadget_degree k φ
  have hlink_endpoints : ∀ u v : {v : SatVert // v ∈ satVerts k φ},
      G.Adj u v → s(u, v) ∉ E_gad → u ∈ Leaves ∧ v ∈ Leaves ∧ u.1.1.1.2 = v.1.1.1.2 := by
    intro u v huv hng
    refine satSimpleGraph_link_endpoints k φ u v huv fun hmem ↦ hng ?_
    convert hmem
  have hLeaves_card : Leaves.card = 6 * n * p := satSimpleGraph_leaves_card k φ
  have hleaf_gad_deg : ∀ w ∈ Leaves, ((G.neighborFinset w).filter (· ∈ Z)).card = k := by
    intro w hw; convert satSimpleGraph_leaf_gad_deg k φ w hw
  let rootV : {v : SatVert // v ∈ satVerts k φ} :=
    ⟨(((0, 0), (0, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inl rfl)⟩
  let clsV : (j : ℕ) → j < p → {v : SatVert // v ∈ satVerts k φ} := fun j hj ↦
    ⟨(((1, 0), (j, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩))⟩
  let leafV : (i : ℕ) → i < n → (j : ℕ) → j < p → (pos : ℕ) → pos < 6 →
      {v : SatVert // v ∈ satVerts k φ} := fun i hi j hj pos hpos ↦
    ⟨(((2, i), (j, pos)), 0), (mem_satVerts_iff k φ _).mpr
      (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, pos, hpos, rfl⟩)))⟩
  let gadClsV : (j : ℕ) → j < p → (q : ℕ) → q < k → {v : SatVert // v ∈ satVerts k φ} :=
    fun j hj q hq ↦ ⟨(((3, 0), (j, 0)), q), (mem_satVerts_iff k φ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, q, hq, rfl⟩))))⟩
  have : Nontrivial {v : SatVert // v ∈ satVerts k φ} :=
    ⟨⟨rootV, clsV 0 hp, by simp [rootV, clsV]⟩⟩
  have hEgad_sub : E_gad ⊆ H.edgeFinset := by
    intro e he
    obtain ⟨heG, z, hzZ, hze⟩ := Finset.mem_filter.mp he
    have hdegH : k + 1 ≤ (H.neighborFinset z).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast hconn.le_degree (u := z)
    have hsubN : H.neighborFinset z ⊆ G.neighborFinset z := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hHsub z w hw
    have hEqN : H.neighborFinset z = G.neighborFinset z :=
      Finset.eq_of_subset_of_card_le hsubN (by rw [hZdeg z hzZ]; exact hdegH)
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · have hb : b ∈ G.neighborFinset z :=
          (SimpleGraph.mem_neighborFinset G z b).mpr (SimpleGraph.mem_edgeFinset.mp heG)
        exact SimpleGraph.mem_edgeFinset.mpr
          ((SimpleGraph.mem_neighborFinset H z b).mp (hEqN ▸ hb))
      · have ha : a ∈ G.neighborFinset z :=
          (SimpleGraph.mem_neighborFinset G z a).mpr (SimpleGraph.mem_edgeFinset.mp heG).symm
        exact SimpleGraph.mem_edgeFinset.mpr
          ((SimpleGraph.mem_neighborFinset H z a).mp (hEqN ▸ ha)).symm
  let L := H.edgeFinset \ E_gad
  have hL_le : L.card ≤ 3 * n * p := by
    have hcard_sdiff : L.card = H.edgeFinset.card - E_gad.card :=
      Finset.card_sdiff_of_subset hEgad_sub
    rw [hcard_sdiff, hE_gad_card]
    change H.edgeFinset.card ≤ (p + 6 * n * p) * (k * (k + 3) / 2) + 3 * n * p at hHfin_le
    omega
  have hleaf_L_deg_ge : ∀ w ∈ Leaves, 1 ≤ ((H.neighborFinset w).filter (· ∉ Z)).card := by
    intro w hwL
    have hdegH : k + 1 ≤ (H.neighborFinset w).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast hconn.le_degree (u := w)
    have hsplit : (H.neighborFinset w).card =
        ((H.neighborFinset w).filter (· ∈ Z)).card +
        ((H.neighborFinset w).filter (· ∉ Z)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hZle : ((H.neighborFinset w).filter (· ∈ Z)).card ≤ k := by
      refine (Finset.card_le_card fun u hu ↦ ?_).trans (hleaf_gad_deg w hwL).le
      obtain ⟨huH, huZ⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G w u).mpr
          (hHsub w u ((SimpleGraph.mem_neighborFinset H w u).mp huH)), huZ⟩
    omega
  have hL_hand : ∑ w ∈ Leaves, ((H.neighborFinset w).filter (· ∉ Z)).card = 2 * L.card := by
    let H_L : SimpleGraph {v : SatVert // v ∈ satVerts k φ} :=
      { Adj := fun u v ↦ H.Adj u v ∧ s(u, v) ∉ E_gad
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun _ ⟨h1, _⟩ ↦ H.loopless.irrefl _ h1⟩ }
    have : DecidableRel H_L.Adj :=
      fun u v ↦ inferInstanceAs (Decidable (H.Adj u v ∧ s(u, v) ∉ E_gad))
    have hHL_edges : H_L.edgeFinset = L := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [H_L, L, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
        rfl
    have hsum := H_L.sum_degrees_eq_twice_card_edges
    rw [hHL_edges] at hsum
    rw [← hsum]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ Leaves)]
    · refine Finset.sum_congr rfl fun w hwL ↦ ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, H_L]
      constructor
      · rintro ⟨huH, hung⟩
        exact ⟨huH, fun huZ ↦ hung (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr (hHsub w u huH),
            u, huZ, Sym2.mem_mk_right w u⟩)⟩
      · rintro ⟨huH, huZ⟩
        refine ⟨huH, fun hgad ↦ ?_⟩
        obtain ⟨_, z, hzZ, hze⟩ := Finset.mem_filter.mp hgad
        rcases Sym2.mem_iff.mp hze with rfl | rfl
        · simp only [Leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hwL hzZ
          omega
        · exact huZ hzZ
    · intro w _ hwL
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨huH, hung⟩ := (SimpleGraph.mem_neighborFinset H_L w u).mp hu
      exact hwL (hlink_endpoints w u (hHsub w u huH) hung).1
  have hleaf_L_deg_eq : ∀ w ∈ Leaves, ((H.neighborFinset w).filter (· ∉ Z)).card = 1 := by
    intro w hwL
    by_contra hne
    have hge2 : 2 ≤ ((H.neighborFinset w).filter (· ∉ Z)).card := by
      have := hleaf_L_deg_ge w hwL; omega
    have hgt : 6 * n * p < ∑ u ∈ Leaves, ((H.neighborFinset u).filter (· ∉ Z)).card := by
      have hsplit := Finset.add_sum_erase Leaves
        (fun u ↦ ((H.neighborFinset u).filter (· ∉ Z)).card) hwL
      have hrest : Leaves.card - 1 ≤
          ∑ u ∈ Leaves.erase w, ((H.neighborFinset u).filter (· ∉ Z)).card := by
        calc Leaves.card - 1
            = ∑ _u ∈ Leaves.erase w, 1 := by simp [Finset.card_erase_of_mem hwL]
          _ ≤ _ := Finset.sum_le_sum fun u hu ↦ hleaf_L_deg_ge u (Finset.mem_of_mem_erase hu)
      rw [hLeaves_card] at hrest
      omega
    have hmul : 6 * n * p = 2 * (3 * n * p) := by ring
    omega
  have hleaf_xor : ∀ i hi j hj pos hpos,
      (H.Adj (leafV i hi j hj pos hpos) (truePartner k φ i hi j hj pos hpos) ∧
       ¬ H.Adj (leafV i hi j hj pos hpos) (falsePartner k φ i hi j hj pos hpos)) ∨
      (¬ H.Adj (leafV i hi j hj pos hpos) (truePartner k φ i hi j hj pos hpos) ∧
       H.Adj (leafV i hi j hj pos hpos) (falsePartner k φ i hi j hj pos hpos)) := by
    intro i hi j hj pos hpos
    have hne_tf : truePartner k φ i hi j hj pos hpos ≠ falsePartner k φ i hi j hj pos hpos := by
      interval_cases pos <;> simp [truePartner, falsePartner, satLeafV]
    have htf_notZ : truePartner k φ i hi j hj pos hpos ∉ Z ∧
        falsePartner k φ i hi j hj pos hpos ∉ Z := by
      interval_cases pos <;> simp [truePartner, falsePartner, satLeafV, Z]
    let w := leafV i hi j hj pos hpos
    have hwL : w ∈ Leaves := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have h1 := hleaf_L_deg_eq w hwL
    have hsub : (H.neighborFinset w).filter (· ∉ Z) ⊆
        {truePartner k φ i hi j hj pos hpos, falsePartner k φ i hi j hj pos hpos} := by
      intro u hu
      obtain ⟨huH, huZ⟩ := Finset.mem_filter.mp hu
      have huZ' : ¬ (u.1.1.1.1 = 3 ∨ u.1.1.1.1 = 4) := fun h ↦
        huZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases mem_true_or_false_partner_of_adj k φ i hi j hj pos hpos u
          (hHsub w u ((SimpleGraph.mem_neighborFinset H w u).mp huH)) huZ' with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    have hu_in : u ∈ ({truePartner k φ i hi j hj pos hpos,
        falsePartner k φ i hi j hj pos hpos} : Finset _) :=
      hsub (hu_eq ▸ Finset.mem_singleton_self u)
    have hu_adj : H.Adj w u :=
      (SimpleGraph.mem_neighborFinset H w u).mp
        (Finset.mem_filter.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
    rcases Finset.mem_insert.mp hu_in with hu1 | hu2
    · rw [hu1] at hu_eq hu_adj
      refine Or.inl ⟨hu_adj, fun hbad ↦ hne_tf.symm ?_⟩
      have hmem : falsePartner k φ i hi j hj pos hpos ∈ (H.neighborFinset w).filter (· ∉ Z) :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset H w _).mpr hbad, htf_notZ.2⟩
      rw [hu_eq, Finset.mem_singleton] at hmem
      exact hmem
    · rw [Finset.mem_singleton.mp hu2] at hu_eq hu_adj
      refine Or.inr ⟨fun hbad ↦ hne_tf ?_, hu_adj⟩
      have hmem : truePartner k φ i hi j hj pos hpos ∈ (H.neighborFinset w).filter (· ∉ Z) :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset H w _).mpr hbad, htf_notZ.1⟩
      rw [hu_eq, Finset.mem_singleton] at hmem
      exact hmem
  have hprop_block : ∀ i hi j hj,
      (H.Adj (leafV i hi j hj 0 (by omega)) (leafV i hi j hj 1 (by omega)) ↔
        H.Adj (leafV i hi j hj 2 (by omega)) (leafV i hi j hj 3 (by omega))) ∧
      (H.Adj (leafV i hi j hj 2 (by omega)) (leafV i hi j hj 3 (by omega)) ↔
        H.Adj (leafV i hi j hj 4 (by omega)) (leafV i hi j hj 5 (by omega))) ∧
      (H.Adj (leafV i hi j hj 4 (by omega)) (leafV i hi j hj 5 (by omega)) ↔
        H.Adj (leafV i hi (nextClause p j) (nextClause_lt hj) 0 (by omega))
              (leafV i hi (nextClause p j) (nextClause_lt hj) 1 (by omega))) := by
    intro i hi j hj
    have x1 := hleaf_xor i hi j hj 1 (by omega)
    have x2 := hleaf_xor i hi j hj 2 (by omega)
    have x3 := hleaf_xor i hi j hj 3 (by omega)
    have x4 := hleaf_xor i hi j hj 4 (by omega)
    have x5 := hleaf_xor i hi j hj 5 (by omega)
    have x0 := hleaf_xor i hi (nextClause p j) (nextClause_lt hj) 0 (by omega)
    have hfp0 : falsePartner k φ i hi (nextClause p j) (nextClause_lt hj) 0 (by omega) =
        leafV i hi j hj 5 (by omega) :=
      Subtype.ext (by simp [falsePartner, satLeafV, leafV, p, prevClause_nextClause])
    rw [hfp0] at x0
    simp only [truePartner, falsePartner, satLeafV] at x1 x2 x3 x4 x5 x0
    have hxor_step : ∀ {a b c d : {v : SatVert // v ∈ satVerts k φ}},
        ((H.Adj b a ∧ ¬ H.Adj b c) ∨ (¬ H.Adj b a ∧ H.Adj b c)) →
        ((H.Adj c d ∧ ¬ H.Adj c b) ∨ (¬ H.Adj c d ∧ H.Adj c b)) →
        (H.Adj a b ↔ H.Adj c d) := fun {a b c d} h1 h2 ↦
      ⟨fun hab ↦ by
        have hbc : ¬ H.Adj b c := h1.elim (·.2) (fun h ↦ absurd hab.symm h.1)
        exact h2.elim (·.1) (fun h ↦ absurd h.2.symm hbc),
       fun hcd ↦ by
        have hcb : ¬ H.Adj c b := h2.elim (·.2) (fun h ↦ absurd hcd h.1)
        exact (h1.elim (·.1) (fun h ↦ absurd h.2.symm hcb)).symm⟩
    exact ⟨hxor_step x1 x2, hxor_step x3 x4, hxor_step x5 x0⟩
  have hprop_all : ∀ i hi j hj,
      H.Adj (leafV i hi j hj 0 (by omega)) (leafV i hi j hj 1 (by omega)) ↔
        H.Adj (leafV i hi 0 hp 0 (by omega)) (leafV i hi 0 hp 1 (by omega)) := by
    intro i hi j
    induction j with
    | zero => intro _; exact Iff.rfl
    | succ j ih =>
      intro hj
      have hjlt : j < p := by omega
      have hstep := hprop_block i hi j hjlt
      have hnext_eq : nextClause p j = j + 1 := by
        rw [nextClause_eq]
        have hne : j + 1 ≠ p := by omega
        simp [hne]
      have h2 := hstep.1.trans (hstep.2.1.trans hstep.2.2)
      have h3 : H.Adj (leafV i hi (nextClause p j) (nextClause_lt hjlt) 0 (by omega))
          (leafV i hi (nextClause p j) (nextClause_lt hjlt) 1 (by omega)) ↔
          H.Adj (leafV i hi (j + 1) hj 0 (by omega)) (leafV i hi (j + 1) hj 1 (by omega)) := by
        have heq0 : leafV i hi (nextClause p j) (nextClause_lt hjlt) 0 (by omega) =
            leafV i hi (j + 1) hj 0 (by omega) := Subtype.ext (by simp [leafV, hnext_eq])
        have heq1 : leafV i hi (nextClause p j) (nextClause_lt hjlt) 1 (by omega) =
            leafV i hi (j + 1) hj 1 (by omega) := Subtype.ext (by simp [leafV, hnext_eq])
        rw [heq0, heq1]
      exact (h3.symm.trans h2.symm).trans (ih hjlt)
  let σ : ℕ → Bool := fun x ↦
    if hx : x ∈ vars then
      let i := vars.idxOf x
      have hi : i < n := List.idxOf_lt_length_of_mem hx
      decide (H.Adj (leafV i hi 0 hp 0 (by omega)) (leafV i hi 0 hp 1 (by omega)))
    else false
  refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  let S_j : Finset {v : SatVert // v ∈ satVerts k φ} := Finset.univ.filter fun v ↦
    (v.1.1.1.1 = 1 ∧ v.1.1.2.1 = j) ∨
    (v.1.1.1.1 = 3 ∧ v.1.1.2.1 = j) ∨
    ((v.1.1.1.1 = 2 ∨ v.1.1.1.1 = 4) ∧ v.1.1.2.1 = j ∧
      parentIsClause φ vars v.1.1.1.2 j v.1.1.2.2 = true)
  have hSj_ne : S_j.Nonempty := ⟨clsV j hj, by simp [S_j, clsV]⟩
  have hSj_univ : S_j ≠ Finset.univ := fun h ↦ by
    have : rootV ∈ S_j := h ▸ Finset.mem_univ rootV
    simp [S_j, rootV] at this
  have hcut_ge := (isEdgeConnected_iff_cut_card H (k + 1)).mp hconn S_j hSj_ne hSj_univ
  let cutE := H.edgeFinset.filter fun e ↦ ∃ u ∈ S_j, ∃ v ∉ S_j, e = s(u, v)
  change k + 1 ≤ cutE.card at hcut_ge
  let gadCut := (Finset.univ : Finset (Fin k)).image fun q ↦ s(rootV, gadClsV j hj q.1 q.2)
  have hgadCut_card : gadCut.card ≤ k := Finset.card_image_le.trans (by simp)
  have hex_link : ∃ e ∈ cutE, e ∉ gadCut := by
    by_contra hall
    push Not at hall
    have hle : cutE.card ≤ k := (Finset.card_le_card hall).trans hgadCut_card
    omega
  obtain ⟨e, heCut, heNotGad⟩ := hex_link
  obtain ⟨heH, u, huS, v, hvS, rfl⟩ := Finset.mem_filter.mp heCut
  have huvH : H.Adj u v := SimpleGraph.mem_edgeFinset.mp heH
  have huvG : G.Adj u v := hHsub u v huvH
  have hnot_gad : s(u, v) ∉ E_gad := by
    intro hgad
    have hbad : s(u, v) ∈ gadCut := by
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
      simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and] at huS hvS
      have huv' : satAdj φ u v = true := huvG
      have hz_or : u.1.1.1 = 3 ∨ u.1.1.1 = 4 ∨ v.1.1.1 = 3 ∨ v.1.1.1 = 4 := by
        obtain ⟨_, z, hzZ, hze⟩ := Finset.mem_filter.mp hgad
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzZ
        rcases Sym2.mem_iff.mp hze with rfl | rfl
        · rcases hzZ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases hzZ with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      rcases (mem_satVerts_iff k φ u).mp hu with
        rfl | ⟨j₁, hj₁, rfl⟩ | ⟨i₁, hi₁, j₁, hj₁, pos₁, hpos₁, rfl⟩ | ⟨j₁, hj₁, q₁, hq₁, rfl⟩ |
        ⟨i₁, hi₁, j₁, hj₁, pos₁, hpos₁, q₁, hq₁, rfl⟩
      · simp at huS
      · have hj1 : j₁ = j := by simpa using huS
        subst j₁
        rcases (mem_satVerts_iff k φ v).mp hv with
          rfl | ⟨j₂, hj₂, rfl⟩ | ⟨i₂, hi₂, j₂, hj₂, pos₂, hpos₂, rfl⟩ | ⟨j₂, hj₂, q₂, hq₂, rfl⟩ |
          ⟨i₂, hi₂, j₂, hj₂, pos₂, hpos₂, q₂, hq₂, rfl⟩
        · simp at hz_or
        · simp at hz_or
        · simp at hz_or
        · have hj2 : j = j₂ := by simpa [satAdj_eq, satAdjDir_eq] using huv'
          subst j₂; exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hvS
        · have h1 : j = j₂ ∧ parentIsClause φ vars i₂ j₂ pos₂ = true := by
            simpa [satAdj_eq, satAdjDir_eq, vars] using huv'
          rcases h1 with ⟨hj2, hpc2⟩
          subst j₂
          exact absurd (Or.inr (Or.inr ⟨Or.inr rfl, rfl, hpc2⟩)) hvS
      · have huS' : j₁ = j ∧ parentIsClause φ vars i₁ j pos₁ = true := by simpa using huS
        obtain ⟨hj1, hpc⟩ := huS'
        subst j₁
        rcases (mem_satVerts_iff k φ v).mp hv with
          rfl | ⟨j₂, hj₂, rfl⟩ | ⟨i₂, hi₂, j₂, hj₂, pos₂, hpos₂, rfl⟩ | ⟨j₂, hj₂, q₂, hq₂, rfl⟩ |
          ⟨i₂, hi₂, j₂, hj₂, pos₂, hpos₂, q₂, hq₂, rfl⟩
        · simp at hz_or
        · simp at hz_or
        · simp at hz_or
        · simp [satAdj_eq, satAdjDir_eq] at huv'
        · have h1 : (i₁ = i₂ ∧ j = j₂) ∧ pos₁ = pos₂ := by
            simpa [satAdj_eq, satAdjDir_eq] using huv'
          rcases h1 with ⟨⟨rfl, hj2⟩, rfl⟩
          subst j₂
          exact absurd (Or.inr (Or.inr ⟨Or.inr rfl, rfl, hpc⟩)) hvS
      · have hj1 : j₁ = j := by simpa using huS
        subst j₁
        rcases (mem_satVerts_iff k φ v).mp hv with
          rfl | ⟨j₂, hj₂, rfl⟩ | ⟨i₂, hi₂, j₂, hj₂, pos₂, hpos₂, rfl⟩ | ⟨j₂, hj₂, q₂, hq₂, rfl⟩ |
          ⟨i₂, hi₂, j₂, hj₂, pos₂, hpos₂, q₂, hq₂, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨q₁, hq₁⟩, Finset.mem_univ _,
            Sym2.eq_swap⟩
        · have hj2 : j₂ = j := by simpa [satAdj_eq, satAdjDir_eq] using huv'
          subst j₂; exact absurd (Or.inl ⟨rfl, rfl⟩) hvS
        · simp [satAdj_eq, satAdjDir_eq] at huv'
        · have hj2 : j = j₂ := by
            have h1 : (j = j₂ ∧ q₁ ≠ q₂) ∨ (j₂ = j ∧ q₂ ≠ q₁) := by
              simpa [satAdj_eq, satAdjDir_eq] using huv'
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact h.symm
          subst j₂; exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hvS
        · simp [satAdj_eq, satAdjDir_eq] at huv'
      · have huS' : j₁ = j ∧ parentIsClause φ vars i₁ j pos₁ = true := by simpa using huS
        obtain ⟨hj1, hpc⟩ := huS'
        subst j₁
        rcases (mem_satVerts_iff k φ v).mp hv with
          rfl | ⟨j₂, hj₂, rfl⟩ | ⟨i₂, hi₂, j₂, hj₂, pos₂, hpos₂, rfl⟩ | ⟨j₂, hj₂, q₂, hq₂, rfl⟩ |
          ⟨i₂, hi₂, j₂, hj₂, pos₂, hpos₂, q₂, hq₂, rfl⟩
        · simp [satAdj_eq, satAdjDir_eq, hpc, vars] at huv'
        · have hj2 : j₂ = j := by simpa [satAdj_eq, satAdjDir_eq, hpc, vars] using huv'
          subst j₂; exact absurd (Or.inl ⟨rfl, rfl⟩) hvS
        · have h1 : (i₂ = i₁ ∧ j₂ = j) ∧ pos₂ = pos₁ := by
            simpa [satAdj_eq, satAdjDir_eq] using huv'
          rcases h1 with ⟨⟨rfl, hj2⟩, rfl⟩
          subst j₂
          exact absurd (Or.inr (Or.inr ⟨Or.inl rfl, rfl, hpc⟩)) hvS
        · simp [satAdj_eq, satAdjDir_eq] at huv'
        · have h1 : (((i₁ = i₂ ∧ j = j₂) ∧ pos₁ = pos₂) ∧ q₁ ≠ q₂) ∨
              (((i₂ = i₁ ∧ j₂ = j) ∧ pos₂ = pos₁) ∧ q₂ ≠ q₁) := by
            simpa [satAdj_eq, satAdjDir_eq] using huv'
          rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩
          · exact absurd (Or.inr (Or.inr ⟨Or.inr rfl, rfl, hpc⟩)) hvS
          · exact absurd (Or.inr (Or.inr ⟨Or.inr rfl, rfl, hpc⟩)) hvS
    exact heNotGad hbad
  obtain ⟨huL, _, _⟩ := hlink_endpoints u v huvG hnot_gad
  rcases u with ⟨u, hu⟩
  rcases (mem_satVerts_iff k φ u).mp hu with
    rfl | ⟨_, _, rfl⟩ | ⟨i, hi, j', hj', pos, hpos, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩
  · simp [Leaves] at huL
  · simp [Leaves] at huL
  · simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and] at huS
    have hju : j' = j ∧ parentIsClause φ vars i j pos = true := by simpa using huS
    obtain ⟨hj', hpc⟩ := hju
    subst j'
    have hmem_var : vars[i] ∈ vars := List.getElem_mem hi
    have hidx_var : vars.idxOf vars[i] = i := by
      have hlt := List.idxOf_lt_length_of_mem hmem_var
      exact ((CNF.nodup_distinctVars φ).getElem_inj_iff (hi := hlt) (hj := hi)).mp
        (List.getElem_idxOf hlt)
    have hσ_val : σ vars[i] =
        decide (H.Adj (leafV i hi 0 hp 0 (by omega)) (leafV i hi 0 hp 1 (by omega))) := by
      simp only [σ, hmem_var, ↓reduceDIte]
      have h0 : leafV (vars.idxOf vars[i]) (List.idxOf_lt_length_of_mem hmem_var) 0 hp 0
          (by omega) = leafV i hi 0 hp 0 (by omega) :=
        Subtype.ext (by simp [leafV, hidx_var])
      have h1 : leafV (vars.idxOf vars[i]) (List.idxOf_lt_length_of_mem hmem_var) 0 hp 1
          (by omega) = leafV i hi 0 hp 1 (by omega) :=
        Subtype.ext (by simp [leafV, hidx_var])
      rw [h0, h1]
    have hv_in : v ∈ ({truePartner k φ i hi j hj pos hpos,
        falsePartner k φ i hi j hj pos hpos} : Finset _) := by
      have hvZ' : ¬ (v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4) := fun hvZ ↦
        hnot_gad (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr huvG, v,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvZ⟩, Sym2.mem_mk_right _ _⟩)
      rcases mem_true_or_false_partner_of_adj k φ i hi j hj pos hpos v huvG hvZ' with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hpc_pos : ∀ p', p' = 1 ∨ p' = 2 →
        (parentIsClause φ vars i j p' = true ↔ (vars[i], true) ∈ φ[j]) := by
      rintro p' (rfl | rfl) <;>
        (rw [parentIsClause_eq, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
         simp [vars])
    have hpc_neg : ∀ p', p' = 4 ∨ p' = 5 →
        (parentIsClause φ vars i j p' = true ↔ (vars[i], false) ∈ φ[j]) := by
      rintro p' (rfl | rfl) <;>
        (rw [parentIsClause_eq, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
         simp [vars])
    rw [Clause.eval_eq_true_iff]
    interval_cases pos
    · simp [parentIsClause_eq] at hpc
    · have hlit : (vars[i], true) ∈ φ[j] := (hpc_pos 1 (Or.inl rfl)).mp hpc
      have hfp_in : falsePartner k φ i hi j hj 1 (by omega) ∈ S_j := by
        simp [falsePartner, satLeafV, S_j, (hpc_pos 2 (Or.inr rfl)).mpr hlit]
      have hv_eq : v = truePartner k φ i hi j hj 1 (by omega) :=
        (Finset.mem_insert.mp hv_in).elim id fun h ↦ absurd (Finset.mem_singleton.mp h ▸ hfp_in) hvS
      rw [hv_eq] at huvH
      exact ⟨(vars[i], true), hlit, by
        rw [hσ_val]; exact decide_eq_true ((hprop_all i hi j hj).mp huvH.symm)⟩
    · have hlit : (vars[i], true) ∈ φ[j] := (hpc_pos 2 (Or.inr rfl)).mp hpc
      have hfp_in : falsePartner k φ i hi j hj 2 (by omega) ∈ S_j := by
        simp [falsePartner, satLeafV, S_j, (hpc_pos 1 (Or.inl rfl)).mpr hlit]
      have hv_eq : v = truePartner k φ i hi j hj 2 (by omega) :=
        (Finset.mem_insert.mp hv_in).elim id fun h ↦ absurd (Finset.mem_singleton.mp h ▸ hfp_in) hvS
      rw [hv_eq] at huvH
      exact ⟨(vars[i], true), hlit, by
        rw [hσ_val]
        exact decide_eq_true ((hprop_all i hi j hj).mp ((hprop_block i hi j hj).1.mpr huvH))⟩
    · simp [parentIsClause_eq] at hpc
    · have hlit : (vars[i], false) ∈ φ[j] := (hpc_neg 4 (Or.inl rfl)).mp hpc
      have htp_in : truePartner k φ i hi j hj 4 (by omega) ∈ S_j := by
        simp [truePartner, satLeafV, S_j, (hpc_neg 5 (Or.inr rfl)).mpr hlit]
      have hv_eq : v = falsePartner k φ i hi j hj 4 (by omega) :=
        (Finset.mem_insert.mp hv_in).elim (fun h ↦ absurd (h ▸ htp_in) hvS) Finset.mem_singleton.mp
      rw [hv_eq] at huvH
      have hnot45 : ¬ H.Adj (leafV i hi j hj 4 (by omega)) (leafV i hi j hj 5 (by omega)) :=
        (hleaf_xor i hi j hj 4 (by omega)).elim (fun h ↦ absurd huvH h.2) (·.1)
      have hnotbase : ¬ H.Adj (leafV i hi 0 hp 0 (by omega)) (leafV i hi 0 hp 1 (by omega)) :=
        fun h ↦ hnot45 ((hprop_block i hi j hj).2.1.mp
          ((hprop_block i hi j hj).1.mp ((hprop_all i hi j hj).mpr h)))
      exact ⟨(vars[i], false), hlit, by rw [hσ_val]; exact decide_eq_false hnotbase⟩
    · have hlit : (vars[i], false) ∈ φ[j] := (hpc_neg 5 (Or.inr rfl)).mp hpc
      have htp_in : truePartner k φ i hi j hj 5 (by omega) ∈ S_j := by
        simp [truePartner, satLeafV, S_j, (hpc_neg 4 (Or.inl rfl)).mpr hlit]
      have hv_eq : v = falsePartner k φ i hi j hj 5 (by omega) :=
        (Finset.mem_insert.mp hv_in).elim (fun h ↦ absurd (h ▸ htp_in) hvS) Finset.mem_singleton.mp
      rw [hv_eq] at huvH
      have hnot54 : ¬ H.Adj (leafV i hi j hj 5 (by omega)) (leafV i hi j hj 4 (by omega)) :=
        (hleaf_xor i hi j hj 5 (by omega)).elim (fun h ↦ absurd huvH h.2) (·.1)
      have hnotbase : ¬ H.Adj (leafV i hi 0 hp 0 (by omega)) (leafV i hi 0 hp 1 (by omega)) :=
        fun h ↦ hnot54 ((hprop_block i hi j hj).2.1.mp
          ((hprop_block i hi j hj).1.mp ((hprop_all i hi j hj).mpr h))).symm
      exact ⟨(vars[i], false), hlit, by rw [hσ_val]; exact decide_eq_false hnotbase⟩
  · simp [Leaves] at huL
  · simp [Leaves] at huL

/-- Soundness (`→`): a `(k + 1)`-edge-connected spanning subgraph of `satSimpleGraph k φ` of size
at most `satBudget k φ` yields a satisfying assignment for `φ`. -/
private theorem satSimpleGraph_to_sat (k : ℕ) (hk : 1 ≤ k) (φ : CNF ℕ) (hp : 1 ≤ φ.length) :
    (∃ B ⊆ (satSimpleGraph k φ).edgeSet,
        ((satSimpleGraph k φ).deleteEdges ((satSimpleGraph k φ).edgeSet \ B)).IsEdgeConnected
          (k + 1 : ℕ) ∧ B.encard ≤ satBudget k φ) → φ.Satisfiable := by
  rintro ⟨B, hBG, hconn, hBcard⟩
  let G := satSimpleGraph k φ
  let H := G.deleteEdges (G.edgeSet \ B)
  have hHedge : H.edgeSet = B := by
    ext e
    simp only [H, SimpleGraph.edgeSet_deleteEdges, mem_sdiff]
    exact ⟨fun ⟨heG, h⟩ ↦ by by_contra hnB; exact h ⟨heG, hnB⟩,
      fun heB ↦ ⟨hBG heB, fun h ↦ h.2 heB⟩⟩
  exact satSimpleGraph_to_sat_aux k hk φ hp H
    (fun _ _ h ↦ (SimpleGraph.deleteEdges_adj.mp h).1) hconn (hHedge ▸ hBcard)

/-- Chosen matching edge for assignment `σ` on block `(i, j)` and slot `t < 3`. -/
private def satChosenLink (k : ℕ) (φ : CNF ℕ) (σ : ℕ → Bool) :
    Fin φ.distinctVars.length × Fin φ.length × Fin 3 →
      Sym2 {v : SatVert // v ∈ satVerts k φ} :=
  fun ⟨i, j, t⟩ ↦
    if σ φ.distinctVars[i.1] then
      match t.1 with
      | 0 => s(satLeafV k φ i.1 i.2 j.1 j.2 0 (by omega),
               satLeafV k φ i.1 i.2 j.1 j.2 1 (by omega))
      | 1 => s(satLeafV k φ i.1 i.2 j.1 j.2 2 (by omega),
               satLeafV k φ i.1 i.2 j.1 j.2 3 (by omega))
      | _ => s(satLeafV k φ i.1 i.2 j.1 j.2 4 (by omega),
               satLeafV k φ i.1 i.2 j.1 j.2 5 (by omega))
    else
      match t.1 with
      | 0 => s(satLeafV k φ i.1 i.2 j.1 j.2 1 (by omega),
               satLeafV k φ i.1 i.2 j.1 j.2 2 (by omega))
      | 1 => s(satLeafV k φ i.1 i.2 j.1 j.2 3 (by omega),
               satLeafV k φ i.1 i.2 j.1 j.2 4 (by omega))
      | _ => s(satLeafV k φ i.1 i.2 j.1 j.2 5 (by omega),
               satLeafV k φ i.1 i.2 (nextClause φ.length j.1) (nextClause_lt j.2) 0 (by omega))

/-- Core cut lower-bound helper on an opaque subgraph `H ≤ satSimpleGraph k φ` containing all
gadget edges and the chosen satisfying matching (avoids unfolding `deleteEdges` during
`Decidable`/`Fintype` kernel checks). -/
private theorem sat_to_satSimpleGraph_cut (k : ℕ) (hk : 1 ≤ k) (φ : CNF ℕ)
    (σ : ℕ → Bool) (hσ : CNF.eval σ φ = true)
    (H : SimpleGraph {v : SatVert // v ∈ satVerts k φ})
    (hHsub : ∀ u v, H.Adj u v → (satSimpleGraph k φ).Adj u v)
    (hH_gad_adj : ∀ u v, (satSimpleGraph k φ).Adj u v →
      (u.1.1.1.1 = 3 ∨ u.1.1.1.1 = 4 ∨ v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4) → H.Adj u v)
    (hH_link_set : ∀ x, satChosenLink k φ σ x ∈ H.edgeSet) :
    H.IsEdgeConnected (k + 1 : ℕ) := by
  have : DecidableRel H.Adj := Classical.decRel H.Adj
  let : DecidableEq {v : SatVert // v ∈ satVerts k φ} := inferInstance
  let G := satSimpleGraph k φ
  let p := φ.length
  let vars := φ.distinctVars
  let n := vars.length
  let Z := satGadVerts k φ
  let E_gad := satGadEdges k φ
  have hH_gad : ∀ e ∈ E_gad, e ∈ H.edgeFinset := by
    intro e he
    obtain ⟨heG, z, hzZ, hze⟩ := Finset.mem_filter.mp he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzZ
    induction e using Sym2.ind with
    | _ a b =>
      refine SimpleGraph.mem_edgeFinset.mpr
        (hH_gad_adj a b (SimpleGraph.mem_edgeFinset.mp heG) ?_)
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · rcases hzZ with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hzZ with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
  let chosenLink := satChosenLink k φ σ
  let Lfin : Finset (Sym2 {v : SatVert // v ∈ satVerts k φ}) := Finset.univ.image chosenLink
  have hH_link : ∀ e ∈ Lfin, e ∈ H.edgeFinset := by
    intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (hH_link_set x)
  let rootV : {v : SatVert // v ∈ satVerts k φ} :=
    ⟨(((0, 0), (0, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inl rfl)⟩
  let clsV : (j : ℕ) → j < p → {v : SatVert // v ∈ satVerts k φ} := fun j hj ↦
    ⟨(((1, 0), (j, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩))⟩
  let leafV := satLeafV k φ
  let gadClsV : (j : ℕ) → j < p → (q : ℕ) → q < k → {v : SatVert // v ∈ satVerts k φ} :=
    fun j hj q hq ↦ ⟨(((3, 0), (j, 0)), q), (mem_satVerts_iff k φ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, q, hq, rfl⟩))))⟩
  let gadLeafV : (i : ℕ) → i < n → (j : ℕ) → j < p → (pos : ℕ) → pos < 6 → (q : ℕ) → q < k →
      {v : SatVert // v ∈ satVerts k φ} := fun i hi j hj pos hpos q hq ↦
    ⟨(((4, i), (j, pos)), q), (mem_satVerts_iff k φ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩))))⟩
  have hσ_clauses := (CNF.eval_eq_true_iff σ φ).mp hσ
  have hHsub_e : ∀ e ∈ H.edgeFinset, e ∈ G.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hHsub a b (SimpleGraph.mem_edgeFinset.mp he))
  have hLfin_eq : Lfin = Finset.univ.image chosenLink := rfl
  rw [isEdgeConnected_iff_cut_card]
  intro S hSne hSuniv
  have hmain : ∀ T : Finset {v : SatVert // v ∈ satVerts k φ},
      T.Nonempty → rootV ∉ T →
      k + 1 ≤ (H.edgeFinset.filter fun e ↦ ∃ u ∈ T, ∃ v ∉ T, e = s(u, v)).card := by
    intro T hTne hrT
    let cutT := H.edgeFinset.filter fun e ↦ ∃ u ∈ T, ∃ v ∉ T, e = s(u, v)
    let Z_cls (j : ℕ) (hj : j < p) : Finset {v : SatVert // v ∈ satVerts k φ} :=
      (Finset.univ : Finset (Fin k)).image fun q ↦ gadClsV j hj q.1 q.2
    have hZ_cls_bounds : ∀ j hj,
        let gE := H.edgeFinset.filter fun e ↦
          (∃ u ∈ T, ∃ v ∉ T, e = s(u, v)) ∧ ∃ z ∈ Z_cls j hj, z ∈ e
        (((rootV ∈ T ∧ clsV j hj ∈ T) ∨ (rootV ∉ T ∧ clsV j hj ∉ T)) →
          (∃ z ∈ Z_cls j hj, (z ∈ T) ≠ (rootV ∈ T)) → k + 1 ≤ gE.card) ∧
        (((rootV ∈ T ∧ clsV j hj ∉ T) ∨ (rootV ∉ T ∧ clsV j hj ∈ T)) → k ≤ gE.card) := by
      intro j hj
      refine forceGadget_cut_bounds k (by simp [rootV, clsV]) (Z_cls j hj) ?_ ?_ ?_
        ?_ ?_ ?_ T
      · rw [Finset.card_image_of_injective]
        · simp
        · intro a b h; exact Fin.ext (by simpa [gadClsV] using congrArg Subtype.val h)
      · simp [Z_cls, rootV, gadClsV]
      · simp [Z_cls, clsV, gadClsV]
      · intro z₁ hz₁ z₂ hz₂ hne
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hz₂
        have hqne : q₁.1 ≠ q₂.1 := fun h ↦ hne (Subtype.ext (by simp [gadClsV, h]))
        have hGadj : G.Adj (gadClsV j hj q₁.1 q₁.2) (gadClsV j hj q₂.1 q₂.2) := by
          simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, gadClsV, hqne]
        exact SimpleGraph.mem_edgeFinset.mp (hH_gad _ (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hGadj, _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inl rfl⟩, Sym2.mem_mk_left _ _⟩))
      · intro z hz
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
        have hGadj : G.Adj rootV (gadClsV j hj q.1 q.2) := by
          simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, rootV, gadClsV]
        exact SimpleGraph.mem_edgeFinset.mp (hH_gad _ (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hGadj, _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inl rfl⟩, Sym2.mem_mk_right _ _⟩))
      · intro z hz
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
        have hGadj : G.Adj (clsV j hj) (gadClsV j hj q.1 q.2) := by
          simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, clsV, gadClsV]
        exact SimpleGraph.mem_edgeFinset.mp (hH_gad _ (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hGadj, _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inl rfl⟩, Sym2.mem_mk_right _ _⟩))
    let parOf (i : ℕ) (j : ℕ) (hj : j < p) (pos : ℕ) : {v : SatVert // v ∈ satVerts k φ} :=
      if parentIsClause φ vars i j pos then clsV j hj else rootV
    let Z_leaf (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < p) (pos : ℕ) (hpos : pos < 6) :
        Finset {v : SatVert // v ∈ satVerts k φ} :=
      (Finset.univ : Finset (Fin k)).image fun q ↦ gadLeafV i hi j hj pos hpos q.1 q.2
    have hZ_leaf_bounds : ∀ i hi j hj pos hpos,
        let par := parOf i j hj pos
        let lf := leafV i hi j hj pos hpos
        let gE := H.edgeFinset.filter fun e ↦
          (∃ u ∈ T, ∃ v ∉ T, e = s(u, v)) ∧ ∃ z ∈ Z_leaf i hi j hj pos hpos, z ∈ e
        (((par ∈ T ∧ lf ∈ T) ∨ (par ∉ T ∧ lf ∉ T)) →
          (∃ z ∈ Z_leaf i hi j hj pos hpos, (z ∈ T) ≠ (par ∈ T)) → k + 1 ≤ gE.card) ∧
        (((par ∈ T ∧ lf ∉ T) ∨ (par ∉ T ∧ lf ∈ T)) → k ≤ gE.card) := by
      intro i hi j hj pos hpos
      have hne_pl : parOf i j hj pos ≠ leafV i hi j hj pos hpos := by
        dsimp only [parOf]; split_ifs <;> simp [clsV, rootV, leafV, satLeafV]
      refine forceGadget_cut_bounds k hne_pl (Z_leaf i hi j hj pos hpos) ?_ ?_ ?_
        ?_ ?_ ?_ T
      · rw [Finset.card_image_of_injective]
        · simp
        · intro a b h; exact Fin.ext (by simpa [gadLeafV] using congrArg Subtype.val h)
      · dsimp only [parOf]; split_ifs <;> simp [Z_leaf, clsV, rootV, gadLeafV]
      · simp [Z_leaf, leafV, satLeafV, gadLeafV]
      · intro z₁ hz₁ z₂ hz₂ hne
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hz₂
        have hqne : q₁.1 ≠ q₂.1 := fun h ↦ hne (Subtype.ext (by simp [gadLeafV, h]))
        have hGadj : G.Adj (gadLeafV i hi j hj pos hpos q₁.1 q₁.2)
            (gadLeafV i hi j hj pos hpos q₂.1 q₂.2) := by
          simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, gadLeafV, hqne]
        exact SimpleGraph.mem_edgeFinset.mp (hH_gad _ (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hGadj, _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr rfl⟩, Sym2.mem_mk_left _ _⟩))
      · intro z hz
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
        have hGadj : G.Adj (parOf i j hj pos) (gadLeafV i hi j hj pos hpos q.1 q.2) := by
          dsimp only [parOf]
          by_cases hpc : parentIsClause φ vars i j pos = true
          · simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, clsV, gadLeafV, hpc, vars]
          · have hpcf : parentIsClause φ vars i j pos = false := Bool.eq_false_iff.mpr hpc
            simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, rootV, gadLeafV, hpcf, vars]
        exact SimpleGraph.mem_edgeFinset.mp (hH_gad _ (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hGadj, _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr rfl⟩, Sym2.mem_mk_right _ _⟩))
      · intro z hz
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
        have hGadj : G.Adj (leafV i hi j hj pos hpos) (gadLeafV i hi j hj pos hpos q.1 q.2) := by
          simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, leafV, satLeafV, gadLeafV]
        exact SimpleGraph.mem_edgeFinset.mp (hH_gad _ (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hGadj, _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr rfl⟩, Sym2.mem_mk_right _ _⟩))
    by_cases hcls_split : ∃ j : Fin p, clsV j.1 j.2 ∉ T ∧ ∃ z ∈ Z_cls j.1 j.2, z ∈ T
    · obtain ⟨⟨j, hj⟩, hcj, z, hz, hzT⟩ := hcls_split
      have hle := (hZ_cls_bounds j hj).1 (Or.inr ⟨hrT, hcj⟩) ⟨z, hz, by simp [hzT, hrT]⟩
      exact hle.trans (Finset.card_le_card fun e he ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩)
    push Not at hcls_split
    by_cases hleaf_split : ∃ i : Fin n, ∃ j : Fin p, ∃ pos : Fin 6,
        ((parOf i.1 j.1 j.2 pos.1 ∈ T ∧ leafV i.1 i.2 j.1 j.2 pos.1 pos.2 ∈ T) ∨
         (parOf i.1 j.1 j.2 pos.1 ∉ T ∧ leafV i.1 i.2 j.1 j.2 pos.1 pos.2 ∉ T)) ∧
        ∃ z ∈ Z_leaf i.1 i.2 j.1 j.2 pos.1 pos.2, (z ∈ T) ≠ (parOf i.1 j.1 j.2 pos.1 ∈ T)
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨pos, hpos⟩, hsame, z, hz, hdiff⟩ := hleaf_split
      have hle := (hZ_leaf_bounds i hi j hj pos hpos).1 hsame ⟨z, hz, hdiff⟩
      exact hle.trans (Finset.card_le_card fun e he ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩)
    push Not at hleaf_split
    let SepCls : Finset (Fin p) := Finset.univ.filter fun j ↦ clsV j.1 j.2 ∈ T
    let SepLeaf : Finset (Fin n × Fin p × Fin 6) := Finset.univ.filter fun ⟨i, j, pos⟩ ↦
      ¬ (parOf i.1 j.1 j.2 pos.1 ∈ T ↔ leafV i.1 i.2 j.1 j.2 pos.1 pos.2 ∈ T)
    have hgad_disj_card : k * (SepCls.card + SepLeaf.card) ≤ cutT.card := by
      let fCls : Fin p → Finset (Sym2 {v : SatVert // v ∈ satVerts k φ}) := fun j ↦
        H.edgeFinset.filter fun e ↦
          (∃ u ∈ T, ∃ v ∉ T, e = s(u, v)) ∧ ∃ z ∈ Z_cls j.1 j.2, z ∈ e
      let fLeaf : Fin n × Fin p × Fin 6 → Finset (Sym2 {v : SatVert // v ∈ satVerts k φ}) :=
        fun ⟨i, j, pos⟩ ↦ H.edgeFinset.filter fun e ↦
          (∃ u ∈ T, ∃ v ∉ T, e = s(u, v)) ∧ ∃ z ∈ Z_leaf i.1 i.2 j.1 j.2 pos.1 pos.2, z ∈ e
      have hdisj_cc : Set.PairwiseDisjoint (SepCls : Set (Fin p)) fCls := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨_, _, z₁, hz₁, hz₁e⟩ := Finset.mem_filter.mp he1
        obtain ⟨_, _, z₂, hz₂, hz₂e⟩ := Finset.mem_filter.mp he2
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hz₂
        have hne_z : gadClsV j₁.1 j₁.2 q₁.1 q₁.2 ≠ gadClsV j₂.1 j₂.2 q₂.1 q₂.2 := fun h ↦ by
          have h' := congrArg Subtype.val h
          simp only [gadClsV, Prod.mk.injEq] at h'
          exact hne (Fin.ext h'.1.2.1)
        have heq := sym2_eq_of_mem_of_mem hz₁e hz₂e hne_z
        have hadj : G.Adj (gadClsV j₁.1 j₁.2 q₁.1 q₁.2) (gadClsV j₂.1 j₂.2 q₂.1 q₂.2) :=
          hHsub _ _ (SimpleGraph.mem_edgeFinset.mp (heq ▸ (Finset.mem_filter.mp he1).1))
        have h1 : (j₁.1 = j₂.1 ∧ q₁.1 ≠ q₂.1) ∨ (j₂.1 = j₁.1 ∧ q₂.1 ≠ q₁.1) := by
          simpa [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, gadClsV] using hadj
        exact hne (Fin.ext (h1.elim (·.1) (·.1.symm)))
      have hdisj_ll : Set.PairwiseDisjoint (SepLeaf : Set (Fin n × Fin p × Fin 6)) fLeaf := by
        intro x₁ _ x₂ _ hne
        rcases x₁ with ⟨i₁, j₁, p₁⟩; rcases x₂ with ⟨i₂, j₂, p₂⟩
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨_, _, z₁, hz₁, hz₁e⟩ := Finset.mem_filter.mp he1
        obtain ⟨_, _, z₂, hz₂, hz₂e⟩ := Finset.mem_filter.mp he2
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hz₂
        have hne_z : gadLeafV i₁.1 i₁.2 j₁.1 j₁.2 p₁.1 p₁.2 q₁.1 q₁.2 ≠
            gadLeafV i₂.1 i₂.2 j₂.1 j₂.2 p₂.1 p₂.2 q₂.1 q₂.2 := fun h ↦ by
          have h' := congrArg Subtype.val h
          simp only [gadLeafV, Prod.mk.injEq] at h'
          exact hne (Prod.ext (Fin.ext h'.1.1.2)
            (Prod.ext (Fin.ext h'.1.2.1) (Fin.ext h'.1.2.2)))
        have heq := sym2_eq_of_mem_of_mem hz₁e hz₂e hne_z
        have hadj : G.Adj (gadLeafV i₁.1 i₁.2 j₁.1 j₁.2 p₁.1 p₁.2 q₁.1 q₁.2)
            (gadLeafV i₂.1 i₂.2 j₂.1 j₂.2 p₂.1 p₂.2 q₂.1 q₂.2) :=
          hHsub _ _ (SimpleGraph.mem_edgeFinset.mp (heq ▸ (Finset.mem_filter.mp he1).1))
        have hsame : i₁.1 = i₂.1 ∧ j₁.1 = j₂.1 ∧ p₁.1 = p₂.1 := by
          have : (((i₁.1 = i₂.1 ∧ j₁.1 = j₂.1) ∧ p₁.1 = p₂.1) ∧ q₁.1 ≠ q₂.1) ∨
              (((i₂.1 = i₁.1 ∧ j₂.1 = j₁.1) ∧ p₂.1 = p₁.1) ∧ q₂.1 ≠ q₁.1) := by
            simpa [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, gadLeafV] using hadj
          rcases this with ⟨⟨⟨a, b⟩, c⟩, _⟩ | ⟨⟨⟨a, b⟩, c⟩, _⟩
          · exact ⟨a, b, c⟩
          · exact ⟨a.symm, b.symm, c.symm⟩
        exact hne (Prod.ext (Fin.ext hsame.1)
          (Prod.ext (Fin.ext hsame.2.1) (Fin.ext hsame.2.2)))
      have hdisj_cl : Disjoint (SepCls.biUnion fCls) (SepLeaf.biUnion fLeaf) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨j₁, _, hf1⟩ := Finset.mem_biUnion.mp he1
        obtain ⟨⟨i₂, j₂, p₂⟩, _, hf2⟩ := Finset.mem_biUnion.mp he2
        obtain ⟨_, _, z₁, hz₁, hz₁e⟩ := Finset.mem_filter.mp hf1
        obtain ⟨_, _, z₂, hz₂, hz₂e⟩ := Finset.mem_filter.mp hf2
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hz₂
        have hne_z : gadClsV j₁.1 j₁.2 q₁.1 q₁.2 ≠
            gadLeafV i₂.1 i₂.2 j₂.1 j₂.2 p₂.1 p₂.2 q₂.1 q₂.2 := by simp [gadClsV, gadLeafV]
        have heq := sym2_eq_of_mem_of_mem hz₁e hz₂e hne_z
        have hadj : G.Adj (gadClsV j₁.1 j₁.2 q₁.1 q₁.2)
            (gadLeafV i₂.1 i₂.2 j₂.1 j₂.2 p₂.1 p₂.2 q₂.1 q₂.2) :=
          hHsub _ _ (SimpleGraph.mem_edgeFinset.mp (heq ▸ (Finset.mem_filter.mp hf1).1))
        simp [G, satSimpleGraph_adj_iff, satAdj_eq, satAdjDir_eq, gadClsV, gadLeafV] at hadj
      have hsub_cut : SepCls.biUnion fCls ∪ SepLeaf.biUnion fLeaf ⊆ cutT := by
        refine Finset.union_subset ?_ ?_ <;> intro e he
        · obtain ⟨_, _, hf⟩ := Finset.mem_biUnion.mp he
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩
        · obtain ⟨_, _, hf⟩ := Finset.mem_biUnion.mp he
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩
      calc k * (SepCls.card + SepLeaf.card)
          = SepCls.card * k + SepLeaf.card * k := by ring
        _ = (∑ _j ∈ SepCls, k) + (∑ _x ∈ SepLeaf, k) := by simp
        _ ≤ (∑ j ∈ SepCls, (fCls j).card) + (∑ x ∈ SepLeaf, (fLeaf x).card) := by
            refine Nat.add_le_add (Finset.sum_le_sum fun j hj ↦ ?_)
              (Finset.sum_le_sum fun ⟨i, j, pos⟩ hx ↦ ?_)
            · exact (hZ_cls_bounds j.1 j.2).2 (Or.inr ⟨hrT, (Finset.mem_filter.mp hj).2⟩)
            · have hne := (Finset.mem_filter.mp hx).2
              refine (hZ_leaf_bounds i.1 i.2 j.1 j.2 pos.1 pos.2).2 ?_
              by_cases hpT : parOf i.1 j.1 j.2 pos.1 ∈ T
              · exact Or.inl ⟨hpT, fun h ↦ hne (by simp [hpT, h])⟩
              · exact Or.inr ⟨hpT, by by_contra h; exact hne (by simp [hpT, h])⟩
        _ = (SepCls.biUnion fCls ∪ SepLeaf.biUnion fLeaf).card := by
            rw [Finset.card_union_of_disjoint hdisj_cl, Finset.card_biUnion hdisj_cc,
              Finset.card_biUnion hdisj_ll]
        _ ≤ cutT.card := Finset.card_le_card hsub_cut
    have hsep_pos : 1 ≤ SepCls.card + SepLeaf.card := by
      by_contra h0
      have hcls0 : ∀ j : Fin p, clsV j.1 j.2 ∉ T := fun j h ↦ by
        have : 1 ≤ SepCls.card := Finset.one_le_card.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
        omega
      have hpar0 : ∀ i j hj pos, parOf i j hj pos ∉ T := fun i j hj pos ↦ by
        dsimp only [parOf]; split_ifs
        · exact hcls0 ⟨j, hj⟩
        · exact hrT
      have hleaf0 : ∀ i hi j hj pos hpos, leafV i hi j hj pos hpos ∉ T :=
        fun i hi j hj pos hpos hT ↦ by
          have : 1 ≤ SepLeaf.card := Finset.one_le_card.mpr
            ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨pos, hpos⟩), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun h ↦ hpar0 i j hj pos (h.mpr hT)⟩⟩
          omega
      obtain ⟨⟨v, hv⟩, hvT⟩ := hTne
      rcases (mem_satVerts_iff k φ v).mp hv with
        rfl | ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, pos, hpos, rfl⟩ | ⟨j, hj, q, hq, rfl⟩ |
        ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩
      · exact hrT hvT
      · exact hcls0 ⟨j, hj⟩ hvT
      · exact hleaf0 i hi j hj pos hpos hvT
      · exact hcls_split ⟨j, hj⟩ (hcls0 ⟨j, hj⟩) (gadClsV j hj q hq)
          (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, rfl⟩) hvT
      · have := hleaf_split ⟨i, hi⟩ ⟨j, hj⟩ ⟨pos, hpos⟩
          (Or.inr ⟨hpar0 i j hj pos, hleaf0 i hi j hj pos hpos⟩)
          (gadLeafV i hi j hj pos hpos q hq)
          (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, rfl⟩)
        simp only [hpar0 i j hj pos, eq_iff_iff] at this
        exact this.mp hvT
    by_cases hge2 : 2 ≤ SepCls.card + SepLeaf.card
    · have h2k : k + 1 ≤ k * (SepCls.card + SepLeaf.card) := by nlinarith
      exact h2k.trans hgad_disj_card
    · have hsum1 : SepCls.card + SepLeaf.card = 1 := by omega
      have hplus_one : ∀ e₀ ∈ Lfin, e₀ ∈ cutT → k + 1 ≤ cutT.card := by
        intro e₀ he₀L he₀cut
        have he₀_not_gad : e₀ ∉ E_gad := by
          intro hgad
          obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨t, ht⟩⟩, _, rfl⟩ := Finset.mem_image.mp (hLfin_eq ▸ he₀L)
          obtain ⟨_, z, hzZ, hze⟩ := Finset.mem_filter.mp hgad
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzZ
          dsimp only [chosenLink, satChosenLink] at hze
          split_ifs at hze <;> interval_cases t <;>
            (rcases Sym2.mem_iff.mp hze with h | h <;> rw [h] at hzZ <;> simp [satLeafV] at hzZ)
        have hgad_cut : k ≤ (cutT.filter (· ∈ E_gad)).card := by
          rcases Nat.eq_zero_or_pos SepCls.card with hc0 | hc1
          · have hl1 : SepLeaf.card = 1 := by omega
            obtain ⟨⟨i, j, pos⟩, hx⟩ := Finset.card_eq_one.mp hl1
            have hxmem : (i, j, pos) ∈ SepLeaf := hx ▸ Finset.mem_singleton_self _
            have hne := (Finset.mem_filter.mp hxmem).2
            have hle := (hZ_leaf_bounds i.1 i.2 j.1 j.2 pos.1 pos.2).2 (by
              by_cases hpT : parOf i.1 j.1 j.2 pos.1 ∈ T
              · exact Or.inl ⟨hpT, fun h ↦ hne (by simp [hpT, h])⟩
              · exact Or.inr ⟨hpT, by by_contra h; exact hne (by simp [hpT, h])⟩)
            refine hle.trans (Finset.card_le_card fun e he ↦ ?_)
            obtain ⟨heH, hcross, z, hz, hze⟩ := Finset.mem_filter.mp he
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heH, hcross⟩,
              Finset.mem_filter.mpr ⟨hHsub_e e heH, z, ?_, hze⟩⟩
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
          · have hc1' : SepCls.card = 1 := by omega
            obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1'
            have hjmem : j ∈ SepCls := hj ▸ Finset.mem_singleton_self _
            have hle := (hZ_cls_bounds j.1 j.2).2 (Or.inr ⟨hrT, (Finset.mem_filter.mp hjmem).2⟩)
            refine hle.trans (Finset.card_le_card fun e he ↦ ?_)
            obtain ⟨heH, hcross, z, hz, hze⟩ := Finset.mem_filter.mp he
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heH, hcross⟩,
              Finset.mem_filter.mpr ⟨hHsub_e e heH, z, ?_, hze⟩⟩
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        have hsub : insert e₀ (cutT.filter (· ∈ E_gad)) ⊆ cutT :=
          Finset.insert_subset_iff.mpr ⟨he₀cut, Finset.filter_subset _ _⟩
        have hnot : e₀ ∉ cutT.filter (· ∈ E_gad) := fun h ↦
          he₀_not_gad (Finset.mem_filter.mp h).2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hcard
        omega
      rcases Nat.eq_zero_or_pos SepCls.card with hc0 | hc1
      · have hl1 : SepLeaf.card = 1 := by omega
        obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨pos, hpos⟩⟩, hx⟩ := Finset.card_eq_one.mp hl1
        have hcls0 : ∀ j' : Fin p, clsV j'.1 j'.2 ∉ T := fun j' h ↦ by
          have : j' ∈ SepCls := Finset.mem_filter.mpr ⟨Finset.mem_univ j', h⟩
          rw [Finset.card_eq_zero.mp hc0] at this; exact absurd this (Finset.notMem_empty _)
        have hpar0 : ∀ i' j' hj' pos', parOf i' j' hj' pos' ∉ T := fun i' j' hj' pos' ↦ by
          dsimp only [parOf]; split_ifs
          · exact hcls0 ⟨j', hj'⟩
          · exact hrT
        have hleaf_in : leafV i hi j hj pos hpos ∈ T := by
          have hxmem : (⟨i, hi⟩, ⟨j, hj⟩, ⟨pos, hpos⟩) ∈ SepLeaf :=
            hx ▸ Finset.mem_singleton_self _
          have hne := (Finset.mem_filter.mp hxmem).2
          by_contra hnot
          exact hne (by simp [hpar0 i j hj pos, hnot])
        have hother_out : ∀ i' hi' j' hj' pos' hpos',
            leafV i' hi' j' hj' pos' hpos' ≠ leafV i hi j hj pos hpos →
            leafV i' hi' j' hj' pos' hpos' ∉ T := by
          intro i' hi' j' hj' pos' hpos' hne hT
          have hmem : (⟨i', hi'⟩, ⟨j', hj'⟩, ⟨pos', hpos'⟩) ∈ SepLeaf :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hpar0 i' j' hj' pos' (h.mpr hT)⟩
          rw [hx, Finset.mem_singleton] at hmem
          rcases Prod.mk.inj hmem with ⟨hi_eq, hjp⟩
          rcases Prod.mk.inj hjp with ⟨hj_eq, hp_eq⟩
          cases hi_eq; cases hj_eq; cases hp_eq
          exact hne rfl
        let partner := if σ vars[i] then truePartner k φ i hi j hj pos hpos
          else falsePartner k φ i hi j hj pos hpos
        have hne_p : partner ≠ leafV i hi j hj pos hpos := by
          dsimp only [partner]
          split_ifs <;> interval_cases pos <;> simp [truePartner, falsePartner, leafV, satLeafV]
        have hpartner_out : partner ∉ T := by
          dsimp only [partner] at hne_p ⊢
          split_ifs at hne_p ⊢ <;> interval_cases pos <;>
            exact hother_out _ (by omega) _
              (by first | exact hj | exact prevClause_lt hj | exact nextClause_lt hj)
              _ (by omega) hne_p
        have hedge_in_L : s(leafV i hi j hj pos hpos, partner) ∈ Lfin := by
          rw [hLfin_eq]
          dsimp only [partner]
          clear hpartner_out hne_p partner
          have mem_img (j' : ℕ) (hj' : j' < p) (t : ℕ) (ht : t < 3)
              {e : Sym2 {v : SatVert // v ∈ satVerts k φ}}
              (heq : chosenLink ((⟨i, hi⟩, ⟨j', hj'⟩, ⟨t, ht⟩) : Fin n × Fin p × Fin 3) = e) :
              e ∈ Finset.univ.image chosenLink :=
            Finset.mem_image.mpr ⟨((⟨i, hi⟩, ⟨j', hj'⟩, ⟨t, ht⟩) : Fin n × Fin p × Fin 3),
              Finset.mem_univ _, heq⟩
          by_cases hσi : σ vars[i] = true
          · simp only [hσi, ↓reduceIte]
            interval_cases pos
            · exact mem_img j hj 0 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσi, ↓reduceIte,
                  truePartner, leafV])
            · exact mem_img j hj 0 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσi, ↓reduceIte,
                      truePartner, leafV]
                    exact Sym2.eq_swap)
            · exact mem_img j hj 1 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσi, ↓reduceIte,
                  truePartner, leafV])
            · exact mem_img j hj 1 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσi, ↓reduceIte,
                      truePartner, leafV]
                    exact Sym2.eq_swap)
            · exact mem_img j hj 2 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσi, ↓reduceIte,
                  truePartner, leafV])
            · exact mem_img j hj 2 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσi, ↓reduceIte,
                      truePartner, leafV]
                    exact Sym2.eq_swap)
          · have hσif : σ vars[i] = false := Bool.eq_false_iff.mpr hσi
            simp only [hσif, Bool.false_eq_true, ↓reduceIte]
            interval_cases pos
            · refine mem_img (prevClause p j) (prevClause_lt hj) 2 (by omega) ?_
              simp only [chosenLink, satChosenLink, vars, hσif, Bool.false_eq_true, ↓reduceIte,
                falsePartner, leafV, satLeafV]
              have heq1 : (⟨(((2, i), (nextClause p (prevClause p j), 0)), 0),
                    (mem_satVerts_iff k φ _).mpr
                      (Or.inr (Or.inr (Or.inl ⟨i, hi, nextClause p (prevClause p j),
                        nextClause_lt (prevClause_lt hj), 0, by omega, rfl⟩)))⟩ :
                    {v // v ∈ satVerts k φ}) =
                  ⟨(((2, i), (j, 0)), 0), (mem_satVerts_iff k φ _).mpr
                    (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, 0, by omega, rfl⟩)))⟩ :=
                Subtype.ext (by simp [nextClause_prevClause hj])
              rw [heq1, Sym2.eq_swap]
            · exact mem_img j hj 0 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσif, Bool.false_eq_true,
                  ↓reduceIte, falsePartner, leafV])
            · exact mem_img j hj 0 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσif, Bool.false_eq_true,
                  ↓reduceIte, falsePartner, leafV]; exact Sym2.eq_swap)
            · exact mem_img j hj 1 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσif, Bool.false_eq_true,
                  ↓reduceIte, falsePartner, leafV])
            · exact mem_img j hj 1 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσif, Bool.false_eq_true,
                  ↓reduceIte, falsePartner, leafV]; exact Sym2.eq_swap)
            · exact mem_img j hj 2 (by omega)
                (by simp only [chosenLink, satChosenLink, vars, hσif, Bool.false_eq_true,
                  ↓reduceIte, falsePartner, leafV])
        exact hplus_one _ hedge_in_L (Finset.mem_filter.mpr
          ⟨hH_link _ hedge_in_L, leafV i hi j hj pos hpos, hleaf_in, partner, hpartner_out, rfl⟩)
      · have hc1' : SepCls.card = 1 := by omega
        have hl0 : SepLeaf.card = 0 := by omega
        obtain ⟨⟨j, hj⟩, hj_eq⟩ := Finset.card_eq_one.mp hc1'
        have hj_mem : (⟨j, hj⟩ : Fin p) ∈ SepCls := hj_eq ▸ Finset.mem_singleton_self _
        have hcj_in : clsV j hj ∈ T := (Finset.mem_filter.mp hj_mem).2
        have hleaf_iff : ∀ i hi j' hj' pos hpos,
            leafV i hi j' hj' pos hpos ∈ T ↔ parOf i j' hj' pos ∈ T := by
          intro i hi j' hj' pos hpos
          by_contra hne
          have hmem : (⟨i, hi⟩, ⟨j', hj'⟩, ⟨pos, hpos⟩) ∈ SepLeaf :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne h.symm⟩
          rw [Finset.card_eq_zero.mp hl0] at hmem
          exact absurd hmem (Finset.notMem_empty _)
        have hcl_sat : φ[j].eval σ = true := hσ_clauses φ[j] (List.getElem_mem hj)
        obtain ⟨⟨x, b⟩, hxb_mem, hσx⟩ := (Clause.eval_eq_true_iff σ φ[j]).mp hcl_sat
        have hx_vars : x ∈ vars :=
          CNF.mem_distinctVars.mpr
            (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, b, hxb_mem⟩)
        let i := vars.idxOf x
        have hi : i < n := List.idxOf_lt_length_of_mem hx_vars
        have hvars_i : vars[i] = x := List.getElem_idxOf hi
        cases b with
        | true =>
          have hpc1 : parentIsClause φ vars i j 1 = true := by
            rw [parentIsClause_eq, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
            simpa [hvars_i] using hxb_mem
          have h1T : leafV i hi j hj 1 (by omega) ∈ T := by
            rw [hleaf_iff]; simp [parOf, hpc1, hcj_in]
          have h0nT : leafV i hi j hj 0 (by omega) ∉ T := by
            rw [hleaf_iff]; simp [parOf, parentIsClause_eq, hrT]
          have heL : s(leafV i hi j hj 0 (by omega), leafV i hi j hj 1 (by omega)) ∈ Lfin :=
            hLfin_eq ▸ Finset.mem_image.mpr ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨0, by omega⟩), Finset.mem_univ _,
              by simp only [chosenLink, satChosenLink, vars, hvars_i, hσx, ↓reduceIte,
                leafV, satLeafV]⟩
          exact hplus_one _ heL (Finset.mem_filter.mpr
            ⟨hH_link _ heL, leafV i hi j hj 1 (by omega), h1T,
              leafV i hi j hj 0 (by omega), h0nT, Sym2.eq_swap⟩)
        | false =>
          have hpc4 : parentIsClause φ vars i j 4 = true := by
            rw [parentIsClause_eq, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
            simpa [hvars_i] using hxb_mem
          have h4T : leafV i hi j hj 4 (by omega) ∈ T := by
            rw [hleaf_iff]; simp [parOf, hpc4, hcj_in]
          have h3nT : leafV i hi j hj 3 (by omega) ∉ T := by
            rw [hleaf_iff]; simp [parOf, parentIsClause_eq, hrT]
          have heL : s(leafV i hi j hj 3 (by omega), leafV i hi j hj 4 (by omega)) ∈ Lfin :=
            hLfin_eq ▸ Finset.mem_image.mpr ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨1, by omega⟩), Finset.mem_univ _,
              by simp only [chosenLink, satChosenLink, vars, hvars_i, hσx, Bool.false_eq_true,
                ↓reduceIte, leafV, satLeafV]⟩
          exact hplus_one _ heL (Finset.mem_filter.mpr
            ⟨hH_link _ heL, leafV i hi j hj 4 (by omega), h4T,
              leafV i hi j hj 3 (by omega), h3nT, Sym2.eq_swap⟩)
  by_cases hr : rootV ∈ S
  · have hSc_ne : Sᶜ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
      exact hSuniv hemp
    have hcut_eq : (H.edgeFinset.filter fun e ↦ ∃ u ∈ Sᶜ, ∃ v ∉ Sᶜ, e = s(u, v)).card =
        (H.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)).card := by
      refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_compl, not_not] at he ⊢
        obtain ⟨heH, u, hu, v, hv, rfl⟩ := he
        exact ⟨heH, v, hv, u, hu, Sym2.eq_swap⟩
      · simp only [Finset.mem_filter, Finset.mem_compl, not_not] at he ⊢
        obtain ⟨heH, u, hu, v, hv, rfl⟩ := he
        exact ⟨s(u, v), ⟨heH, v, hv, u, hu, Sym2.eq_swap⟩, rfl⟩
    exact (hmain Sᶜ hSc_ne (by simp [hr])).trans hcut_eq.le
  · exact hmain S hSne hr

/-- Opaque-`B` wrapper connecting `deleteEdges` to `sat_to_satSimpleGraph_cut` without unfolding
`Bfin` during kernel checks. -/
private theorem sat_to_satSimpleGraph_finish (k : ℕ) (hk : 1 ≤ k) (φ : CNF ℕ)
    (σ : ℕ → Bool) (hσ : CNF.eval σ φ = true)
    (B : Set (Sym2 {v : SatVert // v ∈ satVerts k φ}))
    (hBG : B ⊆ (satSimpleGraph k φ).edgeSet)
    (hB_gad : ∀ u v, (satSimpleGraph k φ).Adj u v →
      (u.1.1.1.1 = 3 ∨ u.1.1.1.1 = 4 ∨ v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4) → s(u, v) ∈ B)
    (hB_link : ∀ x, satChosenLink k φ σ x ∈ B) :
    ((satSimpleGraph k φ).deleteEdges ((satSimpleGraph k φ).edgeSet \ B)).IsEdgeConnected
      (k + 1 : ℕ) := by
  let G := satSimpleGraph k φ
  let H := G.deleteEdges (G.edgeSet \ B)
  have hHedge : H.edgeSet = B := by
    ext e
    simp only [H, SimpleGraph.edgeSet_deleteEdges, mem_sdiff]
    exact ⟨fun ⟨heG, h⟩ ↦ by by_contra hnB; exact h ⟨heG, hnB⟩,
      fun heB ↦ ⟨hBG heB, fun h ↦ h.2 heB⟩⟩
  exact sat_to_satSimpleGraph_cut k hk φ σ hσ H
    (fun _ _ h ↦ (SimpleGraph.deleteEdges_adj.mp h).1)
    (fun u v huv hz ↦ SimpleGraph.deleteEdges_adj.mpr
      ⟨huv, fun hdiff ↦ hdiff.2 (hB_gad u v huv hz)⟩)
    (fun x ↦ hHedge ▸ hB_link x)

/-- Completeness (`←`): a satisfying assignment for `φ` yields a `(k + 1)`-edge-connected
spanning subgraph of `satSimpleGraph k φ` of size at most `satBudget k φ`. -/
private theorem sat_to_satSimpleGraph (k : ℕ) (hk : 1 ≤ k) (φ : CNF ℕ) :
    φ.Satisfiable →
    ∃ B ⊆ (satSimpleGraph k φ).edgeSet,
      ((satSimpleGraph k φ).deleteEdges ((satSimpleGraph k φ).edgeSet \ B)).IsEdgeConnected
        (k + 1 : ℕ) ∧ B.encard ≤ satBudget k φ := by
  rintro ⟨σ, hσ⟩
  let G := satSimpleGraph k φ
  let p := φ.length
  let n := φ.distinctVars.length
  let E_gad := satGadEdges k φ
  have hE_gad_card : E_gad.card = (p + 6 * n * p) * (k * (k + 3) / 2) :=
    satSimpleGraph_gadgetEdges_card k hk φ
  let B : Set (Sym2 {v : SatVert // v ∈ satVerts k φ}) :=
    (E_gad : Set _) ∪ Set.range (satChosenLink k φ σ)
  have hBG : B ⊆ G.edgeSet := by
    rintro e (he | ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨t, ht⟩⟩, rfl⟩)
    · exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1
    · dsimp only [satChosenLink]
      split_ifs
      · interval_cases t
        · exact satSimpleGraph_truePartner_adj k φ i hi j hj 0 (by omega)
        · exact satSimpleGraph_truePartner_adj k φ i hi j hj 2 (by omega)
        · exact satSimpleGraph_truePartner_adj k φ i hi j hj 4 (by omega)
      · interval_cases t
        · exact satSimpleGraph_falsePartner_adj k φ i hi j hj 1 (by omega)
        · exact satSimpleGraph_falsePartner_adj k φ i hi j hj 3 (by omega)
        · exact satSimpleGraph_falsePartner_adj k φ i hi j hj 5 (by omega)
  have hBcard : B.encard ≤ satBudget k φ := by
    let E_gadS : Set (Sym2 {v : SatVert // v ∈ satVerts k φ}) := E_gad
    calc B.encard ≤ E_gadS.encard + (Set.range (satChosenLink k φ σ)).encard :=
          Set.encard_union_le E_gadS (Set.range (satChosenLink k φ σ))
      _ ≤ (((p + 6 * n * p) * (k * (k + 3) / 2) : ℕ) : ℕ∞) + ((3 * n * p : ℕ) : ℕ∞) := by
          rw [show E_gadS.encard = (E_gad.card : ℕ∞) from Set.encard_coe_eq_coe_finsetCard E_gad,
            hE_gad_card]
          gcongr
          calc (Set.range (satChosenLink k φ σ)).encard
              = ((satChosenLink k φ σ) '' Set.univ).encard := by rw [Set.image_univ]
            _ ≤ (Set.univ : Set (Fin n × Fin p × Fin 3)).encard :=
                Set.encard_image_le (satChosenLink k φ σ) Set.univ
            _ = ENat.card (Fin n × Fin p × Fin 3) := Set.encard_univ _
            _ = ((3 * n * p : ℕ) : ℕ∞) := by
                rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_prod,
                  Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
                exact congrArg Nat.cast (by ring)
      _ = satBudget k φ := by rw [← Nat.cast_add]; rfl
  have hconn := sat_to_satSimpleGraph_finish k hk φ σ hσ B hBG
    (fun u v huv hz ↦ by
      refine Or.inl (Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, ?_⟩))
      rcases hz with h | h | h | h
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩, Sym2.mem_mk_left u v⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩, Sym2.mem_mk_left u v⟩
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩, Sym2.mem_mk_right u v⟩
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩, Sym2.mem_mk_right u v⟩)
    (fun x ↦ Or.inr ⟨x, rfl⟩)
  exact ⟨B, hBG, hconn, hBcard⟩

/-- Correctness of the full `SAT → GraphicFTB k` reduction for every `k ≥ 1`. -/
theorem satToGraphicFTB_mem_iff (k : ℕ) (hk : 1 ≤ k) (φ : CNF ℕ) :
    φ ∈ SAT ↔ satToGraphicFTB k φ ∈ GraphicFTB k := by
  rw [satToGraphicFTB_eq]
  rw [mem_SAT]
  by_cases hemp : φ.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hnil : φ = [] := List.isEmpty_iff.mp hemp
    subst hnil
    exact ⟨fun _ ↦ yesGraphicFTB_mem k hk, fun _ ↦ ⟨fun _ ↦ false, rfl⟩⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hany : φ.any List.isEmpty = true
    · simp only [hany, ↓reduceIte]
      have hnil_mem : [] ∈ φ := by
        obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hany
        exact List.isEmpty_iff.mp hce ▸ hc
      have hunsat : ¬ φ.Satisfiable := by
        rintro ⟨σ, hσ⟩
        have := (CNF.eval_eq_true_iff σ φ).mp hσ [] hnil_mem
        simp at this
      exact ⟨fun h ↦ absurd h hunsat, fun h ↦ absurd h (noGraphicFTB_not_mem k hk)⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      have hne_nil : φ ≠ [] := fun h ↦ hemp (by simp [h])
      have hp : 1 ≤ φ.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_of_ne_nil hne_nil).ne'
      have hn : 1 ≤ φ.distinctVars.length := by
        obtain ⟨c, rest, hφ⟩ := List.exists_cons_of_ne_nil hne_nil
        have hcne : c ≠ [] := fun h ↦ hany (List.any_eq_true.mpr ⟨c, hφ ▸ List.mem_cons_self,
          by simp [h]⟩)
        obtain ⟨lit, lits, hc⟩ := List.exists_cons_of_ne_nil hcne
        have hmem : lit.1 ∈ φ.distinctVars :=
          CNF.mem_distinctVars.mpr
            (CNF.mem_vars.mpr ⟨c, hφ ▸ List.mem_cons_self, lit.2, hc ▸ List.mem_cons_self⟩)
        exact Nat.one_le_iff_ne_zero.mpr (List.length_pos_of_mem hmem).ne'
      have hbud : 1 ≤ satBudget k φ := by
        rw [satBudget_eq]
        have hpos : 1 ≤ 3 * φ.distinctVars.length * φ.length := by nlinarith
        exact hpos.trans (Nat.le_add_left _ _)
      rw [mem_graphicFTB_iff]
      simp only [hbud, true_and]
      have hiso := satGraphIso k φ
      have hSconn := satSimpleGraph_connected k hk φ
      have : Nonempty
          {v // v ∈ (Cslib.Complexity.Graph.ofAdj (satVerts k φ) (satAdj φ)).vertices} :=
        ⟨hiso.symm ⟨(((0, 0), (0, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inl rfl)⟩⟩
      have hGconn : (Cslib.Complexity.Graph.ofAdj (satVerts k φ) (satAdj φ)).induced.Connected := by
        refine ⟨fun u v ↦ ?_⟩
        obtain ⟨w⟩ := hSconn.preconnected (hiso u) (hiso v)
        exact ⟨(w.map hiso.symm.toHom).copy (by simp) (by simp)⟩
      rw [cycleMatroid_hasFTB_le_iff_exists_isEdgeConnected hGconn,
        iso_exists_isEdgeConnected_iff hiso]
      exact ⟨sat_to_satSimpleGraph k hk φ, satSimpleGraph_to_sat k hk φ hp⟩

/-- **Observation 1 (`obs:hard-k`)**: For every integer `k ≥ 1`, it is `NP`-hard to decide whether
a graphic matroid given with an integer budget `b ≥ 1` has a `k`-fault-tolerant basis of size at
most `b`. -/
theorem graphicFTB_npHard (k : ℕ) (hk : 1 ≤ k) :
    NPHard encGraphicFTBInstance (GraphicFTB k) :=
  CookLevin.SAT_npHard.trans
    ⟨satToGraphicFTB k, computableInPolyTime_satToGraphicFTB k, satToGraphicFTB_mem_iff k hk⟩

end GraphicHardnessAllK

end Papers.arxiv_2506_22010
