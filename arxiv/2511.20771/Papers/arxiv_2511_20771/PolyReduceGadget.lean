module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.ExcessLeaves
public import Papers.arxiv_2511_20771.ListGraph

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Encoding Size Bounds and Executable Stretch-Gadget Primitives

This module provides reusable `Cslib.Complexity.Graph` binary-encoding size bounds and the
polynomial-time executable construction of the Definition 11 stretch gadget (`StretchGadget.lean`)
used by Stage 1 of the Theorem 1 reduction (`PolyReduceStretch.lean`):

* `length_encGraph_le`, `vert_size_le_encGraph`, `edge_size_le_encGraph`,
  `length_distinctVertices_le`, `length_distinctArcs_le`, `length_filter_add_not`.
* `encGadgetVert`, `gadgetRank_inj`, `gadgetRank_lt`, `length_gadgetVertList_le`,
  `allocGadgetVert`, `stretchOutVerts`, `stretchGadgetArcsList` and their `ComputableInPolyTime`
  certificates and exact Finset equivalences.
-/

public section

namespace Papers.arxiv_2511_20771

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FinDigraph

/-! ### Reusable Encoding Length Bounds for `Cslib.Complexity.Graph` -/

theorem nat_size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  refine Nat.size_le.mpr ?_
  have ha : a < 2 ^ a.size := Nat.lt_size_self a
  have hb : b < 2 ^ b.size := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ]
  omega

theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem length_encGraph_le {G : Graph} {Vmax Emax b : ℕ}
    (hV : G.vertices.length ≤ Vmax) (hE : G.edges.length ≤ Emax)
    (hVb : ∀ u ∈ G.vertices, u.size ≤ b)
    (hEb : ∀ e ∈ G.edges, e.1.size ≤ b ∧ e.2.size ≤ b) :
    (encGraph G).length ≤ Vmax * (4 * b + 2) + 1 + Emax * (6 * b + 3) := by
  have hv : (encList encNat G.vertices).length ≤ Vmax * (2 * b + 1) := by
    have h1 := length_encList_le encNat G.vertices (b := b) fun u hu => by
      rw [length_encNat_eq_size]; exact hVb u hu
    exact h1.trans (Nat.mul_le_mul_right _ hV)
  have he : (encList (encPair encNat encNat) G.edges).length ≤ Emax * (6 * b + 3) := by
    have h1 := length_encList_le (encPair encNat encNat) G.edges (b := 3 * b + 1) fun e he => by
      rw [length_encPair, length_encNat_eq_size, length_encNat_eq_size]
      have ⟨h1, h2⟩ := hEb e he; omega
    have h2 : 2 * (3 * b + 1) + 1 = 6 * b + 3 := by omega
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hE)
  rw [encGraph_apply, length_encPair]; dsimp only
  have hmul : 2 * (Vmax * (2 * b + 1)) = Vmax * (4 * b + 2) := by ring
  omega

theorem vert_size_le_encGraph {G : Graph} {u : ℕ} (hu : u ∈ G.vertices) :
    u.size ≤ (encGraph G).length := by
  have h1 := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
    G.vertices u hu
  rw [length_encNat_eq_size] at h1
  rw [encGraph_apply, length_encPair]; dsimp only; omega

theorem edge_size_le_encGraph {G : Graph} {e : ℕ × ℕ} (he : e ∈ G.edges) :
    e.1.size ≤ (encGraph G).length ∧ e.2.size ≤ (encGraph G).length := by
  have h1 := SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
    (encL := encList (encPair encNat encNat)) G.edges e he
  rw [length_encPair, length_encNat_eq_size, length_encNat_eq_size] at h1
  rw [encGraph_apply, length_encPair]; dsimp only; omega

theorem length_distinctVertices_le (G : Graph) : G.distinctVertices.length ≤ G.vertices.length :=
  (Graph.nodup_distinctVertices G).length_le_of_subset fun _ h => Graph.mem_distinctVertices.mp h

theorem length_distinctArcs_le (G : Graph) : (distinctArcs G).length ≤ G.edges.length :=
  (nodup_distinctArcs G).length_le_of_subset fun _ h =>
    (mem_graphToFinDigraph_arcs.mp (mem_distinctArcs.mp h)).1

theorem length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [hp] <;> omega

/-! ### Unary Encoding of `GadgetVert` and Polynomial-Time Gadget Construction -/

private def gadgetVertToTuple : GadgetVert → ℕ × (ℕ × (ℕ × ℕ))
  | .u i j => (0, (i, (j, 0)))
  | .u' i j => (1, (i, (j, 0)))
  | .w i j k => (2, (i, (j, k)))

private theorem gadgetVertToTuple_inj : Function.Injective gadgetVertToTuple := by
  intro a b h
  cases a <;> cases b <;>
    simp only [gadgetVertToTuple, Prod.mk.injEq, Nat.reduceEqDiff, false_and, and_true] at h
  · rcases h with ⟨_, rfl, rfl⟩; rfl
  · rcases h with ⟨_, rfl, rfl⟩; rfl
  · rcases h with ⟨_, rfl, rfl, rfl⟩; rfl

private def encGadgetVertTuple : ℕ × (ℕ × (ℕ × ℕ)) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encUnary))

/-- Unary encoding of `GadgetVert` as `(tag, (i, (j, k)))`. -/
def encGadgetVert : GadgetVert ↪ List Bool :=
  ⟨fun g => encGadgetVertTuple (gadgetVertToTuple g),
    encGadgetVertTuple.injective.comp gadgetVertToTuple_inj⟩

private def gvTag : GadgetVert → ℕ
  | .u _ _ => 0
  | .u' _ _ => 1
  | .w _ _ _ => 2

private def gvI : GadgetVert → ℕ
  | .u i _ => i
  | .u' i _ => i
  | .w i _ _ => i

private def gvJ : GadgetVert → ℕ
  | .u _ j => j
  | .u' _ j => j
  | .w _ j _ => j

private def gvK : GadgetVert → ℕ
  | .u _ _ => 0
  | .u' _ _ => 0
  | .w _ _ k => k

private theorem computableInPolyTime_gvTuple :
    ComputableInPolyTime gadgetVertToTuple encGadgetVert encGadgetVertTuple :=
  of_eq fun _ => rfl

private theorem computableInPolyTime_gvTag :
    ComputableInPolyTime gvTag encGadgetVert encUnary := by
  have h : gvTag = Prod.fst ∘ gadgetVertToTuple := by funext g; cases g <;> rfl
  rw [h]; exact (fst _ _).comp computableInPolyTime_gvTuple

private theorem computableInPolyTime_gvI :
    ComputableInPolyTime gvI encGadgetVert encUnary := by
  have h : gvI = (fun t : ℕ × (ℕ × (ℕ × ℕ)) => t.2.1) ∘ gadgetVertToTuple := by
    funext g; cases g <;> rfl
  rw [h]; exact ((fst _ _).comp (snd _ _)).comp computableInPolyTime_gvTuple

private theorem computableInPolyTime_gvJ :
    ComputableInPolyTime gvJ encGadgetVert encUnary := by
  have h : gvJ = (fun t : ℕ × (ℕ × (ℕ × ℕ)) => t.2.2.1) ∘ gadgetVertToTuple := by
    funext g; cases g <;> rfl
  rw [h]; exact ((fst _ _).comp ((snd _ _).comp (snd _ _))).comp computableInPolyTime_gvTuple

private theorem computableInPolyTime_gvK :
    ComputableInPolyTime gvK encGadgetVert encUnary := by
  have h : gvK = (fun t : ℕ × (ℕ × (ℕ × ℕ)) => t.2.2.2) ∘ gadgetVertToTuple := by
    funext g; cases g <;> rfl
  rw [h]; exact ((snd _ _).comp ((snd _ _).comp (snd _ _))).comp computableInPolyTime_gvTuple

private theorem computableInPolyTime_gv_u {γ : Type} {encIn : γ ↪ List Bool} {fi fj : γ → ℕ}
    (hi : ComputableInPolyTime fi encIn encUnary)
    (hj : ComputableInPolyTime fj encIn encUnary) :
    ComputableInPolyTime (fun x => GadgetVert.u (fi x) (fj x)) encIn encGadgetVert :=
  ((const 0).prod (hi.prod (hj.prod (const 0)))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_gv_u' {γ : Type} {encIn : γ ↪ List Bool} {fi fj : γ → ℕ}
    (hi : ComputableInPolyTime fi encIn encUnary)
    (hj : ComputableInPolyTime fj encIn encUnary) :
    ComputableInPolyTime (fun x => GadgetVert.u' (fi x) (fj x)) encIn encGadgetVert :=
  ((const 1).prod (hi.prod (hj.prod (const 0)))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_gv_w {γ : Type} {encIn : γ ↪ List Bool} {fi fj fk : γ → ℕ}
    (hi : ComputableInPolyTime fi encIn encUnary)
    (hj : ComputableInPolyTime fj encIn encUnary)
    (hk : ComputableInPolyTime fk encIn encUnary) :
    ComputableInPolyTime (fun x => GadgetVert.w (fi x) (fj x) (fk x)) encIn encGadgetVert :=
  ((const 2).prod (hi.prod (hj.prod hk))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_gadgetVertList :
    ComputableInPolyTime gadgetVertList encUnary (encList encGadgetVert) := by
  change ComputableInPolyTime (fun d => gadgetVertList d) encUnary (encList encGadgetVert)
  simp_rw [gadgetVertList_eq]
  have hp1 : ComputableInPolyTime (fun d : ℕ =>
      (List.range (d - 2)).flatMap fun idx =>
        let i := idx + 2
        ((List.range i).map fun j0 => GadgetVert.u i (j0 + 1)) ++
        ((List.range (i - 2)).map fun j0 => GadgetVert.u' i (j0 + 2)))
      encUnary (encList encGadgetVert) := by
    refine flatMapWithInput (range.comp (unary_sub' id' (const 2))) ?_
    have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 2)
        (encPair encUnary encUnary) encUnary :=
      unary_add' (snd _ _) (const 2)
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ =>
        (List.range (p.2 + 2)).map fun j0 => GadgetVert.u (p.2 + 2) (j0 + 1))
        (encPair encUnary encUnary) (encList encGadgetVert) :=
      mapWithInput (range.comp hi)
        (computableInPolyTime_gv_u (hi.comp (fst _ _)) (unary_add' (snd _ _) (const 1)))
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ =>
        (List.range (p.2 + 2 - 2)).map fun j0 => GadgetVert.u' (p.2 + 2) (j0 + 2))
        (encPair encUnary encUnary) (encList encGadgetVert) :=
      mapWithInput (range.comp (unary_sub' hi (const 2)))
        (computableInPolyTime_gv_u' (hi.comp (fst _ _)) (unary_add' (snd _ _) (const 2)))
    exact (listAppend encGadgetVert).comp (h1.prod h2)
  have hp2 : ComputableInPolyTime (fun d : ℕ =>
      (List.range (d - 2)).map fun j0 => GadgetVert.u d (j0 + 2))
      encUnary (encList encGadgetVert) :=
    mapWithInput (range.comp (unary_sub' id' (const 2)))
      (computableInPolyTime_gv_u (fst _ _) (unary_add' (snd _ _) (const 2)))
  have hp3 : ComputableInPolyTime (fun d : ℕ =>
      (List.range (d - 1)).flatMap fun i0 =>
        (List.range (d - 1)).flatMap fun j0 =>
          (List.range 4).map fun k0 => GadgetVert.w (i0 + 1) (j0 + 1) (k0 + 1))
      encUnary (encList encGadgetVert) := by
    refine flatMapWithInput (range.comp (unary_sub' id' (const 1))) ?_
    refine flatMapWithInput
      (range.comp (unary_sub' (fst encUnary encUnary) (const 1))) ?_
    refine mapWithInput (encA := encUnary) (const (encOut := encList encUnary) (List.range 4)) ?_
    exact computableInPolyTime_gv_w
      (unary_add' ((snd encUnary encUnary).comp ((fst _ _).comp (fst _ _))) (const 1))
      (unary_add' ((snd _ _).comp (fst _ _)) (const 1))
      (unary_add' (snd _ _) (const 1))
  exact (listAppend encGadgetVert).comp (((listAppend encGadgetVert).comp (hp1.prod hp2)).prod hp3)

theorem computableInPolyTime_gadgetRank :
    ComputableInPolyTime (fun p : ℕ × GadgetVert => gadgetRank p.1 p.2)
      (encPair encUnary encGadgetVert) encUnary := by
  have heq : (fun p : ℕ × GadgetVert => gadgetRank p.1 p.2) = fun p =>
      if gvTag p.2 == 0 then gvI p.2 * (2 * p.1) + gvJ p.2
      else if gvTag p.2 == 1 then gvI p.2 * (2 * p.1) + p.1 + gvJ p.2
      else (p.1 + 1) * (2 * p.1) + (gvI p.2 * p.1 + gvJ p.2) * 5 + gvK p.2 := by
    funext ⟨d, g⟩; cases g <;> rfl
  rw [heq]
  have hd : ComputableInPolyTime (fun p : ℕ × GadgetVert => p.1)
      (encPair encUnary encGadgetVert) encUnary := fst _ _
  have htag : ComputableInPolyTime (fun p : ℕ × GadgetVert => gvTag p.2)
      (encPair encUnary encGadgetVert) encUnary := computableInPolyTime_gvTag.comp (snd _ _)
  have hi : ComputableInPolyTime (fun p : ℕ × GadgetVert => gvI p.2)
      (encPair encUnary encGadgetVert) encUnary := computableInPolyTime_gvI.comp (snd _ _)
  have hj : ComputableInPolyTime (fun p : ℕ × GadgetVert => gvJ p.2)
      (encPair encUnary encGadgetVert) encUnary := computableInPolyTime_gvJ.comp (snd _ _)
  have hk : ComputableInPolyTime (fun p : ℕ × GadgetVert => gvK p.2)
      (encPair encUnary encGadgetVert) encUnary := computableInPolyTime_gvK.comp (snd _ _)
  have h2d := unary_mul' (const 2) hd
  have hb0 := unary_add' (unary_mul' hi h2d) hj
  have hb1 := unary_add' (unary_add' (unary_mul' hi h2d) hd) hj
  have hb2 := unary_add'
    (unary_add' (unary_mul' (unary_add' hd (const 1)) h2d)
      (unary_mul' (unary_add' (unary_mul' hi hd) hj) (const 5)))
    hk
  exact (unary_beq htag (const 0)).ite hb0 ((unary_beq htag (const 1)).ite hb1 hb2)

theorem gadgetRank_inj {d : ℕ} (hd : 3 ≤ d) {g₁ g₂ : GadgetVert}
    (h1 : IsGadgetVert d g₁) (h2 : IsGadgetVert d g₂)
    (heq : gadgetRank d g₁ = gadgetRank d g₂) : g₁ = g₂ := by
  have hm1 := (mem_gadgetVertList_iff hd).mpr h1
  have hm2 := (mem_gadgetVertList_iff hd).mpr h2
  have hi1 := List.idxOf_lt_length_of_mem hm1
  have hi2 := List.idxOf_lt_length_of_mem hm2
  have hpw := List.pairwise_iff_getElem.mp (gadgetVertList_pairwise_rank_lt hd)
  by_contra hne
  have hidx_ne : (gadgetVertList d).idxOf g₁ ≠ (gadgetVertList d).idxOf g₂ := fun h => by
    have hget := List.getElem_idxOf hi1
    simp only [h] at hget
    rw [List.getElem_idxOf hi2] at hget
    exact hne hget.symm
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · have := hpw _ _ hi1 hi2 hlt
    rw [List.getElem_idxOf hi1, List.getElem_idxOf hi2] at this; omega
  · have := hpw _ _ hi2 hi1 hgt
    rw [List.getElem_idxOf hi1, List.getElem_idxOf hi2] at this; omega

theorem gadgetRank_lt {d : ℕ} (hd : 3 ≤ d) {g : GadgetVert} (hg : IsGadgetVert d g) :
    gadgetRank d g < 8 * (d + 1) * (d + 1) := by
  cases g with
  | u i j =>
    simp only [isGadgetVert_u] at hg
    simp only [gadgetRank_u]
    rcases hg with ⟨_, h2, _, h4⟩ | ⟨rfl, _, h2⟩
    · have hi : i ≤ d := by omega
      have hj : j ≤ d := by omega
      nlinarith
    · have hj : j ≤ i := by omega
      nlinarith
  | u' i j =>
    simp only [isGadgetVert_u'] at hg
    simp only [gadgetRank_u']
    have hi : i ≤ d := by omega
    have hj : j ≤ d := by omega
    nlinarith
  | w i j k =>
    simp only [isGadgetVert_w] at hg
    simp only [gadgetRank_w]
    have hi : i ≤ d := by omega
    have hj : j ≤ d := by omega
    have hk : k ≤ 4 := by omega
    nlinarith

theorem length_gadgetVertList_le (d : ℕ) :
    (gadgetVertList d).length ≤ 8 * (d + 1) * (d + 1) := by
  rw [gadgetVertList_eq]
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_range]
  have hd2 : d - 2 ≤ d := Nat.sub_le d 2
  have hd1 : d - 1 ≤ d := Nat.sub_le d 1
  have hsum1 : (List.map (fun idx => (idx + 2) + (idx + 2 - 2)) (List.range (d - 2))).sum ≤
      2 * (d + 1) * (d + 1) := by
    have hle := List.sum_le_length_nsmul (List.map (fun idx => (idx + 2) + (idx + 2 - 2))
      (List.range (d - 2))) (2 * (d + 1)) (fun x hx => by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at hidx; omega)
    simp only [List.length_map, List.length_range, smul_eq_mul] at hle
    nlinarith
  have hsum3 : (List.map (fun _ => (List.map (fun _ => 4) (List.range (d - 1))).sum)
      (List.range (d - 1))).sum ≤ 4 * (d + 1) * (d + 1) := by
    have hinner : (List.map (fun _ => 4) (List.range (d - 1))).sum = (d - 1) * 4 := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    simp only [hinner]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    nlinarith
  nlinarith

/-- Allocate a binary vertex ID `base + gadgetRank d g` for a gadget vertex `g`. -/
@[expose] def allocGadgetVert (base d : ℕ) (g : GadgetVert) : ℕ :=
  base + gadgetRank d g

/-- Allocated vertex ID for a gadget vertex equals `base + gadgetRank d g`. -/
theorem allocGadgetVert_eq_add (base d : ℕ) (g : GadgetVert) :
    allocGadgetVert base d g = base + gadgetRank d g :=
  rfl

theorem computableInPolyTime_allocGadgetVert {γ : Type} {encIn : γ ↪ List Bool}
    {fbase : γ → ℕ} {fd : γ → ℕ} {fg : γ → GadgetVert}
    (hbase : ComputableInPolyTime fbase encIn encNat)
    (hd : ComputableInPolyTime fd encIn encUnary)
    (hg : ComputableInPolyTime fg encIn encGadgetVert) :
    ComputableInPolyTime (fun x => allocGadgetVert (fbase x) (fd x) (fg x)) encIn encNat := by
  unfold allocGadgetVert
  exact binary_add' hbase (unary_to_binary.comp (computableInPolyTime_gadgetRank.comp (hd.prod hg)))

/-- Executable outgoing target list for a gadget vertex `g` (matching `stretchSucc`). -/
def stretchOutVerts (base : ℕ) (children : List ℕ) : GadgetVert → List ℕ
  | .u i j =>
    let d := children.length
    if decide (i < d - 1) then
      if j == 1 then [allocGadgetVert base d (.u (i + 1) 1), allocGadgetVert base d (.u (i + 1) 2)]
      else if j == i then
        [allocGadgetVert base d (.u (i + 1) i), allocGadgetVert base d (.u (i + 1) (i + 1))]
      else [allocGadgetVert base d (.u' i j)]
    else if i == d - 1 then
      if j == 1 then [allocGadgetVert base d (.w 1 1 1), allocGadgetVert base d (.u d 2)]
      else if j == d - 1 then
        [allocGadgetVert base d (.u d (d - 1)), allocGadgetVert base d (.w 1 (d - 1) 2)]
      else [allocGadgetVert base d (.u' i j)]
    else if i == d then [allocGadgetVert base d (.w 1 (j - 1) 2)]
    else []
  | .u' i j =>
    let d := children.length
    [allocGadgetVert base d (.u (i + 1) j), allocGadgetVert base d (.u (i + 1) (j + 1))]
  | .w i j k =>
    let d := children.length
    if k == 1 || k == 2 then
      [allocGadgetVert base d (.w i j 3), allocGadgetVert base d (.w i j 4)]
    else if k == 3 then
      if decide (i < d - 1) then
        if j == 1 then [allocGadgetVert base d (.w (i + 1) 1 1)]
        else [allocGadgetVert base d (.w (i + 1) (j - 1) 2)]
      else if decide (j - 1 < d) then [children.getD (j - 1) 0]
      else []
    else if k == 4 then
      if decide (j < d - 1) then [allocGadgetVert base d (.w i (j + 1) 1)]
      else if decide (i < d - 1) then [allocGadgetVert base d (.w (i + 1) (d - 1) 2)]
      else [children.getD (d - 1) 0]
    else []

private theorem stretchOutVerts_length_le (base : ℕ) (children : List ℕ) (g : GadgetVert) :
    (stretchOutVerts base children g).length ≤ 2 := by
  cases g <;> simp only [stretchOutVerts] <;> repeat (first | split_ifs | simp)

private theorem stretchOutVerts_eq_map (base : ℕ) (children : List ℕ) (hd : 3 ≤ children.length)
    (g : GadgetVert) :
    stretchOutVerts base children g =
      (stretchSucc children.length hd (.inr g)).map
        (mapTgt (allocGadgetVert base children.length) fun m : Fin children.length =>
          children.get m) := by
  cases g with
  | u i j =>
    simp only [stretchOutVerts, stretchSucc_u, decide_eq_true_eq, beq_iff_eq]
    by_cases h1 : i < children.length - 1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j = 1
      · simp only [h2, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j = i
        · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
        · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i = children.length - 1
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j = 1
        · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : j = children.length - 1
          · simp only [h4, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
          · simp only [h4, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : i = children.length
        · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
        · simp only [h3, ↓reduceIte, List.map_nil]
  | u' i j =>
    simp [stretchOutVerts, stretchSucc_u', mapTgt_inl]
  | w i j k =>
    simp only [stretchOutVerts, stretchSucc_w, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    by_cases h12 : k = 1 ∨ k = 2
    · simp only [h12, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
    · simp only [h12, ↓reduceIte]
      by_cases hk3 : k = 3
      · simp only [hk3, ↓reduceIte]
        by_cases hi : i < children.length - 1
        · by_cases hj1 : j = 1
          · simp only [hi, hj1, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
          · simp only [hi, hj1, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
        · simp only [hi, ↓reduceIte]
          by_cases hjl : j - 1 < children.length
          · simp only [hjl, ↓reduceIte, ↓reduceDIte, List.map_cons, List.map_nil, mapTgt_inr,
              List.getD_eq_getElem _ _ hjl, List.get_eq_getElem]
          · simp only [hjl, ↓reduceIte, ↓reduceDIte, List.map_nil]
      · simp only [hk3, ↓reduceIte]
        by_cases hk4 : k = 4
        · simp only [hk4, ↓reduceIte]
          by_cases hj : j < children.length - 1
          · simp only [hj, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
          · by_cases hi : i < children.length - 1
            · simp only [hj, hi, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inl]
            · have hlt : children.length - 1 < children.length := by omega
              simp only [hj, hi, ↓reduceIte, List.map_cons, List.map_nil, mapTgt_inr,
                List.getD_eq_getElem _ _ hlt, List.get_eq_getElem]
        · simp only [hk4, ↓reduceIte, List.map_nil]

private theorem computableInPolyTime_stretchOutVerts :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × GadgetVert => stretchOutVerts p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList encNat)) encGadgetVert) (encList encNat) := by
  have heq : (fun p : (ℕ × List ℕ) × GadgetVert => stretchOutVerts p.1.1 p.1.2 p.2) = fun p =>
      let base := p.1.1
      let children := p.1.2
      let d := children.length
      let tag := gvTag p.2
      let i := gvI p.2
      let j := gvJ p.2
      let k := gvK p.2
      if tag == 0 then
        if decide (i < d - 1) then
          if j == 1 then
            [allocGadgetVert base d (.u (i + 1) 1), allocGadgetVert base d (.u (i + 1) 2)]
          else if j == i then
            [allocGadgetVert base d (.u (i + 1) i), allocGadgetVert base d (.u (i + 1) (i + 1))]
          else [allocGadgetVert base d (.u' i j)]
        else if i == d - 1 then
          if j == 1 then [allocGadgetVert base d (.w 1 1 1), allocGadgetVert base d (.u d 2)]
          else if j == d - 1 then
            [allocGadgetVert base d (.u d (d - 1)), allocGadgetVert base d (.w 1 (d - 1) 2)]
          else [allocGadgetVert base d (.u' i j)]
        else if i == d then [allocGadgetVert base d (.w 1 (j - 1) 2)]
        else []
      else if tag == 1 then
        [allocGadgetVert base d (.u (i + 1) j), allocGadgetVert base d (.u (i + 1) (j + 1))]
      else
        if k == 1 || k == 2 then
          [allocGadgetVert base d (.w i j 3), allocGadgetVert base d (.w i j 4)]
        else if k == 3 then
          if decide (i < d - 1) then
            if j == 1 then [allocGadgetVert base d (.w (i + 1) 1 1)]
            else [allocGadgetVert base d (.w (i + 1) (j - 1) 2)]
          else if decide (j - 1 < d) then [children.getD (j - 1) 0]
          else []
        else if k == 4 then
          if decide (j < d - 1) then [allocGadgetVert base d (.w i (j + 1) 1)]
          else if decide (i < d - 1) then [allocGadgetVert base d (.w (i + 1) (d - 1) 2)]
          else [children.getD (d - 1) 0]
        else [] := by
    funext ⟨⟨base, children⟩, g⟩; cases g <;> rfl
  rw [heq]
  let encP := encPair (encPair encNat (encList encNat)) encGadgetVert
  have hbase : ComputableInPolyTime (fun p : (ℕ × List ℕ) × GadgetVert => p.1.1) encP encNat :=
    (fst _ _).comp (fst _ _)
  have hch : ComputableInPolyTime (fun p : (ℕ × List ℕ) × GadgetVert => p.1.2)
      encP (encList encNat) := (snd _ _).comp (fst _ _)
  have hd : ComputableInPolyTime (fun p : (ℕ × List ℕ) × GadgetVert => p.1.2.length)
      encP encUnary := (length_list encNat).comp hch
  have htag : ComputableInPolyTime (fun p : (ℕ × List ℕ) × GadgetVert => gvTag p.2)
      encP encUnary := computableInPolyTime_gvTag.comp (snd _ _)
  have hi : ComputableInPolyTime (fun p : (ℕ × List ℕ) × GadgetVert => gvI p.2)
      encP encUnary := computableInPolyTime_gvI.comp (snd _ _)
  have hj : ComputableInPolyTime (fun p : (ℕ × List ℕ) × GadgetVert => gvJ p.2)
      encP encUnary := computableInPolyTime_gvJ.comp (snd _ _)
  have hk : ComputableInPolyTime (fun p : (ℕ × List ℕ) × GadgetVert => gvK p.2)
      encP encUnary := computableInPolyTime_gvK.comp (snd _ _)
  have mk1 {f : (ℕ × List ℕ) × GadgetVert → ℕ}
      (hf : ComputableInPolyTime f encP encNat) :
      ComputableInPolyTime (fun p => [f p]) encP (encList encNat) := by
    simpa only [Function.comp_def] using (cons encNat).comp (hf.prod (const []))
  have mk2 {f g : (ℕ × List ℕ) × GadgetVert → ℕ}
      (hf : ComputableInPolyTime f encP encNat)
      (hg : ComputableInPolyTime g encP encNat) :
      ComputableInPolyTime (fun p => [f p, g p]) encP (encList encNat) := by
    simpa only [Function.comp_def] using (cons encNat).comp (hf.prod (mk1 hg))
  have mkA {fg : (ℕ × List ℕ) × GadgetVert → GadgetVert}
      (hfg : ComputableInPolyTime fg encP encGadgetVert) :=
    computableInPolyTime_allocGadgetVert hbase hd hfg
  have hd1 := unary_sub' hd (const 1)
  have hi1 := unary_add' hi (const 1)
  have hj1 := unary_add' hj (const 1)
  have hjm1 := unary_sub' hj (const 1)
  have h0_lt := (unary_beq hj (const 1)).ite
    (mk2 (mkA (computableInPolyTime_gv_u hi1 (const 1)))
         (mkA (computableInPolyTime_gv_u hi1 (const 2))))
    ((unary_beq hj hi).ite
      (mk2 (mkA (computableInPolyTime_gv_u hi1 hi))
           (mkA (computableInPolyTime_gv_u hi1 hi1)))
      (mk1 (mkA (computableInPolyTime_gv_u' hi hj))))
  have h0_eq := (unary_beq hj (const 1)).ite
    (mk2 (mkA (computableInPolyTime_gv_w (const 1) (const 1) (const 1)))
         (mkA (computableInPolyTime_gv_u hd (const 2))))
    ((unary_beq hj hd1).ite
      (mk2 (mkA (computableInPolyTime_gv_u hd hd1))
           (mkA (computableInPolyTime_gv_w (const 1) hd1 (const 2))))
      (mk1 (mkA (computableInPolyTime_gv_u' hi hj))))
  have h0 := (unary_lt' hi hd1).ite h0_lt
    ((unary_beq hi hd1).ite h0_eq
      ((unary_beq hi hd).ite
        (mk1 (mkA (computableInPolyTime_gv_w (const 1) hjm1 (const 2))))
        (const [])))
  have h1 := mk2 (mkA (computableInPolyTime_gv_u hi1 hj))
    (mkA (computableInPolyTime_gv_u hi1 hj1))
  have hw3 := (unary_lt' hi hd1).ite
    ((unary_beq hj (const 1)).ite
      (mk1 (mkA (computableInPolyTime_gv_w hi1 (const 1) (const 1))))
      (mk1 (mkA (computableInPolyTime_gv_w hi1 hjm1 (const 2)))))
    ((unary_lt' hjm1 hd).ite (mk1 (listGetDWithInput hch hjm1 0)) (const []))
  have hw4 := (unary_lt' hj hd1).ite
    (mk1 (mkA (computableInPolyTime_gv_w hi hj1 (const 1))))
    ((unary_lt' hi hd1).ite
      (mk1 (mkA (computableInPolyTime_gv_w hi1 hd1 (const 2))))
      (mk1 (listGetDWithInput hch hd1 0)))
  have h2 := (bool_or.comp ((unary_beq hk (const 1)).prod (unary_beq hk (const 2)))).ite
    (mk2 (mkA (computableInPolyTime_gv_w hi hj (const 3)))
         (mkA (computableInPolyTime_gv_w hi hj (const 4))))
    ((unary_beq hk (const 3)).ite hw3 ((unary_beq hk (const 4)).ite hw4 (const [])))
  exact (unary_beq htag (const 0)).ite h0 ((unary_beq htag (const 1)).ite h1 h2)

/-- Executable list of all stretch gadget arcs for vertex `v` with children list `children`. -/
def stretchGadgetArcsList (v base : ℕ) (children : List ℕ) : List (ℕ × ℕ) :=
  let d := children.length
  (v, allocGadgetVert base d (.u 2 1)) ::
  (v, allocGadgetVert base d (.u 2 2)) ::
  (gadgetVertList d).flatMap fun g =>
    (stretchOutVerts base children g).map fun y => (allocGadgetVert base d g, y)

theorem stretchGadgetArcsList_length_le (v base : ℕ) (children : List ℕ) :
    (stretchGadgetArcsList v base children).length ≤ 16 * (children.length + 1) ^ 2 + 2 := by
  unfold stretchGadgetArcsList; dsimp only
  simp only [List.length_cons, List.length_flatMap, List.length_map]
  have hsum : (List.map (fun g => (stretchOutVerts base children g).length)
      (gadgetVertList children.length)).sum ≤ 2 * (gadgetVertList children.length).length := by
    have hle := List.sum_le_length_nsmul
      (List.map (fun g => (stretchOutVerts base children g).length)
        (gadgetVertList children.length)) 2 (fun x hx => by
          obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
          exact stretchOutVerts_length_le base children g)
    simp only [List.length_map, smul_eq_mul] at hle; omega
  have hg := length_gadgetVertList_le children.length
  nlinarith

theorem stretchGadgetArcsList_toFinset (v base : ℕ) (children : List ℕ)
    (hd : 3 ≤ children.length) :
    (stretchGadgetArcsList v base children).toFinset =
      stretchGadgetArcs v hd (fun m : Fin children.length => children.get m)
        (allocGadgetVert base children.length) := by
  ext e
  rw [List.mem_toFinset, mem_stretchGadgetArcs_iff hd]
  unfold stretchGadgetArcsList; dsimp only
  simp only [List.mem_cons, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (rfl | rfl | ⟨g, hg, y, hy, rfl⟩)
    · exact ⟨.inl (), .inl (.u 2 1), trivial, by simp [stretchSucc_root], rfl⟩
    · exact ⟨.inl (), .inl (.u 2 2), trivial, by simp [stretchSucc_root], rfl⟩
    · rw [stretchOutVerts_eq_map base children hd g, List.mem_map] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨.inr g, y', (mem_gadgetVertList_iff hd).mp hg, hy', rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    rcases x with ⟨⟩ | g
    · simp only [stretchSucc_root, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · right; right
      refine ⟨g, (mem_gadgetVertList_iff hd).mpr hx,
        mapTgt (allocGadgetVert base children.length) (fun m => children.get m) y, ?_, rfl⟩
      rw [stretchOutVerts_eq_map base children hd g]
      exact List.mem_map.mpr ⟨y, hy, rfl⟩

theorem computableInPolyTime_stretchGadgetArcsList :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => stretchGadgetArcsList p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) (encList encNat)) (encList (encPair encNat encNat)) := by
  unfold stretchGadgetArcsList
  let encP := encPair (encPair encNat encNat) (encList encNat)
  let encQ := encPair encP encGadgetVert
  let encArc := encPair encNat encNat
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.1) encP encNat :=
    (fst _ _).comp (fst _ _)
  have hbase : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.2) encP encNat :=
    (snd _ _).comp (fst _ _)
  have hch : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2) encP (encList encNat) :=
    snd _ _
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.length) encP encUnary :=
    (length_list encNat).comp hch
  have hu21 := computableInPolyTime_allocGadgetVert hbase hd
    (computableInPolyTime_gv_u (const 2) (const 1))
  have hu22 := computableInPolyTime_allocGadgetVert hbase hd
    (computableInPolyTime_gv_u (const 2) (const 2))
  have hfm : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ =>
      (gadgetVertList p.2.length).flatMap fun g =>
        (stretchOutVerts p.1.2 p.2 g).map fun y =>
          (allocGadgetVert p.1.2 p.2.length g, y))
      encP (encList encArc) := by
    refine flatMapWithInput (computableInPolyTime_gadgetVertList.comp hd) ?_
    have houts : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × GadgetVert =>
        stretchOutVerts q.1.1.2 q.1.2 q.2) encQ (encList encNat) := by
      have harg : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × GadgetVert =>
          ((q.1.1.2, q.1.2), q.2)) encQ
          (encPair (encPair encNat (encList encNat)) encGadgetVert) :=
        ((hbase.comp (fst _ _)).prod (hch.comp (fst _ _))).prod (snd _ _)
      simpa only [Function.comp_def] using computableInPolyTime_stretchOutVerts.comp harg
    have hsrc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × GadgetVert =>
        allocGadgetVert q.1.1.2 q.1.2.length q.2) encQ encNat :=
      computableInPolyTime_allocGadgetVert (hbase.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _)
    exact mapWithInput houts ((hsrc.comp (fst _ _)).prod (snd _ _))
  simpa only [Function.comp_def] using
    (cons encArc).comp ((hv.prod hu21).prod ((cons encArc).comp ((hv.prod hu22).prod hfm)))

end Papers.arxiv_2511_20771
