module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarDiskGadget

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Fan-Out Reduction and Bilinear Circuit Properties

This module formalizes `Lemma fan-in` (`prelims.tex:74-81`) and the two foundational bilinear
circuit claims of Section 3 (`planar-circuit.tex:58-75`):

## Main results

* `fan_in_out_two_of_isFanInTwo`: `Lemma fan-in` (`prelims.tex:74-81`) — every fan-in-2 planar
  circuit of size `s` can be transformed into a fan-in-2, fan-out-2 planar circuit of size
  `≤ 3 * s ≤ 7 * s` preserving `IsReadOnce` and all computed polynomials (`Computes` /
  `ComputesTuple`).
* `bilinear_mul_gate_rank_le_one`: `Claim` (`planar-circuit.tex:58-66`) — every product gate in a
  bilinear circuit computes a bilinear form of matrix rank `≤ 1`.
* `bilinearPart_gatePoly_eq_sum_mul`: `Claim claim:lincomb` (`planar-circuit.tex:69-75`) — in any
  bilinear circuit, the bilinear part of every gate polynomial (and hence any bilinear form
  computed by the circuit) is an `F`-linear combination of the product gates.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
open MvPolynomial Finset

/-! ### 1. Lemma `fan-in` (`prelims.tex:74-81`): Planar Fan-Out Reduction -/

section FanOutReduction

variable {F ι : Type*} [CommSemiring F]

/-- Pigeonhole on a cyclic permutation orbit: if `O` is a subset of darts at a single vertex with
`|O| ≥ 3` and the complement at that vertex has size `≤ 2`, then some dart `a ∈ O` has
`r.rotate a ∈ O` and `r.rotate (r.rotate a) ≠ a`. -/
private lemma exists_consecutive_out_darts {G : Graph} (r : RotationSystem G)
    (v : ℕ) (O : Finset (Dart G))
    (hOv : ∀ d ∈ O, d.vertex = v)
    (hO_ge : 3 ≤ O.card)
    (hComp_le : ((Finset.univ.filter fun d : Dart G => d.vertex = v) \ O).card ≤ 2) :
    ∃ a ∈ O, r.rotate a ∈ O ∧ r.rotate (r.rotate a) ≠ a := by
  classical
  let V : Finset (Dart G) := Finset.univ.filter fun d : Dart G => d.vertex = v
  have hex : ∃ a ∈ O, r.rotate a ∈ O := by
    by_contra hnone
    push Not at hnone
    have himg : O.image r.rotate ⊆ V \ O := by
      intro x hx
      obtain ⟨a, haO, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_sdiff.mpr ⟨?_, hnone a haO⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (r.vertex_rotate a).trans (hOv a haO)⟩
    have hcard : O.card ≤ (V \ O).card := by
      rw [← Finset.card_image_of_injective O r.rotate.injective]
      exact Finset.card_le_card himg
    change (V \ O).card ≤ 2 at hComp_le
    omega
  obtain ⟨a, haO, hraO⟩ := hex
  refine ⟨a, haO, hraO, ?_⟩
  intro h2
  have hsub2 : O ⊆ {a, r.rotate a} := by
    intro d hd
    have hsc : r.rotate.SameCycle a d :=
      (r.sameCycle_iff a d).mpr ((hOv a haO).trans (hOv d hd).symm)
    obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
    have hpow : ∀ m : ℕ, (r.rotate ^ m) a = a ∨ (r.rotate ^ m) a = r.rotate a := by
      intro m
      induction m with
      | zero => left; rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h
        · right; rw [h]
        · left; rw [h, h2]
    rcases hpow k with h | h <;> simp [h]
  have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
  omega

/-- Single planar fan-out split step: given a fan-in-2 planar circuit `Φ` and a gate `u` with
`out_deg(u) ≥ 3`, split off two cyclically adjacent outgoing wires of `u` into a new copy gate
immediately after `u` in topological order, decreasing `∑ x, ((outEdges x).card - 2)` by `1` while
preserving `IsFanInTwo`, `IsPlanar`, `IsReadOnce`, and all gate polynomials. -/
private lemma split_fanout_step (Φ : ArithCircuit F ι) (hfi : Φ.IsFanInTwo) (hP : Φ.IsPlanar)
    (u : Fin Φ.size) (hu : 3 ≤ (Φ.outEdges u).card) :
    ∃ (Ψ : ArithCircuit F ι) (emb : Fin Φ.size ↪ Fin Ψ.size),
      Ψ.size = Φ.size + 1 ∧
      Ψ.IsFanInTwo ∧
      Ψ.IsPlanar ∧
      (Φ.IsReadOnce → Ψ.IsReadOnce) ∧
      (∀ v : Fin Φ.size, Ψ.gatePoly (emb v) = Φ.gatePoly v) ∧
      (∑ x : Fin Ψ.size, ((Ψ.outEdges x).card - 2)) + 1 =
        ∑ x : Fin Φ.size, ((Φ.outEdges x).card - 2) := by
  classical
  let G := Φ.underlyingGraph
  let LG := toListedGraph G
  obtain ⟨r, hr⟩ := (isPlanarGraph_iff_exists_rotationSystem G).mp (Φ.isPlanar_iff.mp hP)
  have hdart_lt : ∀ d : Dart LG, d.vertex < Φ.size := fun d =>
    (mem_toListedGraph_vertices G d.vertex).mp (vertex_mem (toListedGraph_endpoints_declared G) d)
  let other (d : Dart LG) : Fin Φ.size := ⟨d.reverse.vertex, hdart_lt d.reverse⟩
  have hdart_adj : ∀ d : Dart LG, G.Adj ⟨d.vertex, hdart_lt d⟩ (other d) := by
    rintro ⟨e, side⟩
    have hmem : LG.edges[e.val] ∈ LG.edges := List.getElem_mem e.isLt
    obtain ⟨h1, h2, _, hadj⟩ := (mem_toListedGraph_edges G _).mp hmem
    cases side
    · have hf : Dart.vertex (G := LG) (e, false) = LG.edges[e.val].1 := dart_vertex_false e
      have ht : Dart.vertex (G := LG) (e, true) = LG.edges[e.val].2 := dart_vertex_true e
      change G.Adj ⟨Dart.vertex (G := LG) (e, false), _⟩ ⟨Dart.vertex (G := LG) (e, true), _⟩
      convert hadj using 1 <;> exact Fin.ext (by assumption)
    · have hf : Dart.vertex (G := LG) (e, false) = LG.edges[e.val].1 := dart_vertex_false e
      have ht : Dart.vertex (G := LG) (e, true) = LG.edges[e.val].2 := dart_vertex_true e
      change G.Adj ⟨Dart.vertex (G := LG) (e, true), _⟩ ⟨Dart.vertex (G := LG) (e, false), _⟩
      convert hadj.symm using 1 <;> exact Fin.ext (by assumption)
  have hdart_inj : ∀ d₁ d₂ : Dart LG, d₁.vertex = d₂.vertex →
      other d₁ = other d₂ → d₁ = d₂ := by
    intro d₁ d₂ hv ho
    have hrev_eq : d₁.reverse.vertex = d₂.reverse.vertex := congrArg Fin.val ho
    rcases d₁ with ⟨e₁, s₁⟩; rcases d₂ with ⟨e₂, s₂⟩
    have hm1 := (mem_toListedGraph_edges G _).mp (List.getElem_mem e₁.isLt)
    have hm2 := (mem_toListedGraph_edges G _).mp (List.getElem_mem e₂.isLt)
    have hf1 : Dart.vertex (G := LG) (e₁, false) = LG.edges[e₁.val].1 := dart_vertex_false e₁
    have ht1 : Dart.vertex (G := LG) (e₁, true) = LG.edges[e₁.val].2 := dart_vertex_true e₁
    have hf2 : Dart.vertex (G := LG) (e₂, false) = LG.edges[e₂.val].1 := dart_vertex_false e₂
    have ht2 : Dart.vertex (G := LG) (e₂, true) = LG.edges[e₂.val].2 := dart_vertex_true e₂
    have hnod := toListedGraph_edges_nodup G
    cases s₁ <;> cases s₂
    · have hpair : LG.edges[e₁.val] = LG.edges[e₂.val] :=
        Prod.ext (hf1.symm.trans (hv.trans hf2)) (ht1.symm.trans (hrev_eq.trans ht2))
      exact Prod.ext (Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hpair)) rfl
    · exfalso
      change Dart.vertex (G := LG) (e₁, true) = Dart.vertex (G := LG) (e₂, false) at hrev_eq
      rw [hf1, ht2] at hv; rw [ht1, hf2] at hrev_eq
      rcases hm1 with ⟨_, _, hlt1, _⟩; rcases hm2 with ⟨_, _, hlt2, _⟩
      omega
    · exfalso
      change Dart.vertex (G := LG) (e₁, false) = Dart.vertex (G := LG) (e₂, true) at hrev_eq
      rw [ht1, hf2] at hv; rw [hf1, ht2] at hrev_eq
      rcases hm1 with ⟨_, _, hlt1, _⟩; rcases hm2 with ⟨_, _, hlt2, _⟩
      omega
    · have hpair : LG.edges[e₁.val] = LG.edges[e₂.val] :=
        Prod.ext (hf1.symm.trans (hrev_eq.trans hf2)) (ht1.symm.trans (hv.trans ht2))
      exact Prod.ext (Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hpair)) rfl
  have hex_dart_any : ∀ p q : Fin Φ.size, G.Adj p q →
      ∃ d : Dart LG, d.vertex = p.val ∧ other d = q := by
    intro p q hpq
    have hne : p ≠ q := G.ne_of_adj hpq
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
        ((mem_toListedGraph_edges G (p.val, q.val)).mpr ⟨p.isLt, q.isLt, hlt, hpq⟩)
      refine ⟨(⟨k, hk⟩, false), ?_, Fin.ext ?_⟩
      · rw [dart_vertex_false, hget]
      · change Dart.vertex (G := LG) (⟨k, hk⟩, true) = q.val
        rw [dart_vertex_true, hget]
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
        ((mem_toListedGraph_edges G (q.val, p.val)).mpr ⟨q.isLt, p.isLt, hgt, hpq.symm⟩)
      refine ⟨(⟨k, hk⟩, true), ?_, Fin.ext ?_⟩
      · rw [dart_vertex_true, hget]
      · change Dart.vertex (G := LG) (⟨k, hk⟩, false) = q.val
        rw [dart_vertex_false, hget]
  let V_u : Finset (Dart LG) := Finset.univ.filter fun d : Dart LG => d.vertex = u.val
  let O_u : Finset (Dart LG) := V_u.filter fun d : Dart LG => u ∈ Φ.inEdges (other d)
  have hO_card : O_u.card = (Φ.outEdges u).card := by
    refine Finset.card_bij (fun d _ => other d) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ h => ?_)
      (fun x hx => ?_)
    · exact (ArithCircuit.mem_outEdges_iff Φ).mpr (Finset.mem_filter.mp hd).2
    · exact hdart_inj d₁ d₂
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2.symm) h
    · have hux : u ∈ Φ.inEdges x := (ArithCircuit.mem_outEdges_iff Φ).mp hx
      obtain ⟨d, hdv, hdo⟩ := hex_dart_any u x ((Φ.underlyingGraph_adj_iff).mpr (Or.inl hux))
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩,
        hdo.symm ▸ hux⟩, hdo⟩
  have hComp_le : (V_u \ O_u).card ≤ 2 := by
    have hcard_in : (V_u \ O_u).card ≤ (Φ.inEdges u).card := by
      refine Finset.card_le_card_of_injOn other (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ h => ?_)
      · have hdV : d.vertex = u.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
        have hnotO : u ∉ Φ.inEdges (other d) := fun hmem =>
          (Finset.mem_sdiff.mp hd).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hd).1, hmem⟩)
        have hadj := hdart_adj d
        have heq : (⟨d.vertex, hdart_lt d⟩ : Fin Φ.size) = u := Fin.ext hdV
        rw [heq] at hadj
        rcases (Φ.underlyingGraph_adj_iff).mp hadj with h1 | h2
        · exact absurd h1 hnotO
        · exact h2
      · exact hdart_inj d₁ d₂
          ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hd₁).1).2.trans
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd₂).1).2.symm) h
    exact hcard_in.trans (Φ.isFanInTwo_iff.mp hfi u)
  obtain ⟨a, haO, hraO, hproper⟩ := exists_consecutive_out_darts r u.val O_u
    (fun d hd => (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2)
    (by omega) hComp_le
  let b : Dart LG := r.rotate a
  have ha_v : a.vertex = u.val := (Finset.mem_filter.mp (Finset.mem_filter.mp haO).1).2
  have hb_v : b.vertex = u.val := (r.vertex_rotate a).trans ha_v
  have hab_v : a.vertex = b.vertex := ha_v.trans hb_v.symm
  have ha_ne_b : a ≠ b := fun h => by
    dsimp only [b] at h
    exact hproper (by rw [← h, ← h])
  let v₁ : Fin Φ.size := other a
  let v₂ : Fin Φ.size := other b
  have hv₁_out : u ∈ Φ.inEdges v₁ := (Finset.mem_filter.mp haO).2
  have hv₂_out : u ∈ Φ.inEdges v₂ := (Finset.mem_filter.mp hraO).2
  have hv₁_ne_v₂ : v₁ ≠ v₂ := fun h => ha_ne_b (hdart_inj a b hab_v h)
  have hu_lt_v₁ : u < v₁ := Φ.acyclic v₁ u hv₁_out
  have hu_lt_v₂ : u < v₂ := Φ.acyclic v₂ u hv₂_out
  have hdist_b : r.rotationDistance a b = 1 := by
    have hle1 : r.rotationDistance a b ≤ 1 :=
      r.rotationDistance_le (n := 1) hab_v (by rw [pow_one])
    have hne0 : r.rotationDistance a b ≠ 0 := by
      intro h0
      have hp := r.pow_rotationDistance a b hab_v
      rw [h0, pow_zero] at hp
      exact ha_ne_b hp
    omega
  have hsel_iff : ∀ d : Dart LG,
      (d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a b) ↔
        (d = a ∨ d = b) := by
    intro d
    rw [hdist_b]
    constructor
    · rintro ⟨hdv, hle⟩
      have hpow := r.pow_rotationDistance a d hdv.symm
      rcases (by omega : r.rotationDistance a d = 0 ∨ r.rotationDistance a d = 1) with h0 | h1
      · left; rw [← hpow, h0]; rfl
      · right; rw [← hpow, h1]; rfl
    · rintro (rfl | rfl)
      · exact ⟨rfl, Nat.le_trans (r.rotationDistance_le rfl (by simp)) (Nat.zero_le _)⟩
      · exact ⟨hab_v.symm, by rw [hdist_b]⟩
  -- Build the new circuit `Ψ` inserting fresh copy gate `w := u.succ` right after `u`.
  let w : Fin (Φ.size + 1) := u.succ
  let emb : Fin Φ.size ↪ Fin (Φ.size + 1) := Fin.succAboveEmb w
  have hemb_lt_w : ∀ x : Fin Φ.size, x ≤ u → emb x < w := by
    intro x hx
    rw [show emb x = x.castSucc from Fin.succAbove_of_castSucc_lt w x
      (Fin.lt_def.mpr (by dsimp [w]; omega))]
    exact Fin.lt_def.mpr (by dsimp [w]; omega)
  have hemb_gt_w : ∀ x : Fin Φ.size, u < x → w < emb x := by
    intro x hx
    rw [show emb x = x.succ from Fin.succAbove_of_le_castSucc w x
      (Fin.le_def.mpr (by dsimp [w]; omega))]
    exact Fin.lt_def.mpr (by dsimp [w]; omega)
  have hemb_strict : ∀ x y : Fin Φ.size, x < y → emb x < emb y :=
    fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h
  let unemb (z : Fin (Φ.size + 1)) (hz : z ≠ w) : Fin Φ.size :=
    if hlt : z.val < w.val then ⟨z.val, by dsimp [w] at hlt; omega⟩
    else ⟨z.val - 1, by dsimp [w] at hlt; have := Fin.val_ne_of_ne hz; omega⟩
  have hemb_unemb : ∀ (z : Fin (Φ.size + 1)) (hz : z ≠ w), emb (unemb z hz) = z := by
    intro z hz
    change w.succAbove (if hlt : z.val < w.val then ⟨z.val, by dsimp [w] at hlt; omega⟩
      else ⟨z.val - 1, by dsimp [w] at hlt; have := Fin.val_ne_of_ne hz; omega⟩) = z
    by_cases hlt : z.val < w.val
    · rw [dite_eq_left hlt, Fin.succAbove_of_castSucc_lt w ⟨z.val, by dsimp [w] at hlt; omega⟩
        (Fin.lt_def.mpr (by simpa using hlt))]
      exact Fin.ext rfl
    · rw [dite_eq_right hlt]
      have hgt : w.val < z.val := by have := Fin.val_ne_of_ne hz; omega
      rw [Fin.succAbove_of_le_castSucc w ⟨z.val - 1, by dsimp [w] at hlt; omega⟩
        (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))]
      exact Fin.ext (by simp only [Fin.val_succ]; omega)
  have hunemb_emb : ∀ (x : Fin Φ.size), unemb (emb x) (Fin.succAbove_ne w x) = x := fun x =>
    emb.injective (hemb_unemb (emb x) (Fin.succAbove_ne w x))
  let newIn (z : Fin (Φ.size + 1)) : Finset (Fin (Φ.size + 1)) :=
    if hz : z = w then {emb u}
    else
      let x := unemb z hz
      if x = v₁ ∨ x = v₂ then insert w (((Φ.inEdges x).erase u).image emb)
      else (Φ.inEdges x).image emb
  let newWeight (a' z : Fin (Φ.size + 1)) : F :=
    if hz : z = w then 1
    else
      let x := unemb z hz
      if (x = v₁ ∨ x = v₂) ∧ a' = w then Φ.wireWeight u x
      else if ha' : a' = w then 0
      else Φ.wireWeight (unemb a' ha') x
  let newGate (z : Fin (Φ.size + 1)) : GateLabel F ι :=
    if hz : z = w then .add else Φ.gate (unemb z hz)
  have hnewIn_acyclic : ∀ z a', a' ∈ newIn z → a' < z := by
    intro z a' ha'
    dsimp only [newIn] at ha'
    split_ifs at ha' with hz h12
    · subst hz
      rw [Finset.mem_singleton.mp ha']
      exact hemb_lt_w u le_rfl
    · rcases Finset.mem_insert.mp ha' with rfl | hmem
      · have hgt : u < unemb z hz := by rcases h12 with h | h <;> rw [h] <;> assumption
        have := hemb_gt_w (unemb z hz) hgt
        rwa [hemb_unemb] at this
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
        have hlt := hemb_strict y (unemb z hz) (Φ.acyclic _ _ (Finset.mem_erase.mp hy).2)
        rwa [hemb_unemb] at hlt
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha'
      have hlt := hemb_strict y (unemb z hz) (Φ.acyclic _ _ hy)
      rwa [hemb_unemb] at hlt
  let Ψ : ArithCircuit F ι :=
    { size := Φ.size + 1
      gate := newGate
      inEdges := newIn
      wireWeight := newWeight
      acyclic := hnewIn_acyclic
      input_inEdges_empty := fun z hzg => by
        have hzw : z ≠ w := fun h => by subst h; simp [newGate] at hzg
        have hgate : (∃ x, Φ.gate (unemb z hzw) = .var x) ∨
            (∃ c, Φ.gate (unemb z hzw) = .const c) := by
          simpa [newGate, hzw] using hzg
        have hemp : Φ.inEdges (unemb z hzw) = ∅ := Φ.input_inEdges_empty _ hgate
        have hne12 : ¬ (unemb z hzw = v₁ ∨ unemb z hzw = v₂) := by
          rintro (h | h)
          · rw [h] at hemp; exact Finset.notMem_empty u (hemp ▸ hv₁_out)
          · rw [h] at hemp; exact Finset.notMem_empty u (hemp ▸ hv₂_out)
        simp [newIn, hzw, hne12, hemp] }
  have hΨ_fi : Ψ.IsFanInTwo := (Ψ.isFanInTwo_iff).mpr fun z => by
    change (newIn z).card ≤ 2
    dsimp only [newIn]
    split_ifs with hz h12
    · simp
    · have hu_in : u ∈ Φ.inEdges (unemb z hz) := by
        rcases h12 with h | h <;> rw [h] <;> assumption
      have hcard : (insert w (((Φ.inEdges (unemb z hz)).erase u).image emb)).card ≤
          1 + ((Φ.inEdges (unemb z hz)).erase u).card := by
        calc _ ≤ (((Φ.inEdges (unemb z hz)).erase u).image emb).card + 1 :=
              Finset.card_insert_le _ _
          _ = ((Φ.inEdges (unemb z hz)).erase u).card + 1 := by
              rw [Finset.card_image_of_injective _ emb.injective]
          _ = 1 + _ := Nat.add_comm _ _
      have her := Finset.card_erase_add_one hu_in
      have hle := Φ.isFanInTwo_iff.mp hfi (unemb z hz)
      omega
    · rw [Finset.card_image_of_injective _ emb.injective]
      exact Φ.isFanInTwo_iff.mp hfi (unemb z hz)
  have hΨ_ro : Φ.IsReadOnce → Ψ.IsReadOnce := by
    rw [Φ.isReadOnce_iff, Ψ.isReadOnce_iff]
    intro hro x z₁ z₂ h1 h2
    have hz₁ : z₁ ≠ w := fun h => by subst h; simp [Ψ, newGate] at h1
    have hz₂ : z₂ ≠ w := fun h => by subst h; simp [Ψ, newGate] at h2
    have h1' : Φ.gate (unemb z₁ hz₁) = .var x := by simpa [Ψ, newGate, hz₁] using h1
    have h2' : Φ.gate (unemb z₂ hz₂) = .var x := by simpa [Ψ, newGate, hz₂] using h2
    have heq := hro x _ _ h1' h2'
    rw [← hemb_unemb z₁ hz₁, ← hemb_unemb z₂ hz₂, heq]
  have hΨ_poly : ∀ m : ℕ, ∀ z : Fin (Φ.size + 1), z.val < m →
      (z = w → Ψ.gatePoly z = Φ.gatePoly u) ∧
      (∀ (hz : z ≠ w), Ψ.gatePoly z = Φ.gatePoly (unemb z hz)) := by
    intro m
    induction m with
    | zero => intro z hz; omega
    | succ m ih =>
      intro z hz
      have ih_lt : ∀ y : Fin (Φ.size + 1), y < z →
          (y = w → Ψ.gatePoly y = Φ.gatePoly u) ∧
          (∀ (hy : y ≠ w), Ψ.gatePoly y = Φ.gatePoly (unemb y hy)) :=
        fun y hy => ih y (by omega)
      constructor
      · intro hzw
        subst hzw
        rw [ArithCircuit.gatePoly_add Ψ (by simp [Ψ, newGate])]
        have hin : Ψ.inEdges w = {emb u} := by simp [Ψ, newIn]
        rw [hin, Finset.sum_singleton]
        have hw1 : Ψ.wireWeight (emb u) w = 1 := by simp [Ψ, newWeight]
        have hlt : emb u < w := hemb_lt_w u le_rfl
        have hpu := (ih_lt (emb u) hlt).2 (Fin.succAbove_ne w u)
        rw [hw1, map_one, one_mul, hpu, hunemb_emb]
      · intro hzw
        let x := unemb z hzw
        have hgx : Ψ.gate z = Φ.gate x := by simp [Ψ, newGate, hzw, x]
        rcases hgv : Φ.gate x with varx | c | _ | _
        · rw [ArithCircuit.gatePoly_var Φ hgv, ArithCircuit.gatePoly_var Ψ (hgx.trans hgv)]
        · rw [ArithCircuit.gatePoly_const Φ hgv, ArithCircuit.gatePoly_const Ψ (hgx.trans hgv)]
        · rw [ArithCircuit.gatePoly_add Φ hgv, ArithCircuit.gatePoly_add Ψ (hgx.trans hgv)]
          change ∑ a' ∈ newIn z, C (newWeight a' z) * Ψ.gatePoly a' = _
          dsimp only [newIn]
          rw [dite_eq_right hzw]
          change ∑ a' ∈ (if x = v₁ ∨ x = v₂ then insert w (((Φ.inEdges x).erase u).image emb)
            else (Φ.inEdges x).image emb), C (newWeight a' z) * Ψ.gatePoly a' = _
          by_cases h12 : x = v₁ ∨ x = v₂
          · rw [ite_eq_left h12]
            have hw_notmem : w ∉ ((Φ.inEdges x).erase u).image emb := by
              intro hm; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
              exact Fin.succAbove_ne w y hy
            rw [Finset.sum_insert hw_notmem, Finset.sum_image (fun a₁ _ a₂ _ h => emb.injective h)]
            have hu_in : u ∈ Φ.inEdges x := by rcases h12 with h | h <;> rw [h] <;> assumption
            rw [← Finset.add_sum_erase _ _ hu_in]
            congr 1
            · have hwt : newWeight w z = Φ.wireWeight u x := by
                simp [newWeight, hzw, x, h12]
              have hlt : w < z := by
                have hgt : u < x := by rcases h12 with h | h <;> rw [h] <;> assumption
                have := hemb_gt_w x hgt; rwa [hemb_unemb] at this
              rw [hwt, (ih_lt w hlt).1 rfl]
            · refine Finset.sum_congr rfl fun y hy => ?_
              have hne : emb y ≠ w := Fin.succAbove_ne w y
              have hwt : newWeight (emb y) z = Φ.wireWeight y x := by
                simp [newWeight, hzw, x, hne, hunemb_emb]
              have hlt : emb y < z := by
                have := hemb_strict y x (Φ.acyclic x y (Finset.mem_erase.mp hy).2)
                rwa [hemb_unemb] at this
              rw [hwt, (ih_lt (emb y) hlt).2 hne, hunemb_emb]
          · rw [ite_eq_right h12, Finset.sum_image (fun a₁ _ a₂ _ h => emb.injective h)]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hne : emb y ≠ w := Fin.succAbove_ne w y
            have hwt : newWeight (emb y) z = Φ.wireWeight y x := by
              simp [newWeight, hzw, x, hne, hunemb_emb]
            have hlt : emb y < z := by
              have := hemb_strict y x (Φ.acyclic x y hy)
              rwa [hemb_unemb] at this
            rw [hwt, (ih_lt (emb y) hlt).2 hne, hunemb_emb]
        · rw [ArithCircuit.gatePoly_mul Φ hgv, ArithCircuit.gatePoly_mul Ψ (hgx.trans hgv)]
          change ∏ a' ∈ newIn z, (C (newWeight a' z) * Ψ.gatePoly a') = _
          dsimp only [newIn]
          rw [dite_eq_right hzw]
          change ∏ a' ∈ (if x = v₁ ∨ x = v₂ then insert w (((Φ.inEdges x).erase u).image emb)
            else (Φ.inEdges x).image emb), (C (newWeight a' z) * Ψ.gatePoly a') = _
          by_cases h12 : x = v₁ ∨ x = v₂
          · rw [ite_eq_left h12]
            have hw_notmem : w ∉ ((Φ.inEdges x).erase u).image emb := by
              intro hm; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
              exact Fin.succAbove_ne w y hy
            rw [Finset.prod_insert hw_notmem,
              Finset.prod_image (fun a₁ _ a₂ _ h => emb.injective h)]
            have hu_in : u ∈ Φ.inEdges x := by rcases h12 with h | h <;> rw [h] <;> assumption
            rw [← Finset.mul_prod_erase _ _ hu_in]
            congr 1
            · have hwt : newWeight w z = Φ.wireWeight u x := by
                simp [newWeight, hzw, x, h12]
              have hlt : w < z := by
                have hgt : u < x := by rcases h12 with h | h <;> rw [h] <;> assumption
                have := hemb_gt_w x hgt; rwa [hemb_unemb] at this
              rw [hwt, (ih_lt w hlt).1 rfl]
            · refine Finset.prod_congr rfl fun y hy => ?_
              have hne : emb y ≠ w := Fin.succAbove_ne w y
              have hwt : newWeight (emb y) z = Φ.wireWeight y x := by
                simp [newWeight, hzw, x, hne, hunemb_emb]
              have hlt : emb y < z := by
                have := hemb_strict y x (Φ.acyclic x y (Finset.mem_erase.mp hy).2)
                rwa [hemb_unemb] at this
              rw [hwt, (ih_lt (emb y) hlt).2 hne, hunemb_emb]
          · rw [ite_eq_right h12, Finset.prod_image (fun a₁ _ a₂ _ h => emb.injective h)]
            refine Finset.prod_congr rfl fun y hy => ?_
            have hne : emb y ≠ w := Fin.succAbove_ne w y
            have hwt : newWeight (emb y) z = Φ.wireWeight y x := by
              simp [newWeight, hzw, x, hne, hunemb_emb]
            have hlt : emb y < z := by
              have := hemb_strict y x (Φ.acyclic x y hy)
              rwa [hemb_unemb] at this
            rw [hwt, (ih_lt (emb y) hlt).2 hne, hunemb_emb]
  have hΨ_planar : Ψ.IsPlanar := by
    let φ : Fin (Φ.size + 1) ↪ Fin (Φ.size + 1) :=
      { toFun := fun z => if hz : z = w then Fin.last Φ.size else (unemb z hz).castSucc
        inj' := fun z₁ z₂ h => by
          by_cases h1 : z₁ = w <;> by_cases h2 : z₂ = w
          · exact h1.trans h2.symm
          · exfalso; simp only [h1, h2, ↓reduceDIte] at h
            have := congrArg Fin.val h; simp at this; omega
          · exfalso; simp only [h1, h2, ↓reduceDIte] at h
            have := congrArg Fin.val h; simp at this; omega
          · simp only [h1, h2, ↓reduceDIte] at h
            have heq : unemb z₁ h1 = unemb z₂ h2 := Fin.castSucc_inj.mp h
            rw [← hemb_unemb z₁ h1, ← hemb_unemb z₂ h2, heq] }
    have hsplit := isPlanarGraph_splitVertex G r hr a b hab_v hproper
    refine (Ψ.isPlanar_iff).mpr (isPlanarGraph_of_emb φ ?_ hsplit)
    have hnot_sel_other : ∀ y x : Fin Φ.size, y ∈ Φ.inEdges x →
        ¬ (y = u ∧ (x = v₁ ∨ x = v₂)) →
        ∃ d : Dart LG,
          (if d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a b
            then Φ.size else d.vertex) = y.val ∧
          (if d.reverse.vertex = a.vertex ∧
              r.rotationDistance a d.reverse ≤ r.rotationDistance a b
            then Φ.size else d.reverse.vertex) = x.val := by
      intro y x hyx hnot
      obtain ⟨d, hdv, hdo⟩ := hex_dart_any y x ((Φ.underlyingGraph_adj_iff).mpr (Or.inl hyx))
      refine ⟨d, ?_, ?_⟩
      · have hnd : ¬ (d = a ∨ d = b) := by
          rintro (rfl | rfl)
          · exact hnot ⟨Fin.ext (hdv.symm.trans ha_v), Or.inl hdo.symm⟩
          · exact hnot ⟨Fin.ext (hdv.symm.trans hb_v), Or.inr hdo.symm⟩
        rw [ite_eq_right (fun h => hnd ((hsel_iff d).mp h)), hdv]
      · have hndr : ¬ (d.reverse = a ∨ d.reverse = b) := by
          rintro (h | h)
          · have hxu : x = u := hdo.symm.trans (Fin.ext ((congrArg Dart.vertex h).trans ha_v))
            have hy1 : y = v₁ := Fin.ext (hdv.symm.trans
              (by simpa [Dart.reverse_reverse] using
                congrArg (fun t : Dart LG => t.reverse.vertex) h))
            exact lt_asymm (Φ.acyclic x y hyx) (hxu ▸ hy1 ▸ hu_lt_v₁)
          · have hxu : x = u := hdo.symm.trans (Fin.ext ((congrArg Dart.vertex h).trans hb_v))
            have hy2 : y = v₂ := Fin.ext (hdv.symm.trans
              (by simpa [Dart.reverse_reverse] using
                congrArg (fun t : Dart LG => t.reverse.vertex) h))
            exact lt_asymm (Φ.acyclic x y hyx) (hxu ▸ hy2 ▸ hu_lt_v₂)
        rw [ite_eq_right (fun h => hndr ((hsel_iff d.reverse).mp h))]
        exact congrArg Fin.val hdo
    have hdir_adj : ∀ p q : Fin (Φ.size + 1), p ∈ Ψ.inEdges q →
        (φ p).val = a.vertex ∧ φ q = Fin.last Φ.size ∨
        ∃ d : Dart LG,
          (φ p).val = (if d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a b
            then Φ.size else d.vertex) ∧
          (φ q).val = (if d.reverse.vertex = a.vertex ∧
              r.rotationDistance a d.reverse ≤ r.rotationDistance a b
            then Φ.size else d.reverse.vertex) := by
      intro p q hpq
      change p ∈ newIn q at hpq
      dsimp only [newIn] at hpq
      have hφ_w : φ w = Fin.last Φ.size := by
        change (if hz : w = w then Fin.last Φ.size else (unemb w hz).castSucc) = Fin.last Φ.size
        exact dite_eq_left rfl
      have hφ_ne : ∀ z (hz : z ≠ w), φ z = (unemb z hz).castSucc := fun z hz => by
        change (if h : z = w then Fin.last Φ.size else (unemb z h).castSucc) = (unemb z hz).castSucc
        exact dite_eq_right hz
      by_cases hqw : q = w
      · rw [dite_eq_left hqw] at hpq
        have hp : p = emb u := Finset.mem_singleton.mp hpq
        left
        refine ⟨?_, hqw ▸ hφ_w⟩
        subst hp
        rw [hφ_ne (emb u) (Fin.succAbove_ne w u), Fin.val_castSucc, hunemb_emb, ha_v]
      · rw [dite_eq_right hqw] at hpq
        let x := unemb q hqw
        have hfq : (φ q).val = x.val := by rw [hφ_ne q hqw]; rfl
        by_cases h12 : x = v₁ ∨ x = v₂
        · rw [ite_eq_left h12] at hpq
          rcases Finset.mem_insert.mp hpq with rfl | hmem
          · right
            have hfw : (φ w).val = Φ.size := by rw [hφ_w]; rfl
            rcases h12 with hxv₁ | hxv₂
            · refine ⟨a, ?_, ?_⟩
              · rw [ite_eq_left ((hsel_iff a).mpr (Or.inl rfl)), hfw]
              · have hna : ¬ (a.reverse = a ∨ a.reverse = b) := by
                  rintro (h | h)
                  · exact Bool.false_ne_true (by
                      have := congrArg Prod.snd h
                      cases hs : a.2 <;> simp [Dart.reverse, hs] at this)
                  · exact ne_of_gt hu_lt_v₁ (Fin.ext ((congrArg Dart.vertex h).trans hb_v))
                rw [ite_eq_right (fun h => hna ((hsel_iff a.reverse).mp h)), hfq, hxv₁]
            · refine ⟨b, ?_, ?_⟩
              · rw [ite_eq_left ((hsel_iff b).mpr (Or.inr rfl)), hfw]
              · have hnb : ¬ (b.reverse = a ∨ b.reverse = b) := by
                  rintro (h | h)
                  · exact ne_of_gt hu_lt_v₂ (Fin.ext ((congrArg Dart.vertex h).trans ha_v))
                  · exact Bool.false_ne_true (by
                      have := congrArg Prod.snd h
                      cases hs : b.2 <;> simp [Dart.reverse, hs] at this)
                rw [ite_eq_right (fun h => hnb ((hsel_iff b.reverse).mp h)), hfq, hxv₂]
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
            have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
            have hyx : y ∈ Φ.inEdges x := (Finset.mem_erase.mp hy).2
            have hfp : (φ (emb y)).val = y.val := by
              rw [hφ_ne (emb y) (Fin.succAbove_ne w y), Fin.val_castSucc, hunemb_emb]
            obtain ⟨d, hd1, hd2⟩ := hnot_sel_other y x hyx (fun h => hyu h.1)
            exact Or.inr ⟨d, hfp.trans hd1.symm, hfq.trans hd2.symm⟩
        · rw [ite_eq_right h12] at hpq
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hpq
          have hfp : (φ (emb y)).val = y.val := by
            rw [hφ_ne (emb y) (Fin.succAbove_ne w y), Fin.val_castSucc, hunemb_emb]
          obtain ⟨d, hd1, hd2⟩ := hnot_sel_other y x hy (fun h => h12 h.2)
          exact Or.inr ⟨d, hfp.trans hd1.symm, hfq.trans hd2.symm⟩
    intro p q hpq
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun h => Ψ.underlyingGraph.ne_of_adj hpq (φ.injective h), ?_⟩
    rcases (Ψ.underlyingGraph_adj_iff).mp hpq with h1 | h2
    · exact Or.inl (hdir_adj p q h1)
    · exact Or.inr (hdir_adj q p h2)
  -- Compute the exact out-degree of every vertex of `Ψ` to verify potential decrease by `1`.
  have hemb_ne_w : ∀ x : Fin Φ.size, emb x ≠ w := fun x => Fin.succAbove_ne w x
  have hout_w : Ψ.outEdges w = {emb v₁, emb v₂} := by
    ext z
    simp only [ArithCircuit.mem_outEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    change w ∈ newIn z ↔ _
    dsimp only [newIn]
    by_cases hzw : z = w
    · subst hzw
      simp only [dite_true, Finset.mem_singleton]
      exact ⟨fun h => absurd h.symm (hemb_ne_w u), fun h => by
        rcases h with h | h <;> exact absurd h.symm (hemb_ne_w _)⟩
    · rw [dite_eq_right hzw]
      by_cases h12 : unemb z hzw = v₁ ∨ unemb z hzw = v₂
      · rw [ite_eq_left h12]
        constructor
        · intro _; rcases h12 with h | h <;> [left; right] <;> rw [← h, hemb_unemb z hzw]
        · intro _; exact Finset.mem_insert_self _ _
      · rw [ite_eq_right h12]
        constructor
        · intro hm; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
          exact absurd hy (hemb_ne_w y)
        · rintro (rfl | rfl)
          · exact absurd (Or.inl (hunemb_emb v₁)) h12
          · exact absurd (Or.inr (hunemb_emb v₂)) h12
  have hout_w_card : (Ψ.outEdges w).card = 2 := by
    rw [hout_w, Finset.card_pair (fun h => hv₁_ne_v₂ (emb.injective h))]
  have hout_u : Ψ.outEdges (emb u) = insert w ((((Φ.outEdges u).erase v₁).erase v₂).image emb) := by
    ext z
    simp only [ArithCircuit.mem_outEdges_iff, Finset.mem_insert, Finset.mem_image,
      Finset.mem_erase]
    change emb u ∈ newIn z ↔ _
    dsimp only [newIn]
    by_cases hzw : z = w
    · subst hzw; simp
    · rw [dite_eq_right hzw]
      by_cases h12 : unemb z hzw = v₁ ∨ unemb z hzw = v₂
      · rw [ite_eq_left h12]
        constructor
        · intro hm
          rcases Finset.mem_insert.mp hm with heq | hm2
          · exact absurd heq (hemb_ne_w u)
          · obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hm2
            exact absurd (emb.injective hyu) (Finset.mem_erase.mp hy).1
        · rintro (rfl | ⟨x, ⟨hx2, hx1, _⟩, rfl⟩)
          · exact absurd rfl hzw
          · rw [hunemb_emb] at h12
            rcases h12 with h | h
            · exact absurd h hx1
            · exact absurd h hx2
      · rw [ite_eq_right h12]
        constructor
        · intro hm
          obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hm
          have hyeq : y = u := emb.injective hyu
          subst hyeq
          right
          refine ⟨unemb z hzw, ⟨fun h => h12 (Or.inr h), fun h => h12 (Or.inl h), hy⟩,
            hemb_unemb z hzw⟩
        · rintro (rfl | ⟨x, ⟨_, _, hux⟩, rfl⟩)
          · exact absurd rfl hzw
          · exact Finset.mem_image.mpr ⟨u, by rwa [hunemb_emb], rfl⟩
  have hout_u_card : (Ψ.outEdges (emb u)).card + 1 = (Φ.outEdges u).card := by
    have hw_notmem : w ∉ ((((Φ.outEdges u).erase v₁).erase v₂).image emb) := by
      intro hm; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
      exact hemb_ne_w y hy
    rw [hout_u, Finset.card_insert_of_notMem hw_notmem,
      Finset.card_image_of_injective _ emb.injective]
    have hv1m : v₁ ∈ Φ.outEdges u := (ArithCircuit.mem_outEdges_iff Φ).mpr hv₁_out
    have hv2m : v₂ ∈ (Φ.outEdges u).erase v₁ :=
      Finset.mem_erase.mpr ⟨hv₁_ne_v₂.symm, (ArithCircuit.mem_outEdges_iff Φ).mpr hv₂_out⟩
    have hc1 := Finset.card_erase_add_one hv1m
    have hc2 := Finset.card_erase_add_one hv2m
    omega
  have hout_other : ∀ x : Fin Φ.size, x ≠ u → (Ψ.outEdges (emb x)).card = (Φ.outEdges x).card := by
    intro x hxu
    have hset : Ψ.outEdges (emb x) = (Φ.outEdges x).image emb := by
      ext z
      simp only [ArithCircuit.mem_outEdges_iff, Finset.mem_image]
      change emb x ∈ newIn z ↔ _
      dsimp only [newIn]
      by_cases hzw : z = w
      · subst hzw
        simp only [dite_true, Finset.mem_singleton, emb.injective.eq_iff, hxu, false_iff,
          not_exists, not_and]
        intro q _ hq
        exact hemb_ne_w q hq
      · rw [dite_eq_right hzw]
        by_cases h12 : unemb z hzw = v₁ ∨ unemb z hzw = v₂
        · rw [ite_eq_left h12]
          constructor
          · intro hm
            rcases Finset.mem_insert.mp hm with heq | hm2
            · exact absurd heq (hemb_ne_w x)
            · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm2
              have hyeq : y = x := emb.injective hyx
              subst hyeq
              exact ⟨unemb z hzw, (Finset.mem_erase.mp hy).2, hemb_unemb z hzw⟩
          · rintro ⟨q, hxq, rfl⟩
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨x, Finset.mem_erase.mpr ⟨hxu, by rwa [hunemb_emb]⟩, rfl⟩)
        · rw [ite_eq_right h12]
          constructor
          · intro hm
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
            have hyeq : y = x := emb.injective hyx
            subst hyeq
            exact ⟨unemb z hzw, hy, hemb_unemb z hzw⟩
          · rintro ⟨q, hxq, rfl⟩
            exact Finset.mem_image.mpr ⟨x, by rwa [hunemb_emb], rfl⟩
    rw [hset, Finset.card_image_of_injective _ emb.injective]
  have hpot : (∑ z : Fin Ψ.size, ((Ψ.outEdges z).card - 2)) + 1 =
      ∑ x : Fin Φ.size, ((Φ.outEdges x).card - 2) := by
    change (∑ z : Fin (Φ.size + 1), ((Ψ.outEdges z).card - 2)) + 1 = _
    rw [Fin.sum_univ_succAbove _ w]
    change (((Ψ.outEdges w).card - 2) + ∑ x : Fin Φ.size, ((Ψ.outEdges (emb x)).card - 2)) + 1 = _
    rw [hout_w_card]
    simp only [Nat.sub_self, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin Φ.size))
        (fun x => (Φ.outEdges x).card - 2) (Finset.mem_univ u)]
    have hrest : ∑ x ∈ Finset.univ.erase u, ((Ψ.outEdges (emb x)).card - 2) =
        ∑ x ∈ Finset.univ.erase u, ((Φ.outEdges x).card - 2) :=
      Finset.sum_congr rfl fun x hx => by rw [hout_other x (Finset.mem_erase.mp hx).1]
    rw [hrest]
    omega
  refine ⟨Ψ, emb, rfl, hΨ_fi, hΨ_planar, hΨ_ro, fun v => ?_, hpot⟩
  have hv := (hΨ_poly (Φ.size + 1) (emb v) (emb v).isLt).2 (Fin.succAbove_ne w v)
  rwa [hunemb_emb] at hv

/-- `Lemma fan-in` (`prelims.tex:74-81`): every fan-in-2 planar circuit `Φ` of size `s` can be
converted into a fan-in-2, fan-out-2 planar circuit `Φ'` of size `≤ 3 * s ≤ 7 * s` preserving
`IsReadOnce` and every computed gate polynomial (hence preserving both `Computes` and
`ComputesTuple`). -/
theorem fan_in_out_two_of_isFanInTwo (Φ : ArithCircuit F ι) (hfi : Φ.IsFanInTwo)
    (hP : Φ.IsPlanar) :
    ∃ (Φ' : ArithCircuit F ι) (emb : Fin Φ.size ↪ Fin Φ'.size),
      Φ'.size ≤ 3 * Φ.size ∧
      Φ'.IsFanInOutTwo ∧
      Φ'.IsPlanar ∧
      (Φ.IsReadOnce → Φ'.IsReadOnce) ∧
      (∀ v : Fin Φ.size, Φ'.gatePoly (emb v) = Φ.gatePoly v) := by
  classical
  -- Induct on the potential `p = ∑ x, ((Φ.outEdges x).card - 2)`.
  have hmain : ∀ p : ℕ, ∀ (Ψ : ArithCircuit F ι), Ψ.IsFanInTwo → Ψ.IsPlanar →
      (∑ x : Fin Ψ.size, ((Ψ.outEdges x).card - 2)) = p →
      ∃ (Φ' : ArithCircuit F ι) (emb : Fin Ψ.size ↪ Fin Φ'.size),
        Φ'.size = Ψ.size + p ∧
        Φ'.IsFanInOutTwo ∧
        Φ'.IsPlanar ∧
        (Ψ.IsReadOnce → Φ'.IsReadOnce) ∧
        (∀ v : Fin Ψ.size, Φ'.gatePoly (emb v) = Ψ.gatePoly v) := by
    intro p
    induction p with
    | zero =>
      intro Ψ hΨfi hΨP hpot0
      refine ⟨Ψ, Function.Embedding.refl _, by omega,
        (Ψ.isFanInOutTwo_iff).mpr ⟨Ψ.isFanInTwo_iff.mp hΨfi, ?_⟩, hΨP, id, fun _ => rfl⟩
      intro u
      have hterm : (Ψ.outEdges u).card - 2 = 0 :=
        (Finset.sum_eq_zero_iff.mp hpot0) u (Finset.mem_univ u)
      omega
    | succ p ih =>
      intro Ψ hΨfi hΨP hpot
      have hex : ∃ u : Fin Ψ.size, 3 ≤ (Ψ.outEdges u).card := by
        by_contra hnone
        push Not at hnone
        have h0 : ∑ x : Fin Ψ.size, ((Ψ.outEdges x).card - 2) = 0 :=
          Finset.sum_eq_zero fun x _ => by have := hnone x; omega
        omega
      obtain ⟨u, hu⟩ := hex
      obtain ⟨Ψ₁, e₁, hsize₁, hfi₁, hP₁, hro₁, hpoly₁, hpot₁⟩ :=
        split_fanout_step Ψ hΨfi hΨP u hu
      obtain ⟨Φ', e₂, hsize', hfio', hP', hro', hpoly'⟩ :=
        ih Ψ₁ hfi₁ hP₁ (by omega)
      refine ⟨Φ', e₁.trans e₂, by omega, hfio', hP', fun h => hro' (hro₁ h), fun v => ?_⟩
      simp only [Function.Embedding.trans_apply, hpoly', hpoly₁]
  -- Initial potential is at most `∑ x, (Φ.outEdges x).card = ∑ v, (Φ.inEdges v).card ≤ 2 * Φ.size`.
  have hpot_le : (∑ x : Fin Φ.size, ((Φ.outEdges x).card - 2)) ≤ 2 * Φ.size := by
    have h1 : (∑ x : Fin Φ.size, ((Φ.outEdges x).card - 2)) ≤
        ∑ x : Fin Φ.size, (Φ.outEdges x).card :=
      Finset.sum_le_sum fun x _ => Nat.sub_le _ _
    have h2 : (∑ x : Fin Φ.size, (Φ.outEdges x).card) = ∑ v : Fin Φ.size, (Φ.inEdges v).card := by
      have hout_eq : ∀ x : Fin Φ.size,
          (Φ.outEdges x).card = ∑ v : Fin Φ.size, if x ∈ Φ.inEdges v then 1 else 0 := by
        intro x
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp [ArithCircuit.mem_outEdges_iff]
      simp_rw [hout_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext x; simp
    have h3 : (∑ v : Fin Φ.size, (Φ.inEdges v).card) ≤ ∑ _v : Fin Φ.size, 2 :=
      Finset.sum_le_sum fun v _ => Φ.isFanInTwo_iff.mp hfi v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    omega
  obtain ⟨Φ', emb, hsize', hfio', hP', hro', hpoly'⟩ := hmain _ Φ hfi hP rfl
  exact ⟨Φ', emb, by omega, hfio', hP', hro', hpoly'⟩

/-- Convenience corollary of `fan_in_out_two_of_isFanInTwo` matching the exact bound `≤ 7 * s`
stated in `Lemma fan-in` (`prelims.tex:76`). -/
theorem lemma_fan_in (Φ : ArithCircuit F ι) (hfi : Φ.IsFanInTwo) (hP : Φ.IsPlanar)
    {f : MvPolynomial ι F} (hcomp : Φ.Computes f) :
    ∃ Φ' : ArithCircuit F ι,
      Φ'.size ≤ 7 * Φ.size ∧ Φ'.IsFanInOutTwo ∧ Φ'.IsPlanar ∧
      (Φ.IsReadOnce → Φ'.IsReadOnce) ∧ Φ'.Computes f := by
  obtain ⟨Φ', emb, hsz, hfio, hP', hro, hpoly⟩ := fan_in_out_two_of_isFanInTwo Φ hfi hP
  obtain ⟨o, ho⟩ := (Φ.computes_iff f).mp hcomp
  exact ⟨Φ', by omega, hfio, hP', hro, (Φ'.computes_iff f).mpr ⟨emb o, (hpoly o).trans ho⟩⟩

end FanOutReduction

/-! ### 2. Claims on Bilinear Circuits (`planar-circuit.tex:58-75`) -/

section BilinearClaims

variable {F : Type*} [Field F] {n : ℕ}

/-- Every outer-product matrix `fun i j => b i * a j` has rank at most `1`. -/
lemma matrix_rank_outerProduct_le_one (a b : Fin n → F) :
    (Matrix.of fun i j : Fin n => b i * a j).rank ≤ 1 := by
  classical
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => b i * a j
  change Module.finrank F (LinearMap.range M.mulVecLin) ≤ 1
  let L : F →ₗ[F] (Fin n → F) := LinearMap.toSpanSingleton F (Fin n → F) b
  have hsub : LinearMap.range M.mulVecLin ≤ LinearMap.range L := by
    rintro y ⟨x, rfl⟩
    refine ⟨∑ j : Fin n, a j * x j, funext fun i => ?_⟩
    simp only [L, LinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc Module.finrank F (LinearMap.range M.mulVecLin)
      ≤ Module.finrank F (LinearMap.range L) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank F F := LinearMap.finrank_range_le L
    _ = 1 := Module.finrank_self F

/-- `Claim` (`planar-circuit.tex:58-66`): every product gate in a bilinear circuit computes a
bilinear form whose coefficient matrix has rank at most `1`. -/
theorem bilinear_mul_gate_rank_le_one (Φ : ArithCircuit F (Fin n ⊕ Fin n))
    (hbil : Φ.IsBilinearCircuit) (v : Fin Φ.size) (hv : Φ.gate v = .mul) :
    IsBilinearForm (Φ.gatePoly v) ∧ (bilinearMatrix (Φ.gatePoly v)).rank ≤ 1 := by
  obtain ⟨u, w, huw, hin, hx, hy⟩ := Φ.isBilinearCircuit_iff.mp hbil v hv
  obtain ⟨a, ha⟩ := (isXLinearForm_iff _).mp hx
  obtain ⟨b, hb⟩ := (isYLinearForm_iff _).mp hy
  have hp : Φ.gatePoly v =
      bilinearForm (Matrix.of fun i j => (Φ.wireWeight u v * Φ.wireWeight w v) * (b i * a j)) := by
    rw [ArithCircuit.gatePoly_mul Φ hv, hin, Finset.prod_pair huw, ha, hb]
    have h1 : (C (Φ.wireWeight u v) * ∑ j : Fin n, C (a j) * X (Sum.inl j)) *
        (C (Φ.wireWeight w v) * ∑ i : Fin n, C (b i) * X (Sum.inr i)) =
        C (Φ.wireWeight u v * Φ.wireWeight w v) *
          ((∑ j : Fin n, C (a j) * X (Sum.inl j)) * (∑ i : Fin n, C (b i) * X (Sum.inr i))) := by
      rw [map_mul]; ring
    rw [h1, mul_xLinear_yLinear_eq_bilinearForm, ← bilinearForm_smul]
    rfl
  refine ⟨(isBilinearForm_iff _).mpr ⟨_, hp⟩, ?_⟩
  rw [hp, bilinearMatrix_bilinearForm]
  let a' : Fin n → F := fun j => (Φ.wireWeight u v * Φ.wireWeight w v) * a j
  have heq : (Matrix.of fun i j => (Φ.wireWeight u v * Φ.wireWeight w v) * (b i * a j)) =
      Matrix.of fun i j => b i * a' j := by
    ext i j; dsimp [a']; ring
  rw [heq]
  exact matrix_rank_outerProduct_le_one a' b

/-- `Claim claim:lincomb` (`planar-circuit.tex:69-75`): in any bilinear circuit `Φ`, the bilinear
part `bilinearPart (Φ.gatePoly v)` of EVERY gate `v` is an `F`-linear combination of the product
gates of `Φ`. (Note: proving this via `bilinearPart` avoids the tacit assumption in
`planar-circuit.tex:74` that crossover `+` gates never mix non-bilinear terms!) -/
theorem bilinearPart_gatePoly_eq_sum_mul (Φ : ArithCircuit F (Fin n ⊕ Fin n))
    (hbil : Φ.IsBilinearCircuit) (v : Fin Φ.size) :
    ∃ coeff : Fin Φ.size → F,
      bilinearPart (Φ.gatePoly v) =
        ∑ g ∈ Finset.univ.filter (fun g : Fin Φ.size => (Φ.gate g).isMul = true),
          C (coeff g) * Φ.gatePoly g := by
  classical
  let P := Finset.univ.filter fun g : Fin Φ.size => (Φ.gate g).isMul = true
  induction hv_idx : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    rcases hgv : Φ.gate v with z | c | _ | _
    · refine ⟨fun _ => 0, ?_⟩
      rw [ArithCircuit.gatePoly_var Φ hgv, bilinearPart_X]
      simp
    · refine ⟨fun _ => 0, ?_⟩
      rw [ArithCircuit.gatePoly_const Φ hgv, bilinearPart_C]
      simp
    · rw [ArithCircuit.gatePoly_add Φ hgv, bilinearPart_sum]
      have hchild : ∀ u ∈ Φ.inEdges v, ∃ cu : Fin Φ.size → F,
          bilinearPart (Φ.gatePoly u) = ∑ g ∈ P, C (cu g) * Φ.gatePoly g := fun u hu =>
        ih u.val (hv_idx ▸ Φ.acyclic v u hu) u rfl
      choose cu hcu using hchild
      refine ⟨fun g => ∑ u ∈ (Φ.inEdges v).attach, Φ.wireWeight u.1 v * cu u.1 u.2 g, ?_⟩
      trans ∑ u ∈ (Φ.inEdges v).attach,
          C (Φ.wireWeight u.1 v) * bilinearPart (Φ.gatePoly u.1)
      · rw [← Finset.sum_attach (Φ.inEdges v) fun u =>
            bilinearPart (C (Φ.wireWeight u v) * Φ.gatePoly u)]
        refine Finset.sum_congr rfl fun u _ => bilinearPart_C_mul _ _
      · trans ∑ u ∈ (Φ.inEdges v).attach,
            ∑ g ∈ P, C (Φ.wireWeight u.1 v) * (C (cu u.1 u.2 g) * Φ.gatePoly g)
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [hcu u.1 u.2, Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_mul, mul_assoc]
    · have hvP : v ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hgv]; rfl⟩
      have hbp : bilinearPart (Φ.gatePoly v) = Φ.gatePoly v := by
        obtain ⟨hbf, _⟩ := bilinear_mul_gate_rank_le_one Φ hbil v hgv
        obtain ⟨M, hM⟩ := (isBilinearForm_iff _).mp hbf
        rw [hM, bilinearPart_bilinearForm]
      refine ⟨fun g => if g = v then 1 else 0, ?_⟩
      rw [hbp, Finset.sum_eq_single v]
      · simp only [↓reduceIte, map_one, one_mul]
      · intro g _ hgv'; simp only [hgv', ↓reduceIte, map_zero, zero_mul]
      · intro hnot; exact absurd hvP hnot

/-- Direct corollary of `bilinearPart_gatePoly_eq_sum_mul` for any output gate computing a bilinear
form `bilinearForm M` (`planar-circuit.tex:69-70`). -/
theorem bilinear_output_eq_sum_mul (Φ : ArithCircuit F (Fin n ⊕ Fin n))
    (hbil : Φ.IsBilinearCircuit) {o : Fin Φ.size} {M : Matrix (Fin n) (Fin n) F}
    (ho : Φ.gatePoly o = bilinearForm M) :
    ∃ coeff : Fin Φ.size → F,
      bilinearForm M =
        ∑ g ∈ Finset.univ.filter (fun g : Fin Φ.size => (Φ.gate g).isMul = true),
          C (coeff g) * Φ.gatePoly g := by
  obtain ⟨coeff, h⟩ := bilinearPart_gatePoly_eq_sum_mul Φ hbil o
  rw [ho, bilinearPart_bilinearForm] at h
  exact ⟨coeff, h⟩

end BilinearClaims

end Papers.arxiv_2509_11322
