module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Becker, Fabian Frank, "On Minimal
   Achievable Quotas in Multiwinner Voting", arXiv:2510.19620, https://arxiv.org/abs/2510.19620.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19620.Complexity
public import CslibFrontier.Computability.Complexity.Problems.VertexCover

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Cover Reduction Gadget for Theorem 5.2

This module constructs and proves the correctness of the main approval-election gadget
`vcMainGadget` used in Theorem 5.2 (`theorem:JR_hardness`, `arxiv_v2.tex:617-624, 1545-1630`)
of Becker and Frank (`arXiv:2510.19620`): for any `α = a / b ∈ (0, 1)` with `2 ≤ a`,
`a + 2 ≤ b`, and any graph `G` with target `1 ≤ r ≤ |V(G)|`:
- `vcMainGadget a b G r` is well-formed with `b * (s + r)` voters;
- every candidate has at most `a + 1` supporters, so `α`-JR, `α`-EJR, and `α`-EJR+ coincide;
- `(G, r) ∈ VertexCover` iff `vcMainGadget a b G r ∈ AlphaJRProblem α`.
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting Cslib.Complexity
open scoped BigOperators

/-! ### List-concatenation ballot helpers -/

private theorem length_flatMap_replicate {α : Type*} (s a : ℕ) (f : ℕ → α) :
    ((List.range s).flatMap (fun i ↦ List.replicate a (f i))).length = s * a := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      List.length_replicate, Nat.succ_mul]

private theorem getD_flatMap_replicate {α : Type*} (s a : ℕ) (f : ℕ → α) (d : α)
    (i t : ℕ) (hi : i < s) (ht : t < a) :
    ((List.range s).flatMap (fun j ↦ List.replicate a (f j))).getD (i * a + t) d = f i := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases his : i < s
    · have hlt : i * a + t < ((List.range s).flatMap (fun j ↦ List.replicate a (f j))).length := by
        rw [length_flatMap_replicate]
        calc i * a + t < i * a + a := by omega
          _ = (i + 1) * a := by ring
          _ ≤ s * a := Nat.mul_le_mul_right a his
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ih his
    · have hieq : i = s := by omega
      subst hieq
      have hlen : ((List.range i).flatMap (fun j ↦ List.replicate a (f j))).length = i * a :=
        length_flatMap_replicate i a f
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.add_sub_cancel_left, List.getElem?_replicate]
      simp [ht]

private theorem getD_append_left_of_lt {α : Type*} (l₁ l₂ : List α) (d : α) (j : ℕ)
    (hj : j < l₁.length) : (l₁ ++ l₂).getD j d = l₁.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private theorem getD_append_right_of_le {α : Type*} (l₁ l₂ : List α) (d : α) (j : ℕ)
    (hj : l₁.length ≤ j) : (l₁ ++ l₂).getD j d = l₂.getD (j - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hj]

private theorem getD_replicate_of_lt {α : Type*} (n : ℕ) (a d : α) (j : ℕ) (hj : j < n) :
    (List.replicate n a).getD j d = a := by
  simp [List.getD_eq_getElem?_getD, hj]

private theorem length_flatMap_range_map (r p u : ℕ) :
    ((List.range r).flatMap (fun _ ↦ (List.range p).map (fun u' ↦ decide (u' = u)))).length =
      r * p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      List.length_map, List.length_range, Nat.succ_mul]

private theorem getD_flatMap_range_map (r p u i' u' : ℕ) (hi' : i' < r) (hu' : u' < p) :
    ((List.range r).flatMap (fun _ ↦
      (List.range p).map (fun x ↦ decide (x = u)))).getD (i' * p + u') false =
      decide (u' = u) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hi'' : i' < r
    · have hlt : i' * p + u' < ((List.range r).flatMap (fun _ ↦
          (List.range p).map (fun x ↦ decide (x = u)))).length := by
        rw [length_flatMap_range_map]
        calc i' * p + u' < i' * p + p := by omega
          _ = (i' + 1) * p := by ring
          _ ≤ r * p := Nat.mul_le_mul_right p hi''
      rw [getD_append_left_of_lt _ _ _ _ hlt]
      exact ih hi''
    · have hieq : i' = r := by omega
      subst hieq
      rw [getD_append_right_of_le _ _ _ _ (by rw [length_flatMap_range_map]; omega),
        length_flatMap_range_map, Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, hu']

private theorem div_lt_of_sub_lt_mul {d p r : ℕ} (hd : d < r * p) : d / p < r :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

private theorem div_add_mod_comm (d a : ℕ) : (d / a) * a + d % a = d := by
  have := Nat.div_add_mod d a
  rw [Nat.mul_comm] at this
  exact this

/-! ### Main gadget of Theorem 5.2 -/

/-- Main gadget election of Theorem 5.2 (`arxiv_v2.tex:1553-1575`) for `1 ≤ r ≤ |V|`. -/
@[expose] def vcMainGadget (a b : ℕ) (G : Graph) (r : ℕ) : EncodedElection :=
  let V := G.distinctVertices
  let p := V.length
  let E_edges := (VertexCover.declaredEdges G).filter (fun e ↦ decide (e.1 ≠ e.2))
  let q := E_edges.length
  let s := p + a - 2
  let k := s + r
  let m := s + r * p + q
  let ballots_V : List (List Bool) :=
    (List.range p).map (fun u ↦
      List.replicate s false ++
        (List.range r).flatMap (fun _ ↦ (List.range p).map (fun u' ↦ decide (u' = u))) ++
        E_edges.map (fun e ↦ decide (e.1 = V.getD u 0) || decide (e.2 = V.getD u 0)))
  let ballots_X : List (List Bool) :=
    (List.range s).flatMap (fun i ↦
      List.replicate a ((List.range s).map (fun j ↦ decide (j = i)) ++
        List.replicate (r * p + q) false))
  let ballots_Y : List (List Bool) :=
    (List.range r).flatMap (fun i ↦
      List.replicate a (List.replicate s false ++
        (List.range r).flatMap (fun i' ↦ List.replicate p (decide (i' = i))) ++
        List.replicate q false))
  let ballots_F : List (List Bool) :=
    List.replicate (a - 2) (List.replicate (s + r * p) false ++ List.replicate q true)
  let ballots_Z : List (List Bool) :=
    List.replicate ((b - a - 1) * s + r * (b - a)) (List.replicate m false)
  ⟨m, ballots_V ++ ballots_X ++ ballots_Y ++ ballots_F ++ ballots_Z, k⟩

/-- Ballot count of `vcMainGadget a b G r` is `b * (s + r)`. -/
theorem vcMainGadget_ballots_length (a b : ℕ) (G : Graph) (r : ℕ)
    (ha : 2 ≤ a) (hab : a + 2 ≤ b) :
    (vcMainGadget a b G r).ballots.length = b * (G.distinctVertices.length + a - 2 + r) := by
  dsimp only [vcMainGadget]
  set p := G.distinctVertices.length
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
    length_flatMap_replicate]
  zify [show a + 1 ≤ b by omega, show a ≤ b by omega, show 1 ≤ b - a by omega,
    show 2 ≤ a by omega, show 2 ≤ p + a by omega]
  ring

/-- Well-formedness of `vcMainGadget a b G r` for `2 ≤ a`, `a + 2 ≤ b`, `1 ≤ r ≤ |V(G)|`. -/
theorem vcMainGadget_wellFormed (a b : ℕ) (G : Graph) (r : ℕ)
    (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hr1 : 1 ≤ r) (hrp : r ≤ G.distinctVertices.length) :
    (vcMainGadget a b G r).WellFormed := by
  rw [EncodedElection.wellFormed_iff]
  have hlen := vcMainGadget_ballots_length a b G r ha hab
  dsimp only [vcMainGadget] at hlen ⊢
  set V := G.distinctVertices
  set p := V.length
  set E_edges := (VertexCover.declaredEdges G).filter (fun e ↦ decide (e.1 ≠ e.2))
  set q := E_edges.length
  set s := p + a - 2
  set k := s + r
  set m := s + r * p + q
  have hp : 1 ≤ p := le_trans hr1 hrp
  refine ⟨by rw [hlen]; exact Nat.mul_pos (by omega) (by omega), by omega,
    by have : r ≤ r * p := Nat.le_mul_of_pos_right r (by omega); omega, ?_⟩
  intro bl hbl
  simp only [List.mem_append] at hbl
  rcases hbl with (((hV | hX) | hY) | hF) | hZ
  · rcases List.mem_map.mp hV with ⟨u, _, rfl⟩
    simp [List.length_append, m, q, Nat.add_assoc]
  · rcases List.mem_flatMap.mp hX with ⟨i, _, hrep⟩
    rw [List.eq_of_mem_replicate hrep]; simp [List.length_append, m, Nat.add_assoc]
  · rcases List.mem_flatMap.mp hY with ⟨i, _, hrep⟩
    rw [List.eq_of_mem_replicate hrep]; simp [List.length_append, m, Nat.add_assoc]
  · rw [List.eq_of_mem_replicate hF]; simp [List.length_append, m]
  · rw [List.eq_of_mem_replicate hZ]; simp [m]

/-- Core correctness of `vcMainGadget` (Theorem 5.2, `arxiv_v2.tex:1545-1630`):
`(G, r) ∈ VertexCover ↔ vcMainGadget a b G r ∈ AlphaJRProblem α`, and on every committee `W`,
`α`-JR, `α`-EJR, and `α`-EJR+ are equivalent. -/
theorem vcMainGadget_equivalence (α : ℚ) (a b : ℕ) (G : Graph) (r : ℕ)
    (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hαeq : (α : ℝ) = (a : ℝ) / (b : ℝ))
    (hr1 : 1 ≤ r) (hrp : r ≤ G.distinctVertices.length) :
    let E_inst := vcMainGadget a b G r
    let hwf := vcMainGadget_wellFormed a b G r ha hab hr1 hrp
    (⟨G, r⟩ ∈ VertexCover ↔ E_inst ∈ AlphaJRProblem α) ∧
    (∀ W : Finset (Fin E_inst.numCandidates),
      (E_inst.toElection hwf).SatisfiesAlphaJR (α : ℝ) W ↔
        (E_inst.toElection hwf).SatisfiesAlphaEJR (α : ℝ) W) ∧
    (∀ W : Finset (Fin E_inst.numCandidates),
      (E_inst.toElection hwf).SatisfiesAlphaJR (α : ℝ) W ↔
        (E_inst.toElection hwf).SatisfiesAlphaEJRPlus (α : ℝ) W) := by
  intro E_inst hwf
  set V := G.distinctVertices
  set p := V.length
  set E_edges := (VertexCover.declaredEdges G).filter (fun e ↦ decide (e.1 ≠ e.2))
  set q := E_edges.length
  set s := p + a - 2
  set k := s + r
  set m := s + r * p + q
  set E := E_inst.toElection hwf
  have hp_def : G.distinctVertices.length = p := rfl
  have hq_def : ((VertexCover.declaredEdges G).filter (fun e ↦ decide (e.1 ≠ e.2))).length = q :=
    rfl
  have hs_def : p + a - 2 = s := rfl
  have hnum : E_inst.numCandidates = s + r * p + q := rfl
  have hp : 1 ≤ p := le_trans hr1 hrp
  have hs : 1 ≤ s := by omega
  have hαpos : (0 : ℝ) < (α : ℝ) := by
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    rw [hαeq]; positivity
  have hquota : (α : ℝ) * ((Fintype.card (Fin E_inst.ballots.length) : ℝ) / (E.size : ℝ)) =
      (a : ℝ) := by
    have hlen_k : E_inst.ballots.length = b * k :=
      vcMainGadget_ballots_length a b G r ha hab
    rw [Fintype.card_fin, E_inst.toElection_size hwf, hlen_k]
    have hE_k : E_inst.k = k := rfl
    rw [hE_k, hαeq]
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hb_ne, hk_ne]
  have hn_eq : E_inst.ballots.length =
      p + s * a + r * a + (a - 2) + ((b - a - 1) * s + r * (b - a)) := by
    dsimp only [E_inst, vcMainGadget]
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
      length_flatMap_replicate, hp_def, hs_def]
  -- Ballot lookup lemmas for the 5 voter blocks.
  have hballot_V : ∀ (u : ℕ), u < p →
      E_inst.ballots.getD u [] =
        List.replicate s false ++
          (List.range r).flatMap (fun _ ↦ (List.range p).map (fun u' ↦ decide (u' = u))) ++
          E_edges.map (fun e ↦ decide (e.1 = V.getD u 0) || decide (e.2 = V.getD u 0)) := by
    intro u hu
    dsimp only [E_inst, vcMainGadget]
    rw [getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega),
      getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega),
      getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega),
      getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_map, List.length_range, hp_def]; exact hu)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (hp_def.symm ▸ hu),
      Option.map_some, Option.getD_some]
  have hballot_X : ∀ (i t : ℕ), i < s → t < a →
      E_inst.ballots.getD (p + (i * a + t)) [] =
        (List.range s).map (fun j ↦ decide (j = i)) ++ List.replicate (r * p + q) false := by
    intro i t hi ht
    have hlt : i * a + t < s * a := by
      calc i * a + t < i * a + a := by omega
        _ = (i + 1) * a := by ring
        _ ≤ s * a := Nat.mul_le_mul_right a hi
    dsimp only [E_inst, vcMainGadget]
    rw [getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega),
      getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega),
      getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega),
      getD_append_right_of_le _ _ _ _ (by
          simp only [List.length_map, List.length_range, hp_def]; omega)]
    simp only [List.length_map, List.length_range, hp_def, hs_def, Nat.add_sub_cancel_left]
    exact getD_flatMap_replicate s a _ [] i t hi ht
  have hballot_Y : ∀ (i t : ℕ), i < r → t < a →
      E_inst.ballots.getD (p + s * a + (i * a + t)) [] =
        List.replicate s false ++
          (List.range r).flatMap (fun i' ↦ List.replicate p (decide (i' = i))) ++
          List.replicate q false := by
    intro i t hi ht
    have hlt : i * a + t < r * a := by
      calc i * a + t < i * a + a := by omega
        _ = (i + 1) * a := by ring
        _ ≤ r * a := Nat.mul_le_mul_right a hi
    dsimp only [E_inst, vcMainGadget]
    rw [getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega),
      getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega),
      getD_append_right_of_le _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega)]
    simp only [List.length_append, List.length_map, List.length_range, length_flatMap_replicate,
      hp_def, hs_def, Nat.add_sub_cancel_left]
    exact getD_flatMap_replicate r a _ [] i t hi ht
  have hballot_F : ∀ (t : ℕ), t < a - 2 →
      E_inst.ballots.getD (p + s * a + r * a + t) [] =
        List.replicate (s + r * p) false ++ List.replicate q true := by
    intro t ht
    dsimp only [E_inst, vcMainGadget]
    rw [getD_append_left_of_lt _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega),
      getD_append_right_of_le _ _ _ _ (by
          simp only [List.length_append, List.length_map, List.length_range,
            length_flatMap_replicate, hp_def, hq_def, hs_def]; omega)]
    simp only [List.length_append, List.length_map, List.length_range, length_flatMap_replicate,
      hp_def, hs_def, Nat.add_sub_cancel_left]
    exact getD_replicate_of_lt (a - 2) _ [] t ht
  have hballot_Z : ∀ (t : ℕ), t < (b - a - 1) * s + r * (b - a) →
      E_inst.ballots.getD (p + s * a + r * a + (a - 2) + t) [] = List.replicate m false := by
    intro t ht
    dsimp only [E_inst, vcMainGadget]
    rw [getD_append_right_of_le _ _ _ _ (by
        simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
          length_flatMap_replicate, hp_def, hq_def, hs_def]; omega)]
    simp only [List.length_append, List.length_map, List.length_range, length_flatMap_replicate,
      List.length_replicate, hp_def, hs_def, Nat.add_sub_cancel_left]
    exact getD_replicate_of_lt _ _ [] t ht
  -- Exact approval membership for each of the 5 voter blocks.
  have hmem_X : ∀ (i t : ℕ) (hi : i < s) (ht : t < a) (c : Fin E_inst.numCandidates),
      c ∈ E.approvals ⟨p + (i * a + t), by
        rw [hn_eq]
        have : i * a + t < s * a := by
          calc i * a + t < i * a + a := by omega
            _ = (i + 1) * a := by ring
            _ ≤ s * a := Nat.mul_le_mul_right a hi
        omega⟩ ↔ c.val = i := by
    intro i t hi ht c
    rw [mem_toElection_approvals_iff, hballot_X i t hi ht]
    by_cases hcs : c.val < s
    · rw [getD_append_left_of_lt _ _ _ _ (by simp [hcs])]
      simp [List.getD_eq_getElem?_getD, hcs]
    · rw [getD_append_right_of_le _ _ _ _ (by simp; omega),
        getD_replicate_of_lt _ _ _ _ (by
          have hlt : c.val < s + r * p + q := hnum ▸ c.isLt
          simp; omega)]
      simp; omega
  have hmem_Y : ∀ (i t : ℕ) (hi : i < r) (ht : t < a) (c : Fin E_inst.numCandidates),
      c ∈ E.approvals ⟨p + s * a + (i * a + t), by
        rw [hn_eq]
        have : i * a + t < r * a := by
          calc i * a + t < i * a + a := by omega
            _ = (i + 1) * a := by ring
            _ ≤ r * a := Nat.mul_le_mul_right a hi
        omega⟩ ↔ s + i * p ≤ c.val ∧ c.val < s + (i + 1) * p := by
    intro i t hi ht c
    rw [mem_toElection_approvals_iff, hballot_Y i t hi ht]
    by_cases hcs : c.val < s
    · rw [getD_append_left_of_lt _ _ _ _ (by simp [List.length_append]; omega),
        getD_append_left_of_lt _ _ _ _ (by simp [hcs]), getD_replicate_of_lt _ _ _ _ hcs]
      simp; omega
    · by_cases hcy : c.val < s + r * p
      · rw [getD_append_left_of_lt _ _ _ _ (by
            simp only [List.length_append, List.length_replicate, List.length_flatMap,
              List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
            exact hcy),
          getD_append_right_of_le _ _ _ _ (by simp; omega)]
        simp only [List.length_replicate]
        set d := c.val - s
        have hdiv : d / p < r := div_lt_of_sub_lt_mul (by omega)
        have hmod : d % p < p := Nat.mod_lt d (by omega)
        conv_lhs => rw [← div_add_mod_comm d p]
        rw [getD_flatMap_replicate r p _ false (d / p) (d % p) hdiv hmod]
        simp only [decide_eq_true_eq]
        constructor
        · intro heq
          have hd := div_add_mod_comm d p
          rw [heq] at hd
          have h2 : d < (i + 1) * p := by
            calc d = i * p + d % p := hd.symm
              _ < i * p + p := by omega
              _ = (i + 1) * p := by ring
          omega
        · rintro ⟨h1, h2⟩
          have hlo : i * p ≤ d := by omega
          have hhi : d < (i + 1) * p := by
            have : (i + 1) * p = i * p + p := by ring
            omega
          have := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
          have := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
          omega
      · rw [getD_append_right_of_le _ _ _ _ (by simp [List.length_append]; omega)]
        simp only [List.length_append, List.length_replicate, length_flatMap_replicate]
        rw [getD_replicate_of_lt _ _ _ _ (by
          have hlt : c.val < s + r * p + q := hnum ▸ c.isLt; omega)]
        have : (i + 1) * p ≤ r * p := Nat.mul_le_mul_right p hi
        simp; omega
  have hmem_F : ∀ (t : ℕ) (ht : t < a - 2) (c : Fin E_inst.numCandidates),
      c ∈ E.approvals ⟨p + s * a + r * a + t, by rw [hn_eq]; omega⟩ ↔ s + r * p ≤ c.val := by
    intro t ht c
    rw [mem_toElection_approvals_iff, hballot_F t ht]
    by_cases hlt : c.val < s + r * p
    · rw [getD_append_left_of_lt _ _ _ _ (by simp [hlt]), getD_replicate_of_lt _ _ _ _ hlt]
      simp; omega
    · rw [getD_append_right_of_le _ _ _ _ (by simp; omega)]
      simp only [List.length_replicate]
      rw [getD_replicate_of_lt _ _ _ _ (by
        have hclt : c.val < s + r * p + q := hnum ▸ c.isLt; omega)]
      simp; omega
  have hmem_Z : ∀ (t : ℕ) (ht : t < (b - a - 1) * s + r * (b - a)) (c : Fin E_inst.numCandidates),
      c ∉ E.approvals ⟨p + s * a + r * a + (a - 2) + t, by rw [hn_eq]; omega⟩ := by
    intro t ht c
    have hcm : c.val < m := by dsimp only [m]; rw [← hnum]; exact c.isLt
    rw [mem_toElection_approvals_iff, hballot_Z t ht, getD_replicate_of_lt _ _ _ _ hcm]
    simp
  have hmem_V : ∀ (u : ℕ) (hu : u < p) (c : Fin E_inst.numCandidates),
      c ∈ E.approvals ⟨u, by rw [hn_eq]; omega⟩ ↔
        (s ≤ c.val ∧ c.val < s + r * p ∧ (c.val - s) % p = u) ∨
        (s + r * p ≤ c.val ∧
          ((E_edges.getD (c.val - (s + r * p)) (0, 0)).1 = V.getD u 0 ∨
            (E_edges.getD (c.val - (s + r * p)) (0, 0)).2 = V.getD u 0)) := by
    intro u hu c
    rw [mem_toElection_approvals_iff, hballot_V u hu]
    by_cases hcs : c.val < s
    · rw [getD_append_left_of_lt _ _ _ _ (by simp [List.length_append]; omega),
        getD_append_left_of_lt _ _ _ _ (by simp [hcs]), getD_replicate_of_lt _ _ _ _ hcs]
      simp; omega
    · by_cases hcy : c.val < s + r * p
      · rw [getD_append_left_of_lt _ _ _ _ (by
            simp only [List.length_append, List.length_replicate, List.length_flatMap,
              List.length_map, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
            exact hcy),
          getD_append_right_of_le _ _ _ _ (by simp; omega)]
        simp only [List.length_replicate]
        set d := c.val - s
        have hdiv : d / p < r := div_lt_of_sub_lt_mul (by omega)
        have hmod : d % p < p := Nat.mod_lt d (by omega)
        conv_lhs => rw [← div_add_mod_comm d p]
        rw [getD_flatMap_range_map r p u (d / p) (d % p) hdiv hmod]
        simp only [decide_eq_true_eq]
        omega
      · rw [getD_append_right_of_le _ _ _ _ (by simp [List.length_append]; omega)]
        simp only [List.length_append, List.length_replicate, length_flatMap_range_map]
        have hq : c.val - (s + r * p) < q := by
          have hclt : c.val < s + r * p + q := hnum ▸ c.isLt; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]
        simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, decide_eq_true_eq]
        have hgetE : E_edges.getD (c.val - (s + r * p)) (0, 0) = E_edges[c.val - (s + r * p)] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        rw [hgetE]
        omega
  -- Factored 5-block voter scan: classify any `(v, c)` with `c ∈ E.approvals v` in one place.
  have hblock_scan : ∀ (v : Fin E_inst.ballots.length) (c : Fin E_inst.numCandidates),
      c ∈ E.approvals v →
        (c.val < s ∧ p ≤ v.val ∧ v.val < p + s * a ∧ (v.val - p) / a = c.val) ∨
        (s ≤ c.val ∧ c.val < s + r * p ∧
          (v.val = (c.val - s) % p ∨
            (p + s * a ≤ v.val ∧ v.val < p + s * a + r * a ∧
              (v.val - (p + s * a)) / a = (c.val - s) / p))) ∨
        (s + r * p ≤ c.val ∧
          ((v.val < p ∧
            ((E_edges.getD (c.val - (s + r * p)) (0, 0)).1 = V.getD v.val 0 ∨
              (E_edges.getD (c.val - (s + r * p)) (0, 0)).2 = V.getD v.val 0)) ∨
          (p + s * a + r * a ≤ v.val ∧ v.val < p + s * a + r * a + (a - 2)))) := by
    intro v c hcA
    by_cases hv1 : v.val < p
    · rcases (hmem_V v.val hv1 c).mp hcA with ⟨hlo, hhi, hmod⟩ | ⟨hge, hor⟩
      · exact Or.inr (Or.inl ⟨hlo, hhi, Or.inl hmod.symm⟩)
      · exact Or.inr (Or.inr ⟨hge, Or.inl ⟨hv1, hor⟩⟩)
    · by_cases hv2 : v.val < p + s * a
      · set d := v.val - p
        have hdiv : d / a < s := div_lt_of_sub_lt_mul (by omega)
        have hmod : d % a < a := Nat.mod_lt d (by omega)
        have hdm := div_add_mod_comm d a
        have hveq : v = ⟨p + ((d / a) * a + d % a), by rw [hn_eq]; omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hcA' := hveq ▸ hcA
        have hci := (hmem_X (d / a) (d % a) hdiv hmod c).mp hcA'
        exact Or.inl ⟨by omega, by omega, hv2, hci.symm⟩
      · by_cases hv3 : v.val < p + s * a + r * a
        · set d := v.val - (p + s * a)
          have hdiv : d / a < r := div_lt_of_sub_lt_mul (by omega)
          have hmod : d % a < a := Nat.mod_lt d (by omega)
          have hdm := div_add_mod_comm d a
          have hveq : v = ⟨p + s * a + ((d / a) * a + d % a), by rw [hn_eq]; omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hcA' := hveq ▸ hcA
          have ⟨hlo, hhi⟩ := (hmem_Y (d / a) (d % a) hdiv hmod c).mp hcA'
          have hri : (d / a + 1) * p ≤ r * p := Nat.mul_le_mul_right p hdiv
          have hdiv_eq : d / a = (c.val - s) / p := by
            have h1 : (d / a) * p ≤ c.val - s := by omega
            have h2 : c.val - s < (d / a + 1) * p := by
              have : (d / a + 1) * p = (d / a) * p + p := by ring
              omega
            have := (Nat.le_div_iff_mul_le (by omega)).mpr h1
            have := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
            omega
          exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, hv3, hdiv_eq⟩⟩)
        · by_cases hv4 : v.val < p + s * a + r * a + (a - 2)
          · have hveq : v = ⟨p + s * a + r * a + (v.val - (p + s * a + r * a)), by
                have h : p + s * a + r * a + (v.val - (p + s * a + r * a)) = v.val := by omega
                rw [h]; exact v.isLt⟩ := Fin.ext (by dsimp; omega)
            have hcA' := hveq ▸ hcA
            have hge := (hmem_F _ (by omega) c).mp hcA'
            exact Or.inr (Or.inr ⟨hge, Or.inr ⟨by omega, hv4⟩⟩)
          · have hv_lt : v.val < p + s * a + r * a + (a - 2) +
                ((b - a - 1) * s + r * (b - a)) := hn_eq ▸ v.isLt
            have hveq : v = ⟨p + s * a + r * a + (a - 2) +
                (v.val - (p + s * a + r * a + (a - 2))), by
                have h : p + s * a + r * a + (a - 2) +
                  (v.val - (p + s * a + r * a + (a - 2))) = v.val := by omega
                rw [h]; exact v.isLt⟩ :=
              Fin.ext (by dsimp; omega)
            have hcA' := hveq ▸ hcA
            exact (hmem_Z _ (by omega) c hcA').elim
  -- Helper: unique index in `Fin p` with a given value in `V` (since `V` is `Nodup`).
  have hcard_V_eq : ∀ val : ℕ,
      (Finset.univ.filter (fun u : Fin p ↦ V.getD u.val 0 = val)).card ≤ 1 := by
    intro val
    rw [Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have h1 : V[u₁.val] = val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u₁.isLt, Option.getD_some] at hu₁
      exact hu₁
    have h2 : V[u₂.val] = val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u₂.isLt, Option.getD_some] at hu₂
      exact hu₂
    exact Fin.ext ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).mp
      (h1.trans h2.symm))
  -- Support size upper bound: `|E.supporters c| ≤ a + 1` for every candidate `c`.
  have hsup_le : ∀ c : Fin E_inst.numCandidates, (E.supporters c).card ≤ a + 1 := by
    intro c
    by_cases hcs : c.val < s
    · let S : Finset (Fin E_inst.ballots.length) :=
        (Finset.range a).attach.map ⟨fun t ↦ ⟨p + (c.val * a + t.1), by
          rw [hn_eq]
          have ht := Finset.mem_range.mp t.2
          have : c.val * a + t.1 < s * a := by
            calc c.val * a + t.1 < c.val * a + a := by omega
              _ = (c.val + 1) * a := by ring
              _ ≤ s * a := Nat.mul_le_mul_right a hcs
          omega⟩, fun x y h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hsub : E.supporters c ⊆ S := by
        intro v hv
        rcases hblock_scan v c (E.mem_supporters_iff.mp hv) with
          ⟨_, hlo, hhi, hdiv⟩ | ⟨hlo, _, _⟩ | ⟨hge, _⟩
        · have hmod : (v.val - p) % a < a := Nat.mod_lt _ (by omega)
          refine Finset.mem_map.mpr ⟨⟨(v.val - p) % a, Finset.mem_range.mpr hmod⟩,
            Finset.mem_attach _ _, Fin.ext ?_⟩
          change p + (c.val * a + (v.val - p) % a) = v.val
          rw [← hdiv, div_add_mod_comm]; omega
        · omega
        · omega
      exact (Finset.card_le_card hsub).trans (by simp [S])
    · by_cases hcy : c.val < s + r * p
      · set d := c.val - s
        have hdiv : d / p < r := div_lt_of_sub_lt_mul (by omega)
        have hmod : d % p < p := Nat.mod_lt d (by omega)
        let v_V : Fin E_inst.ballots.length := ⟨d % p, by rw [hn_eq]; omega⟩
        let S_Y : Finset (Fin E_inst.ballots.length) :=
          (Finset.range a).attach.map ⟨fun t ↦ ⟨p + s * a + ((d / p) * a + t.1), by
            rw [hn_eq]
            have ht := Finset.mem_range.mp t.2
            have : (d / p) * a + t.1 < r * a := by
              calc (d / p) * a + t.1 < (d / p) * a + a := by omega
                _ = (d / p + 1) * a := by ring
                _ ≤ r * a := Nat.mul_le_mul_right a hdiv
            omega⟩, fun x y h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hsub : E.supporters c ⊆ insert v_V S_Y := by
          intro v hv
          rcases hblock_scan v c (E.mem_supporters_iff.mp hv) with
            ⟨h1, _⟩ | ⟨_, _, hvV | ⟨hlo, hhi, hdiv'⟩⟩ | ⟨hge, _⟩
          · omega
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hvV))
          · have hmod' : (v.val - (p + s * a)) % a < a := Nat.mod_lt _ (by omega)
            refine Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨⟨(v.val - (p + s * a)) % a, Finset.mem_range.mpr hmod'⟩,
                Finset.mem_attach _ _, Fin.ext ?_⟩)
            change p + s * a + ((d / p) * a + (v.val - (p + s * a)) % a) = v.val
            rw [← hdiv', div_add_mod_comm]; omega
          · omega
        calc (E.supporters c).card ≤ (insert v_V S_Y).card := Finset.card_le_card hsub
          _ ≤ S_Y.card + 1 := Finset.card_insert_le _ _
          _ = a + 1 := by simp [S_Y]
      · set idx := c.val - (s + r * p)
        set e := E_edges.getD idx (0, 0)
        let S_V : Finset (Fin E_inst.ballots.length) :=
          (Finset.univ.filter (fun u : Fin p ↦ V.getD u.val 0 = e.1 ∨ V.getD u.val 0 = e.2)).map
            ⟨fun u ↦ ⟨u.val, by rw [hn_eq]; omega⟩,
              fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        let S_F : Finset (Fin E_inst.ballots.length) :=
          (Finset.range (a - 2)).attach.map ⟨fun t ↦ ⟨p + s * a + r * a + t.1, by
            rw [hn_eq]; have := Finset.mem_range.mp t.2; omega⟩,
            fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hSV_le : S_V.card ≤ 2 := by
          rw [Finset.card_map]
          have hsub_u : Finset.univ.filter (fun u : Fin p ↦
                V.getD u.val 0 = e.1 ∨ V.getD u.val 0 = e.2) ⊆
              Finset.univ.filter (fun u : Fin p ↦ V.getD u.val 0 = e.1) ∪
                Finset.univ.filter (fun u : Fin p ↦ V.getD u.val 0 = e.2) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu ⊢
            exact hu
          exact (Finset.card_le_card hsub_u).trans
            ((Finset.card_union_le _ _).trans (add_le_add (hcard_V_eq e.1) (hcard_V_eq e.2)))
        have hsub : E.supporters c ⊆ S_V ∪ S_F := by
          intro v hv
          rcases hblock_scan v c (E.mem_supporters_iff.mp hv) with
            ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, ⟨hvp, hor⟩ | ⟨hlo, hhi⟩⟩
          · omega
          · omega
          · refine Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨⟨v.val, hvp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
            exact hor.imp Eq.symm Eq.symm
          · have hval : p + s * a + r * a + (v.val - (p + s * a + r * a)) = v.val := by omega
            exact Finset.mem_union_right _ (Finset.mem_map.mpr
              ⟨⟨v.val - (p + s * a + r * a), Finset.mem_range.mpr (by omega)⟩,
                Finset.mem_attach _ _, Fin.ext hval⟩)
        calc (E.supporters c).card ≤ (S_V ∪ S_F).card := Finset.card_le_card hsub
          _ ≤ S_V.card + S_F.card := Finset.card_union_le _ _
          _ ≤ 2 + (a - 2) := add_le_add hSV_le (by simp [S_F])
          _ ≤ a + 1 := by omega
  -- No `(α, ℓ)`-cohesive group or `α`-EJR+ violation exists for `ℓ ≥ 2`.
  have hno_ell2 : ∀ (W : Finset (Fin E_inst.numCandidates)) (ℓ : ℕ), 2 ≤ ℓ →
      (∀ S : Finset (Fin E_inst.ballots.length), ¬E.IsAlphaCohesive (α : ℝ) ℓ S) ∧
      (∀ c : Fin E_inst.numCandidates,
        ((E.activeSupporters W ℓ c).card : ℝ) <
          (α : ℝ) * (ℓ : ℝ) * ((Fintype.card (Fin E_inst.ballots.length) : ℝ) / (E.size : ℝ))) := by
    intro W ℓ hℓ
    have hthr : (2 : ℝ) * (a : ℝ) ≤
        (α : ℝ) * (ℓ : ℝ) * ((Fintype.card (Fin E_inst.ballots.length) : ℝ) / (E.size : ℝ)) := by
      have hcomm : (α : ℝ) * (ℓ : ℝ) *
          ((Fintype.card (Fin E_inst.ballots.length) : ℝ) / (E.size : ℝ)) =
          (ℓ : ℝ) * ((α : ℝ) * ((Fintype.card (Fin E_inst.ballots.length) : ℝ) / (E.size : ℝ)))
            := by
        ring
      rw [hcomm, hquota]
      have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    have har : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    refine ⟨fun S hS ↦ ?_, fun c ↦ ?_⟩
    · rw [ApprovalElection.isAlphaCohesive_iff] at hS
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hS.2.2.2)
      have hsub : S ⊆ E.supporters c := fun v hv ↦
        E.mem_supporters_iff.mpr ((E.mem_commonApprovals_iff.mp hc) v hv)
      have hcard_le : (S.card : ℝ) ≤ (a : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (hsup_le c)
      linarith [hS.2.2.1]
    · have h1r : ((E.activeSupporters W ℓ c).card : ℝ) ≤ (a : ℝ) + 1 := by
        exact_mod_cast (E.card_activeSupporters_le_supporters W ℓ c).trans (hsup_le c)
      linarith
  have hJR_iff_EJR : ∀ W : Finset (Fin E_inst.numCandidates),
      E.SatisfiesAlphaJR (α : ℝ) W ↔ E.SatisfiesAlphaEJR (α : ℝ) W := by
    intro W
    refine ⟨fun hJR ↦ ?_, fun hEJR ↦ E.satisfiesAlphaJR_of_satisfiesAlphaEJR hEJR⟩
    rw [ApprovalElection.satisfiesAlphaEJR_iff]
    intro ℓ S hcoh
    have hℓ1 : 1 ≤ ℓ := by rw [ApprovalElection.isAlphaCohesive_iff] at hcoh; exact hcoh.1
    by_cases hℓeq : ℓ = 1
    · subst hℓeq
      rw [ApprovalElection.satisfiesAlphaJR_iff] at hJR
      exact hJR S hcoh
    · exact ((hno_ell2 W ℓ (by omega)).1 S hcoh).elim
  have hJR_iff_EJRPlus : ∀ W : Finset (Fin E_inst.numCandidates),
      E.SatisfiesAlphaJR (α : ℝ) W ↔ E.SatisfiesAlphaEJRPlus (α : ℝ) W := by
    intro W
    refine ⟨fun hJR ↦ ?_, fun hEP ↦ E.satisfiesAlphaJR_of_satisfiesAlphaEJR
      (E.satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus (Or.inl hαpos) hEP)⟩
    rw [ApprovalElection.satisfiesAlphaEJRPlus_iff]
    rintro ⟨c, S, ℓ, hcW, hℓ1, hℓk, hScard, hcS, hSlt⟩
    by_cases hℓeq : ℓ = 1
    · subst hℓeq
      have hcoh : E.IsAlphaCohesive (α : ℝ) 1 S := by
        rw [ApprovalElection.isAlphaCohesive_iff]
        exact ⟨le_rfl, hℓk, hScard, Finset.card_pos.mpr ⟨c, hcS⟩⟩
      rw [ApprovalElection.satisfiesAlphaJR_iff] at hJR
      obtain ⟨v, hv, hge⟩ := hJR S hcoh
      have := hSlt v hv
      omega
    · have hsub : S ⊆ E.activeSupporters W ℓ c := fun v hv ↦
        E.mem_activeSupporters_iff.mpr ⟨(E.mem_commonApprovals_iff.mp hcS) v hv, hSlt v hv⟩
      have hle_r : (S.card : ℝ) ≤ ((E.activeSupporters W ℓ c).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith [(hno_ell2 W ℓ (by omega)).2 c]
  -- Prove `⟨G, r⟩ ∈ VertexCover ↔ E_inst ∈ AlphaJRProblem α`.
  refine ⟨?_, hJR_iff_EJR, hJR_iff_EJRPlus⟩
  constructor
  · -- Forward: vertex cover `S` of size `r` yields an `α`-JR committee `WX ∪ WY` of size `s + r`.
    intro hVC
    rw [mem_VertexCover_iff_mk] at hVC
    rcases hVC with ⟨S, hSV, hScov, hScard⟩
    have hV_mem : ∀ v ∈ S, ∃ u : Fin p, V.getD u.val 0 = v := by
      intro v hv
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp
        ((Graph.mem_distinctVertices (G := G)).mpr (hSV v hv))
      exact ⟨⟨i, hi⟩, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]⟩
    let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
    let f : Fin r → Fin p := fun i ↦ Classical.choose (hV_mem (eS i).1 (eS i).2)
    have hf_val : ∀ i : Fin r, V.getD (f i).val 0 = (eS i).1 :=
      fun i ↦ Classical.choose_spec (hV_mem (eS i).1 (eS i).2)
    let WX : Finset (Fin E_inst.numCandidates) := Finset.univ.filter (fun c ↦ c.val < s)
    let WY : Finset (Fin E_inst.numCandidates) :=
      Finset.univ.map ⟨fun i : Fin r ↦ ⟨s + i.val * p + (f i).val, by
        have h1 : (i.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p i.isLt
        have h2 : i.val * p + (f i).val < (i.val + 1) * p := by
          have := (f i).isLt; calc i.val * p + (f i).val < i.val * p + p := by omega
            _ = (i.val + 1) * p := by ring
        rw [hnum]; omega⟩, fun i j h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv
          have hi : i.val * p + (f i).val = j.val * p + (f j).val := by omega
          have h1 : (i.val * p + (f i).val) / p = i.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (f i).isLt, Nat.zero_add]
          have h2 : (j.val * p + (f j).val) / p = j.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (f j).isLt, Nat.zero_add]
          exact Fin.ext (by rw [← h1, hi, h2])⟩
    have hdisj : Disjoint WX WY := by
      rw [Finset.disjoint_left]
      intro c hcX hcY
      have h1 := (Finset.mem_filter.mp hcX).2
      rcases Finset.mem_map.mp hcY with ⟨i, _, rfl⟩
      change s + i.val * p + (f i).val < s at h1; omega
    have hWX_card : WX.card = s := by
      have : WX = (Finset.range s).attach.map ⟨fun j ↦ ⟨j.1, by
          have hjs := Finset.mem_range.mp j.2; rw [hnum]; omega⟩,
          fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext c; simp only [WX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        exact ⟨fun hc ↦ ⟨⟨c.val, Finset.mem_range.mpr hc⟩, Fin.ext rfl⟩,
          fun ⟨⟨j, hj⟩, hEq⟩ ↦ hEq ▸ Finset.mem_range.mp hj⟩
      rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hW_card : (WX ∪ WY).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hWX_card, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    rw [mem_alphaJRProblem_iff]
    refine ⟨hwf, WX ∪ WY, hW_card, ?_⟩
    rw [ApprovalElection.satisfiesAlphaJR_iff]
    intro S_v hcoh
    rw [ApprovalElection.isAlphaCohesive_iff, Nat.cast_one, mul_one, hquota] at hcoh
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hcoh.2.2.2)
    have hcomm := E.mem_commonApprovals_iff.mp hc
    by_cases hcs : c.val < s
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
        have : (0 : ℝ) < (S_v.card : ℝ) := lt_of_lt_of_le (by positivity) hcoh.2.2.1
        exact_mod_cast this)
      exact ⟨v, hv, Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hcomm v hv,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs⟩)⟩⟩⟩
    · by_cases hcy : c.val < s + r * p
      · set d := c.val - s
        by_cases hex : ∃ v ∈ S_v, p + s * a ≤ v.val ∧ v.val < p + s * a + r * a
        · rcases hex with ⟨v, hv, hge, hlt⟩
          set d' := v.val - (p + s * a)
          have hdiv' : d' / a < r := div_lt_of_sub_lt_mul (by omega)
          have hmod' : d' % a < a := Nat.mod_lt d' (by omega)
          have hdm' := div_add_mod_comm d' a
          have hveq : v = ⟨p + s * a + ((d' / a) * a + d' % a), by rw [hn_eq]; omega⟩ :=
            Fin.ext (by dsimp; omega)
          let i0 : Fin r := ⟨d' / a, hdiv'⟩
          let c_y : Fin E_inst.numCandidates := ⟨s + i0.val * p + (f i0).val, by
            have h1 : (i0.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p i0.isLt
            have h2 : i0.val * p + (f i0).val < (i0.val + 1) * p := by
              have := (f i0).isLt
              calc i0.val * p + (f i0).val < i0.val * p + p := by omega
                _ = (i0.val + 1) * p := by ring
            rw [hnum]; omega⟩
          have hc_A : c_y ∈ E.approvals v := by
            rw [hveq, hmem_Y (d' / a) (d' % a) hdiv' hmod' c_y]
            have hfi0 := (f i0).isLt
            have hmul_i0 : (i0.val + 1) * p = i0.val * p + p := by ring
            dsimp only [c_y, i0] at hmul_i0 ⊢; omega
          exact ⟨v, hv, Finset.card_pos.mpr ⟨c_y, Finset.mem_inter.mpr ⟨hc_A,
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i0, Finset.mem_univ _, rfl⟩)⟩⟩⟩
        · push Not at hex
          have hmod_lt : d % p < p := Nat.mod_lt d (by omega)
          have hsub : S_v ⊆ {⟨d % p, by rw [hn_eq]; omega⟩} := by
            intro v hv
            rcases hblock_scan v c (hcomm v hv) with
              ⟨h1, _⟩ | ⟨_, _, hvV | ⟨hlo, hhi, _⟩⟩ | ⟨hge, _⟩
            · omega
            · exact Finset.mem_singleton.mpr (Fin.ext hvV)
            · exact (not_lt.mpr (hex v hv hlo) hhi).elim
            · omega
          have h1r : (S_v.card : ℝ) ≤ 1 := by
            exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
          have har : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          linarith [hcoh.2.2.1]
      · set idx := c.val - (s + r * p)
        have hidx : idx < q := by have hclt : c.val < s + r * p + q := hnum ▸ c.isLt; omega
        set e := E_edges.getD idx (0, 0)
        have he_mem : e ∈ E_edges := by
          have : e = E_edges[idx] := by
            dsimp only [e]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          rw [this]; exact List.getElem_mem hidx
        have he_filter := List.mem_filter.mp he_mem
        have he_decl := VertexCover.mem_declaredEdges.mp he_filter.1
        have he_ne : e.1 ≠ e.2 := by simpa using he_filter.2
        have hcov := hScov e.1 he_decl.2.1 e.2 he_decl.2.2
          (Graph.toSimpleGraph_adj.mpr ⟨he_ne, Or.inl he_decl.1⟩)
        have hex_i : ∃ i0 : Fin r, V.getD (f i0).val 0 = e.1 ∨ V.getD (f i0).val 0 = e.2 := by
          rcases hcov with h1 | h2
          · exact ⟨eS.symm ⟨e.1, h1⟩, Or.inl (by rw [hf_val]; simp)⟩
          · exact ⟨eS.symm ⟨e.2, h2⟩, Or.inr (by rw [hf_val]; simp)⟩
        rcases hex_i with ⟨i0, hi0⟩
        let v_u : Fin E_inst.ballots.length :=
          ⟨(f i0).val, by rw [hn_eq]; have hfi0 := (f i0).isLt; omega⟩
        by_cases hvu : v_u ∈ S_v
        · let c_y : Fin E_inst.numCandidates := ⟨s + i0.val * p + (f i0).val, by
            have h1 : (i0.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p i0.isLt
            have h2 : i0.val * p + (f i0).val < (i0.val + 1) * p := by
              have := (f i0).isLt
              calc i0.val * p + (f i0).val < i0.val * p + p := by omega
                _ = (i0.val + 1) * p := by ring
            rw [hnum]; omega⟩
          have hc_A : c_y ∈ E.approvals v_u := by
            rw [hmem_V (f i0).val (f i0).isLt c_y]
            refine Or.inl ⟨by dsimp only [c_y]; omega, ?_, ?_⟩
            · have h1 : (i0.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p i0.isLt
              have h2 : i0.val * p + (f i0).val < (i0.val + 1) * p := by
                have := (f i0).isLt
                calc i0.val * p + (f i0).val < i0.val * p + p := by omega
                  _ = (i0.val + 1) * p := by ring
              dsimp only [c_y]; omega
            · dsimp only [c_y]
              rw [show s + i0.val * p + (f i0).val - s = (f i0).val + i0.val * p by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (f i0).isLt]
          exact ⟨v_u, hvu, Finset.card_pos.mpr ⟨c_y, Finset.mem_inter.mpr ⟨hc_A,
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i0, Finset.mem_univ _, rfl⟩)⟩⟩⟩
        · let S_other : Finset (Fin E_inst.ballots.length) :=
            (Finset.univ.filter (fun u : Fin p ↦
              V.getD u.val 0 = (if V.getD (f i0).val 0 = e.1 then e.2 else e.1))).map
              ⟨fun u ↦ ⟨u.val, by rw [hn_eq]; omega⟩,
                fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
          let S_F : Finset (Fin E_inst.ballots.length) :=
            (Finset.range (a - 2)).attach.map ⟨fun t ↦ ⟨p + s * a + r * a + t.1, by
              rw [hn_eq]; have := Finset.mem_range.mp t.2; omega⟩,
              fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
          have hsub' : S_v ⊆ S_other ∪ S_F := by
            intro v hv
            rcases hblock_scan v c (hcomm v hv) with
              ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, ⟨hvp, hor⟩ | ⟨hlo, hhi⟩⟩
            · omega
            · omega
            · refine Finset.mem_union_left _ (Finset.mem_map.mpr
                ⟨⟨v.val, hvp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
              have hne_vu : v.val ≠ (f i0).val := fun hEq ↦ hvu ((Fin.ext hEq : v = v_u) ▸ hv)
              have hVne : V.getD v.val 0 ≠ V.getD (f i0).val 0 := by
                intro hEq
                have h1 : V[v.val] = V[(f i0).val] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvp, Option.getD_some,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (f i0).isLt,
                    Option.getD_some] at hEq
                  exact hEq
                exact hne_vu ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).mp h1)
              split_ifs with hfi
              · exact hor.resolve_left (fun h1 ↦ hVne (h1.symm.trans hfi.symm)) |>.symm
              · exact (hor.resolve_right (fun h3 ↦
                  hVne (h3.symm.trans (hi0.resolve_left hfi).symm))).symm
            · exact Finset.mem_union_right _ (Finset.mem_map.mpr
                ⟨⟨v.val - (p + s * a + r * a), Finset.mem_range.mpr (by omega)⟩,
                  Finset.mem_attach _ _,
                  Fin.ext (by
                    change p + s * a + r * a + (v.val - (p + s * a + r * a)) = v.val; omega)⟩)
          have hcard_lt : S_v.card ≤ a - 1 := by
            calc S_v.card ≤ (S_other ∪ S_F).card := Finset.card_le_card hsub'
              _ ≤ S_other.card + S_F.card := Finset.card_union_le _ _
              _ ≤ 1 + (a - 2) :=
                add_le_add (by rw [Finset.card_map]; exact hcard_V_eq _) (by simp [S_F])
              _ = a - 1 := by omega
          have hle_r : (S_v.card : ℝ) ≤ (a : ℝ) - 1 := by
            have h1 : (S_v.card : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_lt
            rw [Nat.cast_sub (by omega), Nat.cast_one] at h1; exact h1
          linarith [hcoh.2.2.1]
  · -- Reverse: an `α`-JR committee `W` of size `k = s + r` yields a vertex cover of size `≤ r`.
    intro hJR
    rw [mem_alphaJRProblem_iff] at hJR
    rcases hJR with ⟨_, W, hWcard, hsat⟩
    rw [ApprovalElection.satisfiesAlphaJR_iff] at hsat
    have hCX : ∀ i : Fin s, (⟨i.val, by rw [hnum]; omega⟩ : Fin E_inst.numCandidates) ∈ W := by
      intro i
      by_contra hiW
      let S_i : Finset (Fin E_inst.ballots.length) :=
        (Finset.range a).attach.map ⟨fun t ↦ ⟨p + (i.val * a + t.1), by
          rw [hn_eq]
          have ht := Finset.mem_range.mp t.2
          have : i.val * a + t.1 < s * a := by
            calc i.val * a + t.1 < i.val * a + a := by omega
              _ = (i.val + 1) * a := by ring
              _ ≤ s * a := Nat.mul_le_mul_right a i.isLt
          omega⟩, fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hcoh : E.IsAlphaCohesive (α : ℝ) 1 S_i := by
        rw [ApprovalElection.isAlphaCohesive_iff, Nat.cast_one, mul_one, hquota]
        refine ⟨le_rfl, by rw [E_inst.toElection_size hwf]; change 1 ≤ k; omega, by simp [S_i], ?_⟩
        refine Finset.card_pos.mpr ⟨⟨i.val, by rw [hnum]; omega⟩,
          E.mem_commonApprovals_iff.mpr fun v hv ↦ ?_⟩
        rcases Finset.mem_map.mp hv with ⟨⟨t, ht⟩, _, rfl⟩
        exact (hmem_X i.val t i.isLt (Finset.mem_range.mp ht) _).mpr rfl
      obtain ⟨v, hv, hge⟩ := hsat S_i hcoh
      obtain ⟨c', hc'⟩ := Finset.card_pos.mp hge
      rcases Finset.mem_map.mp hv with ⟨⟨t, ht⟩, _, rfl⟩
      rcases Finset.mem_inter.mp hc' with ⟨hc'A, hc'W⟩
      exact hiW ((Fin.ext ((hmem_X i.val t i.isLt (Finset.mem_range.mp ht) c').mp hc'A) :
        c' = ⟨i.val, by rw [hnum]; omega⟩) ▸ hc'W)
    have hCY : ∀ i : Fin r, ∃ u : Fin p,
        (⟨s + i.val * p + u.val, by
          have h1 : (i.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p i.isLt
          have h2 : i.val * p + u.val < (i.val + 1) * p := by
            have := u.isLt; calc i.val * p + u.val < i.val * p + p := by omega
              _ = (i.val + 1) * p := by ring
          rw [hnum]; omega⟩ : Fin E_inst.numCandidates) ∈ W := by
      intro i
      by_contra hno; push Not at hno
      let S_i : Finset (Fin E_inst.ballots.length) :=
        (Finset.range a).attach.map ⟨fun t ↦ ⟨p + s * a + (i.val * a + t.1), by
          rw [hn_eq]
          have ht := Finset.mem_range.mp t.2
          have : i.val * a + t.1 < r * a := by
            calc i.val * a + t.1 < i.val * a + a := by omega
              _ = (i.val + 1) * a := by ring
              _ ≤ r * a := Nat.mul_le_mul_right a i.isLt
          omega⟩, fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hcoh : E.IsAlphaCohesive (α : ℝ) 1 S_i := by
        rw [ApprovalElection.isAlphaCohesive_iff, Nat.cast_one, mul_one, hquota]
        refine ⟨le_rfl, by rw [E_inst.toElection_size hwf]; change 1 ≤ k; omega, by simp [S_i], ?_⟩
        refine Finset.card_pos.mpr ⟨⟨s + i.val * p, by
          have h1 : (i.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p i.isLt
          have : (i.val + 1) * p = i.val * p + p := by ring
          rw [hnum]; omega⟩, E.mem_commonApprovals_iff.mpr fun v hv ↦ ?_⟩
        rcases Finset.mem_map.mp hv with ⟨⟨t, ht⟩, _, rfl⟩
        have hmem_t := (hmem_Y i.val t i.isLt (Finset.mem_range.mp ht)
          ⟨s + i.val * p, by
            have h1 : (i.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p i.isLt
            have : (i.val + 1) * p = i.val * p + p := by ring
            rw [hnum]; omega⟩).mpr (by
            dsimp
            have : (i.val + 1) * p = i.val * p + p := by ring
            omega)
        exact hmem_t
      obtain ⟨v, hv, hge⟩ := hsat S_i hcoh
      obtain ⟨c', hc'⟩ := Finset.card_pos.mp hge
      rcases Finset.mem_map.mp hv with ⟨⟨t, ht⟩, _, rfl⟩
      rcases Finset.mem_inter.mp hc' with ⟨hc'A, hc'W⟩
      have ⟨hlo, hhi⟩ := (hmem_Y i.val t i.isLt (Finset.mem_range.mp ht) c').mp hc'A
      have hu_lt : c'.val - (s + i.val * p) < p := by
        have : (i.val + 1) * p = i.val * p + p := by ring
        omega
      have hc'_eq : (⟨s + i.val * p + (c'.val - (s + i.val * p)), by
          have : s + i.val * p + (c'.val - (s + i.val * p)) = c'.val := by omega
          rw [this]; exact c'.isLt⟩ : Fin E_inst.numCandidates) = c' := Fin.ext (by dsimp; omega)
      exact hno ⟨c'.val - (s + i.val * p), hu_lt⟩ (hc'_eq.symm ▸ hc'W)
    let uChoice : Fin r → Fin p := fun i ↦ Classical.choose (hCY i)
    let WX : Finset (Fin E_inst.numCandidates) := Finset.univ.filter (fun c ↦ c.val < s)
    let WY : Finset (Fin E_inst.numCandidates) :=
      Finset.univ.map ⟨fun i : Fin r ↦ ⟨s + i.val * p + (uChoice i).val, by
        have h1 : (i.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p i.isLt
        have h2 : i.val * p + (uChoice i).val < (i.val + 1) * p := by
          have := (uChoice i).isLt
          calc i.val * p + (uChoice i).val < i.val * p + p := by omega
            _ = (i.val + 1) * p := by ring
        rw [hnum]; omega⟩, fun i j h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv
          have hi : i.val * p + (uChoice i).val = j.val * p + (uChoice j).val := by omega
          have h1 : (i.val * p + (uChoice i).val) / p = i.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (uChoice i).isLt, Nat.zero_add]
          have h2 : (j.val * p + (uChoice j).val) / p = j.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (uChoice j).isLt, Nat.zero_add]
          exact Fin.ext (by rw [← h1, hi, h2])⟩
    have hdisj : Disjoint WX WY := by
      rw [Finset.disjoint_left]
      intro c hcX hcY
      have h1 := (Finset.mem_filter.mp hcX).2
      rcases Finset.mem_map.mp hcY with ⟨i, _, rfl⟩
      change s + i.val * p + (uChoice i).val < s at h1; omega
    have hWX_card : WX.card = s := by
      have : WX = (Finset.range s).attach.map ⟨fun j ↦ ⟨j.1, by
          have hjs := Finset.mem_range.mp j.2; rw [hnum]; omega⟩,
          fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext c; simp only [WX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        exact ⟨fun hc ↦ ⟨⟨c.val, Finset.mem_range.mpr hc⟩, Fin.ext rfl⟩,
          fun ⟨⟨j, hj⟩, hEq⟩ ↦ hEq ▸ Finset.mem_range.mp hj⟩
      rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hEqW : WX ∪ WY = W := by
      apply Finset.eq_of_subset_of_card_le
      · intro c hc
        rcases Finset.mem_union.mp hc with hcX | hcY
        · exact hCX ⟨c.val, (Finset.mem_filter.mp hcX).2⟩
        · rcases Finset.mem_map.mp hcY with ⟨i, _, rfl⟩
          exact Classical.choose_spec (hCY i)
      · have hEk : E_inst.k = s + r := rfl
        rw [Finset.card_union_of_disjoint hdisj, hWX_card, Finset.card_map, Finset.card_univ,
          Fintype.card_fin, hWcard, hEk]
    let S' : Finset ℕ := Finset.univ.image (fun i : Fin r ↦ V.getD (uChoice i).val 0)
    -- Factored directed-edge coverage helper.
    have hcov_dir : ∀ (u_val v_val : ℕ), u_val ∈ G.vertices → v_val ∈ G.vertices →
        u_val ≠ v_val → (u_val, v_val) ∈ E_edges → u_val ∈ S' ∨ v_val ∈ S' := by
      intro u_val v_val hu hv hne he_mem
      obtain ⟨idx, hidx, hget_e⟩ := List.mem_iff_getElem.mp he_mem
      let c_e : Fin E_inst.numCandidates := ⟨s + r * p + idx, by rw [hnum]; omega⟩
      obtain ⟨i_u, hi_u, hget_u⟩ := List.mem_iff_getElem.mp
        ((Graph.mem_distinctVertices (G := G)).mpr hu)
      obtain ⟨i_v, hi_v, hget_v⟩ := List.mem_iff_getElem.mp
        ((Graph.mem_distinctVertices (G := G)).mpr hv)
      let v_1 : Fin E_inst.ballots.length := ⟨i_u, by rw [hn_eq]; omega⟩
      let v_2 : Fin E_inst.ballots.length := ⟨i_v, by rw [hn_eq]; omega⟩
      let S_F : Finset (Fin E_inst.ballots.length) :=
        (Finset.range (a - 2)).attach.map ⟨fun t ↦ ⟨p + s * a + r * a + t.1, by
          rw [hn_eq]; have := Finset.mem_range.mp t.2; omega⟩,
          fun _ _ h ↦ Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hv12_ne : v_1 ≠ v_2 := fun hEq ↦ by
        have hval : i_u = i_v := congrArg Fin.val hEq
        exact hne (hget_u.symm.trans (hval ▸ hget_v))
      have hdisj_F : v_1 ∉ S_F ∧ v_2 ∉ S_F :=
        ⟨fun hm ↦ by
            rcases Finset.mem_map.mp hm with ⟨t, _, hEq⟩
            have hval := congrArg Fin.val hEq
            change p + s * a + r * a + t.1 = i_u at hval
            rw [hp_def] at hi_u; omega,
         fun hm ↦ by
            rcases Finset.mem_map.mp hm with ⟨t, _, hEq⟩
            have hval := congrArg Fin.val hEq
            change p + s * a + r * a + t.1 = i_v at hval
            rw [hp_def] at hi_v; omega⟩
      have hcoh : E.IsAlphaCohesive (α : ℝ) 1 (insert v_1 (insert v_2 S_F)) := by
        rw [ApprovalElection.isAlphaCohesive_iff, Nat.cast_one, mul_one, hquota]
        refine ⟨le_rfl, by rw [E_inst.toElection_size hwf]; change 1 ≤ k; omega, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, not_or]; exact ⟨hv12_ne, hdisj_F.1⟩),
            Finset.card_insert_of_notMem hdisj_F.2]
          simp only [S_F, Finset.card_map, Finset.card_attach, Finset.card_range]
          have : a - 2 + 1 + 1 = a := by omega
          rw [this]
        · refine Finset.card_pos.mpr ⟨c_e, E.mem_commonApprovals_iff.mpr fun v hv_m ↦ ?_⟩
          simp only [Finset.mem_insert] at hv_m
          rcases hv_m with rfl | rfl | hvF
          · rw [hmem_V i_u hi_u c_e]
            exact Or.inr ⟨by dsimp [c_e]; omega, Or.inl (by
              dsimp only [c_e]
              rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hidx, Option.getD_some, hget_e,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_u, Option.getD_some,
                hget_u])⟩
          · rw [hmem_V i_v hi_v c_e]
            exact Or.inr ⟨by dsimp [c_e]; omega, Or.inr (by
              dsimp only [c_e]
              rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hidx, Option.getD_some, hget_e,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v, Option.getD_some,
                hget_v])⟩
          · rcases Finset.mem_map.mp hvF with ⟨⟨t, ht⟩, _, rfl⟩
            exact (hmem_F t (Finset.mem_range.mp ht) c_e).mpr (by dsimp [c_e]; omega)
      obtain ⟨v, hv_m, hge⟩ := hsat _ hcoh
      obtain ⟨c', hc'⟩ := Finset.card_pos.mp hge
      rcases Finset.mem_inter.mp hc' with ⟨hc'A, hc'W⟩
      rw [← hEqW] at hc'W
      have hc'Y : c'.val < s + r * p := by
        rcases Finset.mem_union.mp hc'W with hc'X | hc'Y
        · have := (Finset.mem_filter.mp hc'X).2; omega
        · rcases Finset.mem_map.mp hc'Y with ⟨i, _, rfl⟩
          change s + i.val * p + (uChoice i).val < s + r * p
          have h1 : (i.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p i.isLt
          have h2 : i.val * p + (uChoice i).val < (i.val + 1) * p := by
            have := (uChoice i).isLt
            calc i.val * p + (uChoice i).val < i.val * p + p := by omega
              _ = (i.val + 1) * p := by ring
          omega
      have hnotF : v ∉ S_F := by
        intro hvF
        rcases Finset.mem_map.mp hvF with ⟨⟨t, ht⟩, _, rfl⟩
        have := (hmem_F t (Finset.mem_range.mp ht) c').mp hc'A; omega
      have hextract : ∀ (i_x : ℕ) (hi_x : i_x < p) (x_val : ℕ),
          V[i_x] = x_val → c' ∈ E.approvals ⟨i_x, by rw [hn_eq]; omega⟩ → x_val ∈ S' := by
        intro i_x hi_x x_val hx_get hxA
        rcases (hmem_V i_x hi_x c').mp hxA with ⟨_, _, hmod_eq⟩ | ⟨hge, _⟩
        · rcases Finset.mem_union.mp hc'W with hc'X | hc'Y
          · have := (Finset.mem_filter.mp hc'X).2; omega
          · rcases Finset.mem_map.mp hc'Y with ⟨i, _, rfl⟩
            have hmod_u : (s + i.val * p + (uChoice i).val - s) % p = (uChoice i).val := by
              rw [show s + i.val * p + (uChoice i).val - s = (uChoice i).val + i.val * p by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (uChoice i).isLt]
            change (s + i.val * p + (uChoice i).val - s) % p = i_x at hmod_eq
            rw [hmod_u] at hmod_eq
            refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
            rw [hmod_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_x,
              Option.getD_some,
              hx_get]
        · omega
      simp only [Finset.mem_insert] at hv_m
      rcases hv_m with rfl | rfl | hvF
      · exact Or.inl (hextract i_u hi_u u_val hget_u hc'A)
      · exact Or.inr (hextract i_v hi_v v_val hget_v hc'A)
      · exact (hnotF hvF).elim
    rw [mem_VertexCover_iff_exists_card_le]
    refine ⟨by rw [← Graph.length_distinctVertices]; exact hrp, S', ?_, ?_,
      Finset.card_image_le.trans (by simp)⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have hget : V.getD (uChoice i).val 0 = V[(uChoice i).val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (uChoice i).isLt, Option.getD_some]
      rw [hget]
      exact (Graph.mem_distinctVertices (G := G)).mp (List.getElem_mem (uChoice i).isLt)
    · intro u_val hu v_val hv hadj
      rcases Graph.toSimpleGraph_adj.mp hadj with ⟨hne, he_in | he_in⟩
      · exact hcov_dir u_val v_val hu hv hne
          (List.mem_filter.mpr ⟨VertexCover.mem_declaredEdges.mpr ⟨he_in, hu, hv⟩,
            by simpa using hne⟩)
      · exact (hcov_dir v_val u_val hv hu hne.symm
          (List.mem_filter.mpr ⟨VertexCover.mem_declaredEdges.mpr ⟨he_in, hv, hu⟩,
            by simpa using hne.symm⟩)).symm

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Polynomial-time computability of the main gadget `vcMainGadget a b` for fixed constants
`a b : ℕ`. -/
theorem computableInPolyTime_vcMainGadget (a b : ℕ) :
    ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        vcMainGadget a b x.graph (min x.graph.distinctVertices.length x.k))
      encVertexCoverInstance encEncodedElection := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph)
      encVertexCoverInstance encGraph := encVertexCoverInstance_graph_polyTime id'
  have hK : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.k)
      encVertexCoverInstance encNat := encVertexCoverInstance_k_polyTime id'
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hP : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := (length_list encNat).comp hV
  have hE : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (VertexCover.declaredEdges x.graph).filter (fun e ↦ decide (e.1 ≠ e.2)))
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    refine (filter (test := fun e : ℕ × ℕ ↦ decide (e.1 ≠ e.2)) ?_).comp
      (VertexCover.computableInPolyTime_declaredEdges.comp hG)
    exact decide_not (decide_eq' (fst encNat encNat) (snd encNat encNat))
  unfold vcMainGadget
  have hR : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary := binary_min_unary' hP hK
  have hQ : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        ((VertexCover.declaredEdges x.graph).filter (fun e ↦ decide (e.1 ≠ e.2))).length)
      encVertexCoverInstance encUnary := (length_list (encPair encNat encNat)).comp hE
  have hS : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length + a - 2)
      encVertexCoverInstance encUnary :=
    unary_sub' (unary_add' hP (const a)) (const 2)
  have hRP : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        min x.graph.distinctVertices.length x.k * x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := unary_mul' hR hP
  have hM : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (x.graph.distinctVertices.length + a - 2) +
          min x.graph.distinctVertices.length x.k * x.graph.distinctVertices.length +
          ((VertexCover.declaredEdges x.graph).filter (fun e ↦ decide (e.1 ≠ e.2))).length)
      encVertexCoverInstance encUnary := unary_add' (unary_add' hS hRP) hQ
  have hK_out : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (x.graph.distinctVertices.length + a - 2) + min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encNat :=
    unary_to_binary.comp (unary_add' hS hR)
  have hBV : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (List.range x.graph.distinctVertices.length).map (fun u ↦
          List.replicate (x.graph.distinctVertices.length + a - 2) false ++
            (List.range (min x.graph.distinctVertices.length x.k)).flatMap
              (fun _ ↦ (List.range x.graph.distinctVertices.length).map
                (fun u' ↦ decide (u' = u))) ++
            ((VertexCover.declaredEdges x.graph).filter (fun e ↦ decide (e.1 ≠ e.2))).map
              (fun e ↦ decide (e.1 = x.graph.distinctVertices.getD u 0) ||
                decide (e.2 = x.graph.distinctVertices.getD u 0))))
      encVertexCoverInstance (encList encBits) := by
    refine mapWithInput (range.comp hP) ?_
    have hp1 : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          List.replicate (p.1.graph.distinctVertices.length + a - 2) false)
        (encPair encVertexCoverInstance encUnary) encBits :=
      (bits_encList_polyTime encBool).2.comp (replicate (hS.comp (fst _ _)) (const false))
    have hp2 : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          (List.range (min p.1.graph.distinctVertices.length p.1.k)).flatMap
            (fun _ ↦ (List.range p.1.graph.distinctVertices.length).map
              (fun u' ↦ decide (u' = p.2))))
        (encPair encVertexCoverInstance encUnary) encBits := by
      refine (bits_encList_polyTime encBool).2.comp ?_
      refine flatMapWithInput (range.comp (hR.comp (fst _ _))) ?_
      refine mapWithInput (range.comp ((hP.comp (fst _ _)).comp (fst _ _))) ?_
      have h1 : ComputableInPolyTime
          (fun r : ((VertexCoverInstance × ℕ) × ℕ) × ℕ ↦ r.2)
          (encPair (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary)
          encUnary := snd _ _
      have h2 : ComputableInPolyTime
          (fun r : ((VertexCoverInstance × ℕ) × ℕ) × ℕ ↦ r.1.1.2)
          (encPair (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary)
          encUnary := ((snd _ _).comp (fst _ _)).comp (fst _ _)
      exact decide_eq' h1 h2
    have hp3 : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          ((VertexCover.declaredEdges p.1.graph).filter (fun e ↦ decide (e.1 ≠ e.2))).map
            (fun e ↦ decide (e.1 = p.1.graph.distinctVertices.getD p.2 0) ||
              decide (e.2 = p.1.graph.distinctVertices.getD p.2 0)))
        (encPair encVertexCoverInstance encUnary) encBits := by
      refine (bits_encList_polyTime encBool).2.comp ?_
      refine mapWithInput (hE.comp (fst _ _)) ?_
      have hvu : ComputableInPolyTime
          (fun q : (VertexCoverInstance × ℕ) × (ℕ × ℕ) ↦
            q.1.1.graph.distinctVertices.getD q.1.2 0)
          (encPair (encPair encVertexCoverInstance encUnary) (encPair encNat encNat)) encNat :=
        listGetDWithInput ((hV.comp (fst _ _)).comp (fst _ _)) ((snd _ _).comp (fst _ _)) 0
      exact bool_or' (decide_eq' ((fst encNat encNat).comp (snd _ _)) hvu)
        (decide_eq' ((snd encNat encNat).comp (snd _ _)) hvu)
    exact bitsAppend (bitsAppend hp1 hp2) hp3
  have hBX : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (List.range (x.graph.distinctVertices.length + a - 2)).flatMap (fun i ↦
          List.replicate a ((List.range (x.graph.distinctVertices.length + a - 2)).map
            (fun j ↦ decide (j = i)) ++
            List.replicate (min x.graph.distinctVertices.length x.k *
              x.graph.distinctVertices.length +
              ((VertexCover.declaredEdges x.graph).filter (fun e ↦ decide (e.1 ≠ e.2))).length)
              false)))
      encVertexCoverInstance (encList encBits) := by
    refine flatMapWithInput (range.comp hS) ?_
    refine replicate (const a) ?_
    have hl : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          (List.range (p.1.graph.distinctVertices.length + a - 2)).map
            (fun j ↦ decide (j = p.2)))
        (encPair encVertexCoverInstance encUnary) encBits := by
      refine (bits_encList_polyTime encBool).2.comp ?_
      refine mapWithInput (range.comp (hS.comp (fst _ _))) ?_
      exact decide_eq' (snd (encPair encVertexCoverInstance encUnary) encUnary)
        ((snd _ _).comp (fst _ _))
    have hr : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          List.replicate (min p.1.graph.distinctVertices.length p.1.k *
            p.1.graph.distinctVertices.length +
            ((VertexCover.declaredEdges p.1.graph).filter (fun e ↦ decide (e.1 ≠ e.2))).length)
            false)
        (encPair encVertexCoverInstance encUnary) encBits :=
      (bits_encList_polyTime encBool).2.comp
        (replicate (unary_add' (hRP.comp (fst _ _)) (hQ.comp (fst _ _))) (const false))
    exact bitsAppend hl hr
  have hBY : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (List.range (min x.graph.distinctVertices.length x.k)).flatMap (fun i ↦
          List.replicate a (List.replicate (x.graph.distinctVertices.length + a - 2) false ++
            (List.range (min x.graph.distinctVertices.length x.k)).flatMap
              (fun i' ↦ List.replicate x.graph.distinctVertices.length (decide (i' = i))) ++
            List.replicate ((VertexCover.declaredEdges x.graph).filter
              (fun e ↦ decide (e.1 ≠ e.2))).length false)))
      encVertexCoverInstance (encList encBits) := by
    refine flatMapWithInput (range.comp hR) ?_
    refine replicate (const a) ?_
    have hp1 : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          List.replicate (p.1.graph.distinctVertices.length + a - 2) false)
        (encPair encVertexCoverInstance encUnary) encBits :=
      (bits_encList_polyTime encBool).2.comp (replicate (hS.comp (fst _ _)) (const false))
    have hp2 : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          (List.range (min p.1.graph.distinctVertices.length p.1.k)).flatMap
            (fun i' ↦ List.replicate p.1.graph.distinctVertices.length (decide (i' = p.2))))
        (encPair encVertexCoverInstance encUnary) encBits := by
      refine (bits_encList_polyTime encBool).2.comp ?_
      refine flatMapWithInput (range.comp (hR.comp (fst _ _))) ?_
      exact replicate ((hP.comp (fst _ _)).comp (fst _ _))
        (decide_eq' (snd (encPair encVertexCoverInstance encUnary) encUnary)
          ((snd _ _).comp (fst _ _)))
    have hp3 : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          List.replicate ((VertexCover.declaredEdges p.1.graph).filter
            (fun e ↦ decide (e.1 ≠ e.2))).length false)
        (encPair encVertexCoverInstance encUnary) encBits :=
      (bits_encList_polyTime encBool).2.comp (replicate (hQ.comp (fst _ _)) (const false))
    exact bitsAppend (bitsAppend hp1 hp2) hp3
  have hBF : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        List.replicate (a - 2) (List.replicate
          ((x.graph.distinctVertices.length + a - 2) +
            min x.graph.distinctVertices.length x.k * x.graph.distinctVertices.length) false ++
          List.replicate ((VertexCover.declaredEdges x.graph).filter
            (fun e ↦ decide (e.1 ≠ e.2))).length true))
      encVertexCoverInstance (encList encBits) :=
    replicate (const (a - 2)) (bitsAppend
      ((bits_encList_polyTime encBool).2.comp (replicate (unary_add' hS hRP) (const false)))
      ((bits_encList_polyTime encBool).2.comp (replicate hQ (const true))))
  have hBZ : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        List.replicate ((b - a - 1) * (x.graph.distinctVertices.length + a - 2) +
          min x.graph.distinctVertices.length x.k * (b - a))
          (List.replicate ((x.graph.distinctVertices.length + a - 2) +
            min x.graph.distinctVertices.length x.k * x.graph.distinctVertices.length +
            ((VertexCover.declaredEdges x.graph).filter (fun e ↦ decide (e.1 ≠ e.2))).length)
            false))
      encVertexCoverInstance (encList encBits) :=
    replicate (unary_add' (unary_mul' (const (b - a - 1)) hS) (unary_mul' hR (const (b - a))))
      ((bits_encList_polyTime encBool).2.comp (replicate hM (const false)))
  have hApp (f g : VertexCoverInstance → List (List Bool))
      (hf : ComputableInPolyTime f encVertexCoverInstance (encList encBits))
      (hg : ComputableInPolyTime g encVertexCoverInstance (encList encBits)) :
      ComputableInPolyTime (fun x ↦ f x ++ g x) encVertexCoverInstance (encList encBits) :=
    (listAppend encBits).comp
      (ComputableInPolyTime.pair (enc₁ := encList encBits) (enc₂ := encList encBits) hf hg)
  have hBallots := hApp _ _ (hApp _ _ (hApp _ _ (hApp _ _ hBV hBX) hBY) hBF) hBZ
  exact encEncodedElection_mk_polyTime hM hBallots hK_out

end Papers.arxiv_2510_19620
