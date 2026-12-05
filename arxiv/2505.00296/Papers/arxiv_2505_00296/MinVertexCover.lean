module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

import Papers.arxiv_2505_00296.ExactUtils
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Bounded-Search-Tree Minimum Vertex Cover (`2^k · n^{O(1)}`)

This module implements an iterative-deepening `2^k` bounded-search-tree procedure finding a minimum
vertex cover of `x.graph` using an explicit DFS stack of depth at most `n + 1`, used as Phase 1 of
Theorem 7 (`VertexCoverXP.lean`) so that Theorem 7 runs unconditionally on `GHAInstance` without
requiring a vertex cover `S` to be supplied in the input.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM

/-! ## Minimum Vertex Cover Number -/

/-- The minimum vertex cover number `τ(G)` of a finite simple graph `G` on `Fin n`. -/
noncomputable def minVertexCoverNum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact Nat.find (⟨n, Finset.univ, fun _ _ _ => Or.inl (Finset.mem_univ _), by simp⟩ :
    ∃ k, ∃ S : Finset (Fin n), G.IsVertexCover (S : Set (Fin n)) ∧ S.card = k)

theorem minVertexCoverNum_le {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : G.IsVertexCover (S : Set (Fin n))) : minVertexCoverNum G ≤ S.card := by
  classical
  unfold minVertexCoverNum
  exact Nat.find_min' _ ⟨S, hS, rfl⟩

theorem exists_vertexCover_card_eq_min {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ S : Finset (Fin n), G.IsVertexCover (S : Set (Fin n)) ∧ S.card = minVertexCoverNum G := by
  classical
  unfold minVertexCoverNum
  exact Nat.find_spec
    (⟨n, Finset.univ, fun _ _ _ => Or.inl (Finset.mem_univ _), by simp⟩ :
      ∃ k, ∃ S : Finset (Fin n), G.IsVertexCover (S : Set (Fin n)) ∧ S.card = k)

theorem minVertexCoverNum_le_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    minVertexCoverNum G ≤ n := by
  have h := minVertexCoverNum_le (G := G) (S := Finset.univ)
    (fun _ _ _ => Or.inl (Finset.mem_univ _))
  simpa using h

/-- Predicate for a `List ℕ` representing a duplicate-free vertex cover of `x.graph`. -/
@[expose] def ValidVertexCoverList (x : GHAInstance) (S : List ℕ) : Prop :=
  (∀ v ∈ S, v < x.numAgents) ∧ S.Nodup ∧
    ∀ u v : Fin x.numAgents, x.graph.Adj u v → u.val ∈ S ∨ v.val ∈ S

/-! ## Bounded-Search-Tree DFS Stack -/

/-- All ordered edges `(u, v)` of `raw` with neither endpoint in `S`. -/
@[expose] def rawUncoveredEdges (raw : GHAInstance.RawGHA) (S : List ℕ) : List (ℕ × ℕ) :=
  let n := raw.1.1
  let adjB := raw.2.1
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      adjB.getD (u * n + v) false &&
      !(S.any fun s => decide (s = u)) &&
      !(S.any fun s => decide (s = v))).map fun v => (u, v)

/-- First uncovered edge `(u, v)` of `raw` outside `S`, or `none` if `S` covers all edges. -/
@[expose] def firstUncoveredEdge (raw : GHAInstance.RawGHA) (S : List ℕ) : Option (ℕ × ℕ) :=
  let es := rawUncoveredEdges raw S
  if es.isEmpty then none else some (es.getD 0 (0, 0))

/-- Recursive specification of the depth-`b` vertex-cover search tree starting from `S`. -/
@[expose] def vcTreeRes (raw : GHAInstance.RawGHA) (S : List ℕ) : ℕ → Option (List ℕ)
  | 0 => if (firstUncoveredEdge raw S).isNone then some S else none
  | b + 1 =>
    match firstUncoveredEdge raw S with
    | none => some S
    | some (u, v) =>
      match vcTreeRes raw (u :: S) b with
      | some S₁ => some S₁
      | none => vcTreeRes raw (v :: S) b

/-- Exact number of stack pops performed by DFS simulating `vcTreeRes raw S b`. -/
@[expose] def vcTreeSteps (raw : GHAInstance.RawGHA) (S : List ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 =>
    match firstUncoveredEdge raw S with
    | none => 1
    | some (u, v) =>
      match vcTreeRes raw (u :: S) b with
      | some _ => 1 + vcTreeSteps raw (u :: S) b
      | none => 1 + vcTreeSteps raw (u :: S) b + vcTreeSteps raw (v :: S) b

theorem vcTreeSteps_le (raw : GHAInstance.RawGHA) (S : List ℕ) (b : ℕ) :
    vcTreeSteps raw S b + 1 ≤ 2 ^ (b + 1) := by
  induction b generalizing S with
  | zero => simp [vcTreeSteps]
  | succ b ih =>
    unfold vcTreeSteps
    have h0 : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by ring
    cases h : firstUncoveredEdge raw S with
    | none => dsimp only; omega
    | some e =>
      dsimp only
      cases vcTreeRes raw (e.1 :: S) b with
      | some _ =>
        dsimp only
        have h1 := ih (e.1 :: S)
        omega
      | none =>
        dsimp only
        have h1 := ih (e.1 :: S)
        have h2 := ih (e.2 :: S)
        omega

/-- State of Phase 1 (iterative-deepening DFS for minimum vertex cover):
`(budget d, DFS stack, found cover)`. -/
abbrev VCPhase1State := ℕ × List (List ℕ × ℕ) × Option (List ℕ)

/-- One step of iterative-deepening vertex-cover search on `raw`. -/
@[expose] def vcPhase1Step (raw : GHAInstance.RawGHA) (st : VCPhase1State) : VCPhase1State :=
  let d := st.1
  let stack := st.2.1
  let found := st.2.2
  found.elim
    (if stack.isEmpty then (d + 1, [([], d + 1)], none)
     else
       let top := stack.getD 0 ([], 0)
       let rest := stack.drop 1
       let S := top.1
       let b := top.2
       (firstUncoveredEdge raw S).elim
         (d, rest, some S)
         (fun e =>
           if decide (b = 0) then (d, rest, none)
           else (d, (e.1 :: S, b - 1) :: (e.2 :: S, b - 1) :: rest, none)))
    (fun S => (d, stack, some S))

/-! ## Correctness of `firstUncoveredEdge`, `vcTreeRes`, and `vcPhase1Step` -/

private theorem mem_rawUncoveredEdges_iff (x : GHAInstance) (S : List ℕ) (e : ℕ × ℕ) :
    e ∈ rawUncoveredEdges x.toRaw S ↔
      ∃ h1 : e.1 < x.numAgents, ∃ h2 : e.2 < x.numAgents,
        x.graph.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ ∧ e.1 ∉ S ∧ e.2 ∉ S := by
  unfold rawUncoveredEdges
  simp only [GHAInstance.toRaw_eq]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, ⟨hadj, hnu⟩, hnv⟩, rfl⟩
    refine ⟨hu, hv, ?_, fun h => hnu u h rfl, fun h => hnv v h rfl⟩
    change x.adj ⟨u, hu⟩ ⟨v, hv⟩ = true
    rw [← x.getD_adjBits ⟨u, hu⟩ ⟨v, hv⟩]
    exact hadj
  · rintro ⟨h1, h2, hadj, hnu, hnv⟩
    refine ⟨e.1, h1, e.2, ⟨h2, ⟨?_, fun s hs heq => hnu (heq ▸ hs)⟩,
      fun s hs heq => hnv (heq ▸ hs)⟩, rfl⟩
    rw [x.getD_adjBits ⟨e.1, h1⟩ ⟨e.2, h2⟩]
    exact hadj

private theorem firstUncoveredEdge_none_iff (x : GHAInstance) (S : List ℕ) :
    firstUncoveredEdge x.toRaw S = none ↔
      ∀ u v : Fin x.numAgents, x.graph.Adj u v → u.val ∈ S ∨ v.val ∈ S := by
  unfold firstUncoveredEdge
  dsimp only
  split_ifs with h
  · simp only [true_iff]
    have hnil : rawUncoveredEdges x.toRaw S = [] := List.isEmpty_iff.mp h
    intro u v hadj
    by_contra hnot
    push Not at hnot
    have hmem : (u.val, v.val) ∈ rawUncoveredEdges x.toRaw S :=
      (mem_rawUncoveredEdges_iff x S (u.val, v.val)).mpr ⟨u.isLt, v.isLt, hadj, hnot.1, hnot.2⟩
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  · simp only [false_iff]
    have hne : rawUncoveredEdges x.toRaw S ≠ [] := by
      intro hem; exact h (List.isEmpty_iff.mpr hem)
    have hpos : 0 < (rawUncoveredEdges x.toRaw S).length := List.length_pos_of_ne_nil hne
    have hmem := List.getElem_mem hpos
    obtain ⟨h1, h2, hadj, hnu, hnv⟩ := (mem_rawUncoveredEdges_iff x S _).mp hmem
    intro hall
    rcases hall ⟨_, h1⟩ ⟨_, h2⟩ hadj with hu | hv
    · exact hnu hu
    · exact hnv hv

private theorem firstUncoveredEdge_some_spec (x : GHAInstance) (S : List ℕ) (e : ℕ × ℕ)
    (he : firstUncoveredEdge x.toRaw S = some e) :
    ∃ h1 : e.1 < x.numAgents, ∃ h2 : e.2 < x.numAgents,
      x.graph.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ ∧ e.1 ∉ S ∧ e.2 ∉ S := by
  unfold firstUncoveredEdge at he
  dsimp only at he
  split_ifs at he with h
  simp only [Option.some.injEq] at he
  have hne : rawUncoveredEdges x.toRaw S ≠ [] := fun hem => h (List.isEmpty_iff.mpr hem)
  have hpos : 0 < (rawUncoveredEdges x.toRaw S).length := List.length_pos_of_ne_nil hne
  rw [List.getD_eq_getElem _ _ hpos] at he
  subst he
  exact (mem_rawUncoveredEdges_iff x S _).mp (List.getElem_mem hpos)

theorem vcTreeRes_sound (x : GHAInstance) (b : ℕ) :
    ∀ S : List ℕ, (∀ v ∈ S, v < x.numAgents) → S.Nodup →
      ∀ S' : List ℕ, vcTreeRes x.toRaw S b = some S' →
        ValidVertexCoverList x S' ∧ S'.length ≤ S.length + b := by
  induction b with
  | zero =>
    intro S hlt hnod S' hres
    simp only [vcTreeRes] at hres
    split_ifs at hres with hnone
    simp only [Option.some.injEq] at hres
    subst hres
    have hcov := (firstUncoveredEdge_none_iff x S).mp (Option.isNone_iff_eq_none.mp hnone)
    exact ⟨⟨hlt, hnod, hcov⟩, le_rfl⟩
  | succ b ih =>
    intro S hlt hnod S' hres
    simp only [vcTreeRes] at hres
    cases hedge : firstUncoveredEdge x.toRaw S with
    | none =>
      rw [hedge] at hres
      simp only [Option.some.injEq] at hres
      subst hres
      exact ⟨⟨hlt, hnod, (firstUncoveredEdge_none_iff x S).mp hedge⟩, by omega⟩
    | some e =>
      rw [hedge] at hres
      obtain ⟨h1, h2, _, hnu, hnv⟩ := firstUncoveredEdge_some_spec x S e hedge
      have hlt1 : ∀ v ∈ e.1 :: S, v < x.numAgents :=
        fun v hv => (List.mem_cons.mp hv).elim (· ▸ h1) (hlt v)
      have hnod1 : (e.1 :: S).Nodup := List.nodup_cons.mpr ⟨hnu, hnod⟩
      cases hleft : vcTreeRes x.toRaw (e.1 :: S) b with
      | some S₁ =>
        simp only [hleft, Option.some.injEq] at hres
        subst hres
        obtain ⟨hv, hlen⟩ := ih (e.1 :: S) hlt1 hnod1 S₁ hleft
        exact ⟨hv, by simp only [List.length_cons] at hlen; omega⟩
      | none =>
        simp only [hleft] at hres
        have hlt2 : ∀ v ∈ e.2 :: S, v < x.numAgents :=
          fun v hv => (List.mem_cons.mp hv).elim (· ▸ h2) (hlt v)
        have hnod2 : (e.2 :: S).Nodup := List.nodup_cons.mpr ⟨hnv, hnod⟩
        obtain ⟨hv, hlen⟩ := ih (e.2 :: S) hlt2 hnod2 S' hres
        exact ⟨hv, by simp only [List.length_cons] at hlen; omega⟩

theorem vcTreeRes_complete (x : GHAInstance) (b : ℕ) :
    ∀ S : List ℕ, S.Nodup → (hlt : ∀ v ∈ S, v < x.numAgents) →
      ∀ T : Finset (Fin x.numAgents),
        x.graph.IsVertexCover (T : Set (Fin x.numAgents)) →
        (∀ v (hv : v ∈ S), (⟨v, hlt v hv⟩ : Fin x.numAgents) ∈ T) →
        T.card ≤ S.length + b →
        (vcTreeRes x.toRaw S b).isSome = true := by
  induction b with
  | zero =>
    intro S hnod hlt T hT hsub hcard
    have hcard_eq : S.length ≤ T.card := by
      let f : Fin S.length → T := fun i =>
        ⟨⟨S[i.val], hlt _ (List.getElem_mem i.isLt)⟩, hsub _ (List.getElem_mem i.isLt)⟩
      have hinj : Function.Injective f := by
        intro i j hij
        have hval : S[i.val] = S[j.val] := Fin.mk.inj (Subtype.ext_iff.mp hij)
        exact List.nodup_iff_injective_getElem.mp hnod hval
      simpa using Fintype.card_le_of_injective f hinj
    have hmem_iff : ∀ u : Fin x.numAgents, u ∈ T → u.val ∈ S := by
      let Sfin : Finset (Fin x.numAgents) := Finset.univ.filter fun u => u.val ∈ S
      have hSfin_sub : Sfin ⊆ T := by
        intro u hu
        have hm : u.val ∈ S := (Finset.mem_filter.mp hu).2
        exact hsub u.val hm
      have hSfin_card : Sfin.card = S.length := by
        rw [← List.toFinset_card_of_nodup hnod]
        refine Finset.card_bij (fun (u : Fin x.numAgents) _ => u.val) ?_
          (fun _ _ _ _ h => Fin.ext h) ?_
        · intro u hu; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
        · intro v hv
          have hvS : v ∈ S := List.mem_toFinset.mp hv
          exact ⟨⟨v, hlt v hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩, rfl⟩
      have hEq : Sfin = T := Finset.eq_of_subset_of_card_le hSfin_sub (by omega)
      intro u hu
      rw [← hEq] at hu
      exact (Finset.mem_filter.mp hu).2
    have hnone : firstUncoveredEdge x.toRaw S = none := by
      rw [firstUncoveredEdge_none_iff]
      intro u v hadj
      rcases hT hadj with hu | hv
      · exact Or.inl (hmem_iff u hu)
      · exact Or.inr (hmem_iff v hv)
    simp [vcTreeRes, hnone]
  | succ b ih =>
    intro S hnod hlt T hT hsub hcard
    unfold vcTreeRes
    cases hedge : firstUncoveredEdge x.toRaw S with
    | none => simp
    | some e =>
      dsimp only
      obtain ⟨h1, h2, hadj, hnu, hnv⟩ := firstUncoveredEdge_some_spec x S e hedge
      cases hleft : vcTreeRes x.toRaw (e.1 :: S) b with
      | some S₁ => simp
      | none =>
        dsimp only
        rcases hT hadj with huT | hvT
        · exfalso
          have hlt1 : ∀ v ∈ e.1 :: S, v < x.numAgents :=
            fun v hv => (List.mem_cons.mp hv).elim (· ▸ h1) (hlt v)
          have hsub1 : ∀ v (hv : v ∈ e.1 :: S), (⟨v, hlt1 v hv⟩ : Fin x.numAgents) ∈ T := by
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact huT
            · exact hsub v hv'
          have hsome := ih (e.1 :: S) (List.nodup_cons.mpr ⟨hnu, hnod⟩) hlt1 T hT hsub1 (by
            simp only [List.length_cons]; omega)
          rw [hleft] at hsome
          simp at hsome
        · have hlt2 : ∀ v ∈ e.2 :: S, v < x.numAgents :=
            fun v hv => (List.mem_cons.mp hv).elim (· ▸ h2) (hlt v)
          have hsub2 : ∀ v (hv : v ∈ e.2 :: S), (⟨v, hlt2 v hv⟩ : Fin x.numAgents) ∈ T := by
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hvT
            · exact hsub v hv'
          exact ih (e.2 :: S) (List.nodup_cons.mpr ⟨hnv, hnod⟩) hlt2 T hT hsub2 (by
            simp only [List.length_cons]; omega)

/-- Exact DFS stack simulation of `vcTreeRes raw S b`, simultaneously tracking stack bounds. -/
theorem vcPhase1Step_tree_sim (x : GHAInstance) (d : ℕ) (b : ℕ) :
    ∀ (S : List ℕ) (rest : List (List ℕ × ℕ)),
      (∀ v ∈ S, v < x.numAgents) →
      (∀ f ∈ rest, (∀ v ∈ f.1, v < x.numAgents) ∧ f.1.length + f.2 ≤ d) →
      S.length + b ≤ d →
      (match vcTreeRes x.toRaw S b with
       | some S' =>
         ∃ stRest, (vcPhase1Step x.toRaw)^[vcTreeSteps x.toRaw S b] (d, (S, b) :: rest, none) =
           (d, stRest, some S')
       | none =>
         (vcPhase1Step x.toRaw)^[vcTreeSteps x.toRaw S b] (d, (S, b) :: rest, none) =
           (d, rest, none)) ∧
      (∀ j < vcTreeSteps x.toRaw S b,
        let st := (vcPhase1Step x.toRaw)^[j] (d, (S, b) :: rest, none)
        st.1 = d ∧ st.2.2 = none ∧ st.2.1.length ≤ rest.length + b + 1 ∧
        ∀ f ∈ st.2.1, (∀ v ∈ f.1, v < x.numAgents) ∧ f.1.length + f.2 ≤ d) := by
  induction b with
  | zero =>
    intro S rest hS hrest hSb
    have hj0 : ∀ j < vcTreeSteps x.toRaw S 0, j = 0 := fun j hj => by
      simp only [vcTreeSteps] at hj; omega
    constructor
    · simp only [vcTreeSteps, Function.iterate_one, vcPhase1Step, Option.elim_none,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
        List.drop_succ_cons, List.drop_zero, vcTreeRes]
      cases h : firstUncoveredEdge x.toRaw S with
      | none => exact ⟨rest, rfl⟩
      | some e => simp
    · intro j hj
      rw [hj0 j hj]
      refine ⟨rfl, rfl, by simp, fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact ⟨hS, hSb⟩
      · exact hrest f hf'
  | succ b ih =>
    intro S rest hS hrest hSb
    cases hedge : firstUncoveredEdge x.toRaw S with
    | none =>
      have hsteps : vcTreeSteps x.toRaw S (b + 1) = 1 := by simp [vcTreeSteps, hedge]
      have hres : vcTreeRes x.toRaw S (b + 1) = some S := by simp [vcTreeRes, hedge]
      rw [hres, hsteps]
      refine ⟨⟨rest, ?_⟩, fun j hj => ?_⟩
      · simp [vcPhase1Step, hedge]
      · have hj0 : j = 0 := by omega
        subst hj0
        refine ⟨rfl, rfl, by simp only [Function.iterate_zero, id_eq, List.length_cons]; omega,
          fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨hS, hSb⟩
        · exact hrest f hf'
    | some e =>
      obtain ⟨h1, h2, _, _, _⟩ := firstUncoveredEdge_some_spec x S e hedge
      have hS1 : ∀ v ∈ e.1 :: S, v < x.numAgents :=
        fun v hv => (List.mem_cons.mp hv).elim (· ▸ h1) (hS v)
      have hS2 : ∀ v ∈ e.2 :: S, v < x.numAgents :=
        fun v hv => (List.mem_cons.mp hv).elim (· ▸ h2) (hS v)
      have hSb1 : (e.1 :: S).length + b ≤ d := by simp only [List.length_cons]; omega
      have hSb2 : (e.2 :: S).length + b ≤ d := by simp only [List.length_cons]; omega
      have hrest2 : ∀ f ∈ (e.2 :: S, b) :: rest,
          (∀ v ∈ f.1, v < x.numAgents) ∧ f.1.length + f.2 ≤ d := fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨hS2, hSb2⟩
        · exact hrest f hf'
      have hstep1 : vcPhase1Step x.toRaw (d, (S, b + 1) :: rest, none) =
          (d, (e.1 :: S, b) :: (e.2 :: S, b) :: rest, none) := by
        simp [vcPhase1Step, hedge]
      obtain ⟨hleft_end, hleft_mid⟩ := ih (e.1 :: S) ((e.2 :: S, b) :: rest) hS1 hrest2 hSb1
      cases hleft : vcTreeRes x.toRaw (e.1 :: S) b with
      | some S₁ =>
        rw [hleft] at hleft_end
        have hsteps : vcTreeSteps x.toRaw S (b + 1) = 1 + vcTreeSteps x.toRaw (e.1 :: S) b := by
          simp [vcTreeSteps, hedge, hleft]
        have hres : vcTreeRes x.toRaw S (b + 1) = some S₁ := by simp [vcTreeRes, hedge, hleft]
        rw [hres, hsteps]
        refine ⟨?_, fun j hj => ?_⟩
        · obtain ⟨stR, hstR⟩ := hleft_end
          refine ⟨stR, ?_⟩
          rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, hstep1, hstR]
        · cases j with
          | zero =>
            refine ⟨rfl, rfl, by simp only [Function.iterate_zero, id_eq, List.length_cons]; omega,
              fun f hf => ?_⟩
            rcases List.mem_cons.mp hf with rfl | hf'
            · exact ⟨hS, hSb⟩
            · exact hrest f hf'
          | succ j' =>
            rw [Function.iterate_succ_apply, hstep1]
            have hm := hleft_mid j' (by omega)
            simp only [List.length_cons] at hm ⊢
            exact ⟨hm.1, hm.2.1, by omega, hm.2.2.2⟩
      | none =>
        rw [hleft] at hleft_end
        obtain ⟨hright_end, hright_mid⟩ := ih (e.2 :: S) rest hS2 hrest hSb2
        have hsteps : vcTreeSteps x.toRaw S (b + 1) =
            1 + vcTreeSteps x.toRaw (e.1 :: S) b + vcTreeSteps x.toRaw (e.2 :: S) b := by
          simp [vcTreeSteps, hedge, hleft]
        have hres : vcTreeRes x.toRaw S (b + 1) = vcTreeRes x.toRaw (e.2 :: S) b := by
          simp [vcTreeRes, hedge, hleft]
        rw [hres, hsteps]
        refine ⟨?_, fun j hj => ?_⟩
        · have hcomp : (vcPhase1Step x.toRaw)^[1 + vcTreeSteps x.toRaw (e.1 :: S) b +
              vcTreeSteps x.toRaw (e.2 :: S) b] (d, (S, b + 1) :: rest, none) =
            (vcPhase1Step x.toRaw)^[vcTreeSteps x.toRaw (e.2 :: S) b]
              (d, (e.2 :: S, b) :: rest, none) := by
            rw [Nat.add_comm (1 + _) _, Function.iterate_add_apply,
              Nat.add_comm 1 _, Function.iterate_add_apply, Function.iterate_one, hstep1, hleft_end]
          rw [hcomp]
          exact hright_end
        · cases j with
          | zero =>
            refine ⟨rfl, rfl, by simp only [Function.iterate_zero, id_eq, List.length_cons]; omega,
              fun f hf => ?_⟩
            rcases List.mem_cons.mp hf with rfl | hf'
            · exact ⟨hS, hSb⟩
            · exact hrest f hf'
          | succ j' =>
            by_cases hj1 : j' < vcTreeSteps x.toRaw (e.1 :: S) b
            · rw [Function.iterate_succ_apply, hstep1]
              have hm := hleft_mid j' hj1
              simp only [List.length_cons] at hm ⊢
              exact ⟨hm.1, hm.2.1, by omega, hm.2.2.2⟩
            · have hsplit : j' + 1 = (j' - vcTreeSteps x.toRaw (e.1 :: S) b) +
                  (vcTreeSteps x.toRaw (e.1 :: S) b + 1) := by omega
              rw [hsplit, Function.iterate_add_apply, Function.iterate_succ_apply,
                hstep1, hleft_end]
              have hm := hright_mid (j' - vcTreeSteps x.toRaw (e.1 :: S) b) (by omega)
              exact ⟨hm.1, hm.2.1, by omega, hm.2.2.2⟩

/-- Number of Phase 1 steps needed to reach budget `d` (assuming all budgets `< d` failed). -/
@[expose] def vcPhase1BudgetSteps (raw : GHAInstance.RawGHA) : ℕ → ℕ
  | 0 => 0
  | d + 1 => vcPhase1BudgetSteps raw d + (vcTreeSteps raw [] d + 1)

/-- Total Phase 1 steps for `x`: runs budgets `0, ..., k* - 1` (all failing) and then succeeds at
budget `k* = minVertexCoverNum x.graph`. -/
noncomputable def vcPhase1TotalSteps (x : GHAInstance) : ℕ :=
  vcPhase1BudgetSteps x.toRaw (minVertexCoverNum x.graph) +
    vcTreeSteps x.toRaw [] (minVertexCoverNum x.graph)

theorem vcPhase1TotalSteps_le (x : GHAInstance) :
    vcPhase1TotalSteps x ≤ 4 * 2 ^ minVertexCoverNum x.graph := by
  have hbud : ∀ d : ℕ, vcPhase1BudgetSteps x.toRaw d ≤ 2 * 2 ^ d := by
    intro d
    induction d with
    | zero => simp [vcPhase1BudgetSteps]
    | succ d ih =>
      unfold vcPhase1BudgetSteps
      have ht := vcTreeSteps_le x.toRaw [] d
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
  unfold vcPhase1TotalSteps
  have h1 := hbud (minVertexCoverNum x.graph)
  have h2 := vcTreeSteps_le x.toRaw [] (minVertexCoverNum x.graph)
  have hpow : 2 ^ (minVertexCoverNum x.graph + 1) = 2 * 2 ^ minVertexCoverNum x.graph := by ring
  omega

/-- Full Phase 1 execution theorem: running `vcPhase1Step x.toRaw` for `vcPhase1TotalSteps x`
steps from `(0, [([], 0)], none)` finds a minimum vertex cover `S*` of length
`minVertexCoverNum x.graph`, while staying `found = none` and bounded at all earlier steps. -/
theorem vcPhase1_correct (x : GHAInstance) :
    ∃ Sstar : List ℕ, ∃ stRest : List (List ℕ × ℕ),
      ValidVertexCoverList x Sstar ∧
      Sstar.length = minVertexCoverNum x.graph ∧
      (vcPhase1Step x.toRaw)^[vcPhase1TotalSteps x] (0, [([], 0)], none) =
        (minVertexCoverNum x.graph, stRest, some Sstar) ∧
      (∀ j < vcPhase1TotalSteps x,
        let st := (vcPhase1Step x.toRaw)^[j] (0, [([], 0)], none)
        st.1 ≤ minVertexCoverNum x.graph ∧ st.2.2 = none ∧
        st.2.1.length ≤ minVertexCoverNum x.graph + 1 ∧
        ∀ f ∈ st.2.1, (∀ v ∈ f.1, v < x.numAgents) ∧
          f.1.length + f.2 ≤ minVertexCoverNum x.graph) := by
  set k := minVertexCoverNum x.graph
  have hfail : ∀ d < k, vcTreeRes x.toRaw [] d = none := by
    intro d hdk
    cases hres : vcTreeRes x.toRaw [] d with
    | none => rfl
    | some S' =>
      obtain ⟨hval, hlen⟩ := vcTreeRes_sound x d [] (by simp) List.nodup_nil S' hres
      let Sfin : Finset (Fin x.numAgents) := Finset.univ.filter fun u => u.val ∈ S'
      have hcov : x.graph.IsVertexCover (Sfin : Set (Fin x.numAgents)) := by
        intro u v hadj
        rcases hval.2.2 u v hadj with hu | hv
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      have hcard : Sfin.card ≤ S'.length := by
        rw [← List.toFinset_card_of_nodup hval.2.1]
        refine Finset.card_le_card_of_injOn (fun u => u.val)
          (fun u hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h => Fin.ext h)
      have hmin := minVertexCoverNum_le hcov
      simp only [List.length_nil, zero_add] at hlen
      omega
  have hprefix : ∀ d ≤ k,
      (vcPhase1Step x.toRaw)^[vcPhase1BudgetSteps x.toRaw d] (0, [([], 0)], none) =
        (d, [([], d)], none) ∧
      (∀ j < vcPhase1BudgetSteps x.toRaw d,
        let st := (vcPhase1Step x.toRaw)^[j] (0, [([], 0)], none)
        st.1 ≤ d ∧ st.2.2 = none ∧ st.2.1.length ≤ d + 1 ∧
        ∀ f ∈ st.2.1, (∀ v ∈ f.1, v < x.numAgents) ∧ f.1.length + f.2 ≤ d) := by
    intro d hdk
    induction d with
    | zero =>
      refine ⟨rfl, fun j hj => by simp [vcPhase1BudgetSteps] at hj⟩
    | succ d ih =>
      obtain ⟨hend, hmid⟩ := ih (by omega)
      have hfd := hfail d (by omega)
      obtain ⟨ht_end, ht_mid⟩ := vcPhase1Step_tree_sim x d d [] [] (by simp) (by simp) (by simp)
      rw [hfd] at ht_end
      have hnext : vcPhase1Step x.toRaw (d, [], none) = (d + 1, [([], d + 1)], none) := by
        simp [vcPhase1Step]
      unfold vcPhase1BudgetSteps
      refine ⟨?_, fun j hj => ?_⟩
      · rw [Nat.add_comm _ (vcTreeSteps _ _ _ + 1), Function.iterate_add_apply, hend,
          Function.iterate_succ_apply', ht_end, hnext]
      · by_cases hj1 : j < vcPhase1BudgetSteps x.toRaw d
        · have hm := hmid j hj1
          exact ⟨by omega, hm.2.1, by omega, fun f hf =>
            ⟨(hm.2.2.2 f hf).1, by have := (hm.2.2.2 f hf).2; omega⟩⟩
        · have hsub : j = (j - vcPhase1BudgetSteps x.toRaw d) + vcPhase1BudgetSteps x.toRaw d := by
            omega
          rw [hsub, Function.iterate_add_apply, hend]
          by_cases hj2 : j - vcPhase1BudgetSteps x.toRaw d < vcTreeSteps x.toRaw [] d
          · have hm := ht_mid _ hj2
            exact ⟨by omega, hm.2.1, by simp only [List.length_nil] at hm; omega,
              fun f hf => ⟨(hm.2.2.2 f hf).1, by have := (hm.2.2.2 f hf).2; omega⟩⟩
          · have heq : j - vcPhase1BudgetSteps x.toRaw d = vcTreeSteps x.toRaw [] d := by omega
            rw [heq, ht_end]
            exact ⟨by omega, rfl, by simp, by simp⟩
  obtain ⟨hpre_end, hpre_mid⟩ := hprefix k le_rfl
  obtain ⟨T, hTcov, hTcard⟩ := exists_vertexCover_card_eq_min x.graph
  have hsome := vcTreeRes_complete x k [] List.nodup_nil (by simp) T hTcov (by simp) (by
    simp only [List.length_nil, zero_add]; exact hTcard.le)
  obtain ⟨Sstar, hSstar⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hval, hlen⟩ := vcTreeRes_sound x k [] (by simp) List.nodup_nil Sstar hSstar
  have hlen_ge : k ≤ Sstar.length := by
    let Sfin : Finset (Fin x.numAgents) := Finset.univ.filter fun u => u.val ∈ Sstar
    have hcov : x.graph.IsVertexCover (Sfin : Set (Fin x.numAgents)) := by
      intro u v hadj
      rcases hval.2.2 u v hadj with hu | hv
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    have hcard : Sfin.card ≤ Sstar.length := by
      rw [← List.toFinset_card_of_nodup hval.2.1]
      refine Finset.card_le_card_of_injOn (fun u => u.val)
        (fun u hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Fin.ext h)
    exact (minVertexCoverNum_le hcov).trans hcard
  have hlen_eq : Sstar.length = k := by simp only [List.length_nil, zero_add] at hlen; omega
  obtain ⟨ht_end, ht_mid⟩ := vcPhase1Step_tree_sim x k k [] [] (by simp) (by simp) (by simp)
  rw [hSstar] at ht_end
  obtain ⟨stRest, hstRest⟩ := ht_end
  refine ⟨Sstar, stRest, hval, hlen_eq, ?_, fun j hj => ?_⟩
  · unfold vcPhase1TotalSteps
    rw [Nat.add_comm, Function.iterate_add_apply, hpre_end, hstRest]
  · by_cases hj1 : j < vcPhase1BudgetSteps x.toRaw k
    · exact hpre_mid j hj1
    · change j < vcPhase1BudgetSteps x.toRaw k + vcTreeSteps x.toRaw [] k at hj
      have hsub : j = (j - vcPhase1BudgetSteps x.toRaw k) + vcPhase1BudgetSteps x.toRaw k := by
        omega
      rw [hsub, Function.iterate_add_apply, hpre_end]
      have hm := ht_mid (j - vcPhase1BudgetSteps x.toRaw k) (by omega)
      simp only [List.length_nil, zero_add] at hm
      exact ⟨by omega, hm.2.1, hm.2.2.1, hm.2.2.2⟩

/-! ## Polynomial-Time Computability of `vcPhase1Step` -/

theorem computableInPolyTime_firstUncoveredEdge :
    ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => firstUncoveredEdge p.1 p.2)
      (encPair GHAInstance.encRawGHA (encList encUnary))
      (encOption (encPair encUnary encUnary)) := by
  let encP := encPair GHAInstance.encRawGHA (encList encUnary)
  have hp_r := ComputableInPolyTime.fst GHAInstance.encRawGHA (encList encUnary)
  have hp_S := ComputableInPolyTime.snd GHAInstance.encRawGHA (encList encUnary)
  have hp_n : ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => p.1.1.1)
      encP encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hp_r
  have hp_adj : ComputableInPolyTime (fun p : GHAInstance.RawGHA × List ℕ => p.1.2.1)
      encP encBits :=
    ((ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits))).comp hp_r
  have hp_nrng := ComputableInPolyTime.range.comp hp_n
  have hes : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × List ℕ => rawUncoveredEdges p.1 p.2)
      encP (encList (encPair encUnary encUnary)) := by
    unfold rawUncoveredEdges
    refine ComputableInPolyTime.flatMapWithInput hp_nrng ?_
    let encPU := encPair encP encUnary
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_u := ComputableInPolyTime.snd encP encUnary
    have hfilt : ComputableInPolyTime
        (fun q : (GHAInstance.RawGHA × List ℕ) × ℕ =>
          (List.range q.1.1.1.1).filter fun v =>
            q.1.1.2.1.getD (q.2 * q.1.1.1.1 + v) false &&
            !(q.1.2.any fun s => decide (s = q.2)) &&
            !(q.1.2.any fun s => decide (s = v)))
        encPU (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hp_nrng.comp hq_p) ?_
      let encPUV := encPair encPU encUnary
      have hw_q := ComputableInPolyTime.fst encPU encUnary
      have hw_v := ComputableInPolyTime.snd encPU encUnary
      have hw_p := hq_p.comp hw_q
      have hw_u := hq_u.comp hw_q
      have hidx := ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp (hw_u.prod (hp_n.comp hw_p))).prod hw_v)
      have hadj := ComputableInPolyTime.bitsGetDWithInput (hp_adj.comp hw_p) hidx false
      have hu_in : ComputableInPolyTime
          (fun w : ((GHAInstance.RawGHA × List ℕ) × ℕ) × ℕ =>
            w.1.1.2.any fun s => decide (s = w.1.2))
          encPUV encBool := by
        refine ComputableInPolyTime.anyWithInput (hp_S.comp hw_p) ?_
        exact ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.snd encPUV encUnary)
          (hw_u.comp (ComputableInPolyTime.fst encPUV encUnary))
      have hv_in : ComputableInPolyTime
          (fun w : ((GHAInstance.RawGHA × List ℕ) × ℕ) × ℕ =>
            w.1.1.2.any fun s => decide (s = w.2))
          encPUV encBool := by
        refine ComputableInPolyTime.anyWithInput (hp_S.comp hw_p) ?_
        exact ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.snd encPUV encUnary)
          (hw_v.comp (ComputableInPolyTime.fst encPUV encUnary))
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hadj (ComputableInPolyTime.bool_not.comp hu_in))
        (ComputableInPolyTime.bool_not.comp hv_in)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (hq_u.comp (ComputableInPolyTime.fst encPU encUnary)).prod
      (ComputableInPolyTime.snd encPU encUnary)
  unfold firstUncoveredEdge
  exact ((ComputableInPolyTime.listIsEmpty' (encPair encUnary encUnary)).comp hes).ite
    (ComputableInPolyTime.const none)
    ((ComputableInPolyTime.optionSome (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.listGetDWithInput hes (ComputableInPolyTime.const 0) (0, 0)))

/-- Canonical encoding of `VCPhase1State`. -/
@[expose] def encVCPhase1State : VCPhase1State ↪ List Bool :=
  encPair encUnary
    (encPair (encList (encPair (encList encUnary) encUnary)) (encOption (encList encUnary)))

theorem encVCPhase1State_eq (st : VCPhase1State) :
    encVCPhase1State st =
      encPair encUnary
        (encPair (encList (encPair (encList encUnary) encUnary)) (encOption (encList encUnary)))
        st :=
  rfl

theorem computableInPolyTime_vcPhase1Step :
    ComputableInPolyTime (fun p : GHAInstance.RawGHA × VCPhase1State => vcPhase1Step p.1 p.2)
      (encPair GHAInstance.encRawGHA encVCPhase1State) encVCPhase1State := by
  let encFrame := encPair (encList encUnary) encUnary
  let encStack := encList encFrame
  let encP := encPair GHAInstance.encRawGHA encVCPhase1State
  have hp_r := ComputableInPolyTime.fst GHAInstance.encRawGHA encVCPhase1State
  have hp_st := ComputableInPolyTime.snd GHAInstance.encRawGHA encVCPhase1State
  have hp_d : ComputableInPolyTime (fun p : GHAInstance.RawGHA × VCPhase1State => p.2.1)
      encP encUnary := (ComputableInPolyTime.fst encUnary _).comp hp_st
  have hp_stk : ComputableInPolyTime (fun p : GHAInstance.RawGHA × VCPhase1State => p.2.2.1)
      encP encStack :=
    ((ComputableInPolyTime.fst encStack _).comp (ComputableInPolyTime.snd encUnary _)).comp hp_st
  have hp_found : ComputableInPolyTime (fun p : GHAInstance.RawGHA × VCPhase1State => p.2.2.2)
      encP (encOption (encList encUnary)) :=
    ((ComputableInPolyTime.snd encStack _).comp (ComputableInPolyTime.snd encUnary _)).comp hp_st
  unfold vcPhase1Step
  refine ComputableInPolyTime.optionElimWithInput hp_found ?_ ?_
  · -- `found = none`
    have hisEmpty := (ComputableInPolyTime.listIsEmpty' encFrame).comp hp_stk
    have hd1 := ComputableInPolyTime.unary_add.comp (hp_d.prod (ComputableInPolyTime.const 1))
    have hinitStack : ComputableInPolyTime
        (fun p : GHAInstance.RawGHA × VCPhase1State => [(([] : List ℕ), p.2.1 + 1)])
        encP encStack :=
      ComputableInPolyTime.cons'
        ((ComputableInPolyTime.const ([] : List ℕ)).prod hd1)
        (ComputableInPolyTime.const ([] : List (List ℕ × ℕ)))
    have hcaseEmpty : ComputableInPolyTime
        (fun p : GHAInstance.RawGHA × VCPhase1State =>
          (p.2.1 + 1, [(([] : List ℕ), p.2.1 + 1)], (none : Option (List ℕ))))
        encP encVCPhase1State :=
      hd1.prod (hinitStack.prod (ComputableInPolyTime.const (none : Option (List ℕ))))
    have htop :=
      ComputableInPolyTime.listGetDWithInput hp_stk (ComputableInPolyTime.const 0) ([], 0)
    have hrest := ComputableInPolyTime.listDropWithInput hp_stk (ComputableInPolyTime.const 1)
    have hS := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp htop
    have hb := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp htop
    have hedge := computableInPolyTime_firstUncoveredEdge.comp (hp_r.prod hS)
    have hcaseNonEmpty : ComputableInPolyTime
        (fun p : GHAInstance.RawGHA × VCPhase1State =>
          let top := p.2.2.1.getD 0 ([], 0)
          let rest := p.2.2.1.drop 1
          (firstUncoveredEdge p.1 top.1).elim
            (p.2.1, rest, some top.1)
            (fun e =>
              if decide (top.2 = 0) then (p.2.1, rest, none)
              else (p.2.1, (e.1 :: top.1, top.2 - 1) :: (e.2 :: top.1, top.2 - 1) :: rest, none)))
        encP encVCPhase1State := by
      refine ComputableInPolyTime.optionElimWithInput hedge
        (hp_d.prod (hrest.prod ((ComputableInPolyTime.optionSome (encList encUnary)).comp hS))) ?_
      have hq_p := ComputableInPolyTime.fst encP (encPair encUnary encUnary)
      have hq_e := ComputableInPolyTime.snd encP (encPair encUnary encUnary)
      have hq_e1 := (ComputableInPolyTime.fst encUnary encUnary).comp hq_e
      have hq_e2 := (ComputableInPolyTime.snd encUnary encUnary).comp hq_e
      have hq_d := hp_d.comp hq_p
      have hq_rest := hrest.comp hq_p
      have hq_S := hS.comp hq_p
      have hq_b := hb.comp hq_p
      have hq_b0 := ComputableInPolyTime.unary_beq hq_b (ComputableInPolyTime.const 0)
      have hq_bm1 := ComputableInPolyTime.unary_sub' hq_b (ComputableInPolyTime.const 1)
      have hf1 := (ComputableInPolyTime.cons' hq_e1 hq_S).prod hq_bm1
      have hf2 := (ComputableInPolyTime.cons' hq_e2 hq_S).prod hq_bm1
      have hstk' := ComputableInPolyTime.cons' hf1 (ComputableInPolyTime.cons' hf2 hq_rest)
      exact hq_b0.ite
        (hq_d.prod (hq_rest.prod (ComputableInPolyTime.const none)))
        (hq_d.prod (hstk'.prod (ComputableInPolyTime.const none)))
    exact hisEmpty.ite hcaseEmpty hcaseNonEmpty
  · -- `found = some S`
    have hq_p := ComputableInPolyTime.fst encP (encList encUnary)
    have hq_S := ComputableInPolyTime.snd encP (encList encUnary)
    exact (hp_d.comp hq_p).prod
      ((hp_stk.comp hq_p).prod ((ComputableInPolyTime.optionSome (encList encUnary)).comp hq_S))

/-- Encoding-length bound for any valid Phase 1 state along the search trajectory. -/
theorem length_encVCPhase1State_le (x : GHAInstance) (st : VCPhase1State)
    (hd : st.1 ≤ x.numAgents) (hstk_len : st.2.1.length ≤ x.numAgents + 1)
    (hstk_mem : ∀ f ∈ st.2.1, (∀ v ∈ f.1, v < x.numAgents) ∧ f.1.length + f.2 ≤ x.numAgents)
    (hfound : ∀ S, st.2.2 = some S → S.length ≤ x.numAgents ∧ ∀ v ∈ S, v < x.numAgents) :
    (encVCPhase1State st).length ≤ 60 * (x.numAgents + x.numHouses + 1) ^ 3 := by
  set n := x.numAgents
  set m := x.numHouses
  set S := n + m + 1
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS0 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hnS : n + 1 ≤ S := by omega
  have hlist_enc : ∀ L : List ℕ, L.length ≤ n → (∀ v ∈ L, v < n) →
      (encList encUnary L).length ≤ 3 * S ^ 2 := by
    intro L hlen hmem
    have h1 := length_encList_le_of_forall (enc := encUnary) L (B := n) (fun v hv => by
      rw [encUnary_apply, List.length_replicate]; exact le_of_lt (hmem v hv))
    have h2 : L.length * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ hlen
    have h3 : n * (2 * n + 1) ≤ 3 * S ^ 2 := by nlinarith
    omega
  have hstk_enc : (encList (encPair (encList encUnary) encUnary) st.2.1).length ≤ 20 * S ^ 3 := by
    have h1 := length_encList_le_of_forall (enc := encPair (encList encUnary) encUnary) st.2.1
      (B := 8 * S ^ 2) (fun f hf => by
        obtain ⟨hvm, hfl⟩ := hstk_mem f hf
        have hL := hlist_enc f.1 (by omega) hvm
        rw [length_encPair, encUnary_apply, List.length_replicate]
        have hf2S : f.2 ≤ S := by omega
        have hS_le_S2 : S ≤ S ^ 2 := by nlinarith
        omega)
    have h2 : st.2.1.length * (2 * (8 * S ^ 2) + 1) ≤ S * (16 * S ^ 2 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : S * (16 * S ^ 2 + 1) ≤ 20 * S ^ 3 := by
      have : S ≤ S ^ 3 := by nlinarith
      nlinarith
    omega
  have hfound_enc : (encOption (encList encUnary) st.2.2).length ≤ 3 * S ^ 2 + 1 := by
    cases h : st.2.2 with
    | none => simp
    | some L =>
      obtain ⟨hl, hvm⟩ := hfound L h
      have hL := hlist_enc L hl hvm
      simp only [encOption_some, List.length_cons]
      omega
  simp only [encVCPhase1State, length_encPair, encUnary_apply, List.length_replicate]
  have hdS : st.1 ≤ S ^ 3 := by
    have : S ≤ S ^ 3 := by nlinarith
    omega
  omega

/-- The residual stack `stRest` at the termination step of Phase 1 satisfies the same frame
and length invariants as all intermediate Phase 1 states. -/
theorem vcPhase1_end_stack_bound (x : GHAInstance) (Sstar : List ℕ)
    (stRest : List (List ℕ × ℕ))
    (hP1_end : (vcPhase1Step x.toRaw)^[vcPhase1TotalSteps x] (0, [([], 0)], none) =
      (minVertexCoverNum x.graph, stRest, some Sstar))
    (hP1_mid : ∀ j < vcPhase1TotalSteps x,
      let st := (vcPhase1Step x.toRaw)^[j] (0, [([], 0)], none)
      st.1 ≤ minVertexCoverNum x.graph ∧ st.2.2 = none ∧
      st.2.1.length ≤ minVertexCoverNum x.graph + 1 ∧
      ∀ f ∈ st.2.1, (∀ v ∈ f.1, v < x.numAgents) ∧
        f.1.length + f.2 ≤ minVertexCoverNum x.graph) :
    stRest.length ≤ x.numAgents + 1 ∧
      ∀ f ∈ stRest, (∀ v ∈ f.1, v < x.numAgents) ∧ f.1.length + f.2 ≤ x.numAgents := by
  have hk_le : minVertexCoverNum x.graph ≤ x.numAgents := minVertexCoverNum_le_card x.graph
  have hpos1 : 0 < vcPhase1TotalSteps x := by
    unfold vcPhase1TotalSteps
    cases hkk : minVertexCoverNum x.graph with
    | zero => simp [vcTreeSteps]
    | succ d =>
      unfold vcPhase1BudgetSteps
      have : 0 < vcTreeSteps x.toRaw [] d + 1 := Nat.succ_pos _
      omega
  have hprev := hP1_mid (vcPhase1TotalSteps x - 1) (by omega)
  set prev := (vcPhase1Step x.toRaw)^[vcPhase1TotalSteps x - 1] (0, [([], 0)], none)
  have hstep : vcPhase1Step x.toRaw prev = (minVertexCoverNum x.graph, stRest, some Sstar) := by
    have heq : vcPhase1TotalSteps x = (vcPhase1TotalSteps x - 1) + 1 := by omega
    rw [← hP1_end, heq, Function.iterate_succ_apply']
  unfold vcPhase1Step at hstep
  rw [hprev.2.1] at hstep
  simp only [Option.elim_none] at hstep
  by_cases hem : prev.2.1.isEmpty = true
  · rw [hem] at hstep; simp at hstep
  · rw [Bool.eq_false_iff.mpr hem] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    cases hedge : firstUncoveredEdge x.toRaw (prev.2.1.getD 0 ([], 0)).1 with
    | none =>
      rw [hedge] at hstep
      simp only [Option.elim_none, Prod.mk.injEq] at hstep
      obtain ⟨_, hst_eq, _⟩ := hstep
      rw [← hst_eq]
      refine ⟨by rw [List.length_drop]; omega, fun f hf => ?_⟩
      have hf' := hprev.2.2.2 f (List.mem_of_mem_drop hf)
      exact ⟨hf'.1, by omega⟩
    | some e =>
      rw [hedge] at hstep
      simp only [Option.elim_some] at hstep
      split_ifs at hstep <;> simp at hstep

end Papers.arxiv_2505_00296
