module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SourcesBase
public import Papers.arxiv_2504_04639.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Coordinate Solvers for the Grid `Γ` and Super-Grid `Γ^+`

This module provides polynomial-time algorithms computing small homomorphisms from any finite
structure `I` into the 2D grid `Γ` (`gridCoordsPoly`, coordinates bounded by `2 * I.size + 1` in
unary) and into the 3D super-grid `Γ^+` (`superGridCoordsPoly`, coordinates bounded by
`(2 * I.size + 2) * 2 ^ I.size` in binary) whenever `I → Γ` or `I → Γ^+` holds.

These coordinate finders (along with the helper `poly_listGet?`) are used by the polynomial-time
patterns over `AIP`, `BLP`, `BLP+AIP`, `Cyclic`, and `WNU` in Sections 4 and 6 of Larrauri
(`arXiv:2504.04639`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section GridCoordSolvers

/-! ### Component Roots and 1D Unary Offset Solver -/

/-- A 1D constraint graph with `N` vertices, origin vertices `origs` (`x = 1`), equality edges
`eqE` (`x_v = x_u`), and increment edges `incE` (`x_v = x_u + 1`). -/
abbrev Graph1D := ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- Standard polynomial-time encoding of a 1D constraint graph `Graph1D`. -/
abbrev encGraph1D : Graph1D ↪ List Bool :=
  encPair encUnary
    (encPair (encList encUnary)
      (encPair (encList (encPair encUnary encUnary))
        (encList (encPair encUnary encUnary))))

/-- One round of connected-component minimum-vertex propagation. -/
private def compStep (N : ℕ) (edges : List (ℕ × ℕ)) (comp : List ℕ) : List ℕ :=
  (List.range N).map fun v =>
    edges.foldl (fun acc e =>
      if e.2 == v then min acc (comp.getD e.1 N)
      else if e.1 == v then min acc (comp.getD e.2 N)
      else acc) (comp.getD v v)

private theorem compStep_length (N : ℕ) (edges : List (ℕ × ℕ)) (comp : List ℕ) :
    (compStep N edges comp).length = N := by
  simp [compStep]

private theorem compStep_entry_le (N : ℕ) (edges : List (ℕ × ℕ)) (comp : List ℕ)
    (hcomp : ∀ x ∈ comp, x ≤ N) :
    ∀ x ∈ compStep N edges comp, x ≤ N := by
  intro x hx
  simp only [compStep, List.mem_map, List.mem_range] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ), init ≤ N →
      l.foldl (fun acc e =>
        if e.2 == v then min acc (comp.getD e.1 N)
        else if e.1 == v then min acc (comp.getD e.2 N)
        else acc) init ≤ N := by
    intro l; induction l with
    | nil => intro init h; exact h
    | cons e rest ih =>
      intro init h
      apply ih
      dsimp only
      split_ifs <;> omega
  apply hfold
  by_cases hlt : v < comp.length
  · rw [List.getD_eq_getElem _ _ hlt]; exact hcomp _ (List.getElem_mem hlt)
  · rw [List.getD_eq_default _ _ (by omega)]; omega

/-- Component root labels after `N` relaxation rounds. -/
def compRoots (N : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  (compStep N edges)^[N] (List.range N)

/-- `compRoots N edges` has length `N`. -/
theorem compRoots_length (N : ℕ) (edges : List (ℕ × ℕ)) :
    (compRoots N edges).length = N := by
  dsimp only [compRoots]
  cases N with
  | zero => rfl
  | succ m => rw [Function.iterate_succ_apply']; exact compStep_length _ _ _

private theorem encList_unary_len_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : a ≤ B := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- Length bound for lists of optional unary natural numbers. -/
theorem encList_optUnary_len_le {l : List (Option ℕ)} {B : ℕ}
    (h : ∀ x ∈ l, ∀ a, x = some a → a ≤ B) :
    (encList (encOption encUnary) l).length ≤ l.length * (2 * B + 3) := by
  induction l with
  | nil => simp
  | cons o rest ih =>
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem o hx))
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
      one_mul]
    cases o with
    | none => simp only [encOption_none, List.length_nil]; omega
    | some a =>
      have ha : a ≤ B := h (some a) List.mem_cons_self a rfl
      simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
      omega

/-- Polynomial-time optional list indexing at a unary index. -/
theorem poly_listGet? {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary) :
    ComputableInPolyTime (fun x => (list x)[index x]?) encIn (encOption encA) := by
  fun_prop

/-- Computing component roots is polynomial-time. -/
theorem computableInPolyTime_compRoots :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => compRoots p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary) := by
  let encP := encPair encUnary (encList (encPair encUnary encUnary))
  have hstep : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List ℕ =>
      compStep q.1.1 q.1.2 q.2) (encPair encP (encList encUnary)) (encList encUnary) := by
    dsimp only [compStep]
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))) ?_
    let encCtx := encPair (encPair encP (encList encUnary)) encUnary
    have hN : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => r.1.1.1)
        encCtx encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hedg : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => r.1.1.2)
        encCtx (encList (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hcomp : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => r.1.2)
        encCtx (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => r.2)
        encCtx encUnary := ComputableInPolyTime.snd _ _
    have hinit : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        r.1.2.getD r.2 r.2) encCtx encUnary := by
      have hopt : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
          r.1.2[r.2]?) encCtx (encOption encUnary) := by fun_prop
      exact (ComputableInPolyTime.optionGetDWithInput hopt hv).of_enc_eq fun r =>
        congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
    refine ComputableInPolyTime.foldlWith (encA := encPair encUnary encUnary)
      (encL := encList (encPair encUnary encUnary)) (encB := encUnary) (encP := encCtx)
      ComputableInPolyTime.id' hedg hinit ?_
      (B := fun r => r.1.1.1 + r.2 + (encList encUnary r.1.2).length) ?_ ?_
    · let encS := encPair (encPair encCtx encUnary) (encPair encUnary encUnary)
      have hN' : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.1.1.1.1.1)
          encS encUnary :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
            (ComputableInPolyTime.fst _ _))))
      have hcomp' : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.1.1.1.2)
          encS (encList encUnary) :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hv' : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.1.1.2)
          encS encUnary :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))
      have hacc' : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.1.2)
          encS encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have he1' : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.2.1)
          encS encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have he2' : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.2.2)
          encS encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hget1 : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
            (s.1.1.1.2[s.2.1]?).getD s.1.1.1.1.1) encS encUnary :=
        ComputableInPolyTime.optionGetDWithInput (poly_listGet? hcomp' he1') hN'
      have hget2 : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
            (s.1.1.1.2[s.2.2]?).getD s.1.1.1.1.1) encS encUnary :=
        ComputableInPolyTime.optionGetDWithInput (poly_listGet? hcomp' he2') hN'
      have hmin1 : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
            min s.1.2 ((s.1.1.1.2[s.2.1]?).getD s.1.1.1.1.1)) encS encUnary := by
        have hlt := ComputableInPolyTime.unary_le.comp (hacc'.prod hget1)
        exact (ComputableInPolyTime.ite' hlt hacc' hget1).of_enc_eq fun s => congrArg encUnary <| by
          by_cases h : s.1.2 ≤ (s.1.1.1.2[s.2.1]?).getD s.1.1.1.1.1
          · simp [h]
          · simp [h]; omega
      have hmin2 : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
            min s.1.2 ((s.1.1.1.2[s.2.2]?).getD s.1.1.1.1.1)) encS encUnary := by
        have hlt := ComputableInPolyTime.unary_le.comp (hacc'.prod hget2)
        exact (ComputableInPolyTime.ite' hlt hacc' hget2).of_enc_eq fun s => congrArg encUnary <| by
          by_cases h : s.1.2 ≤ (s.1.1.1.2[s.2.2]?).getD s.1.1.1.1.1
          · simp [h]
          · simp [h]; omega
      have hbody : ComputableInPolyTime
          (fun s : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
            if s.2.2 == s.1.1.2 then min s.1.2 ((s.1.1.1.2[s.2.1]?).getD s.1.1.1.1.1)
            else if s.2.1 == s.1.1.2 then min s.1.2 ((s.1.1.1.2[s.2.2]?).getD s.1.1.1.1.1)
            else s.1.2) encS encUnary :=
        ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq he2' hv') hmin1
          (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq he1' hv') hmin2 hacc')
      exact hbody.of_enc_eq fun s => congrArg encUnary <| by
        simp only [List.getD_eq_getElem?_getD]
    · have hPb : ComputableInPolyTime
          (fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
            r.1.1.1 + r.2 + (encList encUnary r.1.2).length) encCtx encUnary := by
        have hlen : ComputableInPolyTime
            (fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => (encList encUnary r.1.2).length)
            encCtx encUnary :=
          (ComputableInPolyTime.encoding_length (encList encUnary)).comp hcomp
        exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hN hv) hlen
      exact hPb.polyBounded
    · intro r i _
      simp only [encUnary_apply, List.length_replicate]
      have hmono : ∀ (l : List (ℕ × ℕ)) (a : ℕ),
          l.foldl (fun acc e =>
            if e.2 == r.2 then min acc (r.1.2.getD e.1 r.1.1.1)
            else if e.1 == r.2 then min acc (r.1.2.getD e.2 r.1.1.1)
            else acc) a ≤ a := by
        intro l; induction l with
        | nil => intro a; exact le_rfl
        | cons e rest ih =>
          intro a; refine (ih _).trans ?_; dsimp only; split_ifs <;> omega
      refine (hmono _ _).trans ?_
      by_cases hlt : r.2 < r.1.2.length
      · rw [List.getD_eq_getElem _ _ hlt]
        have hmem := List.getElem_mem hlt
        have hel : (encUnary r.1.2[r.2]).length ≤ (encList encUnary r.1.2).length :=
          SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) _ _ hmem
        simp only [encUnary_apply, List.length_replicate] at hel
        omega
      · rw [List.getD_eq_default _ _ (by omega)]; omega
  refine ComputableInPolyTime.iterateWith (encPar := encP) (encState := encList encUnary)
    ComputableInPolyTime.id' (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _)) hstep
    (bound := fun p => p.1 * (2 * p.1 + 1)) ?_ ?_
  · have hP : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.1 * (2 * p.1 + 1))
        encP encUnary := by fun_prop
    exact hP.polyBounded
  · intro p i _
    have hinv : ∀ j, ((compStep p.1 p.2)^[j] (List.range p.1)).length = p.1 ∧
        ∀ x ∈ (compStep p.1 p.2)^[j] (List.range p.1), x ≤ p.1 := by
      intro j; induction j with
      | zero => exact ⟨List.length_range, fun x hx => by simp at hx; omega⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨compStep_length _ _ _, compStep_entry_le _ _ _ ih.2⟩
    have hlen := (hinv i).1
    have hle := encList_unary_len_le (hinv i).2
    rw [hlen] at hle; exact hle

/-! ### Graph Reachability and Component-Root Specification -/

/-- Undirected reachability of length `k` inside `{0, ..., N - 1}` along `edges`. -/
inductive UndirReach (N : ℕ) (edges : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop where
  /-- Zero-step reachability at a valid vertex `v < N`. -/
  | refl (v : ℕ) (hv : v < N) : UndirReach N edges 0 v v
  /-- One-step undirected extension along an edge in `edges`. -/
  | step {k u w v : ℕ} (h : UndirReach N edges k u w) (hv : v < N)
      (he : (w, v) ∈ edges ∨ (v, w) ∈ edges) : UndirReach N edges (k + 1) u v

/-- The target vertex of `UndirReach N edges k u v` is `< N`. -/
theorem undirReach_lt_right {N : ℕ} {edges : List (ℕ × ℕ)} {k u v : ℕ}
    (h : UndirReach N edges k u v) : v < N := by
  cases h with
  | refl _ hv => exact hv
  | step _ hv _ => exact hv

/-- Undirected reachability is transitive. -/
theorem undirReach_trans {N : ℕ} {edges : List (ℕ × ℕ)} {k1 k2 u w v : ℕ}
    (h1 : UndirReach N edges k1 u w) (h2 : UndirReach N edges k2 w v) :
    UndirReach N edges (k1 + k2) u v := by
  induction h2 with
  | refl _ _ => exact h1
  | step _ hv he ih => exact .step (ih h1) hv he

/-- Undirected reachability is symmetric. -/
theorem undirReach_symm {N : ℕ} {edges : List (ℕ × ℕ)} {k u v : ℕ}
    (h : UndirReach N edges k u v) : UndirReach N edges k v u := by
  induction h with
  | refl x hx => exact .refl x hx
  | step hprev hy he ih =>
    have h1 : UndirReach N edges 1 _ _ :=
      .step (.refl _ hy) (undirReach_lt_right hprev) (Or.symm he)
    simpa [Nat.add_comm] using undirReach_trans h1 ih

/-- Any undirected walk between vertices in `{0, ..., N - 1}` shortens to length `< N`. -/
theorem undirReach_simple {N : ℕ} {edges : List (ℕ × ℕ)} {k u v : ℕ}
    (h : UndirReach N edges k u v) : ∃ k' < N, UndirReach N edges k' u v := by
  classical
  induction h with
  | refl x hx => exact ⟨0, by omega, .refl x hx⟩
  | @step _ a _ b _ hb he ih =>
    obtain ⟨k0, hk0, h0⟩ := ih
    let P (m : ℕ) : Prop := UndirReach N edges m a b
    have hex : ∃ m, P m := ⟨k0 + 1, .step h0 hb he⟩
    let m := Nat.find hex
    have hm : UndirReach N edges m a b := Nat.find_spec hex
    by_cases hlt : m < N
    · exact ⟨m, hlt, hm⟩
    · exfalso
      -- Any path of length ≥ N visits some vertex twice, yielding a strictly shorter path.
      have hpath : ∀ {s : ℕ} {x y : ℕ}, UndirReach N edges s x y →
          ∃ f : Fin (s + 1) → Fin N, (f 0).val = x ∧ (f ⟨s, Nat.lt_succ_self s⟩).val = y ∧
            ∀ i : Fin s, ((f i.castSucc).val, (f i.succ).val) ∈ edges ∨
              ((f i.succ).val, (f i.castSucc).val) ∈ edges := by
        intro s x y hr; induction hr with
        | refl z hz => exact ⟨fun _ => ⟨z, hz⟩, rfl, rfl, fun i => i.elim0⟩
        | @step s _ _ _ hprev hy hey ihp =>
          obtain ⟨f, hf0, hfl, hfe⟩ := ihp
          refine ⟨Fin.snoc f ⟨_, hy⟩, by simp [Fin.snoc, hf0], by simp [Fin.snoc], fun i => ?_⟩
          by_cases hi : i.val < s
          · have h1 : i.castSucc = (Fin.castSucc (⟨i.val, hi⟩ : Fin s)).castSucc :=
              Fin.ext rfl
            have h2 : i.succ = (Fin.succ (⟨i.val, hi⟩ : Fin s)).castSucc := Fin.ext rfl
            rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hfe ⟨i.val, hi⟩
          · have hiEq : i.val = s := by omega
            have h1 : i.castSucc = (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)).castSucc :=
              Fin.ext hiEq
            have h2 : i.succ = Fin.last (s + 1) := Fin.ext (by simp [hiEq])
            rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
            simpa [hfl] using hey
      obtain ⟨f, hf0, hfl, hfe⟩ := hpath hm
      have hcard : Fintype.card (Fin N) < Fintype.card (Fin (m + 1)) := by simp; omega
      obtain ⟨i1, i2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      wlog hlt12 : i1.val < i2.val generalizing i1 i2
      · exact this i2 i1 hne.symm heq.symm (by omega)
      have hseg : ∀ (p q : Fin (m + 1)), p.val ≤ q.val →
          UndirReach N edges (q.val - p.val) (f p).val (f q).val := by
        intro p q hpq
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpq
        have hgo : ∀ (t : ℕ) (ht : p.val + t ≤ m),
            UndirReach N edges t (f p).val (f ⟨p.val + t, by omega⟩).val := by
          intro t; induction t with
          | zero => intro _; exact .refl _ (f p).isLt
          | succ t iht =>
            intro ht
            have hprev := iht (by omega)
            have hed := hfe ⟨p.val + t, by omega⟩
            exact .step hprev (f ⟨p.val + t + 1, by omega⟩).isLt hed
        have hq : q = ⟨p.val + d, by omega⟩ := Fin.ext hd
        have hsub : q.val - p.val = d := by omega
        rw [hsub, hq]; exact hgo d (by omega)
      have h1 := hseg 0 i1 (Nat.zero_le _)
      have h2 := hseg i2 ⟨m, Nat.lt_succ_self m⟩ (Nat.lt_succ_iff.mp i2.isLt)
      rw [hf0] at h1; rw [hfl, ← heq] at h2
      have hshort := undirReach_trans h1 h2
      have hmin := Nat.find_min hex (show i1.val - 0 + (m - i2.val) < m by omega)
      exact hmin hshort

/-- Specification of `compRoots`: each vertex gets the minimum vertex in its connected
component, reachable via undirected edges. -/
theorem compRoots_spec (N : ℕ) (edges : List (ℕ × ℕ))
    (hedge : ∀ e ∈ edges, e.1 < N ∧ e.2 < N) :
    let comp := compRoots N edges
    (∀ v < N, comp.getD v N < N) ∧
    (∀ v < N, ∃ k, UndirReach N edges k (comp.getD v N) v) ∧
    (∀ u v k, UndirReach N edges k u v → comp.getD v N ≤ u) ∧
    (∀ u v k, UndirReach N edges k u v → comp.getD u N = comp.getD v N) := by
  intro comp
  let C (t : ℕ) : List ℕ := (compStep N edges)^[t] (List.range N)
  have hlen : ∀ t, (C t).length = N := fun t => by
    cases t with
    | zero => exact List.length_range
    | succ t => rw [show C (t + 1) = compStep N edges (C t) from Function.iterate_succ_apply' ..]
                exact compStep_length _ _ _
  have hstep_le : ∀ t v, v < N → (C (t + 1)).getD v N ≤ (C t).getD v N ∧
      ∀ e ∈ edges, (e.2 = v → (C (t + 1)).getD v N ≤ (C t).getD e.1 N) ∧
        (e.1 = v → (C (t + 1)).getD v N ≤ (C t).getD e.2 N) := by
    intro t v hv
    have hget : (C (t + 1)).getD v N =
        edges.foldl (fun acc e =>
          if e.2 == v then min acc ((C t).getD e.1 N)
          else if e.1 == v then min acc ((C t).getD e.2 N)
          else acc) ((C t).getD v v) := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hv)]
      simp [C, Function.iterate_succ_apply', compStep]
    have hvEq : (C t).getD v v = (C t).getD v N := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hv),
        List.getD_eq_getElem _ _ (by rw [hlen]; exact hv)]
    rw [hget, hvEq]
    have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
        l.foldl (fun acc e =>
          if e.2 == v then min acc ((C t).getD e.1 N)
          else if e.1 == v then min acc ((C t).getD e.2 N)
          else acc) init ≤ init ∧
        ∀ e ∈ l,
          (e.2 = v → l.foldl (fun acc e =>
            if e.2 == v then min acc ((C t).getD e.1 N)
            else if e.1 == v then min acc ((C t).getD e.2 N)
            else acc) init ≤ (C t).getD e.1 N) ∧
          (e.1 = v → l.foldl (fun acc e =>
            if e.2 == v then min acc ((C t).getD e.1 N)
            else if e.1 == v then min acc ((C t).getD e.2 N)
            else acc) init ≤ (C t).getD e.2 N) := by
      intro l; induction l with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
      | cons e0 rest ih =>
        intro init
        let init1 := if e0.2 == v then min init ((C t).getD e0.1 N)
          else if e0.1 == v then min init ((C t).getD e0.2 N) else init
        obtain ⟨h1, h2⟩ := ih init1
        refine ⟨h1.trans (by dsimp only [init1]; split_ifs <;> omega), fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · constructor <;> intro heq
          · refine h1.trans ?_; dsimp only [init1]; simp [heq]
          · refine h1.trans ?_; dsimp only [init1]; by_cases h2' : e.2 = v
            · simp [h2', heq]
            · simp [h2', heq]
        · exact h2 e hrest
    exact hfold edges _
  have hreach_back : ∀ t v, v < N → (C t).getD v N < N ∧
      ∃ k, UndirReach N edges k ((C t).getD v N) v := by
    intro t; induction t with
    | zero =>
      intro v hv
      have hget : (C 0).getD v N = v := by
        rw [List.getD_eq_getElem _ _ (by simp [C, hv])]; simp [C]
      rw [hget]; exact ⟨hv, 0, .refl v hv⟩
    | succ t ih =>
      intro v hv
      have hget : (C (t + 1)).getD v N =
          edges.foldl (fun acc e =>
            if e.2 == v then min acc ((C t).getD e.1 N)
            else if e.1 == v then min acc ((C t).getD e.2 N)
            else acc) ((C t).getD v N) := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hv)]
        have hvEq : (C t).getD v v = (C t).getD v N := by
          rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hv),
            List.getD_eq_getElem _ _ (by rw [hlen]; exact hv)]
        simp only [C, Function.iterate_succ_apply', compStep, List.getElem_map, List.getElem_range]
        exact congrArg (List.foldl _ · edges) hvEq
      rw [hget]
      have hfold : ∀ (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e ∈ edges) (init : ℕ),
          (init < N ∧ ∃ k, UndirReach N edges k init v) →
          let res := l.foldl (fun acc e =>
            if e.2 == v then min acc ((C t).getD e.1 N)
            else if e.1 == v then min acc ((C t).getD e.2 N)
            else acc) init
          res < N ∧ ∃ k, UndirReach N edges k res v := by
        intro l; induction l with
        | nil => intro _ _ h; exact h
        | cons e0 rest ihL =>
          intro hl init hinit
          apply ihL (fun e he => hl e (List.mem_cons_of_mem _ he))
          have he0 : e0 ∈ edges := hl e0 List.mem_cons_self
          have ⟨h1lt, h2lt⟩ := hedge e0 he0
          dsimp only
          split_ifs with h2 h1
          · have h2eq : e0.2 = v := beq_iff_eq.mp h2
            rcases min_cases init ((C t).getD e0.1 N) with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; exact hinit
            · rw [hm]
              obtain ⟨hlt, k, hr⟩ := ih e0.1 h1lt
              exact ⟨hlt, k + 1, .step hr hv (.inl (h2eq ▸ he0))⟩
          · have h1eq : e0.1 = v := beq_iff_eq.mp h1
            rcases min_cases init ((C t).getD e0.2 N) with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; exact hinit
            · rw [hm]
              obtain ⟨hlt, k, hr⟩ := ih e0.2 h2lt
              exact ⟨hlt, k + 1, .step hr hv (.inr (h1eq ▸ he0))⟩
          · exact hinit
      exact hfold edges (fun _ h => h) _ (ih v hv)
  have hle_of_reach : ∀ k u v, UndirReach N edges k u v → ∀ t, k ≤ t → (C t).getD v N ≤ u := by
    intro k u v hr; induction hr with
    | refl x hx =>
      intro t _
      induction t with
      | zero =>
        rw [List.getD_eq_getElem _ _ (by simp [C, hx])]; simp [C]
      | succ t iht => exact ((hstep_le t x hx).1).trans (iht (Nat.zero_le _))
    | step hprev hv he ih =>
      intro t ht
      cases t with
      | zero => omega
      | succ t =>
        have hprevLe := ih t (by omega)
        rcases he with h1 | h2
        · exact ((hstep_le t _ hv).2 _ h1).1 rfl |>.trans hprevLe
        · exact ((hstep_le t _ hv).2 _ h2).2 rfl |>.trans hprevLe
  have hleN : ∀ u v k, UndirReach N edges k u v → comp.getD v N ≤ u := by
    intro u v k hr
    obtain ⟨k', hk', hr'⟩ := undirReach_simple hr
    exact hle_of_reach k' u v hr' N (by omega)
  refine ⟨fun v hv => (hreach_back N v hv).1, fun v hv => (hreach_back N v hv).2, hleN, ?_⟩
  intro u v k hr
  have huLt : u < N := undirReach_lt_right (undirReach_symm hr)
  have hvLt : v < N := undirReach_lt_right hr
  obtain ⟨ku, hru⟩ := (hreach_back N u huLt).2
  obtain ⟨kv, hrv⟩ := (hreach_back N v hvLt).2
  exact le_antisymm
    (hleN _ _ _ (undirReach_trans hrv (undirReach_symm hr)))
    (hleN _ _ _ (undirReach_trans hru hr))

/-! ### 1D Unary Offset Propagation (for `Γ` and Super-Grid Exponents) -/

end GridCoordSolvers

end Papers.arxiv_2504_04639
