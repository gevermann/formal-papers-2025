module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalPathLemmas
import Papers.arxiv_2512_08554.PolyhedralTools
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Hilbert Basis for Induced Paths of Chordal Graphs (Theorem 2.11 / Conjecture 2.4)

This module completes Section 2.1 of arXiv:2512.08554 by proving **Conjecture 2.4 / Theorem 2.11**
(`conj:hbPath` / `the:Hilbertbasisinducedpath`): the extended incidence vectors of induced paths
of a finite chordal graph `G` form a Hilbert basis of the polyhedral cone `𝒞_P(G)`.

## Main results

* `hilbertBasis_pathCone`: **Theorem 2.11 / Conjecture 2.4** (`the:Hilbertbasisinducedpath`).
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph
open scoped Matrix

/-! ### Iterative Clique `K_Ψ` and Shortest-Chain Reorganization -/

/-- Inductive reachability predicate defining the clique `K_Ψ ⊆ N(v) \ {u}` from the proof of
Theorem 2.11 (`main.tex:691-706`). -/
private inductive ReachK {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V)
    (lam : Finset V → ℕ) : V → Prop
  | base {w : V} (hw : w ∈ K2U G v lam u) : ReachK G v u lam w
  | step {P : Finset V} (hP : P ∈ psiI2U G v lam u) {w_in w_out y : V}
      (hinP : w_in ∈ P) (hinNe : w_in ≠ u) (hinAdj : G.Adj v w_in)
      (houtP : w_out ∈ P) (houtAdj : G.Adj u w_out) (hne : w_out ≠ w_in)
      (hy : ReachK G v u lam y) (hnot : ¬ G.Adj w_out y) :
      ReachK G v u lam w_in

/-- A chain of length `L.length ≥ 1` witnessing `x ∈ K_Ψ`: `L[0], ..., L[L.length - 2] ∈ Ψ_{I_2}^u`,
`L[L.length - 1] ∈ Ψ_2^u`, with `vs 0 = x` and `¬ G.Adj (us i) (vs (i + 1))`. -/
private def IsKChain {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V)
    (lam : Finset V → ℕ) (x : V) (L : List (Finset V)) : Prop :=
  ∃ (hLge : 1 ≤ L.length) (vs : Fin L.length → V) (us : Fin (L.length - 1) → V),
    vs ⟨0, by omega⟩ = x ∧
    (∀ i : Fin (L.length - 1), L[i.val]'(by omega) ∈ psiI2U G v lam u) ∧
    L[L.length - 1]'(by omega) ∈ psi2U G v lam u ∧
    (∀ i : Fin L.length, vs i ∈ L[i.val]'i.isLt ∧ vs i ≠ u ∧ G.Adj v (vs i)) ∧
    (∀ i : Fin (L.length - 1),
      us i ∈ L[i.val]'(by omega) ∧ G.Adj u (us i) ∧
      us i ≠ vs ⟨i.val, by omega⟩ ∧ ¬ G.Adj (us i) (vs ⟨i.val + 1, by omega⟩))

private theorem reachK_exists_chain {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V}
    {lam : Finset V → ℕ} {x : V} (hx : ReachK G v u lam x) :
    ∃ L : List (Finset V), IsKChain G v u lam x L := by
  induction hx with
  | @base w hw =>
    obtain ⟨hwu, hvw, P, hPmem, hwP⟩ := mem_K2U_iff.mp hw
    refine ⟨[P], by simp, fun _ ↦ w, fun i ↦ (Fin.elim0 (by simpa using i)), rfl,
      fun i ↦ absurd i.isLt (by simp), by simpa using hPmem, ?_,
      fun i ↦ absurd i.isLt (by simp)⟩
    intro i
    have hi0 : i.val = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
    simpa [hi0] using ⟨hwP, hwu, hvw⟩
  | @step P hP w_in w_out y hinP hinNe hinAdj houtP houtAdj hne _ hnot ih =>
    obtain ⟨L, hLge, vs, us, hv0, hI2, hlast, hvin, huout⟩ := ih
    let vs' : Fin (P :: L).length → V := fun i ↦
      if hi : i.val = 0 then w_in else vs ⟨i.val - 1, by simp at i ⊢; omega⟩
    let us' : Fin ((P :: L).length - 1) → V := fun i ↦
      if hi : i.val = 0 then w_out else us ⟨i.val - 1, by simp at i ⊢; omega⟩
    have hcons_step : ∀ (k : ℕ) (hk : k < (P :: L).length) (_ : k ≠ 0),
        (P :: L)[k]'hk = L[k - 1]'(by simp only [List.length_cons] at hk; omega) := by
      intro k hk h0
      cases k with
      | zero => exact absurd rfl h0
      | succ m => rfl
    refine ⟨P :: L, by simp, vs', us', by simp [vs'], ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val = 0
      · simp [hi, hP]
      · rw [hcons_step i.val (by omega) hi]
        exact hI2 ⟨i.val - 1, by simp only [List.length_cons] at i ⊢; omega⟩
    · have hlast_eq : (P :: L)[(P :: L).length - 1]'(by simp) = L[L.length - 1]'(by omega) :=
        hcons_step ((P :: L).length - 1) (by simp) (by simp only [List.length_cons]; omega)
      rw [hlast_eq]
      exact hlast
    · intro i
      by_cases hi : i.val = 0
      · simp only [vs', hi, dite_true, List.getElem_cons_zero]
        exact ⟨hinP, hinNe, hinAdj⟩
      · simp only [vs', hi, dite_false]
        rw [hcons_step i.val i.isLt hi]
        exact hvin ⟨i.val - 1, by simp only [List.length_cons] at i ⊢; omega⟩
    · intro i
      by_cases hi : i.val = 0
      · simp only [us', vs', hi, dite_true, show ¬ (0 : ℕ) + 1 = 0 by omega, dite_false,
          List.getElem_cons_zero]
        have hidx : (⟨0 + 1 - 1, by omega⟩ : Fin L.length) = ⟨0, by omega⟩ := rfl
        rw [hidx, hv0]
        exact ⟨houtP, houtAdj, hne, hnot⟩
      · have hne1 : ¬ i.val + 1 = 0 := by omega
        simp only [us', vs', hi, hne1, dite_false]
        rw [hcons_step i.val (by omega) hi]
        have heq1 :
            (⟨i.val + 1 - 1, by simp only [List.length_cons] at i ⊢; omega⟩ : Fin L.length) =
            ⟨(i.val - 1) + 1, by simp only [List.length_cons] at i ⊢; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq1]
        exact huout ⟨i.val - 1, by simp only [List.length_cons] at i ⊢; omega⟩

/-- Batch subtraction of a duplicate-free list of paths from `λ`. -/
private def lamSubList {V : Type*} [DecidableEq V] (lam : Finset V → ℕ) :
    List (Finset V) → (Finset V → ℕ)
  | [] => lam
  | P :: rest => lamSub (lamSubList lam rest) P

/-- Batch addition of a list of paths to `λ`. -/
private def lamAddList {V : Type*} [DecidableEq V] (lam : Finset V → ℕ) :
    List (Finset V) → (Finset V → ℕ)
  | [] => lam
  | P :: rest => lamAdd (lamAddList lam rest) P

private theorem lamSubList_apply_of_notMem {V : Type*} [DecidableEq V] (lam : Finset V → ℕ)
    (L : List (Finset V)) {Q : Finset V} (hQ : Q ∉ L) :
    lamSubList lam L Q = lam Q := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    have h1 : Q ≠ P := fun h ↦ hQ (h ▸ List.mem_cons_self)
    have h2 : Q ∉ rest := fun h ↦ hQ (List.mem_cons_of_mem P h)
    simp [lamSubList, lamSub_apply, h1, ih h2]

private theorem lamSubList_le {V : Type*} [DecidableEq V] (lam : Finset V → ℕ)
    (L : List (Finset V)) (Q : Finset V) :
    lamSubList lam L Q ≤ lam Q := by
  induction L with
  | nil => exact le_rfl
  | cons P rest ih =>
    simp only [lamSubList, lamSub_apply]
    split_ifs <;> omega

private theorem pathCombInt_lamSubList {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : Finset V → ℕ) (L : List (Finset V)) (hnd : L.Nodup) (hpos : ∀ P ∈ L, 0 < lam P) :
    pathCombInt G (lamSubList lam L) =
      pathCombInt G lam - (L.map (extIncidenceInt G)).sum := by
  induction L with
  | nil => simp [lamSubList]
  | cons P rest ih =>
    obtain ⟨hPnot, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hpos_rest : ∀ Q ∈ rest, 0 < lam Q := fun Q hQ ↦ hpos Q (List.mem_cons_of_mem P hQ)
    have hPpos : 0 < lamSubList lam rest P := by
      rw [lamSubList_apply_of_notMem lam rest hPnot]
      exact hpos P List.mem_cons_self
    rw [lamSubList, pathCombInt_lamSub G _ hPpos, ih hnd_rest hpos_rest]
    simp only [List.map_cons, List.sum_cons]
    abel

private theorem pathCombInt_lamAddList {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : Finset V → ℕ) (L : List (Finset V)) :
    pathCombInt G (lamAddList lam L) =
      pathCombInt G lam + (L.map (extIncidenceInt G)).sum := by
  induction L with
  | nil => simp [lamAddList]
  | cons P rest ih =>
    rw [lamAddList, pathCombInt_lamAdd, ih]
    simp only [List.map_cons, List.sum_cons]
    abel

private theorem lamAddList_pos_of_mem {V : Type*} [DecidableEq V] (lam : Finset V → ℕ)
    (L : List (Finset V)) {Q : Finset V} (hQ : Q ∈ L) :
    0 < lamAddList lam L Q := by
  induction L with
  | nil => exact absurd hQ List.not_mem_nil
  | cons P rest ih =>
    simp only [lamAddList, lamAdd_apply]
    rcases List.mem_cons.mp hQ with rfl | hrest
    · simp
    · split_ifs
      · omega
      · exact ih hrest

private theorem lamAddList_ge {V : Type*} [DecidableEq V] (lam : Finset V → ℕ)
    (L : List (Finset V)) (Q : Finset V) :
    lam Q ≤ lamAddList lam L Q := by
  induction L with
  | nil => exact le_rfl
  | cons P rest ih =>
    simp only [lamAddList, lamAdd_apply]
    split_ifs <;> omega

private theorem lamAddList_pos_iff {V : Type*} [DecidableEq V] (lam : Finset V → ℕ)
    (L : List (Finset V)) (Q : Finset V) :
    0 < lamAddList lam L Q → Q ∈ L ∨ 0 < lam Q := by
  induction L with
  | nil => intro h; exact Or.inr h
  | cons P rest ih =>
    intro h
    simp only [lamAddList, lamAdd_apply] at h
    by_cases hQP : Q = P
    · exact Or.inl (hQP ▸ List.mem_cons_self)
    · simp only [hQP, ite_false] at h
      rcases ih h with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem P h1)
      · exact Or.inr h2

/-- Core step of Theorem 2.11 (`main.tex:688-738`): for every minimizer `λ` at a simplicial vertex
`v` of a chordal graph `G` and every `u ∈ N(v)`, `Δ_{uv}(λ, Ψ) = 0`. -/
private theorem delta_eq_zero_of_isPathMinimizer {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsChordal) {z_star : ExtIntVec G} {v u : V} {lam : Finset V → ℕ}
    (hz : intToReal z_star ∈ pathCone G) (hvsimp : G.IsSimplicial v) (huv : G.Adj u v)
    (hmin : IsPathMinimizer G z_star v lam) :
    deltaEdge G z_star v lam u = 0 := by
  classical
  by_contra hdel
  have hpos : 0 < deltaEdge G z_star v lam u := by
    have hge : 0 ≤ deltaEdge G z_star v lam u := by
      simp only [deltaEdge_eq, edgeIntVal_of_adj _ huv]
      have := hmin.1.2.1 (.inr ⟨s(u, v), huv⟩); omega
    omega
  have hpsiU_empty : psiU G v lam u = ∅ :=
    (delta_eq_zero_or_psiU_empty hz hvsimp huv hmin).resolve_left hdel
  have hlam_uv : lam ({u, v} : Finset V) = 0 :=
    (delta_eq_zero_or_lambda_uv_zero hz hvsimp huv hmin).resolve_left hdel
  have hcl := isClique_closedNeighborhood hvsimp
  let Kpsi : Finset V := ((G.neighborFinset v).erase u).filter fun x ↦ ReachK G v u lam x
  have hKpsi_mem : ∀ x, x ∈ Kpsi ↔ ReachK G v u lam x := by
    intro x
    simp only [Kpsi, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
    cases hx with
    | base hw =>
      obtain ⟨h1, h2, _⟩ := mem_K2U_iff.mp hw
      exact ⟨h1, h2⟩
    | step _ _ hinNe hinAdj _ _ _ _ _ => exact ⟨hinNe, hinAdj⟩
  -- Chain reorganization: for each `x ∈ K_Ψ`, build a minimizer `lam'` with `x ∈ K_2^u(lam')`
  -- preserving `pathCombInt`, `Ψ_{I_1}^u`, and `Ψ_u^v`.
  have hreorg : ∀ x ∈ Kpsi, ∃ lam' : Finset V → ℕ,
      IsPathMinimizer G z_star v lam' ∧
      deltaEdge G z_star v lam' u = deltaEdge G z_star v lam u ∧
      x ∈ K2U G v lam' u ∧
      (∀ Q ∈ psiI1U G v lam u, Q ∈ psiI1U G v lam' u) ∧
      (∀ Q ∈ psiUV v lam u, Q ∈ psiUV v lam' u) := by
    intro x hxK
    have hex_len : ∃ len : ℕ, ∃ L : List (Finset V), L.length = len ∧ IsKChain G v u lam x L := by
      obtain ⟨L, hL⟩ := reachK_exists_chain ((hKpsi_mem x).mp hxK)
      exact ⟨L.length, L, rfl, hL⟩
    let len := Nat.find hex_len
    obtain ⟨L, hLlen, hchain⟩ := Nat.find_spec hex_len
    have hLmin : ∀ L' : List (Finset V), IsKChain G v u lam x L' → len ≤ L'.length :=
      fun L' hL' ↦ Nat.find_min' hex_len ⟨L', rfl, hL'⟩
    obtain ⟨hLge, vs, us, hv0, hI2, hlast, hvin, huout⟩ := hchain
    have hL_nodup : L.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      have hdup : ∃ (a b : ℕ) (hab : a < b) (hb : b < L.length),
          L[a]'(by omega) = L[b]'hb := by
        have hne_v : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_v with h | h
        · exact ⟨i.val, j.val, h, j.isLt, hij⟩
        · exact ⟨j.val, i.val, h, i.isLt, hij.symm⟩
      obtain ⟨a, b, hab, hbL, hLab⟩ := hdup
      have hb_lt : b + 1 < L.length := by
        by_contra hge
        have hbl : b = L.length - 1 := by omega
        have h1 : L[a]'(by omega) ∈ psiI2U G v lam u := hI2 ⟨a, by omega⟩
        have h2 : L[b]'(by omega) ∈ psi2U G v lam u := by simpa [hbl] using hlast
        rw [hLab] at h1
        exact not_isPathExtremity_and_isPathInterior (mem_psi2U_iff.mp h2).2.1
          (mem_psiI2U_iff.mp h1).2.1
      let L' := L.take (a + 1) ++ L.drop (b + 1)
      have hL'_len : L'.length = (a + 1) + (L.length - (b + 1)) := by
        simp only [L', List.length_append, List.length_take, List.length_drop]; omega
      let vs' : Fin L'.length → V := fun k ↦
        if hk : k.val ≤ a then vs ⟨k.val, by omega⟩ else vs ⟨k.val + (b - a), by omega⟩
      let us' : Fin (L'.length - 1) → V := fun k ↦
        if hk : k.val < a then us ⟨k.val, by omega⟩ else us ⟨k.val + (b - a), by omega⟩
      have hva_eq_vb : vs ⟨a, by omega⟩ = vs ⟨b, by omega⟩ := by
        have hPa : IsInducedPath G (L[a]'(by omega)) :=
          hmin.1.1 _ (mem_psiI2U_iff.mp (hI2 ⟨a, by omega⟩)).1
        have huPa : u ∈ L[a]'(by omega) :=
          (isPathInterior_iff.mp (mem_psiI2U_iff.mp (hI2 ⟨a, by omega⟩)).2.1).1
        obtain ⟨hvaP, hvaNe, hvaAdj⟩ := hvin ⟨a, by omega⟩
        obtain ⟨hvbP, hvbNe, hvbAdj⟩ := hvin ⟨b, by omega⟩
        rw [← hLab] at hvbP
        rcases hPa.isInducedTree.inter_clique_le_two hcl huPa hvaP hvbP
          (Set.mem_insert_of_mem v huv.symm) (Set.mem_insert_of_mem v hvaAdj)
          (Set.mem_insert_of_mem v hvbAdj) with h | h | h
        · exact absurd h.symm hvaNe
        · exact absurd h.symm hvbNe
        · exact h
      have hL'_get : ∀ k (hk : k < L'.length),
          L'[k]'hk = if h : k ≤ a then L[k]'(by omega) else L[k + (b - a)]'(by omega) := by
        intro k hk
        by_cases hka : k ≤ a
        · simp only [hka, dite_true, L']
          rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        · simp only [hka, dite_false, L']
          rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          congr 1; simp; omega
      have hchain' : IsKChain G v u lam x L' := by
        refine ⟨by omega, vs', us', ?_, ?_, ?_, ?_, ?_⟩
        · simp [vs', hv0]
        · intro k
          rw [hL'_get k.val (by omega)]
          split_ifs with hka
          · exact hI2 ⟨k.val, by omega⟩
          · exact hI2 ⟨k.val + (b - a), by omega⟩
        · rw [hL'_get (L'.length - 1) (by omega)]
          have hnotle : ¬ L'.length - 1 ≤ a := by omega
          simp only [hnotle, dite_false]
          have heq_idx : L'.length - 1 + (b - a) = L.length - 1 := by omega
          simpa [heq_idx] using hlast
        · intro k
          rw [hL'_get k.val k.isLt]
          by_cases hka : k.val ≤ a
          · simp only [vs', hka, dite_true]; exact hvin ⟨k.val, by omega⟩
          · simp only [vs', hka, dite_false]; exact hvin ⟨k.val + (b - a), by omega⟩
        · intro k
          rw [hL'_get k.val (by omega)]
          by_cases hka : k.val < a
          · have hk1 : k.val ≤ a := by omega
            have hk2 : k.val + 1 ≤ a := by omega
            simp only [us', vs', hka, hk1, hk2, dite_true]
            exact huout ⟨k.val, by omega⟩
          · by_cases hkeq : k.val = a
            · have hk1 : k.val ≤ a := by omega
              have hk2 : ¬ k.val + 1 ≤ a := by omega
              simp only [us', vs', hka, hk1, hk2, dite_true, dite_false]
              have hidx0 : (⟨k.val + (b - a), by omega⟩ : Fin (L.length - 1)) =
                  ⟨b, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hidx1 : (⟨k.val, by omega⟩ : Fin L.length) = ⟨a, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have hidx2 : (⟨k.val + 1 + (b - a), by omega⟩ : Fin L.length) =
                  ⟨b + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx0, hidx1, hidx2, hva_eq_vb]
              obtain ⟨h1, h2, h3, h4⟩ := huout ⟨b, by omega⟩
              exact ⟨by simpa [hkeq, hLab] using h1, h2, h3, h4⟩
            · have hk1 : ¬ k.val ≤ a := by omega
              have hk2 : ¬ k.val + 1 ≤ a := by omega
              simp only [us', vs', hka, hk1, hk2, dite_false]
              have hidx : (⟨k.val + 1 + (b - a), by omega⟩ : Fin L.length) =
                  ⟨k.val + (b - a) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx]
              exact huout ⟨k.val + (b - a), by omega⟩
      have := hLmin L' hchain'
      omega
    have hL_pos : ∀ P ∈ L, 0 < lam P := by
      intro P hP
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
      by_cases hil : i + 1 < L.length
      · exact (mem_psiI2U_iff.mp (hI2 ⟨i, by omega⟩)).1
      · have heq : i = L.length - 1 := by omega
        subst heq; exact (mem_psi2U_iff.mp hlast).1
    have hL_not_I1 : ∀ Q ∈ psiI1U G v lam u, Q ∉ L := by
      intro Q hQ hQL
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hQL
      by_cases hil : i + 1 < L.length
      · have h1 := hI2 ⟨i, by omega⟩; rw [heq] at h1
        obtain ⟨w, hwQ, hwu, hvw⟩ := (mem_psiI2U_iff.mp h1).2.2.2
        exact (mem_psiI1U_iff.mp hQ).2.2.2 w hwQ hwu hvw
      · have heqi : i = L.length - 1 := by omega
        subst heqi
        have h1 := hlast; rw [heq] at h1
        exact not_isPathExtremity_and_isPathInterior (mem_psi2U_iff.mp h1).2.1
          (mem_psiI1U_iff.mp hQ).2.1
    have hL_not_UV : ∀ Q ∈ psiUV v lam u, Q ∉ L := by
      intro Q hQ hQL
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hQL
      have hvQ := (mem_psiUV_iff.mp hQ).2.2
      by_cases hil : i + 1 < L.length
      · have h1 := hI2 ⟨i, by omega⟩; rw [heq] at h1
        exact (mem_psiI2U_iff.mp h1).2.2.1 hvQ
      · have heqi : i = L.length - 1 := by omega
        subst heqi
        have h1 := hlast; rw [heq] at h1
        exact (mem_psi2U_iff.mp h1).2.2.1 hvQ
    by_cases hlen1 : L.length = 1
    · refine ⟨lam, hmin, rfl, ?_, fun _ h ↦ h, fun _ h ↦ h⟩
      have h0 : L[0]'(by omega) ∈ psi2U G v lam u := by simpa [hlen1] using hlast
      obtain ⟨hv0P, hv0Ne, hv0Adj⟩ := hvin ⟨0, by omega⟩
      rw [hv0] at hv0P hv0Ne hv0Adj
      exact mem_K2U_iff.mpr ⟨hv0Ne, hv0Adj, L[0]'(by omega), h0, hv0P⟩
    · let m := L.length - 1
      have hm_pos : 0 < m := by omega
      have hsplit_i : ∀ i : Fin m, ∃ U_i V_i : Finset V,
          IsInducedPath G U_i ∧ IsInducedPath G V_i ∧
          IsPathExtremity G U_i u ∧ IsPathExtremity G V_i u ∧
          U_i ∪ V_i = L[i.val]'(by omega) ∧
          us i ∈ U_i ∧ vs ⟨i.val, by omega⟩ ∈ V_i ∧
          extIncidenceInt G (L[i.val]'(by omega)) =
            extIncidenceInt G U_i + extIncidenceInt G V_i - extIncidenceInt G {u} := by
        intro i
        have hI := hI2 i
        obtain ⟨hlamI, huintI, _, _⟩ := mem_psiI2U_iff.mp hI
        have hPI : IsInducedPath G (L[i.val]'(by omega)) := hmin.1.1 _ hlamI
        obtain ⟨hviP, hviNe, hviAdj⟩ := hvin ⟨i.val, by omega⟩
        obtain ⟨huiP, huui, hunev, _⟩ := huout i
        obtain ⟨U_i, V_i, hU, hV, hUV_un, _, hUext, hVext, huiU, _, _, _, hinc⟩ :=
          hPI.split_at_interior huintI huiP huui
        have hviV : vs ⟨i.val, by omega⟩ ∈ V_i := by
          have hmem : vs ⟨i.val, by omega⟩ ∈ U_i ∪ V_i := hUV_un.symm ▸ hviP
          rcases Finset.mem_union.mp hmem with hviU | hviV
          · exfalso
            have huvi : G.Adj u (vs ⟨i.val, by omega⟩) := hvsimp huv.symm hviAdj hviNe.symm
            exact hunev ((isPathExtremity_iff.mp hUext).2 _ huiU _ hviU huui huvi)
          · exact hviV
        exact ⟨U_i, V_i, hU, hV, hUext, hVext, hUV_un, huiU, hviV, hinc⟩
      let U : Fin m → Finset V := fun i ↦ (hsplit_i i).choose
      let Vp : Fin (m + 1) → Finset V := fun i ↦
        if hi : i.val < m then (hsplit_i ⟨i.val, hi⟩).choose_spec.choose
        else L[m]'(by omega)
      have hU_spec : ∀ i : Fin m,
          IsInducedPath G (U i) ∧ IsInducedPath G (Vp ⟨i.val, by omega⟩) ∧
          IsPathExtremity G (U i) u ∧ IsPathExtremity G (Vp ⟨i.val, by omega⟩) u ∧
          U i ∪ Vp ⟨i.val, by omega⟩ = L[i.val]'(by omega) ∧
          us i ∈ U i ∧ vs ⟨i.val, by omega⟩ ∈ Vp ⟨i.val, by omega⟩ ∧
          extIncidenceInt G (L[i.val]'(by omega)) =
            extIncidenceInt G (U i) + extIncidenceInt G (Vp ⟨i.val, by omega⟩) -
              extIncidenceInt G {u} := by
        intro i
        have hs := (hsplit_i i).choose_spec.choose_spec
        simpa only [U, Vp, i.isLt, dite_true] using hs
      have hVp_spec : ∀ i : Fin (m + 1),
          IsInducedPath G (Vp i) ∧ IsPathExtremity G (Vp i) u ∧
          vs ⟨i.val, by omega⟩ ∈ Vp i := by
        intro i
        by_cases hi : i.val < m
        · have hs := hU_spec ⟨i.val, hi⟩
          exact ⟨hs.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1⟩
        · have him : i.val = m := by omega
          simp only [Vp, hi, dite_false]
          obtain ⟨hlam_last, hext_last, _, _⟩ := mem_psi2U_iff.mp hlast
          have hvi := (hvin ⟨i.val, by omega⟩).1
          refine ⟨hmin.1.1 _ hlam_last, hext_last, ?_⟩
          simpa [him, m] using hvi
      have hglue : ∀ i : Fin m,
          IsInducedPath G (U i ∪ Vp ⟨i.val + 1, by omega⟩) ∧
          extIncidenceInt G (U i ∪ Vp ⟨i.val + 1, by omega⟩) =
            extIncidenceInt G (U i) + extIncidenceInt G (Vp ⟨i.val + 1, by omega⟩) -
              extIncidenceInt G {u} := by
        intro i
        have hUs := hU_spec i
        have hVs := hVp_spec ⟨i.val + 1, by omega⟩
        obtain ⟨_, huui, _, hnotadj⟩ := huout i
        obtain ⟨_, hv1Ne, hv1Adj⟩ := hvin ⟨i.val + 1, by omega⟩
        have huv1 : G.Adj u (vs ⟨i.val + 1, by omega⟩) := hvsimp huv.symm hv1Adj hv1Ne.symm
        have hne_uv : us i ≠ vs ⟨i.val + 1, by omega⟩ := by
          intro heq
          have hPi : IsInducedPath G (L[i.val]'(by omega)) :=
            hmin.1.1 _ (mem_psiI2U_iff.mp (hI2 i)).1
          obtain ⟨hviP, hviNe, hviAdj⟩ := hvin ⟨i.val, by omega⟩
          obtain ⟨huiP, _, hunev, _⟩ := huout i
          have huPi : u ∈ L[i.val]'(by omega) :=
            (isPathInterior_iff.mp (mem_psiI2U_iff.mp (hI2 i)).2.1).1
          rcases hPi.isInducedTree.inter_clique_le_two hcl huPi hviP huiP
            (Set.mem_insert_of_mem v huv.symm) (Set.mem_insert_of_mem v hviAdj)
            (Set.mem_insert_of_mem v (heq ▸ hv1Adj)) with h | h | h
          · exact hviNe h.symm
          · exact huui.ne h
          · exact hunev h.symm
        have hdisj := disjoint_no_edges_of_common_extremity_not_adj hG hUs.1 hVs.1
          hUs.2.2.1 hVs.2.1 hUs.2.2.2.2.2.1 hVs.2.2 huui huv1 hne_uv hnotadj
        exact isInducedPath_union_of_common_extremity hUs.1 hVs.1 hUs.2.2.1 hVs.2.1 hdisj
      let newPaths : List (Finset V) :=
        Vp ⟨0, by omega⟩ :: (List.finRange m).map fun i ↦ U i ∪ Vp ⟨i.val + 1, by omega⟩
      let lam' := lamAddList (lamSubList lam L) newPaths
      have hsupp' : ∀ Q, 0 < lam' Q → IsInducedPath G Q := by
        intro Q hQ
        rcases lamAddList_pos_iff _ _ Q hQ with hnew | hold
        · rcases List.mem_cons.mp hnew with rfl | hmap
          · exact (hVp_spec ⟨0, by omega⟩).1
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmap
            exact (hglue i).1
        · exact hmin.1.1 Q (lt_of_lt_of_le hold (lamSubList_le lam L Q))
      have htelescope : (newPaths.map (extIncidenceInt G)).sum =
          (L.map (extIncidenceInt G)).sum := by
        have hL_sum : (L.map (extIncidenceInt G)).sum =
            (∑ i : Fin m, extIncidenceInt G (L[i.val]'(by omega))) +
              extIncidenceInt G (L[m]'(by omega)) := by
          have hLsplit : L = ((List.finRange m).map fun i : Fin m ↦ L[i.val]'(by omega)) ++
              [L[m]'(by omega)] := by
            apply List.ext_getElem
            · simp [m]; omega
            · intro k hk1 hk2
              by_cases hkm : k < m
              · rw [List.getElem_append_left (by simp; omega)]
                simp [List.getElem_map, List.getElem_finRange]
              · have hkeq : k = m := by omega
                subst hkeq
                rw [List.getElem_append_right (by simp)]
                simp
          conv_lhs => rw [hLsplit]
          rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            List.map_map]
          congr 1
        have hnew_sum : (newPaths.map (extIncidenceInt G)).sum =
            extIncidenceInt G (Vp ⟨0, by omega⟩) +
              ∑ i : Fin m, extIncidenceInt G (U i ∪ Vp ⟨i.val + 1, by omega⟩) := by
          simp only [newPaths, List.map_cons, List.sum_cons, List.map_map]
          congr 1
        rw [hL_sum, hnew_sum]
        have hVp_last : Vp ⟨m, by omega⟩ = L[m]'(by omega) := by simp [Vp]
        have h1 : ∑ i : Fin m, extIncidenceInt G (U i ∪ Vp ⟨i.val + 1, by omega⟩) =
            ∑ i : Fin m, (extIncidenceInt G (U i) + extIncidenceInt G (Vp ⟨i.val + 1, by omega⟩) -
              extIncidenceInt G {u}) :=
          Finset.sum_congr rfl fun i _ ↦ (hglue i).2
        have h2 : ∑ i : Fin m, extIncidenceInt G (L[i.val]'(by omega)) =
            ∑ i : Fin m, (extIncidenceInt G (U i) + extIncidenceInt G (Vp ⟨i.val, by omega⟩) -
              extIncidenceInt G {u}) :=
          Finset.sum_congr rfl fun i _ ↦ (hU_spec i).2.2.2.2.2.2.2
        rw [h1, h2]
        have hshift : extIncidenceInt G (Vp ⟨0, by omega⟩) +
              ∑ i : Fin m, extIncidenceInt G (Vp ⟨i.val + 1, by omega⟩) =
            (∑ i : Fin m, extIncidenceInt G (Vp ⟨i.val, by omega⟩)) +
              extIncidenceInt G (Vp ⟨m, by omega⟩) := by
          have hL1 := Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ extIncidenceInt G (Vp i))
          have hL2 := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ extIncidenceInt G (Vp i))
          exact hL1.symm.trans hL2
        rw [← hVp_last]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        funext idx
        have hs := congrFun hshift idx
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hs ⊢
        linarith
      have hvec' : pathCombInt G lam' = pathCombInt G lam := by
        rw [pathCombInt_lamAddList, pathCombInt_lamSubList G lam L hL_nodup hL_pos, htelescope]
        abel
      obtain ⟨hmin', hdel'⟩ := isPathMinimizer_of_pathCombInt_eq hmin hsupp' hvec'
      have hx_in_Vp0 : x ∈ Vp ⟨0, by omega⟩ := hv0 ▸ (hVp_spec ⟨0, by omega⟩).2.2
      have hx_ne_u : x ≠ u := hv0 ▸ (hvin ⟨0, by omega⟩).2.1
      have hvx : G.Adj v x := hv0 ▸ (hvin ⟨0, by omega⟩).2.2
      have hVp0_not_v : v ∉ Vp ⟨0, by omega⟩ := by
        have hsub : Vp ⟨0, by omega⟩ ⊆ L[0]'(by omega) := by
          rw [← (hU_spec ⟨0, hm_pos⟩).2.2.2.2.1]; exact Finset.subset_union_right
        exact fun hv0P ↦ (mem_psiI2U_iff.mp (hI2 ⟨0, hm_pos⟩)).2.2.1 (hsub hv0P)
      have hVp0_psi2 : Vp ⟨0, by omega⟩ ∈ psi2U G v lam' u := by
        rw [mem_psi2U_iff]
        exact ⟨lamAddList_pos_of_mem _ _ List.mem_cons_self, (hVp_spec ⟨0, by omega⟩).2.1,
          hVp0_not_v, x, hx_in_Vp0, hx_ne_u, hvx⟩
      refine ⟨lam', hmin', hdel' u, mem_K2U_iff.mpr ⟨hx_ne_u, hvx, _, hVp0_psi2, hx_in_Vp0⟩,
        ?_, ?_⟩
      · intro Q hQ
        have hQpos : 0 < lam' Q := by
          have h1 : lam Q ≤ lam' Q := by
            have := lamAddList_ge (lamSubList lam L) newPaths Q
            rwa [lamSubList_apply_of_notMem lam L (hL_not_I1 Q hQ)] at this
          have := (mem_psiI1U_iff.mp hQ).1; omega
        obtain ⟨_, b, c, d⟩ := mem_psiI1U_iff.mp hQ
        exact mem_psiI1U_iff.mpr ⟨hQpos, b, c, d⟩
      · intro Q hQ
        have hQpos : 0 < lam' Q := by
          have h1 : lam Q ≤ lam' Q := by
            have := lamAddList_ge (lamSubList lam L) newPaths Q
            rwa [lamSubList_apply_of_notMem lam L (hL_not_UV Q hQ)] at this
          have := (mem_psiUV_iff.mp hQ).1; omega
        obtain ⟨_, b, c⟩ := mem_psiUV_iff.mp hQ
        exact mem_psiUV_iff.mpr ⟨hQpos, b, c⟩
  -- Completeness to `K_Ψ` for `Ψ_{I_1}^u`, `Ψ_u^v`, and `Ψ_{I_2}^u \ Ψ_{K_Ψ}`
  have hcomplete_I1 : ∀ P ∈ psiI1U G v lam u, ∀ w ∈ P, G.Adj u w →
      w ∈ commonNeighborsFinset G (insert u (Kpsi : Set V)) := by
    intro P hP w hwP huw
    rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Set.mem_insert_iff.mp hmem with rfl | hwK
      · exact huw.ne rfl
      · obtain ⟨hwu, hvw⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hwK).1
        exact (mem_psiI1U_iff.mp hP).2.2.2 w hwP hwu ((G.mem_neighborFinset v w).mp hvw)
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hyK
      · exact huw.symm
      · obtain ⟨lam', hmin', hdel', hyK', hI1', _⟩ := hreorg y hyK
        have hdel'_ne : deltaEdge G z_star v lam' u ≠ 0 := hdel' ▸ hdel
        exact (delta_eq_zero_or_psiI1_complete hG hz hvsimp huv hmin').resolve_left hdel'_ne
          P (hI1' P hP) w hwP huw y hyK'
  have hcomplete_UV : ∀ P ∈ psiUV v lam u, ∀ w ∈ P, G.Adj u w → w ≠ v →
      w ∈ commonNeighborsFinset G (insert u (Kpsi : Set V)) := by
    intro P hP w hwP huw hwv
    have hPind : IsInducedPath G P := hmin.1.1 P (mem_psiUV_iff.mp hP).1
    have huP := (mem_psiUV_iff.mp hP).2.1
    have hvP := (mem_psiUV_iff.mp hP).2.2
    rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Set.mem_insert_iff.mp hmem with rfl | hwK
      · exact huw.ne rfl
      · obtain ⟨hwu, hvw⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hwK).1
        rcases hPind.isInducedTree.inter_clique_le_two hcl hvP huP hwP
          (Set.mem_insert v _) (Set.mem_insert_of_mem v huv.symm)
          (Set.mem_insert_of_mem v ((G.mem_neighborFinset v w).mp hvw)) with h | h | h
        · exact huv.ne.symm h
        · exact hwv h.symm
        · exact hwu h.symm
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hyK
      · exact huw.symm
      · obtain ⟨lam', hmin', hdel', hyK', _, hUV'⟩ := hreorg y hyK
        have hdel'_ne : deltaEdge G z_star v lam' u ≠ 0 := hdel' ▸ hdel
        exact (delta_eq_zero_or_psiUV_complete hG hz hvsimp huv hmin').resolve_left hdel'_ne
          P (hUV' P hP) w hwP huw y hyK'
  let psiK : Finset (Finset V) :=
    (psi2U G v lam u ∪ psiI2U G v lam u).filter fun P ↦ ∃ w ∈ Kpsi, w ∈ P
  let psiI2_rem : Finset (Finset V) := (psiI2U G v lam u).filter fun P ↦ ¬ ∃ w ∈ Kpsi, w ∈ P
  have hpsi2_sub : psi2U G v lam u ⊆ psiK := by
    intro P hP
    obtain ⟨_, _, _, w, hwP, hwu, hvw⟩ := mem_psi2U_iff.mp hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hP, w,
      (hKpsi_mem w).mpr (ReachK.base (mem_K2U_iff.mpr ⟨hwu, hvw, P, hP, hwP⟩)), hwP⟩
  have hcomplete_I2_rem : ∀ P ∈ psiI2_rem, ∀ w ∈ P, G.Adj u w →
      w ∈ (commonNeighborsFinset G (insert u (Kpsi : Set V))).erase v := by
    intro P hPrem w hwP huw
    obtain ⟨hPI2, hnoK⟩ := Finset.mem_filter.mp hPrem
    obtain ⟨_, _, hvnotP, w_in, hwinP, hwinNe, hwinAdj⟩ := mem_psiI2U_iff.mp hPI2
    have hwv : w ≠ v := fun h ↦ hvnotP (h ▸ hwP)
    refine Finset.mem_erase.mpr ⟨hwv, ?_⟩
    rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Set.mem_insert_iff.mp hmem with rfl | hwK
      · exact huw.ne rfl
      · exact hnoK ⟨w, hwK, hwP⟩
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hyK
      · exact huw.symm
      · by_cases hww : w = w_in
        · subst hww
          obtain ⟨_, hvy⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hyK).1
          have hne : w ≠ y := fun h ↦ hnoK ⟨y, hyK, h ▸ hwinP⟩
          exact hvsimp hwinAdj ((G.mem_neighborFinset v y).mp hvy) hne
        · by_contra hnot
          have hreach : ReachK G v u lam w_in :=
            ReachK.step hPI2 hwinP hwinNe hwinAdj hwP huw hww ((hKpsi_mem y).mp hyK) hnot
          exact hnoK ⟨w_in, (hKpsi_mem w_in).mpr hreach, hwinP⟩
  -- Apply inequality (6) at `(u, K_Ψ)`
  have hKpsi_sub : (Kpsi : Set V) ⊆ G.neighborSet u := by
    intro w hw
    obtain ⟨hwu, hvw⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hw).1
    exact hvsimp huv.symm ((G.mem_neighborFinset v w).mp hvw) hwu.symm
  have hKpsi_cl : G.IsClique (Kpsi : Set V) := by
    intro a ha b hb hab
    have haN := (G.mem_neighborFinset v a).mp (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have hbN := (G.mem_neighborFinset v b).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2
    exact hvsimp haN hbN hab
  have hineq := (mem_pathCone_iff.mp hz).2.2 u Kpsi hKpsi_sub hKpsi_cl
  rw [pathInequalityLHS_eq] at hineq
  have hineq_int :
      (∑ z ∈ commonNeighborsFinset G (insert u (Kpsi : Set V)), edgeIntVal z_star u z) +
      2 * (∑ w ∈ Kpsi, edgeIntVal z_star u w) ≤ 2 * z_star (.inl u) := by
    have hcast1 : ∑ z ∈ commonNeighborsFinset G (insert u (Kpsi : Set V)),
        edgeVal (intToReal z_star) u z =
        ((∑ z ∈ commonNeighborsFinset G (insert u (Kpsi : Set V)),
          edgeIntVal z_star u z : ℤ) : ℝ) := by
      rw [Int.cast_sum]; exact Finset.sum_congr rfl fun z _ ↦ edgeVal_intToReal z_star u z
    have hcast2 : ∑ w ∈ Kpsi, edgeVal (intToReal z_star) u w =
        ((∑ w ∈ Kpsi, edgeIntVal z_star u w : ℤ) : ℝ) := by
      rw [Int.cast_sum]; exact Finset.sum_congr rfl fun w _ ↦ edgeVal_intToReal z_star u w
    rw [hcast1, hcast2, intToReal_apply] at hineq
    exact_mod_cast hineq
  -- Term 2: `∑_{w ∈ K_Ψ} y*_{uw} = λ(Ψ_{K_Ψ})`
  have hterm2 : ∑ w ∈ Kpsi, edgeIntVal z_star u w = ∑ P ∈ psiK, (lam P : ℤ) := by
    have heq_prime : ∑ w ∈ Kpsi, edgeIntVal z_star u w =
        ∑ w ∈ Kpsi, edgeIntVal (pathCombInt G lam) u w := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have huw : G.Adj u w := hKpsi_sub hw
      have hvw : G.Adj v w :=
        (G.mem_neighborFinset v w).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
      rw [edgeIntVal_of_adj _ huw, edgeIntVal_of_adj _ huw]
      have hvnot_e : v ∉ s(u, w) := by
        rw [Sym2.mem_iff]; push Not; exact ⟨huv.ne.symm, hvw.ne⟩
      exact (hmin.1.2.2.2 ⟨s(u, w), huw⟩ hvnot_e).symm
    rw [heq_prime]
    have hcomm : ∑ w ∈ Kpsi, edgeIntVal (pathCombInt G lam) u w =
        ∑ P : Finset V, ∑ w ∈ Kpsi, if u ∈ P ∧ w ∈ P then (lam P : ℤ) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w hw ↦ edgeIntVal_pathCombInt G lam (hKpsi_sub hw)
    rw [hcomm]
    have hinner : ∀ P : Finset V,
        (∑ w ∈ Kpsi, if u ∈ P ∧ w ∈ P then (lam P : ℤ) else 0) =
          if P ∈ psiK then (lam P : ℤ) else 0 := by
      intro P
      by_cases hlam0 : lam P = 0
      · simp [hlam0]
      · have hlamP : 0 < lam P := Nat.pos_of_ne_zero hlam0
        have hP : IsInducedPath G P := hmin.1.1 P hlamP
        by_cases hPK : P ∈ psiK
        · rw [ite_eq_left hPK]
          obtain ⟨hU, w, hwK, hwP⟩ := Finset.mem_filter.mp hPK
          have huP : u ∈ P := by
            rcases Finset.mem_union.mp hU with h | h
            · exact (isPathExtremity_iff.mp (mem_psi2U_iff.mp h).2.1).1
            · exact (isPathInterior_iff.mp (mem_psiI2U_iff.mp h).2.1).1
          have hw_er := Finset.mem_erase.mp (Finset.mem_filter.mp hwK).1
          rw [Finset.sum_eq_single w]
          · simp [huP, hwP]
          · intro y hy hyw
            have hy_er := Finset.mem_erase.mp (Finset.mem_filter.mp hy).1
            have hnot : ¬ (u ∈ P ∧ y ∈ P) := fun ⟨_, hyP⟩ ↦ by
              rcases hP.isInducedTree.inter_clique_le_two hcl huP hwP hyP
                (Set.mem_insert_of_mem v huv.symm)
                (Set.mem_insert_of_mem v ((G.mem_neighborFinset v w).mp hw_er.2))
                (Set.mem_insert_of_mem v ((G.mem_neighborFinset v y).mp hy_er.2)) with h | h | h
              · exact hw_er.1 h.symm
              · exact hy_er.1 h.symm
              · exact hyw h.symm
            simp [hnot]
          · intro hnot; exact absurd hwK hnot
        · rw [ite_eq_right hPK]
          refine Finset.sum_eq_zero fun w hwK ↦ ?_
          have hw_er := Finset.mem_erase.mp (Finset.mem_filter.mp hwK).1
          have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw_er.2
          have hnot : ¬ (u ∈ P ∧ w ∈ P) := fun ⟨huP, hwP⟩ ↦ by
            by_cases hvP : v ∈ P
            · rcases hP.isInducedTree.inter_clique_le_two hcl hvP huP hwP
                (Set.mem_insert v _) (Set.mem_insert_of_mem v huv.symm)
                (Set.mem_insert_of_mem v hvw) with h | h | h
              · exact huv.ne.symm h
              · exact hvw.ne h
              · exact hw_er.1 h.symm
            · rcases isPathExtremity_or_isPathInterior (G := G) huP with hext | hint
              · exact hPK (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
                  (mem_psi2U_iff.mpr ⟨hlamP, hext, hvP, w, hwP, hw_er.1, hvw⟩), w, hwK, hwP⟩)
              · exact hPK (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
                  (mem_psiI2U_iff.mpr ⟨hlamP, hint, hvP, w, hwP, hw_er.1, hvw⟩), w, hwK, hwP⟩)
          simp [hnot]
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  -- Term 1: lower bound `∑_{z ∈ C(K_Ψ ∪ {u})} y*_{uz}`
  let CK := commonNeighborsFinset G (insert u (Kpsi : Set V))
  have hvCK : v ∈ CK := by
    rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Set.mem_insert_iff.mp hmem with rfl | hvK
      · exact huv.ne rfl
      · exact G.notMem_neighborFinset_self v (Finset.mem_erase.mp (Finset.mem_filter.mp hvK).1).2
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hyK
      · exact huv.symm
      · exact (G.mem_neighborFinset v y).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hyK).1).2
  have hterm1_split : ∑ z ∈ CK, edgeIntVal z_star u z =
      edgeIntVal z_star u v + ∑ z ∈ CK.erase v, edgeIntVal (pathCombInt G lam) u z := by
    rw [← Finset.add_sum_erase _ _ hvCK]
    congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨hzv, hzCK⟩ := Finset.mem_erase.mp hz
    have huz : G.Adj u z :=
      ((mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp hzCK)).2 u
        (Set.mem_insert u _)).symm
    rw [edgeIntVal_of_adj _ huz, edgeIntVal_of_adj _ huz]
    have hvnot_e : v ∉ s(u, z) := by
      rw [Sym2.mem_iff]; push Not; exact ⟨huv.ne.symm, hzv.symm⟩
    exact (hmin.1.2.2.2 ⟨s(u, z), huz⟩ hvnot_e).symm
  have hterm1_comm : ∑ z ∈ CK.erase v, edgeIntVal (pathCombInt G lam) u z =
      ∑ P : Finset V, ∑ z ∈ CK.erase v, if u ∈ P ∧ z ∈ P then (lam P : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzCK := (Finset.mem_erase.mp hz).2
    have huz : G.Adj u z :=
      ((mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp hzCK)).2 u
        (Set.mem_insert u _)).symm
    exact edgeIntVal_pathCombInt G lam huz
  have hdisj_I1_rem : Disjoint (psiI1U G v lam u) psiI2_rem := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨w, hwP, hwu, hvw⟩ := (mem_psiI2U_iff.mp (Finset.mem_filter.mp h2).1).2.2.2
    exact (mem_psiI1U_iff.mp h1).2.2.2 w hwP hwu hvw
  have hdisj_UV_rem : Disjoint (psiUV v lam u) (psiI1U G v lam u ∪ psiI2_rem) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    have hvP := (mem_psiUV_iff.mp h1).2.2
    rcases Finset.mem_union.mp h2 with h | h
    · exact (mem_psiI1U_iff.mp h).2.2.1 hvP
    · exact (mem_psiI2U_iff.mp (Finset.mem_filter.mp h).1).2.2.1 hvP
  have hinner_ge : ∀ P : Finset V,
      (if P ∈ psiUV v lam u then (lam P : ℤ)
       else if P ∈ psiI1U G v lam u ∪ psiI2_rem then 2 * (lam P : ℤ) else 0) ≤
      ∑ z ∈ CK.erase v, if u ∈ P ∧ z ∈ P then (lam P : ℤ) else 0 := by
    intro P
    by_cases h1 : P ∈ psiUV v lam u
    · rw [ite_eq_left h1]
      obtain ⟨hlamP, huP, hvP⟩ := mem_psiUV_iff.mp h1
      have hP : IsInducedPath G P := hmin.1.1 P hlamP
      have hP_ne_uv : P ≠ ({u, v} : Finset V) := fun h ↦ by subst h; omega
      obtain ⟨z, hzP, hzv, huz⟩ := exists_neighbor_ne_of_psiUV hvsimp huv hP huP hvP hP_ne_uv
      have hzCK : z ∈ CK.erase v :=
        Finset.mem_erase.mpr ⟨hzv, hcomplete_UV P h1 z hzP huz hzv⟩
      calc (lam P : ℤ) = (if u ∈ P ∧ z ∈ P then (lam P : ℤ) else 0) := by simp [huP, hzP]
        _ ≤ ∑ x ∈ CK.erase v, if u ∈ P ∧ x ∈ P then (lam P : ℤ) else 0 :=
          Finset.single_le_sum (f := fun x ↦ if u ∈ P ∧ x ∈ P then (lam P : ℤ) else 0)
            (fun x _ ↦ by split_ifs <;> omega) hzCK
    · rw [ite_eq_right h1]
      by_cases h2 : P ∈ psiI1U G v lam u ∪ psiI2_rem
      · rw [ite_eq_left h2]
        have hpair : ∃ a b : V, a ≠ b ∧ u ∈ P ∧ a ∈ P ∧ b ∈ P ∧
            a ∈ CK.erase v ∧ b ∈ CK.erase v := by
          rcases Finset.mem_union.mp h2 with hI1 | hrem
          · obtain ⟨_, huint, hvnotP, _⟩ := mem_psiI1U_iff.mp hI1
            obtain ⟨huP, a, haP, b, hbP, hab, hua, hub⟩ := isPathInterior_iff.mp huint
            exact ⟨a, b, hab, huP, haP, hbP,
              Finset.mem_erase.mpr ⟨fun h ↦ hvnotP (h ▸ haP), hcomplete_I1 P hI1 a haP hua⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ hvnotP (h ▸ hbP), hcomplete_I1 P hI1 b hbP hub⟩⟩
          · obtain ⟨hPI2, _⟩ := Finset.mem_filter.mp hrem
            obtain ⟨_, huint, _, _⟩ := mem_psiI2U_iff.mp hPI2
            obtain ⟨huP, a, haP, b, hbP, hab, hua, hub⟩ := isPathInterior_iff.mp huint
            exact ⟨a, b, hab, huP, haP, hbP,
              hcomplete_I2_rem P hrem a haP hua, hcomplete_I2_rem P hrem b hbP hub⟩
        obtain ⟨a, b, hab, huP, haP, hbP, haE, hbE⟩ := hpair
        have hsub : ({a, b} : Finset V) ⊆ CK.erase v := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact haE
          · exact (Finset.mem_singleton.mp hx') ▸ hbE
        calc 2 * (lam P : ℤ)
            = ∑ x ∈ ({a, b} : Finset V), if u ∈ P ∧ x ∈ P then (lam P : ℤ) else 0 := by
              rw [Finset.sum_pair hab]; simp [huP, haP, hbP]; ring
          _ ≤ ∑ x ∈ CK.erase v, if u ∈ P ∧ x ∈ P then (lam P : ℤ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by split_ifs <;> omega
      · rw [ite_eq_right h2]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
  have hterm1_ge :
      edgeIntVal z_star u v + (∑ P ∈ psiUV v lam u, (lam P : ℤ)) +
      2 * (∑ P ∈ psiI1U G v lam u, (lam P : ℤ)) + 2 * (∑ P ∈ psiI2_rem, (lam P : ℤ)) ≤
      ∑ z ∈ CK, edgeIntVal z_star u z := by
    rw [hterm1_split, hterm1_comm]
    have hrest :
        (∑ P ∈ psiUV v lam u, (lam P : ℤ)) +
        2 * (∑ P ∈ psiI1U G v lam u, (lam P : ℤ)) + 2 * (∑ P ∈ psiI2_rem, (lam P : ℤ)) ≤
        ∑ P : Finset V, ∑ z ∈ CK.erase v, if u ∈ P ∧ z ∈ P then (lam P : ℤ) else 0 := by
      calc (∑ P ∈ psiUV v lam u, (lam P : ℤ)) +
            2 * (∑ P ∈ psiI1U G v lam u, (lam P : ℤ)) + 2 * (∑ P ∈ psiI2_rem, (lam P : ℤ))
          = (∑ P ∈ psiUV v lam u, (lam P : ℤ)) +
            ∑ P ∈ psiI1U G v lam u ∪ psiI2_rem, 2 * (lam P : ℤ) := by
            rw [Finset.sum_union hdisj_I1_rem, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ = ∑ P : Finset V,
              (if P ∈ psiUV v lam u then (lam P : ℤ)
               else if P ∈ psiI1U G v lam u ∪ psiI2_rem then 2 * (lam P : ℤ) else 0) := by
            have h1 : ∀ P : Finset V,
                (if P ∈ psiUV v lam u then (lam P : ℤ)
                 else if P ∈ psiI1U G v lam u ∪ psiI2_rem then 2 * (lam P : ℤ) else 0) =
                (if P ∈ psiUV v lam u then (lam P : ℤ) else 0) +
                (if P ∈ psiI1U G v lam u ∪ psiI2_rem then 2 * (lam P : ℤ) else 0) := by
              intro P
              by_cases hA : P ∈ psiUV v lam u
              · have hB : P ∉ psiI1U G v lam u ∪ psiI2_rem :=
                  Finset.disjoint_left.mp hdisj_UV_rem hA
                simp [hA, hB]
              · simp [hA]
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
        _ ≤ _ := Finset.sum_le_sum fun P _ ↦ hinner_ge P
    linarith
  have hsum_2_I2 :
      (∑ P ∈ psi2U G v lam u, (lam P : ℤ)) + (∑ P ∈ psiI2U G v lam u, (lam P : ℤ)) =
        (∑ P ∈ psiK, (lam P : ℤ)) + ∑ P ∈ psiI2_rem, (lam P : ℤ) := by
    have hd1 : Disjoint (psi2U G v lam u) (psiI2U G v lam u) := by
      rw [Finset.disjoint_left]
      intro P h1 h2
      exact not_isPathExtremity_and_isPathInterior (mem_psi2U_iff.mp h1).2.1
        (mem_psiI2U_iff.mp h2).2.1
    have hd2 : Disjoint psiK psiI2_rem := by
      rw [Finset.disjoint_left]
      intro P h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hU : psi2U G v lam u ∪ psiI2U G v lam u = psiK ∪ psiI2_rem := by
      ext P
      simp only [psiK, psiI2_rem, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases hex : ∃ w ∈ Kpsi, w ∈ P
        · exact Or.inl ⟨h, hex⟩
        · rcases h with h2 | hI2
          · exact absurd (Finset.mem_filter.mp (hpsi2_sub h2)).2 hex
          · exact Or.inr ⟨hI2, hex⟩
      · rintro (⟨h, _⟩ | ⟨hI2, _⟩)
        · exact h
        · exact Or.inr hI2
    rw [← Finset.sum_union hd1, hU, Finset.sum_union hd2]
  have hxu_eq : z_star (.inl u) = pathCombInt G lam (.inl u) :=
    (hmin.1.2.2.1 u huv.ne).symm
  have hdecomp := pathCombInt_u_decomp hpsiU_empty
  have huv_eq := edgeIntVal_uv_eq_sum_psiUV (lam := lam) huv
  simp only [deltaEdge_eq] at hpos
  linarith

private theorem pathCombInt_isIntConeComb {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : Finset V → ℕ} (hsupp : ∀ P, 0 < lam P → IsInducedPath G P) :
    IsIntConeComb (inducedPathIntVectors G) (pathCombInt G lam) := by
  classical
  let sP : Finset (Finset V) := Finset.univ.filter fun P ↦ 0 < lam P
  let s : Finset (ExtIntVec G) := sP.image (extIncidenceInt G)
  have hsub : (s : Set (ExtIntVec G)) ⊆ inducedPathIntVectors G := by
    intro z hz
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact mem_inducedPathIntVectors_iff.mpr ⟨P, hsupp P (Finset.mem_filter.mp hP).2, rfl⟩
  let lam' : ExtIntVec G → ℕ :=
    fun z ↦ ∑ P ∈ sP.filter (fun P ↦ extIncidenceInt G P = z), lam P
  rw [isIntConeComb_iff]
  refine ⟨s, hsub, lam', ?_⟩
  have h1 : pathCombInt G lam = ∑ P ∈ sP, (lam P : ℤ) • extIncidenceInt G P := by
    rw [pathCombInt_eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro P _ hPf
    have h0 : lam P = 0 := by
      have : ¬ 0 < lam P := fun h ↦ hPf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    simp [h0]
  rw [h1]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := sP) (t := s) (g := extIncidenceInt G)
    (fun P hP ↦ Finset.mem_image_of_mem _ hP) (fun P ↦ (lam P : ℤ) • extIncidenceInt G P)
  rw [← hfiber]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [lam', Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [(Finset.mem_filter.mp hP).2]

/-- Core induction step for Theorem 2.11: every integer point in `𝒞_P(G)` for a chordal graph `G`
is a nonnegative integer combination of induced path extended incidence vectors. -/
private theorem int_pathCone_isIntConeComb_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsChordal →
      ∀ z : ExtIntVec G, intToReal z ∈ pathCone G →
        IsIntConeComb (inducedPathIntVectors G) z := by
  intro n
  induction n with
  | zero =>
    intro V _ G hcard _ z _
    have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hz : z = 0 := by
      funext idx
      cases idx with
      | inl v => exact hV.elim v
      | inr e =>
        have hf : False := by
          rcases e with ⟨e, _⟩
          exact Sym2.ind (fun a _ ↦ hV.elim a) e
        exact hf.elim
    rw [hz]
    exact isIntConeComb_iff.mpr ⟨∅, by simp, fun _ ↦ 0, by simp⟩
  | succ m ih =>
    intro V _ G hcard hG z hzC
    classical
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hvsimp⟩ := hG.exists_isSimplicial
    let V' := {x : V // x ≠ v}
    let G' : SimpleGraph V' := G.induce {x : V | x ≠ v}
    have hcard' : Fintype.card V' = m := by
      have h1 : Fintype.card {x : V // ¬ x = v} = Fintype.card V - Fintype.card {x : V // x = v} :=
        Fintype.card_subtype_compl (fun x : V ↦ x = v)
      have h0 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
      rw [h0, hcard] at h1
      have h2 : Fintype.card V' = Fintype.card {x : V // ¬ x = v} :=
        Fintype.card_congr (Equiv.refl _)
      omega
    have hG' : G'.IsChordal := hG.induce _
    have hz'C : intToReal (restrictExtInt G v z) ∈ pathCone G' := by
      rw [← restrictExt_intToReal]
      exact restrictExt_mem_pathCone hzC
    obtain ⟨s', hs', lam', hsum'⟩ := isIntConeComb_iff.mp (ih G' hcard' hG' _ hz'C)
    have hP_of_z : ∀ w ∈ s', ∃ P' : Finset V', IsInducedPath G' P' ∧ w = extIncidenceInt G' P' :=
      fun w hw ↦ mem_inducedPathIntVectors_iff.mp (hs' hw)
    let pickP : ExtIntVec G' → Finset V' := fun w ↦
      if h : w ∈ s' then (hP_of_z w h).choose else ∅
    let lam₀ : Finset V → ℕ := fun P ↦
      ∑ w ∈ s'.filter (fun w ↦ liftFinsetDel v (pickP w) = P), lam' w
    have hlam₀_valid : IsPathValid G z v lam₀ := by
      have hsupp₀ : ∀ P, 0 < lam₀ P → IsInducedPath G P ∧ v ∉ P := by
        intro P hP
        obtain ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hP)
        obtain ⟨hws', hlift_eq⟩ := Finset.mem_filter.mp hw
        have hP' : IsInducedPath G' (pickP w) := by
          simp only [pickP, hws', dite_true]; exact (hP_of_z w hws').choose_spec.1
        rw [← hlift_eq]
        exact ⟨isInducedPath_liftFinsetDel hP', notMem_liftFinsetDel v _⟩
      have hcomb₀ : pathCombInt G lam₀ =
          ∑ w ∈ s', (lam' w : ℤ) • extIncidenceInt G (liftFinsetDel v (pickP w)) := by
        have h1 : pathCombInt G lam₀ =
            ∑ P : Finset V, ∑ w ∈ s'.filter (fun w ↦ liftFinsetDel v (pickP w) = P),
              (lam' w : ℤ) • extIncidenceInt G (liftFinsetDel v (pickP w)) := by
          rw [pathCombInt_eq]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          simp only [lam₀, Nat.cast_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [(Finset.mem_filter.mp hw).2]
        rw [h1]
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      have hrest_eq : ∀ w ∈ s', ∀ x : V',
          extIncidenceInt G (liftFinsetDel v (pickP w)) (.inl x.1) = w (.inl x) := by
        intro w hw x
        have heq : w = extIncidenceInt G' (pickP w) := by
          simp only [pickP, hw, dite_true]; exact (hP_of_z w hw).choose_spec.2
        conv_rhs => rw [heq]
        rw [extIncidenceInt_inl, extIncidenceInt_inl]
        have hmem_iff : x.1 ∈ liftFinsetDel v (pickP w) ↔ x ∈ pickP w := by
          rw [mem_liftFinsetDel_iff]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩
        by_cases hx : x ∈ pickP w
        · simp [hmem_iff.mpr hx, hx]
        · simp [mt hmem_iff.mp hx, hx]
      have hv_zero : pathCombInt G lam₀ (.inl v) = 0 := by
        rw [hcomb₀, Finset.sum_apply]
        exact Finset.sum_eq_zero fun w _ ↦ by
          simp [extIncidenceInt_inl_of_notMem G (notMem_liftFinsetDel v _)]
      have hev_zero : ∀ e : G.edgeSet, v ∈ e.1 → pathCombInt G lam₀ (.inr e) = 0 := by
        intro e hve
        rw [hcomb₀, Finset.sum_apply]
        exact Finset.sum_eq_zero fun w _ ↦ by
          have h0 : extIncidenceInt G (liftFinsetDel v (pickP w)) (.inr e) = 0 :=
            extIncidenceInt_inr_of_notMem G fun h ↦ notMem_liftFinsetDel v _ (h v hve)
          simp [h0]
      have hx_eq : ∀ x : V, x ≠ v → pathCombInt G lam₀ (.inl x) = z (.inl x) := by
        intro x hxv
        rw [hcomb₀, Finset.sum_apply]
        have h1 := congrFun hsum' (.inl ⟨x, hxv⟩)
        rw [Finset.sum_apply] at h1
        calc ∑ w ∈ s', ((lam' w : ℤ) • extIncidenceInt G (liftFinsetDel v (pickP w))) (.inl x)
            = ∑ w ∈ s', ((lam' w : ℤ) • w) (.inl ⟨x, hxv⟩) := by
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              simp only [Pi.smul_apply, smul_eq_mul, hrest_eq w hw ⟨x, hxv⟩]
          _ = restrictExtInt G v z (.inl ⟨x, hxv⟩) := h1.symm
          _ = z (.inl x) := rfl
      have he_eq : ∀ e : G.edgeSet, v ∉ e.1 → pathCombInt G lam₀ (.inr e) = z (.inr e) := by
        intro e hve
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hav : a ≠ v := fun h ↦ hve (h ▸ Sym2.mem_mk_left a b)
          have hbv : b ≠ v := fun h ↦ hve (h ▸ Sym2.mem_mk_right a b)
          let e' : G'.edgeSet := ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), he⟩
          have h1 := congrFun hsum' (.inr e')
          rw [Finset.sum_apply] at h1
          rw [hcomb₀, Finset.sum_apply]
          calc ∑ w ∈ s', ((lam' w : ℤ) • extIncidenceInt G (liftFinsetDel v (pickP w)))
                  (.inr ⟨s(a, b), he⟩)
              = ∑ w ∈ s', ((lam' w : ℤ) • w) (.inr e') := by
                refine Finset.sum_congr rfl fun w hw ↦ ?_
                have heqw : w = extIncidenceInt G' (pickP w) := by
                  simp only [pickP, hw, dite_true]; exact (hP_of_z w hw).choose_spec.2
                simp only [Pi.smul_apply, smul_eq_mul]
                congr 1
                conv_rhs => rw [heqw]
                simp only [extIncidenceInt_inr, e', Sym2.mem_iff, forall_eq_or_imp, forall_eq,
                  mem_liftFinsetDel_iff]
                by_cases ha' : (⟨a, hav⟩ : V') ∈ pickP w <;>
                by_cases hb' : (⟨b, hbv⟩ : V') ∈ pickP w <;>
                simp [ha', hb', hav, hbv]
            _ = restrictExtInt G v z (.inr e') := h1.symm
            _ = z (.inr ⟨s(a, b), he⟩) := rfl
      refine ⟨fun P hP ↦ (hsupp₀ P hP).1, ?_, hx_eq, he_eq⟩
      intro idx
      cases idx with
      | inl x =>
        by_cases hxv : x = v
        · subst hxv; rw [hv_zero]
          have hnn : (0 : ℝ) ≤ intToReal z (.inl x) := (mem_pathCone_iff.mp hzC).1 x
          rw [intToReal_apply] at hnn; exact_mod_cast hnn
        · rw [hx_eq x hxv]
      | inr e =>
        by_cases hve : v ∈ e.1
        · rw [hev_zero e hve]
          have hnn : (0 : ℝ) ≤ intToReal z (.inr e) := (mem_pathCone_iff.mp hzC).2.1 e
          rw [intToReal_apply] at hnn; exact_mod_cast hnn
        · rw [he_eq e hve]
    have hdel_nn : ∀ lam₁, IsPathValid G z v lam₁ → 0 ≤ totalDelta G z v lam₁ := by
      intro lam₁ hval₁
      change 0 ≤ ∑ u ∈ G.neighborFinset v, deltaEdge G z v lam₁ u
      refine Finset.sum_nonneg fun u hu ↦ ?_
      have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
      simp only [deltaEdge_eq, edgeIntVal_of_adj _ huv]
      have := hval₁.2.1 (.inr ⟨s(u, v), huv⟩); omega
    have hex_d : ∃ d : ℕ, ∃ lam₁, IsPathValid G z v lam₁ ∧ totalDelta G z v lam₁ = (d : ℤ) :=
      ⟨(totalDelta G z v lam₀).toNat, lam₀, hlam₀_valid,
        (Int.toNat_of_nonneg (hdel_nn lam₀ hlam₀_valid)).symm⟩
    obtain ⟨lam, hval, hlam_tot⟩ := Nat.find_spec hex_d
    have hmin : IsPathMinimizer G z v lam := by
      refine ⟨hval, fun lam₁ hval₁ ↦ ?_⟩
      have hge := Nat.find_min' hex_d ⟨lam₁, hval₁,
        (Int.toNat_of_nonneg (hdel_nn lam₁ hval₁)).symm⟩
      have hnn := hdel_nn lam₁ hval₁
      omega
    have hdel_zero : ∀ u : V, G.Adj u v → deltaEdge G z v lam u = 0 :=
      fun u huv ↦ delta_eq_zero_of_isPathMinimizer hG hzC hvsimp huv hmin
    have hv_le : pathCombInt G lam (.inl v) ≤ z (.inl v) := hval.2.1 (.inl v)
    let c : ℕ := (z (.inl v) - pathCombInt G lam (.inl v)).toNat
    let lam_final : Finset V → ℕ := fun P ↦ if P = {v} then lam P + c else lam P
    have hsupp_final : ∀ P, 0 < lam_final P → IsInducedPath G P := by
      intro P hP
      by_cases hPv : P = {v}
      · exact hPv ▸ isInducedPath_singleton G v
      · simp only [lam_final, hPv, ite_false] at hP
        exact hval.1 P hP
    have hfinal_eq : pathCombInt G lam_final = z := by
      have hdiff_v : pathCombInt G lam_final =
          pathCombInt G lam + (c : ℤ) • extIncidenceInt G {v} := by
        funext idx
        simp only [pathCombInt_eq, lam_final, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply]
        have hsplit : ∀ f : Finset V → ℤ,
            ∑ P : Finset V, f P = f {v} + ∑ P ∈ Finset.univ.erase {v}, f P :=
          fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ {v})).symm
        rw [hsplit (fun P ↦ ((if P = {v} then lam P + c else lam P : ℕ) : ℤ) *
            extIncidenceInt G P idx),
          hsplit (fun P ↦ (lam P : ℤ) * extIncidenceInt G P idx)]
        have hrest : ∑ P ∈ Finset.univ.erase {v},
              ((if P = {v} then lam P + c else lam P : ℕ) : ℤ) * extIncidenceInt G P idx =
            ∑ P ∈ Finset.univ.erase {v}, (lam P : ℤ) * extIncidenceInt G P idx := by
          refine Finset.sum_congr rfl fun P hP ↦ ?_
          simp [(Finset.mem_erase.mp hP).1]
        rw [hrest]
        simp only [ite_true, Nat.cast_add]
        ring
      rw [hdiff_v]
      funext idx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      cases idx with
      | inl x =>
        rw [extIncidenceInt_inl]
        by_cases hxv : x = v
        · subst hxv
          simp only [Finset.mem_singleton, ite_true, mul_one]
          have hc : (c : ℤ) = z (.inl x) - pathCombInt G lam (.inl x) :=
            Int.toNat_of_nonneg (by omega)
          linarith
        · simp only [Finset.mem_singleton, hxv, ite_false, mul_zero, add_zero]
          exact hval.2.2.1 x hxv
      | inr e =>
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hsv : extIncidenceInt G {v} (.inr ⟨s(a, b), he⟩) = 0 :=
            extIncidenceInt_inr_of_notMem G fun h ↦
              G.ne_of_adj he ((Finset.mem_singleton.mp (h a (Sym2.mem_mk_left a b))).trans
                (Finset.mem_singleton.mp (h b (Sym2.mem_mk_right a b))).symm)
          rw [hsv, mul_zero, add_zero]
          by_cases hve : v ∈ s(a, b)
          · rcases Sym2.mem_iff.mp hve with rfl | rfl
            · have h0 := hdel_zero b he.symm
              simp only [deltaEdge_eq, edgeIntVal_of_adj _ he.symm] at h0
              have hswap : (⟨s(b, v), he.symm⟩ : G.edgeSet) = ⟨s(v, b), he⟩ :=
                Subtype.ext Sym2.eq_swap
              rw [hswap] at h0; omega
            · have h0 := hdel_zero a he
              simp only [deltaEdge_eq, edgeIntVal_of_adj _ he] at h0; omega
          · exact hval.2.2.2 ⟨s(a, b), he⟩ hve
    rw [← hfinal_eq]
    exact pathCombInt_isIntConeComb G hsupp_final

/-- **Theorem 2.11 / Conjecture 2.4** (`the:Hilbertbasisinducedpath` / `conj:hbPath`,
`main.tex:537-539, 683-685`):
For every finite chordal graph `G`, the extended incidence vectors of induced paths of `G` form a
Hilbert basis of the polyhedral cone `𝒞_P(G)`. -/
theorem hilbertBasis_pathCone {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsChordal) :
    IsHilbertBasisOf (inducedPathIntVectors G) (pathCone G) := by
  classical
  let RowIdx := {p : V × Finset V // (p.2 : Set V) ⊆ G.neighborSet p.1 ∧ G.IsClique (p.2 : Set V)}
  let A : Matrix RowIdx (ExtIdx G) ℤ := fun r idx ↦
    match idx with
    | .inl v => if v = r.1.1 then -2 else 0
    | .inr e =>
      if r.1.1 ∈ e.1 then
        if ∃ u ∈ r.1.2, u ∈ e.1 then 2
        else if ∃ u ∈ commonNeighborsFinset G (insert r.1.1 (r.1.2 : Set V)), u ∈ e.1 then 1
        else 0
      else 0
  have hrow_dot : ∀ (r : RowIdx) (z : ExtVec G),
      (A.map (Int.cast : ℤ → ℝ) *ᵥ z) r =
        pathInequalityLHS G r.1.1 r.1.2 z - 2 * z (.inl r.1.1) := by
    intro ⟨⟨w, K⟩, hKsub, hKcl⟩ z
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pathInequalityLHS_eq]
    have hV_sum : ∑ v : V, (A.map (Int.cast : ℤ → ℝ)) ⟨(w, K), hKsub, hKcl⟩ (.inl v) * z (.inl v) =
        -2 * z (.inl w) := by
      rw [Finset.sum_eq_single w]
      · rw [Matrix.map_apply]; simp [A]
      · intro v _ hvw; rw [Matrix.map_apply]; simp [A, hvw]
      · intro h; exact absurd (Finset.mem_univ w) h
    have hdisj_KC : Disjoint K (commonNeighborsFinset G (insert w (K : Set V))) := by
      rw [Finset.disjoint_left]
      intro u huK huC
      exact (mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp huC)).1
        (Set.mem_insert_of_mem w huK)
    have hE_sum : ∑ e : G.edgeSet,
          (A.map (Int.cast : ℤ → ℝ)) ⟨(w, K), hKsub, hKcl⟩ (.inr e) * z (.inr e) =
        (∑ u ∈ commonNeighborsFinset G (insert w (K : Set V)), edgeVal z w u) +
          2 * ∑ u ∈ K, edgeVal z w u := by
      have hsum_set : ∀ S : Finset V, (hS : ∀ u ∈ S, G.Adj w u) →
          ∑ u ∈ S, edgeVal z w u =
            ∑ e ∈ S.attach.image
              (fun u ↦ (⟨s(w, u.1), G.mem_edgeSet.mpr (hS u.1 u.2)⟩ : G.edgeSet)),
              z (.inr e) := by
        intro S hS
        rw [Finset.sum_image]
        · rw [← Finset.sum_attach S (fun u ↦ edgeVal z w u)]
          refine Finset.sum_congr rfl fun ⟨u, hu⟩ _ ↦ edgeVal_of_adj z (hS u hu)
        · intro ⟨u₁, hu₁⟩ _ ⟨u₂, _⟩ _ heq
          apply Subtype.ext
          have h1 := congrArg Subtype.val heq
          dsimp only at h1
          rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨_, h2'⟩
          · exact h
          · exact absurd h2'.symm (hS u₁ hu₁).ne
      have hK_adj : ∀ u ∈ K, G.Adj w u := fun u hu ↦ hKsub hu
      have hC_adj : ∀ u ∈ commonNeighborsFinset G (insert w (K : Set V)), G.Adj w u := fun u hu ↦
        ((mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp hu)).2 w
          (Set.mem_insert w _)).symm
      let EK : Finset G.edgeSet :=
        K.attach.image fun u ↦ (⟨s(w, u.1), G.mem_edgeSet.mpr (hK_adj u.1 u.2)⟩ : G.edgeSet)
      let EC : Finset G.edgeSet :=
        (commonNeighborsFinset G (insert w (K : Set V))).attach.image fun u ↦
          (⟨s(w, u.1), G.mem_edgeSet.mpr (hC_adj u.1 u.2)⟩ : G.edgeSet)
      have hEK_iff : ∀ e : G.edgeSet, e ∈ EK ↔ w ∈ e.1 ∧ ∃ u ∈ K, u ∈ e.1 := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          simp only [EK, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Subtype.mk.injEq]
          constructor
          · rintro ⟨u, huK, huw⟩
            rw [← huw]
            exact ⟨Sym2.mem_mk_left w u, u, huK, Sym2.mem_mk_right w u⟩
          · rintro ⟨hw_ab, u, huK, hu_ab⟩
            rcases Sym2.mem_iff.mp hw_ab with hwa | hwb <;>
            rcases Sym2.mem_iff.mp hu_ab with hua | hub
            · exact absurd (hwa.trans hua.symm) (hK_adj u huK).ne
            · subst hwa; subst hub; exact ⟨u, huK, rfl⟩
            · subst hwb; subst hua; exact ⟨u, huK, Sym2.eq_swap⟩
            · exact absurd (hwb.trans hub.symm) (hK_adj u huK).ne
      have hEC_iff : ∀ e : G.edgeSet, e ∈ EC ↔
          w ∈ e.1 ∧ ∃ u ∈ commonNeighborsFinset G (insert w (K : Set V)), u ∈ e.1 := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          simp only [EC, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Subtype.mk.injEq]
          constructor
          · rintro ⟨u, huC, huw⟩
            rw [← huw]
            exact ⟨Sym2.mem_mk_left w u, u, huC, Sym2.mem_mk_right w u⟩
          · rintro ⟨hw_ab, u, huC, hu_ab⟩
            rcases Sym2.mem_iff.mp hw_ab with hwa | hwb <;>
            rcases Sym2.mem_iff.mp hu_ab with hua | hub
            · exact absurd (hwa.trans hua.symm) (hC_adj u huC).ne
            · subst hwa; subst hub; exact ⟨u, huC, rfl⟩
            · subst hwb; subst hua; exact ⟨u, huC, Sym2.eq_swap⟩
            · exact absurd (hwb.trans hub.symm) (hC_adj u huC).ne
      have hdisj_E : Disjoint EK EC := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨hw_ab, u₁, hu₁K, hu₁_ab⟩ := (hEK_iff ⟨s(a, b), he⟩).mp h1
          obtain ⟨_, u₂, hu₂C, hu₂_ab⟩ := (hEC_iff ⟨s(a, b), he⟩).mp h2
          have hu₁ne : u₁ ≠ w := (hK_adj u₁ hu₁K).ne.symm
          have hu₂ne : u₂ ≠ w := (hC_adj u₂ hu₂C).ne.symm
          have heq : u₁ = u₂ := by
            rcases Sym2.mem_iff.mp hw_ab with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hu₁_ab with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hu₂_ab with rfl | rfl <;> tauto
          exact Finset.disjoint_left.mp hdisj_KC hu₁K (heq ▸ hu₂C)
      rw [hsum_set K hK_adj, hsum_set _ hC_adj]
      have hterm : ∀ e : G.edgeSet,
          (A.map (Int.cast : ℤ → ℝ)) ⟨(w, K), hKsub, hKcl⟩ (.inr e) * z (.inr e) =
            (if e ∈ EC then z (.inr e) else 0) + (if e ∈ EK then 2 * z (.inr e) else 0) := by
        intro e
        rw [Matrix.map_apply]
        by_cases hK : e ∈ EK
        · have hC : e ∉ EC := Finset.disjoint_left.mp hdisj_E hK
          obtain ⟨hw, hexK⟩ := (hEK_iff e).mp hK
          simp [A, hw, hexK, hK, hC]
        · by_cases hC : e ∈ EC
          · obtain ⟨hw, hexC⟩ := (hEC_iff e).mp hC
            have hnoK : ¬ ∃ u ∈ K, u ∈ e.1 := fun h ↦ hK ((hEK_iff e).mpr ⟨hw, h⟩)
            simp [A, hw, hnoK, hexC, hK, hC]
          · have hno : ∀ hw : w ∈ e.1,
                (¬ ∃ u ∈ K, u ∈ e.1) ∧
                (¬ ∃ u ∈ commonNeighborsFinset G (insert w (K : Set V)), u ∈ e.1) :=
              fun hw ↦ ⟨fun h ↦ hK ((hEK_iff e).mpr ⟨hw, h⟩),
                fun h ↦ hC ((hEC_iff e).mpr ⟨hw, h⟩)⟩
            by_cases hw : w ∈ e.1
            · obtain ⟨h1, h2⟩ := hno hw
              simp [A, hw, h1, h2, hK, hC]
            · simp [A, hw, hK, hC]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_mem, Finset.univ_inter,
        ← Finset.mul_sum]
    rw [hV_sum, hE_sum]
    ring
  have hC_eq : pathCone G = {z : ExtVec G | 0 ≤ z ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ 0} := by
    ext z
    rw [mem_pathCone_iff]
    simp only [Set.mem_ofPred_eq, Pi.le_def, Pi.zero_apply]
    constructor
    · rintro ⟨hv, he, hcl⟩
      refine ⟨fun idx ↦ ?_, fun r ↦ ?_⟩
      · cases idx with | inl v => exact hv v | inr e => exact he e
      · rw [hrow_dot r z]
        have := hcl r.1.1 r.1.2 r.2.1 r.2.2
        linarith
    · rintro ⟨hnn, hA⟩
      refine ⟨fun v ↦ hnn (.inl v), fun e ↦ hnn (.inr e), fun w K hKsub hKcl ↦ ?_⟩
      have := hA ⟨(w, K), hKsub, hKcl⟩
      rw [hrow_dot ⟨(w, K), hKsub, hKcl⟩ z] at this
      linarith
  rw [hC_eq]
  refine isHilbertBasisOf_nonneg_rationalCone A (inducedPathIntVectors G) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨P, hP, rfl⟩ := mem_inducedPathIntVectors_iff.mp hz
    rw [← hC_eq]
    have hEq : intToReal (extIncidenceInt G P) = extIncidence G P := by
      funext idx
      cases idx with
      | inl x => simp [intToReal_apply, extIncidenceInt_inl, extIncidence_inl]
      | inr e => simp [intToReal_apply, extIncidenceInt_inr, extIncidence_inr]
    rw [hEq]
    exact extIncidence_mem_pathCone hP
  · intro z hz0 hAz
    refine int_pathCone_isIntConeComb_aux (Fintype.card V) G rfl hG z ?_
    rw [hC_eq]
    refine ⟨fun idx ↦ by
        rw [Pi.zero_apply, intToReal_apply]
        have h : (0 : ℤ) ≤ z idx := hz0 idx
        exact_mod_cast h,
      fun r ↦ ?_⟩
    have hcast : (A.map (Int.cast : ℤ → ℝ) *ᵥ intToReal z) r = (((A *ᵥ z) r : ℤ) : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, intToReal_apply, Int.cast_sum,
        Int.cast_mul]
    rw [Pi.zero_apply, hcast]
    have h : (A *ᵥ z) r ≤ (0 : ℤ) := hAz r
    exact_mod_cast h

end Papers.arxiv_2512_08554
