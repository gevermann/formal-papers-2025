module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2503_17114.SignedCyclesCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Layer-by-Layer BFS for Signed Bipartite Graphs

This module defines and verifies iterative layer-by-layer breadth-first search (`bfsPath`,
`bfsReachable`) over `WGraph` edge lists in deterministic polynomial time (`FP`), establishing
soundness (internal vertices avoid `sources ∪ targets`), completeness, and polynomial-time
computability.
-/

public section

namespace Papers.arxiv_2503_17114

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Layer-by-Layer Iterative BFS Definitions -/

/-- One layer expansion step of BFS from `st = (visited, parents)` in `(verts, edges)` without
expanding past vertices in `targets`. -/
@[expose]
def bfsExpand (verts : List ℕ) (edges : List WEdge) (targets : List ℕ)
    (st : List ℕ × List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  let visited := st.1
  let parents := st.2
  let frontier := visited.filter fun u => !targets.contains u
  let cand := verts.filter fun v =>
    !visited.contains v && frontier.any (fun u => hasEdge edges u v)
  let newPairs := cand.map fun v =>
    (v, (frontier.find? fun u => hasEdge edges u v).getD v)
  (visited ++ cand, parents ++ newPairs)

/-- Initial BFS state seeded with `verts ∩ sources`. -/
@[expose]
def bfsInit (verts sources : List ℕ) : List ℕ × List (ℕ × ℕ) :=
  let srcs := verts.filter fun v => sources.contains v
  (srcs, srcs.map fun s => (s, s))

/-- Run `verts.length` rounds of layer-by-layer BFS. -/
@[expose]
def bfsRun (verts : List ℕ) (edges : List WEdge) (sources targets : List ℕ) :
    List ℕ × List (ℕ × ℕ) :=
  (bfsExpand verts edges targets)^[verts.length] (bfsInit verts sources)

/-- All vertices in `verts` reachable from `sources` in `(verts, edges)`. -/
@[expose]
def bfsReachable (verts : List ℕ) (edges : List WEdge) (sources : List ℕ) : List ℕ :=
  (bfsRun verts edges sources []).1

/-- Look up parent of `v` in a BFS parent table (defaults to `v`). -/
@[expose]
def bfsParentOf (parents : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (parents.find? fun p => p.1 == v).elim v Prod.snd

/-- One backward parent-pointer step for path reconstruction. -/
@[expose]
def bfsReconstructStep (parents : List (ℕ × ℕ)) (p : List ℕ) : List ℕ :=
  p.head?.elim [] fun h =>
    let par := bfsParentOf parents h
    if par == h then p else par :: p

/-- Reconstruct a simple path ending at `t` by following `parents` up to `steps` times. -/
@[expose]
def bfsReconstruct (parents : List (ℕ × ℕ)) (steps t : ℕ) : List ℕ :=
  (bfsReconstructStep parents)^[steps] [t]

/-- Iterative polynomial-time shortest simple path from `sources` to `targets` in `(verts, edges)`
whose internal vertices avoid `sources ∪ targets`. -/
@[expose]
def bfsPath (verts : List ℕ) (edges : List WEdge) (sources targets : List ℕ) : Option (List ℕ) :=
  let res := bfsRun verts edges sources targets
  (res.1.find? fun v => targets.contains v).elim none fun t =>
    some (bfsReconstruct res.2 verts.length t)

/-! ### 2. Soundness and Completeness of BFS -/

private def BfsInv (verts : List ℕ) (edges : List WEdge) (sources targets : List ℕ)
    (k : ℕ) (st : List ℕ × List (ℕ × ℕ)) : Prop :=
  st.1.Nodup ∧
  (∀ v ∈ st.1, v ∈ verts) ∧
  (∀ v ∈ verts, v ∈ sources → v ∈ st.1) ∧
  st.2.map Prod.fst = st.1 ∧
  ∃ rank : ℕ → ℕ,
    (∀ v ∈ st.1, rank v ≤ k) ∧
    (∀ v ∈ st.1, rank v = 0 ↔ v ∈ sources) ∧
    (∀ v ∈ st.1, rank v = 0 → bfsParentOf st.2 v = v) ∧
    (∀ v ∈ st.1, 0 < rank v →
      let u := bfsParentOf st.2 v
      u ∈ st.1 ∧ rank u < rank v ∧ u ∉ targets ∧ hasEdge edges u v = true)

private theorem bfsParentOf_append_left {p₁ p₂ : List (ℕ × ℕ)} {v : ℕ}
    (hv : v ∈ p₁.map Prod.fst) :
    bfsParentOf (p₁ ++ p₂) v = bfsParentOf p₁ v := by
  unfold bfsParentOf
  rw [List.find?_append]
  cases hf : p₁.find? (fun p => p.1 == v) with
  | some q => simp
  | none =>
    exfalso
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    have := List.find?_eq_none.mp hf q hq
    simp at this

private theorem bfsParentOf_append_right {p₁ p₂ : List (ℕ × ℕ)} {v : ℕ}
    (hnot : v ∉ p₁.map Prod.fst) :
    bfsParentOf (p₁ ++ p₂) v = bfsParentOf p₂ v := by
  unfold bfsParentOf
  rw [List.find?_append]
  have hnone : p₁.find? (fun p => p.1 == v) = none := by
    rw [List.find?_eq_none]
    intro q hq
    by_contra h
    have hq1 : q.1 = v := beq_iff_eq.mp h
    exact hnot (List.mem_map.mpr ⟨q, hq, hq1⟩)
  simp [hnone]

private theorem bfsInv_init {verts : List ℕ} (hnd : verts.Nodup) (edges : List WEdge)
    (sources targets : List ℕ) :
    BfsInv verts edges sources targets 0 (bfsInit verts sources) := by
  unfold bfsInit BfsInv
  set srcs := verts.filter fun v => sources.contains v
  have hsrcs_nd : srcs.Nodup := hnd.filter _
  refine ⟨hsrcs_nd, fun v hv => (List.mem_filter.mp hv).1,
    fun v hv hvs => List.mem_filter.mpr ⟨hv, List.contains_iff_mem.mpr hvs⟩,
    by simp [List.map_map, Function.comp_def], fun _ => 0, fun _ _ => le_rfl,
    fun v hv => ⟨fun _ => List.contains_iff_mem.mp (List.mem_filter.mp hv).2, fun _ => rfl⟩,
    fun v hv _ => ?_, fun _ _ h => by dsimp at h; omega⟩
  unfold bfsParentOf
  have hmem : (v, v) ∈ srcs.map fun s => (s, s) := List.mem_map.mpr ⟨v, hv, rfl⟩
  cases hf : (srcs.map fun s => (s, s)).find? (fun p => p.1 == v) with
  | none =>
    have := List.find?_eq_none.mp hf (v, v) hmem
    simp at this
  | some q =>
    obtain ⟨s, _, hsq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    have hq1 : q.1 = v := beq_iff_eq.mp (List.find?_some (p := fun p : ℕ × ℕ => p.1 == v) hf)
    rw [← hsq] at hq1 ⊢
    exact hq1

private theorem bfsInv_step {verts : List ℕ} (hnd : verts.Nodup) (edges : List WEdge)
    (sources targets : List ℕ) {k : ℕ} {st : List ℕ × List (ℕ × ℕ)}
    (hinv : BfsInv verts edges sources targets k st) :
    BfsInv verts edges sources targets (k + 1) (bfsExpand verts edges targets st) := by
  obtain ⟨hvis_nd, hvis_sub, hsrc_in, hpmap, rank, hrank_le, hrank0, hpar0, hpar_pos⟩ := hinv
  unfold bfsExpand
  set visited := st.1
  set parents := st.2
  set frontier := visited.filter fun u => !targets.contains u
  set cand := verts.filter fun v => !visited.contains v && frontier.any (fun u => hasEdge edges u v)
  set newPairs := cand.map fun v => (v, (frontier.find? fun u => hasEdge edges u v).getD v)
  have hcand_nd : cand.Nodup := hnd.filter _
  have hcand_disj : ∀ v ∈ cand, v ∉ visited := fun v hv => by
    have := (List.mem_filter.mp hv).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at this
    intro h; exact this.1 (List.contains_iff_mem.mpr h)
  have hnew_nd : (visited ++ cand).Nodup :=
    List.nodup_append.mpr ⟨hvis_nd, hcand_nd, fun x hx y hy hxy => by
      subst hxy; exact hcand_disj x hy hx⟩
  have hnew_sub : ∀ v ∈ visited ++ cand, v ∈ verts := fun v hv => by
    rcases List.mem_append.mp hv with hv | hv
    · exact hvis_sub v hv
    · exact (List.mem_filter.mp hv).1
  have hnew_src : ∀ v ∈ verts, v ∈ sources → v ∈ visited ++ cand := fun v hv hvs =>
    List.mem_append_left _ (hsrc_in v hv hvs)
  have hnew_pmap : (parents ++ newPairs).map Prod.fst = visited ++ cand := by
    rw [List.map_append, hpmap]
    simp [newPairs, List.map_map, Function.comp_def]
  let rank' : ℕ → ℕ := fun v => if v ∈ visited then rank v else k + 1
  refine ⟨hnew_nd, hnew_sub, hnew_src, hnew_pmap, rank', ?_, ?_, ?_, ?_⟩
  · intro v hv
    dsimp only [rank']
    split_ifs with hvis
    · exact (hrank_le v hvis).trans (Nat.le_succ k)
    · exact le_rfl
  · intro v hv
    dsimp only [rank']
    split_ifs with hvis
    · exact hrank0 v hvis
    · constructor
      · intro h; exact h.elim
      · intro hsrc; exact absurd (hsrc_in v (hnew_sub v hv) hsrc) hvis
  · intro v hv hr0
    dsimp only [rank'] at hr0
    split_ifs at hr0 with hvis
    rw [bfsParentOf_append_left (hpmap ▸ hvis)]
    exact hpar0 v hvis hr0
  · intro v hv hrpos
    dsimp only [rank'] at hrpos ⊢
    split_ifs at hrpos with hvis
    · rw [bfsParentOf_append_left (hpmap ▸ hvis)]
      obtain ⟨hu_vis, hu_lt, hu_nt, hu_e⟩ := hpar_pos v hvis hrpos
      refine ⟨List.mem_append_left _ hu_vis, ?_, hu_nt, hu_e⟩
      simp [hu_vis, hvis, hu_lt]
    · have hv_cand : v ∈ cand := by
        rcases List.mem_append.mp hv with h | h
        · exact absurd h hvis
        · exact h
      rw [bfsParentOf_append_right (hpmap ▸ hvis)]
      have hfind_ex : ∃ u ∈ frontier, hasEdge edges u v = true := by
        have := (List.mem_filter.mp hv_cand).2
        simp only [Bool.and_eq_true, List.any_eq_true] at this
        exact this.2
      cases hf : frontier.find? (fun u => hasEdge edges u v) with
      | none =>
        obtain ⟨u, hu, he⟩ := hfind_ex
        exact absurd he (by simpa using List.find?_eq_none.mp hf u hu)
      | some u =>
        have hu_fr := List.mem_of_find?_eq_some hf
        have hu_e := List.find?_some (p := fun u => hasEdge edges u v) hf
        have hu_vis : u ∈ visited := (List.mem_filter.mp hu_fr).1
        have hu_nt : u ∉ targets := by
          have := (List.mem_filter.mp hu_fr).2
          simpa using this
        have hpar_eq : bfsParentOf newPairs v = u := by
          unfold bfsParentOf
          have hmem : (v, u) ∈ newPairs := List.mem_map.mpr ⟨v, hv_cand, by simp [hf]⟩
          cases hfn : newPairs.find? (fun p => p.1 == v) with
          | none =>
            have := List.find?_eq_none.mp hfn (v, u) hmem
            simp at this
          | some q =>
            obtain ⟨w, _, hqw⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfn)
            have hq1 : q.1 = v :=
              beq_iff_eq.mp (List.find?_some (p := fun p : ℕ × ℕ => p.1 == v) hfn)
            rw [← hqw] at hq1 ⊢
            simp only at hq1
            subst hq1
            simp [hf]
        rw [hpar_eq]
        have hu_le : rank u ≤ k := hrank_le u hu_vis
        refine ⟨List.mem_append_left _ hu_vis, ?_, hu_nt, hu_e⟩
        simp [hu_vis, hvis]
        omega

private theorem bfsInv_iter {verts : List ℕ} (hnd : verts.Nodup) (edges : List WEdge)
    (sources targets : List ℕ) (k : ℕ) :
    BfsInv verts edges sources targets k
      ((bfsExpand verts edges targets)^[k] (bfsInit verts sources)) := by
  induction k with
  | zero => exact bfsInv_init hnd edges sources targets
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using bfsInv_step hnd edges sources targets ih

private theorem bfsExpand_subset (verts : List ℕ) (edges : List WEdge) (targets : List ℕ)
    (st : List ℕ × List (ℕ × ℕ)) {v : ℕ} (hv : v ∈ st.1) :
    v ∈ (bfsExpand verts edges targets st).1 :=
  List.mem_append_left _ hv

private theorem bfsExpand_step_mem (verts : List ℕ) (edges : List WEdge) (targets : List ℕ)
    (st : List ℕ × List (ℕ × ℕ)) {u v : ℕ} (hu : u ∈ st.1) (hunt : u ∉ targets)
    (hv : v ∈ verts) (huv : hasEdge edges u v = true) :
    v ∈ (bfsExpand verts edges targets st).1 := by
  by_cases hvis : v ∈ st.1
  · exact List.mem_append_left _ hvis
  · apply List.mem_append_right
    refine List.mem_filter.mpr ⟨hv, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, List.any_eq_true]
    exact ⟨fun hc => hvis (List.contains_iff_mem.mp hc), u,
      List.mem_filter.mpr ⟨hu, by simpa using hunt⟩, huv⟩

private theorem bfsIter_mono (verts : List ℕ) (edges : List WEdge) (sources targets : List ℕ)
    {j k : ℕ} (hjk : j ≤ k) {v : ℕ}
    (hv : v ∈ ((bfsExpand verts edges targets)^[j] (bfsInit verts sources)).1) :
    v ∈ ((bfsExpand verts edges targets)^[k] (bfsInit verts sources)).1 := by
  induction hjk with
  | refl => exact hv
  | @step m _ ih =>
    simpa only [Function.iterate_succ_apply'] using bfsExpand_subset verts edges targets _ ih

private theorem bfsReconstruct_spec {verts : List ℕ} {edges : List WEdge}
    {sources targets : List ℕ} {k : ℕ} {st : List ℕ × List (ℕ × ℕ)}
    (hinv : BfsInv verts edges sources targets k st) {t : ℕ} (ht : t ∈ st.1) :
    ∃ s ∈ sources,
      let p := bfsReconstruct st.2 k t
      IsSimplePath verts edges p s t ∧
        (∀ v ∈ p.tail, v ∉ sources) ∧
        (∀ v ∈ p.dropLast, v ∉ targets) := by
  obtain ⟨_, hvis_sub, _, _, rank, hrank_le, hrank0, hpar0, hpar_pos⟩ := hinv
  have hstep_fix : ∀ (h : ℕ) (r : List ℕ),
      bfsParentOf st.2 h = h → bfsReconstructStep st.2 (h :: r) = h :: r := fun h r hfix => by
    simp [bfsReconstructStep, hfix]
  have hiter_fix : ∀ (n : ℕ) (h : ℕ) (r : List ℕ),
      bfsParentOf st.2 h = h → (bfsReconstructStep st.2)^[n] (h :: r) = h :: r := by
    intro n h r hfix
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact hstep_fix h r hfix
  have hmain : ∀ (m : ℕ) (h : ℕ) (r : List ℕ),
      h ∈ st.1 → rank h ≤ m →
      (∀ v ∈ h :: r, v ∈ st.1) →
      (∀ u ∈ r, rank h < rank u) →
      r.Nodup →
      (∀ uv ∈ pathAdjPairs (h :: r), hasEdge edges uv.1 uv.2 = true) →
      (∀ v ∈ (h :: r).dropLast, v ∉ targets) →
      (∀ v ∈ r, v ∉ sources) →
      ∃ s ∈ sources,
        let q := (bfsReconstructStep st.2)^[m] (h :: r)
        IsSimplePath verts edges q s ((h :: r).getLast (List.cons_ne_nil h r)) ∧
          (∀ v ∈ q.tail, v ∉ sources) ∧
          (∀ v ∈ q.dropLast, v ∉ targets) := by
    intro m
    induction m with
    | zero =>
      intro h r hh hrm hpm hlt hrnd hpa hnt hns
      have hr0 : rank h = 0 := Nat.eq_zero_of_le_zero hrm
      have hsrc : h ∈ sources := (hrank0 h hh).mp hr0
      have hnd : (h :: r).Nodup := List.nodup_cons.mpr ⟨fun hhr => by
        have := hlt h hhr; omega, hrnd⟩
      exact ⟨h, hsrc, ⟨hnd, rfl, List.getLast?_eq_some_getLast (List.cons_ne_nil h r),
        fun v hv => hvis_sub v (hpm v hv), hpa⟩, hns, hnt⟩
    | succ m ih =>
      intro h r hh hrm hpm hlt hrnd hpa hnt hns
      by_cases hr0 : rank h = 0
      · have hfix : bfsParentOf st.2 h = h := hpar0 h hh hr0
        rw [hiter_fix (m + 1) h r hfix]
        have hsrc : h ∈ sources := (hrank0 h hh).mp hr0
        have hnd : (h :: r).Nodup := List.nodup_cons.mpr ⟨fun hhr => by
          have := hlt h hhr; omega, hrnd⟩
        exact ⟨h, hsrc, ⟨hnd, rfl, List.getLast?_eq_some_getLast (List.cons_ne_nil h r),
          fun v hv => hvis_sub v (hpm v hv), hpa⟩, hns, hnt⟩
      · have hrpos : 0 < rank h := Nat.pos_of_ne_zero hr0
        obtain ⟨hu_vis, hu_lt, hu_nt, hu_e⟩ := hpar_pos h hh hrpos
        set u := bfsParentOf st.2 h
        have hune : u ≠ h := fun heq => by rw [heq] at hu_lt; exact Nat.lt_irrefl _ hu_lt
        have hstep1 : bfsReconstructStep st.2 (h :: r) = u :: h :: r := by
          simp only [bfsReconstructStep, List.head?_cons, Option.elim_some, beq_iff_eq]
          exact ite_eq_right fun heq => absurd heq hune
        rw [Function.iterate_succ_apply, hstep1]
        have hh_ns : h ∉ sources := fun hhs => hr0 ((hrank0 h hh).mpr hhs)
        have hnd' : (h :: r).Nodup := List.nodup_cons.mpr ⟨fun hhr => by
          have := hlt h hhr; omega, hrnd⟩
        have hlast_eq : (u :: h :: r).getLast (List.cons_ne_nil u (h :: r)) =
            (h :: r).getLast (List.cons_ne_nil h r) :=
          List.getLast_cons (List.cons_ne_nil h r)
        obtain ⟨s, hs, hsp, hqns, hqnt⟩ := ih u (h :: r) hu_vis (by omega)
          (fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ hu_vis) (hpm v))
          (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hu_lt
            · exact hu_lt.trans (hlt v hv))
          hnd'
          (fun uv huv => by
            simp only [pathAdjPairs_cons_cons, List.mem_cons] at huv
            rcases huv with rfl | huv
            · exact hu_e
            · exact hpa uv huv)
          (fun v hv => by
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil h r), List.mem_cons] at hv
            rcases hv with rfl | hv
            · exact hu_nt
            · exact hnt v hv)
          (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hh_ns
            · exact hns v hv)
        rw [hlast_eq] at hsp
        exact ⟨s, hs, hsp, hqns, hqnt⟩
  simpa [bfsReconstruct] using hmain k t [] ht (hrank_le t ht)
    (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact ht)
    (fun _ h => by cases h) List.nodup_nil (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by cases h)

/-- Soundness of `bfsPath`: whenever it returns `some p`, `p` is a simple path in `(verts, edges)`
from `sources` to `targets`, with all internal vertices outside `sources ∪ targets`. -/
theorem bfsPath_spec {verts : List ℕ} (hnd : verts.Nodup) {edges : List WEdge}
    {sources targets p : List ℕ} (h : bfsPath verts edges sources targets = some p) :
    ∃ s ∈ sources, ∃ t ∈ targets,
      IsSimplePath verts edges p s t ∧
        (∀ v ∈ p.tail, v ∉ sources) ∧
        (∀ v ∈ p.dropLast, v ∉ targets) := by
  unfold bfsPath at h
  dsimp only at h
  set res := bfsRun verts edges sources targets
  cases hf : res.1.find? (fun v => targets.contains v) with
  | none => rw [hf] at h; simp at h
  | some t =>
    rw [hf] at h
    simp only [Option.elim_some, Option.some.injEq] at h
    subst h
    have ht_vis : t ∈ res.1 := List.mem_of_find?_eq_some hf
    have ht_tgt : t ∈ targets :=
      List.contains_iff_mem.mp (List.find?_some (p := fun v => targets.contains v) hf)
    have hinv := bfsInv_iter hnd edges sources targets verts.length
    obtain ⟨s, hs, hsp, hns, hnt⟩ := bfsReconstruct_spec hinv ht_vis
    exact ⟨s, hs, t, ht_tgt, hsp, hns, hnt⟩

/-- Completeness of `bfsPath`: if any simple path in `(verts, edges)` connects `sources` to
`targets`, then `bfsPath` succeeds and returns `some p`. -/
theorem bfsPath_isSome_of_path {verts : List ℕ} (_hnd : verts.Nodup) {edges : List WEdge}
    {sources targets q : List ℕ} {a b : ℕ}
    (ha : a ∈ sources) (hb : b ∈ targets) (hq : IsSimplePath verts edges q a b) :
    ∃ p, bfsPath verts edges sources targets = some p := by
  obtain ⟨hqnd, hqh, hql, hqm, hqa⟩ := hq
  have hreach : ∀ k (hk : k < q.length),
      (∃ t ∈ ((bfsExpand verts edges targets)^[k] (bfsInit verts sources)).1, t ∈ targets) ∨
        q[k] ∈ ((bfsExpand verts edges targets)^[k] (bfsInit verts sources)).1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      right
      have hq0 : q[0] = a := by
        cases q with
        | nil => simp at hk
        | cons x r =>
          simp only [List.head?_cons, Option.some.injEq] at hqh
          simpa using hqh
      rw [hq0]
      exact List.mem_filter.mpr ⟨hqm a (hq0 ▸ List.getElem_mem hk), List.contains_iff_mem.mpr ha⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨t, ht_vis, ht_tgt⟩ | hqk
      · left
        exact ⟨t, by
          simpa only [Function.iterate_succ_apply'] using
            bfsExpand_subset verts edges targets _ ht_vis, ht_tgt⟩
      · by_cases hkt : q[k] ∈ targets
        · left
          exact ⟨q[k], by
            simpa only [Function.iterate_succ_apply'] using
              bfsExpand_subset verts edges targets _ hqk, hkt⟩
        · right
          have hadj : hasEdge edges q[k] q[k + 1] = true := by
            have hmem_pair : (q[k], q[k + 1]) ∈ pathAdjPairs q := by
              have haux : ∀ (l : List ℕ) (i : ℕ) (hi : i + 1 < l.length),
                  (l[i], l[i + 1]) ∈ pathAdjPairs l := by
                intro l
                induction l with
                | nil => intro i hi; simp at hi
                | cons x r ihr =>
                  intro i hi
                  cases r with
                  | nil => simp at hi
                  | cons y s =>
                    cases i with
                    | zero => simp
                    | succ i => exact List.mem_cons_of_mem _ (ihr i (by simpa using hi))
              exact haux q k hk
            exact hqa _ hmem_pair
          simpa only [Function.iterate_succ_apply'] using
            bfsExpand_step_mem verts edges targets _ hqk hkt (hqm _ (List.getElem_mem hk)) hadj
  have hqlen_le : q.length ≤ verts.length := List.Nodup.length_le_of_subset hqnd hqm
  have hq_ne : q ≠ [] := fun h => by simp [h] at hqh
  have hlast_idx : q.length - 1 < q.length := by
    have : 0 < q.length := List.length_pos_of_ne_nil hq_ne; omega
  have hq_last : q[q.length - 1] = b := by
    have h1 := List.getLast?_eq_some_getLast hq_ne
    rw [hql, Option.some.injEq] at h1
    rw [← List.getLast_eq_getElem hq_ne, h1]
  have hex_tgt : ∃ t ∈ (bfsRun verts edges sources targets).1, t ∈ targets := by
    rcases hreach (q.length - 1) hlast_idx with ⟨t, ht_vis, ht_tgt⟩ | hqb
    · exact ⟨t, bfsIter_mono verts edges sources targets (by omega) ht_vis, ht_tgt⟩
    · rw [hq_last] at hqb
      exact ⟨b, bfsIter_mono verts edges sources targets (by omega) hqb, hb⟩
  unfold bfsPath
  cases hf : (bfsRun verts edges sources targets).1.find? (fun v => targets.contains v) with
  | some t => exact ⟨bfsReconstruct (bfsRun verts edges sources targets).2 verts.length t, by
      dsimp only; rw [hf]; rfl⟩
  | none =>
    obtain ⟨t, ht_vis, ht_tgt⟩ := hex_tgt
    have hnone := List.find?_eq_none.mp hf t ht_vis
    exact absurd (List.contains_iff_mem.mpr ht_tgt) hnone

/-- Exact characterization of `bfsReachable`: duplicate-free subset of `verts` consisting of all
vertices reachable from `sources` by a simple path in `(verts, edges)`. -/
theorem bfsReachable_spec {verts : List ℕ} (hnd : verts.Nodup) (edges : List WEdge)
    (sources : List ℕ) :
    (bfsReachable verts edges sources).Nodup ∧
      (∀ v ∈ bfsReachable verts edges sources, v ∈ verts) ∧
      ∀ v, v ∈ bfsReachable verts edges sources ↔
        ∃ a ∈ sources, ∃ p, IsSimplePath verts edges p a v := by
  have hinv := bfsInv_iter hnd edges sources [] verts.length
  refine ⟨hinv.1, hinv.2.1, fun v => ⟨fun hv => ?_, fun ⟨a, ha, p, hp⟩ => ?_⟩⟩
  · obtain ⟨s, hs, hsp, _, _⟩ := bfsReconstruct_spec hinv hv
    exact ⟨s, hs, _, hsp⟩
  · have hqnd := hp.1
    have hqm := hp.2.2.2.1
    have hqa := hp.2.2.2.2
    have hreach : ∀ k (hk : k < p.length),
        p[k] ∈ ((bfsExpand verts edges [])^[k] (bfsInit verts sources)).1 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hp0 : p[0] = a := by
          cases p with
          | nil => simp at hk
          | cons x r =>
            have hh := hp.2.1
            simp only [List.head?_cons, Option.some.injEq] at hh
            simpa using hh
        rw [hp0]
        exact List.mem_filter.mpr ⟨hqm a (hp0 ▸ List.getElem_mem hk), List.contains_iff_mem.mpr ha⟩
      | succ k ih =>
        intro hk
        have hmem_pair : (p[k], p[k + 1]) ∈ pathAdjPairs p := by
          have haux : ∀ (l : List ℕ) (i : ℕ) (hi : i + 1 < l.length),
              (l[i], l[i + 1]) ∈ pathAdjPairs l := by
            intro l
            induction l with
            | nil => intro i hi; simp at hi
            | cons x r ihr =>
              intro i hi
              cases r with
              | nil => simp at hi
              | cons y s =>
                cases i with
                | zero => simp
                | succ i => exact List.mem_cons_of_mem _ (ihr i (by simpa using hi))
          exact haux p k hk
        simpa only [Function.iterate_succ_apply'] using
          bfsExpand_step_mem verts edges [] _ (ih (by omega)) (by simp)
            (hqm _ (List.getElem_mem hk)) (hqa _ hmem_pair)
    have hp_ne : p ≠ [] := fun h => by have := hp.2.1; simp [h] at this
    have hp_len : p.length ≤ verts.length := List.Nodup.length_le_of_subset hqnd hqm
    have hp_last : p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp_ne; omega) = v := by
      have h1 := List.getLast?_eq_some_getLast hp_ne
      rw [hp.2.2.1, Option.some.injEq] at h1
      rw [← List.getLast_eq_getElem hp_ne, h1]
    have hmem := hreach (p.length - 1) (by have := List.length_pos_of_ne_nil hp_ne; omega)
    rw [hp_last] at hmem
    exact bfsIter_mono verts edges sources [] (by omega) hmem

/-- Structural length and vertex-membership bound on `bfsPath` holding for all inputs. -/
theorem bfsPath_length_and_mem {verts : List ℕ} {edges : List WEdge}
    {sources targets q : List ℕ} (h : bfsPath verts edges sources targets = some q) :
    q.length ≤ verts.length + 1 ∧ ∀ v ∈ q, v ∈ verts := by
  unfold bfsPath at h
  dsimp only at h
  set res := bfsRun verts edges sources targets
  cases hf : res.1.find? (fun v => targets.contains v) with
  | none => rw [hf] at h; simp at h
  | some t =>
    rw [hf] at h
    simp only [Option.elim_some, Option.some.injEq] at h
    subst h
    have hrun_mem : (∀ v ∈ res.1, v ∈ verts) ∧ ∀ p ∈ res.2, p.1 ∈ verts ∧ p.2 ∈ verts := by
      have haux : ∀ k,
          (∀ v ∈ ((bfsExpand verts edges targets)^[k] (bfsInit verts sources)).1, v ∈ verts) ∧
          (∀ p ∈ ((bfsExpand verts edges targets)^[k] (bfsInit verts sources)).2,
            p.1 ∈ verts ∧ p.2 ∈ verts) := by
        intro k
        induction k with
        | zero =>
          refine ⟨fun v hv => (List.mem_filter.mp hv).1, fun p hp => ?_⟩
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
          exact ⟨(List.mem_filter.mp hs).1, (List.mem_filter.mp hs).1⟩
        | succ k ih =>
          simp only [Function.iterate_succ_apply']
          set prev := (bfsExpand verts edges targets)^[k] (bfsInit verts sources)
          unfold bfsExpand
          refine ⟨fun v hv => ?_, fun p hp => ?_⟩
          · rcases List.mem_append.mp hv with hv | hv
            · exact ih.1 v hv
            · exact (List.mem_filter.mp hv).1
          · rcases List.mem_append.mp hp with hp | hp
            · exact ih.2 p hp
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
              have hvm : v ∈ verts := (List.mem_filter.mp hv).1
              refine ⟨hvm, ?_⟩
              cases hf' : (prev.1.filter fun u => !targets.contains u).find?
                  (fun u => hasEdge edges u v) with
              | none => exact hvm
              | some u =>
                exact ih.1 u (List.mem_filter.mp (List.mem_of_find?_eq_some hf')).1
      exact haux verts.length
    have ht_mem : t ∈ verts := hrun_mem.1 t (List.mem_of_find?_eq_some hf)
    have hrec : ∀ k, ((bfsReconstructStep res.2)^[k] [t]).length ≤ k + 1 ∧
        ∀ v ∈ (bfsReconstructStep res.2)^[k] [t], v ∈ verts := by
      intro k
      induction k with
      | zero =>
        exact ⟨by simp [Function.iterate_zero], fun v hv => by
          simp only [Function.iterate_zero_apply, List.mem_singleton] at hv
          exact hv ▸ ht_mem⟩
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        cases hl : (bfsReconstructStep res.2)^[k] [t] with
        | nil =>
          simp only [bfsReconstructStep, List.head?_nil, Option.elim_none, List.length_nil]
          exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
        | cons a r =>
          rw [hl] at ih
          simp only [bfsReconstructStep, List.head?_cons, Option.elim_some]
          split_ifs
          · exact ⟨by omega, ih.2⟩
          · refine ⟨by simp only [List.length_cons] at ih ⊢; omega, fun v hv => ?_⟩
            rcases List.mem_cons.mp hv with rfl | hv
            · unfold bfsParentOf
              cases hf2 : res.2.find? (fun p => p.1 == a) with
              | none => exact ih.2 a (by simp)
              | some p => exact (hrun_mem.2 p (List.mem_of_find?_eq_some hf2)).2
            · exact ih.2 v hv
    exact hrec verts.length

/-! ### 3. Polynomial-Time Computability of BFS Primitives -/

private theorem polyTime_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encA encB := by
  rwa [show f = g from funext h]

@[fun_prop]
theorem computableInPolyTime_bfsExpand :
    ComputableInPolyTime
      (fun p : ((List ℕ × List WEdge) × List ℕ) × (List ℕ × List (ℕ × ℕ)) =>
        bfsExpand p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat))
        (encPair (encList encNat) (encList (encPair encNat encNat))))
      (encPair (encList encNat) (encList (encPair encNat encNat))) := by
  let encP := encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat)
  let encSt := encPair (encList encNat) (encList (encPair encNat encNat))
  let encIn := encPair encP encSt
  have hverts : ComputableInPolyTime (fun p => p.1.1.1) encIn (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hedges : ComputableInPolyTime (fun p => p.1.1.2) encIn (encList encWEdge) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have htgt : ComputableInPolyTime (fun p => p.1.2) encIn (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hvis : ComputableInPolyTime (fun p => p.2.1) encIn (encList encNat) :=
    (fst _ _).comp (snd _ _)
  have hpar : ComputableInPolyTime (fun p => p.2.2) encIn (encList (encPair encNat encNat)) :=
    (snd _ _).comp (snd _ _)
  have hfront : ComputableInPolyTime
      (fun p : ((List ℕ × List WEdge) × List ℕ) × (List ℕ × List (ℕ × ℕ)) =>
        p.2.1.filter fun u => !p.1.2.contains u) encIn (encList encNat) := by
    refine filterWithInput hvis ?_
    exact bool_not.comp (contains (htgt.comp (fst _ _)) (snd _ _))
  have hcand : ComputableInPolyTime
      (fun p : ((List ℕ × List WEdge) × List ℕ) × (List ℕ × List (ℕ × ℕ)) =>
        p.1.1.1.filter fun v =>
          !p.2.1.contains v &&
            (p.2.1.filter fun u => !p.1.2.contains u).any (fun u => hasEdge p.1.1.2 u v))
      encIn (encList encNat) := by
    refine filterWithInput hverts ?_
    have hnotv := bool_not.comp (contains (hvis.comp (fst _ _)) (snd _ _))
    have hany : ComputableInPolyTime
        (fun q : (((List ℕ × List WEdge) × List ℕ) × (List ℕ × List (ℕ × ℕ))) × ℕ =>
          (q.1.2.1.filter fun u => !q.1.1.2.contains u).any (fun u => hasEdge q.1.1.1.2 u q.2))
        (encPair encIn encNat) encBool := by
      refine anyWithInput (hfront.comp (fst _ _)) ?_
      exact computableInPolyTime_hasEdge.comp
        ((hedges.comp ((fst _ _).comp (fst _ _))).prod
          ((snd _ _).prod ((snd _ _).comp (fst _ _))))
    exact bool_and' hnotv hany
  have hnewP : ComputableInPolyTime
      (fun p : ((List ℕ × List WEdge) × List ℕ) × (List ℕ × List (ℕ × ℕ)) =>
        (p.1.1.1.filter fun v =>
          !p.2.1.contains v &&
            (p.2.1.filter fun u => !p.1.2.contains u).any (fun u => hasEdge p.1.1.2 u v)).map
          fun v => (v, ((p.2.1.filter fun u => !p.1.2.contains u).find?
            fun u => hasEdge p.1.1.2 u v).getD v))
      encIn (encList (encPair encNat encNat)) := by
    refine mapWithInput hcand ?_
    have hfind : ComputableInPolyTime
        (fun q : (((List ℕ × List WEdge) × List ℕ) × (List ℕ × List (ℕ × ℕ))) × ℕ =>
          (q.1.2.1.filter fun u => !q.1.1.2.contains u).find? (fun u => hasEdge q.1.1.1.2 u q.2))
        (encPair encIn encNat) (encOption encNat) := by
      refine findWithInput (hfront.comp (fst _ _)) ?_
      exact computableInPolyTime_hasEdge.comp
        ((hedges.comp ((fst _ _).comp (fst _ _))).prod
          ((snd _ _).prod ((snd _ _).comp (fst _ _))))
    exact (snd _ _).prod (optionGetDWithInput hfind (snd _ _))
  unfold bfsExpand
  exact ((listAppend encNat).comp (hvis.prod hcand)).prod
    ((listAppend (encPair encNat encNat)).comp (hpar.prod hnewP))

theorem computableInPolyTime_bfsRun :
    ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) =>
        bfsRun p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encNat) (encList encWEdge))
        (encPair (encList encNat) (encList encNat)))
      (encPair (encList encNat) (encList (encPair encNat encNat))) := by
  let encIn := encPair (encPair (encList encNat) (encList encWEdge))
    (encPair (encList encNat) (encList encNat))
  let encPar := encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat)
  let encSt := encPair (encList encNat) (encList (encPair encNat encNat))
  have hverts : ComputableInPolyTime (fun p => p.1.1) encIn (encList encNat) :=
    (fst _ _).comp (fst _ _)
  have hedges : ComputableInPolyTime (fun p => p.1.2) encIn (encList encWEdge) :=
    (snd _ _).comp (fst _ _)
  have hsrc : ComputableInPolyTime (fun p => p.2.1) encIn (encList encNat) :=
    (fst _ _).comp (snd _ _)
  have htgt : ComputableInPolyTime (fun p => p.2.2) encIn (encList encNat) :=
    (snd _ _).comp (snd _ _)
  have hpar : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) => ((p.1.1, p.1.2), p.2.2))
      encIn encPar :=
    (hverts.prod hedges).prod htgt
  have hcount : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) => p.1.1.length) encIn encUnary :=
    (length_list encNat).comp hverts
  have hinit : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) => bfsInit p.1.1 p.2.1) encIn encSt := by
    unfold bfsInit
    have hsrcs : ComputableInPolyTime
        (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) =>
          p.1.1.filter fun v => p.2.1.contains v) encIn (encList encNat) := by
      refine filterWithInput hverts ?_
      exact contains (hsrc.comp (fst _ _)) (snd _ _)
    exact hsrcs.prod (mapWithInput hsrcs ((snd _ _).prod (snd _ _)))
  have hiter := (iterateWith_spec
    (step := fun (par : (List ℕ × List WEdge) × List ℕ) (st : List ℕ × List (ℕ × ℕ)) =>
      bfsExpand par.1.1 par.1.2 par.2 st)
    hpar hcount hinit computableInPolyTime_bfsExpand
    (fun p i st =>
      st.1.length ≤ (i + 1) * p.1.1.length ∧
      (∀ v ∈ st.1, v ∈ p.1.1) ∧
      st.2.length ≤ (i + 1) * p.1.1.length ∧
      (∀ q ∈ st.2, q.1 ∈ p.1.1 ∧ q.2 ∈ p.1.1))
    (fun p => by
      simp only [bfsInit, List.length_map, Nat.zero_add, Nat.one_mul]
      refine ⟨List.length_filter_le _ _, fun v hv => (List.mem_filter.mp hv).1,
        List.length_filter_le _ _, fun q hq => ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
      have hsm := (List.mem_filter.mp hs).1
      exact ⟨hsm, hsm⟩)
    (fun p i st _ hinv => by
      obtain ⟨hl1, hm1, hl2, hm2⟩ := hinv
      unfold bfsExpand
      set frontier := st.1.filter fun u => !p.2.2.contains u
      set cand := p.1.1.filter fun v =>
        !st.1.contains v && frontier.any (fun u => hasEdge p.1.2 u v)
      have hcl : cand.length ≤ p.1.1.length := List.length_filter_le _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.length_append]; nlinarith
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hm1 v hv
        · exact (List.mem_filter.mp hv).1
      · rw [List.length_append, List.length_map]; nlinarith
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hm2 q hq
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
          have hv_mem : v ∈ p.1.1 := (List.mem_filter.mp hv).1
          refine ⟨hv_mem, ?_⟩
          cases hf : frontier.find? (fun u => hasEdge p.1.2 u v) with
          | none => simpa [hf] using hv_mem
          | some u =>
            simp only [Option.getD_some]
            exact hm1 u (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1)
    (size := fun p => 16 * ((encIn p).length + 1) ^ 3)
    (PolyBounded.of_forall_le 16 3 fun _ => le_rfl)
    (fun p i st hi hinv => by
      obtain ⟨hl1, hm1, hl2, hm2⟩ := hinv
      set L := (encIn p).length
      have hv_enc : (encList encNat p.1.1).length ≤ L := by
        dsimp only [L, encIn]; simp only [length_encPair]; omega
      have hlen_v : p.1.1.length ≤ L :=
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.1.1).trans hv_enc
      have hmem_le : ∀ v ∈ p.1.1, (encNat v).length ≤ L := fun v hv =>
        (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          p.1.1 v hv).trans hv_enc
      have hs1 : (encList encNat st.1).length ≤ ((L + 1) * L) * (2 * L + 1) := by
        have h1 := length_encList_le encNat st.1 (fun v hv => hmem_le v (hm1 v hv))
        have hst1 : st.1.length ≤ (L + 1) * L := by nlinarith
        exact h1.trans (Nat.mul_le_mul_right _ hst1)
      have hs2 : (encList (encPair encNat encNat) st.2).length ≤
          ((L + 1) * L) * (2 * (3 * L + 1) + 1) := by
        have h2 := length_encList_le (encPair encNat encNat) st.2 (b := 3 * L + 1) (fun q hq => by
          obtain ⟨hq1, hq2⟩ := hm2 q hq
          have ha := hmem_le q.1 hq1
          have hb := hmem_le q.2 hq2
          simp only [length_encPair]; omega)
        have hst2 : st.2.length ≤ (L + 1) * L := by nlinarith
        exact h2.trans (Nat.mul_le_mul_right _ hst2)
      simp only [encSt, length_encPair]
      nlinarith [sq_nonneg L])).1
  exact polyTime_congr hiter fun p => rfl

theorem computableInPolyTime_bfsReachable :
    ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × List ℕ => bfsReachable p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encWEdge)) (encList encNat))
      (encList encNat) := by
  let encG := encPair (encList encNat) (encList encWEdge)
  let encIn := encPair encG (encList encNat)
  let encP := encList (encPair encNat encNat)
  have harg : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × List ℕ => (p.1, (p.2, ([] : List ℕ))))
      encIn (encPair encG (encPair (encList encNat) (encList encNat))) :=
    (fst encG (encList encNat)).prod ((snd encG (encList encNat)).prod
      (const (encIn := encIn) (encOut := encList encNat) []))
  have hrun := computableInPolyTime_bfsRun.comp harg
  exact polyTime_congr ((fst (encList encNat) encP).comp hrun) fun p => rfl

@[fun_prop]
theorem computableInPolyTime_bfsParentOf :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => bfsParentOf p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold bfsParentOf
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.find? fun q => q.1 == p.2)
      (encPair (encList (encPair encNat encNat)) encNat) (encOption (encPair encNat encNat)) := by
    refine findWithInput (fst _ _) ?_
    exact ((fst encNat encNat).comp (snd _ _)).beq
      ((snd (encList (encPair encNat encNat)) encNat).comp (fst _ _))
  exact optionElimWithInput (body := fun _ q => q.2) hfind (snd _ _)
    ((snd encNat encNat).comp (snd _ _))

@[fun_prop]
theorem computableInPolyTime_bfsReconstruct :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => bfsReconstruct p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encUnary) encNat) (encList encNat) := by
  let encIn := encPair (encPair (encList (encPair encNat encNat)) encUnary) encNat
  let encP := encList (encPair encNat encNat)
  have hpar : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => p.1.1) encIn encP :=
    (fst _ _).comp (fst _ _)
  have hsteps : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hinit : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => [p.2]) encIn
      (encList encNat) :=
    cons' (snd _ _) (const [])
  have hstep : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × List ℕ => bfsReconstructStep q.1 q.2)
      (encPair encP (encList encNat)) (encList encNat) := by
    unfold bfsReconstructStep
    refine optionElimWithInput ((head? encNat).comp (snd encP (encList encNat))) (const []) ?_
    have hp : ComputableInPolyTime (fun r : (List (ℕ × ℕ) × List ℕ) × ℕ => r.1.1)
        (encPair (encPair encP (encList encNat)) encNat) encP :=
      (fst encP (encList encNat)).comp (fst _ _)
    have hl : ComputableInPolyTime (fun r : (List (ℕ × ℕ) × List ℕ) × ℕ => r.1.2)
        (encPair (encPair encP (encList encNat)) encNat) (encList encNat) :=
      (snd encP (encList encNat)).comp (fst _ _)
    have hh : ComputableInPolyTime (fun r : (List (ℕ × ℕ) × List ℕ) × ℕ => r.2)
        (encPair (encPair encP (encList encNat)) encNat) encNat :=
      snd (encPair encP (encList encNat)) encNat
    have hparent := computableInPolyTime_bfsParentOf.comp (hp.prod hh)
    exact (hparent.beq hh).ite hl (cons' hparent hl)
  unfold bfsReconstruct
  refine (iterateWith_spec hpar hsteps hinit hstep
    (fun p i l => l.length ≤ i + 1 ∧ ∀ v ∈ l, (encNat v).length ≤ (encIn p).length)
    (fun p => by
      refine ⟨by simp, fun v hv => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv
      dsimp only [encIn]; simp only [length_encPair]; omega)
    (fun p i l _ hinv => by
      obtain ⟨hlen, hm⟩ := hinv
      cases l with
      | nil =>
        simp only [bfsReconstructStep, List.head?_nil, Option.elim_none]
        exact ⟨by simp, fun _ h => by cases h⟩
      | cons h r =>
        simp only [bfsReconstructStep, List.head?_cons, Option.elim_some]
        split_ifs
        · exact ⟨by omega, hm⟩
        · refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv
          · unfold bfsParentOf
            cases hf : p.1.1.find? (fun q => q.1 == h) with
            | none => exact hm h (by simp)
            | some q =>
              simp only [Option.elim_some]
              have hq_mem := List.mem_of_find?_eq_some hf
              have hq_le := SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
                (encL := encList (encPair encNat encNat)) p.1.1 q hq_mem
              have hpar_le : (encList (encPair encNat encNat) p.1.1).length ≤ (encIn p).length := by
                dsimp only [encIn]; simp only [length_encPair]; omega
              simp only [length_encPair] at hq_le
              omega
          · exact hm v hv)
    (size := fun p => 4 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 4 2 fun _ => le_rfl)
    (fun p i l hi hinv => by
      set L := (encIn p).length
      have hst_le : p.1.2 ≤ L := by
        dsimp only [L, encIn]; simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hl1 := length_encList_le encNat l hinv.2
      have hll : l.length ≤ L + 1 := by omega
      have h2 := hl1.trans (Nat.mul_le_mul_right _ hll)
      nlinarith)).1

theorem computableInPolyTime_bfsPath :
    ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) =>
        bfsPath p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encNat) (encList encWEdge))
        (encPair (encList encNat) (encList encNat)))
      (encOption (encList encNat)) := by
  let encG := encPair (encList encNat) (encList encWEdge)
  let encST := encPair (encList encNat) (encList encNat)
  let encIn := encPair encG encST
  let encP := encList (encPair encNat encNat)
  have hverts : ComputableInPolyTime (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) => p.1.1)
      encIn (encList encNat) :=
    (fst (encList encNat) (encList encWEdge)).comp (fst encG encST)
  have htgt : ComputableInPolyTime (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) => p.2.2)
      encIn (encList encNat) :=
    (snd (encList encNat) (encList encNat)).comp (snd encG encST)
  have hvis : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) => (bfsRun p.1.1 p.1.2 p.2.1 p.2.2).1)
      encIn (encList encNat) :=
    (fst (encList encNat) encP).comp computableInPolyTime_bfsRun
  have hpars : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) => (bfsRun p.1.1 p.1.2 p.2.1 p.2.2).2)
      encIn encP :=
    (snd (encList encNat) encP).comp computableInPolyTime_bfsRun
  have hfind : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) =>
        (bfsRun p.1.1 p.1.2 p.2.1 p.2.2).1.find? fun v => p.2.2.contains v)
      encIn (encOption encNat) := by
    refine findWithInput hvis ?_
    exact contains (htgt.comp (fst encIn encNat)) (snd encIn encNat)
  have harg : ComputableInPolyTime
      (fun q : ((List ℕ × List WEdge) × (List ℕ × List ℕ)) × ℕ =>
        (((bfsRun q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2).2, q.1.1.1.length), q.2))
      (encPair encIn encNat) (encPair (encPair encP encUnary) encNat) :=
    ((hpars.comp (fst encIn encNat)).prod
      (((length_list encNat).comp hverts).comp (fst encIn encNat))).prod (snd encIn encNat)
  have hrec_arg : ComputableInPolyTime
      (fun q : ((List ℕ × List WEdge) × (List ℕ × List ℕ)) × ℕ =>
        bfsReconstruct (bfsRun q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2).2 q.1.1.1.length q.2)
      (encPair encIn encNat) (encList encNat) :=
    polyTime_congr (computableInPolyTime_bfsReconstruct.comp harg) fun _ => rfl
  have hall : ComputableInPolyTime
      (fun p : (List ℕ × List WEdge) × (List ℕ × List ℕ) =>
        ((bfsRun p.1.1 p.1.2 p.2.1 p.2.2).1.find? fun v => p.2.2.contains v).map fun t =>
          bfsReconstruct (bfsRun p.1.1 p.1.2 p.2.1 p.2.2).2 p.1.1.length t)
      encIn (encOption (encList encNat)) :=
    optionMapWithInput
      (f := fun (p : (List ℕ × List WEdge) × (List ℕ × List ℕ)) (t : ℕ) =>
        bfsReconstruct (bfsRun p.1.1 p.1.2 p.2.1 p.2.2).2 p.1.1.length t)
      hfind hrec_arg
  exact polyTime_congr hall fun p => by
    unfold bfsPath; dsimp only
    cases (bfsRun p.1.1 p.1.2 p.2.1 p.2.2).1.find? (fun v => p.2.2.contains v) <;> rfl

end Papers.arxiv_2503_17114
