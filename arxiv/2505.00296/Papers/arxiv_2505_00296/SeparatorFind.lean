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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Balanced-Separator Partition Checker (`exact.tex:107-223`)

Given a graph `(n, adjB)`, a vertex subset `A_sub`, and a candidate separator `S ⊆ A_sub`, this
module decides in polynomial time whether `A_sub \ S` can be partitioned into two sets `(A₁, A₂)`
with no edges between them and `3 · |A₁| ≤ 2 · |A_sub|`, `3 · |A₂| ≤ 2 · |A_sub|`:
1. `rawReachFrom`: `n`-step BFS reachability bitvector inside `U = A_sub \ S`.
2. `rawComps`: connected components of `G[U]` indexed by their minimum vertex.
3. `rawFindBalancedSplit`: division-free subset-sum DP + backtracking over component sizes, proved
   sound, complete, and `ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM

/-! ## Connected Components of an Induced Subgraph `G[U]` -/

/-- One BFS expansion step on a length-`n` visited bitvector `vis` restricted to `U`. -/
@[expose] def rawReachStep (n : ℕ) (adjB : List Bool) (U : List ℕ) (vis : List Bool) : List Bool :=
  (List.range n).map fun v =>
    vis.getD v false ||
      ((U.any fun x => decide (x = v)) &&
        U.any fun w => vis.getD w false && adjB.getD (w * n + v) false)

/-- Length-`n` bitvector of vertices reachable from `u` inside `G[U]` in at most `n` steps. -/
@[expose] def rawReachFrom (n : ℕ) (adjB : List Bool) (U : List ℕ) (u : ℕ) : List Bool :=
  (rawReachStep n adjB U)^[n] ((List.range n).map fun v => decide (v = u))

/-- Minimum-index representatives of the connected components of `G[U]`. -/
@[expose] def rawCompReps (n : ℕ) (adjB : List Bool) (U : List ℕ) : List ℕ :=
  U.filter fun u =>
    let r := rawReachFrom n adjB U u
    U.all fun v => !r.getD v false || decide (u ≤ v)

/-- Connected components of `G[U]`, one per representative in `rawCompReps`. -/
@[expose] def rawComps (n : ℕ) (adjB : List Bool) (U : List ℕ) : List (List ℕ) :=
  (rawCompReps n adjB U).map fun rep =>
    let r := rawReachFrom n adjB U rep
    U.filter fun v => r.getD v false

/-- Predicate: `v` is reachable from `u` in at most `k` steps inside `U` in `x.graph`. -/
@[expose] def ReachInU (x : GHAInstance) (U : List ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v
  | k + 1, u, v =>
    ReachInU x U k u v ∨
      (v ∈ U ∧ ∃ w ∈ U, ReachInU x U k u w ∧
        ∃ hw : w < x.numAgents, ∃ hv : v < x.numAgents, x.graph.Adj ⟨w, hw⟩ ⟨v, hv⟩)

private theorem rawReachStep_iter_iff (x : GHAInstance) (U : List ℕ)
    (hU : ∀ u ∈ U, u < x.numAgents) (u : ℕ) (k : ℕ) :
    ∀ v < x.numAgents,
      ((rawReachStep x.numAgents x.adjBits U)^[k]
        ((List.range x.numAgents).map fun w => decide (w = u))).getD v false = true ↔
      ReachInU x U k u v := by
  induction k with
  | zero =>
    intro v hv
    have hlt : v < ((List.range x.numAgents).map fun w => decide (w = u)).length := by simp [hv]
    rw [Function.iterate_zero, id_eq, List.getD_eq_getElem _ false hlt]
    simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq, ReachInU]
    exact eq_comm
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply']
    set vis := (rawReachStep x.numAgents x.adjBits U)^[k]
      ((List.range x.numAgents).map fun w => decide (w = u))
    have hlt : v < (rawReachStep x.numAgents x.adjBits U vis).length := by
      simp [rawReachStep, hv]
    rw [List.getD_eq_getElem _ false hlt]
    simp only [rawReachStep, List.getElem_map, List.getElem_range, Bool.or_eq_true,
      Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, ReachInU]
    constructor
    · rintro (hprev | ⟨⟨v', hv', rfl⟩, w, hw, hvisw, hadj⟩)
      · exact Or.inl ((ih v hv).mp hprev)
      · refine Or.inr ⟨hv', w, hw, (ih w (hU w hw)).mp hvisw, hU w hw, hv, ?_⟩
        change x.adj ⟨w, hU w hw⟩ ⟨v', hv⟩ = true
        rw [← x.getD_adjBits ⟨w, hU w hw⟩ ⟨v', hv⟩]
        exact hadj
    · rintro (hprev | ⟨hvU, w, hw, hrw, hwlt, hvlt, hadj⟩)
      · exact Or.inl ((ih v hv).mpr hprev)
      · refine Or.inr ⟨⟨v, hvU, rfl⟩, w, hw, (ih w hwlt).mpr hrw, ?_⟩
        rw [x.getD_adjBits ⟨w, hwlt⟩ ⟨v, hvlt⟩]
        exact hadj

private theorem reachInU_mono (x : GHAInstance) (U : List ℕ) {k₁ k₂ u v : ℕ}
    (hk : k₁ ≤ k₂) (h : ReachInU x U k₁ u v) : ReachInU x U k₂ u v := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact h
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact h
    · exact Or.inl (ih (by omega))

private theorem reachInU_trans (x : GHAInstance) (U : List ℕ) {k₁ k₂ u w v : ℕ}
    (h1 : ReachInU x U k₁ u w) (h2 : ReachInU x U k₂ w v) :
    ReachInU x U (k₁ + k₂) u v := by
  induction k₂ generalizing v with
  | zero =>
    simp only [ReachInU] at h2; subst h2; simpa using h1
  | succ k₂ ih =>
    rcases h2 with h2' | ⟨hvU, z, hzU, hrz, hzlt, hvlt, hadj⟩
    · exact Or.inl (ih h2')
    · exact Or.inr ⟨hvU, z, hzU, ih hrz, hzlt, hvlt, hadj⟩

private theorem reachInU_symm (x : GHAInstance) (U : List ℕ) {k u v : ℕ}
    (hu : u ∈ U) (h : ReachInU x U k u v) : ReachInU x U k v u := by
  induction k generalizing u v with
  | zero => simp only [ReachInU] at h ⊢; exact h.symm
  | succ k ih =>
    rcases h with h' | ⟨hvU, w, hwU, hrw, hwlt, hvlt, hadj⟩
    · exact Or.inl (ih hu h')
    · have h1 : ReachInU x U 1 v w := Or.inr ⟨hwU, v, hvU, rfl, hvlt, hwlt, hadj.symm⟩
      have h2 : ReachInU x U k w u := ih hu hrw
      simpa [Nat.add_comm] using reachInU_trans x U h1 h2

private theorem reachInU_le_n (x : GHAInstance) (U : List ℕ)
    (hU : ∀ u ∈ U, u < x.numAgents) {k u v : ℕ} (hu : u ∈ U)
    (h : ReachInU x U k u v) : ReachInU x U x.numAgents u v := by
  induction k using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hkn : k ≤ x.numAgents
    · exact reachInU_mono x U hkn h
    · have hex_walk : ∀ (m : ℕ) (w : ℕ), ReachInU x U m u w →
          ∃ p : Fin (m + 1) → Fin x.numAgents,
            (p 0).val = u ∧ (p ⟨m, Nat.lt_succ_self m⟩).val = w ∧
            (∀ i, (p i).val ∈ U) ∧
            ∀ (i : ℕ) (hi : i < m),
              (p ⟨i, by omega⟩ = p ⟨i + 1, by omega⟩) ∨
              x.graph.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) := by
        intro m
        induction m with
        | zero =>
          intro w hw
          simp only [ReachInU] at hw; subst hw
          exact ⟨fun _ => ⟨u, hU u hu⟩, rfl, rfl, fun _ => hu, fun i hi => by omega⟩
        | succ m ihm =>
          intro w hw
          rcases hw with hw' | ⟨hwU, z, hzU, hrz, hzlt, hwlt, hadj⟩
          · obtain ⟨p, hp0, hpm, hpU, hstep⟩ := ihm w hw'
            refine ⟨fun i => if _ : i.val ≤ m then p ⟨i.val, by omega⟩ else p ⟨m, by omega⟩,
              by simp [hp0], by simp [hpm], fun i => by dsimp only; split_ifs <;> exact hpU _,
              fun i hi => ?_⟩
            by_cases him : i < m
            · have h1 : i ≤ m := by omega
              have h2 : i + 1 ≤ m := by omega
              simp only [h1, h2, ↓reduceDIte]
              exact hstep i him
            · have h1 : i ≤ m := by omega
              have h2 : ¬ i + 1 ≤ m := by omega
              simp only [h1, h2, ↓reduceDIte]
              left; congr 1; exact Fin.ext (show i = m by omega)
          · obtain ⟨p, hp0, hpm, hpU, hstep⟩ := ihm z hrz
            refine ⟨fun i => if _ : i.val ≤ m then p ⟨i.val, by omega⟩ else ⟨w, hwlt⟩,
              by simp [hp0], by simp,
              fun i => by
                dsimp only
                split_ifs
                · exact hpU _
                · exact hwU,
              fun i hi => ?_⟩
            by_cases him : i < m
            · have h1 : i ≤ m := by omega
              have h2 : i + 1 ≤ m := by omega
              simp only [h1, h2, ↓reduceDIte]
              exact hstep i him
            · have h1 : i ≤ m := by omega
              have h2 : ¬ i + 1 ≤ m := by omega
              simp only [h1, h2, ↓reduceDIte]
              right
              have hpm_eq : p ⟨i, by omega⟩ = ⟨z, hzlt⟩ := by
                have hi_eq : (⟨i, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
                  Fin.ext (show i = m by omega)
                rw [hi_eq]; exact Fin.ext hpm
              rw [hpm_eq]; exact hadj
      obtain ⟨p, hp0, hpk, hpU, hstep⟩ := hex_walk k v h
      have hnotinj : ¬ Function.Injective p := fun hinj => by
        have hle := Fintype.card_le_of_injective p hinj
        simp only [Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      have hlt_ij : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h))
      have hwalk_reach : ∀ (a d : ℕ) (hd : a + d ≤ k),
          ReachInU x U d (p ⟨a, by omega⟩).val (p ⟨a + d, by omega⟩).val := by
        intro a d
        induction d with
        | zero => intro _; simp [ReachInU]
        | succ d ihd =>
          intro hd
          have hprev := ihd (by omega)
          have hidx_eq : (⟨a + (d + 1), by omega⟩ : Fin (k + 1)) = ⟨a + d + 1, by omega⟩ :=
            Fin.ext (Nat.add_assoc a d 1).symm
          rw [hidx_eq]
          rcases hstep (a + d) (by omega) with heq | hadj
          · have hval : (p ⟨a + d, by omega⟩).val = (p ⟨a + d + 1, by omega⟩).val :=
              congrArg Fin.val heq
            rw [← hval]; exact Or.inl hprev
          · exact Or.inr ⟨hpU ⟨a + d + 1, by omega⟩, (p ⟨a + d, by omega⟩).val,
              hpU ⟨a + d, by omega⟩, hprev, (p ⟨a + d, by omega⟩).isLt,
              (p ⟨a + d + 1, by omega⟩).isLt, hadj⟩
      rcases hlt_ij with hlt | hlt
      · have h1 := hwalk_reach 0 i.val (by omega)
        have h2 := hwalk_reach j.val (k - j.val) (by omega)
        simp only [zero_add] at h1
        have h1' : ReachInU x U i.val u (p j).val := by
          rw [← hp0, ← hij_eq]; exact h1
        have h2' : ReachInU x U (k - j.val) (p j).val v := by
          have hk_eq : j.val + (k - j.val) = k := by omega
          have heq_end : p ⟨j.val + (k - j.val), by omega⟩ = p ⟨k, Nat.lt_succ_self k⟩ :=
            congrArg p (Fin.ext hk_eq)
          rw [heq_end, hpk] at h2; exact h2
        exact ih (i.val + (k - j.val)) (by omega) (reachInU_trans x U h1' h2')
      · have h1 := hwalk_reach 0 j.val (by omega)
        have h2 := hwalk_reach i.val (k - i.val) (by omega)
        simp only [zero_add] at h1
        have h1' : ReachInU x U j.val u (p i).val := by
          rw [← hp0, hij_eq]; exact h1
        have h2' : ReachInU x U (k - i.val) (p i).val v := by
          have hk_eq : i.val + (k - i.val) = k := by omega
          have heq_end : p ⟨i.val + (k - i.val), by omega⟩ = p ⟨k, Nat.lt_succ_self k⟩ :=
            congrArg p (Fin.ext hk_eq)
          rw [heq_end, hpk] at h2; exact h2
        exact ih (j.val + (k - i.val)) (by omega) (reachInU_trans x U h1' h2')

/-- Reachability inside `U` via `rawReachFrom` is an equivalence relation on `U` that respects
adjacency inside `U`. -/
theorem rawReachFrom_equiv (x : GHAInstance) (U : List ℕ) (hU : ∀ u ∈ U, u < x.numAgents) :
    (∀ u ∈ U, (rawReachFrom x.numAgents x.adjBits U u).getD u false = true) ∧
    (∀ u ∈ U, ∀ v ∈ U,
      (rawReachFrom x.numAgents x.adjBits U u).getD v false = true →
      (rawReachFrom x.numAgents x.adjBits U v).getD u false = true) ∧
    (∀ u ∈ U, ∀ w ∈ U, ∀ v ∈ U,
      (rawReachFrom x.numAgents x.adjBits U u).getD w false = true →
      (rawReachFrom x.numAgents x.adjBits U w).getD v false = true →
      (rawReachFrom x.numAgents x.adjBits U u).getD v false = true) ∧
    (∀ u ∈ U, ∀ v ∈ U, ∀ (hu : u < x.numAgents) (hv : v < x.numAgents),
      x.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
      (rawReachFrom x.numAgents x.adjBits U u).getD v false = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [rawReachFrom, rawReachStep_iter_iff x U hU u x.numAgents u (hU u hu)]
    exact reachInU_mono x U (Nat.zero_le _) rfl
  · intro u hu v hv h
    rw [rawReachFrom, rawReachStep_iter_iff x U hU u x.numAgents v (hU v hv)] at h
    rw [rawReachFrom, rawReachStep_iter_iff x U hU v x.numAgents u (hU u hu)]
    exact reachInU_symm x U hu h
  · intro u hu w hw v hv h1 h2
    rw [rawReachFrom, rawReachStep_iter_iff x U hU u x.numAgents w (hU w hw)] at h1
    rw [rawReachFrom, rawReachStep_iter_iff x U hU w x.numAgents v (hU v hv)] at h2
    rw [rawReachFrom, rawReachStep_iter_iff x U hU u x.numAgents v (hU v hv)]
    exact reachInU_le_n x U hU hu (reachInU_trans x U h1 h2)
  · intro u hu v hv hult hvlt hadj
    rw [rawReachFrom, rawReachStep_iter_iff x U hU u x.numAgents v hvlt]
    have h1 : ReachInU x U 1 u v := Or.inr ⟨hv, u, hu, rfl, hult, hvlt, hadj⟩
    exact reachInU_le_n x U hU hu h1

/-- Every vertex `u ∈ U` belongs to a unique connected component in `rawComps`, and distinct
components have no edges between them. -/
theorem rawComps_partition (x : GHAInstance) (U : List ℕ)
    (hU : ∀ u ∈ U, u < x.numAgents) (hUnod : U.Nodup) :
    let comps := rawComps x.numAgents x.adjBits U
    (∀ c ∈ comps, c.Nodup ∧ ∀ v ∈ c, v ∈ U) ∧
    (∀ v ∈ U, ∃! i : Fin comps.length, v ∈ comps[i.val]) ∧
    ((comps.map List.length).sum = U.length) ∧
    (∀ (i j : Fin comps.length), i ≠ j →
      ∀ u ∈ comps[i.val], ∀ v ∈ comps[j.val],
        ∀ (hu : u < x.numAgents) (hv : v < x.numAgents), ¬ x.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  obtain ⟨hrefl, hsymm, htrans, hadj_r⟩ := rawReachFrom_equiv x U hU
  set reps := rawCompReps x.numAgents x.adjBits U
  set comps := rawComps x.numAgents x.adjBits U
  have hreps_sub : ∀ r ∈ reps, r ∈ U := fun r hr => (List.mem_filter.mp hr).1
  have hreps_nod : reps.Nodup := List.Nodup.filter _ hUnod
  have hreps_min : ∀ r ∈ reps, ∀ v ∈ U,
      (rawReachFrom x.numAgents x.adjBits U r).getD v false = true → r ≤ v := by
    intro r hr v hv hrv
    have hall := List.all_eq_true.mp (List.mem_filter.mp hr).2 v hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
    rcases hall with hfalse | hle
    · exact absurd (hfalse.symm.trans hrv) Bool.false_ne_true
    · exact hle
  have hrep_unique : ∀ v ∈ U, ∃! r, r ∈ reps ∧
      (rawReachFrom x.numAgents x.adjBits U r).getD v false = true := by
    intro v hv
    let Cfin : Finset ℕ := (U.filter fun w =>
      (rawReachFrom x.numAgents x.adjBits U v).getD w false).toFinset
    have hCne : Cfin.Nonempty := ⟨v, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hv, hrefl v hv⟩)⟩
    let r := Cfin.min' hCne
    have hr_mem_C : r ∈ Cfin := Finset.min'_mem Cfin hCne
    have hr_filt := List.mem_filter.mp (List.mem_toFinset.mp hr_mem_C)
    have hrU : r ∈ U := hr_filt.1
    have hvr : (rawReachFrom x.numAgents x.adjBits U v).getD r false = true := hr_filt.2
    have hrv : (rawReachFrom x.numAgents x.adjBits U r).getD v false = true := hsymm v hv r hrU hvr
    have hr_rep : r ∈ reps := by
      refine List.mem_filter.mpr ⟨hrU, List.all_eq_true.mpr fun w hw => ?_⟩
      by_cases hrw : (rawReachFrom x.numAgents x.adjBits U r).getD w false = true
      · have hvw := htrans v hv r hrU w hw hvr hrw
        have hwC : w ∈ Cfin := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hw, hvw⟩)
        have hle : r ≤ w := Finset.min'_le Cfin w hwC
        simp [hle]
      · have hbf := Bool.eq_false_iff.mpr hrw
        simp only [hbf, Bool.not_false, Bool.true_or]
    refine ⟨r, ⟨hr_rep, hrv⟩, fun r' ⟨hr'_rep, hr'v⟩ => ?_⟩
    have hr'U := hreps_sub r' hr'_rep
    have hrr' := htrans r hrU v hv r' hr'U hrv (hsymm r' hr'U v hv hr'v)
    have hr'r := hsymm r hrU r' hr'U hrr'
    exact le_antisymm (hreps_min r' hr'_rep r hrU hr'r) (hreps_min r hr_rep r' hr'U hrr')
  have hpart_i : ∀ v ∈ U, ∃! i : Fin comps.length, v ∈ comps[i.val] := by
    intro v hv
    obtain ⟨r, ⟨hr_rep, hrv⟩, huniq⟩ := hrep_unique v hv
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hr_rep
    have hlen_eq : comps.length = reps.length := List.length_map _
    refine ⟨⟨idx, hlen_eq.symm ▸ hidx⟩, ?_, ?_⟩
    · simp only [comps, rawComps, List.getElem_map, List.mem_filter]
      exact ⟨hv, hget.symm ▸ hrv⟩
    · intro j hj
      simp only [comps, rawComps, List.getElem_map, List.mem_filter] at hj
      have hj_lt : j.val < reps.length := hlen_eq ▸ j.isLt
      have hreq := huniq (reps[j.val]'hj_lt) ⟨List.getElem_mem hj_lt, hj.2⟩
      have hget_eq : reps[j.val]'hj_lt = reps[idx]'hidx := hreq.trans hget.symm
      have hfin : (⟨j.val, hj_lt⟩ : Fin reps.length) = ⟨idx, hidx⟩ :=
        List.nodup_iff_injective_getElem.mp hreps_nod hget_eq
      exact Fin.ext (show j.val = idx from congrArg Fin.val hfin)
  refine ⟨?_, hpart_i, ?_, ?_⟩
  · intro c hc
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨List.Nodup.filter _ hUnod, fun v hv => (List.mem_filter.mp hv).1⟩
  · have hsum_card : (comps.map List.length).sum =
        ∑ i : Fin comps.length, (comps[i.val].toFinset).card := by
      have h1 : (comps.map List.length) =
          (List.finRange comps.length).map fun i => (comps[i.val].toFinset).card := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        have hi' : i < comps.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_finRange]
        have hcnod : (comps[i]'hi').Nodup := by
          obtain ⟨r, _, hr_eq⟩ := List.mem_map.mp (List.getElem_mem hi')
          rw [← hr_eq]; exact List.Nodup.filter _ hUnod
        exact (List.toFinset_card_of_nodup hcnod).symm
      rw [Fin.sum_univ_def, h1]
    rw [hsum_card, ← Finset.card_biUnion]
    · rw [← List.toFinset_card_of_nodup hUnod]
      congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨r, _, hr_eq⟩ := List.mem_map.mp (List.getElem_mem i.isLt)
        rw [← hr_eq] at hi; exact (List.mem_filter.mp hi).1
      · intro hv; obtain ⟨i, hi, _⟩ := hpart_i v hv; exact ⟨i, hi⟩
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro v hvi hvj
      rw [List.mem_toFinset] at hvi hvj
      have hvU : v ∈ U := by
        obtain ⟨r, _, hr_eq⟩ := List.mem_map.mp (List.getElem_mem i.isLt)
        rw [← hr_eq] at hvi; exact (List.mem_filter.mp hvi).1
      obtain ⟨k, _, huniq⟩ := hpart_i v hvU
      exact hij ((huniq i hvi).trans (huniq j hvj).symm)
  · intro i j hij u hu v hv hult hvlt hadj
    have hlen_eq : comps.length = reps.length := List.length_map _
    have hi_lt : i.val < reps.length := hlen_eq ▸ i.isLt
    simp only [rawComps, List.getElem_map, List.mem_filter] at hu hv
    have hr_i : reps[i.val]'hi_lt ∈ U := hreps_sub _ (List.getElem_mem hi_lt)
    have huv := hadj_r u hu.1 v hv.1 hult hvlt hadj
    have hri_v := htrans (reps[i.val]'hi_lt) hr_i u hu.1 v hv.1 hu.2 huv
    have hv_in_i : v ∈ comps[i.val] := by
      simp only [comps, rawComps, List.getElem_map, List.mem_filter]
      exact ⟨hv.1, hri_v⟩
    obtain ⟨k, _, huniq⟩ := hpart_i v hv.1
    exact hij ((huniq i hv_in_i).trans (huniq j (by
      simp only [comps, rawComps, List.getElem_map, List.mem_filter]; exact hv)).symm)

/-! ## Division-Free Subset-Sum DP and Balanced Partition Recovery -/

/-- One DP row update: given component sizes `szs`, width `W`, and current table `tbl` (length
`(C + 1) * (W + 1)`) at row `j`, computes the updated table with row `j + 1` filled. -/
@[expose] def rawSubsetSumStep (szs : List ℕ) (W : ℕ) (st : ℕ × List Bool) : ℕ × List Bool :=
  let j := st.1
  let tbl := st.2
  let C := szs.length
  let sz := szs.getD j 0
  let rowLen := W + 1
  let tbl' := (List.range (C + 1)).flatMap fun r =>
    (List.range rowLen).map fun w =>
      if decide (r = j + 1) then
        tbl.getD (j * rowLen + w) false ||
          (decide (sz ≤ w) && tbl.getD (j * rowLen + (w - sz)) false)
      else
        tbl.getD (r * rowLen + w) false
  (j + 1, tbl')

/-- Full subset-sum DP table of length `(szs.length + 1) * (W + 1)`. Entry `j * (W + 1) + w` is
`true` iff some subset of `szs.take j` sums to `w`. -/
@[expose] def rawSubsetSumTable (szs : List ℕ) (W : ℕ) : List Bool :=
  let C := szs.length
  let rowLen := W + 1
  let initTbl := (List.range ((C + 1) * rowLen)).map fun idx => decide (idx = 0)
  ((rawSubsetSumStep szs W)^[C] (0, initTbl)).2

/-- One backtracking step from `j = C - 1` down to `0` recovering chosen components. -/
@[expose] def rawBacktrackStep (szs : List ℕ) (W : ℕ) (tbl : List Bool)
    (st : ℕ × ℕ × List Bool) : ℕ × ℕ × List Bool :=
  let step := st.1
  let remW := st.2.1
  let chosen := st.2.2
  let j := szs.length - 1 - step
  let sz := szs.getD j 0
  let rowLen := W + 1
  if decide (sz ≤ remW) && tbl.getD (j * rowLen + (remW - sz)) false then
    (step + 1, remW - sz, true :: chosen)
  else
    (step + 1, remW, false :: chosen)

/-- Backtrack a length-`szs.length` boolean indicator vector of components summing to `targetW`. -/
@[expose] def rawBacktrack (szs : List ℕ) (W : ℕ) (tbl : List Bool) (targetW : ℕ) : List Bool :=
  ((rawBacktrackStep szs W tbl)^[szs.length] (0, targetW, [])).2.2

/-- Polynomial-time balanced-partition finder: given `(n, adjB, A_sub, S)`, decides whether
`A_sub \ S` can be partitioned into `(A₁, A₂)` with no cross edges and
`3 * |A₁| ≤ 2 * |A_sub|`, `3 * |A₂| ≤ 2 * |A_sub|`, returning `some (A₁, A₂)` if so. -/
@[expose] def rawFindBalancedSplit (n : ℕ) (adjB : List Bool) (A_sub S : List ℕ) :
    Option (List ℕ × List ℕ) :=
  let U := A_sub.filter fun a => !(S.any fun s => decide (s = a))
  let comps := rawComps n adjB U
  let szs := comps.map List.length
  let s := A_sub.length
  let C := comps.length
  let tbl := rawSubsetSumTable szs s
  let goodWs := (List.range (s + 1)).filter fun w =>
    decide (3 * w ≤ 2 * s) && decide (3 * (U.length - w) ≤ 2 * s) &&
      tbl.getD (C * (s + 1) + w) false
  if goodWs.isEmpty then none
  else
    let targetW := goodWs.getD 0 0
    let chosen := rawBacktrack szs s tbl targetW
    let A₁ := (List.range C).flatMap fun i =>
      if chosen.getD i false then comps.getD i [] else []
    let A₂ := (List.range C).flatMap fun i =>
      if !chosen.getD i false then comps.getD i [] else []
    some (A₁, A₂)

/-! ## Correctness of Subset-Sum DP and `rawFindBalancedSplit` -/

private theorem rawSubsetSum_spec (szs : List ℕ) (W : ℕ) :
    ∀ k ≤ szs.length,
      let st := (rawSubsetSumStep szs W)^[k]
        (0, (List.range ((szs.length + 1) * (W + 1))).map fun idx => decide (idx = 0))
      st.1 = k ∧ st.2.length = (szs.length + 1) * (W + 1) ∧
      ∀ j ≤ k, ∀ w ≤ W,
        st.2.getD (j * (W + 1) + w) false = true ↔
          ∃ mask : Fin j → Bool,
            ∑ i : Fin j, (if mask i then szs.getD i.val 0 else 0) = w := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, by simp, fun j hj w hw => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    have hlt : 0 * (W + 1) + w < ((List.range ((szs.length + 1) * (W + 1))).map
        fun idx => decide (idx = 0)).length := by
      simp only [List.length_map, List.length_range]
      have : 1 * (W + 1) ≤ (szs.length + 1) * (W + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [Function.iterate_zero, id_eq, List.getD_eq_getElem _ false hlt]
    simp only [List.getElem_map, List.getElem_range, zero_mul, zero_add, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, by simp⟩
    · rintro ⟨_, hsum⟩; simp at hsum; exact hsum.symm
  | succ k ih =>
    intro hk
    obtain ⟨hst1, hstlen, hspec⟩ := ih (by omega)
    set st := (rawSubsetSumStep szs W)^[k]
      (0, (List.range ((szs.length + 1) * (W + 1))).map fun idx => decide (idx = 0))
    rw [Function.iterate_succ_apply']
    let rowFn : ℕ → List Bool := fun r =>
      (List.range (W + 1)).map fun w =>
        if decide (r = st.1 + 1) then
          st.2.getD (st.1 * (W + 1) + w) false ||
            (decide (szs.getD st.1 0 ≤ w) &&
              st.2.getD (st.1 * (W + 1) + (w - szs.getD st.1 0)) false)
        else st.2.getD (r * (W + 1) + w) false
    have hlen_step : (rawSubsetSumStep szs W st).2.length = (szs.length + 1) * (W + 1) := by
      change ((List.range (szs.length + 1)).flatMap rowFn).length = (szs.length + 1) * (W + 1)
      simp [rowFn, List.length_flatMap]
    refine ⟨by change st.1 + 1 = k + 1; omega, hlen_step, fun j hj w hw => ?_⟩
    have hidx_lt : j * (W + 1) + w < (szs.length + 1) * (W + 1) := by
      have h1 : (j + 1) * (W + 1) ≤ (szs.length + 1) * (W + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hlt : j * (W + 1) + w < (rawSubsetSumStep szs W st).2.length := hlen_step.symm ▸ hidx_lt
    rw [List.getD_eq_getElem _ false hlt]
    have hrow : ∀ r ∈ List.range (szs.length + 1), (rowFn r).length = W + 1 := fun r _ => by
      simp [rowFn]
    have hflat := getElem_flatMap_const_len (l := List.range (szs.length + 1)) (f := rowFn)
      (k := W + 1) hrow (i := j) (j := w) (by simp; omega) (by omega)
    have hdef : (rawSubsetSumStep szs W st).2 = (List.range (szs.length + 1)).flatMap rowFn := rfl
    have hget_eq : (rawSubsetSumStep szs W st).2[j * (W + 1) + w]'hlt =
        ((List.range (szs.length + 1)).flatMap rowFn)[j * (W + 1) + w]'(hdef ▸ hlt) := by
      simp [hdef]
    rw [hget_eq, hflat]
    simp only [rowFn, hst1, List.getElem_map, List.getElem_range]
    by_cases hjeq : j = k + 1
    · subst hjeq
      simp only [decide_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hspec k le_rfl w hw]
      constructor
      · rintro (⟨mask, hsum⟩ | ⟨hsz_le, hprev⟩)
        · refine ⟨Fin.snoc mask false, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Bool.false_eq_true,
            ↓reduceIte, add_zero]
          exact hsum
        · obtain ⟨mask, hsum⟩ := (hspec k le_rfl (w - szs.getD k 0) (by omega)).mp hprev
          refine ⟨Fin.snoc mask true, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, ↓reduceIte, Fin.val_last]
          have hsub : w - szs.getD k 0 + szs.getD k 0 = w := Nat.sub_add_cancel hsz_le
          rw [hsum]
          exact hsub
      · rintro ⟨mask, hsum⟩
        rw [Fin.sum_univ_castSucc] at hsum
        cases hlast : mask (Fin.last k) with
        | false =>
          rw [hlast] at hsum
          simp only [Fin.val_castSucc, Bool.false_eq_true, ↓reduceIte, add_zero] at hsum
          exact Or.inl ⟨fun i => mask i.castSucc, hsum⟩
        | true =>
          rw [hlast] at hsum
          simp only [Fin.val_castSucc, ↓reduceIte, Fin.val_last] at hsum
          have hsz_le : szs.getD k 0 ≤ w := by omega
          refine Or.inr ⟨hsz_le, (hspec k le_rfl (w - szs.getD k 0) (by omega)).mpr
            ⟨fun i => mask i.castSucc, by dsimp only; omega⟩⟩
    · have hjle : j ≤ k := by omega
      simp only [hjeq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hspec j hjle w hw

private theorem rawBacktrack_spec (szs : List ℕ) (W targetW : ℕ) (htarget : targetW ≤ W)
    (htbl : (rawSubsetSumTable szs W).getD (szs.length * (W + 1) + targetW) false = true) :
    let ch := rawBacktrack szs W (rawSubsetSumTable szs W) targetW
    ch.length = szs.length ∧
      ∑ i : Fin szs.length, (if ch.getD i.val false then szs.getD i.val 0 else 0) = targetW := by
  set tbl := rawSubsetSumTable szs W
  have hspec := (rawSubsetSum_spec szs W szs.length le_rfl).2.2
  have hinv : ∀ s ≤ szs.length,
      let st := (rawBacktrackStep szs W tbl)^[s] (0, targetW, [])
      st.1 = s ∧ st.2.1 ≤ W ∧ st.2.2.length = s ∧
      tbl.getD ((szs.length - s) * (W + 1) + st.2.1) false = true ∧
      st.2.1 + ∑ i : Fin s,
        (if st.2.2.getD i.val false then szs.getD (szs.length - s + i.val) 0 else 0) = targetW := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨rfl, htarget, rfl, by simpa using htbl, by simp⟩
    | succ s ih =>
      intro hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
      set st := (rawBacktrackStep szs W tbl)^[s] (0, targetW, []) with hst_def
      rw [Function.iterate_succ_apply', ← hst_def]
      set j := szs.length - 1 - s with hj_def
      have hj_eq : szs.length - (s + 1) = j := by omega
      have hprev_j : szs.length - s = j + 1 := by omega
      unfold rawBacktrackStep
      dsimp only
      rw [h1, ← hj_def]
      by_cases hcond : (decide (szs.getD j 0 ≤ st.2.1) &&
          tbl.getD (j * (W + 1) + (st.2.1 - szs.getD j 0)) false) = true
      · rw [hcond]
        simp only [↓reduceIte, List.length_cons]
        obtain ⟨hsz_le, htbl_j⟩ := Bool.and_eq_true_iff.mp hcond
        rw [decide_eq_true_eq] at hsz_le
        refine ⟨trivial, by omega, by omega, by rwa [hj_eq], ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, ↓reduceIte, add_zero, Fin.val_succ,
          List.getD_cons_succ]
        have hidx : ∀ i : Fin s, szs.length - (s + 1) + (i.val + 1) = szs.length - s + i.val := by
          intro i; omega
        simp_rw [hidx]
        rw [hj_eq]
        omega
      · have hbf : (decide (szs.getD j 0 ≤ st.2.1) &&
            tbl.getD (j * (W + 1) + (st.2.1 - szs.getD j 0)) false) = false :=
          Bool.eq_false_iff.mpr hcond
        rw [hbf]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have htbl_j : tbl.getD (j * (W + 1) + st.2.1) false = true := by
          rw [hprev_j] at h4
          obtain ⟨mask, hsum⟩ := (hspec (j + 1) (by omega) st.2.1 h2).mp h4
          rw [Fin.sum_univ_castSucc] at hsum
          cases hlast : mask (Fin.last j) with
          | false =>
            rw [hlast] at hsum
            simp only [Fin.val_castSucc, Bool.false_eq_true, ↓reduceIte, add_zero] at hsum
            exact (hspec j (by omega) st.2.1 h2).mpr ⟨fun i => mask i.castSucc, hsum⟩
          | true =>
            exfalso
            rw [hlast] at hsum
            simp only [Fin.val_castSucc, ↓reduceIte, Fin.val_last] at hsum
            have hsz_le : szs.getD j 0 ≤ st.2.1 := by omega
            have hsub := (hspec j (by omega) (st.2.1 - szs.getD j 0) (by omega)).mpr
              ⟨fun i => mask i.castSucc, by dsimp only; omega⟩
            exact hcond (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hsz_le, hsub⟩)
        refine ⟨trivial, h2, by omega, by rwa [hj_eq], ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, zero_add,
          Fin.val_succ, List.getD_cons_succ]
        have hidx : ∀ i : Fin s, szs.length - (s + 1) + (i.val + 1) = szs.length - s + i.val := by
          intro i; omega
        simp_rw [hidx]
        exact h5
  obtain ⟨_, hrem_le, hlen, htbl0, hsum⟩ := hinv szs.length le_rfl
  rw [Nat.sub_self] at htbl0 hsum
  have hrem0 : ((rawBacktrackStep szs W tbl)^[szs.length] (0, targetW, [])).2.1 = 0 := by
    obtain ⟨_, h0⟩ := (hspec 0 (Nat.zero_le _) _ hrem_le).mp htbl0
    simp at h0; exact h0.symm
  refine ⟨hlen, ?_⟩
  rw [hrem0, zero_add] at hsum
  simpa [rawBacktrack] using hsum

/-- Soundness of `rawFindBalancedSplit`: returning `some (A₁, A₂)` yields a valid balanced
partition of `A_sub \ S` with no cross edges in `x.graph`. -/
theorem rawFindBalancedSplit_sound (x : GHAInstance) (A_sub S A₁ A₂ : List ℕ)
    (hA : ∀ a ∈ A_sub, a < x.numAgents) (hAnod : A_sub.Nodup)
    (hres : rawFindBalancedSplit x.numAgents x.adjBits A_sub S = some (A₁, A₂)) :
    A₁.Nodup ∧ A₂.Nodup ∧
    (∀ a ∈ A₁, a ∈ A_sub ∧ a ∉ S) ∧
    (∀ a ∈ A₂, a ∈ A_sub ∧ a ∉ S) ∧
    (∀ a ∈ A₁, a ∉ A₂) ∧
    (∀ a ∈ A_sub, a ∈ S ∨ a ∈ A₁ ∨ a ∈ A₂) ∧
    3 * A₁.length ≤ 2 * A_sub.length ∧
    3 * A₂.length ≤ 2 * A_sub.length ∧
    (∀ u ∈ A₁, ∀ v ∈ A₂, ∀ (hu : u < x.numAgents) (hv : v < x.numAgents),
      ¬ x.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  unfold rawFindBalancedSplit at hres
  dsimp only at hres
  set U := A_sub.filter fun a => !(S.any fun s => decide (s = a))
  set comps := rawComps x.numAgents x.adjBits U
  set szs := comps.map List.length
  set s := A_sub.length
  set C := comps.length
  set tbl := rawSubsetSumTable szs s
  set goodWs := (List.range (s + 1)).filter fun w =>
    decide (3 * w ≤ 2 * s) && decide (3 * (U.length - w) ≤ 2 * s) &&
      tbl.getD (C * (s + 1) + w) false
  by_cases hem : goodWs.isEmpty = true
  · rw [hem] at hres; simp at hres
  · rw [Bool.eq_false_iff.mpr hem] at hres
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    have hne : goodWs ≠ [] := fun h => hem (List.isEmpty_iff.mpr h)
    have hpos : 0 < goodWs.length := List.length_pos_of_ne_nil hne
    set targetW := goodWs.getD 0 0
    have htw_mem : targetW ∈ goodWs := by
      rw [show targetW = goodWs[0]'hpos from List.getD_eq_getElem goodWs 0 hpos]
      exact List.getElem_mem hpos
    have htw_filt := List.mem_filter.mp htw_mem
    have htw_le : targetW ≤ s := Nat.le_of_lt_succ (List.mem_range.mp htw_filt.1)
    obtain ⟨h3_both, htbl_tw⟩ := Bool.and_eq_true_iff.mp htw_filt.2
    obtain ⟨h3w, h3U⟩ := Bool.and_eq_true_iff.mp h3_both
    rw [decide_eq_true_eq] at h3w h3U
    have hszs_len : szs.length = C := List.length_map _
    have hbt := rawBacktrack_spec szs s targetW htw_le (by rwa [hszs_len])
    set chosen := rawBacktrack szs s tbl targetW
    have hU_lt : ∀ u ∈ U, u < x.numAgents := fun u hu => hA u (List.mem_filter.mp hu).1
    have hU_nod : U.Nodup := List.Nodup.filter _ hAnod
    obtain ⟨hc_nod, hc_part, hc_sum, hc_noedge⟩ := rawComps_partition x U hU_lt hU_nod
    have hmemU : ∀ a, a ∈ U ↔ a ∈ A_sub ∧ a ∉ S := by
      intro a
      simp only [U, List.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hs => h2 a hs rfl⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun s hs heq => h2 (heq ▸ hs)⟩⟩
    have hflat_nod : ∀ (p : ℕ → Bool),
        ((List.range C).flatMap fun i => if p i then comps.getD i [] else []).Nodup := by
      intro p
      rw [List.nodup_flatMap]
      refine ⟨fun i hi => ?_, ?_⟩
      · have hiC : i < C := List.mem_range.mp hi
        by_cases hp : p i = true
        · rw [hp]; simp only [↓reduceIte, List.getD_eq_getElem comps [] hiC]
          exact (hc_nod _ (List.getElem_mem hiC)).1
        · rw [Bool.eq_false_iff.mpr hp]; simp
      · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro i j hi hj hlt
        have hiC : i < C := List.mem_range.mp hi
        have hjC : j < C := List.mem_range.mp hj
        intro v hvi hvj
        dsimp only at hvi hvj
        by_cases hpi : p i = true
        · by_cases hpj : p j = true
          · rw [hpi] at hvi; rw [hpj] at hvj
            simp only [↓reduceIte, List.getD_eq_getElem comps [] hiC] at hvi
            simp only [↓reduceIte, List.getD_eq_getElem comps [] hjC] at hvj
            have hvU := (hc_nod _ (List.getElem_mem hiC)).2 v hvi
            obtain ⟨k, _, huniq⟩ := hc_part v hvU
            have hEq := (huniq ⟨i, hiC⟩ hvi).trans (huniq ⟨j, hjC⟩ hvj).symm
            exact absurd (congrArg Fin.val hEq) (ne_of_lt hlt)
          · rw [Bool.eq_false_iff.mpr hpj] at hvj; simp at hvj
        · rw [Bool.eq_false_iff.mpr hpi] at hvi; simp at hvi
    have hlen_A1 : ((List.range C).flatMap fun i =>
        if chosen.getD i false then comps.getD i [] else []).length = targetW := by
      rw [List.length_flatMap]
      have hsum_eq : ((List.range C).map fun i =>
          (if chosen.getD i false then comps.getD i [] else []).length).sum =
        ∑ i : Fin szs.length, (if chosen.getD i.val false then szs.getD i.val 0 else 0) := by
        have hrange : List.range C = (List.finRange szs.length).map Fin.val := by
          refine List.ext_getElem (by simp [hszs_len]) fun i hi _ => by simp
        rw [Fin.sum_univ_def, hrange, List.map_map]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        have hiC : i.val < C := hszs_len ▸ i.isLt
        simp only [Function.comp_apply, List.getD_eq_getElem comps [] hiC,
          List.getD_eq_getElem szs 0 i.isLt, szs, List.getElem_map]
        split_ifs <;> rfl
      rw [hsum_eq]; exact hbt.2
    have hlen_add :
        ((List.range C).flatMap fun i =>
          if chosen.getD i false then comps.getD i [] else []).length +
        ((List.range C).flatMap fun i =>
          if !chosen.getD i false then comps.getD i [] else []).length = U.length := by
      rw [List.length_flatMap, List.length_flatMap, ← hc_sum]
      have hrange : List.range C = (List.finRange C).map Fin.val :=
        List.ext_getElem (by simp) fun i hi _ => by simp
      have hL : ∀ f : ℕ → ℕ, ((List.range C).map f).sum = ∑ i : Fin C, f i.val := fun f => by
        rw [Fin.sum_univ_def, hrange, List.map_map]; rfl
      rw [hL, hL, ← Finset.sum_add_distrib]
      have hR : (comps.map List.length).sum = ∑ i : Fin C, (comps[i.val]).length := by
        rw [Fin.sum_univ_def]
        congr 1
        refine List.ext_getElem (by simp [C]) fun i hi _ => by simp
      rw [hR]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem comps [] i.isLt]
      cases chosen.getD i.val false <;> simp
    refine ⟨hflat_nod _, hflat_nod _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp ha
      have hiC : i < C := List.mem_range.mp hi
      by_cases hci : chosen.getD i false = true
      · rw [hci] at hai; simp only [↓reduceIte, List.getD_eq_getElem comps [] hiC] at hai
        exact (hmemU a).mp ((hc_nod _ (List.getElem_mem hiC)).2 a hai)
      · rw [Bool.eq_false_iff.mpr hci] at hai; simp at hai
    · intro a ha
      obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp ha
      have hiC : i < C := List.mem_range.mp hi
      by_cases hci : chosen.getD i false = true
      · rw [hci] at hai; simp at hai
      · rw [Bool.eq_false_iff.mpr hci] at hai
        simp only [Bool.not_false, ↓reduceIte, List.getD_eq_getElem comps [] hiC] at hai
        exact (hmemU a).mp ((hc_nod _ (List.getElem_mem hiC)).2 a hai)
    · intro a ha1 ha2
      obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp ha1
      obtain ⟨j, hj, haj⟩ := List.mem_flatMap.mp ha2
      have hiC : i < C := List.mem_range.mp hi
      have hjC : j < C := List.mem_range.mp hj
      by_cases hci : chosen.getD i false = true
      · by_cases hcj : chosen.getD j false = true
        · rw [hcj] at haj; simp at haj
        · rw [hci] at hai; rw [Bool.eq_false_iff.mpr hcj] at haj
          simp only [↓reduceIte, List.getD_eq_getElem comps [] hiC] at hai
          simp only [Bool.not_false, ↓reduceIte, List.getD_eq_getElem comps [] hjC] at haj
          have haU := (hc_nod _ (List.getElem_mem hiC)).2 a hai
          obtain ⟨k, _, huniq⟩ := hc_part a haU
          have hEq : i = j :=
            congrArg Fin.val ((huniq ⟨i, hiC⟩ hai).trans (huniq ⟨j, hjC⟩ haj).symm)
          subst hEq; exact hcj hci
      · rw [Bool.eq_false_iff.mpr hci] at hai; simp at hai
    · intro a ha
      by_cases haS : a ∈ S
      · exact Or.inl haS
      · right
        obtain ⟨i, hi, _⟩ := hc_part a ((hmemU a).mpr ⟨ha, haS⟩)
        cases hci : chosen.getD i.val false
        · right
          refine List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
          rw [hci]; simp only [Bool.not_false, ↓reduceIte, List.getD_eq_getElem comps [] i.isLt]
          exact hi
        · left
          refine List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
          rw [hci]; simp only [↓reduceIte, List.getD_eq_getElem comps [] i.isLt]
          exact hi
    · rw [hlen_A1]; exact h3w
    · omega
    · intro u hu v hv hult hvlt hadj
      obtain ⟨i, hi, hui⟩ := List.mem_flatMap.mp hu
      obtain ⟨j, hj, hvj⟩ := List.mem_flatMap.mp hv
      have hiC : i < C := List.mem_range.mp hi
      have hjC : j < C := List.mem_range.mp hj
      by_cases hci : chosen.getD i false = true
      · by_cases hcj : chosen.getD j false = true
        · rw [hcj] at hvj; simp at hvj
        · rw [hci] at hui; rw [Bool.eq_false_iff.mpr hcj] at hvj
          simp only [↓reduceIte, List.getD_eq_getElem comps [] hiC] at hui
          simp only [Bool.not_false, ↓reduceIte, List.getD_eq_getElem comps [] hjC] at hvj
          have hij : (⟨i, hiC⟩ : Fin C) ≠ ⟨j, hjC⟩ := by
            intro h; have := congrArg Fin.val h; subst this; exact hcj hci
          exact hc_noedge ⟨i, hiC⟩ ⟨j, hjC⟩ hij u hui v hvj hult hvlt hadj
      · rw [Bool.eq_false_iff.mpr hci] at hui; simp at hui

/-- Completeness of `rawFindBalancedSplit`: if `A_sub \ S` admits ANY balanced partition `(V₁, V₂)`
with no cross edges in `x.graph`, then `rawFindBalancedSplit` succeeds (`isSome = true`). -/
theorem rawFindBalancedSplit_complete (x : GHAInstance) (A_sub S : List ℕ)
    (hA : ∀ a ∈ A_sub, a < x.numAgents) (hAnod : A_sub.Nodup)
    (V₁ V₂ : Finset (Fin x.numAgents))
    (hdisj : Disjoint V₁ V₂)
    (hpart : ∀ a : Fin x.numAgents, a.val ∈ A_sub → a.val ∉ S → a ∈ V₁ ∨ a ∈ V₂)
    (hsub₁ : ∀ a ∈ V₁, a.val ∈ A_sub ∧ a.val ∉ S)
    (hsub₂ : ∀ a ∈ V₂, a.val ∈ A_sub ∧ a.val ∉ S)
    (hbal₁ : 3 * V₁.card ≤ 2 * A_sub.length)
    (hbal₂ : 3 * V₂.card ≤ 2 * A_sub.length)
    (hnoedge : ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ x.graph.Adj u v) :
    (rawFindBalancedSplit x.numAgents x.adjBits A_sub S).isSome = true := by
  unfold rawFindBalancedSplit
  dsimp only
  set U := A_sub.filter fun a => !(S.any fun s => decide (s = a))
  set comps := rawComps x.numAgents x.adjBits U
  set szs := comps.map List.length
  set s := A_sub.length
  set C := comps.length
  set tbl := rawSubsetSumTable szs s
  set goodWs := (List.range (s + 1)).filter fun w =>
    decide (3 * w ≤ 2 * s) && decide (3 * (U.length - w) ≤ 2 * s) &&
      tbl.getD (C * (s + 1) + w) false
  have hmemU : ∀ a, a ∈ U ↔ a ∈ A_sub ∧ a ∉ S := by
    intro a
    simp only [U, List.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hs => h2 a hs rfl⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun s hs heq => h2 (heq ▸ hs)⟩⟩
  have hU_lt : ∀ u ∈ U, u < x.numAgents := fun u hu => hA u ((hmemU u).mp hu).1
  have hU_nod : U.Nodup := List.Nodup.filter _ hAnod
  have hreach_V1 : ∀ k u v (huU : u ∈ U) (hvU : v ∈ U),
      (⟨u, hU_lt u huU⟩ : Fin x.numAgents) ∈ V₁ →
      ReachInU x U k u v → (⟨v, hU_lt v hvU⟩ : Fin x.numAgents) ∈ V₁ := by
    intro k
    induction k with
    | zero => intro u v _ _ hu1 h; simp only [ReachInU] at h; subst h; exact hu1
    | succ k ih =>
      intro u v huU hvU hu1 h
      rcases h with h' | ⟨_, w, hwU, hrw, hwlt, hvlt, hadj⟩
      · exact ih u v huU hvU hu1 h'
      · have hw1 : (⟨w, hwlt⟩ : Fin x.numAgents) ∈ V₁ := ih u w huU hwU hu1 hrw
        rcases hpart ⟨v, hvlt⟩ ((hmemU v).mp hvU).1 ((hmemU v).mp hvU).2 with hv1 | hv2
        · exact hv1
        · exact absurd hadj (hnoedge ⟨w, hwlt⟩ hw1 ⟨v, hvlt⟩ hv2)
  have hszs_len : szs.length = C := List.length_map _
  have hlen_reps : comps.length = (rawCompReps x.numAgents x.adjBits U).length := List.length_map _
  let mask : Fin szs.length → Bool := fun i =>
    let hi_reps : i.val < (rawCompReps x.numAgents x.adjBits U).length := by
      have h1 : i.val < C := Nat.lt_of_lt_of_eq i.isLt hszs_len
      omega
    let r := (rawCompReps x.numAgents x.adjBits U)[i.val]'hi_reps
    decide ((⟨r, hU_lt r (List.mem_filter.mp (List.getElem_mem hi_reps)).1⟩ : Fin x.numAgents) ∈ V₁)
  have hV1_eq_sum : ∑ i : Fin szs.length, (if mask i then szs.getD i.val 0 else 0) = V₁.card := by
    obtain ⟨hc_nod, hc_part, _, _⟩ := rawComps_partition x U hU_lt hU_nod
    have hV1_bi : V₁.map ⟨Fin.val, Fin.val_injective⟩ =
        (Finset.univ.filter fun i : Fin szs.length => mask i = true).biUnion
          fun i => (comps[i.val]'(Nat.lt_of_lt_of_eq i.isLt hszs_len)).toFinset := by
      ext v
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨a, ha1, rfl⟩
        have haU : a.val ∈ U := (hmemU a.val).mpr (hsub₁ a ha1)
        obtain ⟨i, hvi, _⟩ := hc_part a.val haU
        let i' : Fin szs.length := ⟨i.val, hszs_len.symm ▸ i.isLt⟩
        refine ⟨i', ?_, hvi⟩
        have hi_lt : i.val < (rawCompReps x.numAgents x.adjBits U).length := hlen_reps ▸ i.isLt
        set r := (rawCompReps x.numAgents x.adjBits U)[i.val]'hi_lt
        have hrU : r ∈ U := (List.mem_filter.mp (List.getElem_mem hi_lt)).1
        have hrv : (rawReachFrom x.numAgents x.adjBits U r).getD a.val false = true := by
          simp only [rawComps, List.getElem_map, List.mem_filter] at hvi; exact hvi.2
        have hvr := (rawReachFrom_equiv x U hU_lt).2.1 r hrU a.val haU hrv
        rw [rawReachFrom, rawReachStep_iter_iff x U hU_lt a.val x.numAgents r (hU_lt r hrU)] at hvr
        have hr1 := hreach_V1 x.numAgents a.val r haU hrU ha1 hvr
        simp only [mask, decide_eq_true_eq]
        exact hr1
      · rintro ⟨i, hmi, hvi⟩
        have hiC : i.val < C := Nat.lt_of_lt_of_eq i.isLt hszs_len
        have hi_lt : i.val < (rawCompReps x.numAgents x.adjBits U).length := hlen_reps ▸ hiC
        set r := (rawCompReps x.numAgents x.adjBits U)[i.val]'hi_lt
        have hrU : r ∈ U := (List.mem_filter.mp (List.getElem_mem hi_lt)).1
        simp only [comps, rawComps, List.getElem_map, List.mem_filter] at hvi
        have hvU : v ∈ U := hvi.1
        have hrv := hvi.2
        rw [rawReachFrom, rawReachStep_iter_iff x U hU_lt r x.numAgents v (hU_lt v hvU)] at hrv
        simp only [mask, decide_eq_true_eq] at hmi
        have hv1 := hreach_V1 x.numAgents r v hrU hvU hmi hrv
        exact ⟨⟨v, hU_lt v hvU⟩, hv1, rfl⟩
    have hcard_map : (V₁.map ⟨Fin.val, Fin.val_injective⟩).card = V₁.card := Finset.card_map _
    rw [← hcard_map, hV1_bi, Finset.card_biUnion]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiC : i.val < C := Nat.lt_of_lt_of_eq i.isLt hszs_len
      rw [List.getD_eq_getElem szs 0 i.isLt]
      simp only [szs, List.getElem_map]
      exact (List.toFinset_card_of_nodup (hc_nod _ (List.getElem_mem hiC)).1).symm
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro v hvi hvj
      rw [List.mem_toFinset] at hvi hvj
      have hiC : i.val < C := Nat.lt_of_lt_of_eq i.isLt hszs_len
      have hjC : j.val < C := Nat.lt_of_lt_of_eq j.isLt hszs_len
      have hvU := (hc_nod _ (List.getElem_mem hiC)).2 v hvi
      obtain ⟨k, _, huniq⟩ := hc_part v hvU
      have hEq := (huniq ⟨i.val, hiC⟩ hvi).trans (huniq ⟨j.val, hjC⟩ hvj).symm
      exact hij (Fin.ext (show i.val = j.val from congrArg (Fin.val (n := C)) hEq))
  have hU_card : U.length = V₁.card + V₂.card := by
    rw [← List.toFinset_card_of_nodup hU_nod, ← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_bij (fun a ha => (⟨a, hU_lt a (List.mem_toFinset.mp ha)⟩ : Fin x.numAgents))
      ?_ (fun _ _ _ _ h => Fin.mk.inj h) ?_
    · intro a ha
      have ha' := (hmemU a).mp (List.mem_toFinset.mp ha)
      rw [Finset.mem_union]
      exact hpart ⟨a, hU_lt a (List.mem_toFinset.mp ha)⟩ ha'.1 ha'.2
    · intro a ha
      rw [Finset.mem_union] at ha
      have haU : a.val ∈ U := (hmemU a.val).mpr (ha.elim (hsub₁ a) (hsub₂ a))
      exact ⟨a.val, List.mem_toFinset.mpr haU, Fin.ext rfl⟩
  have hV1_le_s : V₁.card ≤ s := by omega
  have htbl_V1 : tbl.getD (C * (s + 1) + V₁.card) false = true := by
    have hsp := (rawSubsetSum_spec szs s szs.length le_rfl).2.2 szs.length le_rfl V₁.card hV1_le_s
    have ht1 : tbl.getD (szs.length * (s + 1) + V₁.card) false = true := hsp.mpr ⟨mask, hV1_eq_sum⟩
    rwa [hszs_len] at ht1
  have hmem_good : V₁.card ∈ goodWs := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hbal₁, decide_eq_true (by omega)⟩, htbl_V1⟩⟩
  have hne : goodWs ≠ [] := List.ne_nil_of_mem hmem_good
  simp [List.isEmpty_eq_false_iff.mpr hne]

/-! ## Polynomial-Time Computability of `rawFindBalancedSplit` -/

private theorem computableInPolyTime_rawReachFrom :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List ℕ) × ℕ => rawReachFrom p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) (encList encUnary)) encUnary)
      encBits := by
  let encG := encPair encUnary encBits
  let encGU := encPair encG (encList encUnary)
  let encP := encPair encGU encUnary
  have hp_gu := ComputableInPolyTime.fst encGU encUnary
  have hp_u := ComputableInPolyTime.snd encGU encUnary
  have hp_g := (ComputableInPolyTime.fst encG (encList encUnary)).comp hp_gu
  have hp_U := (ComputableInPolyTime.snd encG (encList encUnary)).comp hp_gu
  have hp_n := (ComputableInPolyTime.fst encUnary encBits).comp hp_g
  have hp_adj := (ComputableInPolyTime.snd encUnary encBits).comp hp_g
  have hp_nrng := ComputableInPolyTime.range.comp hp_n
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List ℕ) × ℕ =>
        (List.range p.1.1.1).map fun v => decide (v = p.2))
      encP encBits := by
    refine (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.mapWithInput hp_nrng ?_)
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.snd encP encUnary)
      (hp_u.comp (ComputableInPolyTime.fst encP encUnary))
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × List ℕ) × ℕ) × List Bool =>
        rawReachStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2)
      (encPair encP encBits) encBits := by
    let encQ := encPair encP encBits
    have hq_p := ComputableInPolyTime.fst encP encBits
    have hq_vis := ComputableInPolyTime.snd encP encBits
    unfold rawReachStep
    refine (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput (hp_nrng.comp hq_p) ?_)
    let encQV := encPair encQ encUnary
    have hw_q := ComputableInPolyTime.fst encQ encUnary
    have hw_v := ComputableInPolyTime.snd encQ encUnary
    have hw_p := hq_p.comp hw_q
    have hw_vis := hq_vis.comp hw_q
    have hw_U := hp_U.comp hw_p
    have hw_inU : ComputableInPolyTime
        (fun w : ((((ℕ × List Bool) × List ℕ) × ℕ) × List Bool) × ℕ =>
          w.1.1.1.2.any fun x => decide (x = w.2)) encQV encBool := by
      refine ComputableInPolyTime.anyWithInput hw_U ?_
      exact ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.snd encQV encUnary)
        (hw_v.comp (ComputableInPolyTime.fst encQV encUnary))
    have hw_nbr : ComputableInPolyTime
        (fun w : ((((ℕ × List Bool) × List ℕ) × ℕ) × List Bool) × ℕ =>
          w.1.1.1.2.any fun z =>
            w.1.2.getD z false && w.1.1.1.1.2.getD (z * w.1.1.1.1.1 + w.2) false)
        encQV encBool := by
      refine ComputableInPolyTime.anyWithInput hw_U ?_
      have hz_w := ComputableInPolyTime.fst encQV encUnary
      have hz_z := ComputableInPolyTime.snd encQV encUnary
      have hz_idx := ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp (hz_z.prod ((hp_n.comp hw_p).comp hz_w))).prod
          (hw_v.comp hz_w))
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput (hw_vis.comp hz_w) hz_z false)
        (ComputableInPolyTime.bitsGetDWithInput ((hp_adj.comp hw_p).comp hz_w) hz_idx false)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bitsGetDWithInput hw_vis hw_v false)
      (ComputableInPolyTime.bool_and' hw_inU hw_nbr)
  unfold rawReachFrom
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth hp_n hinit hstep
    (growth := fun p => p.1.1.1) ⟨?_, fun p _ => by
      simp only [encBits_apply, rawReachStep, List.length_map, List.length_range]; omega⟩
  refine PolyBounded.of_forall_le 1 1 fun p => ?_
  have hn_le : p.1.1.1 ≤
      (encPair (encPair (encPair encUnary encBits) (encList encUnary)) encUnary p).length := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  simp only [one_mul, pow_one]; omega

private theorem computableInPolyTime_rawComps :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List ℕ => rawComps p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) (encList encUnary))
      (encList (encList encUnary)) := by
  let encG := encPair encUnary encBits
  let encGU := encPair encG (encList encUnary)
  have hp_U := ComputableInPolyTime.snd encG (encList encUnary)
  have hreps : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List ℕ => rawCompReps p.1.1 p.1.2 p.2)
      encGU (encList encUnary) := by
    unfold rawCompReps
    refine ComputableInPolyTime.filterWithInput hp_U ?_
    let encQU := encPair encGU encUnary
    have hq_p := ComputableInPolyTime.fst encGU encUnary
    have hq_u := ComputableInPolyTime.snd encGU encUnary
    have hq_r := computableInPolyTime_rawReachFrom
    refine ComputableInPolyTime.allWithInput (hp_U.comp hq_p) ?_
    have hw_q := ComputableInPolyTime.fst encQU encUnary
    have hw_v := ComputableInPolyTime.snd encQU encUnary
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput (hq_r.comp hw_q) hw_v false))
      (ComputableInPolyTime.unary_le.comp ((hq_u.comp hw_q).prod hw_v))
  unfold rawComps
  refine ComputableInPolyTime.mapWithInput hreps ?_
  let encQR := encPair encGU encUnary
  have hq_p := ComputableInPolyTime.fst encGU encUnary
  have hq_r := computableInPolyTime_rawReachFrom
  refine ComputableInPolyTime.filterWithInput (hp_U.comp hq_p) ?_
  exact ComputableInPolyTime.bitsGetDWithInput
    (hq_r.comp (ComputableInPolyTime.fst encQR encUnary))
    (ComputableInPolyTime.snd encQR encUnary) false

private theorem computableInPolyTime_rawSubsetSumTable :
    ComputableInPolyTime (fun p : List ℕ × ℕ => rawSubsetSumTable p.1 p.2)
      (encPair (encList encUnary) encUnary) encBits := by
  let encP := encPair (encList encUnary) encUnary
  let encSt := encPair encUnary encBits
  have hp_szs := ComputableInPolyTime.fst (encList encUnary) encUnary
  have hp_W := ComputableInPolyTime.snd (encList encUnary) encUnary
  have hp_C := (ComputableInPolyTime.length_list encUnary).comp hp_szs
  have hp_C1 := ComputableInPolyTime.unary_add.comp (hp_C.prod (ComputableInPolyTime.const 1))
  have hp_W1 := ComputableInPolyTime.unary_add.comp (hp_W.prod (ComputableInPolyTime.const 1))
  have hp_tot := ComputableInPolyTime.unary_mul.comp (hp_C1.prod hp_W1)
  have hinit : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        (0, (List.range ((p.1.length + 1) * (p.2 + 1))).map fun idx => decide (idx = 0)))
      encP encSt := by
    have htbl : ComputableInPolyTime
        (fun p : List ℕ × ℕ =>
          (List.range ((p.1.length + 1) * (p.2 + 1))).map fun idx => decide (idx = 0))
        encP encBits := by
      refine (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hp_tot) ?_)
      exact ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.snd encP encUnary) (ComputableInPolyTime.const 0)
    exact (ComputableInPolyTime.const 0).prod htbl
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (ℕ × List Bool) => rawSubsetSumStep q.1.1 q.1.2 q.2)
      (encPair encP encSt) encSt := by
    let encQ := encPair encP encSt
    have hq_p := ComputableInPolyTime.fst encP encSt
    have hq_st := ComputableInPolyTime.snd encP encSt
    have hq_j := (ComputableInPolyTime.fst encUnary encBits).comp hq_st
    have hq_tbl := (ComputableInPolyTime.snd encUnary encBits).comp hq_st
    have hq_j1 := ComputableInPolyTime.unary_add.comp (hq_j.prod (ComputableInPolyTime.const 1))
    have hq_sz := ComputableInPolyTime.listGetDWithInput (hp_szs.comp hq_p) hq_j 0
    have hq_W1 := hp_W1.comp hq_p
    have htbl' : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × (ℕ × List Bool) => (rawSubsetSumStep q.1.1 q.1.2 q.2).2)
        encQ encBits := by
      unfold rawSubsetSumStep
      dsimp only
      refine (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.flatMapWithInput
          (ComputableInPolyTime.range.comp (hp_C1.comp hq_p)) ?_)
      let encQR := encPair encQ encUnary
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hq_W1.comp (ComputableInPolyTime.fst encQ encUnary))) ?_
      have hw_qr := ComputableInPolyTime.fst encQR encUnary
      have hw_w := ComputableInPolyTime.snd encQR encUnary
      have hw_q := (ComputableInPolyTime.fst encQ encUnary).comp hw_qr
      have hw_r := (ComputableInPolyTime.snd encQ encUnary).comp hw_qr
      have hw_W1 := hq_W1.comp hw_q
      have hw_j := hq_j.comp hw_q
      have hw_j1 := hq_j1.comp hw_q
      have hw_sz := hq_sz.comp hw_q
      have hw_tbl := hq_tbl.comp hw_q
      have hw_jbase := ComputableInPolyTime.unary_mul.comp (hw_j.prod hw_W1)
      have hw_rbase := ComputableInPolyTime.unary_mul.comp (hw_r.prod hw_W1)
      have hw_same := ComputableInPolyTime.bitsGetDWithInput hw_tbl
        (ComputableInPolyTime.unary_add.comp (hw_jbase.prod hw_w)) false
      have hw_take := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_le.comp (hw_sz.prod hw_w))
        (ComputableInPolyTime.bitsGetDWithInput hw_tbl
          (ComputableInPolyTime.unary_add.comp
            (hw_jbase.prod (ComputableInPolyTime.unary_sub' hw_w hw_sz))) false)
      have hw_old := ComputableInPolyTime.bitsGetDWithInput hw_tbl
        (ComputableInPolyTime.unary_add.comp (hw_rbase.prod hw_w)) false
      exact (ComputableInPolyTime.unary_beq hw_r hw_j1).ite
        (ComputableInPolyTime.bool_or' hw_same hw_take) hw_old
    exact hq_j1.prod htbl'
  have hiter := ComputableInPolyTime.iterateWithInput_of_bounded_growth hp_C hinit hstep
    (growth := fun p => 2 + (p.1.length + 1) * (p.2 + 1)) ⟨?_, fun p st => by
      have hlen : (rawSubsetSumStep p.1 p.2 st).2.length = (p.1.length + 1) * (p.2 + 1) := by
        simp [rawSubsetSumStep, List.length_flatMap]
      have h1 : (rawSubsetSumStep p.1 p.2 st).1 = st.1 + 1 := rfl
      change (encSt (rawSubsetSumStep p.1 p.2 st)).length ≤
        (encSt st).length + (2 + (p.1.length + 1) * (p.2 + 1))
      simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
        h1, hlen]
      omega⟩
  · exact (ComputableInPolyTime.snd encUnary encBits).comp hiter
  · refine PolyBounded.of_forall_le 4 2 fun p => ?_
    have hC_le : p.1.length ≤ (encPair (encList encUnary) encUnary p).length := by
      have h1 : p.1.length ≤ (encList encUnary p.1).length :=
        SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.1
      simp only [length_encPair]; omega
    have hW_le : p.2 ≤ (encPair (encList encUnary) encUnary p).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    nlinarith

private theorem computableInPolyTime_rawBacktrack :
    ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × List Bool) × ℕ => rawBacktrack p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) encBits) encUnary) encBits := by
  let encSW := encPair (encList encUnary) encUnary
  let encSWT := encPair encSW encBits
  let encP := encPair encSWT encUnary
  let encSt := encPair encUnary (encPair encUnary encBits)
  have hp_swt := ComputableInPolyTime.fst encSWT encUnary
  have hp_tw := ComputableInPolyTime.snd encSWT encUnary
  have hp_sw := (ComputableInPolyTime.fst encSW encBits).comp hp_swt
  have hp_tbl := (ComputableInPolyTime.snd encSW encBits).comp hp_swt
  have hp_szs := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp hp_sw
  have hp_W := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hp_sw
  have hp_C := (ComputableInPolyTime.length_list encUnary).comp hp_szs
  have hinit : ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × List Bool) × ℕ => (0, p.2, ([] : List Bool))) encP encSt :=
    (ComputableInPolyTime.const 0).prod (hp_tw.prod (ComputableInPolyTime.const ([] : List Bool)))
  have hstep : ComputableInPolyTime
      (fun q : (((List ℕ × ℕ) × List Bool) × ℕ) × (ℕ × ℕ × List Bool) =>
        rawBacktrackStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2)
      (encPair encP encSt) encSt := by
    let encQ := encPair encP encSt
    have hq_p := ComputableInPolyTime.fst encP encSt
    have hq_st := ComputableInPolyTime.snd encP encSt
    have hq_step := (ComputableInPolyTime.fst encUnary _).comp hq_st
    have hq_remW := ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.snd encUnary _)).comp hq_st
    have hq_ch := ((ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.snd encUnary _)).comp hq_st
    have hq_j := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' (hp_C.comp hq_p) (ComputableInPolyTime.const 1)) hq_step
    have hq_sz := ComputableInPolyTime.listGetDWithInput (hp_szs.comp hq_p) hq_j 0
    have hq_W1 := ComputableInPolyTime.unary_add.comp
      ((hp_W.comp hq_p).prod (ComputableInPolyTime.const 1))
    have hq_sub := ComputableInPolyTime.unary_sub' hq_remW hq_sz
    have hq_idx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hq_j.prod hq_W1)).prod hq_sub)
    have hq_cond := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le.comp (hq_sz.prod hq_remW))
      (ComputableInPolyTime.bitsGetDWithInput (hp_tbl.comp hq_p) hq_idx false)
    have hq_s1 := ComputableInPolyTime.unary_add.comp (hq_step.prod (ComputableInPolyTime.const 1))
    have hq_chT : ComputableInPolyTime
        (fun q : (((List ℕ × ℕ) × List Bool) × ℕ) × (ℕ × ℕ × List Bool) => true :: q.2.2.2)
        encQ encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.cons' (ComputableInPolyTime.const true)
          ((bits_encList_polyTime encBool).1.comp hq_ch))
    have hq_chF : ComputableInPolyTime
        (fun q : (((List ℕ × ℕ) × List Bool) × ℕ) × (ℕ × ℕ × List Bool) => false :: q.2.2.2)
        encQ encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.cons' (ComputableInPolyTime.const false)
          ((bits_encList_polyTime encBool).1.comp hq_ch))
    unfold rawBacktrackStep
    exact hq_cond.ite
      (hq_s1.prod (hq_sub.prod hq_chT))
      (hq_s1.prod (hq_remW.prod hq_chF))
  have hgrowth : ∀ (p : ((List ℕ × ℕ) × List Bool) × ℕ) (st : ℕ × ℕ × List Bool),
      (encSt (rawBacktrackStep p.1.1.1 p.1.1.2 p.1.2 st)).length ≤ (encSt st).length + 4 := by
    intro p st
    unfold rawBacktrackStep
    dsimp only
    split_ifs <;> simp only [encSt, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply, List.length_cons] <;> omega
  have hiter := ComputableInPolyTime.iterateWithInput_of_bounded_growth hp_C hinit hstep
    (growth := fun _ => 4) ⟨.const 4, hgrowth⟩
  exact ((ComputableInPolyTime.snd encUnary encBits).comp
    (ComputableInPolyTime.snd encUnary _)).comp hiter

/-- `rawFindBalancedSplit` is computable in polynomial time. -/
theorem computableInPolyTime_rawFindBalancedSplit :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List ℕ) × List ℕ =>
        rawFindBalancedSplit p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) (encList encUnary)) (encList encUnary))
      (encOption (encPair (encList encUnary) (encList encUnary))) := by
  let encG := encPair encUnary encBits
  let encGA := encPair encG (encList encUnary)
  let encP := encPair encGA (encList encUnary)
  have hp_ga := ComputableInPolyTime.fst encGA (encList encUnary)
  have hp_S := ComputableInPolyTime.snd encGA (encList encUnary)
  have hp_g := (ComputableInPolyTime.fst encG (encList encUnary)).comp hp_ga
  have hp_A := (ComputableInPolyTime.snd encG (encList encUnary)).comp hp_ga
  have hp_U : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List ℕ) × List ℕ =>
        p.1.2.filter fun a => !(p.2.any fun s => decide (s = a)))
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hp_A ?_
    let encPA := encPair encP encUnary
    refine ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWithInput (hp_S.comp (ComputableInPolyTime.fst encP encUnary)) ?_)
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.snd encPA encUnary)
      ((ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst encPA encUnary))
  have hp_comps := computableInPolyTime_rawComps.comp (hp_g.prod hp_U)
  have hp_szs : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List ℕ) × List ℕ =>
        (rawComps p.1.1.1 p.1.1.2 (p.1.2.filter fun a => !(p.2.any fun s => decide (s = a)))).map
          List.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hp_comps
      ((ComputableInPolyTime.length_list encUnary).comp
        (ComputableInPolyTime.snd encP (encList encUnary)))
  have hp_s := (ComputableInPolyTime.length_list encUnary).comp hp_A
  have hp_2s := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hp_s)
  have hp_s1 := ComputableInPolyTime.unary_add.comp (hp_s.prod (ComputableInPolyTime.const 1))
  have hp_C := (ComputableInPolyTime.length_list (encList encUnary)).comp hp_comps
  have hp_Ulen := (ComputableInPolyTime.length_list encUnary).comp hp_U
  have hp_tbl := computableInPolyTime_rawSubsetSumTable.comp (hp_szs.prod hp_s)
  have hp_goodWs : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List ℕ) × List ℕ =>
        let U := p.1.2.filter fun a => !(p.2.any fun s => decide (s = a))
        let comps := rawComps p.1.1.1 p.1.1.2 U
        let s := p.1.2.length
        let tbl := rawSubsetSumTable (comps.map List.length) s
        (List.range (s + 1)).filter fun w =>
          decide (3 * w ≤ 2 * s) && decide (3 * (U.length - w) ≤ 2 * s) &&
            tbl.getD (comps.length * (s + 1) + w) false)
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hp_s1) ?_
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_w := ComputableInPolyTime.snd encP encUnary
    have h1 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hq_w)).prod
        (hp_2s.comp hq_p))
    have h2 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 3).prod
          (ComputableInPolyTime.unary_sub' (hp_Ulen.comp hq_p) hq_w))).prod (hp_2s.comp hq_p))
    have hidx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((hp_C.comp hq_p).prod (hp_s1.comp hq_p))).prod hq_w)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2)
      (ComputableInPolyTime.bitsGetDWithInput (hp_tbl.comp hq_p) hidx false)
  have hp_em := (ComputableInPolyTime.listIsEmpty' encUnary).comp hp_goodWs
  have hp_tw := ComputableInPolyTime.listGetDWithInput hp_goodWs (ComputableInPolyTime.const 0) 0
  have hp_ch := computableInPolyTime_rawBacktrack.comp
    (((hp_szs.prod hp_s).prod hp_tbl).prod hp_tw)
  have hp_Crng := ComputableInPolyTime.range.comp hp_C
  have hp_A1 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List ℕ) × List ℕ =>
        let U := p.1.2.filter fun a => !(p.2.any fun s => decide (s = a))
        let comps := rawComps p.1.1.1 p.1.1.2 U
        let s := p.1.2.length
        let tbl := rawSubsetSumTable (comps.map List.length) s
        let goodWs := (List.range (s + 1)).filter fun w =>
          decide (3 * w ≤ 2 * s) && decide (3 * (U.length - w) ≤ 2 * s) &&
            tbl.getD (comps.length * (s + 1) + w) false
        let chosen := rawBacktrack (comps.map List.length) s tbl (goodWs.getD 0 0)
        (List.range comps.length).flatMap fun i =>
          if chosen.getD i false then comps.getD i [] else [])
      encP (encList encUnary) := by
    refine ComputableInPolyTime.flatMapWithInput hp_Crng ?_
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_i := ComputableInPolyTime.snd encP encUnary
    exact (ComputableInPolyTime.bitsGetDWithInput (hp_ch.comp hq_p) hq_i false).ite
      (ComputableInPolyTime.listGetDWithInput (hp_comps.comp hq_p) hq_i [])
      (ComputableInPolyTime.const ([] : List ℕ))
  have hp_A2 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List ℕ) × List ℕ =>
        let U := p.1.2.filter fun a => !(p.2.any fun s => decide (s = a))
        let comps := rawComps p.1.1.1 p.1.1.2 U
        let s := p.1.2.length
        let tbl := rawSubsetSumTable (comps.map List.length) s
        let goodWs := (List.range (s + 1)).filter fun w =>
          decide (3 * w ≤ 2 * s) && decide (3 * (U.length - w) ≤ 2 * s) &&
            tbl.getD (comps.length * (s + 1) + w) false
        let chosen := rawBacktrack (comps.map List.length) s tbl (goodWs.getD 0 0)
        (List.range comps.length).flatMap fun i =>
          if !chosen.getD i false then comps.getD i [] else [])
      encP (encList encUnary) := by
    refine ComputableInPolyTime.flatMapWithInput hp_Crng ?_
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_i := ComputableInPolyTime.snd encP encUnary
    exact (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput (hp_ch.comp hq_p) hq_i false)).ite
      (ComputableInPolyTime.listGetDWithInput (hp_comps.comp hq_p) hq_i [])
      (ComputableInPolyTime.const ([] : List ℕ))
  unfold rawFindBalancedSplit
  exact hp_em.ite (ComputableInPolyTime.const none)
    ((ComputableInPolyTime.optionSome (encPair (encList encUnary) (encList encUnary))).comp
      (hp_A1.prod hp_A2))

end Papers.arxiv_2505_00296
