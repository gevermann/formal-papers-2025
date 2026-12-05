module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.SubfunctionStructure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Subfunction Structure of oaBPs for `gammaPrime`: Lemma 14 (Clauses 2–4)

This module formalizes Lemma 14 of `lipics-itcs-2025-54` on once-appearance branching programs
(`IsOnceAppearance`) computing the conditioned subfunctions (2)–(4) of `gammaPrime n`:

* **Lemma 14(2)** (`lemma14_clause2_counterexample`, `lemma14_clause2_repaired`,
  `lemma14_restrictX_true`): exhibits a concrete `n = 2` oaBP computing `z_0 ∨ z_1` whose
  reachable `y_0`-node computes constant `true` (refuting the literal statement for arbitrary
  reachable nodes), and proves the sharp repaired characterization needed downstream: every
  reachable node in `restrictBP B (fixX n true)` computes either constant `true` or
  `⋁_{j ∈ remZ v} z_j`, every `z = 0^n`-reachable node (including every `z`-node) computes
  `⋁_{j ∈ remZ v} z_j`, and every `z_i` precedes `remZ`-membership monotonically.
* **Lemma 14(3)** (`lemma14_clause3`, `lemma14_restrictZ_true`): any oaBP computing
  `⋁ i, (x_i ∨ y_i)` over `{x_i, y_i}` visits all `2n` variables in strictly decreasing
  topological index order along its `0`-path, with all `1`-edges evaluating to `.sink true`.
* **Lemma 14(4)** (`lemma14_clause4`): under `z = 0^n`, no `true`-evaluating node is reachable.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits

public section

/-! ### Lemma 14(2): Counterexample and Sharp Repair -/

section Lemma14Clause2

/-- Minimal concrete `n = 2` oaBP computing `⋁ i : Fin 2, z_i` whose `y_0`-node (`node 3`) is
reachable from `start` yet computes constant `true` (refuting the literal claim in Lemma 14(2)
that every reachable node computes `⋁_{i ∈ S(v)} z_i`). -/
@[expose] def lemma14CexBP : BranchingProgram (Fin (3 * 2)) Bool :=
  let n0 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 1 := .node .empty (.sink false)
  let n1 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 2 := .node n0 (.sink true)
  let n2 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 3 :=
    .node n1 (.branch (yIdx 1) fun _ => ⟨1, by decide⟩)
  let n3 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 4 :=
    .node n2 (.branch (yIdx 0) fun _ => ⟨2, by decide⟩)
  let n4 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 5 :=
    .node n3 (.branch (zIdx 1) fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
  let n5 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 6 :=
    .node n4 (.branch (zIdx 0) fun b => if b then ⟨3, by decide⟩ else ⟨4, by decide⟩)
  { nodes := n5, start := ⟨5, by decide⟩ }

/-- Explicit counterexample witnessing that the literal universal claim in Lemma 14(2) fails even
for a 4-node oaBP computing `z_0 ∨ z_1`: node `3` (querying `y_0`) is reachable from `start`, yet
evaluates to `true` on all inputs and hence does not equal `⋁_{i ∈ S} z_i` for any `S`. -/
theorem lemma14_clause2_counterexample :
    IsOnceAppearance lemma14CexBP ∧
      (∀ u i, QueriesAt lemma14CexBP.nodes u i → ∃ j : Fin 2, i = yIdx j ∨ i = zIdx j) ∧
      (∀ w : BitString (3 * 2),
        lemma14CexBP.eval w = decide (∃ j : Fin 2, w (zIdx j) = true)) ∧
      ∃ v : Fin lemma14CexBP.size,
        Reachable lemma14CexBP.nodes lemma14CexBP.start v ∧
        QueriesAt lemma14CexBP.nodes v (yIdx 0) ∧
        (∀ w, lemma14CexBP.nodes.eval w v = true) ∧
        ¬ ∃ S : Finset (Fin 2), ∀ w : BitString (3 * 2),
          lemma14CexBP.nodes.eval w v = decide (∃ j ∈ S, w (zIdx j) = true) := by
  let n0 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 1 := .node .empty (.sink false)
  let n1 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 2 := .node n0 (.sink true)
  let n2 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 3 :=
    .node n1 (.branch (yIdx 1) fun _ => ⟨1, by decide⟩)
  let n3 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 4 :=
    .node n2 (.branch (yIdx 0) fun _ => ⟨2, by decide⟩)
  let n4 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 5 :=
    .node n3 (.branch (zIdx 1) fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
  let n5 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 6 :=
    .node n4 (.branch (zIdx 0) fun b => if b then ⟨3, by decide⟩ else ⟨4, by decide⟩)
  have hnodes : lemma14CexBP.nodes = n5 := rfl
  have hnode3_eval : ∀ w : BitString (3 * 2), lemma14CexBP.nodes.eval w ⟨3, by decide⟩ = true := by
    intro w
    change n5.eval w ⟨3, by decide⟩ = true
    change n4.eval w ⟨3, by decide⟩ = true
    change n3.eval w (Fin.last 3) = true
    rw [show n3 = .node n2 (.branch (yIdx 0) fun _ => ⟨2, by decide⟩) from rfl,
      BranchingProgram.Nodes.eval_node_last_branch]
    change n2.eval w (Fin.last 2) = true
    rw [show n2 = .node n1 (.branch (yIdx 1) fun _ => ⟨1, by decide⟩) from rfl,
      BranchingProgram.Nodes.eval_node_last_branch]
    change n1.eval w (Fin.last 1) = true
    exact BranchingProgram.Nodes.eval_node_last_sink n0 true w
  have hwhich : ∀ (u : Fin lemma14CexBP.size) (i : Fin (3 * 2)),
      QueriesAt lemma14CexBP.nodes u i →
      (u = ⟨2, by decide⟩ ∧ i = yIdx 1) ∨
      (u = ⟨3, by decide⟩ ∧ i = yIdx 0) ∨
      (u = ⟨4, by decide⟩ ∧ i = zIdx 1) ∨
      (u = ⟨5, by decide⟩ ∧ i = zIdx 0) := by
    intro u i ⟨next, hqu⟩
    fin_cases u
    · change nodesStepLt n5 ⟨0, by decide⟩ = _ at hqu
      rw [show nodesStepLt n5 ⟨0, by decide⟩ = .sink false from rfl] at hqu; cases hqu
    · change nodesStepLt n5 ⟨1, by decide⟩ = _ at hqu
      rw [show nodesStepLt n5 ⟨1, by decide⟩ = .sink true from rfl] at hqu; cases hqu
    · change nodesStepLt n5 ⟨2, by decide⟩ = _ at hqu
      rw [show nodesStepLt n5 ⟨2, by decide⟩ = .branch (yIdx 1) _ from rfl] at hqu
      cases hqu; exact .inl ⟨rfl, rfl⟩
    · change nodesStepLt n5 ⟨3, by decide⟩ = _ at hqu
      rw [show nodesStepLt n5 ⟨3, by decide⟩ = .branch (yIdx 0) _ from rfl] at hqu
      cases hqu; exact .inr (.inl ⟨rfl, rfl⟩)
    · change nodesStepLt n5 ⟨4, by decide⟩ = _ at hqu
      rw [show nodesStepLt n5 ⟨4, by decide⟩ = .branch (zIdx 1) _ from rfl] at hqu
      cases hqu; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · change nodesStepLt n5 ⟨5, by decide⟩ = _ at hqu
      rw [show nodesStepLt n5 ⟨5, by decide⟩ = .branch (zIdx 0) _ from rfl] at hqu
      cases hqu; exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  refine ⟨?_, ?_, ?_, ⟨3, by decide⟩, ?_, ?_, hnode3_eval, ?_⟩
  · intro u v i hqu hqv
    rcases hwhich u i hqu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hwhich v _ hqv with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
      first | rfl | exact absurd hi (by decide)
  · intro u i hqu
    rcases hwhich u i hqu with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨1, .inl rfl⟩
    · exact ⟨0, .inl rfl⟩
    · exact ⟨1, .inr rfl⟩
    · exact ⟨0, .inr rfl⟩
  · intro w
    change n5.eval w (Fin.last 5) = _
    rw [show n5 = .node n4 (.branch (zIdx 0) fun b => if b then ⟨3, by decide⟩ else ⟨4, by decide⟩)
      from rfl, BranchingProgram.Nodes.eval_node_last_branch]
    cases h0 : w (zIdx 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change n4.eval w (Fin.last 4) = _
      rw [show n4 =
          .node n3 (.branch (zIdx 1) fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
        from rfl, BranchingProgram.Nodes.eval_node_last_branch]
      cases h1 : w (zIdx 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hbot : n3.eval w ⟨0, by decide⟩ = false := rfl
        rw [hbot]
        refine Eq.symm (decide_eq_false ?_)
        rintro ⟨j, hj⟩
        fin_cases j <;> simp_all
      · simp only [↓reduceIte]
        have htop : n3.eval w ⟨1, by decide⟩ = true := rfl
        rw [htop]
        exact Eq.symm (decide_eq_true ⟨1, h1⟩)
    · simp only [↓reduceIte]
      have h3e : n4.eval w ⟨3, by decide⟩ = true := hnode3_eval w
      rw [h3e]
      exact Eq.symm (decide_eq_true ⟨0, h0⟩)
  · have hstep : nodesStepLt lemma14CexBP.nodes ⟨5, by decide⟩ =
        .branch (zIdx 0) (fun b => if b then ⟨3, by decide⟩ else ⟨4, by decide⟩) := rfl
    have hr := Reachable.step true (Reachable.refl (P := lemma14CexBP.nodes) (s := ⟨5, by decide⟩))
      hstep
    simpa [lemma14CexBP] using hr
  · exact ⟨_, show nodesStepLt lemma14CexBP.nodes ⟨3, by decide⟩ =
      .branch (yIdx 0) fun _ => ⟨2, by decide⟩ from rfl⟩
  · rintro ⟨S, hS⟩
    have h := hS zerosVec
    rw [hnode3_eval zerosVec] at h
    have hf : decide (∃ j ∈ S, zerosVec (zIdx j) = true) = false :=
      decide_eq_false (by intro ⟨j, _, hj⟩; simp at hj)
    rw [hf] at h
    cases h

/-- Remaining `z`-indices reachable from node `v` in `P`. -/
@[expose] noncomputable def remZ {n : ℕ} (P : BranchingProgram (Fin (3 * n)) Bool)
    (v : Fin P.size) : Finset (Fin n) :=
  Finset.univ.filter fun j => zIdx j ∈ SubVars P.nodes v

theorem mem_remZ {n : ℕ} {P : BranchingProgram (Fin (3 * n)) Bool} {v : Fin P.size} {j : Fin n} :
    j ∈ remZ P v ↔ zIdx j ∈ SubVars P.nodes v := by
  simp [remZ]

/-- **Repaired Lemma 14(2)**: in an oaBP over `{y_j, z_j}` computing `⋁_{j : Fin n} z_j` (such as
`restrictBP B (fixX n true)`):
1. Every reachable node `v` computes either constant `true` or `⋁_{j ∈ remZ P v} z_j`.
2. Every node `v` reachable along an assignment with `z = 0^n` computes `⋁_{j ∈ remZ P v} z_j`.
3. Every `z`-query node `u` is reachable from `start` and computes `⋁_{j ∈ remZ P u} z_j`.
4. If `QueriesAt P.nodes uz (zIdx i)` and `v.1 < uz.1`, then `i ∉ remZ P v`. -/
theorem lemma14_clause2_repaired {n : ℕ} (P : BranchingProgram (Fin (3 * n)) Bool)
    (hoa : IsOnceAppearance P)
    (hvars : ∀ u i, QueriesAt P.nodes u i → ∃ j : Fin n, i = yIdx j ∨ i = zIdx j)
    (heval : ∀ w : BitString (3 * n), P.eval w = decide (∃ j : Fin n, w (zIdx j) = true)) :
    (∀ v : Fin P.size, Reachable P.nodes P.start v →
      (∀ w, P.nodes.eval w v = true) ∨
      (∀ w, P.nodes.eval w v = decide (∃ j ∈ remZ P v, w (zIdx j) = true))) ∧
    (∀ v : Fin P.size, (∃ w0, (∀ j : Fin n, w0 (zIdx j) = false) ∧
        ReachesOn P.nodes w0 P.start v) →
      ∀ w, P.nodes.eval w v = decide (∃ j ∈ remZ P v, w (zIdx j) = true)) ∧
    (∀ i : Fin n, ∃ uz : Fin P.size, QueriesAt P.nodes uz (zIdx i) ∧
      Reachable P.nodes P.start uz ∧
      (∀ w, P.nodes.eval w uz = decide (∃ j ∈ remZ P uz, w (zIdx j) = true))) ∧
    (∀ uz : Fin P.size, ∀ i : Fin n, QueriesAt P.nodes uz (zIdx i) →
      ∀ v : Fin P.size, v.1 < uz.1 → i ∉ remZ P v) := by
  have _ := hvars
  have hz_ess : ∀ i : Fin n, EssentialAt P.eval (zIdx i) := by
    intro i
    refine ⟨zerosVec, packXYZ' zerosVec zerosVec (unitVec i), ?_, ?_⟩
    · intro k hk
      rcases eq_xIdx_or_yIdx_or_zIdx k with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp
      · simp
      · have hne : j ≠ i := fun h => hk (by subst h; rfl)
        simp [hne]
    · rw [heval, heval]
      have h0 : decide (∃ j : Fin n, (zerosVec : BitString (3 * n)) (zIdx j) = true) = false := by
        simp
      have h1 : decide (∃ j : Fin n,
          packXYZ' (zerosVec : BitString n) zerosVec (unitVec i) (zIdx j) = true) = true :=
        decide_eq_true ⟨i, by simp⟩
      rw [h0, h1]; decide
  have hsplice_zero : ∀ v w0, (∀ j : Fin n, zIdx j ∉ SubVars P.nodes v → w0 (zIdx j) = false) →
      ReachesOn P.nodes w0 P.start v →
      ∀ w, P.nodes.eval w v = decide (∃ j ∈ remZ P v, w (zIdx j) = true) := by
    intro v w0 hz0 hr w
    let x' : BitString (3 * n) := fun k => if k ∈ SubVars P.nodes v then w k else w0 k
    have hsp := reachesOn_splice P hoa (x := w) hr
    have hsp2 : P.nodes.eval x' P.start = P.nodes.eval w v := hsp.2
    have hP : P.eval x' = decide (∃ j : Fin n, x' (zIdx j) = true) := heval x'
    change P.nodes.eval x' P.start = _ at hP
    rw [hP] at hsp2
    rw [← hsp2]
    congr 1
    apply propext
    constructor
    · rintro ⟨j, hj⟩
      by_cases hmem : zIdx j ∈ SubVars P.nodes v
      · refine ⟨j, mem_remZ.mpr hmem, ?_⟩
        simpa [x', hmem] using hj
      · exfalso
        have hf : w0 (zIdx j) = false := hz0 j hmem
        simp [x', hmem, hf] at hj
    · rintro ⟨j, hj, hjw⟩
      have hmem : zIdx j ∈ SubVars P.nodes v := mem_remZ.mp hj
      exact ⟨j, by simpa [x', hmem] using hjw⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hrv
    obtain ⟨w0, hr⟩ := exists_reachesOn_of_reachable P hoa hrv
    by_cases hex : ∃ j : Fin n, zIdx j ∉ SubVars P.nodes v ∧ w0 (zIdx j) = true
    · left
      intro w
      obtain ⟨j, hjnot, hjt⟩ := hex
      let x' : BitString (3 * n) := fun k => if k ∈ SubVars P.nodes v then w k else w0 k
      have hsp := reachesOn_splice P hoa (x := w) hr
      have hP : P.eval x' = decide (∃ r : Fin n, x' (zIdx r) = true) := heval x'
      change P.nodes.eval x' P.start = _ at hP
      rw [← hsp.2, hP]
      exact decide_eq_true ⟨j, by simp [x', hjnot, hjt]⟩
    · right
      push Not at hex
      exact hsplice_zero v w0 (fun j hj => Bool.eq_false_iff.mpr (hex j hj)) hr
  · intro v ⟨w0, hz0, hr⟩
    exact hsplice_zero v w0 (fun j _ => hz0 j) hr
  · intro i
    obtain ⟨uz, huzr, huzq⟩ := mem_subVars.mp (mem_subVars_of_essentialAt (hz_ess i))
    refine ⟨uz, huzq, huzr, ?_⟩
    have hnonconst := (essentialAt_reaches_and_nonconst P hoa huzq (hz_ess i)).2
    obtain ⟨w0, hr⟩ := exists_reachesOn_of_reachable P hoa huzr
    by_cases hex : ∃ j : Fin n, zIdx j ∉ SubVars P.nodes uz ∧ w0 (zIdx j) = true
    · exfalso
      apply hnonconst
      refine ⟨true, fun w => ?_⟩
      obtain ⟨j, hjnot, hjt⟩ := hex
      let x' : BitString (3 * n) := fun k => if k ∈ SubVars P.nodes uz then w k else w0 k
      have hsp := reachesOn_splice P hoa (x := w) hr
      have hP : P.eval x' = decide (∃ r : Fin n, x' (zIdx r) = true) := heval x'
      change P.nodes.eval x' P.start = _ at hP
      rw [← hsp.2, hP]
      exact decide_eq_true ⟨j, by simp [x', hjnot, hjt]⟩
    · push Not at hex
      exact hsplice_zero uz w0 (fun j hj => Bool.eq_false_iff.mpr (hex j hj)) hr
  · intro uz i hqu v hvlt hrem
    obtain ⟨u, hur, hqu'⟩ := mem_subVars.mp (mem_remZ.mp hrem)
    have : u = uz := hoa u uz (zIdx i) hqu' hqu
    have hle := reachable_le hur
    omega

theorem lemma14_restrictX_true {n : ℕ} {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    let B1 := restrictBP B (fixX n true)
    (∀ v : Fin B1.size, Reachable B1.nodes B1.start v →
      (∀ w, B1.nodes.eval w v = true) ∨
      (∀ w, B1.nodes.eval w v = decide (∃ j ∈ remZ B1 v, w (zIdx j) = true))) ∧
    (∀ v : Fin B1.size, (∃ w0, (∀ j : Fin n, w0 (zIdx j) = false) ∧
        ReachesOn B1.nodes w0 B1.start v) →
      ∀ w, B1.nodes.eval w v = decide (∃ j ∈ remZ B1 v, w (zIdx j) = true)) ∧
    (∀ i : Fin n, ∃ uz : Fin B1.size, QueriesAt B1.nodes uz (zIdx i) ∧
      Reachable B1.nodes B1.start uz ∧
      (∀ w, B1.nodes.eval w uz = decide (∃ j ∈ remZ B1 uz, w (zIdx j) = true))) ∧
    (∀ uz : Fin B1.size, ∀ i : Fin n, QueriesAt B1.nodes uz (zIdx i) →
      ∀ v : Fin B1.size, v.1 < uz.1 → i ∉ remZ B1 v) := by
  intro B1
  refine lemma14_clause2_repaired B1 (isOnceAppearance_restrictBP B (fixX n true) hoa) ?_ ?_
  · intro u var hqu
    have hfix := (queriesAt_restrictNodes (fixX n true) B.nodes u var hqu).2
    rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp at hfix
    · exact ⟨j, .inl rfl⟩
    · exact ⟨j, .inr rfl⟩
  · intro w
    rw [eval_restrictX B true w]
    have h2 : gammaPrime n (packXYZ' (fun _ => true) (unpackY' w) (unpackZ' w)) =
        some (decide (∃ j : Fin n, w (zIdx j) = true)) := by
      have hg := gammaPrime_clause2 (unpackY' w) (unpackZ' w)
      have h1 : (fun _ : Fin n => true) = onesVec := rfl
      rw [h1, hg]
      exact congrArg some (decide_eq_decide.mpr Iff.rfl)
    exact hf _ _ h2

end Lemma14Clause2

/-! ### Lemma 14(3) and Lemma 14(4) -/

section Lemma14Clauses3And4

/-- **Lemma 14(3)**: In an oaBP `P` over `{x_i, y_i}` computing `⋁_{i : Fin n} (x_i ∨ y_i)`,
the all-zeros path visits all `2n` query nodes in descending topological index order, every
`1`-edge computes constant `true` (so is `.sink true`), and every `0`-edge goes directly to the
next query node (or computes constant `false` at the last query node). -/
theorem lemma14_clause3 {n : ℕ} (P : BranchingProgram (Fin (3 * n)) Bool)
    (hoa : IsOnceAppearance P)
    (hvars : ∀ u var, QueriesAt P.nodes u var → ∃ j : Fin n, var = xIdx j ∨ var = yIdx j)
    (heval : ∀ w : BitString (3 * n),
      P.eval w = decide (∃ j : Fin n, w (xIdx j) = true ∨ w (yIdx j) = true)) :
    let zeros : BitString (3 * n) := fun _ => false
    (∀ u : Fin P.size, (∃ var, QueriesAt P.nodes u var) → ReachesOn P.nodes zeros P.start u) ∧
    (∀ var, (∃ j : Fin n, var = xIdx j ∨ var = yIdx j) →
      ∃ u : Fin P.size, QueriesAt P.nodes u var ∧ ReachesOn P.nodes zeros P.start u) ∧
    (∀ (u : Fin P.size) (var : Fin (3 * n)) (next : Bool → Fin u.1),
      nodesStepLt P.nodes u = .branch var next →
      nodesStepLt P.nodes ((next true).castLE (Nat.le_of_lt u.isLt)) = .sink true) ∧
    (∀ (u v : Fin P.size) (var : Fin (3 * n)) (next : Bool → Fin u.1),
      nodesStepLt P.nodes u = .branch var next →
      (∃ var', QueriesAt P.nodes v var') →
      v.1 < u.1 →
      (∀ w : Fin P.size, (∃ var'', QueriesAt P.nodes w var'') → w.1 < u.1 → w.1 ≤ v.1) →
      (next false).castLE (Nat.le_of_lt u.isLt) = v) ∧
    (∀ (u : Fin P.size) (var : Fin (3 * n)) (next : Bool → Fin u.1),
      nodesStepLt P.nodes u = .branch var next →
      (∀ w : Fin P.size, (∃ var', QueriesAt P.nodes w var') → u.1 ≤ w.1) →
      nodesStepLt P.nodes ((next false).castLE (Nat.le_of_lt u.isLt)) = .sink false) := by
  intro zeros
  have hxy_ess : ∀ var : Fin (3 * n),
      (∃ j : Fin n, var = xIdx j ∨ var = yIdx j) → EssentialAt P.eval var := by
    intro var ⟨j, hvar⟩
    refine ⟨zeros, Function.update zeros var true,
      fun k hk => (Function.update_of_ne hk (v := true) zeros).symm, ?_⟩
    rw [heval, heval]
    have h0 : decide (∃ r : Fin n, zeros (xIdx r) = true ∨ zeros (yIdx r) = true) = false := by
      simp [zeros]
    have h1 : decide (∃ r : Fin n, Function.update zeros var true (xIdx r) = true ∨
        Function.update zeros var true (yIdx r) = true) = true :=
      decide_eq_true ⟨j, by rcases hvar with rfl | rfl <;> simp⟩
    rw [h0, h1]; decide
  have hnode_ess : ∀ u : Fin P.size, ∀ var : Fin (3 * n),
      QueriesAt P.nodes u var → EssentialAt P.eval var :=
    fun u var hqu => hxy_ess var (hvars u var hqu)
  have hzero_visit : ∀ (u : Fin P.size) (var : Fin (3 * n)),
      QueriesAt P.nodes u var → ReachesOn P.nodes zeros P.start u := by
    intro u var hqu
    by_contra hno
    let x1 := Function.update zeros var true
    have hsame : P.eval x1 = P.eval zeros := by
      suffices hs : ∀ (s : Fin P.size), ¬ ReachesOn P.nodes zeros s u →
          P.nodes.eval x1 s = P.nodes.eval zeros s from hs P.start hno
      intro s hs_no
      induction hk : s.1 using Nat.strong_induction_on generalizing s with
      | ind k ih =>
        subst hk
        rw [eval_eq_nodesStepLt P.nodes x1 s, eval_eq_nodesStepLt P.nodes zeros s]
        cases hst : nodesStepLt P.nodes s with
        | sink _ => rfl
        | branch j next =>
          have hsne : s ≠ u := fun h => by subst h; exact hs_no (ReachesOn.refl s)
          have hjne : j ≠ var := fun h => by subst h; exact hsne (hoa s u j ⟨next, hst⟩ hqu)
          have hxj : x1 j = zeros j := Function.update_of_ne hjne (v := true) zeros
          have hno' :
              ¬ ReachesOn P.nodes zeros ((next (zeros j)).castLE (Nat.le_of_lt s.isLt)) u :=
            fun hr => hs_no (ReachesOn.step hst hr)
          simp only [hxj]
          exact ih _ (next (zeros j)).isLt _ hno' rfl
    obtain ⟨j, hj⟩ := hvars u var hqu
    have h1 : P.eval x1 = true := by
      rw [heval]
      exact decide_eq_true ⟨j, by rcases hj with rfl | rfl <;> simp [x1]⟩
    have h0 : P.eval zeros = false := by
      rw [heval]
      simp [zeros]
    rw [h1, h0] at hsame
    cases hsame
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u ⟨var, hqu⟩
    exact hzero_visit u var hqu
  · intro var hvar
    obtain ⟨u, _, hqu⟩ := mem_subVars.mp (mem_subVars_of_essentialAt (hxy_ess var hvar))
    exact ⟨u, hqu, hzero_visit u var hqu⟩
  · intro u var next hst
    refine sink_of_const_eval P hoa hnode_ess fun w => ?_
    let c1 := (next true).castLE (Nat.le_of_lt u.isLt)
    have hreach : ReachesOn P.nodes zeros P.start u := hzero_visit u var ⟨next, hst⟩
    let x' : BitString (3 * n) := fun k =>
      if k ∈ SubVars P.nodes c1 then w k else if k = var then true else zeros k
    have hx_prefix : ReachesOn P.nodes x' P.start u := by
      refine reachesOn_of_eq_on_sub hreach fun s j hqs _ hslt => ?_
      have hjne1 : j ∉ SubVars P.nodes c1 := by
        intro hmem
        obtain ⟨u', hur, hqu'⟩ := mem_subVars.mp hmem
        have : s = u' := hoa s u' j hqs hqu'
        have hle := reachable_le hur
        have hlt := (next true).isLt
        change c1.1 < u.1 at hlt
        omega
      have hjne2 : j ≠ var := by
        rintro rfl
        have : s = u := hoa s u j hqs ⟨next, hst⟩
        omega
      simp [x', hjne1, hjne2]
    have hx_var : x' var = true := by
      have hnot : var ∉ SubVars P.nodes c1 := by
        intro hmem
        obtain ⟨u', hur, hqu'⟩ := mem_subVars.mp hmem
        have : u' = u := hoa u' u var hqu' ⟨next, hst⟩
        have hle := reachable_le hur
        have hlt := (next true).isLt
        change c1.1 < u.1 at hlt
        omega
      simp [x', hnot]
    have hx_step : P.eval x' = P.nodes.eval x' c1 := by
      change P.nodes.eval x' P.start = _
      rw [reachesOn_eval hx_prefix, eval_eq_nodesStepLt, hst]
      simp [hx_var, c1]
    have hx_sub : P.nodes.eval x' c1 = P.nodes.eval w c1 :=
      eval_eq_of_eq_on_subVars P.nodes c1 fun k hk => by simp [x', hk]
    have hx_true : P.eval x' = true := by
      rw [heval]
      obtain ⟨j, hj⟩ := hvars u var ⟨next, hst⟩
      exact decide_eq_true ⟨j, by rcases hj with rfl | rfl <;> simp [hx_var]⟩
    rw [← hx_sub, ← hx_step, hx_true]
  · intro u v var next hst ⟨var', hqv⟩ hvlt hmax
    have hr_v : ReachesOn P.nodes zeros u v := by
      have h1 := hzero_visit u var ⟨next, hst⟩
      have h2 := hzero_visit v var' hqv
      have hgen : ∀ {a u' v' : Fin P.size}, ReachesOn P.nodes zeros a u' →
          ReachesOn P.nodes zeros a v' → v'.1 ≤ u'.1 → ReachesOn P.nodes zeros u' v' := by
        intro a u' v' hru hrv hle
        induction hru with
        | refl => exact hrv
        | step hsj hnext ih =>
          rcases reachesOn_cases hrv with rfl | ⟨j', nj', hsj', hnext'⟩
          · have hle_u := reachesOn_le (ReachesOn.step hsj hnext)
            have heq : _ = _ := Fin.ext (le_antisymm hle_u hle)
            rw [heq]
            exact ReachesOn.refl _
          · rw [hsj] at hsj'
            cases hsj'
            exact ih hnext' hle
      exact hgen h1 h2 hvlt.le
    rcases reachesOn_cases hr_v with rfl | ⟨j, nj, hst', hrem⟩
    · exact absurd hvlt (Nat.lt_irrefl _)
    · rw [hst] at hst'
      cases hst'
      have hzvar : zeros var = false := rfl
      rw [hzvar] at hrem
      let c0 := (next false).castLE (Nat.le_of_lt u.isLt)
      change ReachesOn P.nodes zeros c0 v at hrem
      have hv_le : v.1 ≤ c0.1 := reachesOn_le hrem
      cases hc_st : nodesStepLt P.nodes c0 with
      | sink bv =>
        rcases reachesOn_cases hrem with hvc | ⟨j', nj', hstep', _⟩
        · exact hvc
        · rw [hc_st] at hstep'
          cases hstep'
      | branch varc nextc =>
        have hc_le : c0.1 ≤ v.1 := hmax c0 ⟨varc, nextc, hc_st⟩ (next false).isLt
        exact Fin.ext (le_antisymm hc_le hv_le)
  · intro u var next hst hmin
    refine sink_of_const_eval P hoa hnode_ess fun w => ?_
    let c0 := (next false).castLE (Nat.le_of_lt u.isLt)
    have hno_q : ¬ ∃ var', QueriesAt P.nodes c0 var' := by
      rintro ⟨var', hqc⟩
      have := hmin c0 ⟨var', hqc⟩
      have hlt : c0.1 < u.1 := (next false).isLt
      omega
    have hc0_const : ∃ bv, nodesStepLt P.nodes c0 = .sink bv := by
      cases hstc : nodesStepLt P.nodes c0 with
      | sink bv => exact ⟨bv, rfl⟩
      | branch var' next' => exfalso; exact hno_q ⟨var', next', hstc⟩
    obtain ⟨bv, hbv⟩ := hc0_const
    have hreach : ReachesOn P.nodes zeros P.start u := hzero_visit u var ⟨next, hst⟩
    have h0_eval : P.eval zeros = false := by rw [heval]; simp [zeros]
    have hz_c0 : P.nodes.eval zeros c0 = bv := by rw [eval_eq_nodesStepLt, hbv]
    have hstep : P.eval zeros = P.nodes.eval zeros c0 := by
      change P.nodes.eval zeros P.start = _
      rw [reachesOn_eval hreach, eval_eq_nodesStepLt, hst]
    have hbv_f : bv = false := by rw [← hz_c0, ← hstep, h0_eval]
    subst hbv_f
    rw [eval_eq_nodesStepLt, hbv]

/-- Specialization of **Lemma 14(3)** to `restrictBP B (fixZ n true)`. -/
theorem lemma14_restrictZ_true {n : ℕ} {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    let Bz1 := restrictBP B (fixZ n true)
    let zeros : BitString (3 * n) := fun _ => false
    (∀ u : Fin Bz1.size, (∃ var, QueriesAt Bz1.nodes u var) →
      ReachesOn Bz1.nodes zeros Bz1.start u) ∧
    (∀ var, (∃ j : Fin n, var = xIdx j ∨ var = yIdx j) →
      ∃ u : Fin Bz1.size, QueriesAt Bz1.nodes u var ∧ ReachesOn Bz1.nodes zeros Bz1.start u) ∧
    (∀ (u : Fin Bz1.size) (var : Fin (3 * n)) (next : Bool → Fin u.1),
      nodesStepLt Bz1.nodes u = .branch var next →
      nodesStepLt Bz1.nodes ((next true).castLE (Nat.le_of_lt u.isLt)) = .sink true) ∧
    (∀ (u v : Fin Bz1.size) (var : Fin (3 * n)) (next : Bool → Fin u.1),
      nodesStepLt Bz1.nodes u = .branch var next →
      (∃ var', QueriesAt Bz1.nodes v var') →
      v.1 < u.1 →
      (∀ w : Fin Bz1.size, (∃ var'', QueriesAt Bz1.nodes w var'') → w.1 < u.1 → w.1 ≤ v.1) →
      (next false).castLE (Nat.le_of_lt u.isLt) = v) ∧
    (∀ (u : Fin Bz1.size) (var : Fin (3 * n)) (next : Bool → Fin u.1),
      nodesStepLt Bz1.nodes u = .branch var next →
      (∀ w : Fin Bz1.size, (∃ var', QueriesAt Bz1.nodes w var') → u.1 ≤ w.1) →
      nodesStepLt Bz1.nodes ((next false).castLE (Nat.le_of_lt u.isLt)) = .sink false) := by
  intro Bz1
  refine lemma14_clause3 Bz1 (isOnceAppearance_restrictBP B (fixZ n true) hoa) ?_ ?_
  · intro u var hqu
    have hfix := (queriesAt_restrictNodes (fixZ n true) B.nodes u var hqu).2
    rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j, .inl rfl⟩
    · exact ⟨j, .inr rfl⟩
    · simp at hfix
  · intro w
    rw [eval_restrictZ B true w]
    have h3 : gammaPrime n (packXYZ' (unpackX' w) (unpackY' w) (fun _ => true)) =
        some (decide (∃ j : Fin n, w (xIdx j) = true ∨ w (yIdx j) = true)) := by
      have hg := gammaPrime_clause3 (unpackX' w) (unpackY' w)
      have h1 : (fun _ : Fin n => true) = onesVec := rfl
      rw [h1, hg]
      exact congrArg some (decide_eq_decide.mpr Iff.rfl)
    exact hf _ _ h3

/-- **Lemma 14(4)**: In an oaBP `P` computing constant `false` (and in particular
`restrictBP B (fixZ n false)`), no `true`-evaluating node (hence no `.sink true`) is reachable
from `start`. -/
theorem lemma14_clause4 {n : ℕ} {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    let Bz0 := restrictBP B (fixZ n false)
    ∀ v : Fin Bz0.size, Reachable Bz0.nodes Bz0.start v →
      ¬ (∀ w, Bz0.nodes.eval w v = true) := by
  intro Bz0 v hrv hconst
  have hoa0 : IsOnceAppearance Bz0 := isOnceAppearance_restrictBP B (fixZ n false) hoa
  obtain ⟨x', _, _, hev⟩ := reachable_splice Bz0 hoa0 hrv (fun _ => false)
  have h1 : Bz0.eval x' = true := by
    change Bz0.nodes.eval x' Bz0.start = true
    rw [hev, hconst]
  have h0 : Bz0.eval x' = false := by
    rw [eval_restrictZ B false x']
    have hg := gammaPrime_clause4 (unpackX' x') (unpackY' x')
    have hzero : (fun _ : Fin n => false) = zerosVec := rfl
    rw [hzero]
    exact hf _ _ hg
  rw [h1] at h0
  cases h0

end Lemma14Clauses3And4

end

end Papers.lipics_itcs_2025_54
