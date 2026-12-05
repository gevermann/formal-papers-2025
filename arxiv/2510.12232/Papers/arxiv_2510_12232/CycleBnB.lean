module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dransfeld, Marvin Künnemann, Mirza
   Redzic, Marcus Wunderlich, "Engineering Dominating Patterns: A Fine-grained Case Study",
   arXiv:2510.12232, https://arxiv.org/abs/2510.12232. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood
public import Papers.arxiv_2510_12232.BnBFramework
public import Papers.arxiv_2510_12232.Defs
public import Papers.arxiv_2510_12232.Heuristics
public import Papers.arxiv_2510_12232.LinearForest
public import Papers.arxiv_2510_12232.MatchingBnB

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Tailored Branch-and-Bound Solver for Dominating $k$-Cycles ($C_k$)

Formalizes Section 2.3.3 (`sssec:bnb-cycles`, `main.tex:433-452`) of
*Engineering Dominating Patterns: A Fine-grained Case Study* (`arXiv:2510.12232`).

## Main definitions

- `IsExtendableCycle`, `IsPartialCycle`: extendability and valid partial states for `C_k`.
- `cycleNextCandidates`, `cycleBnBExtend`, `cycleBnBSolve`: the tailored cycle BnB solver
  combining `DominationRule`, `CycleExtensionRule`, minimum-branching selection, and `3`-scattered
  pruning (`main.tex:438-445`).

## Main results

- `cyclePattern_isOrbitCover_singleton`: single-orbit cover of `C_k` (`main.tex:434`).
- `cyclePattern_induce_ssubset_isAcyclic`, `isInducedLinearForest_of_ssubset_cycle`,
  `segmentCount_le_card_sdiff_of_ssubset_cycle`: every proper subset of an induced `C_k`
  (`k ≥ 3`) is an induced linear forest satisfying the gap bound `ℓ ≤ k - |A|`
  (`main.tex:436,442-443`).
- `cycle_dominationRule_safe`, `cycle_extensionRule_safe`: safety of both branching rules
  (`main.tex:438`).
- `not_extendable_cycle_of_adj_internal`, `not_extendable_cycle_of_three_le_deg`,
  `cycle_extend_D0_spec`, `cycle_extend_D1_spec`, `cycle_extend_D2_diff_spec`,
  `cycle_extend_D2_same_iff`: complete four-case `D_end` extension characterization
  (`main.tex:440-445`).
- `cycleBnBSolve_isSome_iff`: end-to-end soundness and completeness of the cycle BnB solver.
-/

public section

namespace Papers.arxiv_2510_12232

open SimpleGraph SimpleGraph.CoreOps

section CycleStructure

variable {V : Type*}

/-- Every single vertex of `C_k` forms an orbit cover (`main.tex:434`). -/
theorem cyclePattern_isOrbitCover_singleton (k : ℕ) (p : Fin k) :
    IsOrbitCover (cyclePattern k) [p] :=
  isOrbitCover_iff.2 fun u ↦
    ⟨p, List.mem_singleton_self p,
      areOrbitEquivalent_iff.2 (cyclePattern_vertexTransitive k p u)⟩

/-- Every vertex of `C_k` (`k ≥ 3`) has degree `2`. -/
theorem cyclePattern_degree_of_three_le {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    (cyclePattern k).degree v = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact SimpleGraph.cycleGraph_degree_three_le

/-- Every proper induced subgraph of `cyclePattern k` (`k ≥ 3`) embeds into `pathPattern (k - 1)`
and is therefore acyclic (`main.tex:436`). -/
theorem cyclePattern_induce_ssubset_isAcyclic {k : ℕ} (hk : 3 ≤ k) {B : Finset (Fin k)}
    (hB : B ⊂ Finset.univ) :
    ((cyclePattern k).induce (B : Set (Fin k))).IsAcyclic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨z, _, hznotB⟩ := Finset.exists_of_ssubset hB
  let shift : Fin (m + 3) := ⟨m + 2, by omega⟩ - z
  let rot : cyclePattern (m + 3) ≃g cyclePattern (m + 3) :=
    { toEquiv := Equiv.addRight shift
      map_rel_iff' := fun {a b} ↦ by
        change (SimpleGraph.cycleGraph (m + 3)).Adj (a + shift) (b + shift) ↔
          (SimpleGraph.cycleGraph (m + 3)).Adj a b
        simp only [SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub] }
  have hrot_z : rot z = ⟨m + 2, by omega⟩ := by
    change z + (⟨m + 2, by omega⟩ - z) = ⟨m + 2, by omega⟩
    abel
  have hlt : ∀ x : ↑(B : Set (Fin (m + 3))), (rot x.1).val < m + 2 := by
    intro x
    have hne : rot x.1 ≠ ⟨m + 2, by omega⟩ := by
      intro heq
      have hxz : x.1 = z := rot.injective (heq.trans hrot_z.symm)
      exact hznotB (hxz ▸ x.2)
    have hvalne : (rot x.1).val ≠ m + 2 := fun h ↦ hne (Fin.ext h)
    have hlt' := (rot x.1).isLt
    omega
  let emb : (cyclePattern (m + 3)).induce (B : Set (Fin (m + 3))) ↪g pathPattern (m + 2) :=
    { toFun := fun x ↦ ⟨(rot x.1).val, hlt x⟩
      inj' := fun _ _ h ↦ Subtype.ext (rot.injective (Fin.ext (Fin.mk.inj h)))
      map_rel_iff' := fun {a b} ↦ by
        have hrot_adj : (cyclePattern (m + 3)).Adj (rot a.1) (rot b.1) ↔
            (cyclePattern (m + 3)).Adj a.1 b.1 := rot.map_rel_iff
        change (SimpleGraph.pathGraph (m + 2)).Adj ⟨(rot a.1).val, hlt a⟩ ⟨(rot b.1).val, hlt b⟩ ↔
          (cyclePattern (m + 3)).Adj a.1 b.1
        rw [← hrot_adj, SimpleGraph.pathGraph_adj]
        change _ ↔ (SimpleGraph.cycleGraph (m + 3)).Adj (rot a.1) (rot b.1)
        rw [SimpleGraph.cycleGraph_adj']
        have ha := hlt a
        have hb := hlt b
        have hsub1 : (rot a.1 - rot b.1).val = 1 ↔ (rot b.1).val + 1 = (rot a.1).val := by
          rw [Fin.val_sub]
          by_cases hle : (rot b.1).val ≤ (rot a.1).val
          · have hrew : (m + 3) - (rot b.1).val + (rot a.1).val =
                ((rot a.1).val - (rot b.1).val) + (m + 3) := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hsub2 : (rot b.1 - rot a.1).val = 1 ↔ (rot a.1).val + 1 = (rot b.1).val := by
          rw [Fin.val_sub]
          by_cases hle : (rot a.1).val ≤ (rot b.1).val
          · have hrew : (m + 3) - (rot a.1).val + (rot b.1).val =
                ((rot b.1).val - (rot a.1).val) + (m + 3) := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsub1, hsub2]
        tauto }
  exact (SimpleGraph.isAcyclic_pathGraph (m + 2)).embedding emb

/-- Every proper subset `A ⊂ S` of an induced `k`-cycle `S` (`k ≥ 3`) induces a linear forest
(`main.tex:436`). -/
theorem isInducedLinearForest_of_ssubset_cycle {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {A S : Finset V} (hAS : A ⊂ S)
    (hS : Nonempty (G.induce (S : Set V) ≃g cyclePattern k)) :
    IsInducedLinearForest G A := by
  classical
  obtain ⟨e⟩ := hS
  have hdegS : ∀ u ∈ S, inducedDeg G S u = 2 := fun u huS ↦ by
    rw [← inducedDeg_eq_degree_induce huS, ← e.degree_eq ⟨u, huS⟩]
    exact cyclePattern_degree_of_three_le hk _
  have hdegA : ∀ u ∈ A, inducedDeg G A u ≤ 2 := fun u huA ↦ by
    calc
      inducedDeg G A u = (A.filter (G.Adj u)).card := inducedDeg_eq_card_filter _ _ _
      _ ≤ (S.filter (G.Adj u)).card := Finset.card_le_card (Finset.filter_subset_filter _ hAS.1)
      _ = inducedDeg G S u := (inducedDeg_eq_card_filter _ _ _).symm
      _ = 2 := hdegS u (hAS.1 huA)
  let B : Finset (Fin k) := A.attach.image fun x ↦ e ⟨x.1, hAS.1 x.2⟩
  have hBssub : B ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro huniv
    obtain ⟨w, hwS, hwnotA⟩ := Finset.exists_of_ssubset hAS
    have hmem : e ⟨w, hwS⟩ ∈ B := huniv.symm ▸ Finset.mem_univ _
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 hmem
    have hxw : x.1 = w := congrArg Subtype.val (e.injective hx)
    exact hwnotA (hxw ▸ x.2)
  let isoB : G.induce (A : Set V) ≃g (cyclePattern k).induce (B : Set (Fin k)) :=
    { toFun := fun x ↦ ⟨e ⟨x.1, hAS.1 x.2⟩,
        Finset.mem_image.2 ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩⟩
      invFun := fun y ↦
        let w := e.symm y.1
        ⟨w.1, by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.1 y.2
          have hwx : w = ⟨x.1, hAS.1 x.2⟩ := by
            apply e.injective
            simpa [w] using hx.symm
          exact (congrArg Subtype.val hwx) ▸ x.2⟩
      left_inv := fun x ↦ by
        dsimp only
        exact Subtype.ext
          (congrArg (Subtype.val : ↑(S : Set V) → V) (e.symm_apply_apply ⟨x.1, hAS.1 x.2⟩))
      right_inv := fun y ↦ by
        dsimp only
        exact Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff (a := ⟨a.1, hAS.1 a.2⟩) (b := ⟨b.1, hAS.1 b.2⟩) }
  exact isInducedLinearForest_iff.2
    ⟨hdegA, isoB.isAcyclic_iff.2 (cyclePattern_induce_ssubset_isAcyclic hk hBssub)⟩

/-- **Cycle Segment Gap Bound (`main.tex:442-443`)**: if `A ⊂ S` is a proper subset of an induced
`k`-cycle `S` (`k ≥ 3`), then the number of cycle segments `segmentCount G A` is at most the number
of remaining unassigned vertices `(S \ A).card = k - |A|`. -/
theorem segmentCount_le_card_sdiff_of_ssubset_cycle [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) {A S : Finset V} (hAS : A ⊂ S)
    (hS : Nonempty (G.induce (S : Set V) ≃g cyclePattern k)) :
    segmentCount G A ≤ (S \ A).card := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨e⟩ := hS
  let B : Finset (Fin (m + 3)) := A.attach.image fun x ↦ e ⟨x.1, hAS.1 x.2⟩
  have hBcard : B.card = A.card := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro x _ y _ h
    exact Subtype.ext (Subtype.mk.inj (e.injective h))
  have hScard : S.card = m + 3 := by
    simpa [Fintype.card_coe] using Fintype.card_congr e.toEquiv
  have hBssub : B ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro huniv
    have hBk : B.card = m + 3 := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hlt : A.card < S.card := Finset.card_lt_card hAS
    omega
  let isoB : G.induce (A : Set V) ≃g (cyclePattern (m + 3)).induce (B : Set (Fin (m + 3))) :=
    { toFun := fun x ↦ ⟨e ⟨x.1, hAS.1 x.2⟩,
        Finset.mem_image.2 ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩⟩
      invFun := fun y ↦
        let w := e.symm y.1
        ⟨w.1, by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.1 y.2
          have hwx : w = ⟨x.1, hAS.1 x.2⟩ := by
            apply e.injective
            simpa [w] using hx.symm
          exact (congrArg Subtype.val hwx) ▸ x.2⟩
      left_inv := fun x ↦ by
        dsimp only
        exact Subtype.ext
          (congrArg (Subtype.val : ↑(S : Set V) → V) (e.symm_apply_apply ⟨x.1, hAS.1 x.2⟩))
      right_inv := fun y ↦ by
        dsimp only
        exact Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff (a := ⟨a.1, hAS.1 a.2⟩) (b := ⟨b.1, hAS.1 b.2⟩) }
  have hsc_eq : segmentCount G A =
      Nat.card ((cyclePattern (m + 3)).induce (B : Set (Fin (m + 3)))).ConnectedComponent := by
    rw [segmentCount_eq]
    exact Nat.card_congr isoB.connectedComponentEquiv
  have hcompl_card : (Finset.univ \ B).card = (S \ A).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have h2 := Finset.card_sdiff_add_card_eq_card hAS.1
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [hsc_eq, ← hcompl_card]
  have hstep_adj : ∀ x : Fin (m + 3), (cyclePattern (m + 3)).Adj x (x + 1) := by
    intro x
    change (SimpleGraph.cycleGraph (m + 3)).Adj x (x + 1)
    rw [SimpleGraph.cycleGraph_adj']
    right
    have hsub : x + 1 - x = (1 : Fin (m + 3)) := by abel
    rw [hsub]
    simp
  have hofNat_succ : ∀ j : ℕ, Fin.ofNat (m + 3) (j + 1) = Fin.ofNat (m + 3) j + 1 := by
    intro j
    apply Fin.ext
    simp [Fin.val_add, Nat.add_mod]
  have hex_exit : ∀ c : ((cyclePattern (m + 3)).induce (B : Set (Fin (m + 3)))).ConnectedComponent,
      ∃ y : ↑(B : Set (Fin (m + 3))),
        ((cyclePattern (m + 3)).induce (B : Set (Fin (m + 3)))).connectedComponentMk y = c ∧
        y.1 + 1 ∉ B := by
    intro c
    obtain ⟨x₀, hx₀⟩ := c.exists_rep
    obtain ⟨z, _, hznotB⟩ := Finset.exists_of_ssubset hBssub
    have hex_n : ∃ n : ℕ, x₀.1 + Fin.ofNat (m + 3) n ∉ B := by
      refine ⟨(z - x₀.1).val, ?_⟩
      have heq : x₀.1 + Fin.ofNat (m + 3) (z - x₀.1).val = z := by
        have hof : Fin.ofNat (m + 3) (z - x₀.1).val = z - x₀.1 := by
          apply Fin.ext
          simp
        rw [hof]
        abel
      rwa [heq]
    let n₀ := Nat.find hex_n
    have hn₀_not : x₀.1 + Fin.ofNat (m + 3) n₀ ∉ B := Nat.find_spec hex_n
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have : n₀ = 0 := by omega
      rw [this] at hn₀_not
      have h0f : Fin.ofNat (m + 3) 0 = 0 := Fin.ext (by simp)
      rw [h0f, add_zero] at hn₀_not
      exact hn₀_not x₀.2
    have hall_lt : ∀ j < n₀, x₀.1 + Fin.ofNat (m + 3) j ∈ B := fun j hj ↦
      by_contra fun hnot ↦ Nat.find_min hex_n hj hnot
    have hreach_j : ∀ j (hj : j < n₀),
        ((cyclePattern (m + 3)).induce (B : Set (Fin (m + 3)))).Reachable
          x₀ ⟨x₀.1 + Fin.ofNat (m + 3) j, hall_lt j hj⟩ := by
      intro j
      induction j with
      | zero =>
        intro hj
        have heq : (⟨x₀.1 + Fin.ofNat (m + 3) 0, hall_lt 0 hj⟩ :
            ↑(B : Set (Fin (m + 3)))) = x₀ := Subtype.ext (by simp)
        rw [heq]
      | succ j ihj =>
        intro hj
        have hprev := ihj (by omega)
        have hadj : ((cyclePattern (m + 3)).induce (B : Set (Fin (m + 3)))).Adj
            ⟨x₀.1 + Fin.ofNat (m + 3) j, hall_lt j (by omega)⟩
            ⟨x₀.1 + Fin.ofNat (m + 3) (j + 1), hall_lt (j + 1) hj⟩ := by
          have heq : x₀.1 + Fin.ofNat (m + 3) (j + 1) = (x₀.1 + Fin.ofNat (m + 3) j) + 1 := by
            rw [hofNat_succ, add_assoc]
          change (cyclePattern (m + 3)).Adj (x₀.1 + Fin.ofNat (m + 3) j)
            (x₀.1 + Fin.ofNat (m + 3) (j + 1))
          rw [heq]
          exact hstep_adj _
        exact hprev.trans hadj.reachable
    let y : ↑(B : Set (Fin (m + 3))) :=
      ⟨x₀.1 + Fin.ofNat (m + 3) (n₀ - 1), hall_lt (n₀ - 1) (by omega)⟩
    refine ⟨y, ?_, ?_⟩
    · rw [← hx₀]
      exact (SimpleGraph.ConnectedComponent.sound (hreach_j (n₀ - 1) (by omega))).symm
    · have heq : y.1 + 1 = x₀.1 + Fin.ofNat (m + 3) n₀ := by
        dsimp [y]
        have h1 : (n₀ - 1) + 1 = n₀ := by omega
        rw [add_assoc]
        congr 1
        exact (hofNat_succ (n₀ - 1)).symm.trans (by rw [h1]; rfl)
      rwa [heq]
  have : Fintype ((cyclePattern (m + 3)).induce (B : Set (Fin (m + 3)))).ConnectedComponent :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun c ↦ (Classical.choose (hex_exit c)).1 + 1)
    (fun c _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact (Classical.choose_spec (hex_exit c)).2)
    (fun c₁ _ c₂ _ heq ↦ by
      have hy_val : (Classical.choose (hex_exit c₁)).1 = (Classical.choose (hex_exit c₂)).1 :=
        add_right_cancel heq
      have hy : Classical.choose (hex_exit c₁) = Classical.choose (hex_exit c₂) :=
        Subtype.ext hy_val
      rw [← (Classical.choose_spec (hex_exit c₁)).1, ← (Classical.choose_spec (hex_exit c₂)).1, hy])

end CycleStructure

section CycleBranchingAndCases

variable {V : Type*}

/-- `A` is extendable to a dominating `C_k`-pattern in `G`. -/
def IsExtendableCycle (G : SimpleGraph V) (k : ℕ) (A : Finset V) : Prop :=
  ∃ S : Finset V, A ⊆ S ∧ IsDominatingPattern G (cyclePattern k) (S : Set V)

/-- Characterization of `IsExtendableCycle`. -/
theorem isExtendableCycle_iff {G : SimpleGraph V} {k : ℕ} {A : Finset V} :
    IsExtendableCycle G k A ↔
      ∃ S : Finset V, A ⊆ S ∧ IsDominatingPattern G (cyclePattern k) (S : Set V) := by
  rfl

/-- **Safety of `DominationRule` for Cycles (`main.tex:438`)**. -/
theorem cycle_dominationRule_safe [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} {v : V}
    (hv : v ∉ closedNeighborFinsetOfSet G A) (hext : IsExtendableCycle G k A) :
    ∃ x ∈ closedNeighborFinsetOf G v, x ∉ A ∧ IsExtendableCycle G k (insert x A) := by
  obtain ⟨S, hAS, hS⟩ := hext
  have hv' : v ∉ closedNeighborSetOfSet G (A : Set V) := by
    rwa [← coe_closedNeighborFinsetOfSet, Finset.mem_coe]
  obtain ⟨_, x, ⟨hxS, hxnotA⟩, hxv⟩ :=
    exists_mem_closedNeighbor_undominated hv' (isDominatingPattern_iff.1 hS).1
  have hxN : x ∈ closedNeighborFinsetOf G v := by
    rwa [← Finset.mem_coe, coe_closedNeighborFinsetOf]
  exact ⟨x, hxN, hxnotA, S, Finset.insert_subset_iff.2 ⟨hxS, hAS⟩, hS⟩

/-- **Safety of `CycleExtensionRule` (`main.tex:438`)**: for `k ≥ 3`, if `A` is a proper subset of
a dominating `C_k`-pattern `S` and `u ∈ segmentEnds G A` is any open cycle-segment endpoint, then
some neighbor `x ∈ N_G(u)` outside `A` belongs to `S` and extends `A`. -/
theorem cycle_extensionRule_safe [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {A : Finset V} {u : V}
    (hu : u ∈ segmentEnds G A) (hext : IsExtendableCycle G k A) :
    ∃ x ∈ G.neighborFinset u, x ∉ A ∧ IsExtendableCycle G k (insert x A) := by
  obtain ⟨S, hAS, hS⟩ := hext
  obtain ⟨_, ⟨e⟩⟩ := isDominatingPattern_iff.1 hS
  obtain ⟨huA, hdu_le1⟩ := mem_segmentEnds_iff.1 hu
  have hduS : inducedDeg G S u = 2 := by
    rw [← inducedDeg_eq_degree_induce (hAS huA), ← e.degree_eq ⟨u, hAS huA⟩]
    exact cyclePattern_degree_of_three_le hk _
  have hdiff_ne : ((S.filter (G.Adj u)) \ (A.filter (G.Adj u))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have hle := Finset.card_le_card hsub
    rw [← inducedDeg_eq_card_filter, ← inducedDeg_eq_card_filter] at hle
    omega
  obtain ⟨x, hx⟩ := hdiff_ne
  obtain ⟨hxS, hxnotA⟩ := Finset.mem_sdiff.1 hx
  obtain ⟨hxSm, hux⟩ := Finset.mem_filter.1 hxS
  have hxnotAm : x ∉ A := fun hxA ↦ hxnotA (Finset.mem_filter.2 ⟨hxA, hux⟩)
  exact ⟨x, (SimpleGraph.mem_neighborFinset G u x).2 hux, hxnotAm,
    S, Finset.insert_subset_iff.2 ⟨hxSm, hAS⟩, hS⟩

/-- **Internal-Neighbor Obstruction (`main.tex:440`)**: if `v ∉ A` is adjacent to an internal
vertex `w ∈ segmentInternals G A` (induced degree `2` in `A`), then `insert v A` cannot be
contained in any induced `k`-cycle (`k ≥ 3`). -/
theorem not_extendable_cycle_of_adj_internal [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {A : Finset V} {v w : V}
    (hv : v ∉ A) (hw : w ∈ segmentInternals G A) (hvw : G.Adj v w) :
    ¬ ∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g cyclePattern k) := by
  rintro ⟨S, hsub, ⟨e⟩⟩
  obtain ⟨hwA, hdw2⟩ := mem_segmentInternals_iff.1 hw
  have hdwS : inducedDeg G S w = 2 := by
    rw [← inducedDeg_eq_degree_induce (hsub (Finset.mem_insert_of_mem hwA)),
      ← e.degree_eq ⟨w, hsub (Finset.mem_insert_of_mem hwA)⟩]
    exact cyclePattern_degree_of_three_le hk _
  have hvnot : v ∉ A.filter (G.Adj w) := fun h ↦ hv (Finset.mem_filter.1 h).1
  have hins_sub : insert v (A.filter (G.Adj w)) ⊆ S.filter (G.Adj w) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hxv | hxA
    · rw [hxv]
      exact Finset.mem_filter.2 ⟨hsub (Finset.mem_insert_self v A), hvw.symm⟩
    · obtain ⟨hxAm, hwx⟩ := Finset.mem_filter.1 hxA
      exact Finset.mem_filter.2 ⟨hsub (Finset.mem_insert_of_mem hxAm), hwx⟩
  have h3 : 3 ≤ inducedDeg G S w := by
    have := Finset.card_le_card hins_sub
    rw [Finset.card_insert_of_notMem hvnot, ← inducedDeg_eq_card_filter,
      ← inducedDeg_eq_card_filter] at this
    omega
  omega

/-- **High-Degree Obstruction (`main.tex:440`)**: if `v ∉ A` has at least `3` neighbors in `A`,
then `insert v A` cannot be contained in any induced `k`-cycle (`k ≥ 3`). -/
theorem not_extendable_cycle_of_three_le_deg [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {A : Finset V} {v : V}
    (h3 : 3 ≤ inducedDeg G A v) :
    ¬ ∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g cyclePattern k) := by
  rintro ⟨S, hsub, ⟨e⟩⟩
  have hdvS : inducedDeg G S v = 2 := by
    rw [← inducedDeg_eq_degree_induce (hsub (Finset.mem_insert_self v A)),
      ← e.degree_eq ⟨v, hsub (Finset.mem_insert_self v A)⟩]
    exact cyclePattern_degree_of_three_le hk _
  have hsub' : A.filter (G.Adj v) ⊆ S.filter (G.Adj v) :=
    Finset.filter_subset_filter _ (Finset.Subset.trans (Finset.subset_insert v A) hsub)
  have hle := Finset.card_le_card hsub'
  rw [← inducedDeg_eq_card_filter, ← inducedDeg_eq_card_filter] at hle
  omega

private lemma segmentCount_insert_le_cycle_rem [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) {A : Finset V} {v : V} (hv : v ∉ A)
    (hacyc' : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic)
    (hext : ∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g cyclePattern k)) :
    segmentCount G (insert v A) ≤ k - (A.card + 1) := by
  obtain ⟨S, hsub, ⟨e⟩⟩ := hext
  have hScard : S.card = k := by
    simpa [Fintype.card_coe] using Fintype.card_congr e.toEquiv
  have hssub : insert v A ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩
    rintro rfl
    have hcyc_not_acyc : ¬ (cyclePattern k).IsAcyclic := by
      intro hcy
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact hcy (SimpleGraph.cycleGraph.cycle m) SimpleGraph.cycleGraph.isCycle_cycle
    exact hcyc_not_acyc (e.isAcyclic_iff.1 hacyc')
  have hgap := segmentCount_le_card_sdiff_of_ssubset_cycle hk hssub ⟨e⟩
  have hdiff : (S \ insert v A).card = k - (A.card + 1) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_insert_of_notMem hv] at h1
    omega
  omega

/-- **Cycle Extension Case `D_end = 0` (`main.tex:442`)**: if `v ∉ A` has no neighbors in an
induced linear forest `A`, then `insert v A` is an induced linear forest with
`segmentCount G (insert v A) = segmentCount G A + 1`; extending it to a `k`-cycle (`k ≥ 3`)
requires `segmentCount G A + 1 ≤ k - (A.card + 1)`. -/
theorem cycle_extend_D0_spec [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) {A : Finset V} (hA : IsInducedLinearForest G A)
    {v : V} (hv : v ∉ A) (h0 : inducedDeg G A v = 0) :
    IsInducedLinearForest G (insert v A) ∧
    segmentCount G (insert v A) = segmentCount G A + 1 ∧
    ((∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g cyclePattern k)) →
      segmentCount G A + 1 ≤ k - (A.card + 1)) := by
  have h0' : (A.filter (G.Adj v)).card = 0 := by rwa [← inducedDeg_eq_card_filter]
  have hno : ∀ u ∈ A, ¬ G.Adj v u := by
    intro u huA hadj
    have : u ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨huA, hadj⟩
    rw [Finset.card_eq_zero.1 h0'] at this
    exact Finset.notMem_empty u this
  have hacyc' : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic :=
    (isAcyclic_induce_insert_iff hv (isInducedLinearForest_iff.1 hA).2).2
      fun u₁ h₁ _ _ hv₁ _ _ ↦ False.elim (hno u₁ h₁ hv₁)
  have hlf' : IsInducedLinearForest G (insert v A) := by
    refine isInducedLinearForest_iff.2 ⟨fun u hu ↦ ?_, hacyc'⟩
    rcases Finset.mem_insert.1 hu with rfl | huA
    · rw [inducedDeg_insert_of_notMem hv]; simp [h0]
    · rw [inducedDeg_insert_of_notMem hv]
      have hnv : ¬ G.Adj u v := fun h ↦ hno u huA h.symm
      simp only [hnv, ↓reduceIte, add_zero]
      exact (isInducedLinearForest_iff.1 hA).1 u huA
  have hsc' : segmentCount G (insert v A) = segmentCount G A + 1 := by
    have htr := segmentCount_insert_add_deg hv (isInducedLinearForest_iff.1 hA).2 hacyc'
    omega
  refine ⟨hlf', hsc', fun hext ↦ ?_⟩
  have hle := segmentCount_insert_le_cycle_rem hk hv hacyc' hext
  omega

/-- **Cycle Extension Case `D_end = 1` (`main.tex:443`)**: if `v ∉ A` is adjacent to a unique
vertex `w ∈ A` and `w` is a segment end (`w ∈ segmentEnds G A`), then `insert v A` is an induced
linear forest with `segmentCount G (insert v A) = segmentCount G A`; extending it to a `k`-cycle
(`k ≥ 3`) requires `segmentCount G A ≤ k - (A.card + 1)`. -/
theorem cycle_extend_D1_spec [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) {A : Finset V} (hA : IsInducedLinearForest G A)
    {v w : V} (hv : v ∉ A) (hfilt : A.filter (G.Adj v) = {w}) (hw : w ∈ segmentEnds G A) :
    IsInducedLinearForest G (insert v A) ∧
    segmentCount G (insert v A) = segmentCount G A ∧
    ((∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g cyclePattern k)) →
      segmentCount G A ≤ k - (A.card + 1)) := by
  have hdegv : inducedDeg G A v = 1 := by
    rw [inducedDeg_eq_card_filter, hfilt, Finset.card_singleton]
  have hno_other : ∀ u ∈ A, u ≠ w → ¬ G.Adj v u := by
    intro u huA huw hadj
    have : u ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨huA, hadj⟩
    rw [hfilt] at this
    exact huw (Finset.mem_singleton.1 this)
  have hacyc' : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic := by
    refine (isAcyclic_induce_insert_iff hv (isInducedLinearForest_iff.1 hA).2).2
      fun u₁ h₁ u₂ h₂ hv₁ hv₂ hne _ ↦ ?_
    have h1 : u₁ = w := Finset.mem_singleton.1 (hfilt ▸ Finset.mem_filter.2 ⟨h₁, hv₁⟩)
    have h2 : u₂ = w := Finset.mem_singleton.1 (hfilt ▸ Finset.mem_filter.2 ⟨h₂, hv₂⟩)
    exact hne (h1.trans h2.symm)
  have hlf' : IsInducedLinearForest G (insert v A) := by
    refine isInducedLinearForest_iff.2 ⟨fun u hu ↦ ?_, hacyc'⟩
    rcases Finset.mem_insert.1 hu with rfl | huA
    · rw [inducedDeg_insert_of_notMem hv]; simp [hdegv]
    · rw [inducedDeg_insert_of_notMem hv]
      by_cases huw : u = w
      · subst huw
        have hdw1 := (mem_segmentEnds_iff.1 hw).2
        split_ifs <;> omega
      · have hnv : ¬ G.Adj u v := fun h ↦ hno_other u huA huw h.symm
        simp only [hnv, ↓reduceIte, add_zero]
        exact (isInducedLinearForest_iff.1 hA).1 u huA
  have hsc' : segmentCount G (insert v A) = segmentCount G A := by
    have htr := segmentCount_insert_add_deg hv (isInducedLinearForest_iff.1 hA).2 hacyc'
    omega
  refine ⟨hlf', hsc', fun hext ↦ ?_⟩
  have hle := segmentCount_insert_le_cycle_rem hk hv hacyc' hext
  omega

/-- **Cycle Extension Case `D_end = 2` (distinct segments, `main.tex:444`)**: if `v ∉ A` is
adjacent to two distinct segment ends `w₁, w₂` lying in different connected components of `G[A]`,
then `insert v A` is an induced linear forest with
`segmentCount G (insert v A) = segmentCount G A - 1` (merging two segments), and extending it to
`C_k` (`k ≥ 3`) requires `segmentCount G A - 1 ≤ k - (A.card + 1)`. -/
theorem cycle_extend_D2_diff_spec [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) {A : Finset V} (hA : IsInducedLinearForest G A)
    {v w₁ w₂ : V} (hv : v ∉ A) (hne : w₁ ≠ w₂)
    (hfilt : A.filter (G.Adj v) = {w₁, w₂})
    (hw₁ : w₁ ∈ segmentEnds G A) (hw₂ : w₂ ∈ segmentEnds G A)
    (hdiff_comp : ¬ (G.induce (A : Set V)).Reachable
      ⟨w₁, (mem_segmentEnds_iff.1 hw₁).1⟩ ⟨w₂, (mem_segmentEnds_iff.1 hw₂).1⟩) :
    IsInducedLinearForest G (insert v A) ∧
    segmentCount G (insert v A) + 1 = segmentCount G A ∧
    ((∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g cyclePattern k)) →
      segmentCount G A - 1 ≤ k - (A.card + 1)) := by
  have hdegv : inducedDeg G A v = 2 := by
    rw [inducedDeg_eq_card_filter, hfilt, Finset.card_pair hne]
  have hno_other : ∀ u ∈ A, u ≠ w₁ → u ≠ w₂ → ¬ G.Adj v u := by
    intro u huA h1 h2 hadj
    have : u ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨huA, hadj⟩
    rw [hfilt, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  have hacyc' : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic := by
    refine (isAcyclic_induce_insert_iff hv (isInducedLinearForest_iff.1 hA).2).2
      fun u₁ h₁ u₂ h₂ hv₁ hv₂ hu₁₂ hreach ↦ ?_
    have hm₁ : u₁ = w₁ ∨ u₁ = w₂ := by
      have : u₁ ∈ ({w₁, w₂} : Finset V) := hfilt ▸ Finset.mem_filter.2 ⟨h₁, hv₁⟩
      simpa using this
    have hm₂ : u₂ = w₁ ∨ u₂ = w₂ := by
      have : u₂ ∈ ({w₁, w₂} : Finset V) := hfilt ▸ Finset.mem_filter.2 ⟨h₂, hv₂⟩
      simpa using this
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · exact hu₁₂ rfl
    · exact hdiff_comp hreach
    · exact hdiff_comp hreach.symm
    · exact hu₁₂ rfl
  have hlf' : IsInducedLinearForest G (insert v A) := by
    refine isInducedLinearForest_iff.2 ⟨fun u hu ↦ ?_, hacyc'⟩
    rcases Finset.mem_insert.1 hu with rfl | huA
    · rw [inducedDeg_insert_of_notMem hv]; simp [hdegv]
    · rw [inducedDeg_insert_of_notMem hv]
      by_cases h1 : u = w₁
      · subst h1; have := (mem_segmentEnds_iff.1 hw₁).2; split_ifs <;> omega
      · by_cases h2 : u = w₂
        · subst h2; have := (mem_segmentEnds_iff.1 hw₂).2; split_ifs <;> omega
        · have hnv : ¬ G.Adj u v := fun h ↦ hno_other u huA h1 h2 h.symm
          simp only [hnv, ↓reduceIte, add_zero]
          exact (isInducedLinearForest_iff.1 hA).1 u huA
  have hsc' : segmentCount G (insert v A) + 1 = segmentCount G A := by
    have htr := segmentCount_insert_add_deg hv (isInducedLinearForest_iff.1 hA).2 hacyc'
    omega
  refine ⟨hlf', hsc', fun hext ↦ ?_⟩
  have hle := segmentCount_insert_le_cycle_rem hk hv hacyc' hext
  omega

/-- **Cycle Extension Case `D_end = 2` (same segment, `main.tex:444`)**: if `v ∉ A` is adjacent to
two distinct segment ends `w₁, w₂` of the SAME cycle segment in `A`, then `insert v A` contains a
cycle; hence `insert v A` can be contained in an induced `C_k` (`k ≥ 3`) **if and only if** `A`
consists of a single segment (`segmentCount G A = 1`) and `v` is the last vertex to be assigned
(`A.card + 1 = k`), in which case `G[insert v A] ≃g C_k`. -/
theorem cycle_extend_D2_same_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) {A : Finset V} (hA : IsInducedLinearForest G A)
    {v w₁ w₂ : V} (hv : v ∉ A) (hne : w₁ ≠ w₂)
    (hfilt : A.filter (G.Adj v) = {w₁, w₂})
    (hw₁ : w₁ ∈ segmentEnds G A) (hw₂ : w₂ ∈ segmentEnds G A)
    (hsame_comp : (G.induce (A : Set V)).Reachable
      ⟨w₁, (mem_segmentEnds_iff.1 hw₁).1⟩ ⟨w₂, (mem_segmentEnds_iff.1 hw₂).1⟩) :
    (∃ S : Finset V, insert v A ⊆ S ∧ Nonempty (G.induce (S : Set V) ≃g cyclePattern k)) ↔
      segmentCount G A = 1 ∧ A.card + 1 = k := by
  have hw₁A : w₁ ∈ A := (mem_segmentEnds_iff.1 hw₁).1
  have hw₂A : w₂ ∈ A := (mem_segmentEnds_iff.1 hw₂).1
  have hvw₁ : G.Adj v w₁ := (Finset.mem_filter.1 (hfilt.symm ▸ Finset.mem_insert_self w₁ {w₂})).2
  have hvw₂ : G.Adj v w₂ :=
    (Finset.mem_filter.1 (hfilt.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))).2
  have hnot_acyc : ¬ (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic := by
    intro hacyc'
    exact (isAcyclic_induce_insert_iff hv (isInducedLinearForest_iff.1 hA).2).1 hacyc'
      w₁ hw₁A w₂ hw₂A hvw₁ hvw₂ hne hsame_comp
  constructor
  · rintro ⟨S, hsub, ⟨e⟩⟩
    have heqS : insert v A = S := by
      by_contra hneS
      have hssub : insert v A ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneS⟩
      exact hnot_acyc (isInducedLinearForest_iff.1
        (isInducedLinearForest_of_ssubset_cycle hk hssub ⟨e⟩)).2
    subst heqS
    have hcard : A.card + 1 = k := by
      have hScard : (insert v A).card = k := by
        simpa [Fintype.card_coe] using Fintype.card_congr e.toEquiv
      rwa [Finset.card_insert_of_notMem hv] at hScard
    have hsc1 : segmentCount G A = 1 := by
      have hle : segmentCount G A ≤ (insert v A \ A).card :=
        segmentCount_le_card_sdiff_of_ssubset_cycle hk (Finset.ssubset_insert hv) ⟨e⟩
      have hdiff1 : (insert v A \ A).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_insert v A)
        rw [Finset.card_insert_of_notMem hv] at h1
        omega
      have hpos : 0 < segmentCount G A := by
        rw [segmentCount_eq, Nat.card_pos_iff]
        exact ⟨⟨(G.induce (A : Set V)).connectedComponentMk ⟨w₁, hw₁A⟩⟩, inferInstance⟩
      omega
    exact ⟨hsc1, hcard⟩
  · rintro ⟨hsc1, hcard⟩
    refine ⟨insert v A, Finset.Subset.refl _, ?_⟩
    have hAcard : A.card = k - 1 := by omega
    obtain ⟨eA⟩ := connected_linearForest_iso_pathPattern (k - 1) (by omega) A hA hsc1 hAcard
    have hend_val : ∀ (w : V) (hw : w ∈ segmentEnds G A),
        (eA ⟨w, (mem_segmentEnds_iff.1 hw).1⟩).val = 0 ∨
        (eA ⟨w, (mem_segmentEnds_iff.1 hw).1⟩).val + 1 = k - 1 := by
      intro w hw
      by_contra hneither
      push Not at hneither
      have hdeg2 := pathPattern_degree_eq_two_of_interior (m := k - 1)
        (i := eA ⟨w, (mem_segmentEnds_iff.1 hw).1⟩) (by omega) (by omega)
      have heq_deg := eA.degree_eq ⟨w, (mem_segmentEnds_iff.1 hw).1⟩
      rw [inducedDeg_eq_degree_induce (mem_segmentEnds_iff.1 hw).1] at heq_deg
      have hle1 := (mem_segmentEnds_iff.1 hw).2
      omega
    have h_is_end : ∀ (x : ↑(A : Set V)),
        G.Adj v x.1 ↔ (eA x).val = 0 ∨ (eA x).val = k - 2 := by
      intro x
      have h1 := hend_val w₁ hw₁
      have h2 := hend_val w₂ hw₂
      have hne_val : (eA ⟨w₁, hw₁A⟩).val ≠ (eA ⟨w₂, hw₂A⟩).val := fun h ↦
        hne (congrArg Subtype.val (eA.injective (Fin.ext h)))
      constructor
      · intro hvx
        have hmem : x.1 ∈ ({w₁, w₂} : Finset V) := hfilt ▸ Finset.mem_filter.2 ⟨x.2, hvx⟩
        rcases Finset.mem_insert.1 hmem with hx1 | hx2
        · have hxsub : x = ⟨w₁, hw₁A⟩ := Subtype.ext hx1
          rw [hxsub]; omega
        · have hxsub : x = ⟨w₂, hw₂A⟩ := Subtype.ext (Finset.mem_singleton.1 hx2)
          rw [hxsub]; omega
      · intro hval
        have hcases : eA x = eA ⟨w₁, hw₁A⟩ ∨ eA x = eA ⟨w₂, hw₂A⟩ := by
          rcases h1 with h10 | h1m <;> rcases h2 with h20 | h2m
          · omega
          · rcases hval with hx0 | hxm
            · left; exact Fin.ext (by omega)
            · right; exact Fin.ext (by omega)
          · rcases hval with hx0 | hxm
            · right; exact Fin.ext (by omega)
            · left; exact Fin.ext (by omega)
          · omega
        rcases hcases with he1 | he2
        · exact (congrArg Subtype.val (eA.injective he1)) ▸ hvw₁
        · exact (congrArg Subtype.val (eA.injective he2)) ▸ hvw₂
    let toF : ↑((insert v A : Finset V) : Set V) → Fin k := fun x ↦
      if hxv : x.1 = v then ⟨k - 1, by omega⟩
      else
        have hxA : x.1 ∈ A := (Finset.mem_insert.1 x.2).resolve_left hxv
        ⟨(eA ⟨x.1, hxA⟩).val, by omega⟩
    let invF : Fin k → ↑((insert v A : Finset V) : Set V) := fun i ↦
      if hi : i.val < k - 1 then
        let y := eA.symm ⟨i.val, hi⟩
        ⟨y.1, Finset.mem_insert_of_mem y.2⟩
      else ⟨v, Finset.mem_insert_self v A⟩
    have hleft : Function.LeftInverse invF toF := by
      intro x
      apply Subtype.ext
      dsimp only [toF, invF]
      by_cases hxv : x.1 = v
      · simp only [hxv, ↓reduceDIte, lt_self_iff_false]
      · simp only [hxv, ↓reduceDIte]
        have hxA : x.1 ∈ A := (Finset.mem_insert.1 x.2).resolve_left hxv
        have hlt : (eA ⟨x.1, hxA⟩).val < k - 1 := (eA ⟨x.1, hxA⟩).isLt
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨(eA ⟨x.1, hxA⟩).val, hlt⟩ : Fin (k - 1)) = eA ⟨x.1, hxA⟩ := Fin.ext rfl
        rw [hfin, RelIso.symm_apply_apply]
    have hright : Function.RightInverse invF toF := by
      intro i
      apply Fin.ext
      dsimp only [toF, invF]
      by_cases hi : i.val < k - 1
      · simp only [hi, ↓reduceDIte]
        set y := eA.symm ⟨i.val, hi⟩
        have hyv : y.1 ≠ v := fun h ↦ hv (h ▸ y.2)
        change (if hxv : y.1 = v then (⟨k - 1, by omega⟩ : Fin k)
          else
            ⟨(eA ⟨y.1, (Finset.mem_insert.1
              (Finset.mem_insert_of_mem y.2)).resolve_left hxv⟩).val,
              by omega⟩).val = i.val
        simp only [hyv, ↓reduceDIte]
        have heq : (⟨y.1, (Finset.mem_insert.1
            (Finset.mem_insert_of_mem y.2)).resolve_left hyv⟩ : ↑(A : Set V)) = y := Subtype.ext rfl
        rw [heq, RelIso.apply_symm_apply]
      · simp only [hi, ↓reduceDIte]
        omega
    refine ⟨{ toFun := toF
              invFun := invF
              left_inv := hleft
              right_inv := hright
              map_rel_iff' := fun {a b} ↦ ?_ }⟩
    change (SimpleGraph.cycleGraph k).Adj (toF a) (toF b) ↔ G.Adj a.1 b.1
    simp only [SimpleGraph.cycleGraph_adj', toF]
    by_cases hav : a.1 = v <;> by_cases hbv : b.1 = v
    · simp only [hav, hbv, ↓reduceDIte, Fin.val_sub, SimpleGraph.irrefl, iff_false, not_or]
      have h0 : (k - (k - 1) + (k - 1)) % k = 0 := by
        have : k - (k - 1) + (k - 1) = k := by omega
        rw [this, Nat.mod_self]
      constructor <;> omega
    · simp only [hav, hbv, ↓reduceDIte]
      have hbA : b.1 ∈ A := (Finset.mem_insert.1 b.2).resolve_left hbv
      rw [h_is_end ⟨b.1, hbA⟩]
      have hblt := (eA ⟨b.1, hbA⟩).isLt
      simp only [Fin.val_sub]
      constructor <;> intro h
      · rcases h with h1 | h2
        · have hlt1 : k - (eA ⟨b.1, hbA⟩).val + (k - 1) = (k - 1 - (eA ⟨b.1, hbA⟩).val) + k := by
            omega
          rw [hlt1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
          right; omega
        · have hlt2 : k - (k - 1) + (eA ⟨b.1, hbA⟩).val < k := by omega
          rw [Nat.mod_eq_of_lt hlt2] at h2
          left; omega
      · rcases h with h0 | hm
        · right
          have : k - (k - 1) + (eA ⟨b.1, hbA⟩).val = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        · left
          have : k - (eA ⟨b.1, hbA⟩).val + (k - 1) = 1 + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hav, hbv, ↓reduceDIte]
      have haA : a.1 ∈ A := (Finset.mem_insert.1 a.2).resolve_left hav
      rw [SimpleGraph.adj_comm, h_is_end ⟨a.1, haA⟩]
      have halt := (eA ⟨a.1, haA⟩).isLt
      simp only [Fin.val_sub]
      constructor <;> intro h
      · rcases h with h1 | h2
        · have hlt1 : k - (k - 1) + (eA ⟨a.1, haA⟩).val < k := by omega
          rw [Nat.mod_eq_of_lt hlt1] at h1
          left; omega
        · have hlt2 : k - (eA ⟨a.1, haA⟩).val + (k - 1) = (k - 1 - (eA ⟨a.1, haA⟩).val) + k := by
            omega
          rw [hlt2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
          right; omega
      · rcases h with h0 | hm
        · left
          have : k - (k - 1) + (eA ⟨a.1, haA⟩).val = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        · right
          have : k - (eA ⟨a.1, haA⟩).val + (k - 1) = 1 + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hav, hbv, ↓reduceDIte]
      have haA : a.1 ∈ A := (Finset.mem_insert.1 a.2).resolve_left hav
      have hbA : b.1 ∈ A := (Finset.mem_insert.1 b.2).resolve_left hbv
      have halt := (eA ⟨a.1, haA⟩).isLt
      have hblt := (eA ⟨b.1, hbA⟩).isLt
      have hiff := eA.map_rel_iff (a := ⟨a.1, haA⟩) (b := ⟨b.1, hbA⟩)
      change (SimpleGraph.pathGraph (k - 1)).Adj (eA ⟨a.1, haA⟩) (eA ⟨b.1, hbA⟩) ↔ G.Adj a.1 b.1
        at hiff
      rw [SimpleGraph.pathGraph_adj] at hiff
      rw [← hiff]
      simp only [Fin.val_sub]
      have hsub1 : (k - (eA ⟨b.1, hbA⟩).val + (eA ⟨a.1, haA⟩).val) % k = 1 ↔
          (eA ⟨b.1, hbA⟩).val + 1 = (eA ⟨a.1, haA⟩).val := by
        by_cases hle : (eA ⟨b.1, hbA⟩).val ≤ (eA ⟨a.1, haA⟩).val
        · have hrew : k - (eA ⟨b.1, hbA⟩).val + (eA ⟨a.1, haA⟩).val =
              ((eA ⟨a.1, haA⟩).val - (eA ⟨b.1, hbA⟩).val) + k := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hsub2 : (k - (eA ⟨a.1, haA⟩).val + (eA ⟨b.1, hbA⟩).val) % k = 1 ↔
          (eA ⟨a.1, haA⟩).val + 1 = (eA ⟨b.1, hbA⟩).val := by
        by_cases hle : (eA ⟨a.1, haA⟩).val ≤ (eA ⟨b.1, hbA⟩).val
        · have hrew : k - (eA ⟨a.1, haA⟩).val + (eA ⟨b.1, hbA⟩).val =
              ((eA ⟨b.1, hbA⟩).val - (eA ⟨a.1, haA⟩).val) + k := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hsub1, hsub2]
      tauto

/-- Valid partial `C_k`-assignment state (`main.tex:436-445`): either a proper linear forest
satisfying the segment gap bound `ℓ ≤ k - |A|`, or a completed induced `k`-cycle. -/
def IsPartialCycle (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (A : Finset V) : Prop :=
  (A.card < k ∧ IsInducedLinearForest G A ∧ segmentCount G A ≤ k - A.card) ∨
  (A.card = k ∧ Nonempty (G.induce (A : Set V) ≃g cyclePattern k))

/-- Every extendable cycle set satisfies `IsPartialCycle`. -/
theorem IsExtendableCycle.isPartialCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) {A : Finset V} (h : IsExtendableCycle G k A) :
    IsPartialCycle G k A := by
  classical
  obtain ⟨S, hAS, hS⟩ := h
  have hScard : S.card = k := by simpa using hS.card_eq
  by_cases heq : A = S
  · subst heq
    exact Or.inr ⟨hScard, (isDominatingPattern_iff.1 hS).2⟩
  · have hssub : A ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hAS, heq⟩
    have hlt : A.card < k := hScard ▸ Finset.card_lt_card hssub
    have hlf := isInducedLinearForest_of_ssubset_cycle hk hssub (isDominatingPattern_iff.1 hS).2
    have hgap :=
      segmentCount_le_card_sdiff_of_ssubset_cycle hk hssub (isDominatingPattern_iff.1 hS).2
    have hdiff : (S \ A).card = k - A.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hAS
      omega
    exact Or.inl ⟨hlt, hlf, hdiff ▸ hgap⟩

/-- Branching candidate selection for `BnB-Solver for Cycles` (`main.tex:438-445`): chooses the
smaller candidate finset among the minimum-degree `DominationRule` pivot (when an undominated
vertex exists) and the minimum-degree `CycleExtensionRule` segment endpoint, filtered by
`IsPartialCycle G k (insert v A)`. -/
noncomputable def cycleNextCandidates [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (A : Finset V) : Finset V := by
  classical
  let undom : Finset V := Finset.univ.filter fun v ↦ v ∉ closedNeighborFinsetOfSet G A
  let ends : Finset V := segmentEnds G A
  let raw : Finset V :=
    if hU : undom.Nonempty then
      let vDom := Classical.choose (undom.exists_min_image (fun v ↦ G.degree v) hU)
      let cDom := closedNeighborFinsetOf G vDom
      if hE : ends.Nonempty then
        let uExt := Classical.choose (ends.exists_min_image (fun u ↦ G.degree u) hE)
        let cExt := G.neighborFinset uExt
        if cDom.card ≤ cExt.card then cDom else cExt
      else cDom
    else if hE : ends.Nonempty then
      let uExt := Classical.choose (ends.exists_min_image (fun u ↦ G.degree u) hE)
      G.neighborFinset uExt
    else ∅
  exact raw.filter fun v ↦ v ∉ A ∧ IsPartialCycle G k (insert v A)

/-- Safety of `cycleNextCandidates` (`main.tex:438-445`). -/
theorem cycleNextCandidates_safe [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {A : Finset V} (hne : A.Nonempty)
    (hlt : A.card < k) (hext : IsExtendableCycle G k A) :
    ∃ x ∈ cycleNextCandidates G k A, x ∉ A ∧ IsExtendableCycle G k (insert x A) := by
  classical
  have hlf : IsInducedLinearForest G A := by
    rcases hext.isPartialCycle hk with ⟨_, h, _⟩ | ⟨heq, _⟩
    · exact h
    · omega
  have hE : (segmentEnds G A).Nonempty := segmentEnds_nonempty_of_nonempty_linearForest hlf hne
  let undom : Finset V := Finset.univ.filter fun v ↦ v ∉ closedNeighborFinsetOfSet G A
  have hdom_branch : ∀ hU : undom.Nonempty,
      let vDom := Classical.choose (undom.exists_min_image (fun v ↦ G.degree v) hU)
      ∃ x ∈ closedNeighborFinsetOf G vDom, x ∉ A ∧ IsExtendableCycle G k (insert x A) := by
    intro hU
    have hvU := (Classical.choose_spec (undom.exists_min_image (fun v ↦ G.degree v) hU)).1
    exact cycle_dominationRule_safe (Finset.mem_filter.1 hvU).2 hext
  have hext_branch :
      let uExt := Classical.choose ((segmentEnds G A).exists_min_image (fun u ↦ G.degree u) hE)
      ∃ x ∈ G.neighborFinset uExt, x ∉ A ∧ IsExtendableCycle G k (insert x A) := by
    have huE :=
      (Classical.choose_spec ((segmentEnds G A).exists_min_image (fun u ↦ G.degree u) hE)).1
    exact cycle_extensionRule_safe hk huE hext
  unfold cycleNextCandidates
  dsimp only
  by_cases hU : (Finset.univ.filter fun v ↦ v ∉ closedNeighborFinsetOfSet G A).Nonempty
  · simp only [hU, ↓reduceDIte, hE]
    split_ifs
    · obtain ⟨x, hx, hxnotA, hext'⟩ := hdom_branch hU
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hxnotA, hext'.isPartialCycle hk⟩, hxnotA, hext'⟩
    · obtain ⟨x, hx, hxnotA, hext'⟩ := hext_branch
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hxnotA, hext'.isPartialCycle hk⟩, hxnotA, hext'⟩
  · simp only [hU, ↓reduceDIte, hE]
    obtain ⟨x, hx, hxnotA, hext'⟩ := hext_branch
    exact ⟨x, Finset.mem_filter.2 ⟨hx, hxnotA, hext'.isPartialCycle hk⟩, hxnotA, hext'⟩

/-- Recursive search kernel of the tailored **BnB-Solver for Cycles** (`main.tex:433-445`). -/
noncomputable def cycleBnBExtend [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    ℕ → Finset V → Option (Finset V)
  | fuel, A =>
    if A.card = k then
      if G.IsDominatingSet (A : Set V) then some A else none
    else if k < A.card + (undominatedThreeScattered G S A).card then
      none
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        (cycleNextCandidates G k A).toList.findSome? fun u ↦
          cycleBnBExtend G k S fuel' (insert u A)

/-- Entry point for the tailored **BnB-Solver for Cycles** (`main.tex:433-445`) for `k ≥ 3`,
starting from a low-degree dominator `v₀` (single-orbit start) and `3`-scattered set `S`. -/
noncomputable def cycleBnBSolve [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v₀ : V) (S : Finset V) :
    Option (Finset V) :=
  (closedNeighborFinsetOf G v₀).toList.findSome? fun u ↦
    cycleBnBExtend G k S (k - 1) {u}

private lemma cycleBnBExtend_sound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {S : Finset V} :
    ∀ (fuel : ℕ) (A : Finset V), IsPartialCycle G k A →
      ∀ M, cycleBnBExtend G k S fuel A = some M →
        IsDominatingPattern G (cyclePattern k) (M : Set V) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro A hA M hres
    unfold cycleBnBExtend at hres
    by_cases hcard : A.card = k
    · simp only [hcard, ↓reduceIte] at hres
      by_cases hdom : G.IsDominatingSet (A : Set V)
      · simp only [hdom, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        rcases hA with ⟨hlt, _, _⟩ | ⟨_, hiso⟩
        · omega
        · exact isDominatingPattern_iff.2 ⟨hdom, hiso⟩
      · simp only [hdom, ↓reduceIte] at hres; cases hres
    · simp only [hcard, ↓reduceIte, ite_self] at hres; cases hres
  | succ fuel' ih =>
    intro A hA M hres
    unfold cycleBnBExtend at hres
    by_cases hcard : A.card = k
    · simp only [hcard, ↓reduceIte] at hres
      by_cases hdom : G.IsDominatingSet (A : Set V)
      · simp only [hdom, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        rcases hA with ⟨hlt, _, _⟩ | ⟨_, hiso⟩
        · omega
        · exact isDominatingPattern_iff.2 ⟨hdom, hiso⟩
      · simp only [hdom, ↓reduceIte] at hres; cases hres
    · simp only [hcard, ↓reduceIte] at hres
      by_cases hpr : k < A.card + (undominatedThreeScattered G S A).card
      · simp only [hpr, ↓reduceIte] at hres; cases hres
      · simp only [hpr, ↓reduceIte] at hres
        obtain ⟨_, u, _, hsplit, hrec, _⟩ := List.findSome?_eq_some_iff.1 hres
        have hu : u ∈ cycleNextCandidates G k A :=
          Finset.mem_toList.1 (by rw [hsplit]; simp)
        have hA' : IsPartialCycle G k (insert u A) := by
          unfold cycleNextCandidates at hu
          exact (Finset.mem_filter.1 hu).2.2
        exact ih (insert u A) hA' M hrec

private lemma cycleBnBExtend_complete [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {S : Finset V}
    (hS : IsThreeScattered G (S : Set V)) :
    ∀ (fuel : ℕ) (A : Finset V), A.Nonempty → k - A.card ≤ fuel → IsExtendableCycle G k A →
      (cycleBnBExtend G k S fuel A).isSome = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro A _ hfuel hext
    obtain ⟨M, hAM, hM⟩ := hext
    have hMcard : M.card = k := by simpa using hM.card_eq
    have hle : A.card ≤ k := hMcard ▸ Finset.card_le_card hAM
    have hcard : A.card = k := by omega
    have hMA : A = M := Finset.eq_of_subset_of_card_le hAM (by omega)
    have hdom : G.IsDominatingSet (A : Set V) := hMA ▸ (isDominatingPattern_iff.1 hM).1
    unfold cycleBnBExtend
    simp only [hcard, ↓reduceIte, hdom, Option.isSome_some]
  | succ fuel' ih =>
    intro A hne hfuel hext
    unfold cycleBnBExtend
    by_cases hcard : A.card = k
    · obtain ⟨M, hAM, hM⟩ := hext
      have hMcard : M.card = k := by simpa using hM.card_eq
      have hMA : A = M := Finset.eq_of_subset_of_card_le hAM (by omega)
      have hdom : G.IsDominatingSet (A : Set V) := hMA ▸ (isDominatingPattern_iff.1 hM).1
      simp only [hcard, ↓reduceIte, hdom, Option.isSome_some]
    · have hnotpr : ¬ (k < A.card + (undominatedThreeScattered G S A).card) := by
        intro hgt
        obtain ⟨M, hAM, hM⟩ := hext
        have hMcard : M.card = k := by simpa using hM.card_eq
        exact no_dominatingSet_of_undominated_threeScattered_gt hS hgt
          ⟨M, hAM, by omega, (isDominatingPattern_iff.1 hM).1⟩
      simp only [hcard, ↓reduceIte, hnotpr]
      obtain ⟨M, hAM, hM⟩ := hext
      have hMcard : M.card = k := by simpa using hM.card_eq
      have hlt : A.card < k := lt_of_le_of_ne (hMcard ▸ Finset.card_le_card hAM) hcard
      obtain ⟨u, hu, hunotA, hext'⟩ := cycleNextCandidates_safe hk hne hlt ⟨M, hAM, hM⟩
      have hcard' : (insert u A).card = A.card + 1 := Finset.card_insert_of_notMem hunotA
      have hrec := ih (insert u A) (Finset.insert_nonempty u A) (by omega) hext'
      exact List.findSome?_isSome_iff.2 ⟨u, Finset.mem_toList.2 hu, hrec⟩

/-- **Soundness and Completeness of `BnB-Solver for Cycles` (`main.tex:433-445`)**:
for any finite graph `G`, `k ≥ 3`, pivot vertex `v₀ : V`, and `3`-scattered set `S`,
`cycleBnBSolve G k v₀ S` succeeds iff `G` has a dominating `k`-cycle `C_k`. -/
theorem cycleBnBSolve_isSome_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {v₀ : V} {S : Finset V}
    (hS : IsThreeScattered G (S : Set V)) :
    (cycleBnBSolve G k v₀ S).isSome = true ↔ HasDominatingPattern G (cyclePattern k) := by
  classical
  unfold cycleBnBSolve
  constructor
  · intro h
    obtain ⟨u, _, hu⟩ := List.findSome?_isSome_iff.1 h
    obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 hu
    have hsingle : IsPartialCycle G k ({u} : Finset V) := by
      left
      refine ⟨by simp; omega, isInducedLinearForest_singleton G u, ?_⟩
      rw [segmentCount_singleton, Finset.card_singleton]
      omega
    exact hasDominatingPattern_iff.2 ⟨(M : Set V), cycleBnBExtend_sound (k - 1) {u} hsingle M hM⟩
  · intro hhas
    obtain ⟨T, hT⟩ := hasDominatingPattern_iff.1 hhas
    let M : Finset V := T.toFinset
    have hMT : (M : Set V) = T := Set.coe_toFinset T
    have hM : IsDominatingPattern G (cyclePattern k) (M : Set V) := hMT.symm ▸ hT
    obtain ⟨u, huM, huv₀⟩ :=
      dominatingSet_inter_closedNeighbor_nonempty (isDominatingPattern_iff.1 hM).1 v₀
    have huN : u ∈ closedNeighborFinsetOf G v₀ := by
      rwa [← Finset.mem_coe, coe_closedNeighborFinsetOf]
    have hext1 : IsExtendableCycle G k ({u} : Finset V) :=
      ⟨M, Finset.singleton_subset_iff.2 huM, hM⟩
    have hrec := cycleBnBExtend_complete hk hS (k - 1) {u} (Finset.singleton_nonempty u)
      (by simp) hext1
    exact List.findSome?_isSome_iff.2 ⟨u, Finset.mem_toList.2 huN, hrec⟩

end CycleBranchingAndCases

end Papers.arxiv_2510_12232
